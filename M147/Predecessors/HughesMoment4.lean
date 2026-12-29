module

public import Predecessors.HughesDefs
public import Predecessors.HughesMoment1
public import Predecessors.HughesMoment2
public import Predecessors.HughesMoment3

@[expose] public section

-- 由 Hughes 的工作移植至 Lean 4.36 的模块系统，来源与改动见 NOTICE。
/-
来源 Hughes v1.0.0 的 hughes/src，Scott D. Hughes 等，Apache-2.0 许可见 LICENSE。
为 Lean 4.36 移植，按依赖顺序合并模块，删去无关结论和重复导入。
-/


set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- 仅用于非空性测试的 NV333、NV342 及其见证不参与主估计。
-- 原模块 ClnBasic
section
/-!
# Generic operator-norm toolkit for lem:clean (Clean): basic layer

Everything is stated with `Reg.IsBound` and `Reg.normSq` of the frozen RegDefs.lean
(sha256 cb2fcd4e...), and reuses Core's RegBound.lean (sha256 30d2b398..., imports only
RegDefs) for `isBound_add`, `isBound_sum`, `isBound_conjTranspose`, `star_dot_self`, `dot_QQh`.

* `isBound_mono`, `isBound_mul` (composition), `isBound_smul`, `isBound_sub`;
* (G1a) `isBound_submatrix`: a reindexing by injections (rows and columns) is a compression;
 `isBound_reindex` for equivalences;
* (G2) `isBound_diagonal`, `isBound_mult`: `diag u * M * diag v` is bounded by `a * b * c`.
-/

namespace Cln

open Matrix Reg

section
variable {m k l : Type} [Fintype m] [Fintype k] [Fintype l]

theorem normSq_nonneg (v : m → ℂ) : 0 ≤ normSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem isBound_nonneg {M : Matrix m k ℂ} {c : ℝ} (h : IsBound M c) : 0 ≤ c := h.1

theorem isBound_mono {M : Matrix m k ℂ} {c d : ℝ} (h : IsBound M c) (hcd : c ≤ d) :
    IsBound M d := by
  refine ⟨h.1.trans hcd, fun x => (h.2 x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1 hcd 2) (normSq_nonneg x)

/-- Composition: `‖A B‖ ≤ ‖A‖ ‖B‖`. -/
theorem isBound_mul {A : Matrix m k ℂ} {B : Matrix k l ℂ} {a b : ℝ}
    (hA : IsBound A a) (hB : IsBound B b) : IsBound (A * B) (a * b) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun x => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  calc normSq (A *ᵥ (B *ᵥ x)) ≤ a ^ 2 * normSq (B *ᵥ x) := hA.2 _
    _ ≤ a ^ 2 * (b ^ 2 * normSq x) := mul_le_mul_of_nonneg_left (hB.2 x) (sq_nonneg a)
    _ = (a * b) ^ 2 * normSq x := by ring

theorem normSq_smul (z : ℂ) (v : m → ℂ) : normSq (z • v) = ‖z‖ ^ 2 * normSq v := by
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

theorem isBound_smul {M : Matrix m k ℂ} {c : ℝ} (h : IsBound M c) (z : ℂ) :
    IsBound (z • M) (‖z‖ * c) := by
  refine ⟨mul_nonneg (norm_nonneg z) h.1, fun x => ?_⟩
  rw [Matrix.smul_mulVec, normSq_smul]
  calc ‖z‖ ^ 2 * normSq (M *ᵥ x) ≤ ‖z‖ ^ 2 * (c ^ 2 * normSq x) :=
        mul_le_mul_of_nonneg_left (h.2 x) (sq_nonneg _)
    _ = (‖z‖ * c) ^ 2 * normSq x := by ring

theorem isBound_neg {M : Matrix m k ℂ} {c : ℝ} (h : IsBound M c) : IsBound (-M) c := by
  have h1 := isBound_smul h (-1)
  rw [norm_neg, norm_one, one_mul, neg_one_smul] at h1
  exact h1

theorem isBound_sub {M N : Matrix m k ℂ} {c d : ℝ} (hM : IsBound M c) (hN : IsBound N d) :
    IsBound (M - N) (c + d) := by
  rw [sub_eq_add_neg]
  exact isBound_add hM (isBound_neg hN)

end

/-! ### (G1a) Compression: a submatrix along injections. -/

section
variable {α β : Type} [Fintype α] [Fintype β]

/-- Restriction along an injection does not increase `normSq`. -/
theorem normSq_comp_le (f : α → β) (hf : Function.Injective f) (x : β → ℂ) :
    normSq (fun i => x (f i)) ≤ normSq x := by
  classical
  unfold normSq
  calc ∑ i, ‖x (f i)‖ ^ 2 = ∑ j ∈ Finset.univ.image f, ‖x j‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h => hf h)]
    _ ≤ ∑ j, ‖x j‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => sq_nonneg _)

/-- Extension by zero along an injection preserves `normSq`. -/
theorem normSq_extend (g : α → β) (hg : Function.Injective g) (x : α → ℂ) :
    normSq (Function.extend g x (0 : β → ℂ)) = normSq x := by
  unfold normSq
  symm
  apply Fintype.sum_of_injective g hg
  · intro j hj
    rw [Function.extend_apply' x (0 : β → ℂ) j (by simpa using hj)]
    simp
  · intro a
    rw [hg.extend_apply]

end

theorem isBound_submatrix {m k m' k' : Type} [Fintype m] [Fintype k] [Fintype m'] [Fintype k']
    (M : Matrix m k ℂ) {c : ℝ} (hM : IsBound M c) (f : m' → m) (g : k' → k)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    IsBound (M.submatrix f g) c := by
  refine ⟨hM.1, fun x => ?_⟩
  set y : k → ℂ := Function.extend g x (0 : k → ℂ) with hy
  have hrow : M.submatrix f g *ᵥ x = fun i => (M *ᵥ y) (f i) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    apply Fintype.sum_of_injective g hg
    · intro j hj
      rw [hy, Function.extend_apply' x (0 : k → ℂ) j (by simpa using hj)]
      simp
    · intro a
      rw [hy, hg.extend_apply]
  rw [hrow]
  calc normSq (fun i => (M *ᵥ y) (f i)) ≤ normSq (M *ᵥ y) := normSq_comp_le f hf _
    _ ≤ c ^ 2 * normSq y := hM.2 y
    _ = c ^ 2 * normSq x := by rw [hy, normSq_extend g hg]

theorem isBound_reindex {m k m' k' : Type} [Fintype m] [Fintype k] [Fintype m'] [Fintype k']
    (M : Matrix m k ℂ) {c : ℝ} (hM : IsBound M c) (e₁ : m ≃ m') (e₂ : k ≃ k') :
    IsBound (Matrix.reindex e₁ e₂ M) c := by
  rw [Matrix.reindex_apply]
  exact isBound_submatrix M hM _ _ e₁.symm.injective e₂.symm.injective

/-! ### (G2) Multipliers. -/

theorem isBound_diagonal {m : Type} [Fintype m] [DecidableEq m] (u : m → ℂ) {a : ℝ}
    (ha : 0 ≤ a) (hu : ∀ i, ‖u i‖ ≤ a) : IsBound (diagonal u) a := by
  refine ⟨ha, fun x => ?_⟩
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hu i) 2) (sq_nonneg _)

/-- (G2) `IsBound (diag u * M * diag v) (a * b * c)` when `|u| ≤ a`, `|v| ≤ b`, `IsBound M c`. -/
theorem isBound_mult {m k : Type} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (M : Matrix m k ℂ) {c : ℝ} (hM : IsBound M c) (u : m → ℂ) (v : k → ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : ∀ i, ‖u i‖ ≤ a) (hv : ∀ j, ‖v j‖ ≤ b) :
    IsBound (diagonal u * M * diagonal v) (a * b * c) := by
  have h := isBound_mul (isBound_mul (isBound_diagonal u ha hu) hM) (isBound_diagonal v hb hv)
  have he : a * c * b = a * b * c := by ring
  rw [he] at h
  exact h

end Cln
end


-- 原模块 ClnBlock
section
/-!
# Toolkit for lem:clean: block-diagonal and block-banded matrices (G1b, G1c)

Blocks are described by key functions `r` on rows and `s` on columns (no sigma types): the block at
`(b, b')` is the submatrix on `{i // r i = b} × {j // s j = b'}`.

* `isBound_of_blocks` (G1b): if `M i j = 0` unless `r i = s j`, and every diagonal block is bounded
 by `c ≥ 0`, then `M` is bounded by `c`. The key type `β` is arbitrary (no `Fintype` needed).
* `isBound_of_band` (G1c): integer keys; if `M i j = 0` unless `|s j - r i| ≤ w`, and every block
 `(b, b')` is bounded by `c ≥ 0`, then `M` is bounded by `(2w+1) c`.
-/

namespace Cln

open Matrix Reg

/-- The block of `M` at `(b, b')` for the keys `r`, `s`. -/
def blk {m k β : Type} (M : Matrix m k ℂ) (r : m → β) (s : k → β) (b b' : β) :
    Matrix {i // r i = b} {j // s j = b'} ℂ :=
  M.submatrix (fun i => i.1) (fun j => j.1)

/-- (G1b) Block-diagonal matrices. -/
theorem isBound_of_blocks {m k β : Type} [Fintype m] [Fintype k] [DecidableEq β]
    (M : Matrix m k ℂ) (r : m → β) (s : k → β) {c : ℝ} (hc : 0 ≤ c)
    (hsupp : ∀ i j, r i ≠ s j → M i j = 0)
    (hblk : ∀ b, IsBound (blk M r s b b) c) : IsBound M c := by
  classical
  refine ⟨hc, fun x => ?_⟩
  set T : Finset β := Finset.univ.image r ∪ Finset.univ.image s with hT
  -- the rows over the fibre `r = b` see only the columns in the fibre `s = b`
  have hrow : ∀ b (i : {i // r i = b}), (M *ᵥ x) i.1 =
      (blk M r s b b *ᵥ (fun j : {j // s j = b} => x j.1)) i := by
    intro b i
    simp only [Matrix.mulVec, dotProduct, blk, Matrix.submatrix_apply]
    rw [← Finset.sum_filter_of_ne (p := fun j => s j = b)]
    · exact Finset.sum_subtype (p := fun j => s j = b) _ (fun j => by simp) (fun j => M i.1 j * x j)
    · intro j _ hne
      by_contra hsj
      apply hne
      rw [hsupp i.1 j (by rw [i.2]; exact Ne.symm hsj), zero_mul]
  have hfib_r : ∀ i ∈ (Finset.univ : Finset m), r i ∈ T := fun i _ =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i))
  have hfib_s : ∀ j ∈ (Finset.univ : Finset k), s j ∈ T := fun j _ =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem s (Finset.mem_univ j))
  have hblock : ∀ b, ∑ i ∈ Finset.univ.filter (fun i => r i = b), ‖(M *ᵥ x) i‖ ^ 2 ≤
      c ^ 2 * ∑ j ∈ Finset.univ.filter (fun j => s j = b), ‖x j‖ ^ 2 := by
    intro b
    rw [Finset.sum_subtype (p := fun i => r i = b) _ (fun i => by simp) (fun i => ‖(M *ᵥ x) i‖ ^ 2),
      Finset.sum_subtype (p := fun j => s j = b) _ (fun j => by simp) (fun j => ‖x j‖ ^ 2)]
    have h := (hblk b).2 (fun j : {j // s j = b} => x j.1)
    simp only [normSq] at h
    calc ∑ i : {i // r i = b}, ‖(M *ᵥ x) i.1‖ ^ 2
        = ∑ i : {i // r i = b},
            ‖(blk M r s b b *ᵥ (fun j : {j // s j = b} => x j.1)) i‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hrow b i]
      _ ≤ _ := h
  calc normSq (M *ᵥ x) = ∑ b ∈ T, ∑ i ∈ Finset.univ.filter (fun i => r i = b),
        ‖(M *ᵥ x) i‖ ^ 2 := (Finset.sum_fiberwise_of_maps_to hfib_r _).symm
    _ ≤ ∑ b ∈ T, c ^ 2 * ∑ j ∈ Finset.univ.filter (fun j => s j = b), ‖x j‖ ^ 2 :=
        Finset.sum_le_sum (fun b _ => hblock b)
    _ = c ^ 2 * normSq x := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_fiberwise_of_maps_to hfib_s _

/-- A block of the shifted band piece is a submatrix of a block of `M`. -/
theorem blk_shift_bound {m k : Type} [Fintype m] [Fintype k]
    (M : Matrix m k ℂ) (r s : m → ℤ) (s' : k → ℤ) (δ b : ℤ) {c : ℝ}
    (h : IsBound (blk M r s' (b - δ) b) c) (hrs : ∀ i, s i = r i + δ) :
    IsBound (blk M s s' b b) c := by
  have he : blk M s s' b b = (blk M r s' (b - δ) b).submatrix
      (fun i : {i // s i = b} => (⟨i.1, by have := i.2; rw [hrs] at this; omega⟩ :
        {i // r i = b - δ})) id := by
    ext i j
    rfl
  rw [he]
  refine isBound_submatrix _ h _ _ ?_ Function.injective_id
  intro i i' hii
  apply Subtype.ext
  have := congrArg Subtype.val hii
  exact this

/-- (G1c) Block-banded matrices with integer keys: `(2w+1) c`. -/
theorem isBound_of_band {m k : Type} [Fintype m] [Fintype k]
    (M : Matrix m k ℂ) (r : m → ℤ) (s : k → ℤ) (w : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hsupp : ∀ i j, M i j ≠ 0 → |s j - r i| ≤ w)
    (hblk : ∀ b b', IsBound (blk M r s b b') c) :
    IsBound M ((2 * w + 1) * c) := by
  classical
  -- the diagonal pieces `M_δ`
  set P : ℤ → Matrix m k ℂ := fun δ i j => if s j - r i = δ then M i j else 0 with hP
  have hsum : M = ∑ δ ∈ Finset.Icc (-(w : ℤ)) w, P δ := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [hP]
    rw [Finset.sum_ite_eq]
    by_cases hm : M i j = 0
    · simp [hm]
    · have hb := hsupp i j hm
      rw [ite_eq_left (Finset.mem_Icc.mpr (abs_le.mp hb))]
  have hpiece : ∀ δ, IsBound (P δ) c := by
    intro δ
    refine isBound_of_blocks (P δ) (fun i => r i + δ) s hc ?_ ?_
    · intro i j hne
      simp only [hP]
      rw [ite_eq_right]
      intro h; apply hne; omega
    · intro b
      have hb := blk_shift_bound M r (fun i => r i + δ) s δ b (hblk (b - δ) b) (fun i => rfl)
      have he : blk (P δ) (fun i => r i + δ) s b b = blk M (fun i => r i + δ) s b b := by
        ext i j
        change (if s j.1 - r i.1 = δ then M i.1 j.1 else 0) = M i.1 j.1
        rw [ite_eq_left]
        have h1 : r i.1 + δ = b := i.2
        have h2 : s j.1 = b := j.2
        omega
      rw [he]
      exact hb
  rw [hsum]
  have h := isBound_sum (Finset.Icc (-(w : ℤ)) w) P (fun _ => c) (fun δ _ => hpiece δ)
  have hcard : ∑ _δ ∈ Finset.Icc (-(w : ℤ)) w, c = (2 * w + 1) * c := by
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    congr 1
    have : ((w : ℤ) + 1 - -(w : ℤ)).toNat = 2 * w + 1 := by omega
    rw [this]
    push_cast
    ring
  rw [hcard] at h
  exact h

end Cln
end


-- 原模块 ClnTensor
section
/-!
# Toolkit for lem:clean: G5, Kronecker products

`isBound_kronecker`: `IsBound V a → IsBound W b → IsBound (V ⊗ₖ W) (a b)`, through
`V ⊗ₖ W = (V ⊗ₖ 1)(1 ⊗ₖ W)` (`Matrix.mul_kronecker_mul`), each factor block-diagonal (G1b) with
blocks that are reindexings of `V`, resp. `W` (G1a).
`isBound_kronecker_submatrix`: the same bound for any submatrix along injections, e.g. a matrix
that equals `V ⊗ₖ Vᴴ` after a permutation of columns (the shape of the paper line 765).
-/

namespace Cln

open Matrix Reg
open scoped Kronecker

theorem isBound_kronecker_one_right {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq p] (V : Matrix m n ℂ) {a : ℝ} (hV : IsBound V a) :
    IsBound (V ⊗ₖ (1 : Matrix p p ℂ)) a := by
  classical
  refine isBound_of_blocks _ (fun x : m × p => x.2) (fun y : n × p => y.2) hV.1 ?_ ?_
  · intro x y hne
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hne]
  · intro b
    have he : blk (V ⊗ₖ (1 : Matrix p p ℂ)) (fun x : m × p => x.2) (fun y : n × p => y.2) b b =
        V.submatrix (fun x : {x : m × p // x.2 = b} => x.1.1)
          (fun y : {y : n × p // y.2 = b} => y.1.1) := by
      ext x y
      have hxy : x.1.2 = y.1.2 := x.2.trans y.2.symm
      simp only [blk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      rw [hxy, Matrix.one_apply_eq, mul_one]
    rw [he]
    refine isBound_submatrix V hV _ _ ?_ ?_
    · intro x x' h; exact Subtype.ext (Prod.ext h (x.2.trans x'.2.symm))
    · intro y y' h; exact Subtype.ext (Prod.ext h (y.2.trans y'.2.symm))

theorem isBound_kronecker_one_left {n p q : Type} [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] (W : Matrix p q ℂ) {b : ℝ} (hW : IsBound W b) :
    IsBound ((1 : Matrix n n ℂ) ⊗ₖ W) b := by
  classical
  refine isBound_of_blocks _ (fun x : n × p => x.1) (fun y : n × q => y.1) hW.1 ?_ ?_
  · intro x y hne
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hne]
  · intro c
    have he : blk ((1 : Matrix n n ℂ) ⊗ₖ W) (fun x : n × p => x.1) (fun y : n × q => y.1) c c =
        W.submatrix (fun x : {x : n × p // x.1 = c} => x.1.2)
          (fun y : {y : n × q // y.1 = c} => y.1.2) := by
      ext x y
      have hxy : x.1.1 = y.1.1 := x.2.trans y.2.symm
      simp only [blk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      rw [hxy, Matrix.one_apply_eq, one_mul]
    rw [he]
    refine isBound_submatrix W hW _ _ ?_ ?_
    · intro x x' h; exact Subtype.ext (Prod.ext (x.2.trans x'.2.symm) h)
    · intro y y' h; exact Subtype.ext (Prod.ext (y.2.trans y'.2.symm) h)

/-- (G5) `‖V ⊗ W‖ ≤ ‖V‖ ‖W‖`. -/
theorem isBound_kronecker {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    [DecidableEq n] [DecidableEq p] (V : Matrix m n ℂ) (W : Matrix p q ℂ) {a b : ℝ}
    (hV : IsBound V a) (hW : IsBound W b) : IsBound (V ⊗ₖ W) (a * b) := by
  have he : V ⊗ₖ W = (V ⊗ₖ (1 : Matrix p p ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ W) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [he]
  exact isBound_mul (isBound_kronecker_one_right V hV) (isBound_kronecker_one_left W hW)

/-- (G5) Any reindexing of `V ⊗ W` along injections (for instance a permutation of columns). -/
theorem isBound_kronecker_submatrix {m n p q m' k' : Type} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] [Fintype m'] [Fintype k'] [DecidableEq n] [DecidableEq p]
    (V : Matrix m n ℂ) (W : Matrix p q ℂ) {a b : ℝ} (hV : IsBound V a) (hW : IsBound W b)
    (f : m' → m × p) (g : k' → n × q) (hf : Function.Injective f) (hg : Function.Injective g) :
    IsBound ((V ⊗ₖ W).submatrix f g) (a * b) :=
  isBound_submatrix _ (isBound_kronecker V W hV hW) f g hf hg

/-- (G5, the shape of line 765) A matrix `X` on `(R₁ × R₂) × (C₁ × C₂)` with
`X (k₁,k₂) (l₁,l₂) = V k₁ l₂ * Vᴴ k₂ l₁` is bounded by `a²` when `V` is bounded by `a`. -/
theorem isBound_det_shape {r c : Type} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
    (V : Matrix r c ℂ) {a : ℝ} (hV : IsBound V a) (X : Matrix (r × c) (r × c) ℂ)
    (hX : ∀ k₁ k₂ l₁ l₂, X (k₁, k₂) (l₁, l₂) = V k₁ l₂ * star (V l₁ k₂)) :
    IsBound X (a * a) := by
  have he : X = (V ⊗ₖ Vᴴ).submatrix id (fun l : r × c => (l.2, l.1)) := by
    ext ⟨k₁, k₂⟩ ⟨l₁, l₂⟩
    simp [hX, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
  rw [he]
  refine isBound_kronecker_submatrix V Vᴴ hV (isBound_conjTranspose hV) _ _
    Function.injective_id ?_
  intro l l' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.2 h.1

end Cln
end


-- 原模块 C1Int332
section
/-!
# C1 proof, generic layer: integral passage and the Frobenius bound

Over the frozen `RegDefs.lean` (`Reg.IsBound`, `Reg.normSq`) and Core's `RegBound.lean`.

* `isBound_of_bilinear`: `‖y* A x‖ ≤ c ‖x‖ ‖y‖` for all `x, y` and `0 ≤ c` give `IsBound A c`.
* `isBound_integral`: for any measure `μ` on `ℝ`, an integrable `g`, a matrix family `M v` with
 a.e.-strongly measurable entries of modulus `≤ 1`, and `IsBound (M v) β` for `μ`-a.e. `v`,
 the entrywise integral `∫ g v * M v k l ∂μ` is bounded by `β * ∫ ‖g‖ ∂μ`.
* `isBound_entry_le_one`: entries of modulus `≤ 1` give the bound `√(#rows · #cols)`.
-/

namespace C1P332

open MeasureTheory Matrix Reg

theorem isBound_of_bilinear {m k : Type} [Fintype m] [Fintype k] (A : Matrix m k ℂ) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ (x : k → ℂ) (y : m → ℂ), ‖star y ⬝ᵥ (A *ᵥ x)‖ ≤
      c * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ k)‖ * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ m)‖) :
    IsBound A c := by
  rw [isBound_iff _ _ hc]
  intro x
  have h1 := h x (A *ᵥ x)
  rw [star_dot_self, Complex.norm_real, Real.norm_of_nonneg (normSq_nonneg' _), normSq_eq] at h1
  by_cases hy : ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ m)‖ = 0
  · rw [hy]
    exact mul_nonneg hc (norm_nonneg _)
  · have hpos : 0 < ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ m)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
    have h3 : ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ m)‖ *
        ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ m)‖ ≤
        (c * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ k)‖) *
          ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ m)‖ := by
      rw [← sq]
      exact h1
    exact le_of_mul_le_mul_right h3 hpos

theorem isBound_integral {R : Type} [Fintype R] {μ : Measure ℝ} (g : ℝ → ℂ)
    (hg : Integrable g μ) (M : ℝ → Matrix R R ℂ)
    (hMm : ∀ k l, AEStronglyMeasurable (fun v => M v k l) μ)
    (hM1 : ∀ v k l, ‖M v k l‖ ≤ 1) {β : ℝ} (hβ : 0 ≤ β)
    (hMb : ∀ᵐ v ∂μ, IsBound (M v) β) :
    IsBound (fun k l => ∫ v, g v * M v k l ∂μ) (β * ∫ v, ‖g v‖ ∂μ) := by
  have hint : ∀ k l, Integrable (fun v => g v * M v k l) μ := fun k l =>
    hg.mul_bdd (hMm k l) (Filter.Eventually.of_forall (fun v => hM1 v k l))
  apply isBound_of_bilinear _ (mul_nonneg hβ (integral_nonneg (fun v => norm_nonneg _)))
  intro x y
  have hid : star y ⬝ᵥ ((fun k l => ∫ v, g v * M v k l ∂μ : Matrix R R ℂ) *ᵥ x) =
      ∫ v, g v * (star y ⬝ᵥ (M v *ᵥ x)) ∂μ := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    have hfun : (fun v => g v * ∑ k, star (y k) * ∑ l, M v k l * x l) =
        fun v => ∑ k, ∑ l, (star (y k) * x l) * (g v * M v k l) := by
      funext v
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      ring
    rw [hfun, integral_finsetSum]
    · refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [integral_finsetSum, Finset.mul_sum]
      · refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [integral_const_mul]
        ring
      · intro l _
        exact (hint k l).const_mul _
    · intro k _
      exact integrable_finsetSum _ (fun l _ => (hint k l).const_mul _)
  rw [hid]
  calc ‖∫ v, g v * (star y ⬝ᵥ (M v *ᵥ x)) ∂μ‖
      ≤ ∫ v, ‖g v * (star y ⬝ᵥ (M v *ᵥ x))‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, ‖g v‖ * (β * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ R)‖ *
          ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖) ∂μ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun v => norm_nonneg _))
          (hg.norm.mul_const _)
        filter_upwards [hMb] with v hv
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have h1 := norm_dot_le y (M v *ᵥ x)
        have h2 := (isBound_iff _ _ hβ).1 hv x
        calc ‖star y ⬝ᵥ (M v *ᵥ x)‖
            ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖ *
                ‖(WithLp.toLp 2 (M v *ᵥ x) : EuclideanSpace ℂ R)‖ := h1
          _ ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖ *
                (β * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ R)‖) :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ = β * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ R)‖ *
                ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖ := by ring
    _ = (β * ∫ v, ‖g v‖ ∂μ) * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ R)‖ *
          ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖ := by
        rw [integral_mul_const]
        ring

theorem isBound_entry_le_one {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℂ)
    (h : ∀ i j, ‖M i j‖ ≤ 1) :
    IsBound M (Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ))) := by
  refine ⟨Real.sqrt_nonneg _, fun x => ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  unfold normSq
  have key : ∀ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ (Fintype.card n : ℝ) * ∑ j, ‖x j‖ ^ 2 := by
    intro i
    have h1 : ‖(M *ᵥ x) i‖ ≤ ∑ j, ‖x j‖ := by
      simp only [mulVec, dotProduct]
      calc ‖∑ j, M i j * x j‖ ≤ ∑ j, ‖M i j * x j‖ := norm_sum_le _ _
        _ ≤ ∑ j, ‖x j‖ := Finset.sum_le_sum (fun j _ => by
            rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (h i j))
    calc ‖(M *ᵥ x) i‖ ^ 2 ≤ (∑ j, ‖x j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ ((Finset.univ : Finset n).card : ℝ) * ∑ j, ‖x j‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = (Fintype.card n : ℝ) * ∑ j, ‖x j‖ ^ 2 := by rw [Finset.card_univ]
  calc ∑ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ ∑ _i : m, (Fintype.card n : ℝ) * ∑ j, ‖x j‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => key i)
    _ = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * ∑ j, ‖x j‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end C1P332
end


-- 原模块 C1Core332
section
/-!
# C1 proof, core layer

* `Mxi xi A1 A2`: the phase matrix `e(ξ det(k,l))` on `R A1 A2` (same entry expression as `W`).
* `Mxi_shape`: `Mxi (k1,k2) (l1,l2) = Vmat k1 l2 * star (Vmat l1 k2)` (the tensor identity).
* `tail_bound`: every `Mxi` is bounded by `#R ≤ 9 A1 A2 ≤ 9 Cb Y` (Frobenius).
* `four_lt`: `Outside` (at `k = 1`, `h = 0`) forces `4 L^A0 < Y`.
* `core_bound`: if `|ξ - θ| ≤ L^A0/(2Y)`, Dirichlet with `n = ⌊Y/L^A0⌋₊` gives a reduced `c/d`
 with `d ≤ n`, `|ξ - c/d| ≤ 1/(d(n+1))`; `Outside` forces `d > L^A0`; `BoxB3.NormBound` at
 `q = n+1` and the tensor bound give `IsBound Mxi (40 F)`, and `40 F ≤ 160 (Cb+1) Y decay`.
-/

namespace C1P332

open Matrix Reg

/-- The phase matrix `M_ξ(k,l) = e(ξ det(k,l))` on the box. -/
noncomputable def Mxi (xi A1 A2 : ℝ) : Matrix (CleanC1.R A1 A2) (CleanC1.R A1 A2) ℂ :=
  fun k l => BoxB3.e (xi * (CleanC1.det ((k.1 : ℤ), (k.2 : ℤ)) ((l.1 : ℤ), (l.2 : ℤ)) : ℝ))

theorem norm_e (x : ℝ) : ‖BoxB3.e x‖ = 1 := by
  unfold BoxB3.e
  have h : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem e_add (a b : ℝ) : BoxB3.e a * BoxB3.e b = BoxB3.e (a + b) := by
  unfold BoxB3.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem Mxi_shape (xi A1 A2 : ℝ) (k l : CleanC1.R A1 A2) :
    Mxi xi A1 A2 k l = BoxB3.Vmat xi A1 A2 k.1 l.2 * star (BoxB3.Vmat xi A1 A2 l.1 k.2) := by
  simp only [Mxi, BoxB3.Vmat, BoxB3.e, CleanC1.det]
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

theorem card_symBox_le (A : ℝ) (hA : 1 ≤ A) : ((BoxB3.symBox A).card : ℝ) ≤ 3 * A := by
  unfold BoxB3.symBox
  rw [Int.card_Icc]
  have hf : (0 : ℤ) ≤ ⌊A⌋ := Int.floor_nonneg.mpr (by linarith)
  have h1 : ⌊A⌋ + 1 - -⌊A⌋ = 2 * ⌊A⌋ + 1 := by ring
  rw [h1]
  have h2 : (((2 * ⌊A⌋ + 1 : ℤ)).toNat : ℝ) = ((2 * ⌊A⌋ + 1 : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by linarith)]
  rw [h2]
  push_cast
  have := Int.floor_le A
  linarith

theorem card_R_le (A1 A2 : ℝ) (h1 : 1 ≤ A1) (h2 : 1 ≤ A2) :
    (Fintype.card (CleanC1.R A1 A2) : ℝ) ≤ 9 * (A1 * A2) := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
  push_cast
  have c1 := card_symBox_le A1 h1
  have c2 := card_symBox_le A2 h2
  have n2 : (0 : ℝ) ≤ ((BoxB3.symBox A2).card : ℝ) := Nat.cast_nonneg _
  calc ((BoxB3.symBox A1).card : ℝ) * ((BoxB3.symBox A2).card : ℝ) ≤ (3 * A1) * (3 * A2) :=
        mul_le_mul c1 c2 n2 (by linarith)
    _ = 9 * (A1 * A2) := by ring

theorem tail_bound {Cb Y A1 A2 : ℝ} (xi : ℝ) (h1 : 1 ≤ A1) (h2 : 1 ≤ A2)
    (h12 : A1 * A2 ≤ Cb * Y) : IsBound (Mxi xi A1 A2) (9 * Cb * Y) := by
  have hF := isBound_entry_le_one (Mxi xi A1 A2) (fun k l => by
    unfold Mxi
    exact (norm_e _).le)
  have hN : Real.sqrt ((Fintype.card (CleanC1.R A1 A2) : ℝ) *
      (Fintype.card (CleanC1.R A1 A2) : ℝ)) = (Fintype.card (CleanC1.R A1 A2) : ℝ) :=
    Real.sqrt_mul_self (Nat.cast_nonneg _)
  rw [hN] at hF
  refine Cln.isBound_mono hF ?_
  have := card_R_le A1 A2 h1 h2
  linarith

theorem four_lt {L A0 Y theta : ℝ} (hL : 1 ≤ L) (hA0 : 0 < A0) (hY : 1 ≤ Y)
    (hout : CleanC1.Outside L A0 Y theta) : 4 * L ^ A0 < Y := by
  have ht : 1 ≤ L ^ A0 := Real.one_le_rpow hL hA0.le
  have h := hout 1 le_rfl (by simpa [Real.rpow_eq_pow] using ht) 0 (by simp)
  simp only [Int.cast_zero, Nat.cast_one, zero_div, sub_zero, Real.rpow_eq_pow] at h
  have hd : BoxB3.dZ theta ≤ 1 / 2 := abs_sub_round theta
  have hYpos : 0 < Y := by linarith
  have h2 : 2 * L ^ A0 / Y < 1 / 2 := lt_of_lt_of_le h hd
  rw [div_lt_iff₀ hYpos] at h2
  linarith

theorem log_ge_one {Y : ℝ} (hY : 4 < Y) : 1 ≤ Real.log (2 * Y) := by
  have he := Real.exp_one_lt_d9
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (2 * Y) := Real.log_le_log (Real.exp_pos 1) (by linarith)

theorem decay_eq {Y L A0 : ℝ} (hL : 1 ≤ L) :
    CleanC1.decay Y L A0 =
      (L ^ A0)⁻¹ * Real.log (2 * Y) + Y ^ (-(1 / 10 : ℝ)) * Real.log (2 * Y) := by
  unfold CleanC1.decay
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_neg (by linarith)]

theorem gcd_rat (q : ℚ) : Int.gcd q.num (q.den : ℤ) = 1 := by
  have h := q.reduced
  unfold Nat.Coprime at h
  rw [Int.gcd, Int.natAbs_natCast]
  exact h

theorem core_bound (hNB : BoxB3.NormBound) {Cb Y L A0 A1 A2 theta xi : ℝ}
    (hY : 1 ≤ Y) (hL : 1 ≤ L) (hA0 : 0 < A0) (hA1 : 1 ≤ A1) (hA2 : 1 ≤ A2)
    (hA12 : A1 * A2 ≤ Cb * Y) (hA1c : A1 ≤ Cb * Real.rpow Y (4 / 5 : ℝ))
    (hA2c : A2 ≤ Cb * Real.rpow Y (4 / 5 : ℝ))
    (hout : CleanC1.Outside L A0 Y theta)
    (hxi : |xi - theta| ≤ L ^ A0 / (2 * Y)) :
    IsBound (Mxi xi A1 A2) (160 * (Cb + 1) * (Y * CleanC1.decay Y L A0)) := by
  have hdecay := decay_eq (Y := Y) (A0 := A0) hL
  have hY4 : 4 * L ^ A0 < Y := four_lt hL hA0 hY hout
  have ht1 : 1 ≤ L ^ A0 := Real.one_le_rpow hL hA0.le
  simp only [Real.rpow_eq_pow] at hA1c hA2c
  set t := L ^ A0 with ht_def
  set H := Real.log (2 * Y) with hH_def
  set u := Y ^ (-(1 / 10 : ℝ)) with hu_def
  set w := Y ^ (4 / 5 : ℝ) with hw_def
  have htpos : 0 < t := by linarith
  have hYpos : 0 < Y := by linarith
  have hCb : 0 < Cb := by nlinarith [mul_nonneg (sub_nonneg.2 hA1) (sub_nonneg.2 hA2)]
  have hH1 : 1 ≤ H := log_ge_one (by linarith)
  have hu0 : 0 ≤ u := Real.rpow_nonneg hYpos.le _
  have hw0 : 0 ≤ w := Real.rpow_nonneg hYpos.le _
  have hwu : w ≤ Y * u := by
    have h1 : Y * u = Y ^ ((1 : ℝ) + -(1 / 10 : ℝ)) := by
      rw [Real.rpow_add hYpos, Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  -- Dirichlet at n = ⌊Y/t⌋₊
  have hYt : 4 < Y / t := by
    rw [lt_div_iff₀ htpos]
    linarith
  set n : ℕ := ⌊Y / t⌋₊ with hn_def
  have hn1 : 1 ≤ n := Nat.le_floor (by push_cast; linarith)
  have hnle : (n : ℝ) ≤ Y / t := Nat.floor_le (by linarith)
  have hnlt : Y / t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨q, hq1, hq2⟩ := Real.exists_rat_abs_sub_le_and_den_le xi (by omega : 0 < n)
  have hd1 : 1 ≤ q.den := q.den_pos
  have hdpos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hd1r : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast hd1
  have hgcd : Int.gcd q.num (q.den : ℤ) = 1 := gcd_rat q
  have hqc : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have hdn : (q.den : ℝ) ≤ n := by exact_mod_cast hq2
  have happ : |xi - (q.num : ℝ) / (q.den : ℝ)| ≤ 1 / ((q.den : ℝ) * ((n : ℝ) + 1)) := by
    rw [← hqc, mul_comm]
    exact hq1
  -- the denominator exceeds t, because theta is Outside
  have hdt : t < (q.den : ℝ) := by
    by_contra hcon
    rw [not_lt] at hcon
    have h := hout q.den hd1 (by rw [Real.rpow_eq_pow]; exact hcon) q.num hgcd
    rw [Real.rpow_eq_pow] at h
    have h1 : BoxB3.dZ (theta - (q.num : ℝ) / (q.den : ℝ)) ≤
        |theta - (q.num : ℝ) / (q.den : ℝ)| := by
      have := round_le (theta - (q.num : ℝ) / (q.den : ℝ)) 0
      simpa [BoxB3.dZ] using this
    have h2 : |theta - (q.num : ℝ) / (q.den : ℝ)| ≤
        |xi - theta| + |xi - (q.num : ℝ) / (q.den : ℝ)| := by
      calc |theta - (q.num : ℝ) / (q.den : ℝ)|
          = |(xi - (q.num : ℝ) / (q.den : ℝ)) - (xi - theta)| := by ring_nf
        _ ≤ |xi - (q.num : ℝ) / (q.den : ℝ)| + |xi - theta| := abs_sub _ _
        _ = |xi - theta| + |xi - (q.num : ℝ) / (q.den : ℝ)| := add_comm _ _
    have h3 : 1 / ((q.den : ℝ) * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have h4 : 1 / ((n : ℝ) + 1) < t / Y := by
      rw [div_lt_div_iff₀ (by positivity) hYpos]
      rw [div_lt_iff₀ htpos] at hnlt
      linarith
    have h5 : t / (2 * Y) + t / Y < 2 * t / Y := by
      have e1 : t / (2 * Y) + t / Y = (3 / 2) * (t / Y) := by
        field_simp
        ring
      have e2 : 2 * t / Y = 2 * (t / Y) := by ring
      rw [e1, e2]
      have : 0 < t / Y := div_pos htpos hYpos
      linarith
    linarith
  have hdY : (q.den : ℝ) ≤ Y / t := le_trans hdn hnle
  have hYtY : Y / t ≤ Y := div_le_self hYpos.le ht1
  -- NormBound at (c, d, n+1, xi, A1, A2)
  have hV := hNB q.num q.den ((n : ℝ) + 1) xi A1 A2 hd1 hgcd (by linarith) happ
    (by linarith) (by linarith)
  have hlogd0 : 0 ≤ Real.log (2 * (q.den : ℝ)) := Real.log_nonneg (by linarith)
  have hlogd : Real.log (2 * (q.den : ℝ)) ≤ H :=
    Real.log_le_log (by positivity) (by linarith)
  have hFa : 0 ≤ A1 / (q.den : ℝ) + 1 := add_nonneg (div_nonneg (by linarith) hdpos.le) zero_le_one
  have hFb : 0 ≤ A2 + (q.den : ℝ) * Real.log (2 * (q.den : ℝ)) :=
    add_nonneg (by linarith) (mul_nonneg hdpos.le hlogd0)
  have hF0 : 0 ≤ 40 * ((A1 / (q.den : ℝ) + 1) * (A2 + (q.den : ℝ) * Real.log (2 * (q.den : ℝ)))) :=
    mul_nonneg (by norm_num) (mul_nonneg hFa hFb)
  have hM : IsBound (Mxi xi A1 A2)
      (40 * ((A1 / (q.den : ℝ) + 1) * (A2 + (q.den : ℝ) * Real.log (2 * (q.den : ℝ))))) := by
    have h := Cln.isBound_det_shape (BoxB3.Vmat xi A1 A2) hV (Mxi xi A1 A2)
      (fun k1 k2 l1 l2 => Mxi_shape xi A1 A2 (k1, k2) (l1, l2))
    rwa [Real.mul_self_sqrt hF0] at h
  refine Cln.isBound_mono hM ?_
  -- arithmetic: 40 F ≤ 160 (Cb+1) Y decay
  have hFexp : (A1 / (q.den : ℝ) + 1) * (A2 + (q.den : ℝ) * Real.log (2 * (q.den : ℝ))) =
      A1 * A2 / (q.den : ℝ) + A1 * Real.log (2 * (q.den : ℝ)) + A2 +
        (q.den : ℝ) * Real.log (2 * (q.den : ℝ)) := by
    field_simp
    ring
  have hP : 0 ≤ Y / t * H := mul_nonneg (div_pos hYpos htpos).le (by linarith)
  have hQ : 0 ≤ Y * u * H := mul_nonneg (mul_nonneg hYpos.le hu0) (by linarith)
  have f1 : A1 * A2 / (q.den : ℝ) ≤ Cb * (Y / t * H) := by
    have s1 : A1 * A2 / (q.den : ℝ) ≤ A1 * A2 / t :=
      div_le_div_of_nonneg_left (by nlinarith) htpos hdt.le
    have s2 : A1 * A2 / t ≤ Cb * Y / t := div_le_div_of_nonneg_right hA12 htpos.le
    have s3 : Cb * Y / t ≤ Cb * (Y / t * H) := by
      have e : Cb * Y / t = Cb * (Y / t * 1) := by ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ hCb.le
      exact mul_le_mul_of_nonneg_left hH1 (div_pos hYpos htpos).le
    linarith
  have s23 : Cb * w * H ≤ Cb * (Y * u * H) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hCb.le
    exact mul_le_mul_of_nonneg_right hwu (by linarith)
  have f2 : A1 * Real.log (2 * (q.den : ℝ)) ≤ Cb * (Y * u * H) := by
    have s1 : A1 * Real.log (2 * (q.den : ℝ)) ≤ (Cb * w) * H :=
      mul_le_mul hA1c hlogd hlogd0 (mul_nonneg hCb.le hw0)
    linarith
  have f3 : A2 ≤ Cb * (Y * u * H) := by
    have s1 : Cb * w ≤ Cb * w * H := le_mul_of_one_le_right (mul_nonneg hCb.le hw0) hH1
    linarith
  have f4 : (q.den : ℝ) * Real.log (2 * (q.den : ℝ)) ≤ Y / t * H :=
    mul_le_mul hdY hlogd hlogd0 (div_pos hYpos htpos).le
  have hYd : Y * CleanC1.decay Y L A0 = Y / t * H + Y * u * H := by
    rw [hdecay]
    ring
  rw [hYd, hFexp]
  have hm1 := mul_nonneg hCb.le hP
  have hm2 := mul_nonneg hCb.le hQ
  have key : 160 * (Cb + 1) * (Y / t * H + Y * u * H) =
      160 * (Cb * (Y / t * H)) + 160 * (Cb * (Y * u * H)) + 160 * (Y / t * H) +
        160 * (Y * u * H) := by ring
  rw [key]
  linarith [f1, f2, f3, f4, hm1, hm2, hP, hQ]

end C1P332
end


-- 原模块 C1Pins332
section
/-!
# C1 proof: the pin conjunct of `CleanC1.C1`

`C1_of_main` reduces `CleanC1.C1` to its main implication by proving all 15 pins. The pin proofs
follow the verification of the C1 parameter pins, rebuilt here.
-/

namespace C1P332

open CleanC1

theorem dZ_half_sub (h : ℤ) : BoxB3.dZ (1 / 2 - (h : ℝ)) = 1 / 2 := by
  unfold BoxB3.dZ
  have hr : round ((1 : ℝ) / 2 - h) = 1 - h := by
    rw [round_eq, show (1 : ℝ) / 2 - h + 1 / 2 = ((1 - h : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast]
  rw [hr]
  push_cast
  rw [show (1 : ℝ) / 2 - h - (1 - h) = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]

theorem C1_of_main
    (hmain : BoxB3.NormBound →
      ∀ (Cb G0 G1 : ℝ) (Y L A0 A1 A2 theta : ℝ) (psi : ℝ → ℝ) (g : ℝ → ℂ),
        Hyp Cb G0 G1 Y L A0 A1 A2 theta psi g →
        Reg.IsBound (W Y theta A1 A2 psi) (C1const Cb G0 G1 * Y * decay Y L A0)) : C1 := by
  have r1 : Real.rpow 1 1 = 1 := by simp [Real.rpow_eq_pow]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hmain⟩
  · norm_num [C1const]
  · norm_num [C1const]
  · norm_num [C1const]
  · decide
  · decide
  · decide
  · rw [Fintype.card_prod, Fintype.card_coe]
    simp [BoxB3.symBox]
  · rw [Fintype.card_prod, Fintype.card_coe]
    simp [BoxB3.symBox]
  · intro x
    simp
  · intro theta psi k l
    simp [kernel]
  · intro L A0
    simp [decay]
  · simp [decay]
    ring
  · intro k hk1 hk h _
    rw [r1] at hk ⊢
    have hk' : k = 1 := le_antisymm (by exact_mod_cast hk) hk1
    subst hk'
    simp only [Nat.cast_one, div_one]
    rw [dZ_half_sub]
    norm_num
  · intro H
    have := H 1 le_rfl (by rw [r1]; simp) 0 (by simp)
    rw [r1] at this
    simp only [Int.cast_zero, Nat.cast_one, zero_div, sub_zero] at this
    have h2 := dZ_half_sub 0
    simp only [Int.cast_zero, sub_zero] at h2
    rw [h2] at this
    norm_num at this
  · intro xi A1 A2 k l
    simp only [BoxB3.Vmat, BoxB3.e, det]
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring

end C1P332
end


-- 原模块 C1Proof332
section
/-!
# C1 proof: assembly of `CleanC1.C1`

`W = ∫ g(v) M_{θ+v/Y} dv` entrywise (the representation of `psi`), split at `|v| = L^A0/2`:
the core `|v| ≤ L^A0/2` uses `core_bound` (Dirichlet + Outside + NormBound + tensor) with mass
`≤ G0`; the tail `|v| > L^A0/2` uses the Frobenius bound `9 Cb Y` with mass `≤ 2 G1 / L^A0`.
-/

namespace C1P332

open MeasureTheory Matrix Reg CleanC1

theorem W_eq_integral {Y theta A1 A2 : ℝ} {psi : ℝ → ℝ} {g : ℝ → ℂ}
    (hrep : ∀ s : ℝ, (psi s : ℂ) = ∫ v : ℝ, g v * BoxB3.e (v * s)) :
    W Y theta A1 A2 psi = fun k l => ∫ v, g v * Mxi (theta + v / Y) A1 A2 k l := by
  funext k l
  simp only [W, kernel, Mxi]
  rw [hrep, ← integral_mul_const]
  congr 1
  funext v
  rw [mul_assoc, e_add]
  congr 2
  ring

theorem main (hNB : BoxB3.NormBound) (Cb G0 G1 : ℝ) (Y L A0 A1 A2 theta : ℝ) (psi : ℝ → ℝ)
    (g : ℝ → ℂ) (h : Hyp Cb G0 G1 Y L A0 A1 A2 theta psi g) :
    IsBound (W Y theta A1 A2 psi) (C1const Cb G0 G1 * Y * decay Y L A0) := by
  obtain ⟨hY, hL, hA0, hA1, hA2, hA12, hA1c, hA2c, hout, hgi, hrep, hG0, hG1⟩ := h
  have hYpos : 0 < Y := by linarith
  have hdecay := decay_eq (Y := Y) (A0 := A0) hL
  have hY4 : 4 * L ^ A0 < Y := four_lt hL hA0 hY hout
  have ht1 : 1 ≤ L ^ A0 := Real.one_le_rpow hL hA0.le
  set t := L ^ A0 with ht_def
  have htpos : 0 < t := by linarith
  have hCb : 0 < Cb := by nlinarith [mul_nonneg (sub_nonneg.2 hA1) (sub_nonneg.2 hA2)]
  have hH1 : 1 ≤ Real.log (2 * Y) := log_ge_one (by linarith)
  have hu0 : 0 ≤ Y ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg hYpos.le _
  have hdec0 : 0 ≤ decay Y L A0 := by
    rw [hdecay]
    have h1 : 0 ≤ t⁻¹ * Real.log (2 * Y) := mul_nonneg (inv_nonneg.2 htpos.le) (by linarith)
    have h2 : 0 ≤ Y ^ (-(1 / 10 : ℝ)) * Real.log (2 * Y) := mul_nonneg hu0 (by linarith)
    linarith
  -- the integrand family
  set M : ℝ → Matrix (R A1 A2) (R A1 A2) ℂ := fun v => Mxi (theta + v / Y) A1 A2 with hM_def
  have hMc : ∀ k l, Continuous (fun v => M v k l) := by
    intro k l
    simp only [hM_def, Mxi, BoxB3.e]
    fun_prop
  have hM1 : ∀ v k l, ‖M v k l‖ ≤ 1 := fun v k l => (norm_e _).le
  have hint : ∀ k l, Integrable (fun v => g v * M v k l) volume := fun k l =>
    hgi.mul_bdd (hMc k l).aestronglyMeasurable (Filter.Eventually.of_forall (fun v => hM1 v k l))
  -- the tail set
  set S : Set ℝ := {v : ℝ | t / 2 < |v|} with hS_def
  have hSm : MeasurableSet S := measurableSet_lt measurable_const measurable_abs
  have hW : W Y theta A1 A2 psi =
      (fun k l => ∫ v in Sᶜ, g v * M v k l) + (fun k l => ∫ v in S, g v * M v k l) := by
    rw [W_eq_integral hrep]
    funext k l
    show _ = (∫ v in Sᶜ, g v * M v k l) + (∫ v in S, g v * M v k l)
    rw [add_comm]
    exact (integral_add_compl hSm (hint k l)).symm
  have hβ : 0 ≤ 160 * (Cb + 1) * (Y * decay Y L A0) :=
    mul_nonneg (by linarith) (mul_nonneg hYpos.le hdec0)
  have hcore : IsBound (fun k l => ∫ v in Sᶜ, g v * M v k l)
      ((160 * (Cb + 1) * (Y * decay Y L A0)) * ∫ v in Sᶜ, ‖g v‖) := by
    apply isBound_integral g hgi.integrableOn M (fun k l => (hMc k l).aestronglyMeasurable) hM1 hβ
    rw [ae_restrict_iff' hSm.compl]
    refine Filter.Eventually.of_forall (fun v hv => ?_)
    have hv' : |v| ≤ t / 2 := by
      simp only [hS_def, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hv
      exact hv
    apply core_bound hNB hY hL hA0 hA1 hA2 hA12 hA1c hA2c hout
    have e1 : |theta + v / Y - theta| = |v| / Y := by
      rw [show theta + v / Y - theta = v / Y by ring, abs_div, abs_of_pos hYpos]
    rw [e1, show t / (2 * Y) = (t / 2) / Y by rw [div_div]]
    exact div_le_div_of_nonneg_right hv' hYpos.le
  have htail : IsBound (fun k l => ∫ v in S, g v * M v k l) ((9 * Cb * Y) * ∫ v in S, ‖g v‖) := by
    apply isBound_integral g hgi.integrableOn M (fun k l => (hMc k l).aestronglyMeasurable) hM1
      (by positivity)
    exact Filter.Eventually.of_forall (fun v => tail_bound _ hA1 hA2 hA12)
  rw [hW]
  refine Cln.isBound_mono (isBound_add hcore htail) ?_
  -- the scalar estimate
  have hI1 : ∫ v in Sᶜ, ‖g v‖ ≤ G0 :=
    (setIntegral_le_integral hgi.norm (Filter.Eventually.of_forall (fun v => norm_nonneg _))).trans hG0
  have hI2 : ∫ v in S, ‖g v‖ ≤ G1 / (t / 2) := hG1 (t / 2) (by linarith)
  have hG1nn : 0 ≤ G1 := by
    have h1 := hG1 1 one_pos
    have h2 : 0 ≤ ∫ v in {v : ℝ | 1 < |v|}, ‖g v‖ := integral_nonneg (fun v => norm_nonneg _)
    rw [div_one] at h1
    linarith
  have hB : 0 ≤ 9 * Cb * Y := by positivity
  have e1 := mul_le_mul_of_nonneg_left hI1 hβ
  have e2 := mul_le_mul_of_nonneg_left hI2 hB
  have hYdec : Y / t ≤ Y * decay Y L A0 := by
    rw [hdecay]
    have h1 : 0 ≤ Y * t⁻¹ * (Real.log (2 * Y) - 1) :=
      mul_nonneg (mul_nonneg hYpos.le (inv_nonneg.2 htpos.le)) (by linarith)
    have h2 : 0 ≤ Y * (Y ^ (-(1 / 10 : ℝ)) * Real.log (2 * Y)) :=
      mul_nonneg hYpos.le (mul_nonneg hu0 (by linarith))
    have h3 : Y * (t⁻¹ * Real.log (2 * Y) + Y ^ (-(1 / 10 : ℝ)) * Real.log (2 * Y)) - Y / t =
        Y * t⁻¹ * (Real.log (2 * Y) - 1) + Y * (Y ^ (-(1 / 10 : ℝ)) * Real.log (2 * Y)) := by
      ring
    linarith
  have e3 : 9 * Cb * Y * (G1 / (t / 2)) = 18 * (Cb * G1) * (Y / t) := by
    field_simp
    ring
  have e4 : 18 * (Cb * G1) * (Y / t) ≤ 18 * (Cb * G1) * (Y * decay Y L A0) :=
    mul_le_mul_of_nonneg_left hYdec (by positivity)
  have key : C1const Cb G0 G1 * Y * decay Y L A0 =
      160 * (Cb + 1) * (Y * decay Y L A0) * G0 + 18 * (Cb * G1) * (Y * decay Y L A0) := by
    unfold C1const
    ring
  rw [key]
  linarith [e1, e2, e3, e4]

/-- `CleanC1.C1`, the frozen statement of n10. -/
theorem c1 : CleanC1.C1 := C1_of_main main

end C1P332
end


-- 原模块 CleanC2
section
/-!
Finite Fourier compression for the paper 759-763.

RegDefs.lean is copied byte for byte from the closed Dirty stage:
cb2fcd4ea9c8d8120546fe2bd0b17f945d3266b68007031bb642064bdd46dc45.
The body of `e` is identical to BoxB3.e in frozen BoxB3.lean
5743648514bb3ed3f87957fccef1a3b7d54e15fa1625b91323a841f100812cd3.
Thus the two characters are definitionally equal when both modules are imported.

Statements and definitions only. No assertion here is a theorem.
The bound is explicitly nonnegative, including when S or the index type is empty.
Continuity is required only on the measurable integration set S.
All integrals use Lebesgue measure on the real line, without an extra normalizer.
-/

namespace CleanC2

open MeasureTheory Set
open scoped BigOperators

/-- `e(x) = exp(2 pi i x)`, with exactly the body of BoxB3.e. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

/-- Row frequency b, column frequency a: the sign is a - b. -/
noncomputable def phase (b a : ℤ) (θ : ℝ) : ℂ :=
  e (θ * ((a - b : ℤ) : ℝ))

/-- Finite compression of the Fourier multiplier 1_S F on R times W. -/
noncomputable def E {R : Type} (W : Finset ℤ) (S : Set ℝ)
    (F : ℝ → Matrix R R ℂ) : Matrix (R × W) (R × W) ℂ :=
  fun kb la => ∫ θ in S, F θ kb.1 la.1 * phase (kb.2 : ℤ) (la.2 : ℤ) θ

/-- A constant scalar identity and two distinct integer frequencies for normalization pins. -/
def oneFamily : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ _ => 1

def twoFreqs : Finset ℤ := {0, 1}

/-- Concrete normalization and sign pins; empty sets and zero families give the zero matrix.
The two-frequency identity pins off-diagonal orthogonality and unit total mass. -/
def DefsPins : Prop :=
  e 0 = 1 ∧ e (1 / 4) = Complex.I ∧ e (-1 / 4) = -Complex.I ∧
  phase 0 1 (1 / 4) = Complex.I ∧ phase 1 0 (1 / 4) = -Complex.I ∧
  (∀ (R : Type) (W : Finset ℤ) (F : ℝ → Matrix R R ℂ),
    E W ∅ F = 0) ∧
  (∀ (R : Type) (W : Finset ℤ) (S : Set ℝ),
    E W S (fun _ => (0 : Matrix R R ℂ)) = 0) ∧
  E twoFreqs (Ico 0 1) oneFamily =
    (1 : Matrix (Fin 1 × twoFreqs) (Fin 1 × twoFreqs) ℂ) ∧
  ¬ Reg.IsBound (0 : Matrix (Fin 1) (Fin 1) ℂ) (-1) ∧
  ¬ Reg.IsBound (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 / 2)

/-- The finite diagonalization bound. No nonemptiness hypothesis on R, W or S.
Entrywise continuity on S and the pointwise norm bound ensure integrability there. -/
def C2Bound : Prop :=
  ∀ (R : Type) [Fintype R] (W : Finset ℤ) (S : Set ℝ)
    (F : ℝ → Matrix R R ℂ) (M : ℝ),
    0 ≤ M →
    MeasurableSet S →
    S ⊆ Icc 0 1 →
    (∀ k l : R, ContinuousOn (fun θ : ℝ => F θ k l) S) →
    (∀ θ ∈ S, Reg.IsBound (F θ) M) →
    Reg.IsBound (E W S F) M

/-- C2 includes the closed pins specifying its character and compression. -/
def C2 : Prop := DefsPins ∧ C2Bound

/-- Explicit non-vacuity uses the single frequency 0 and the constant scalar identity. -/
def oneFreq : Finset ℤ := {0}

def C2NonVac : Prop :=
  (0 : ℝ) ≤ 1 ∧
  MeasurableSet (Ico (0 : ℝ) 1) ∧
  Ico (0 : ℝ) 1 ⊆ Icc 0 1 ∧
  (∀ k l : Fin 1, ContinuousOn (fun θ : ℝ => oneFamily θ k l) (Ico 0 1)) ∧
  (∀ θ ∈ Ico (0 : ℝ) 1, Reg.IsBound (oneFamily θ) 1) ∧
  volume (Ico (0 : ℝ) 1) = 1 ∧
  0 < volume (Ico (0 : ℝ) 1) ∧
  E oneFreq (Ico 0 1) oneFamily =
    (1 : Matrix (Fin 1 × oneFreq) (Fin 1 × oneFreq) ℂ) ∧
  E oneFreq (Ico 0 1) oneFamily ≠ 0

end CleanC2
end


-- 原模块 C2Char
section
namespace C2P
open CleanC2 MeasureTheory Set
open scoped BigOperators

lemma e_zero : e 0 = 1 := by simp [e]
lemma e_add (s t : ℝ) : e (s+t) = e s * e t := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]
lemma e_star (t : ℝ) : star (e t) = e (-t) := by
  simp [e, ← Complex.exp_conj, map_mul, map_ofNat]
lemma e_norm (t : ℝ) : ‖e t‖ = 1 := by simp [e, Complex.norm_exp]
lemma e_cont : Continuous e := by unfold e; fun_prop
lemma phase_cont (a b : ℤ) : Continuous (phase b a) := by
  unfold phase
  exact e_cont.comp (by fun_prop)
lemma phase_norm (a b : ℤ) (t : ℝ) : ‖phase b a t‖ = 1 := e_norm _
lemma phase_split (a b : ℤ) (t : ℝ) :
    phase b a t = star (e (t * (b : ℝ))) * e (t * (a : ℝ)) := by
  rw [e_star, ← e_add]
  unfold phase
  congr 1
  push_cast
  ring

lemma integral_char (n : ℤ) :
    (∫ t in Ico (0:ℝ) 1, e (t * (n:ℝ))) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n; simp [e_zero, integral_const, Real.volume_Ico]
  · rw [ite_eq_right hn, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have hc : (2 * (Real.pi:ℂ) * Complex.I * (n:ℂ)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast hn)
    have he : (fun t : ℝ => e (t * (n:ℝ))) =
        fun t : ℝ => Complex.exp ((2 * (Real.pi:ℂ) * Complex.I * (n:ℂ)) * (t:ℂ)) := by
      funext t; unfold e; push_cast; congr 1; ring
    rw [he, integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have htop : Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (n:ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I n using 1 <;> congr 1 <;> ring
    rw [htop]; simp
lemma integral_phase (a b : ℤ) :
    (∫ t in Ico (0:ℝ) 1, phase b a t) = if a = b then 1 else 0 := by
  simpa [phase, sub_eq_zero] using integral_char (a-b)

lemma integral_phase_Icc (a b : ℤ) :
    (∫ t in Icc (0:ℝ) 1, phase b a t) = if a = b then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact integral_phase a b

end C2P
end


-- 原模块 C2Parseval
section
namespace C2P
open CleanC2 MeasureTheory Set
open scoped BigOperators
noncomputable def synth (W : Finset ℤ) (x : W → ℂ) (t : ℝ) : ℂ :=
  ∑ a : W, x a * e (t * (a : ℤ))
lemma synth_cont (W : Finset ℤ) (x : W → ℂ) : Continuous (synth W x) := by
  unfold synth
  exact continuous_finsetSum _ (fun a _ => continuous_const.mul (e_cont.comp (by fun_prop)))
lemma continuous_integral_sum {ι : Type} [Fintype ι] (f : ι → ℝ → ℂ)
    (hc : ∀ i, Continuous (f i)) :
    (∫ t in Icc (0:ℝ) 1, ∑ i, f i t) = ∑ i, ∫ t in Icc (0:ℝ) 1, f i t :=
  integral_finsetSum _ (fun i _ => (hc i).continuousOn.integrableOn_Icc)
lemma normSq_complex (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  simpa only [starRingEnd_apply, Complex.ofReal_pow] using (Complex.mul_conj' z).symm
lemma parseval (W : Finset ℤ) (x : W → ℂ) :
    (∫ t in Icc (0:ℝ) 1, ‖synth W x t‖ ^ 2) = ∑ a : W, ‖x a‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have he (t : ℝ) : ((‖synth W x t‖ ^ 2:ℝ):ℂ) =
      ∑ b : W, ∑ a : W, (star (x b) * x a) * phase (b:ℤ) (a:ℤ) t := by
    rw [normSq_complex]
    simp only [synth, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro a ha
    rw [phase_split]
    ring
  simp_rw [he]
  have hterm (b a : W) : Continuous (fun t : ℝ => (star (x b) * x a) * phase (b:ℤ) (a:ℤ) t) :=
    continuous_const.mul (phase_cont _ _)
  rw [continuous_integral_sum (fun b t => ∑ a : W, (star (x b) * x a) * phase (b:ℤ) (a:ℤ) t)
    (fun b => continuous_finsetSum _ (fun a _ => hterm b a))]
  simp_rw [continuous_integral_sum (fun a t => (star (x _) * x a) * phase (_:ℤ) (a:ℤ) t)
    (fun a => hterm _ a)]
  simp_rw [integral_const_mul, integral_phase_Icc]
  have hval (a b : W) : ((a:ℤ) = (b:ℤ)) ↔ a = b := Subtype.val_inj
  simp only [hval]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast
  apply Finset.sum_congr rfl
  intro a ha
  simpa only [Complex.ofReal_pow] using (mul_comm (star (x a)) (x a)).trans (normSq_complex (x a)).symm
end C2P
end


-- 原模块 C2Entries
section
namespace C2P
open CleanC2 MeasureTheory Set Matrix
open scoped BigOperators

lemma entry_bound {R : Type} [Fintype R] {A : Matrix R R ℂ} {M : ℝ}
    (h : Reg.IsBound A M) (k l : R) : ‖A k l‖ ≤ M := by
  classical
  have hh := h.2 (Pi.single l 1)
  simp only [Matrix.mulVec_single, one_smul] at hh
  have hs : Reg.normSq (Pi.single l (1:ℂ)) = 1 := by simp [Reg.normSq, Pi.single_apply, apply_ite]
  have hcol : MulOpposite.op (1:ℂ) • A.col l = fun i => A i l := by
    ext i
    simp [Matrix.col, MulOpposite.op_one, one_smul]
  rw [hs, mul_one, hcol] at hh
  have hk : ‖A k l‖ ^ 2 ≤ Reg.normSq (fun i => A i l) :=
    (show ‖A k l‖ ^ 2 ≤ ∑ i, ‖A i l‖ ^ 2 from
      Finset.single_le_sum (fun i _ => sq_nonneg ‖A i l‖) (Finset.mem_univ k))
  nlinarith [h.1, norm_nonneg (A k l)]

lemma finite_volume {S : Set ℝ} (hS : S ⊆ Icc 0 1) : volume S < ⊤ :=
  lt_of_le_of_lt (measure_mono hS) (by simp)

lemma entry_integrable {R : Type} [Fintype R] {S : Set ℝ}
    {F : ℝ → Matrix R R ℂ} {M : ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1)
    (hc : ∀ k l, ContinuousOn (fun t => F t k l) S)
    (hF : ∀ t ∈ S, Reg.IsBound (F t) M) (k l : R) :
    IntegrableOn (fun t => F t k l) S := by
  apply IntegrableOn.of_bound (finite_volume hsub) ((hc k l).aestronglyMeasurable hS) M
  filter_upwards [ae_restrict_mem hS] with t ht
  exact entry_bound (hF t ht) k l

lemma entry_phase_integrable {R : Type} [Fintype R] {S : Set ℝ}
    {F : ℝ → Matrix R R ℂ} {M : ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1)
    (hc : ∀ k l, ContinuousOn (fun t => F t k l) S)
    (hF : ∀ t ∈ S, Reg.IsBound (F t) M) (k l : R) (a b : ℤ) :
    IntegrableOn (fun t => F t k l * phase b a t) S := by
  apply IntegrableOn.of_bound (finite_volume hsub)
    (((hc k l).mul (phase_cont a b).continuousOn).aestronglyMeasurable hS) M
  filter_upwards [ae_restrict_mem hS] with t ht
  simpa only [Pi.mul_apply, norm_mul, phase_norm, mul_one] using entry_bound (hF t ht) k l

lemma bilinear_bound {R : Type} [Fintype R] {A : Matrix R R ℂ} {M : ℝ}
    (h : Reg.IsBound A M) (x y : R → ℂ) :
    ‖star y ⬝ᵥ (A *ᵥ x)‖ ≤ M *
      ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖ *
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ R)‖ := by
  calc
    _ ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖ *
        ‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ R)‖ := Reg.norm_dot_le _ _
    _ ≤ ‖(WithLp.toLp 2 y : EuclideanSpace ℂ R)‖ *
        (M * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ R)‖) :=
      mul_le_mul_of_nonneg_left ((Reg.isBound_iff _ _ h.1).mp h x) (norm_nonneg _)
    _ = _ := by ring

end C2P
end


-- 原模块 C2Synthesis
section
namespace C2P
open CleanC2 MeasureTheory Set Matrix
open scoped BigOperators
noncomputable def poly {R : Type} (W : Finset ℤ) (x : R × W → ℂ) (t : ℝ) : R → ℂ :=
  fun k => synth W (fun a => x (k,a)) t
lemma poly_cont {R : Type} (W : Finset ℤ) (x : R × W → ℂ) (k : R) :
    Continuous (fun t => poly W x t k) := synth_cont _ _
lemma poly_energy_cont {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ) :
    Continuous (fun t => Reg.normSq (poly W x t)) := by
  unfold Reg.normSq
  exact continuous_finsetSum _ (fun k _ => (poly_cont W x k).norm.pow 2)
lemma poly_parseval {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ) :
    (∫ t in Icc (0:ℝ) 1, Reg.normSq (poly W x t)) = Reg.normSq x := by
  unfold Reg.normSq
  have hi (k : R) : IntegrableOn (fun t : ℝ => ‖poly W x t k‖ ^ 2) (Icc 0 1) :=
    ((poly_cont W x k).norm.pow 2).continuousOn.integrableOn_Icc
  rw [integral_finsetSum (μ := volume.restrict (Icc (0:ℝ) 1))
    (f := fun k : R => fun t : ℝ => ‖poly W x t k‖ ^ 2) _ (fun k _ => hi k)]
  simp only [poly, parseval]
  rw [Fintype.sum_prod_type]
lemma poly_energy_integrable {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ)
    {S : Set ℝ} (hsub : S ⊆ Icc 0 1) :
    IntegrableOn (fun t => Reg.normSq (poly W x t)) S :=
  ((poly_energy_cont W x).continuousOn.integrableOn_Icc).mono_set hsub
lemma poly_energy_le {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ)
    {S : Set ℝ} (hsub : S ⊆ Icc 0 1) :
    (∫ t in S, Reg.normSq (poly W x t)) ≤ Reg.normSq x := by
  rw [← poly_parseval W x]
  apply setIntegral_mono_set ((poly_energy_cont W x).continuousOn.integrableOn_Icc)
  · exact Filter.Eventually.of_forall (fun t => Reg.normSq_nonneg' _)
  · exact Filter.Eventually.of_forall (fun t ht => hsub ht)
lemma synth_bound (W : Finset ℤ) (x : W → ℂ) (t : ℝ) :
    ‖synth W x t‖ ≤ ∑ a : W, ‖x a‖ := by
  unfold synth
  calc _ ≤ ∑ a : W, ‖x a * e (t * (a:ℤ))‖ := norm_sum_le _ _
       _ = _ := by simp only [norm_mul, e_norm, mul_one]
end C2P
end


-- 原模块 C2L2
section
namespace C2P
open CleanC2 MeasureTheory Set
open scoped BigOperators

lemma inner_toLp {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ t, g t * star (f t) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t ht ht'
  simp [ht, ht', RCLike.inner_apply]

lemma norm_toLp_sq {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  calc
    ((‖hf.toLp f‖ ^ 2 : ℝ) : ℂ) = inner ℂ (hf.toLp f) (hf.toLp f) := by
      simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)).symm
    _ = ∫ t, f t * star (f t) ∂μ := inner_toLp hf hf
    _ = ((∫ t, ‖f t‖ ^ 2 ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t => by
        have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f t)
        simpa only [RCLike.inner_apply, starRingEnd_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using h)

noncomputable def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

lemma char_mem (n : ℤ) : MemLp (fun t : ℝ => e (t * (n:ℝ))) 2 unitMeasure := by
  letI : IsFiniteMeasure unitMeasure := by unfold unitMeasure; infer_instance
  apply MemLp.of_bound ((e_cont.comp (by fun_prop)).aestronglyMeasurable) 1
  exact Filter.Eventually.of_forall (fun t => by change ‖e (t * (n:ℝ))‖ ≤ 1; rw [e_norm])

noncomputable def charL2 (n : ℤ) : Lp ℂ 2 unitMeasure :=
  (char_mem n).toLp (fun t => e (t * (n:ℝ)))

lemma char_orthonormal : Orthonormal ℂ charL2 := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [charL2, charL2, inner_toLp]
  have heq : (fun t : ℝ => e (t * (j:ℝ)) * star (e (t * (i:ℝ)))) = phase i j := by
    funext t; rw [phase_split]; ring
  rw [heq]
  change (∫ t in Icc (0:ℝ) 1, phase i j t) = if i=j then 1 else 0
  rw [integral_phase_Icc]
  by_cases h : i=j
  · subst j; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma bessel_unit (W : Finset ℤ) {f : ℝ → ℂ} (hf : MemLp f 2 unitMeasure) :
    (∑ a ∈ W, ‖∫ t in Icc (0:ℝ) 1, f t * e (-(t * (a:ℝ)))‖ ^ 2) ≤
      ∫ t in Icc (0:ℝ) 1, ‖f t‖ ^ 2 := by
  have hh := char_orthonormal.sum_inner_products_le (hf.toLp f) (s := W)
  simp only [charL2, inner_toLp, e_star] at hh
  rw [norm_toLp_sq] at hh
  exact hh

lemma bessel (W : Finset ℤ) {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Icc 0 1) {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict S)) :
    (∑ a ∈ W, ‖∫ t in S, f t * e (-(t * (a:ℝ)))‖ ^ 2) ≤
      ∫ t in S, ‖f t‖ ^ 2 := by
  have hg : MemLp (S.indicator f) 2 unitMeasure :=
    MemLp.mono_measure Measure.restrict_le_self
      ((memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr hf)
  have hh := bessel_unit W hg
  have hint (g : ℝ → ℂ) :
      (∫ t in Icc (0:ℝ) 1, S.indicator g t) = ∫ t in S, g t := by
    rw [setIntegral_indicator hS, inter_eq_right.mpr hsub]
  have he : (∫ t in Icc (0:ℝ) 1, ‖S.indicator f t‖ ^ 2) = ∫ t in S, ‖f t‖ ^ 2 := by
    have hfun : (fun t => ‖S.indicator f t‖ ^ 2) = S.indicator (fun t => ‖f t‖ ^ 2) := by
      funext t; by_cases ht : t ∈ S <;> simp [ht]
    rw [hfun, setIntegral_indicator hS, inter_eq_right.mpr hsub]
  rw [he] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro a ha
  congr 2
  rw [← hint]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun t => by by_cases ht : t ∈ S <;> simp [ht])

end C2P
end


-- 原模块 C2Output
section
namespace C2P
open CleanC2 MeasureTheory Set Matrix
open scoped BigOperators

lemma memLp_on {S : Set ℝ} (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1)
    {f : ℝ → ℂ} (hc : ContinuousOn f S) (C : ℝ) (hC : ∀ t ∈ S, ‖f t‖ ≤ C) :
    MemLp f 2 (volume.restrict S) := by
  letI : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using finite_volume hsub⟩
  apply MemLp.of_bound (hc.aestronglyMeasurable hS) C
  filter_upwards [ae_restrict_mem hS] with t ht
  exact hC t ht

noncomputable def output {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ)
    (F : ℝ → Matrix R R ℂ) (t : ℝ) : R → ℂ := F t *ᵥ poly W x t

lemma output_mem {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ)
    {F : ℝ → Matrix R R ℂ} {S : Set ℝ} {M : ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1)
    (hc : ∀ k l, ContinuousOn (fun t => F t k l) S)
    (hF : ∀ t ∈ S, Reg.IsBound (F t) M) (k : R) :
    MemLp (fun t => output W x F t k) 2 (volume.restrict S) := by
  classical
  unfold output Matrix.mulVec dotProduct
  apply memLp_finsetSum
  intro l hl
  apply memLp_on hS hsub ((hc k l).mul (poly_cont W x l).continuousOn)
    (M * ∑ a : W, ‖x (l,a)‖)
  intro t ht
  change ‖F t k l * poly W x t l‖ ≤ _
  rw [norm_mul]
  apply mul_le_mul (entry_bound (hF t ht) k l) (synth_bound W (fun a => x (l,a)) t)
    (norm_nonneg _) (hF t ht).1

lemma output_expand {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ)
    (F : ℝ → Matrix R R ℂ) (t : ℝ) (k : R) (b : ℤ) :
    output W x F t k * e (-(t * (b:ℝ))) =
      ∑ la : R × W, (F t k la.1 * phase b (la.2:ℤ) t) * x la := by
  classical
  simp only [output, Matrix.mulVec, dotProduct, poly, synth, Fintype.sum_prod_type,
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l hl
  apply Finset.sum_congr rfl
  intro a ha
  rw [phase_split, e_star]
  ring

lemma E_mul {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ)
    {F : ℝ → Matrix R R ℂ} {S : Set ℝ} {M : ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1)
    (hc : ∀ k l, ContinuousOn (fun t => F t k l) S)
    (hF : ∀ t ∈ S, Reg.IsBound (F t) M) (k : R) (b : W) :
    (E W S F *ᵥ x) (k,b) =
      ∫ t in S, output W x F t k * e (-(t * (b:ℤ))) := by
  classical
  simp_rw [output_expand]
  rw [integral_finsetSum _ (fun la _ =>
    (entry_phase_integrable hS hsub hc hF k la.1 (la.2:ℤ) (b:ℤ)).mul_const (x la))]
  simp only [integral_mul_const, Matrix.mulVec, dotProduct, E]

lemma output_sq_integrable {R : Type} [Fintype R] (W : Finset ℤ) (x : R × W → ℂ)
    {F : ℝ → Matrix R R ℂ} {S : Set ℝ} {M : ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1)
    (hc : ∀ k l, ContinuousOn (fun t => F t k l) S)
    (hF : ∀ t ∈ S, Reg.IsBound (F t) M) (k : R) :
    IntegrableOn (fun t => ‖output W x F t k‖ ^ 2) S :=
  (memLp_two_iff_integrable_sq_norm (output_mem W x hS hsub hc hF k).aestronglyMeasurable).mp
    (output_mem W x hS hsub hc hF k)

end C2P
end


-- 原模块 C2Pins
section
namespace C2P
open CleanC2 MeasureTheory Set Matrix
open scoped BigOperators
lemma e_quarter : e (1/4) = Complex.I := by
  unfold e
  convert Complex.exp_pi_div_two_mul_I using 1
  push_cast
  ring
lemma e_neg_quarter : e (-1/4) = -Complex.I := by
  have h := e_star (1/4)
  rw [e_quarter] at h
  norm_num at h ⊢
  exact h.symm
lemma E_empty (R : Type) (W : Finset ℤ) (F : ℝ → Matrix R R ℂ) : E W ∅ F = 0 := by
  ext x y; simp [E]
lemma E_zero (R : Type) (W : Finset ℤ) (S : Set ℝ) :
    E W S (fun _ => (0 : Matrix R R ℂ)) = 0 := by
  ext x y; simp [E]
lemma E_one (W : Finset ℤ) :
    E W (Ico 0 1) oneFamily = (1 : Matrix (Fin 1 × W) (Fin 1 × W) ℂ) := by
  classical
  ext ⟨k,b⟩ ⟨l,a⟩
  simp only [E, oneFamily, one_mul, integral_phase, Matrix.one_apply]
  have hkl : k = l := Subsingleton.elim _ _
  subst l
  congr 1
  simp only [Prod.mk.injEq, true_and, Subtype.val_inj, eq_comm]
lemma one_bound (t : ℝ) : Reg.IsBound (oneFamily t) 1 := by
  have h : oneFamily t = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by ext i j; change (1:ℂ) = if i=j then 1 else 0; rw [ite_eq_left (Subsingleton.elim i j)]
  rw [h]
  exact ⟨by norm_num, fun x => by simp⟩
lemma nonvac : C2NonVac := by
  refine ⟨by norm_num, measurableSet_Ico, Ico_subset_Icc_self,
    fun k l => continuousOn_const, fun t ht => one_bound t,
    by simp, by simp, E_one oneFreq, ?_⟩
  rw [E_one]
  intro h
  have hh := congrFun (congrFun h (0, ⟨0, by simp [oneFreq]⟩)) (0, ⟨0, by simp [oneFreq]⟩)
  simpa using hh
lemma pins : DefsPins := by
  refine ⟨e_zero, e_quarter, e_neg_quarter, ?_, ?_, E_empty, E_zero, E_one twoFreqs, ?_, ?_⟩
  · simpa [phase] using e_quarter
  · unfold phase
    norm_num
    have h := e_neg_quarter
    norm_num at h
    exact h
  · intro h; linarith [h.1]
  · intro h
    have hh := h.2 (fun _ => 1)
    norm_num [Reg.normSq] at hh
end C2P
end


-- 原模块 C2Proof
section
namespace C2P
open CleanC2 MeasureTheory Set Matrix
open scoped BigOperators

theorem bound : C2Bound := by
  intro R _ W S F M hM hS hsub hc hF
  classical
  refine ⟨hM, fun x => ?_⟩
  have hsq (k : R) := output_sq_integrable W x hS hsub hc hF k
  have ho : IntegrableOn (fun t => Reg.normSq (output W x F t)) S := by
    unfold Reg.normSq
    exact integrable_finsetSum _ (fun k _ => hsq k)
  have hb (k : R) :
      (∑ b : W, ‖∫ t in S, output W x F t k * e (-(t * (b:ℤ)))‖ ^ 2) ≤
        ∫ t in S, ‖output W x F t k‖ ^ 2 := by
    rw [Finset.sum_coe_sort W
      (fun b : ℤ => ‖∫ t in S, output W x F t k * e (-(t * (b:ℝ)))‖ ^ 2)]
    exact bessel W hS hsub (output_mem W x hS hsub hc hF k)
  calc
    Reg.normSq (E W S F *ᵥ x) =
        ∑ k : R, ∑ b : W, ‖∫ t in S, output W x F t k * e (-(t * (b:ℤ)))‖ ^ 2 := by
      unfold Reg.normSq
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro b hb
      rw [E_mul W x hS hsub hc hF]
    _ ≤ ∑ k : R, ∫ t in S, ‖output W x F t k‖ ^ 2 :=
      Finset.sum_le_sum (fun k _ => hb k)
    _ = ∫ t in S, Reg.normSq (output W x F t) := by
      unfold Reg.normSq
      exact (integral_finsetSum _ (fun k _ => hsq k)).symm
    _ ≤ ∫ t in S, M ^ 2 * Reg.normSq (poly W x t) := by
      apply integral_mono_ae ho ((poly_energy_integrable W x hsub).const_mul (M^2))
      filter_upwards [ae_restrict_mem hS] with t ht
      exact (hF t ht).2 (poly W x t)
    _ = M ^ 2 * ∫ t in S, Reg.normSq (poly W x t) := integral_const_mul _ _
    _ ≤ M ^ 2 * Reg.normSq x := mul_le_mul_of_nonneg_left (poly_energy_le W x hsub) (sq_nonneg _)

theorem main : C2 := ⟨pins, bound⟩

theorem bilinear_E {R : Type} [Fintype R] (W : Finset ℤ) (S : Set ℝ)
    (F : ℝ → Matrix R R ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hS : MeasurableSet S) (hsub : S ⊆ Icc 0 1)
    (hc : ∀ k l, ContinuousOn (fun t => F t k l) S)
    (hF : ∀ t ∈ S, Reg.IsBound (F t) M) (x y : R × W → ℂ) :
    ‖star y ⬝ᵥ (E W S F *ᵥ x)‖ ≤ M *
      ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (R × W))‖ *
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (R × W))‖ :=
  bilinear_bound (bound R W S F M hM hS hsub hc hF) x y

end C2P
end


-- 原模块 CleanDefs
section
/-!
# Frozen shared definitions for C3 of Clean (lem:clean, the paper lines 736-772)

Imports Box's frozen `BoxDefs` (sha256 7c28042d...), which imports Dirty's
`DirtyDefs` (760cc6d8...), `DirtyGen` (dffee1ae...), `CountDefs` (fa53b88b...) and Core's
`RegDefs` (cb2fcd4e...), all byte-identical. Only definitions and closed pins; no proofs.

* `Nmat D AAA` : the matrix on all states of line 742,
 `N(s,t) = AAA(s,t) ∏_{q ∈ G \ G'} n_q^{-1/2} ∏_{q ∈ G' \ G} n_q^{-1/2}` (`n_q = q + 1`). For joined
 `s, t` the two products are `∏_i ((a_i+1)(b_i+1))^{-1/2}`, so for the paper's `AAA` this is the matrix
 `(J+1)^{-K} √(m(a)m(b)) 1_good 1_good Ψ` of line 742.
* `IsShared D H` : `H` meets every band in exactly `J` sites (a possible `G ∩ G'` of joined states).
* `Above D H` : the states `s = (z, G)` with `H ⊆ G` (for a shared `H`: `G = H ∪ {b_1, …, b_K}`).
* `TH D AAA H` : the block of the paper's `T` at the shared entries `H` (line 747), in unordered form:
 `(J+1)^K N(s,t)` when `G ∩ G' = H`, and `0` otherwise. (The paper's ordered lists and isometry `U`
 reach the same blocks: the `J!^K` orderings of the shared entries cancel.)
* `Tenl X k H` : the paper's `T^enl` at `H` (line 747): the entries of `TH` with the requirement
 `a_i ≠ b_i` (i.e. `G ∩ G' = H`) dropped, `D = ∏ H`, `a = ∏ (G' \ H)`, `b = ∏ (G \ H)`.
* `boxR A A'` : the box `{k ∈ ℤ² : |k_1| ≤ A, |k_2| ≤ A'}` of (eq:box).
* `E0 k A A' ε W` : the operator `E_0` of line 760 on `boxR A A' × W`, `W` a finite set of integers, with
 the raw-minus-comparison bracket of (eq:kernel) in place of the integral over `T \ M_1`.
* `PsiRep ψ g G0 G1` : the representation of `ψ_1` (the hypothesis of C1).
* `Ct`, `Cone`, `Cschur`, `Cclean` : the explicit constants of the C3 chain.
-/

namespace Clean

open Reg Matrix

/-- The matrix on all states (line 742): `N(s,t) = AAA(s,t) ∏_{q ∈ G\G'} ⟨l|0⟩ ∏_{q ∈ G'\G} ⟨l|0⟩`,
`⟨l|0⟩ = n_q^{-1/2}` (`Reg.ov`). -/
noncomputable def Nmat (D : Setup) (AAA : Matrix (State D) (State D) ℂ) :
    Matrix (State D) (State D) ℂ := fun s t =>
  AAA s t * (∏ p ∈ grp s \ grp t, ov D p) * (∏ p ∈ grp t \ grp s, ov D p)

/-- `H` meets every band in exactly `J` sites (lines 661, 747): the shared entries of a joined pair. -/
def IsShared (D : Setup) (H : Finset D.S) : Prop :=
  ∀ i : Fin D.K, (H.filter (fun p => D.band p = i)).card = D.J

/-- The states `(z, G)` with `H ⊆ G`. -/
abbrev Above (D : Setup) (H : Finset D.S) : Type := {s : State D // H ⊆ grp s}

/-- The block of `T` at the shared entries `H` (line 747), unordered form:
`(J+1)^K N(s,t)` if `G ∩ G' = H`, else `0`. -/
noncomputable def TH (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (H : Finset D.S) :
    Matrix (Above D H) (Above D H) ℂ := fun s t =>
  if grp s.1 ∩ grp t.1 = H then ((D.J : ℂ) + 1) ^ D.K * Nmat D AAA s.1 t.1 else 0

/-- The product of the primes of a set of sites. -/
noncomputable def prodS (X : Dirty.Data) (A : Finset (Dirty.setup X).S) : ℕ :=
  ∏ q ∈ A, Dirty.val (X := X) q

open Classical in
/-- `T^enl` at the shared entries `H` (line 747): for `s = (z,G) ⊇ H` and `t = (z',G') ⊇ H`,
`1_good(s) 1_good(t) ∏_i V_i^{-1} ∏_{q ∈ G\H} n_q^{-1/2} ∏_{q ∈ G'\H} n_q^{-1/2} Ψ(z, z'; ∏H, ∏(G'\H), ∏(G\H))`,
without the requirement `G ∩ G' = H` (the paper's `a_i ≠ b_i`). -/
noncomputable def Tenl (X : Dirty.Data) (k : Dirty.Kern) (H : Finset (Dirty.setup X).S) :
    Matrix (Above (Dirty.setup X) H) (Above (Dirty.setup X) H) ℂ := fun s t =>
  (if Dirty.Good X k s.1 ∧ Dirty.Good X k t.1 then 1 else 0) *
    ((∏ i : Fin X.K, (Dirty.Vb X i)⁻¹ : ℝ) : ℂ) *
    (∏ p ∈ grp s.1 \ H, ov (Dirty.setup X) p) * (∏ p ∈ grp t.1 \ H, ov (Dirty.setup X) p) *
    Dirty.Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H)) (prodS X (grp s.1 \ H))

/-- The box `R = {k ∈ ℤ² : |k_1| ≤ A, |k_2| ≤ A'}` of (eq:box); empty if `A < 0` or `A' < 0`. -/
noncomputable def boxR (A A' : ℝ) : Finset Count.Vec :=
  Finset.Icc (-⌊A⌋) ⌊A⌋ ×ˢ Finset.Icc (-⌊A'⌋) ⌊A'⌋

/-- `E_0` of line 760 on `R × W`, entry from `(l, a)` to `(κ, b)`:
`Y^{-1} ψ_1(ε det(κ,l)/Y) (1_{n = 0} - cmp n)` with `n = ε det(κ,l) - b + a`. For the paper's
`cmp = cmpM1`, `1_{n=0} - cmp n = ∫_{[0,1) \ M_1} e(θ n) dθ`. At `Y = 0` every entry is `0` (pinned). -/
noncomputable def E0 (k : Dirty.Kern) (A A' : ℝ) (ε : ℤ) (W : Finset ℤ) :
    Matrix (boxR A A' × W) (boxR A A' × W) ℂ := fun x y =>
  ((k.Y⁻¹ * k.ψ1 (((ε * Count.det x.1.1 y.1.1 : ℤ) : ℝ) / k.Y) : ℝ) : ℂ) *
    ((if ε * Count.det x.1.1 y.1.1 - x.2.1 + y.2.1 = 0 then 1 else 0) -
      k.cmp (ε * Count.det x.1.1 y.1.1 - x.2.1 + y.2.1))

/-- The representation of `ψ_1` (the hypothesis of C1): `g` is integrable,
`ψ_1(s) = ∫ g(v) e(vs) dv` for every real `s` (`e(x) = exp(2πix)`), `∫ |g| ≤ G_0`, and
`∫_{|v| > V} |g| ≤ G_1 / V` for every `V > 0`. -/
def PsiRep (ψ : ℝ → ℝ) (g : ℝ → ℂ) (G0 G1 : ℝ) : Prop :=
  MeasureTheory.Integrable g ∧
  (∀ s : ℝ, ((ψ s : ℝ) : ℂ) =
    ∫ v : ℝ, g v * Complex.exp (2 * Real.pi * Complex.I * ((v * s : ℝ) : ℂ))) ∧
  (∫ v : ℝ, ‖g v‖) ≤ G0 ∧
  (∀ V : ℝ, 0 < V → (∫ v in {v : ℝ | V < |v|}, ‖g v‖) ≤ G1 / V)

/-- The strip constant: for `ψ_1` vanishing outside `[-T_0, T_0]`, the positions of an interacting pair of
intervals of `z_2/τ(z)` of length `(512|T_0|+1) d_0 Y` lie within `Ct T_0 · Y` of a chosen `z_*` in the
coordinate `det(z_*, z)/D`. -/
noncomputable def Ct (T0 : ℝ) : ℝ := 512 * (512 * |T0| + 1)

/-- The box constant fed to the Fourier core: `C_b = Box.boxConstant (Ct T_0) = 4 (Ct T_0 + 16)^2`. -/
noncomputable def Cb (T0 : ℝ) : ℝ := Box.boxConstant (Ct T0)

/-- The constant of the Fourier core consumed by C3 (dominates the candidate `160 (C_b+1) G_0 + 18 C_b G_1`
recorded on n1 for C1, for `C_b, G_0, G_1 ≥ 0`). -/
noncomputable def Cone (Cb G0 G1 : ℝ) : ℝ := 1000 * (Cb + 1) * (G0 + G1)

/-- The constant of the Schur bound for `T^enl - T` (line 771). -/
noncomputable def Cschur (K : ℕ) (v0 ηm ψm T0 : ℝ) : ℝ :=
  64 * (K : ℝ) * (2 * |T0| + 1) * ηm ^ 2 * ψm * v0⁻¹

/-- The constant of C3: `3 η_m² v_0^{-K} Cone (Cb T_0) G_0 G_1 + Cschur K v_0 η_m ψ_m T_0`. It depends only
on `K, v_0, η_m, ψ_m, T_0, G_0, G_1`. -/
noncomputable def Cclean (K : ℕ) (v0 ηm ψm T0 G0 G1 : ℝ) : ℝ :=
  3 * ηm ^ 2 * (v0⁻¹) ^ K * Cone (Cb T0) G0 G1 + Cschur K v0 ηm ψm T0

/-- A `Kern` for the `E0` pins: `Y = 2`, `ψ_1 = 1`, `cmp n = n`. -/
noncomputable def pinKern : Dirty.Kern where
  Y := 2
  d0 := 1
  η := fun _ => 1
  ψ1 := fun _ => 1
  cmp := fun n => (n : ℂ)

/-- The same with `Y = 0`. -/
noncomputable def pinKern0 : Dirty.Kern where
  Y := 0
  d0 := 1
  η := fun _ => 1
  ψ1 := fun _ => 1
  cmp := fun n => (n : ℂ)

/-- Pins.
(a) `Nmat` on `Reg.tiny` (`n_p = 3`): the factor is `1/3` when `G ≠ G'` and `1` when `G = G'`;
(b) `IsShared` on `Reg.tiny` (`J = 0`): only `∅`; every state lies above `∅`;
(c) `TH` on `Reg.tiny` at `H = ∅`: `N(s,t)` if `G ∩ G' = ∅`, else `0` (`(J+1)^K = 1`);
(d) `Tenl` equals `TH` of the paper's `AAA` on the pairs with `G ∩ G' = H`, for every shared `H`, and
 vanishes when `D = ∏ H` is outside `[d_0, 2 d_0)`;
(e) `boxR`: membership for all real sizes; `boxR 1 (3/2)` has 9 points, `boxR (-1/2) 5` none;
(f) `E0` at three entries, its sign `ε`, and `Y = 0`;
(g) `PsiRep` holds for `ψ = 0, g = 0` and fails for `ψ = 1, g = 0`;
(h) the constants at sample values. -/
def DefsPins : Prop :=
  (∀ (AAA : Matrix (State tiny) (State tiny) ℂ) (s t : State tiny),
    Nmat tiny AAA s t = if grp s = grp t then AAA s t else AAA s t * (1 / 3)) ∧
  (∀ H : Finset tiny.S, IsShared tiny H ↔ H = ∅) ∧
  Fintype.card (Above tiny ∅) = 4 ∧
  (∀ (AAA : Matrix (State tiny) (State tiny) ℂ) (s t : Above tiny ∅),
    TH tiny AAA ∅ s t = if grp s.1 ∩ grp t.1 = ∅ then Nmat tiny AAA s.1 t.1 else 0) ∧
  (∀ (X : Dirty.Data) (k : Dirty.Kern) (H : Finset (Dirty.setup X).S) (s t : Above (Dirty.setup X) H),
    IsShared (Dirty.setup X) H → grp s.1 ∩ grp t.1 = H →
      Tenl X k H s t =
        TH (Dirty.setup X) (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k)) H s t) ∧
  (∀ (X : Dirty.Data) (k : Dirty.Kern) (H : Finset (Dirty.setup X).S) (s t : Above (Dirty.setup X) H),
    ¬ (k.d0 ≤ (prodS X H : ℝ) ∧ (prodS X H : ℝ) < 2 * k.d0) → Tenl X k H s t = 0) ∧
  (∀ (A A' : ℝ) (κ : Count.Vec), κ ∈ boxR A A' ↔ |(κ.1 : ℝ)| ≤ A ∧ |(κ.2 : ℝ)| ≤ A') ∧
  (boxR 1 (3 / 2)).card = 9 ∧ (boxR (-1 / 2) 5).card = 0 ∧
  (∀ (x y : boxR 1 1 × ({0, 3} : Finset ℤ)),
    x.1.1 = (1, 0) → y.1.1 = (0, 1) → x.2.1 = 0 → y.2.1 = 0 →
      E0 pinKern 1 1 1 {0, 3} x y = -(1 / 2 : ℂ) ∧ E0 pinKern 1 1 (-1) {0, 3} x y = 1 / 2) ∧
  (∀ (x y : boxR 1 1 × ({0, 3} : Finset ℤ)),
    x.1.1 = (1, 0) → y.1.1 = (0, 1) → x.2.1 = 3 → y.2.1 = 0 →
      E0 pinKern 1 1 1 {0, 3} x y = 1) ∧
  (∀ (x y : boxR 1 1 × ({0, 3} : Finset ℤ)), E0 pinKern0 1 1 1 {0, 3} x y = 0) ∧
  PsiRep (fun _ => 0) (fun _ => 0) 0 0 ∧
  (∀ G0 G1 : ℝ, ¬ PsiRep (fun _ => 1) (fun _ => 0) G0 G1) ∧
  Ct 0 = 512 ∧ Ct (-1) = 262656 ∧ Cb 0 = 1115136 ∧ Cone 1 2 3 = 10000 ∧
  Cschur 2 (1 / 2) 1 1 1 = 768 ∧ Cschur 0 1 1 1 0 = 0 ∧
  Cclean 0 1 1 1 0 0 0 = 0 ∧ Cclean 1 (1 / 2) 1 1 0 1 0 = 6 * (1000 * 1115137) + 128

end Clean
end


-- 原模块 CleanC3
section
/-!
# C3 of Clean: lem:clean on the paper's data (the paper lines 736-772), frozen statements.

Imports `CleanDefs` and the byte-identical `CountT1.lean` (Dirty n4), `BoxB1.lean`
(Box n9) and `BoxB3.lean` (Box n15; n7 here). Their closed statements `Count.T1`
((eq:count), lines 650-653), `Box.B1` ((eq:box), lines 749-756) and `BoxB3.NormBound` (line 767, the
named hypothesis of C1) are named hypotheses of `C3`. No proofs.

`C3`: for every `X : Dirty.Data`, every `k : Dirty.Kern` with the paper's comparison coefficient
`k.cmp = Dirty.cmpM1 L A0 k.Y`, the hypotheses of the goal, and every `B : ℕ`,
`IsBound (M_B^{∅,∅}) (Cclean (L^{-A_0} log 2Y + Y^{-0.1} log 2Y + (1 + L^{3A_0}) f^{-1}))` with `Y = k.Y` and
`Cclean = Clean.Cclean K v_0 η_m ψ_m T_0 G_0 G_1` (CleanDefs), fixed before the data.

`C3NonVac`: an instance with `k.cmp = cmpM1` and `good = Good X k` where every hypothesis of `C3` holds and
`M_B^{∅,∅}` is nonzero.
-/

namespace Clean

open Reg Matrix

/-- C3, lem:clean (line 738) on the paper's data. -/
def C3 : Prop :=
  Count.T1 → Box.B1 → BoxB3.NormBound →
  ∀ (X : Dirty.Data) (k : Dirty.Kern) (L A0 f v0 ηm ψm T0 G0 G1 : ℝ) (g : ℝ → ℂ),
    k.cmp = Dirty.cmpM1 L A0 k.Y →
    Dirty.BandHyp X → 0 < v0 → (∀ i, v0 ≤ Dirty.Vb X i) → 1 ≤ f → (∀ i, Real.log f ≤ X.w i) →
    (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → 1 ≤ k.Y →
    1 ≤ L → 0 < A0 →
    (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) →
    (∀ x, T0 < |x| → k.ψ1 x = 0) →
    PsiRep k.ψ1 g G0 G1 →
    ∀ B : ℕ,
      IsBound (MB (Dirty.setup X) (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k)) ∅ ∅ B)
        (Cclean X.K v0 ηm ψm T0 G0 G1 *
          (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y) +
            (1 + L ^ (3 * A0)) * f⁻¹))

/-- Non-vacuity of C3: every hypothesis of `C3` holds, with the paper's `cmpM1` and `Good`, and
`M_B^{∅,∅}` is nonzero. -/
def C3NonVac : Prop :=
  ∃ (X : Dirty.Data) (k : Dirty.Kern) (L A0 f v0 ηm ψm T0 G0 G1 : ℝ) (g : ℝ → ℂ) (B : ℕ),
    k.cmp = Dirty.cmpM1 L A0 k.Y ∧
    Dirty.BandHyp X ∧ 0 < v0 ∧ (∀ i, v0 ≤ Dirty.Vb X i) ∧ 1 ≤ f ∧ (∀ i, Real.log f ≤ X.w i) ∧
    (∀ x, |k.η x| ≤ ηm) ∧ (∀ x, |k.ψ1 x| ≤ ψm) ∧ 1 ≤ k.Y ∧
    1 ≤ L ∧ 0 < A0 ∧
    (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) ∧
    (∀ x, T0 < |x| → k.ψ1 x = 0) ∧
    PsiRep k.ψ1 g G0 G1 ∧
    MB (Dirty.setup X) (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k)) ∅ ∅ B ≠ 0

end Clean
end


-- 原模块 CleanPieces
section
/-!
# Pieces of C3 (lem:clean, the paper lines 736-772), frozen statements; no proofs.

Imports `CleanDefs` and the byte-identical `CountT1.lean` (Dirty n4, sha256 b7b849da...),
`BoxB1.lean` (Box n9, sha256 281b4ec5...) and `BoxB3.lean` (Box n15, sha256 57436485...,
here n7), whose closed statements `Count.T1`, `Box.B1` and `BoxB3.NormBound` appear as named hypotheses
(`BoxB3.NormBound` only because C1, `CleanC1.C1` of n10, assumes it).

Chain (see the statement map): `Compress` reduces `M_B^{∅,∅}` to the matrix `N` on all states;
`SharedDecomp` reduces `N` to the blocks `TH` at the shared entries `H`; `TH = Tenl - (Tenl - TH)`, with
`EnlErr` for `Tenl - TH` (fed by `CmpBound`) and `BlockRed` for `Tenl` (fed by `E0Bound`, which comes from
C1, C2 and `CmpIdent`); `BoundOps` does the arithmetic.
-/

namespace Clean

open Reg Matrix

/-- Two facts about `Reg.IsBound`: the triangle inequality for a difference, and monotonicity in the bound. -/
def BoundOps : Prop :=
  (∀ (m n : Type) [Fintype m] [Fintype n] (A B : Matrix m n ℂ) (c1 c2 : ℝ),
    IsBound A c1 → IsBound B c2 → IsBound (A - B) (c1 + c2)) ∧
  (∀ (m n : Type) [Fintype m] [Fintype n] (A : Matrix m n ℂ) (c1 c2 : ℝ),
    IsBound A c1 → c1 ≤ c2 → IsBound A c2)

/-- P1, compression (lines 741-745), for every `Reg.Setup` and every `AAA`: `M^{∅,∅}` preserves `(E, λ)`
and on each `(E, λ)` it is the restriction of `N` to the states whose `G` avoids `E`; so a bound for `N`
bounds `M_B^{∅,∅}` for every `B`. -/
def Compress : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (B : ℕ) (c : ℝ),
    IsBound (Nmat D AAA) c → IsBound (MB D AAA ∅ ∅ B) c

/-- P2, the shared entries (line 747, unordered form), for every `Reg.Setup` and every `AAA` vanishing off
joined pairs: `N = (J+1)^{-K} ∑_H ι_H TH_H ι_H^*` over the shared sets `H`, and every state lies above
exactly `(J+1)^K` of them; so a common bound for the blocks `TH_H` bounds `N`. -/
def SharedDecomp : Prop :=
  ∀ (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (M : ℝ),
    0 ≤ M → JoinedSupport D AAA →
    (∀ H : Finset D.S, IsShared D H → IsBound (TH D AAA H) M) →
    IsBound (Nmat D AAA) M

/-- P3, the enlargement error (line 771): `‖T^enl - T‖ ≤ 64 K (2|T_0|+1) η_m² ψ_m v_0^{-1} (1 + L^{3A_0}) f^{-1}`
at every shared `H`, by the weighted Schur test with weight `√m(b)`, (eq:count), `∑_p ν_i(p) ≤ 1` and
`ν_i(p) < 1/(v_0 f)`. The comparison coefficient enters only through `|cmp n| ≤ 4 L^{3A_0}/Y`. -/
def EnlErr : Prop :=
  Count.T1 →
  ∀ (X : Dirty.Data) (k : Dirty.Kern) (L A0 f v0 ηm ψm T0 : ℝ) (H : Finset (Dirty.setup X).S),
    Dirty.BandHyp X → 0 < v0 → (∀ i, v0 ≤ Dirty.Vb X i) → 1 ≤ f → (∀ i, Real.log f ≤ X.w i) →
    (∀ x, |k.η x| ≤ ηm) → (∀ x, |k.ψ1 x| ≤ ψm) → 1 ≤ k.Y →
    (∀ x, T0 < |x| → k.ψ1 x = 0) →
    (∀ n : ℤ, ‖k.cmp n‖ ≤ 4 * L ^ (3 * A0) / k.Y) →
    IsShared (Dirty.setup X) H →
    IsBound (Tenl X k H -
        TH (Dirty.setup X) (Dirty.AAAof (Dirty.setup X) (Dirty.Good X k) (Dirty.kPsi X k)) H)
      (Cschur X.K v0 ηm ψm T0 * (1 + L ^ (3 * A0)) * f⁻¹)

/-- P4a, the measure of `M_1` (line 642): `|∫_{M_1} e(θn) dθ| ≤ |M_1| ≤ 4 L^{3A_0}/Y`. -/
def CmpBound : Prop :=
  ∀ (L A0 Y : ℝ) (n : ℤ), 1 ≤ L → 0 < A0 → 1 ≤ Y →
    ‖Dirty.cmpM1 L A0 Y n‖ ≤ 4 * L ^ (3 * A0) / Y

/-- P4b, raw minus comparison (line 757): `1_{n=0} - ∫_{M_1} e(θn) dθ = ∫_{[0,1) \ M_1} e(θn) dθ`. -/
def CmpIdent : Prop :=
  ∀ (L A0 Y : ℝ) (n : ℤ),
    (if n = 0 then (1 : ℂ) else 0) - Dirty.cmpM1 L A0 Y n =
      ∫ θ in Set.Ico (0 : ℝ) 1 \ Dirty.M1 L A0 Y,
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))

/-- P5, the block reduction (lines 749-758): at every shared `H`, `T^enl` is block-sparse over the classes
(interval of `z_2/τ(z)` of length `(512|T_0|+1) d_0 Y`, lines `[z]_p` at `p ∣ ∏ H`), each class meeting at
most 3 others; each block is, through `z = B_D k` from `Box.B1` with `Ct T_0`, a compression of
`(d_0/D) diag(μ) E_0 diag(μ')` with `|μ| ≤ η_m v_0^{-K/2}`. So a bound `M` for every `E_0` on the boxes of
`Box.B1` (constant `Cb T_0`), both signs `ε` and every finite `W`, gives `‖T^enl‖ ≤ 3 η_m² v_0^{-K} M`. -/
def BlockRed : Prop :=
  Box.B1 →
  ∀ (X : Dirty.Data) (k : Dirty.Kern) (v0 ηm T0 M : ℝ) (H : Finset (Dirty.setup X).S),
    Dirty.BandHyp X → 0 < v0 → (∀ i, v0 ≤ Dirty.Vb X i) →
    (∀ x, |k.η x| ≤ ηm) → (∀ x, (x < 1 ∨ 4 < x) → k.η x = 0) →
    (∀ x, T0 < |x| → k.ψ1 x = 0) → 1 ≤ k.Y → 0 ≤ M →
    IsShared (Dirty.setup X) H →
    (∀ (A A' : ℝ) (ε : ℤ) (W : Finset ℤ), 1 ≤ A → 1 ≤ A' →
      A * A' ≤ Cb T0 * k.Y → A ≤ Cb T0 * k.Y ^ (0.8 : ℝ) → A' ≤ Cb T0 * k.Y ^ (0.8 : ℝ) →
      (ε = 1 ∨ ε = -1) → IsBound (E0 k A A' ε W) M) →
    IsBound (Tenl X k H) (3 * ηm ^ 2 * (v0⁻¹) ^ X.K * M)

/-- P6, the bound for `E_0` (lines 759-769), the form in which C3 consumes C1 and C2: for the paper's
comparison coefficient and a box with `1 ≤ A, A'`, `A A' ≤ C Y`, `A, A' ≤ C Y^{0.8}`,
`‖E_0‖ ≤ Cone C G_0 G_1 (L^{-A_0} log 2Y + Y^{-0.1} log 2Y)`. -/
def E0Bound : Prop :=
  BoxB3.NormBound →
  ∀ (k : Dirty.Kern) (L A0 G0 G1 Cbox A A' : ℝ) (g : ℝ → ℂ) (ε : ℤ) (W : Finset ℤ),
    k.cmp = Dirty.cmpM1 L A0 k.Y → 1 ≤ L → 0 < A0 → 1 ≤ k.Y → PsiRep k.ψ1 g G0 G1 →
    1 ≤ A → 1 ≤ A' → A * A' ≤ Cbox * k.Y →
    A ≤ Cbox * k.Y ^ (0.8 : ℝ) → A' ≤ Cbox * k.Y ^ (0.8 : ℝ) →
    (ε = 1 ∨ ε = -1) →
    IsBound (E0 k A A' ε W)
      (Cone Cbox G0 G1 *
        (L ^ (-A0) * Real.log (2 * k.Y) + k.Y ^ (-(0.1 : ℝ)) * Real.log (2 * k.Y)))

end Clean
end


-- 原模块 BoundOps336
section
namespace Short336
theorem boundOps : Clean.BoundOps := by
  constructor
  · intro m n _ _ A B c1 c2 hA hB
    exact Cln.isBound_sub hA hB
  · intro m n _ _ A c1 c2 hA hc
    exact Cln.isBound_mono hA hc
end Short336
end


-- 原模块 ClnMB
section
/-!
# Toolkit for lem:clean: G6, `Reg.MB D AAA ∅ ∅ B` is a compression of `Nall D AAA`

For any `D : Reg.Setup` and any matrix `AAA` on states (no hypothesis: no `JoinedSupport`, no
`LinesAgree`), the entry of `Reg.MSI D AAA ∅ ∅` from `(t, f')` to `(s, f)` is
`if f = f' then Nall D AAA s t else 0`, where
`Nall D AAA s t = AAA s t * ∏_{p ∈ G_s \ G_t} ov p * ∏_{p ∈ G_t \ G_s} ov p`.
Reason: a `Quad` has `f = none` on its own `G`; with `St = I = ∅` the factor at `p ∈ G_s \ G_t`
asks `f' p = none`, the factor at `p ∈ G_t \ G_s` asks `f p = none`, and the first product asks
`f = f'` off `G_s ∪ G_t`; together these say `f = f'`, and then every indicator is `1`.
So `MSI ∅ ∅` is block-diagonal over the excited data `f` (the pair `(E, λ)`), each block is the
principal submatrix of `Nall` on `{s | f = none on G_s}`, and `MB` is a principal submatrix of
`MSI`. Hence `IsBound (Nall D AAA) c → IsBound (MB D AAA ∅ ∅ B) c` for every `B`.
-/

namespace Cln

open Matrix Reg

/-- The all-states matrix `N(s,t) = AAA(s,t) ∏_{q ∈ G \ G'} ov q ∏_{q ∈ G' \ G} ov q`. -/
noncomputable def Nall (D : Setup) (AAA : Matrix (State D) (State D) ℂ) :
    Matrix (State D) (State D) ℂ :=
  fun s t => AAA s t * (∏ p ∈ grp s \ grp t, ov D p) * (∏ p ∈ grp t \ grp s, ov D p)

theorem MSI_empty_entry (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (q q' : Quad D) :
    MSI D AAA ∅ ∅ q q' = if q.1.2 = q'.1.2 then Nall D AAA q.1.1 q'.1.1 else 0 := by
  classical
  unfold MSI Nall
  simp only [Finset.notMem_empty, ite_false]
  by_cases hf : q.1.2 = q'.1.2
  · rw [ite_eq_left hf]
    have h1 : (∏ p ∈ (grp q.1.1 ∪ grp q'.1.1)ᶜ,
        (if q.1.2 p = q'.1.2 p then (1 : ℂ) else 0)) = 1 :=
      Finset.prod_eq_one (fun p _ => by rw [hf, ite_eq_left rfl])
    have h2 : (∏ p ∈ grp q.1.1 \ grp q'.1.1, (if q'.1.2 p = none then ov D p else 0)) =
        ∏ p ∈ grp q.1.1 \ grp q'.1.1, ov D p := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have : q.1.2 p = none := q.2 p (Finset.mem_sdiff.mp hp).1
      rw [← hf, ite_eq_left this]
    have h3 : (∏ p ∈ grp q'.1.1 \ grp q.1.1, (if q.1.2 p = none then ov D p else 0)) =
        ∏ p ∈ grp q'.1.1 \ grp q.1.1, ov D p := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have : q'.1.2 p = none := q'.2 p (Finset.mem_sdiff.mp hp).1
      rw [hf, ite_eq_left this]
    rw [h1, h2, h3, mul_one]
  · rw [ite_eq_right hf]
    obtain ⟨p, hp⟩ : ∃ p, q.1.2 p ≠ q'.1.2 p := by
      by_contra hc
      push Not at hc
      exact hf (funext hc)
    by_cases hs : p ∈ grp q.1.1
    · have hq : q.1.2 p = none := q.2 p hs
      have ht : p ∉ grp q'.1.1 := fun ht => hp (by rw [hq, q'.2 p ht])
      have hz : (∏ p ∈ grp q.1.1 \ grp q'.1.1, (if q'.1.2 p = none then ov D p else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hs, ht⟩)
          (by rw [ite_eq_right (fun h => hp (by rw [hq, h]))])
      rw [hz]; ring
    · by_cases ht : p ∈ grp q'.1.1
      · have hq' : q'.1.2 p = none := q'.2 p ht
        have hz : (∏ p ∈ grp q'.1.1 \ grp q.1.1, (if q.1.2 p = none then ov D p else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨ht, hs⟩)
            (by rw [ite_eq_right (fun h => hp (by rw [hq', h]))])
        rw [hz]; ring
      · have hz : (∏ p ∈ (grp q.1.1 ∪ grp q'.1.1)ᶜ,
            (if q.1.2 p = q'.1.2 p then (1 : ℂ) else 0)) = 0 :=
          Finset.prod_eq_zero (i := p) (Finset.mem_compl.mpr (by simp [hs, ht])) (by rw [ite_eq_right hp])
        rw [hz]; ring

/-- (G6, first half) `IsBound (Nall D AAA) c → IsBound (MSI D AAA ∅ ∅) c`. -/
theorem MSI_empty_bound (D : Setup) (AAA : Matrix (State D) (State D) ℂ) {c : ℝ}
    (hN : IsBound (Nall D AAA) c) : IsBound (MSI D AAA ∅ ∅) c := by
  classical
  refine isBound_of_blocks (MSI D AAA ∅ ∅) (fun q => q.1.2) (fun q => q.1.2) hN.1 ?_ ?_
  · intro q q' hne
    rw [MSI_empty_entry, ite_eq_right hne]
  · intro f
    have he : blk (MSI D AAA ∅ ∅) (fun q : Quad D => q.1.2) (fun q : Quad D => q.1.2) f f =
        (Nall D AAA).submatrix (fun q : {q : Quad D // q.1.2 = f} => q.1.1.1)
          (fun q : {q : Quad D // q.1.2 = f} => q.1.1.1) := by
      ext q q'
      simp only [blk, Matrix.submatrix_apply]
      rw [MSI_empty_entry, ite_eq_left (q.2.trans q'.2.symm)]
    rw [he]
    have hinj : Function.Injective (fun q : {q : Quad D // q.1.2 = f} => q.1.1.1) := by
      intro q q' h
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext h (q.2.trans q'.2.symm)
    exact isBound_submatrix _ hN _ _ hinj hinj

/-- (G6) For every `Reg.Setup`, every `AAA` and every `B`:
`IsBound (Nall D AAA) c → IsBound (MB D AAA ∅ ∅ B) c`. -/
theorem MB_empty_bound (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (B : ℕ) {c : ℝ}
    (hN : IsBound (Nall D AAA) c) : IsBound (MB D AAA ∅ ∅ B) c :=
  isBound_submatrix _ (MSI_empty_bound D AAA hN) _ _ Subtype.val_injective Subtype.val_injective

/-- The block structure of `MB ∅ ∅` itself (useful for non-vacuity): its entries are the entries
of `Nall` when the excited data agree, and `0` otherwise. -/
theorem MB_empty_entry (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (B : ℕ)
    (q q' : QuadB D B) :
    MB D AAA ∅ ∅ B q q' = if q.1.1.2 = q'.1.1.2 then Nall D AAA q.1.1.1 q'.1.1.1 else 0 :=
  MSI_empty_entry D AAA q.1 q'.1

end Cln
end


-- 原模块 Compress330
section
/-! Minimal proof of the frozen `Clean.Compress` (n20) from the toolkit's `Cln.MB_empty_bound` (n9):
`Clean.Nmat` and `Cln.Nall` are definitionally equal, so only the forward half of n23 is used. -/

namespace Compress330

theorem compress : Clean.Compress := fun D AAA B _c h => Cln.MB_empty_bound D AAA B h

end Compress330
end


-- 原模块 P2Count
section
namespace P2
open Reg Clean

abbrev Shared (D : Setup) := {H : Finset D.S // IsShared D H}
noncomputable instance sharedFintype (D : Setup) : Fintype (Shared D) := Fintype.ofFinite _
abbrev Inc (D : Setup) (s : State D) := {H : Shared D // H.1 ⊆ grp s}

noncomputable def fiberMap (D : Setup) (s : State D) (H : Inc D s) :
    ∀ i : Fin D.K, ((grp s).filter (fun p => D.band p = i)).powersetCard D.J :=
  fun i => ⟨H.1.1.filter (fun p => D.band p = i), by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.filter_subset_filter _ H.2, H.1.2 i⟩⟩

theorem fiberMap_injective (D : Setup) (s : State D) :
    Function.Injective (fiberMap D s) := by
  intro H H' he
  apply Subtype.ext
  apply Subtype.ext
  ext p
  have h := congrArg (fun f => (f (D.band p)).1) he
  have hh := Finset.ext_iff.mp h p
  simpa [fiberMap] using hh

theorem card_inc_le (D : Setup) (s : State D) :
    Fintype.card (Inc D s) ≤ (D.J + 1) ^ D.K := by
  classical
  calc
    Fintype.card (Inc D s) ≤ Fintype.card
        (∀ i : Fin D.K, ((grp s).filter (fun p => D.band p = i)).powersetCard D.J) :=
      Fintype.card_le_of_injective _ (fiberMap_injective D s)
    _ = (D.J + 1) ^ D.K := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_coe, Finset.card_powersetCard]
      have hg (i : Fin D.K) : ((grp s).filter (fun p => D.band p = i)).card = D.J + 1 := s.2 i
      simp [hg, Nat.choose_succ_self_right]

end P2
end


-- 原模块 P2Sums
section
namespace P2
open Reg Clean Matrix

noncomputable def incidenceEquiv (D : Setup) :
    (Σ H : Shared D, Above D H.1) ≃ (Σ s : State D, Inc D s) where
  toFun a := ⟨a.2.1, ⟨a.1, a.2.2⟩⟩
  invFun a := ⟨a.2.1, ⟨a.1, a.2.2⟩⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

theorem sum_incidence (D : Setup) {R : Type} [AddCommMonoid R]
    (f : ∀ H : Shared D, Above D H.1 → R) :
    (∑ H : Shared D, ∑ s : Above D H.1, f H s) =
      ∑ s : State D, ∑ H : Inc D s, f H.1 ⟨s, H.2⟩ := by
  classical
  have h := Fintype.sum_equiv (incidenceEquiv D)
    (fun a => f a.1 a.2) (fun a => f a.2.1 ⟨a.1, a.2.2⟩) (fun _ => rfl)
  simpa only [Fintype.sum_sigma] using h

theorem restriction_energy (D : Setup) (x : State D → ℂ) :
    (∑ H : Shared D, normSq (fun s : Above D H.1 => x s.1)) ≤
      ((D.J + 1 : ℕ) ^ D.K : ℝ) * normSq x := by
  classical
  simp only [normSq]
  rw [sum_incidence, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast card_inc_le D s

theorem norm_sum_sq {I : Type} [Fintype I] (z : I → ℂ) :
    ‖∑ i, z i‖ ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
  calc
    ‖∑ i, z i‖ ^ 2 ≤ (∑ i, ‖z i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖z i‖))

end P2
end


-- 原模块 P2Entries
section
namespace P2
open Reg Clean Matrix

variable (D : Setup) (AAA : Matrix (State D) (State D) ℂ)

lemma sum_entries (hsupp : JoinedSupport D AAA) (s t : State D) :
    (∑ H : Inc D s, if grp s ∩ grp t = H.1.1 then
      ((D.J : ℂ) + 1) ^ D.K * Nmat D AAA s t else 0) =
      ((D.J : ℂ) + 1) ^ D.K * Nmat D AAA s t := by
  classical
  by_cases ha : AAA s t = 0
  · simp [Nmat, ha]
  · let H0 : Inc D s := ⟨⟨grp s ∩ grp t, hsupp s t ha⟩, Finset.inter_subset_left⟩
    rw [Finset.sum_eq_single H0]
    · simp [H0]
    · intro H _ hne
      rw [ite_eq_right]
      intro he
      apply hne
      apply Subtype.ext
      apply Subtype.ext
      exact he.symm
    · simp

lemma row_block (x : State D → ℂ) (s : State D) (H : Inc D s) :
    (TH D AAA H.1.1 *ᵥ (fun t : Above D H.1.1 => x t.1)) ⟨s, H.2⟩ =
      ∑ t : State D, if grp s ∩ grp t = H.1.1 then
        ((D.J : ℂ) + 1) ^ D.K * Nmat D AAA s t * x t else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  apply Fintype.sum_of_injective (fun t : Above D H.1.1 => t.1) Subtype.val_injective
  · intro t ht
    rw [ite_eq_right]
    intro he
    apply ht
    exact ⟨⟨t, he ▸ Finset.inter_subset_right⟩, rfl⟩
  · intro t
    simp only [TH]
    split_ifs <;> simp

lemma row_identity (hsupp : JoinedSupport D AAA) (x : State D → ℂ) (s : State D) :
    ((D.J : ℂ) + 1) ^ D.K * (Nmat D AAA *ᵥ x) s =
      ∑ H : Inc D s,
        (TH D AAA H.1.1 *ᵥ (fun t : Above D H.1.1 => x t.1)) ⟨s, H.2⟩ := by
  classical
  simp_rw [row_block]
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have h := sum_entries D AAA hsupp s t
  have hh := congrArg (fun z : ℂ => z * x t) h
  simp only [Finset.sum_mul, ite_mul, zero_mul] at hh
  simpa [mul_assoc] using hh.symm

end P2
end


-- 原模块 P2Proof
section
namespace P2
open Reg Clean Matrix

/-- The frozen P2, with no premises beyond its own definition. -/
theorem sharedDecomp : Clean.SharedDecomp := by
  classical
  intro D AAA M hM hsupp hblocks
  refine ⟨hM, fun x => ?_⟩
  let c : ℝ := ((D.J : ℝ) + 1) ^ D.K
  have hc : 0 < c := by dsimp [c]; positivity
  have hcast : ((D.J : ℂ) + 1) ^ D.K = (c : ℂ) := by simp [c]
  have hnorm : ‖((D.J : ℂ) + 1) ^ D.K‖ = c := by
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hc.le]
  let u (H : Shared D) : Above D H.1 → ℂ :=
    TH D AAA H.1 *ᵥ (fun t : Above D H.1 => x t.1)
  have hcard (s : State D) : (Fintype.card (Inc D s) : ℝ) ≤ c := by
    dsimp [c]
    exact_mod_cast card_inc_le D s
  have hr (s : State D) :
      c ^ 2 * ‖(Nmat D AAA *ᵥ x) s‖ ^ 2 ≤
        c * ∑ H : Inc D s, ‖u H.1 ⟨s, H.2⟩‖ ^ 2 := by
    calc
      c ^ 2 * ‖(Nmat D AAA *ᵥ x) s‖ ^ 2 =
          ‖((D.J : ℂ) + 1) ^ D.K * (Nmat D AAA *ᵥ x) s‖ ^ 2 := by
            rw [norm_mul, hnorm, mul_pow]
      _ = ‖∑ H : Inc D s, u H.1 ⟨s, H.2⟩‖ ^ 2 := by
        rw [row_identity D AAA hsupp x s]
      _ ≤ (Fintype.card (Inc D s) : ℝ) *
          ∑ H : Inc D s, ‖u H.1 ⟨s, H.2⟩‖ ^ 2 := norm_sum_sq _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcard s)
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hout : c ^ 2 * normSq (Nmat D AAA *ᵥ x) ≤
      c * ∑ H : Shared D, normSq (u H) := by
    calc
      c ^ 2 * normSq (Nmat D AAA *ᵥ x) =
          ∑ s : State D, c ^ 2 * ‖(Nmat D AAA *ᵥ x) s‖ ^ 2 := by
            rw [normSq, Finset.mul_sum]
      _ ≤ ∑ s : State D, c * ∑ H : Inc D s, ‖u H.1 ⟨s, H.2⟩‖ ^ 2 :=
        Finset.sum_le_sum (fun s _ => hr s)
      _ = c * ∑ H : Shared D, normSq (u H) := by
        rw [← Finset.mul_sum]
        congr 1
        exact (sum_incidence D (fun H s => ‖u H s‖ ^ 2)).symm
  have hin : (∑ H : Shared D, normSq (u H)) ≤ M ^ 2 * (c * normSq x) := by
    calc
      (∑ H : Shared D, normSq (u H)) ≤
          ∑ H : Shared D, M ^ 2 * normSq (fun t : Above D H.1 => x t.1) :=
        Finset.sum_le_sum (fun H _ => (hblocks H.1 H.2).2 _)
      _ = M ^ 2 * ∑ H : Shared D, normSq (fun t : Above D H.1 => x t.1) := by
        rw [Finset.mul_sum]
      _ ≤ M ^ 2 * (c * normSq x) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
        simpa [c] using restriction_energy D x
  have hfinal : c ^ 2 * normSq (Nmat D AAA *ᵥ x) ≤ c ^ 2 * (M ^ 2 * normSq x) := by
    calc
      _ ≤ c * ∑ H : Shared D, normSq (u H) := hout
      _ ≤ c * (M ^ 2 * (c * normSq x)) := mul_le_mul_of_nonneg_left hin hc.le
      _ = _ := by ring
  exact le_of_mul_le_mul_left hfinal (sq_pos_of_pos hc)

end P2
end


-- 原模块 EnlSchur
section
/-!
# module 1 of the proof of `Clean.EnlErr` (n22): the weighted Schur test.

Adapted from the toolkit `Cln.isBound_schur` (n8), restated over `Reg.IsBound` only.
Rows weighted by `g > 0`, columns by `h > 0`: if `∑_i ‖M i j‖ g i / h j ≤ F` for every column `j` and
`∑_j ‖M i j‖ h j / g i ≤ Bk` for every row `i`, then `IsBound M (√(F Bk))`.
-/

namespace Clean.Enl

open Matrix Reg

theorem normSq_nonneg {m : Type} [Fintype m] (v : m → ℂ) : 0 ≤ normSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem isBound_schur {m k : Type} [Fintype m] [Fintype k] (M : Matrix m k ℂ)
    (g : m → ℝ) (h : k → ℝ) (hg : ∀ i, 0 < g i) (hh : ∀ j, 0 < h j) (F Bk : ℝ)
    (hF : ∀ j, ∑ i, ‖M i j‖ * (g i / h j) ≤ F)
    (hBk : ∀ i, ∑ j, ‖M i j‖ * (h j / g i) ≤ Bk) :
    IsBound M (Real.sqrt (F * Bk)) := by
  refine ⟨Real.sqrt_nonneg _, fun x => ?_⟩
  rcases isEmpty_or_nonempty m with hm | ⟨⟨i0⟩⟩
  · have h0 : normSq (M *ᵥ x) = 0 := by unfold normSq; exact Finset.sum_of_isEmpty _
    rw [h0]; exact mul_nonneg (sq_nonneg _) (normSq_nonneg x)
  rcases isEmpty_or_nonempty k with hk | ⟨⟨j0⟩⟩
  · have h0 : normSq x = 0 := by unfold normSq; exact Finset.sum_of_isEmpty _
    have h1 : M *ᵥ x = 0 := by
      funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_of_isEmpty]
    rw [h0, h1]; simp [normSq]
  have hBk0 : 0 ≤ Bk := le_trans (Finset.sum_nonneg (fun j _ =>
    mul_nonneg (norm_nonneg _) (div_nonneg (hh j).le (hg i0).le))) (hBk i0)
  have hF0 : 0 ≤ F := le_trans (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (norm_nonneg _) (div_nonneg (hg i).le (hh j0).le))) (hF j0)
  have hrow : ∀ i, ‖(M *ᵥ x) i‖ ^ 2 ≤ Bk * ∑ j, ‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2 := by
    intro i
    have h1 : ‖(M *ᵥ x) i‖ ≤ ∑ j, ‖M i j‖ * ‖x j‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun j _ => norm_mul _ _)))
    have h2 : ‖(M *ᵥ x) i‖ ^ 2 ≤ (∑ j, ‖M i j‖ * ‖x j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (∑ j, ‖M i j‖ * ‖x j‖) ^ 2 ≤
        (∑ j, ‖M i j‖ * (h j / g i)) * ∑ j, ‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro j _; exact mul_nonneg (norm_nonneg _) (div_nonneg (hh j).le (hg i).le)
      · intro j _
        exact mul_nonneg (mul_nonneg (norm_nonneg _) (div_nonneg (hg i).le (hh j).le))
          (sq_nonneg _)
      · intro j _
        have hr : (h j / g i) * (g i / h j) = 1 := by
          rw [div_mul_div_comm, mul_comm (h j) (g i), div_self (mul_ne_zero (hg i).ne' (hh j).ne')]
        apply le_of_eq
        calc (‖M i j‖ * ‖x j‖) ^ 2
            = ‖M i j‖ * ‖M i j‖ * ‖x j‖ ^ 2 * ((h j / g i) * (g i / h j)) := by rw [hr]; ring
          _ = ‖M i j‖ * (h j / g i) * (‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2) := by ring
    have h4 : (∑ j, ‖M i j‖ * (h j / g i)) * ∑ j, ‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2 ≤
        Bk * ∑ j, ‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right (hBk i)
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (norm_nonneg _)
        (div_nonneg (hg i).le (hh j).le)) (sq_nonneg _))
    exact h2.trans (h3.trans h4)
  have hswap : ∑ i, ∑ j, ‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2 =
      ∑ j, (∑ i, ‖M i j‖ * (g i / h j)) * ‖x j‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])
  have hcol : ∑ j, (∑ i, ‖M i j‖ * (g i / h j)) * ‖x j‖ ^ 2 ≤ F * normSq x := by
    unfold normSq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hF j) (sq_nonneg _))
  rw [Real.sq_sqrt (mul_nonneg hF0 hBk0)]
  calc normSq (M *ᵥ x) = ∑ i, ‖(M *ᵥ x) i‖ ^ 2 := rfl
    _ ≤ ∑ i, Bk * ∑ j, ‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2 := Finset.sum_le_sum (fun i _ => hrow i)
    _ = Bk * ∑ i, ∑ j, ‖M i j‖ * (g i / h j) * ‖x j‖ ^ 2 := by rw [Finset.mul_sum]
    _ = Bk * ∑ j, (∑ i, ‖M i j‖ * (g i / h j)) * ‖x j‖ ^ 2 := by rw [hswap]
    _ ≤ Bk * (F * normSq x) := mul_le_mul_of_nonneg_left hcol hBk0
    _ = F * Bk * normSq x := by ring

/-- One weight on a square matrix, equal row and column bound `α ≥ 0`: `IsBound M α`. -/
theorem isBound_schur_one {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (α : ℝ) (hα : 0 ≤ α)
    (hcol : ∀ t, ∑ s, ‖M s t‖ * (w s / w t) ≤ α)
    (hrow : ∀ s, ∑ t, ‖M s t‖ * (w t / w s) ≤ α) :
    IsBound M α := by
  have h := isBound_schur M w w hw hw α α hcol hrow
  rwa [Real.sqrt_mul_self hα] at h

end Clean.Enl
end


-- 原模块 EnlPos
section
/-!
# module 3 of the proof of `Clean.EnlErr` (n22): the position sums of line 771.

With `|η| ≤ η_m`, `|ψ_1| ≤ ψ_m`, `ψ_1 = 0` outside `[-T_0, T_0]`, `Y > 0` and `‖cmp n‖ ≤ C_c` for all `n`:
for every `z ∈ Zz` and all `D, a, b`,
`∑_{z' ∈ Zz} ‖Ψ(z, z'; D, a, b)‖ ≤ η_m² ψ_m (16 + C_c · 16 (2 |T_0| Y + 1))`, and the same for the sum over the
first position (`psi_row`, `psi_col`). Only `Count.CountBound` (the second half of `Count.T1`) is used.
`window_count` is Dirty's `CompCount274.window_count`, unchanged in substance.
-/

namespace Clean.Enl

open Count Dirty

/-- Count a window of quotient values (Dirty `CompCount274.window_count`). -/
theorem window_count (hT : Count.CountBound) (rho : ℝ) (P : PositionSet rho)
    (z : Vec) (hz : z ∈ P.points) (D : ℤ) (T : ℝ) (hT0 : 0 ≤ T) :
    (((P.points.filter (fun w => D ∣ det z w ∧ |((det z w / D : ℤ) : ℝ)| ≤ T)).card : ℕ) : ℝ)
      ≤ 16 * (2 * T + 1) := by
  classical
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
    _ ≤ ∑ _j ∈ Q, 16 := Finset.sum_le_sum (fun j _ => hT rho P z hz (D * j))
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

section Kern

variable (k : Kern) (ηm ψm T0 : ℝ)

/-- `|env| ≤ η_m² ψ_m`. -/
theorem env_bound (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm) (z z' : Vec) (Dd a b : ℕ) :
    |env k z z' Dd a b| ≤ ηm ^ 2 * ψm := by
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have h0 : 0 ≤ ηm ^ 2 * ψm := mul_nonneg (sq_nonneg _) hψm
  unfold env
  split_ifs with h1 h2
  · obtain ⟨hlo, hhi⟩ := h2
    have hd0 : 0 < k.d0 := by linarith
    have hD : (0 : ℝ) < Dd := lt_of_lt_of_le hd0 hlo
    have hq0 : 0 ≤ k.d0 / Dd := div_nonneg hd0.le hD.le
    have hq1 : k.d0 / Dd ≤ 1 := (div_le_one hD).2 hlo
    rw [mul_one, abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0]
    have e1 := hη ((a : ℝ) / k.Y)
    have e2 := hη ((b : ℝ) / k.Y)
    have e3 := hψ (((det z z' / Dd : ℤ) : ℝ) / k.Y)
    calc k.d0 / Dd * |k.η ((a : ℝ) / k.Y)| * |k.η ((b : ℝ) / k.Y)| *
          |k.ψ1 (((det z z' / Dd : ℤ) : ℝ) / k.Y)|
        ≤ 1 * ηm * ηm * ψm := by
          apply mul_le_mul _ e3 (abs_nonneg _) (by positivity)
          apply mul_le_mul _ e2 (abs_nonneg _) (by positivity)
          exact mul_le_mul hq1 e1 (abs_nonneg _) zero_le_one
      _ = ηm ^ 2 * ψm := by ring
  · rw [mul_zero, zero_mul, zero_mul, zero_mul, abs_zero]; exact h0
  · rw [abs_zero]; exact h0

/-- Where `env ≠ 0`: `D ∣ det(z,z')` and `|det(z,z')/D| ≤ |T_0| Y`. -/
theorem env_support (hY : 0 < k.Y) (hsupp : ∀ x, T0 < |x| → k.ψ1 x = 0) (z z' : Vec) (Dd a b : ℕ)
    (h : env k z z' Dd a b ≠ 0) :
    (Dd : ℤ) ∣ det z z' ∧ |((det z z' / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y := by
  unfold env at h
  by_cases h1 : (Dd : ℤ) ∣ det z z'
  · refine ⟨h1, ?_⟩
    rw [ite_eq_left h1] at h
    have hψ : k.ψ1 (((det z z' / Dd : ℤ) : ℝ) / k.Y) ≠ 0 := by
      intro h0; apply h; rw [h0, mul_zero]
    have hle : |((det z z' / Dd : ℤ) : ℝ) / k.Y| ≤ T0 := by
      by_contra hc
      exact hψ (hsupp _ (lt_of_not_ge hc))
    rw [abs_div, abs_of_pos hY, div_le_iff₀ hY] at hle
    exact le_trans hle (mul_le_mul_of_nonneg_right (le_abs_self T0) hY.le)
  · rw [ite_eq_right h1] at h
    exact absurd rfl h

theorem psi_eq (z z' : Vec) (Dd a b : ℕ) :
    Psi k z z' Dd a b = PsiRaw k z z' Dd a b - PsiComp k z z' Dd a b := by
  unfold Psi PsiRaw PsiComp
  ring

/-- The raw term vanishes unless `det(z,z') = D (b - a)`. -/
theorem raw_ind (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm) (z z' : Vec) (Dd a b : ℕ) :
    ‖PsiRaw k z z' Dd a b‖ ≤
      ηm ^ 2 * ψm * (if det z z' = (Dd : ℤ) * ((b : ℤ) - a) then 1 else 0) := by
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have h0 : 0 ≤ ηm ^ 2 * ψm := mul_nonneg (sq_nonneg _) hψm
  have hb := env_bound k ηm ψm hη hψ z z' Dd a b
  unfold PsiRaw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases he : env k z z' Dd a b = 0
  · rw [he, abs_zero, zero_mul]
    split_ifs <;> simp [h0]
  · have hdvd : (Dd : ℤ) ∣ det z z' := by
      unfold env at he
      by_contra hc
      rw [ite_eq_right hc] at he
      exact he rfl
    by_cases hq : det z z' / Dd = (b : ℤ) - a
    · have hdet : det z z' = (Dd : ℤ) * ((b : ℤ) - a) := by
        rw [← hq]; exact (Int.mul_ediv_cancel' hdvd).symm
      rw [ite_eq_left hq, ite_eq_left hdet, norm_one, mul_one, mul_one]
      exact hb
    · rw [ite_eq_right hq, norm_zero, mul_zero]
      split_ifs <;> simp [h0]

/-- The comparison term is at most `η_m² ψ_m C_c`, and vanishes outside the window. -/
theorem comp_ind (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm) (hY : 0 < k.Y)
    (hsupp : ∀ x, T0 < |x| → k.ψ1 x = 0) (Cc : ℝ) (hcmp : ∀ n : ℤ, ‖k.cmp n‖ ≤ Cc)
    (z z' : Vec) (Dd a b : ℕ) :
    ‖PsiComp k z z' Dd a b‖ ≤ ηm ^ 2 * ψm * Cc *
      (if (Dd : ℤ) ∣ det z z' ∧ |((det z z' / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y then 1 else 0) := by
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have hCc : 0 ≤ Cc := le_trans (norm_nonneg _) (hcmp 0)
  have h0 : 0 ≤ ηm ^ 2 * ψm * Cc := mul_nonneg (mul_nonneg (sq_nonneg _) hψm) hCc
  unfold PsiComp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases he : env k z z' Dd a b = 0
  · rw [he, abs_zero, zero_mul]
    split_ifs <;> simp [h0]
  · rw [ite_eq_left (env_support k T0 hY hsupp z z' Dd a b he), mul_one]
    exact mul_le_mul (env_bound k ηm ψm hη hψ z z' Dd a b) (hcmp _) (norm_nonneg _)
      (mul_nonneg (sq_nonneg _) hψm)

variable (X : Data)

/-- Row form: the sum over the second position. -/
theorem psi_row (hT1 : Count.T1) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 0 < k.Y) (hsupp : ∀ x, T0 < |x| → k.ψ1 x = 0) (Cc : ℝ)
    (hcmp : ∀ n : ℤ, ‖k.cmp n‖ ≤ Cc) (z : Vec) (hz : z ∈ X.Zz.points) (Dd a b : ℕ) :
    ∑ z' ∈ X.Zz.points, ‖Psi k z z' Dd a b‖ ≤
      ηm ^ 2 * ψm * (16 + Cc * (16 * (2 * (|T0| * k.Y) + 1))) := by
  classical
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have hA : 0 ≤ ηm ^ 2 * ψm := mul_nonneg (sq_nonneg _) hψm
  have hCc : 0 ≤ Cc := le_trans (norm_nonneg _) (hcmp 0)
  have hraw : ∑ z' ∈ X.Zz.points, ‖PsiRaw k z z' Dd a b‖ ≤ ηm ^ 2 * ψm * 16 := by
    calc ∑ z' ∈ X.Zz.points, ‖PsiRaw k z z' Dd a b‖
        ≤ ∑ z' ∈ X.Zz.points,
            ηm ^ 2 * ψm * (if det z z' = (Dd : ℤ) * ((b : ℤ) - a) then 1 else 0) :=
          Finset.sum_le_sum (fun z' _ => raw_ind k ηm ψm hη hψ z z' Dd a b)
      _ = ηm ^ 2 * ψm * ((detFiber X.Zz z ((Dd : ℤ) * ((b : ℤ) - a))).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
          rfl
      _ ≤ ηm ^ 2 * ψm * 16 := by
          apply mul_le_mul_of_nonneg_left _ hA
          exact_mod_cast hT1.2 X.ρ X.Zz z hz _
  have hcomp : ∑ z' ∈ X.Zz.points, ‖PsiComp k z z' Dd a b‖ ≤
      ηm ^ 2 * ψm * Cc * (16 * (2 * (|T0| * k.Y) + 1)) := by
    calc ∑ z' ∈ X.Zz.points, ‖PsiComp k z z' Dd a b‖
        ≤ ∑ z' ∈ X.Zz.points, ηm ^ 2 * ψm * Cc *
            (if (Dd : ℤ) ∣ det z z' ∧ |((det z z' / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y then 1 else 0) :=
          Finset.sum_le_sum (fun z' _ => comp_ind k ηm ψm T0 hη hψ hY hsupp Cc hcmp z z' Dd a b)
      _ = ηm ^ 2 * ψm * Cc * ((X.Zz.points.filter (fun w => (Dd : ℤ) ∣ det z w ∧
            |((det z w / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y)).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
      _ ≤ ηm ^ 2 * ψm * Cc * (16 * (2 * (|T0| * k.Y) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hCc)
          exact window_count hT1.2 X.ρ X.Zz z hz Dd (|T0| * k.Y)
            (mul_nonneg (abs_nonneg _) hY.le)
  calc ∑ z' ∈ X.Zz.points, ‖Psi k z z' Dd a b‖
      ≤ ∑ z' ∈ X.Zz.points, (‖PsiRaw k z z' Dd a b‖ + ‖PsiComp k z z' Dd a b‖) :=
        Finset.sum_le_sum (fun z' _ => by rw [psi_eq]; exact norm_sub_le _ _)
    _ = ∑ z' ∈ X.Zz.points, ‖PsiRaw k z z' Dd a b‖ +
          ∑ z' ∈ X.Zz.points, ‖PsiComp k z z' Dd a b‖ := Finset.sum_add_distrib
    _ ≤ ηm ^ 2 * ψm * 16 + ηm ^ 2 * ψm * Cc * (16 * (2 * (|T0| * k.Y) + 1)) :=
        add_le_add hraw hcomp
    _ = ηm ^ 2 * ψm * (16 + Cc * (16 * (2 * (|T0| * k.Y) + 1))) := by ring

theorem det_swap (z w : Vec) : det w z = -det z w := by
  simp only [det]; ring

/-- Column form: the sum over the first position. -/
theorem psi_col (hT1 : Count.T1) (hη : ∀ x, |k.η x| ≤ ηm) (hψ : ∀ x, |k.ψ1 x| ≤ ψm)
    (hY : 0 < k.Y) (hsupp : ∀ x, T0 < |x| → k.ψ1 x = 0) (Cc : ℝ)
    (hcmp : ∀ n : ℤ, ‖k.cmp n‖ ≤ Cc) (z' : Vec) (hz' : z' ∈ X.Zz.points) (Dd a b : ℕ) :
    ∑ z ∈ X.Zz.points, ‖Psi k z z' Dd a b‖ ≤
      ηm ^ 2 * ψm * (16 + Cc * (16 * (2 * (|T0| * k.Y) + 1))) := by
  classical
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have hA : 0 ≤ ηm ^ 2 * ψm := mul_nonneg (sq_nonneg _) hψm
  have hCc : 0 ≤ Cc := le_trans (norm_nonneg _) (hcmp 0)
  have hraw : ∑ z ∈ X.Zz.points, ‖PsiRaw k z z' Dd a b‖ ≤ ηm ^ 2 * ψm * 16 := by
    calc ∑ z ∈ X.Zz.points, ‖PsiRaw k z z' Dd a b‖
        ≤ ∑ z ∈ X.Zz.points,
            ηm ^ 2 * ψm * (if det z z' = (Dd : ℤ) * ((b : ℤ) - a) then 1 else 0) :=
          Finset.sum_le_sum (fun z _ => raw_ind k ηm ψm hη hψ z z' Dd a b)
      _ = ηm ^ 2 * ψm * ((X.Zz.points.filter
            (fun z => det z z' = (Dd : ℤ) * ((b : ℤ) - a))).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
      _ = ηm ^ 2 * ψm * ((detFiber X.Zz z' (-((Dd : ℤ) * ((b : ℤ) - a)))).card : ℝ) := by
          congr 3
          unfold detFiber
          apply Finset.filter_congr
          intro z _
          rw [det_swap z' z]
          omega
      _ ≤ ηm ^ 2 * ψm * 16 := by
          apply mul_le_mul_of_nonneg_left _ hA
          exact_mod_cast hT1.2 X.ρ X.Zz z' hz' _
  have hcomp : ∑ z ∈ X.Zz.points, ‖PsiComp k z z' Dd a b‖ ≤
      ηm ^ 2 * ψm * Cc * (16 * (2 * (|T0| * k.Y) + 1)) := by
    calc ∑ z ∈ X.Zz.points, ‖PsiComp k z z' Dd a b‖
        ≤ ∑ z ∈ X.Zz.points, ηm ^ 2 * ψm * Cc *
            (if (Dd : ℤ) ∣ det z z' ∧ |((det z z' / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y then 1 else 0) :=
          Finset.sum_le_sum (fun z _ => comp_ind k ηm ψm T0 hη hψ hY hsupp Cc hcmp z z' Dd a b)
      _ = ηm ^ 2 * ψm * Cc * ((X.Zz.points.filter (fun w => (Dd : ℤ) ∣ det w z' ∧
            |((det w z' / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y)).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
      _ = ηm ^ 2 * ψm * Cc * ((X.Zz.points.filter (fun w => (Dd : ℤ) ∣ det z' w ∧
            |((det z' w / Dd : ℤ) : ℝ)| ≤ |T0| * k.Y)).card : ℝ) := by
          congr 3
          apply Finset.filter_congr
          intro w _
          rw [det_swap w z']
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨(Int.dvd_neg).2 h1, ?_⟩
            rw [Int.neg_ediv_of_dvd h1]
            push_cast
            rwa [abs_neg]
          · rintro ⟨h1, h2⟩
            have h1' := (Int.dvd_neg).1 h1
            refine ⟨h1', ?_⟩
            rw [Int.neg_ediv_of_dvd h1'] at h2
            push_cast at h2
            rwa [abs_neg] at h2
      _ ≤ ηm ^ 2 * ψm * Cc * (16 * (2 * (|T0| * k.Y) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hCc)
          exact window_count hT1.2 X.ρ X.Zz z' hz' Dd (|T0| * k.Y)
            (mul_nonneg (abs_nonneg _) hY.le)
  calc ∑ z ∈ X.Zz.points, ‖Psi k z z' Dd a b‖
      ≤ ∑ z ∈ X.Zz.points, (‖PsiRaw k z z' Dd a b‖ + ‖PsiComp k z z' Dd a b‖) :=
        Finset.sum_le_sum (fun z _ => by rw [psi_eq]; exact norm_sub_le _ _)
    _ = ∑ z ∈ X.Zz.points, ‖PsiRaw k z z' Dd a b‖ +
          ∑ z ∈ X.Zz.points, ‖PsiComp k z z' Dd a b‖ := Finset.sum_add_distrib
    _ ≤ ηm ^ 2 * ψm * 16 + ηm ^ 2 * ψm * Cc * (16 * (2 * (|T0| * k.Y) + 1)) :=
        add_le_add hraw hcomp
    _ = ηm ^ 2 * ψm * (16 + Cc * (16 * (2 * (|T0| * k.Y) + 1))) := by ring

end Kern

/-- The constant: `16 + (4q/Y) · 16 (2|T_0| Y + 1) ≤ 64 (2|T_0| + 1)(1 + q)` for `q ≥ 0`, `Y ≥ 1`. -/
theorem const_le (q Y T0 : ℝ) (hq : 0 ≤ q) (hY : 1 ≤ Y) :
    16 + 4 * q / Y * (16 * (2 * (|T0| * Y) + 1)) ≤ 64 * (2 * |T0| + 1) * (1 + q) := by
  have hY0 : 0 < Y := by linarith
  have h1 : 4 * q / Y * (16 * (2 * (|T0| * Y) + 1)) = 128 * q * |T0| + 64 * (q / Y) := by
    field_simp
    ring
  have h2 : q / Y ≤ q := div_le_self hq hY
  rw [h1]
  nlinarith [abs_nonneg T0]

end Clean.Enl
end


-- 原模块 EnlComb
section
/-!
# module 2 of the proof of `Clean.EnlErr` (n22): combinatorics of `Above H`.

For every `Reg.Setup D` and every shared `H` (`Clean.IsShared`):
* `band_one`: for `G ⊇ H` with `IsG D G`, `G \ H` meets every band in exactly one site;
* `exists_transversal`, `transversal_inj`: such a set is the image of `o : Fin K → S` with `band (o i) = i`
 (from Dirty R271Gen);
* `prod_band`: `∏_{p ∈ G \ H} φ (band p) = ∏_i φ i`; `sum_le_K`: `∑_{p ∈ G \ H} f p ≤ K c` if `f ≤ c`;
* `group_sum`: if `ν ≥ 0` has mass `≤ 1` on every band, then for `x ∉ H`,
 `∑_{G ⊇ H, IsG G, x ∈ G} ∏_{p ∈ G \ H} ν p ≤ ν x` (line 771: `∑_p ν_i(p) ≤ 1`).
-/

namespace Clean.Enl

open Reg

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

/-- Above a shared `H`, `G \ H` meets every band once. -/
theorem band_one {H G : Finset D.S} (hH : IsShared D H) (hG : IsG D G) (hHG : H ⊆ G)
    (i : Fin D.K) : ((G \ H).filter (fun p => D.band p = i)).card = 1 := by
  apply card_sdiff_band G H hG _ i
  intro j
  rw [Finset.inter_eq_right.2 hHG]
  exact hH j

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
theorem transversal_inj {o : Fin D.K → D.S} (ho : ∀ i, D.band (o i) = i) :
    Function.Injective o := by
  intro i j h
  rw [← ho i, ← ho j, h]

/-- Over a set meeting every band once, a product of a function of the band is the product over bands. -/
theorem prod_band {M : Type} [CommMonoid M] (A : Finset D.S)
    (hA : ∀ i, (A.filter (fun p => D.band p = i)).card = 1) (φ : Fin D.K → M) :
    ∏ p ∈ A, φ (D.band p) = ∏ i, φ i := by
  obtain ⟨o, ho, hAo, -⟩ := exists_transversal A hA
  rw [hAo, Finset.prod_image (fun i _ j _ h => transversal_inj (fun i => (ho i).2) h)]
  exact Finset.prod_congr rfl (fun i _ => by rw [(ho i).2])

/-- A set meeting every band once has `K` elements. -/
theorem card_band_one (A : Finset D.S)
    (hA : ∀ i, (A.filter (fun p => D.band p = i)).card = 1) : A.card = D.K := by
  obtain ⟨o, ho, hAo, -⟩ := exists_transversal A hA
  rw [hAo, Finset.card_image_of_injective _ (transversal_inj (fun i => (ho i).2))]
  simp

/-- Over a set meeting every band once, a sum of terms `≤ c` is `≤ K c`. -/
theorem sum_le_K (A : Finset D.S) (hA : ∀ i, (A.filter (fun p => D.band p = i)).card = 1)
    (f : D.S → ℝ) (c : ℝ) (hf : ∀ p ∈ A, f p ≤ c) : ∑ p ∈ A, f p ≤ (D.K : ℝ) * c := by
  calc ∑ p ∈ A, f p ≤ ∑ _p ∈ A, c := Finset.sum_le_sum hf
    _ = (D.K : ℝ) * c := by rw [Finset.sum_const, card_band_one A hA, nsmul_eq_mul]

open Classical in
/-- The groups above `H` containing `x`. -/
noncomputable def grpsX (H : Finset D.S) (x : D.S) : Finset (Finset D.S) :=
  Finset.univ.filter (fun G : Finset D.S => IsG D G ∧ H ⊆ G ∧ x ∈ G)

open Classical in
/-- The group sum (line 771): `∑_{G ⊇ H, x ∈ G} ∏_{p ∈ G \ H} ν p ≤ ν x` when every band has
`ν`-mass at most `1`. -/
theorem group_sum (H : Finset D.S) (hH : IsShared D H) (ν : D.S → ℝ) (hν : ∀ p, 0 ≤ ν p)
    (hmass : ∀ i, ∑ p ∈ Finset.univ.filter (fun p => D.band p = i), ν p ≤ 1)
    (x : D.S) (hx : x ∉ H) :
    ∑ G ∈ grpsX H x, ∏ p ∈ G \ H, ν p ≤ ν x := by
  -- the factor sets
  let T : Fin D.K → Finset D.S := fun i =>
    if i = D.band x then {x} else Finset.univ.filter (fun p => D.band p = i ∧ p ∉ H)
  let Φ : (Fin D.K → D.S) → Finset D.S := fun o => H ∪ Finset.univ.image o
  have hTband : ∀ o ∈ Fintype.piFinset T, ∀ i, D.band (o i) = i ∧ o i ∉ H := by
    intro o ho i
    have hi := Fintype.mem_piFinset.1 ho i
    by_cases h : i = D.band x
    · simp only [T, ite_eq_left h, Finset.mem_singleton] at hi
      rw [hi, h]; exact ⟨rfl, hx⟩
    · simp only [T, ite_eq_right h, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
  -- every group above `H` containing `x` is some `Φ o`
  have hsub : grpsX H x ⊆ (Fintype.piFinset T).image Φ := by
    intro G hG
    simp only [grpsX, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    obtain ⟨hIs, hHG, hxG⟩ := hG
    obtain ⟨o, ho, hAo, hfil⟩ := exists_transversal (G \ H) (band_one hH hIs hHG)
    refine Finset.mem_image.2 ⟨o, Fintype.mem_piFinset.2 (fun i => ?_), ?_⟩
    · by_cases h : i = D.band x
      · simp only [T, ite_eq_left h, Finset.mem_singleton]
        have hx' : x ∈ (G \ H).filter (fun p => D.band p = i) :=
          Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hxG, hx⟩, h.symm⟩
        rw [hfil i] at hx'
        exact (Finset.mem_singleton.1 hx').symm
      · simp only [T, ite_eq_right h, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(ho i).2, (Finset.mem_sdiff.1 (ho i).1).2⟩
    · simp only [Φ]
      rw [← hAo]
      exact Finset.union_sdiff_of_subset hHG
  -- the weight of `Φ o` is `∏_i ν (o i)`
  have hw : ∀ o ∈ Fintype.piFinset T, ∏ p ∈ Φ o \ H, ν p = ∏ i, ν (o i) := by
    intro o ho
    have hdis : Φ o \ H = Finset.univ.image o := by
      ext p
      simp only [Φ, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1 h2
        · exact h1
      · rintro ⟨i, rfl⟩
        exact ⟨Or.inr ⟨i, rfl⟩, (hTband o ho i).2⟩
    rw [hdis, Finset.prod_image (fun i _ j _ h => transversal_inj (fun i => (hTband o ho i).1) h)]
  have hnn : ∀ G : Finset D.S, 0 ≤ ∏ p ∈ G \ H, ν p := fun G =>
    Finset.prod_nonneg (fun p _ => hν p)
  calc ∑ G ∈ grpsX H x, ∏ p ∈ G \ H, ν p
      ≤ ∑ G ∈ (Fintype.piFinset T).image Φ, ∏ p ∈ G \ H, ν p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun G _ _ => hnn G)
    _ ≤ ∑ o ∈ Fintype.piFinset T, ∏ p ∈ Φ o \ H, ν p :=
        Finset.sum_image_le_of_nonneg (fun G _ => hnn G)
    _ = ∑ o ∈ Fintype.piFinset T, ∏ i, ν (o i) := Finset.sum_congr rfl hw
    _ = ∏ i, ∑ p ∈ T i, ν p := (Finset.prod_univ_sum T (fun _ p => ν p)).symm
    _ ≤ ∏ i, (if i = D.band x then ν x else 1) := by
        apply Finset.prod_le_prod₀
        · intro i _; exact Finset.sum_nonneg (fun p _ => hν p)
        · intro i _
          by_cases h : i = D.band x
          · simp only [T, ite_eq_left h, Finset.sum_singleton, le_refl]
          · simp only [T, ite_eq_right h]
            refine le_trans ?_ (hmass i)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              exact hp.1
            · intro p _ _; exact hν p
    _ = ν x := Fintype.prod_ite_eq' (D.band x) (fun _ => ν x)

end Clean.Enl
end


-- 原模块 EnlEntry
section
/-!
# module 4 of the proof of `Clean.EnlErr` (n22): entries of `T^enl - T`.

On the paper's instance `Dirty.setup X`, at a shared `H`:
* `n_eq`, `nu_eq`: `n_p = p + 1`, `ν(p) = (V_i (p+1))⁻¹` (Dirty R271Gen);
* `nu_le`: `ν(p) ≤ (v_0 f)⁻¹` (BandHyp: `p > e^{w_i} ≥ f`; `V_i ≥ v_0`);
* `band_mass`: `∑_{band p = i} ν(p) ≤ 1` (`∑_{p ∈ P_i} 1/(p+1) ≤ V_i`);
* `tenl_eq_th`: `T^enl = T` on the pairs with `G ∩ G' = H` (pin (d) of `CleanDefs.DefsPins`), so
 `M_apply`: `(T^enl - T)(s,t) = 0` if `G ∩ G' = H` and `= T^enl(s,t)` otherwise;
* `tenl_norm_le`: `‖T^enl(s,t)‖ ≤ ∏_i V_i⁻¹ · wt s · wt t · ‖Ψ‖`, `wt s = ∏_{p ∈ G_s \ H} n_p^{-1/2}`;
* `c_wt_sq`: `∏_i V_i⁻¹ · wt t² = ∏_{p ∈ G_t \ H} ν(p)` (the weight `m(a)` of line 771).
-/

namespace Clean.Enl

open Reg Dirty

variable {X : Data}

/-- The prime of a site. -/
noncomputable def vS (q : (setup X).S) : ℕ := val (X := X) q

theorem site_ext {q1 q2 : (setup X).S} (h1 : (setup X).band q1 = (setup X).band q2)
    (h2 : vS q1 = vS q2) : q1 = q2 := by
  obtain ⟨i1, p1, hp1⟩ := q1
  obtain ⟨i2, p2, hp2⟩ := q2
  change i1 = i2 at h1
  change p1 = p2 at h2
  subst h1
  subst h2
  rfl

theorem vS_mem {q : (setup X).S} {i : Fin (setup X).K} (h : (setup X).band q = i) :
    vS q ∈ P X i := by
  obtain ⟨i1, p1, hp1⟩ := q
  change i1 = i at h
  subst h
  exact hp1

theorem vS_prime (q : (setup X).S) : (vS q).Prime := (Finset.mem_filter.1 q.2.2).2

theorem vS_gt (hB : BandHyp X) (q : (setup X).S) : Real.exp (X.w ((setup X).band q)) < vS q :=
  (hB.1 q.1 q.2.1 (Finset.mem_filter.1 q.2.2).1).2

/-- `n_p = p + 1` at every site. -/
theorem n_eq (q : (setup X).S) : n (setup X) q = vS q + 1 := by
  have : NeZero q.2.1 := ⟨(Finset.mem_filter.1 q.2.2).2.ne_zero⟩
  unfold n
  rw [show Fintype.card ((setup X).L q) = Fintype.card (Option (ZMod q.2.1)) from
    Fintype.card_congr (Equiv.refl _), Fintype.card_option, ZMod.card]
  rfl

/-- `ν(q) = (V_i (p+1))⁻¹`. -/
theorem nu_eq (q : (setup X).S) :
    nu (setup X) q = (Vb X ((setup X).band q) * ((vS q : ℝ) + 1))⁻¹ := by
  unfold nu
  rw [n_eq]
  push_cast
  rfl

theorem nu_pos (hV : ∀ i, 0 < Vb X i) (q : (setup X).S) : 0 < nu (setup X) q := by
  rw [nu_eq]
  exact inv_pos.2 (mul_pos (hV _) (by positivity))

/-- `ν(q) ≤ (v_0 f)⁻¹` (line 771: `p > e^{w_i} ≥ f`). -/
theorem nu_le (hB : BandHyp X) (v0 f : ℝ) (hv0 : 0 < v0) (hV : ∀ i, v0 ≤ Vb X i) (hf : 1 ≤ f)
    (hw : ∀ i, Real.log f ≤ X.w i) (q : (setup X).S) : nu (setup X) q ≤ (v0 * f)⁻¹ := by
  rw [nu_eq]
  have hf0 : 0 < f := by linarith
  have h1 : f ≤ (vS q : ℝ) + 1 := by
    have e1 : f = Real.exp (Real.log f) := (Real.exp_log hf0).symm
    have e2 : Real.exp (Real.log f) ≤ Real.exp (X.w ((setup X).band q)) :=
      Real.exp_le_exp.2 (hw _)
    have e3 := vS_gt hB q
    linarith
  apply inv_anti₀ (mul_pos hv0 hf0)
  exact mul_le_mul (hV _) h1 hf0.le (le_trans hv0.le (hV _))

open Classical in
/-- Every band has `ν`-mass at most `1` (line 771: `∑_p ν_i(p) ≤ 1`). -/
theorem band_mass (hV : ∀ i, 0 < Vb X i) (i : Fin (setup X).K) :
    ∑ p ∈ Finset.univ.filter (fun p => (setup X).band p = i), nu (setup X) p ≤ 1 := by
  let F := Finset.univ.filter (fun p : (setup X).S => (setup X).band p = i)
  let g : ℕ → ℝ := fun p => (Vb X i * ((p : ℝ) + 1))⁻¹
  have hg0 : ∀ p, 0 ≤ g p := fun p => inv_nonneg.2 (mul_nonneg (hV i).le (by positivity))
  have h1 : ∑ p ∈ F, nu (setup X) p = ∑ p ∈ F, g (vS p) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [nu_eq, (Finset.mem_filter.1 hp).2]
  have h2 : ∑ p ∈ F, g (vS p) = ∑ p ∈ F.image vS, g p := by
    rw [Finset.sum_image]
    intro p hp q hq h
    exact site_ext ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm) h
  have h3 : ∑ p ∈ F.image vS, g p ≤ ∑ p ∈ P X i, g p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact vS_mem (Finset.mem_filter.1 hq).2
    · intro p _ _; exact hg0 p
  have h4 : ∑ p ∈ P X i, g p ≤ ∑ p ∈ P X i, (Vb X i)⁻¹ * (1 / (p : ℝ)) := by
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : (0 : ℝ) < p := by
      have := (Finset.mem_filter.1 hp).2.pos
      exact_mod_cast this
    simp only [g]
    rw [one_div, ← mul_inv]
    exact inv_anti₀ (mul_pos (hV i) hp2) (mul_le_mul_of_nonneg_left (by linarith) (hV i).le)
  have h5 : ∑ p ∈ P X i, (Vb X i)⁻¹ * (1 / (p : ℝ)) = 1 := by
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ (hV i).ne'
  calc ∑ p ∈ Finset.univ.filter (fun p => (setup X).band p = i), nu (setup X) p
      = ∑ p ∈ F, nu (setup X) p := rfl
    _ ≤ 1 := by rw [h1, h2]; exact (h3.trans h4).trans h5.le

/-- The Schur weight `wt s = ∏_{p ∈ G_s \ H} n_p^{-1/2}`. -/
noncomputable def wt (H : Finset (setup X).S) (s : Above (setup X) H) : ℝ :=
  ∏ p ∈ grp s.1 \ H, (Real.sqrt (n (setup X) p : ℝ))⁻¹

theorem n_pos (p : (setup X).S) : (0 : ℝ) < (n (setup X) p : ℝ) := by
  rw [n_eq]; positivity

theorem wt_pos (H : Finset (setup X).S) (s : Above (setup X) H) : 0 < wt H s :=
  Finset.prod_pos (fun p _ => inv_pos.2 (Real.sqrt_pos.2 (n_pos p)))

theorem norm_prod_ov (A : Finset (setup X).S) :
    ‖∏ p ∈ A, ov (setup X) p‖ = ∏ p ∈ A, (Real.sqrt (n (setup X) p : ℝ))⁻¹ := by
  rw [norm_prod]
  apply Finset.prod_congr rfl
  intro p _
  unfold ov
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]

/-- The scalar of (eq:A) times `(J+1)^K` is `∏_i V_i⁻¹`. -/
theorem scalar_eq :
    ((X.J : ℂ) + 1) ^ X.K * ((∏ i : Fin X.K, (Vb X i * ((X.J : ℝ) + 1))⁻¹ : ℝ) : ℂ) =
      ((∏ i : Fin X.K, (Vb X i)⁻¹ : ℝ) : ℂ) := by
  have hJ : ((X.J : ℝ) + 1) ≠ 0 := by positivity
  have hr : ((X.J : ℝ) + 1) ^ X.K * ∏ i : Fin X.K, (Vb X i * ((X.J : ℝ) + 1))⁻¹ =
      ∏ i : Fin X.K, (Vb X i)⁻¹ := by
    rw [Finset.prod_congr rfl (fun i _ => mul_inv (Vb X i) ((X.J : ℝ) + 1)),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
      mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ hJ), mul_one]
  have hc : ((X.J : ℂ) + 1) ^ X.K = ((((X.J : ℝ) + 1) ^ X.K : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, ← Complex.ofReal_mul, hr]

/-- Pin (d): `T^enl = T` on the pairs with `G ∩ G' = H`. -/
theorem tenl_eq_th (k : Kern) (H : Finset (setup X).S) (hH : IsShared (setup X) H)
    (s t : Above (setup X) H) (h : grp s.1 ∩ grp t.1 = H) :
    Tenl X k H s t = TH (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) H s t := by
  have hJ : Joined (setup X) s.1 t.1 := by
    intro i; rw [h]; exact hH i
  have hst : grp s.1 \ grp t.1 = grp s.1 \ H := by
    rw [← Finset.sdiff_inter_self_left, h]
  have hts : grp t.1 \ grp s.1 = grp t.1 \ H := by
    rw [← Finset.sdiff_inter_self_left, Finset.inter_comm, h]
  have hD : Dprod X s.1 t.1 = prodS X H := by unfold Dprod prodS; rw [h]
  have ha : aprod X s.1 t.1 = prodS X (grp t.1 \ H) := by unfold aprod prodS; rw [hts]
  have hb : bprod X s.1 t.1 = prodS X (grp s.1 \ H) := by unfold bprod prodS; rw [hst]
  unfold TH Nmat AAAof Tenl kPsi
  rw [ite_eq_left h, hst, hts, hD, ha, hb]
  have e : (((setup X).J : ℂ) + 1) ^ (setup X).K *
      ((∏ i, ((setup X).V i * (((setup X).J : ℝ) + 1))⁻¹ : ℝ) : ℂ) =
      ((∏ i : Fin X.K, (Vb X i)⁻¹ : ℝ) : ℂ) := scalar_eq
  by_cases hg : Good X k s.1 ∧ Good X k t.1
  · rw [ite_eq_left hg, ite_eq_left (show Joined (setup X) s.1 t.1 ∧ Good X k s.1 ∧ Good X k t.1 from
      ⟨hJ, hg⟩), ← e]
    ring
  · rw [ite_eq_right hg, ite_eq_right (show ¬ (Joined (setup X) s.1 t.1 ∧ Good X k s.1 ∧ Good X k t.1) from
      fun h' => hg h'.2)]
    ring

/-- The entries of `T^enl - T`. -/
theorem M_apply (k : Kern) (H : Finset (setup X).S) (hH : IsShared (setup X) H)
    (s t : Above (setup X) H) :
    (Tenl X k H - TH (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) H) s t =
      if grp s.1 ∩ grp t.1 = H then 0 else Tenl X k H s t := by
  rw [Matrix.sub_apply]
  by_cases h : grp s.1 ∩ grp t.1 = H
  · rw [ite_eq_left h, tenl_eq_th k H hH s t h, sub_self]
  · rw [ite_eq_right h]
    unfold TH
    rw [ite_eq_right h, sub_zero]

/-- `‖T^enl(s,t)‖ ≤ ∏_i V_i⁻¹ · wt s · wt t · ‖Ψ‖`. -/
theorem tenl_norm_le (k : Kern) (H : Finset (setup X).S) (hV : ∀ i, 0 < Vb X i)
    (s t : Above (setup X) H) :
    ‖Tenl X k H s t‖ ≤ (∏ i : Fin X.K, (Vb X i)⁻¹) * wt H s * wt H t *
      ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
        (prodS X (grp s.1 \ H))‖ := by
  classical
  have hc : 0 ≤ ∏ i : Fin X.K, (Vb X i)⁻¹ := Finset.prod_nonneg (fun i _ => (inv_pos.2 (hV i)).le)
  unfold Tenl
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc,
    norm_prod_ov, norm_prod_ov]
  have hind : ‖(if Good X k s.1 ∧ Good X k t.1 then (1 : ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp
  have hw1 := (wt_pos H s).le
  have hw2 := (wt_pos H t).le
  unfold wt at hw1 hw2 ⊢
  calc ‖(if Good X k s.1 ∧ Good X k t.1 then (1 : ℂ) else 0)‖ * (∏ i : Fin X.K, (Vb X i)⁻¹) *
        (∏ p ∈ grp s.1 \ H, (Real.sqrt (n (setup X) p : ℝ))⁻¹) *
        (∏ p ∈ grp t.1 \ H, (Real.sqrt (n (setup X) p : ℝ))⁻¹) *
        ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
          (prodS X (grp s.1 \ H))‖
      ≤ 1 * (∏ i : Fin X.K, (Vb X i)⁻¹) *
        (∏ p ∈ grp s.1 \ H, (Real.sqrt (n (setup X) p : ℝ))⁻¹) *
        (∏ p ∈ grp t.1 \ H, (Real.sqrt (n (setup X) p : ℝ))⁻¹) *
        ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
          (prodS X (grp s.1 \ H))‖ := by gcongr
    _ = _ := by ring

/-- `∏_i V_i⁻¹ · wt t² = ∏_{p ∈ G_t \ H} ν(p)`. -/
theorem c_wt_sq (H : Finset (setup X).S) (hH : IsShared (setup X) H) (t : Above (setup X) H) :
    (∏ i : Fin X.K, (Vb X i)⁻¹) * wt H t ^ 2 = ∏ p ∈ grp t.1 \ H, nu (setup X) p := by
  have hband := band_one hH t.1.2 t.2
  have h1 : ∏ i : Fin X.K, (Vb X i)⁻¹ = ∏ p ∈ grp t.1 \ H, (Vb X ((setup X).band p))⁻¹ :=
    (prod_band (grp t.1 \ H) hband (fun i => (Vb X i)⁻¹)).symm
  have h2 : wt H t ^ 2 = ∏ p ∈ grp t.1 \ H, ((n (setup X) p : ℝ))⁻¹ := by
    unfold wt
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p _
    rw [inv_pow, Real.sq_sqrt (n_pos p).le]
  rw [h1, h2, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  unfold nu
  rw [mul_inv]
  rfl

end Clean.Enl
end


-- 原模块 EnlMain
section
/-!
# module 5 of the proof of `Clean.EnlErr` (n22): assembly.

Weighted Schur test (`isBound_schur_one`) for `M = T^enl - T` at a shared `H`, with weight
`wt s = ∏_{p ∈ G_s \ H} n_p^{-1/2}`. Row sums: `‖M s t‖ wt t / wt s ≤ ∑_{x ∈ G_s \ H} 1[x ∈ G_t] m(G_t) ‖Ψ‖`
(`row_pt`); for each `x` the sum over `t` is reindexed by `(G_t, z_t)` (`reindex`), the position sum is
`psi_row` and the group sum is `group_sum`, giving `C' ν(x)`; then `ν(x) ≤ (v_0 f)⁻¹` and `|G_s \ H| = K`.
Columns are the same with `psi_col`.
-/

namespace Clean.Enl

open Reg Dirty Matrix

variable {X : Data}

open Classical in
/-- Reindex a sum over the states above `H` containing `x` by `(G, z)`. -/
theorem reindex (H : Finset (setup X).S) (x : (setup X).S) (m : Finset (setup X).S → ℝ)
    (hm : ∀ G, 0 ≤ m G) (φ : Finset (setup X).S → Count.Vec → ℝ) (hφ : ∀ G z, 0 ≤ φ G z) (C : ℝ)
    (hC : ∀ G ∈ grpsX H x, ∑ z ∈ X.Zz.points, φ G z ≤ C) :
    ∑ t : Above (setup X) H, (if x ∈ grp t.1 then m (grp t.1) * φ (grp t.1) (pos t.1).1 else 0)
      ≤ C * ∑ G ∈ grpsX H x, m G := by
  rw [← Finset.sum_filter]
  let e : Above (setup X) H → Finset (setup X).S × Count.Vec := fun t => (grp t.1, (pos t.1).1)
  have he : Function.Injective e := by
    intro t1 t2 h
    simp only [e, Prod.mk.injEq] at h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext h.2
    · exact h.1
  calc ∑ t ∈ Finset.univ.filter (fun t : Above (setup X) H => x ∈ grp t.1),
        m (grp t.1) * φ (grp t.1) (pos t.1).1
      = ∑ y ∈ (Finset.univ.filter (fun t : Above (setup X) H => x ∈ grp t.1)).image e,
          m y.1 * φ y.1 y.2 := by
        rw [Finset.sum_image (fun a _ b _ h => he h)]
    _ ≤ ∑ y ∈ grpsX H x ×ˢ X.Zz.points, m y.1 * φ y.1 y.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
          have hx := (Finset.mem_filter.1 ht).2
          refine Finset.mem_product.2 ⟨?_, (pos t.1).2⟩
          simp only [grpsX, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨t.1.2, t.2, hx⟩
        · intro y _ _
          exact mul_nonneg (hm _) (hφ _ _)
    _ = ∑ G ∈ grpsX H x, m G * ∑ z ∈ X.Zz.points, φ G z := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro G _
        rw [Finset.mul_sum]
    _ ≤ ∑ G ∈ grpsX H x, m G * C := by
        apply Finset.sum_le_sum
        intro G hG
        exact mul_le_mul_of_nonneg_left (hC G hG) (hm G)
    _ = C * ∑ G ∈ grpsX H x, m G := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro G _
        ring

/-- If `G_s ∩ G_t ≠ H`, some `x ∈ G_s \ H` lies in `G_t` (the paper's `a_i = b_i`). -/
theorem ind_le (H : Finset (setup X).S) (s t : Above (setup X) H) (h : grp s.1 ∩ grp t.1 ≠ H) :
    (1 : ℝ) ≤ ∑ x ∈ grp s.1 \ H, (if x ∈ grp t.1 then (1 : ℝ) else 0) := by
  have hsub : H ⊆ grp s.1 ∩ grp t.1 := Finset.subset_inter s.2 t.2
  have hss : H ⊂ grp s.1 ∩ grp t.1 := Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => h e.symm⟩
  obtain ⟨y, hy, hyH⟩ := Finset.exists_of_ssubset hss
  have hy' : y ∈ grp s.1 \ H := Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hy).1, hyH⟩
  calc (1 : ℝ) = (if y ∈ grp t.1 then (1 : ℝ) else 0) := by
        rw [ite_eq_left (Finset.mem_inter.1 hy).2]
    _ ≤ ∑ x ∈ grp s.1 \ H, (if x ∈ grp t.1 then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun x => if x ∈ grp t.1 then (1 : ℝ) else 0)
          (fun x _ => by split_ifs <;> norm_num) hy'

/-- `Q ≤ ∑_{x ∈ A} 1[x ∈ B] Q` when the indicator sum is `≥ 1` and `Q ≥ 0`. -/
theorem le_ind_sum (A B : Finset (setup X).S) (Q : ℝ) (hQ : 0 ≤ Q)
    (h : (1 : ℝ) ≤ ∑ x ∈ A, (if x ∈ B then (1 : ℝ) else 0)) :
    Q ≤ ∑ x ∈ A, (if x ∈ B then Q else 0) := by
  have e : ∑ x ∈ A, (if x ∈ B then Q else 0) = (∑ x ∈ A, (if x ∈ B then (1 : ℝ) else 0)) * Q := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> ring
  rw [e]
  exact le_mul_of_one_le_left hQ h

section Main

variable (k : Kern) (H : Finset (setup X).S)

/-- Row entries. -/
theorem row_pt (hH : IsShared (setup X) H) (hV : ∀ i, 0 < Vb X i) (s t : Above (setup X) H) :
    ‖(Tenl X k H - TH (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) H) s t‖ *
        (wt H t / wt H s) ≤
      ∑ x ∈ grp s.1 \ H, (if x ∈ grp t.1 then (∏ p ∈ grp t.1 \ H, nu (setup X) p) *
        ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
          (prodS X (grp s.1 \ H))‖ else 0) := by
  have hm : 0 ≤ ∏ p ∈ grp t.1 \ H, nu (setup X) p :=
    Finset.prod_nonneg (fun p _ => (nu_pos hV p).le)
  have hnn : 0 ≤ ∑ x ∈ grp s.1 \ H, (if x ∈ grp t.1 then (∏ p ∈ grp t.1 \ H, nu (setup X) p) *
        ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
          (prodS X (grp s.1 \ H))‖ else 0) :=
    Finset.sum_nonneg (fun x _ => by split_ifs; exact mul_nonneg hm (norm_nonneg _); exact le_rfl)
  rw [M_apply k H hH s t]
  split_ifs with h
  · rw [norm_zero, zero_mul]; exact hnn
  · have hws := wt_pos H s
    have hwt := wt_pos H t
    have hrat : 0 ≤ wt H t / wt H s := div_nonneg hwt.le hws.le
    calc ‖Tenl X k H s t‖ * (wt H t / wt H s)
        ≤ (∏ i : Fin X.K, (Vb X i)⁻¹) * wt H s * wt H t *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ * (wt H t / wt H s) :=
          mul_le_mul_of_nonneg_right (tenl_norm_le k H hV s t) hrat
      _ = ((∏ i : Fin X.K, (Vb X i)⁻¹) * wt H t ^ 2) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ := by
          field_simp
      _ = (∏ p ∈ grp t.1 \ H, nu (setup X) p) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ := by rw [c_wt_sq H hH t]
      _ ≤ _ := le_ind_sum _ _ _ (mul_nonneg hm (norm_nonneg _)) (ind_le H s t h)

/-- Column entries. -/
theorem col_pt (hH : IsShared (setup X) H) (hV : ∀ i, 0 < Vb X i) (s t : Above (setup X) H) :
    ‖(Tenl X k H - TH (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) H) s t‖ *
        (wt H s / wt H t) ≤
      ∑ x ∈ grp t.1 \ H, (if x ∈ grp s.1 then (∏ p ∈ grp s.1 \ H, nu (setup X) p) *
        ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
          (prodS X (grp s.1 \ H))‖ else 0) := by
  have hm : 0 ≤ ∏ p ∈ grp s.1 \ H, nu (setup X) p :=
    Finset.prod_nonneg (fun p _ => (nu_pos hV p).le)
  have hnn : 0 ≤ ∑ x ∈ grp t.1 \ H, (if x ∈ grp s.1 then (∏ p ∈ grp s.1 \ H, nu (setup X) p) *
        ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
          (prodS X (grp s.1 \ H))‖ else 0) :=
    Finset.sum_nonneg (fun x _ => by split_ifs; exact mul_nonneg hm (norm_nonneg _); exact le_rfl)
  rw [M_apply k H hH s t]
  split_ifs with h
  · rw [norm_zero, zero_mul]; exact hnn
  · have hws := wt_pos H s
    have hwt := wt_pos H t
    have hrat : 0 ≤ wt H s / wt H t := div_nonneg hws.le hwt.le
    have h' : grp t.1 ∩ grp s.1 ≠ H := by rw [Finset.inter_comm]; exact h
    calc ‖Tenl X k H s t‖ * (wt H s / wt H t)
        ≤ (∏ i : Fin X.K, (Vb X i)⁻¹) * wt H s * wt H t *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ * (wt H s / wt H t) :=
          mul_le_mul_of_nonneg_right (tenl_norm_le k H hV s t) hrat
      _ = ((∏ i : Fin X.K, (Vb X i)⁻¹) * wt H s ^ 2) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ := by
          field_simp
      _ = (∏ p ∈ grp s.1 \ H, nu (setup X) p) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ := by rw [c_wt_sq H hH s]
      _ ≤ _ := le_ind_sum _ _ _ (mul_nonneg hm (norm_nonneg _)) (ind_le H t s h')

end Main

/-- `Clean.EnlErr` (n22). -/
theorem enlErr : Clean.EnlErr := by
  intro hT1 X k L A0 f v0 ηm ψm T0 H hB hv0 hV hf hw hη hψ hY hsupp hcmp hH
  have hY0 : 0 < k.Y := by linarith
  have hVpos : ∀ i, 0 < Vb X i := fun i => lt_of_lt_of_le hv0 (hV i)
  have hηm : 0 ≤ ηm := le_trans (abs_nonneg _) (hη 0)
  have hψm : 0 ≤ ψm := le_trans (abs_nonneg _) (hψ 0)
  have hf0 : 0 < f := by linarith
  -- `q = L^{3A_0} ≥ 0` from the comparison bound at `n = 0`
  have hq : 0 ≤ L ^ (3 * A0) := by
    have h0 : 0 ≤ 4 * L ^ (3 * A0) / k.Y := le_trans (norm_nonneg _) (hcmp 0)
    have h1 : 0 ≤ 4 * L ^ (3 * A0) / k.Y * k.Y := mul_nonneg h0 hY0.le
    rw [div_mul_cancel₀ _ hY0.ne'] at h1
    linarith
  set Cc : ℝ := 4 * L ^ (3 * A0) / k.Y with hCc
  set C' : ℝ := ηm ^ 2 * ψm * (16 + Cc * (16 * (2 * (|T0| * k.Y) + 1))) with hC'
  set α : ℝ := Cschur X.K v0 ηm ψm T0 * (1 + L ^ (3 * A0)) * f⁻¹ with hαdef
  have hA : 0 ≤ ηm ^ 2 * ψm := mul_nonneg (sq_nonneg _) hψm
  have hC'le : C' ≤ ηm ^ 2 * ψm * (64 * (2 * |T0| + 1) * (1 + L ^ (3 * A0))) :=
    mul_le_mul_of_nonneg_left (const_le _ _ T0 hq hY) hA
  have hα : 0 ≤ α := by
    simp only [hαdef, Cschur]
    have h1 : 0 ≤ (2 * |T0| + 1) := by positivity
    have h2 : 0 ≤ v0⁻¹ := (inv_pos.2 hv0).le
    have h3 : 0 ≤ 1 + L ^ (3 * A0) := by linarith
    have h4 : 0 ≤ f⁻¹ := (inv_pos.2 hf0).le
    have hK : (0 : ℝ) ≤ (X.K : ℝ) := Nat.cast_nonneg _
    have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) hK) h1) (sq_nonneg ηm)) hψm) h2) h3) h4
    exact this
  -- the final constant
  have hfin : ∀ c : ℝ, c ≤ C' * (v0 * f)⁻¹ → ((setup X).K : ℝ) * c ≤ α := by
    intro c hc
    have hvf : 0 ≤ (v0 * f)⁻¹ := (inv_pos.2 (mul_pos hv0 hf0)).le
    have hK : (0 : ℝ) ≤ ((setup X).K : ℝ) := Nat.cast_nonneg _
    calc ((setup X).K : ℝ) * c
        ≤ ((setup X).K : ℝ) * (ηm ^ 2 * ψm * (64 * (2 * |T0| + 1) * (1 + L ^ (3 * A0))) *
            (v0 * f)⁻¹) :=
          mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right hC'le hvf)) hK
      _ = α := by
          simp only [hαdef, Cschur]
          rw [mul_inv]
          change (X.K : ℝ) * _ = _
          ring
  -- the per-site bound: `∑_t 1[x ∈ G_t] m(G_t) ‖Ψ‖ ≤ C' ν(x)`
  have hνx : ∀ x : (setup X).S, x ∉ H → ∀ (m : Finset (setup X).S → ℝ),
      m = (fun G => ∏ p ∈ G \ H, nu (setup X) p) →
      ∀ (φ : Finset (setup X).S → Count.Vec → ℝ), (∀ G z, 0 ≤ φ G z) →
      (∀ G ∈ grpsX H x, ∑ z ∈ X.Zz.points, φ G z ≤ C') →
      ∑ t : Above (setup X) H, (if x ∈ grp t.1 then m (grp t.1) * φ (grp t.1) (pos t.1).1 else 0)
        ≤ C' * nu (setup X) x := by
    intro x hx m hmdef φ hφ hC
    have hm : ∀ G, 0 ≤ m G := by
      intro G; rw [hmdef]; exact Finset.prod_nonneg (fun p _ => (nu_pos hVpos p).le)
    have hC'0 : 0 ≤ C' := by
      have hCc0 : 0 ≤ Cc := le_trans (norm_nonneg _) (hcmp 0)
      have : 0 ≤ 16 + Cc * (16 * (2 * (|T0| * k.Y) + 1)) := by positivity
      exact mul_nonneg hA this
    refine (reindex H x m hm φ hφ C' hC).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC'0
    rw [hmdef]
    exact group_sum H hH (nu (setup X)) (fun p => (nu_pos hVpos p).le) (band_mass hVpos) x hx
  apply isBound_schur_one _ (wt H) (wt_pos H) α hα
  · -- columns
    intro t
    calc ∑ s, ‖(Tenl X k H - TH (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) H) s t‖ *
          (wt H s / wt H t)
        ≤ ∑ s : Above (setup X) H, ∑ x ∈ grp t.1 \ H, (if x ∈ grp s.1 then
            (∏ p ∈ grp s.1 \ H, nu (setup X) p) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ else 0) :=
          Finset.sum_le_sum (fun s _ => col_pt k H hH hVpos s t)
      _ = ∑ x ∈ grp t.1 \ H, ∑ s : Above (setup X) H, (if x ∈ grp s.1 then
            (∏ p ∈ grp s.1 \ H, nu (setup X) p) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ else 0) := Finset.sum_comm
      _ ≤ ∑ x ∈ grp t.1 \ H, C' * nu (setup X) x := by
          apply Finset.sum_le_sum
          intro x hx
          exact hνx x (Finset.mem_sdiff.1 hx).2 _ rfl
            (fun G z => ‖Psi k z (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H)) (prodS X (G \ H))‖)
            (fun G z => norm_nonneg _)
            (fun G _ => psi_col k ηm ψm T0 X hT1 hη hψ hY0 hsupp Cc hcmp (pos t.1).1 (pos t.1).2
              _ _ _)
      _ ≤ ((setup X).K : ℝ) * (C' * (v0 * f)⁻¹) := by
          apply sum_le_K _ (band_one hH t.1.2 t.2)
          intro x _
          have hC'0 : 0 ≤ C' := by
            have hCc0 : 0 ≤ Cc := le_trans (norm_nonneg _) (hcmp 0)
            have : 0 ≤ 16 + Cc * (16 * (2 * (|T0| * k.Y) + 1)) := by positivity
            exact mul_nonneg hA this
          exact mul_le_mul_of_nonneg_left (nu_le hB v0 f hv0 hV hf hw x) hC'0
      _ ≤ α := hfin _ le_rfl
  · -- rows
    intro s
    calc ∑ t, ‖(Tenl X k H - TH (setup X) (AAAof (setup X) (Good X k) (kPsi X k)) H) s t‖ *
          (wt H t / wt H s)
        ≤ ∑ t : Above (setup X) H, ∑ x ∈ grp s.1 \ H, (if x ∈ grp t.1 then
            (∏ p ∈ grp t.1 \ H, nu (setup X) p) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ else 0) :=
          Finset.sum_le_sum (fun t _ => row_pt k H hH hVpos s t)
      _ = ∑ x ∈ grp s.1 \ H, ∑ t : Above (setup X) H, (if x ∈ grp t.1 then
            (∏ p ∈ grp t.1 \ H, nu (setup X) p) *
            ‖Psi k (pos s.1).1 (pos t.1).1 (prodS X H) (prodS X (grp t.1 \ H))
              (prodS X (grp s.1 \ H))‖ else 0) := Finset.sum_comm
      _ ≤ ∑ x ∈ grp s.1 \ H, C' * nu (setup X) x := by
          apply Finset.sum_le_sum
          intro x hx
          exact hνx x (Finset.mem_sdiff.1 hx).2 _ rfl
            (fun G z => ‖Psi k (pos s.1).1 z (prodS X H) (prodS X (G \ H)) (prodS X (grp s.1 \ H))‖)
            (fun G z => norm_nonneg _)
            (fun G _ => psi_row k ηm ψm T0 X hT1 hη hψ hY0 hsupp Cc hcmp (pos s.1).1 (pos s.1).2
              _ _ _)
      _ ≤ ((setup X).K : ℝ) * (C' * (v0 * f)⁻¹) := by
          apply sum_le_K _ (band_one hH s.1.2 s.2)
          intro x _
          have hC'0 : 0 ≤ C' := by
            have hCc0 : 0 ≤ Cc := le_trans (norm_nonneg _) (hcmp 0)
            have : 0 ≤ 16 + Cc * (16 * (2 * (|T0| * k.Y) + 1)) := by positivity
            exact mul_nonneg hA this
          exact mul_le_mul_of_nonneg_left (nu_le hB v0 f hv0 hV hf hw x) hC'0
      _ ≤ α := hfin _ le_rfl

end Clean.Enl
end


-- 原模块 CmpMeasure336
section
namespace Short336
open MeasureTheory Set Metric
open scoped BigOperators

lemma dZ_mul_bound (θ : ℝ) (h : ℤ) (k : ℕ) (hk : k ≠ 0) :
    ‖(k : ℤ) • (θ : UnitAddCircle)‖ ≤ (k : ℝ) * Dirty.dZ (θ - h / k) := by
  have hh : (((h : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨h, by simp⟩
  have he : k • ((θ - h / k : ℝ) : UnitAddCircle) = k • (θ : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    have he' : (k : ℝ) * (θ - h / k) = (k : ℝ) * θ - h := by
      field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk]
      <;> ring
    rw [he', AddCircle.coe_sub, hh, sub_zero, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  calc
    ‖(k : ℤ) • (θ : UnitAddCircle)‖ = ‖k • ((θ - h / k : ℝ) : UnitAddCircle)‖ := by
      simpa only [natCast_zsmul] using congrArg norm he.symm
    _ ≤ (k : ℝ) * ‖((θ - h / k : ℝ) : UnitAddCircle)‖ := norm_nsmul_le
    _ = (k : ℝ) * Dirty.dZ (θ - h / k) := by rw [UnitAddCircle.norm_eq]; rfl

noncomputable def arcPreimage (k : ℕ) (r : ℝ) : Set ℝ :=
  Ico 0 1 ∩ (fun θ : ℝ => (k : ℤ) • (θ : UnitAddCircle)) ⁻¹'
    closedBall 0 ((k : ℝ) * r)

lemma arcPreimage_subset (k : ℕ) (r : ℝ) : arcPreimage k r ⊆ Ico 0 1 := inter_subset_left

lemma measure_arcPreimage (k : ℕ) (hk : k ≠ 0) (r : ℝ) (hr : 0 ≤ r) :
    volume.real (arcPreimage k r) ≤ 2 * k * r := by
  have hp := (Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle)
      (by exact_mod_cast hk : (k : ℤ) ≠ 0)).comp (AddCircle.measurePreserving_mk 1 0)
  have hm : MeasurableSet ((fun θ : ℝ => (k : ℤ) • (θ : UnitAddCircle)) ⁻¹'
      closedBall 0 ((k : ℝ) * r)) := measurableSet_closedBall.preimage hp.measurable
  have he := hp.measure_preimage
    (s := closedBall (0 : UnitAddCircle) ((k : ℝ) * r))
    measurableSet_closedBall.nullMeasurableSet
  simp only [zero_add] at he
  rw [← restrict_Ico_eq_restrict_Ioc] at he
  change (volume.restrict (Ico (0 : ℝ) 1))
      ((fun θ : ℝ => (k : ℤ) • (θ : UnitAddCircle)) ⁻¹'
        closedBall (0 : UnitAddCircle) ((k : ℝ) * r)) = _ at he
  rw [Measure.restrict_apply hm, inter_comm] at he
  change volume (arcPreimage k r) = _ at he
  rw [Measure.real, he, AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  exact (min_le_right _ _).trans_eq (by ring)

lemma measure_M1_bound (L A0 Y : ℝ) (hL : 0 ≤ L) (hY : 0 ≤ Y) :
    volume.real (Dirty.M1 L A0 Y) ≤ 4 * L ^ (3 * A0) / Y := by
  classical
  let Q := L ^ A0
  let r := 2 * Q / Y
  let N := ⌊Q⌋₊
  let s := Finset.Icc 1 N
  have hQ : 0 ≤ Q := Real.rpow_nonneg hL _
  have hr : 0 ≤ r := by positivity
  have hs (k : ℕ) (hk : k ∈ s) : k ≠ 0 ∧ (k : ℝ) ≤ Q := by
    have hm := Finset.mem_Icc.mp hk
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast hm.2
    exact ⟨by omega, hkN.trans (Nat.floor_le hQ)⟩
  have hsub : Dirty.M1 L A0 Y ⊆ ⋃ k ∈ s, arcPreimage k r := by
    rintro θ ⟨hθ0, hθ1, k, h, hk, hkQ, _hgcd, hd⟩
    have hk0 : k ≠ 0 := by omega
    have hks : k ∈ s := Finset.mem_Icc.mpr ⟨hk, (Nat.le_floor_iff' hk0).mpr hkQ⟩
    refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hks, ?_⟩⟩
    refine ⟨⟨hθ0, hθ1⟩, ?_⟩
    change dist ((k : ℤ) • (θ : UnitAddCircle)) 0 ≤ (k : ℝ) * r
    rw [dist_zero_right]
    exact (dZ_mul_bound θ h k hk0).trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg k))
  have hunion : (⋃ k ∈ s, arcPreimage k r) ⊆ Ico 0 1 := by
    intro θ hθ
    rcases mem_iUnion.mp hθ with ⟨k, hθ⟩
    rcases mem_iUnion.mp hθ with ⟨_, hθ⟩
    exact hθ.1
  have hfin : volume (⋃ k ∈ s, arcPreimage k r) ≠ ⊤ :=
    measure_ne_top_of_subset hunion (by simp)
  calc
    volume.real (Dirty.M1 L A0 Y) ≤ volume.real (⋃ k ∈ s, arcPreimage k r) :=
      measureReal_mono hsub hfin
    _ ≤ ∑ k ∈ s, volume.real (arcPreimage k r) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ s, 2 * Q * r := by
      apply Finset.sum_le_sum
      intro k hk
      exact (measure_arcPreimage k (hs k hk).1 r hr).trans
        (by nlinarith [mul_nonneg (sub_nonneg.mpr (hs k hk).2) hr])
    _ = (N : ℝ) * (2 * Q * r) := by simp [s, Nat.card_Icc]
    _ ≤ Q * (2 * Q * r) := mul_le_mul_of_nonneg_right (Nat.floor_le hQ) (by positivity)
    _ = 4 * L ^ (3 * A0) / Y := by
      have he : L ^ (3 * A0) = Q ^ (3 : ℕ) := by
        rw [mul_comm (3 : ℝ), Real.rpow_mul hL]
        norm_num [Q]
      rw [he]
      dsimp [r]
      ring

end Short336
end

#print axioms C1P332.c1
#print axioms C2P.main
#print axioms Clean.Enl.enlErr
#print axioms Short336.measure_M1_bound
