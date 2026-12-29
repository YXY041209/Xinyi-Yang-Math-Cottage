module

public import GrhPort.G389_6
public import New.Reduction.Data.AdmissibleData
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import GrhPort.G222_8
public import GrhPort.G246_9
public import GrhPort.G213_6
public import Lib.Shimura.HeckeTower.HeckeData
public import GrhPort.G372_8

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.GLn.Branching.IntegralMap
section GrhPort0

/-!
# Branching from GL(n+1) to GL(n) × GL(1): integral equivariant branching maps

This file constructs the integral branching map from `GL(n + 1)` to `GL(n) × GL(1)` from its
value at one point, proves its norm bound, and shows that it spans the maps that are equivariant
for the unitary block group. Vectors are coordinates indexed by `New.WeylIndexFamily n κ`
(standard fillings), and `New.schur κ z` is the matrix of `z` in these coordinates. `New.weylRep κ
e` is its twist by `det ^ e` on invertible matrices, `New.weylNormSq` is the squared norm for the
Gram matrix, and `New.GL.blockScalar ι g s` is the matrix `diag(g, s)`.

## Main definitions and results

* `New.SpansBranchingMaps`: a matrix spans the maps that are equivariant for the unitary block
  group.
* `New.GL.exists_int_branching_of_weylKernel`: an integral equivariant matrix from its value at one
  point.
* `New.exists_branching_matrix`: the branching map, its norm bound and its uniqueness.

Notions from other files:
* `New.rankAt`: The number of elements of the finite row type n_τ at the place τ;
  `New.GL.rowEquivFin n τ : n τ ≃ Fin (rankAt n τ)` is the fixed numbering of these rows, and a
  row's position is its number.
* `New.permArray`: For maps e_τ from rows to natural numbers, the array over R whose entry at row
  (τ,a), column i is 1 if e_τ(a)=i and 0 otherwise.
* `New.toPoly`: The linear map from coordinate vectors ξ to polynomials, ξ ↦ Σ_i (Gξ)_i b_i, with G
  the Gram matrix `New.weylGram` (`New.weylGramOver` is its image over another ring) and b_i the
  basis `New.nablaBasis` of products of minors; `New.GL.nablaCombination` is ξ ↦ Σ_i ξ_i b_i.
* `New.weylEval`: For an array y, the evaluation vector `ev_y` with entries b_i(y); its polynomial
  under `New.toPoly` is `New.weylKernel n κ y`.
* `New.GL.branchVector`: the product of the leading minors to the powers `γ` with the new row first
  and to the powers `κ'` with the new row last.

## Relation to the literature

Branching from GL(n+1) to GL(n) with multiplicity one. Here the branching map is given for one
interlacing pair as an integer matrix that is equivariant over every field of characteristic 0 and
satisfies an explicit norm bound, and every unitarily equivariant map is a multiple of it. That it
is non-zero is not part of the statement. Source: Goodman, Wallach 2009, Theorem 8.1.1;
Zhelobenko, Compact Lie Groups and their Representations, 1973, ch. X; Molev, Gelfand-Tsetlin bases
for classical Lie algebras, arXiv math/0211289.
-/

noncomputable section

section Branching

open MvPolynomial Finset Fintype Matrix ComplexOrder Norms.L2Operator RingHom

namespace New.GL

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {n N : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (N τ)]
  [∀ τ : Φ, DecidableEq (N τ)] (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ N τ) {κ κ₀ γ κ' : Φ → ℕ → ℕ}

/-- `New.SpansBranchingMaps ι e₀ e A` says that `A` spans the complex maps that are equivariant for
the unitary points of the block group: let `T` be a complex matrix such that, for every tuple `g`
of unitary matrices (`(g τ)ᴴ * g τ = 1`), some `x` with blocks `x τ = diag(g τ, 1)` along `ι`
satisfies `T * ρ_{κ,e}(x) = ρ_{κ₀,e₀}(g) * T`; then `T` is a multiple of `A`. Here `ρ_{κ,e}` is
`New.weylRep κ e`, the Schur matrix times the powers `e τ` of the determinants, and
`New.GL.blockScalar ι g 1` is the block matrix `diag(g τ, 1)`. -/
def _root_.New.SpansBranchingMaps (e₀ e : Φ → ℤ)
    (A : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N κ) ℂ) : Prop :=
  ∀ T : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N κ) ℂ,
    (∀ g : ∀ τ : Φ, GL (n τ) ℂ, (∀ τ : Φ, (g τ).valᴴ * (g τ).val = 1) →
      ∃ x : (τ : Φ) → GL (N τ) ℂ,
        (∀ τ : Φ, (x τ).val = blockScalar ι (fun τ : Φ ↦ (g τ).val) 1 τ) ∧
        T * weylRep κ e x = weylRep κ₀ e₀ g * T) →
    ∃ a : ℂ, T = a • A

/-- There is a complex vector `v` whose images `schur κ (diag(g, 1)) *ᵥ v`, for `g` ranging over
tuples of lower triangular matrices on the rows `n τ`, span the whole space: a row vector `r`
killing all of them is zero. Here `schur κ` is the Schur matrix, acting on the vectors indexed by
`WeylIndexFamily N κ`, `diag(g, 1)` is `blockScalar ι g 1`, and "lower triangular" is written
`(g τ)ᵀ.BlockTriangular (rowEquivFin n τ)` for the fixed numbering `rowEquivFin n τ` of the rows.

This cyclic vector gives multiplicity at most one in the branching rule from GL (n + 1) to GL n
(`New.GL.spansBranchingMaps_of_equivariant`). -/
lemma exists_cyclic_lower_triangular (κ : Φ → ℕ → ℕ) :
    ∃ v : WeylIndexFamily N κ → ℂ, ∀ r : WeylIndexFamily N κ → ℂ,
      (∀ g : (τ : Φ) → Matrix (n τ) (n τ) ℂ, (∀ τ : Φ, (g τ)ᵀ.BlockTriangular (rowEquivFin n τ)) →
        r ⬝ᵥ schur κ (blockScalar ι g 1) *ᵥ v = 0) →
      r = 0 := by
  -- Let `u` be the identity matrix with new row `(1, …, 1)` and `v` the evaluation vector at the
  -- permutation array `permArray E` of the row order `E` (new row last); the cyclic vector is
  -- `schur κ u *ᵥ v`.
  -- The map `M ↦ (u + M - u * U M) * (1 + U M)` is a submersion at `0`, and the polynomial
  -- function `z ↦ r ⬝ᵥ schur κ z *ᵥ v` vanishes on its image, hence everywhere.
  -- Below, `(1 - u • U) M` is `M - u * U M`.
  let E : ∀ τ : Φ, N τ ≃ Fin (rankAt N τ) := newRowOrder ι ⊤
  let u (τ : Φ) : Matrix (N τ) (N τ) ℂ := of fun a c ↦ if a = ι τ (.inr ()) ∨ a = c then 1 else 0
  let v : WeylIndexFamily N κ → ℂ := weylEval N κ (permArray fun (τ : Φ) (a : N τ) ↦ (E τ a : ℕ))
  -- `U M` is upper triangular for the order `E`, equals `M` above the diagonal, and its column
  -- sums are the new row of `M`.
  let U₀ (M : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) (τ : Φ) : Matrix (N τ) (N τ) ℂ := of fun a c ↦
    (if E τ a < E τ c then M τ a c else 0) +
      if a = c then M τ (ι τ (.inr ())) c - ∑ d with E τ d < E τ c, M τ d c else 0
  have hU₀_linear : IsLinearMap ℂ U₀ := by
    constructor
    · simp [U₀, funext_iff, sum_add_distrib]
      grind
    · simp [U₀, funext_iff, ← mul_sum]
      grind
  let U : (∀ τ : Φ, Matrix (N τ) (N τ) ℂ) →L[ℂ] ∀ τ : Φ, Matrix (N τ) (N τ) ℂ :=
    (hU₀_linear.mk' U₀).toContinuousLinearMap
  refine ⟨schur κ u *ᵥ v, fun r hr ↦ ?_⟩
  -- The new row of `u * U M` is that of `M` and its other rows are those of `U M`; so the first
  -- factor has new row `(1, …, 1)` and zeros above the diagonal in the other rows.
  have h_factor (M : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) :
      ∃ g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ, (∀ τ : Φ, (g τ)ᵀ.BlockTriangular (rowEquivFin n τ)) ∧
        u + (1 - u • U) M = blockScalar ι g 1 * u := by
    refine ⟨fun τ ↦ ((1 + M - U M) τ).submatrix (ι τ ∘ .inl) (ι τ ∘ .inl), ?_⟩
    simp [funext_iff, ← ext_iff, Matrix.mul_apply, reindex_equiv (ι _), u, U, U₀, E, newRowOrder,
      sum_filter, BlockTriangular, Fin.top_eq_last, Matrix.one_apply, sub_eq_zero,
      blockScalar.eq_unfold, sum_add_distrib]
    grind -order
  -- The upper triangular second factor only scales `v`.
  have h_eigen (M : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) : schur κ (fun τ : Φ ↦ 1 + U M τ) *ᵥ v =
      (∏ τ : Φ, ∏ a : N τ, (1 + U M) τ a a ^ diagramWeight (rankAt N) κ (τ, E τ a)) • v := by
    have h_upper (τ : Φ) : (1 + U M τ)ᵀᵀ.BlockTriangular (E τ) := by
      simp [U, U₀, BlockTriangular, Matrix.one_apply]
      grind
    -- Both sides are coordinates of the kernel at `permArray E`, substituted by `1 + U M`.
    exact toPoly_injective (by simpa [v] using rowSubst_weylKernel_permArray E _ h_upper)
  let P : MvPolynomial ((τ : Φ) × N τ × N τ) ℂ := C ∘ r ⬝ᵥ schur κ (genericMatrixAt ℂ N) *ᵥ C ∘ v
  have hP (z : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) : evalMatrix z P = r ⬝ᵥ schur κ z *ᵥ v := by
    simp [P, Function.comp_def, map_dotProduct, map_mulVec]
  have h_vanish (M : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) :
      evalMatrix ((u + (1 - u • U) M) * (1 + U M)) P = 0 := by
    obtain ⟨g, hg, hM⟩ := h_factor M
    rw [hM, hP]
    simp [Pi.mul_def, hr g hg, schur_mul_left, h_eigen, ← mulVec_mulVec, mulVec_smul]
  have h_zero (z : ∀ τ : Φ, Matrix (N τ) (N τ) ℂ) : r ⬝ᵥ schur κ z *ᵥ v = 0 := by
    rw [← hP]
    refine eq_zero_of_submersion analyticOnNhd_evalMatrix
      (((1 - u • U).hasStrictFDerivAt.const_add u).fun_mul' (U.hasStrictFDerivAt.const_add 1))
      (a := 0) ?_ (.of_forall h_vanish) z
    -- Product rule; as `U 0 = 0`, the derivative at `0` is `u * U M + (M - u * U M) = M`.
    simp [Module.End.one_eq_id]
  -- The vectors `schur κ g *ᵥ v` span (`ext_schur_weylEval`), and `r` is orthogonal to all of them.
  refine (dotProductEquiv ℂ (WeylIndexFamily N κ)).injective (ext_schur_weylEval E fun g ↦ ?_)
  simpa [v] using h_zero fun τ : Φ ↦ (g τ).val

/-- The kernel of the branching map: for arrays `x` (rows `n`) and `y` (rows `N`) over a commutative
ring `S`, the value of `branchVector S ι γ κ'` at `diag(xᵀ, 1) y`, where `xᵀ` is the transposed
square part of `x` in the row order `rowEquivFin`. -/
private def branchKernel (γ κ' : Φ → ℕ → ℕ) {S : Type} [CommRing S] (x : Sigma n × ℕ → S)
    (y : Sigma N × ℕ → S) : S :=
  eval y (rowSubst (blockScalar ι (fun τ : Φ ↦ (squarePart (rowEquivFin n) x τ)ᵀ) 1)
    (branchVector S ι γ κ'))

variable (n) in
/-- The linear map `θ ↦ toPoly n κ₀ θ * detPow S n d` with `d τ = κ' τ (rankAt n τ)`: the
polynomial of the coordinate vector `θ` times the powers `d τ` of the determinants. -/
private def detPowToPoly (κ₀ κ' : Φ → ℕ → ℕ) (S : Type) [CommRing S] :
    (WeylIndexFamily n κ₀ → S) →ₗ[S] MatrixPoly (Sigma n) S :=
  .mulRight S (detPow S n fun τ : Φ ↦ κ' τ (rankAt n τ)) ∘ₗ toPoly n κ₀

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (N τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- A ring homomorphism `φ` commutes with `branchKernel`: it sends the kernel at `x` and `y` to
the kernel at `φ ∘ x` and `φ ∘ y`. -/
private lemma map_branchKernel {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T)
    (x : Sigma n × ℕ → S) (y : Sigma N × ℕ → S) :
    φ (branchKernel ι γ κ' x y) =
      branchKernel ι γ κ' (fun p : Sigma n × ℕ ↦ φ (x p)) fun p : Sigma N × ℕ ↦ φ (y p) := by
  simp [branchKernel, branchVector, weylKernel, eval_rowSubst, reindex_equiv (ι _), map_eval,
    apply_ite, blockScalar.eq_unfold, squarePart, permArray, Function.comp_def]

omit [∀ τ : Φ, DecidableEq (N τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- In `y`, `branchKernel` is a semi-invariant of the upper triangular group: replacing `y` by
`borelMul Sigma.fst b y` multiplies it by the diagonal entries of `b` to the powers given by the
weights of `γ` and `κ'`. -/
private lemma branchKernel_borelMul {S : Type} [CommRing S] (b : Φ × ℕ × ℕ → S)
    (x : Sigma n × ℕ → S) (y : Sigma N × ℕ → S) :
    branchKernel ι γ κ' x (borelMul Sigma.fst b y) =
      ((diagramWeight (rankAt N) γ + diagramWeight (rankAt N) κ').prod
        fun (p : Φ × ℕ) (k : ℕ) ↦ b (p.1, p.2, p.2) ^ k) * branchKernel ι γ κ' x y := by
  -- `branchVector` is a product of two kernels, each a semi-invariant; so is its substitution.
  have h_mem : branchVector S ι γ κ' ∈
      nabla S Sigma.fst (diagramWeight (rankAt N) γ + diagramWeight (rankAt N) κ') :=
    SetLike.mul_mem_graded (weylKernel_mem_nablaFamily _) (weylKernel_mem_nablaFamily _)
  simpa only [aeval_eq_eval, branchKernel] using mem_nabla.mp (rowSubst_mem_nabla _ h_mem) S b y

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (N τ)] in
/-- Let `y'` be the array `diag(g, s) y` and `x'` the array `gᵀ x`. The kernel at `x` and `y'` is
the kernel at `x'` and `y` times the product of the powers
`s τ ^ diagramWeight (rankAt N) γ (τ, 0)`. -/
private lemma branchKernel_blockScalar {S : Type} [CommRing S] (g : ∀ τ : Φ, Matrix (n τ) (n τ) S)
    (s : Φ → S) (x : Sigma n × ℕ → S) (y : Sigma N × ℕ → S) :
    branchKernel ι γ κ' x (fun p : Sigma N × ℕ ↦
        ∑ a : N p.1.fst, blockScalar ι g s p.1.fst p.1.snd a * y (⟨p.1.fst, a⟩, p.2)) =
      (∏ τ : Φ, s τ ^ diagramWeight (rankAt N) γ (τ, 0)) *
        branchKernel ι γ κ' (fun p : Sigma n × ℕ ↦
          ∑ a : n p.1.fst, (g p.1.fst)ᵀ p.1.snd a * x (⟨p.1.fst, a⟩, p.2)) y := by
  -- With `a` the transposed square part of `x`, that of `gᵀ x` is `a g`. Now
  -- `diag(a, 1) diag(g, s) = diag(1, s) diag(a g, 1)`, and `diag(1, s)` scales `branchVector`.
  let a (τ : Φ) : Matrix (n τ) (n τ) S := (squarePart (rowEquivFin n) x τ)ᵀ
  have h_square : (fun τ : Φ ↦ (squarePart (rowEquivFin n) (fun p : Sigma n × ℕ ↦
      ∑ b : n p.1.fst, (g p.1.fst)ᵀ p.1.snd b * x (⟨p.1.fst, b⟩, p.2)) τ)ᵀ) =
        fun τ : Φ ↦ a τ * g τ := by
    ext τ i j
    simp [a, squarePart, Matrix.mul_apply, mul_comm]
  have h_block : (fun τ : Φ ↦ blockScalar ι a 1 τ * blockScalar ι g s τ) =
      fun τ : Φ ↦ blockScalar ι 1 s τ * blockScalar ι (fun σ : Φ ↦ a σ * g σ) 1 τ := by
    funext τ
    simp [blockScalar, fromBlocks_multiply]
  rw [branchKernel, branchKernel, h_square, ← eval_rowSubst, rowSubst_rowSubst, h_block,
    ← rowSubst_rowSubst, rowSubst_branchVector, map_smul, smul_eval]

/-- Up to the factor `∏ τ, det (g τ) ^ κ' τ (rankAt n τ)`, the Schur matrix of `g` acts on
`detPowToPoly n κ₀ κ' S θ` as the substitution `x ↦ gᵀ x`. -/
private lemma detPowToPoly_smul_schur_mulVec {S : Type} [CommRing S] [IsDomain S] [CharZero S]
    (g : ∀ τ : Φ, Matrix (n τ) (n τ) S) (θ : WeylIndexFamily n κ₀ → S) :
    detPowToPoly n κ₀ κ' S ((∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • schur κ₀ g *ᵥ θ) =
      rowSubst (fun τ : Φ ↦ (g τ)ᵀ) (detPowToPoly n κ₀ κ' S θ) := by
  -- By `toPoly_schur` the Schur matrix becomes the substitution (with no power of `det`, as the
  -- ranks agree), and by `rowSubst_detPow` the substitution scales `detPow` by
  -- `∏ τ, det (g τ) ^ κ' τ (rankAt n τ)`.
  simp [detPowToPoly, toPoly_schur, rowSubst_detPow, det_transpose]

omit [∀ τ : Φ, DecidableEq (N τ)] in
/-- Let `c` times the product of the two kernels in `hη` be `toPoly n κ₀ η`, and let `y` have new
row `(t, 0, 0, …)` and block `g` on the rows `n τ`. Expanding the minors along the new row,
`branchKernel ι γ κ' x y` is a power of `t` times the product of those two kernels and of
`det ^ d`, with `d τ = κ' τ (rankAt n τ)`, all at `gᵀ x`. So `c` times it is `detPowToPoly` of
a coordinate vector: `η` moved by `g` and scaled. -/
private lemma exists_eval_detPowToPoly_eq_mul_branchKernel {c : ℤ} {η : WeylIndexFamily n κ₀ → ℤ}
    (hη : c • (weylKernel n (fun (τ : Φ) (h : ℕ) ↦ γ τ (h + 1)) (permArray fun (τ : Φ) (a : n τ) ↦
          ((finRotate (Fintype.card (n τ))).symm (rowEquivFin n τ a) : ℕ)) *
        weylKernel n κ' (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) =
      toPoly n κ₀ η)
    (y : Sigma N × ℕ → MatrixPoly (Sigma N) ℤ)
    (hy : ∀ (τ : Φ) (j : ℕ), y (⟨τ, ι τ (.inr ())⟩, j + 1) = 0) :
    ∃ θ : WeylIndexFamily n κ₀ → MatrixPoly (Sigma N) ℤ, ∀ x : Sigma n × ℕ → MatrixPoly (Sigma N) ℤ,
      eval x (detPowToPoly n κ₀ κ' (MatrixPoly (Sigma N) ℤ) θ) = c * branchKernel ι γ κ' x y := by
  let g (τ : Φ) : Matrix (n τ) (n τ) (MatrixPoly (Sigma N) ℤ) :=
    of fun a b ↦ y (⟨τ, ι τ (.inl a)⟩, rowEquivFin n τ b)
  refine ⟨(∏ τ, ∏ h ∈ range (rankAt n τ), y (⟨τ, ι τ (.inr ())⟩, 0) ^ γ τ (h + 1)) •
    (∏ τ, (g τ).det ^ κ' τ (rankAt n τ)) • schur κ₀ g *ᵥ C ∘ η, fun x ↦ ?_⟩
  rw [map_smul, detPowToPoly_smul_schur_mulVec, detPowToPoly, LinearMap.comp_apply]
  -- Expand both sides into minors. The flags `↓←` and `-finRotate_symm_apply` keep `toPoly` and
  -- `finRotate.symm` in the form that `hη` has, for `← hη`.
  simp [↓← map_toPoly, ← hη, branchKernel, branchVector, weylKernel, rowSubst_highestPoly,
    rankAt_eq_succ ι, detPow, eval_rowSubst, mul_comm _ (x _), prod_range_succ' (_ ^ γ _ ·),
    prod_range_succ, Matrix.map, g, -finRotate_symm_apply, minor, map_det, mul_assoc,
    blockScalar.eq_unfold, squarePart, prod_mul_distrib]
  simp [det_succ_row_zero, Fin.sum_univ_succ, reindex_equiv (ι _), newRowOrder, mul_pow,
    submatrix, hy, -finRotate_symm_apply, permArray, mul_assoc, prod_mul_distrib, Fin.top_eq_last]
  rw [mul_left_comm]
  -- The minors on both sides agree up to transposition and the numbering of the rows: `congr!`
  -- pairs the factors, and each pair is closed by the same call. The hypotheses are cleared because
  -- `grind` below would also read them.
  clear g hη hy
  conv_rhs => simp +singlePass [← det_transpose, -finRotate_symm_apply]
  congr! <;> simp +instances (disch := grind) [ite_eq_right, ← Fin.eq_mk_iff_val_eq,
    Nat.mod_eq_of_lt, Fin.add_def, -finRotate_symm_apply, ← Equiv.eq_symm_apply,
    Function.swap] <;> rfl

/-- Let `c • (weylKernel n γ₁ P₁ * weylKernel n κ' P) = toPoly n κ₀ η` for an integer `c` and an
integer vector `η`, where `γ₁ τ h = γ τ (h + 1)`, `P` is the permutation array of the row order
`rowEquivFin` and `P₁` that of `rowEquivFin` shifted cyclically by one. (`New.weylKernel` is the
product of the leading minors to the powers given by the weight; `New.toPoly n κ₀` sends a
coordinate vector to its polynomial.) Then there is an integral matrix `B` with two properties. (a)
Applied on the right to `weylGramOver *ᵥ weylEval n κ₀ P`, the coordinates of `weylKernel n κ₀ P`,
it gives a vector ξ whose polynomial `nablaCombination (γ + κ')` ξ = Σ ξ_i b_i (b_i the basis minor
products) is `c • branchVector ℂ ι γ κ'`; the latter is the product of leading h×h minors to the
powers γ τ h with the added row first and κ' τ h with it last. (b) Over every field of
characteristic zero, `B * schur (γ + κ') (diag(g, s)) = χ • (schur κ₀ g * B)` with `χ = ∏ τ, s τ ^
diagramWeight (rankAt N) γ (τ, 0) * det (g τ) ^ κ' τ (rankAt n τ)`. Here `schur` is the Schur matrix
on the Weyl module and `diag(g, s)` is `blockScalar ι g s`. -/
lemma exists_int_branching_of_weylKernel {c : ℤ} {η : WeylIndexFamily n κ₀ → ℤ}
    (hη : c • (weylKernel n (fun (τ : Φ) (h : ℕ) ↦ γ τ (h + 1)) (permArray fun (τ : Φ) (a : n τ) ↦
          ((finRotate (Fintype.card (n τ))).symm (rowEquivFin n τ a) : ℕ)) *
        weylKernel n κ' (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) =
      toPoly n κ₀ η) :
    ∃ B : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ,
      -- (a)
      nablaCombination (γ + κ') ((weylGramOver *ᵥ weylEval n κ₀
          (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) ᵥ*
            B.map (Int.cast : ℤ → ℂ)) =
        (c : ℂ) • branchVector ℂ ι γ κ' ∧
      -- (b)
      ∀ (R : Type) [Field R] [CharZero R] (g : (τ : Φ) → Matrix (n τ) (n τ) R) (s : Φ → R),
        B.map (Int.cast : ℤ → R) * schur (γ + κ') (blockScalar ι g s) =
          (∏ τ : Φ, s τ ^ diagramWeight (rankAt N) γ (τ, 0) * (g τ).det ^ κ' τ (rankAt n τ)) •
            (schur κ₀ g * B.map (Int.cast : ℤ → R)) := by
  -- Say that `θ` represents `m` times the kernel at `y` if `detPowToPoly n κ₀ κ' S θ` has the
  -- values `m * branchKernel ι γ κ' x y`. We move `η` to the generic point, read off `B` from the
  -- coefficients of the kernel, and get both claims from one fact: `B ev_y` represents `c` times
  -- the kernel at `y`.
  -- Column operations on the generic point `X`, with `X₀ τ` and `X_j τ` its entries in the new row
  -- and columns `0` and `j`: column `0` is multiplied by `X₀ τ`, and column `j > 0` becomes
  -- `X₀ τ * column j - X_j τ * column 0`. They clear the new row beyond its first entry and
  -- multiply the kernel by a monomial `y ^ μ`.
  let β : Φ × ℕ × ℕ → MatrixPoly (Sigma N) ℤ := fun (τ, i, j) ↦
    (if i = j then 1 else if i = 0 then -1 else 0) * X (⟨τ, ι τ (.inr ())⟩, j - i)
  have h_new_row (τ : Φ) (j : ℕ) : borelMul Sigma.fst β X (⟨τ, ι τ (.inr ())⟩, j + 1) = 0 := by
    simp [β, borelMul, sum_range_succ', mul_comm]
  obtain ⟨θ, μ, hθ⟩ : ∃ (θ : WeylIndexFamily n κ₀ → MatrixPoly (Sigma N) ℤ) (μ : Sigma N × ℕ →₀ ℕ),
      ∀ x : Sigma n × ℕ → MatrixPoly (Sigma N) ℤ,
        eval x (detPowToPoly n κ₀ κ' (MatrixPoly (Sigma N) ℤ) θ) =
          monomial μ 1 * (branchKernel ι γ κ' x X * (c : MatrixPoly (Sigma N) ℤ)) := by
    obtain ⟨θ, hθ⟩ := exists_eval_detPowToPoly_eq_mul_branchKernel ι hη _ h_new_row
    -- `μ` is the exponent of the monomial that `branchKernel_borelMul` gives for `β`; it is found
    -- by unification in the `simpa`, so it is left as a hole.
    exact ⟨θ, _, by simpa [β, branchKernel_borelMul, Int.cast_comm, X_pow_eq_monomial,
      Finsupp.prod, ← monomial_sum_one, sum_add_distrib, mul_assoc] using hθ⟩
  -- `c` times the kernel at generic `x` and `y` is a polynomial in `y` over `ℤ[x]`. As a
  -- semi-invariant it is a combination of the basis `nablaBasis`, with coordinates `f`. The weight
  -- is written with the zero sum that `nabla_le_span_nablaBasis_mul_detPow 0` expects.
  have h_semi : c • branchKernel ι γ κ' (C ∘ (X : Sigma n × ℕ → MatrixPoly (Sigma n) ℤ)) X ∈
      nabla (MatrixPoly (Sigma n) ℤ) Sigma.fst (diagramWeight (rankAt N) (γ + κ') +
        ∑ τ : Φ, (0 : Φ → ℕ) τ • ∑ i ∈ range (rankAt N τ), Finsupp.single (τ, i) 1) := by
    simp [mem_nabla, map_branchKernel, branchKernel_borelMul, mul_left_comm, diagramWeight_add,
      aeval_def, ← coe_eval₂Hom]
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp (nabla_le_span_nablaBasis_mul_detPow 0 h_semi)
  -- Compare the coefficients of `y ^ (μ + δ)` in `hθ`: the coefficient of `y ^ δ` in that
  -- polynomial lies in the range of `detPowToPoly n κ₀ κ' ℤ`. By `coord_mem_of_coeff_mem` so do the
  -- coordinates `f j`; their preimages `B j` are the columns of the matrix.
  have h_coeff (δ : Sigma N × ℕ →₀ ℕ) :
      (c • branchKernel ι γ κ' (C ∘ (X : Sigma n × ℕ → MatrixPoly (Sigma n) ℤ)) X).coeff δ ∈
        (detPowToPoly n κ₀ κ' ℤ).range.toAddSubgroup := by
    refine ⟨fun i ↦ (θ i).coeff (μ + δ), MvPolynomial.funext fun x ↦ ?_⟩
    have h_shift : (eval (C ∘ x) (detPowToPoly n κ₀ κ' (MatrixPoly (Sigma N) ℤ) θ)).coeff (μ + δ) =
        (branchKernel ι γ κ' (fun p : Sigma n × ℕ ↦ (x p : MatrixPoly (Sigma N) ℤ)) X *
          (c : MatrixPoly (Sigma N) ℤ)).coeff δ := by
      rw [hθ, coeff_monomial_mul, one_mul]
      -- On `ℤ` the map `C` is the cast by definition.
      rfl
    simpa [← map_nablaBasis C, ← map_detPow C, detPowToPoly, weylEval, dotProduct, mulVec,
      -map_nablaBasis, -map_detPow, map_branchKernel, coeff_sum, mul_comm (eval x _), eval_toPoly,
      ← Int.cast_comm, ← zsmul_eq_mul, ← coeff_map, ← eval₂_comp] using h_shift
  have h_coord : ∀ j : WeylIndexFamily N (γ + κ'), ∃ b : WeylIndexFamily n κ₀ → ℤ,
      detPowToPoly n κ₀ κ' ℤ b = f j :=
    coord_mem_of_coeff_mem _ _ hf h_coeff
  choose B hB using h_coord
  -- Specialise `hf` at points `x` and `y` over any ring.
  have hB_kernel {T : Type} [CommRing T] (y : Sigma N × ℕ → T) (x : Sigma n × ℕ → T) :
      eval x (detPowToPoly n κ₀ κ' T ((of B)ᵀ.map (↑) *ᵥ weylEval N (γ + κ') y)) =
        c * branchKernel ι γ κ' x y := by
    simpa [← eval_map, dotProduct, detPowToPoly, ← hB, map_branchKernel, weylEval, mulVec_eq_sum,
      smul_eq_C_mul, mul_comm (eval y _), linearCombination_apply, eval_toPoly, aeval_def] using
      congrArg (eval₂ (aeval x).toRingHom y) hf
  have hB_kernel' {T : Type} [CommRing T] (y : Sigma N × ℕ → T) (x : Sigma n × ℕ → T) :
      eval x (detPowToPoly n κ₀ κ' T
        (((of (Function.swap B) :
            Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ).map (↑)) *ᵥ
          weylEval N (γ + κ') y)) =
        c * branchKernel ι γ κ' x y := by
    have hT : (of (Function.swap B) :
        Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ) =
        ((of B)ᵀ : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ) := by
      ext i j
      rfl
    rw [hT]
    exact hB_kernel y x
  refine ⟨(of B)ᵀ, MvPolynomial.funext fun y ↦ ?_, ?_⟩
  · -- For `x` the identity matrix, `det x = 1` and the kernel is `branchVector` evaluated at `y`.
    simpa [linearCombination_apply, branchKernel, detPowToPoly, detPow, ← dotProduct.eq_1,
      dotProduct_mulVec, Fin.val_inj, map.eq_1 (of _), vecMul_mulVec, ← transpose_map,
      weylGram_isSymm.eq, ← weylEval.eq_1, minor, eval_toPoly, map_det, permArray, ← diagonal.eq_1,
      blockScalar.eq_unfold, squarePart] using
      hB_kernel y (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))
  intro S _ _ g s
  -- It suffices to compare the two sides on the vectors `ev_y`, and there after applying
  -- `detPowToPoly n κ₀ κ' S`, which is injective because the product of the powers
  -- `det ^ κ' τ (rankAt n τ)` is not a zero divisor.
  refine toLin'.injective (ext_weylEval 0 (fun y _ _ ↦ ?_) Set.infinite_univ)
  refine toPoly_injective
    ((isRegular_detPow (R := S) (n := n) (e := fun τ : Φ ↦ κ' τ (rankAt n τ))).right ?_)
  change detPowToPoly n κ₀ κ' S _ = detPowToPoly n κ₀ κ' S _
  refine MvPolynomial.funext fun x ↦ ?_
  -- By `hB_kernel` the left side is `c` times the kernel at `x` and `diag(g, s) y`, and the right
  -- side is a power of `s` times `c` times the kernel at `gᵀ x` and `y`.
  simp [Matrix.toLin'_apply, schur_mulVec_weylEval_of_schurDetExp_eq_zero, hB_kernel',
    branchKernel_blockScalar ι g s x y, detPowToPoly_smul_schur_mulVec g, mul_smul, eval_rowSubst,
    mul_left_comm, prod_mul_distrib, -mulVec_mulVec]

/-- Let `v` be the Gram matrix `weylGramOver` times the evaluation vector at the permutation array
of `rowEquivFin`. Let `B` be an integral matrix such that `nablaCombination` (ξ ↦ Σ ξ_i b_i over the
basis products of minors) sends the row vector `v ᵥ* B` to `c • branchVector ℂ ι γ κ'` with `c ≠ 0`.
Here `branchVector` is the product of the leading minors to the powers `γ`, with the added row
first, and of those to the powers `κ'`, with the added row last. Let `B` also be equivariant over
`ℂ`: `B * schur (γ + κ') (diag(g, 1)) = (∏ τ, det (g τ) ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B)`
for all `g`, where `diag(g, 1)` is `blockScalar ι g 1`. If `e₀ τ = e τ + κ' τ (rankAt n τ)`, then
every complex matrix intertwining weights `(γ + κ', e)` and `(κ₀, e₀)` on the unitary points of the
block group is a multiple of `B` (`New.SpansBranchingMaps`). -/
lemma spansBranchingMaps_of_equivariant {c : ℤ} (hc : c ≠ 0) {e e₀ : Φ → ℤ}
    (he₀ : ∀ τ : Φ, e₀ τ = e τ + κ' τ (rankAt n τ))
    {B : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ}
    (B_top : nablaCombination (γ + κ') ((weylGramOver *ᵥ weylEval n κ₀
        (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) ᵥ*
          B.map (Int.cast : ℤ → ℂ)) =
      (c : ℂ) • branchVector ℂ ι γ κ')
    (B_block : ∀ g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ,
      B.map (Int.cast : ℤ → ℂ) * schur (γ + κ') (blockScalar ι g 1) =
        (∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B.map (Int.cast : ℤ → ℂ))) :
    SpansBranchingMaps ι e₀ e (B.map (Int.cast : ℤ → ℂ)) := by
  -- `D g T` is the defect of equivariance of `T` at `g`. An equivariant `T` is determined by the
  -- number `x ᵥ* T ⬝ᵥ v`, with `x` the coordinates of `weylKernel n κ₀ (permArray (rowEquivFin n))`
  -- in the basis `nablaBasis` and `v` the cyclic vector.
  intro T hT
  set G₀ : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily n κ₀) ℂ := weylGramOver
  set x : WeylIndexFamily n κ₀ → ℂ :=
    G₀ *ᵥ weylEval n κ₀ (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))
  let d (g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) : ℂ := ∏ τ, (g τ).det ^ κ' τ (rankAt n τ)
  obtain ⟨v, v_cyclic⟩ : ∃ v : WeylIndexFamily N (γ + κ') → ℂ, ∀ r : WeylIndexFamily N (γ + κ') → ℂ,
      (∀ g : (τ : Φ) → Matrix (n τ) (n τ) ℂ, (∀ τ : Φ, (g τ)ᵀ.BlockTriangular (rowEquivFin n τ)) →
        r ⬝ᵥ schur (γ + κ') (blockScalar ι g 1) *ᵥ v = 0) →
      r = 0 :=
    exists_cyclic_lower_triangular ι (γ + κ')
  let D {R : Type} [CommRing R] (g : (τ : Φ) → Matrix (n τ) (n τ) R) :
      Module.End R (Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) R) :=
    mulRightLinearMap _ R (schur (γ + κ') (blockScalar (R := R) ι g 1)) -
      (∏ τ, (g τ).det ^ κ' τ (rankAt n τ)) • mulLeftLinearMap _ R (schur κ₀ g)
  have eq_zero (T' : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℂ)
      (hT' : ∀ g : (τ : Φ) → Matrix (n τ) (n τ) ℂ, D g T' = 0) (h_value_zero : x ᵥ* T' ⬝ᵥ v = 0) :
      T' = 0 := by
    have h_row (g : (τ : Φ) → Matrix (n τ) (n τ) ℂ) :
        x ᵥ* T' ᵥ* schur (γ + κ') (blockScalar ι g 1) = d g • x ᵥ* schur κ₀ g ᵥ* T' := by
      simpa [D, d, sub_eq_zero, vecMul_sub, vecMul_smul] using congrArg (x ᵥ* ·) (hT' g)
    -- `x` is an eigenvector of the lower triangular group, under which `v` is cyclic.
    have x_mul_T : x ᵥ* T' = 0 := by
      refine v_cyclic _ fun g hg ↦ ?_
      -- The eigenvalue is the scalar of `rowSubst_weylKernel_permArray`; it is found by
      -- unification, so it is left as a hole.
      obtain ⟨a, ha⟩ : ∃ a : ℂ, x ᵥ* schur κ₀ g = a • x :=
        ⟨_, by simpa [vecMul_schur_eq_iff, x, G₀, nablaCombination_weylGramOver_mulVec] using
          rowSubst_weylKernel_permArray _ _ hg⟩
      simp [h_row, h_value_zero, dotProduct_mulVec, ha, smul_vecMul]
    -- By `h_row`, `T'` kills all `x ᵥ* schur κ₀ g` with `g` invertible, and these span.
    have T_mul_gram : T'ᵀ * G₀ = 0 := by
      refine toLin'.injective (ext_schur_weylEval (rowEquivFin n) fun g ↦ ?_)
      simpa [mulVec_mulVec _ weylGramOver, x_mul_T, d, G₀, mulVec_transpose, weylGramOver_mul_schur,
        ← mulVec_mulVec, prod_eq_zero_iff, GeneralLinearGroup.det_ne_zero] using
        (h_row fun τ ↦ (g τ).valᵀ).symm
    have G₀_invertible : Invertible G₀ := weylGramOver_posDef.isUnit.invertible (a := G₀)
    simpa using congrArg (fun M ↦ M * ⅟G₀) T_mul_gram
  -- `T` is equivariant for unitary `g`, hence for all `g` by Zariski density: an entry of the
  -- defect is a polynomial in `g`, and at a unitary `g` the factor `det ^ e` cancels from `hT`.
  have T_equiv (g : (τ : Φ) → Matrix (n τ) (n τ) ℂ) : D g T = 0 := by
    ext i j
    have h_eval (z : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) :
        evalMatrix z (D (genericMatrixAt ℂ n) (T.map C) i j) = D z T i j := by
      simp [D, blockScalar.eq_unfold, map_matrix_mul, Function.comp_def, ← submatrix_map,
        fromBlocks_map, map_det]
    have h_unitary (z : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) (hz : ∀ τ : Φ, (z τ)ᴴ * z τ = 1) :
        D z T i j = 0 := by
      obtain ⟨y, hy, h_equiv⟩ := hT (fun τ ↦ ⟨z τ, (z τ)ᴴ, mul_eq_one_symm (hz τ), hz τ⟩) hz
      simpa [D, he₀, hy, det_ne_zero_of_left_inverse (hz _), blockScalar.eq_unfold, sub_eq_zero,
        weylRep, Units.smul_def, _root_.zpow_add, prod_mul_distrib, mul_assoc, prod_eq_zero_iff,
        zpow_ne_zero] using congrFun₂ h_equiv i j
    rw [← h_eval]
    exact zariski_dense_unitary g _ fun z hz ↦ (h_eval z).trans (h_unitary z hz)
  have B_defect (g : (τ : Φ) → Matrix (n τ) (n τ) ℂ) : D g (B.map (Int.cast : ℤ → ℂ)) = 0 :=
    sub_eq_zero.mpr (B_block g)
  -- `B ≠ 0` because `c • branchVector ℂ ι γ κ' ≠ 0`, so `x ᵥ* B ⬝ᵥ v ≠ 0`.
  have h_kernel_ne (κ : Φ → ℕ → ℕ) (e : ∀ τ : Φ, N τ ≃ Fin (rankAt N τ)) :
      weylKernel (R := ℂ) N κ (permArray fun (τ : Φ) (a : N τ) ↦ (e τ a : ℕ)) ≠ 0 :=
    ne_zero_of_map (ne_zero_of_eq_one (eval_weylKernel_permArray e))
  have value_ne : x ᵥ* B.map (↑) ⬝ᵥ v ≠ 0 := by
    intro h
    simpa [eq_zero _ B_defect h, branchVector, hc, h_kernel_ne] using B_top.symm
  -- `T - a • B` is equivariant and `x ᵥ* (T - a • B) ⬝ᵥ v = 0`, so it is zero.
  set a : ℂ := x ᵥ* T ⬝ᵥ v / x ᵥ* B.map (↑) ⬝ᵥ v with ha
  refine ⟨a, sub_eq_zero.mp (eq_zero _ (fun g ↦ ?_) ?_)⟩
  · show D g (T - a • B.map Int.cast) = 0
    simp [T_equiv, B_defect]
  · show x ᵥ* (T - a • B.map Int.cast) ⬝ᵥ v = 0
    simp [ha, value_ne, vecMul_sub, vecMul_smul]

/-- Branching from `GL (n + 1)` to `GL n`. Write `κ = γ + κ'`: of the `κ τ h` columns of height `h`,
`γ τ h` lose a box and `κ' τ h` keep theirs, and `κ₀ τ h = κ' τ h + γ τ (h + 1)` for
`0 < h < rankAt n τ`. Columns of height `rankAt n τ` that keep their box become powers of `det`:
`e₀ τ = e τ + κ' τ (rankAt n τ)`. Let all columns of height below `q` lose a box. Write
`ρ = weylRep κ e` and `ρ₀ = weylRep κ₀ e₀`. Then some integral matrix `br` has three properties. (a)
Over every field of characteristic zero, `br ρ(diag(g, s)) = (∏ τ, s τ ^ (diagramWeight (rankAt N) γ
(τ, 0) + e τ)) ρ₀(g) br`. (b) Its operator norm for the Gram norms is at most `L ^ (3 L)` if `L`
bounds the number of boxes of `κ₀` in columns of height `h` with `q ≤ h < rankAt n τ`; the bound is
stated for squared norms. (c) It spans the maps over `ℂ` that are equivariant for the unitary block
group.

Part of the multiplicity-one branching rule from GL (n + 1) to GL n: for a given interlacing pair,
an integral equivariant matrix exists and the multiplicity is at most one. -/
lemma _root_.New.exists_branching_matrix (κ₀ : Φ → ℕ → ℕ) (q : ℕ) (e e₀ : Φ → ℤ) (hκ : γ + κ' = κ)
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1))
    (hq : ∀ τ : Φ, ∀ i < q, κ' τ i = 0) (he₀ : ∀ τ : Φ, e₀ τ = e τ + κ' τ (rankAt n τ)) :
    ∃ br : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N κ) ℤ,
      -- (a)
      (∀ (R : Type) [Field R] [CharZero R] (g : (τ : Φ) → GL (n τ) R) (s : Φ → Rˣ)
        (x : (τ : Φ) → GL (N τ) R),
        (∀ τ : Φ, (x τ).val = blockScalar ι (fun τ : Φ ↦ (g τ).val) (fun τ : Φ ↦ (s τ).val) τ) →
        br.map (Int.cast : ℤ → R) * weylRep κ e x =
          (∏ τ : Φ, s τ ^ (diagramWeight (rankAt N) γ (τ, 0) + e τ)) •
            (weylRep κ₀ e₀ g * br.map (Int.cast : ℤ → R))) ∧
      -- (b)
      (∀ L : ℕ, ∑ τ : Φ, ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h ≤ L →
        ∀ ξ : WeylIndexFamily N κ → ℂ,
          weylNormSq (br.map (Int.cast : ℤ → ℂ) *ᵥ ξ) ≤ ((L ^ L) ^ 3) ^ 2 * weylNormSq ξ) ∧
      -- (c)
      SpansBranchingMaps ι e₀ e (br.map (Int.cast : ℤ → ℂ)) := by
  -- The matrix is the `B` of `exists_int_branching_of_weylKernel`, for the vector `η` and the
  -- denominator `0 < c ≤ L ^ (3 L)` of `exists_smul_weylKernel_mul_eq_toPoly`.
  subst hκ
  obtain ⟨c, c_pos, c_le, η, hη⟩ :=
    exists_smul_weylKernel_mul_eq_toPoly (n := n) (γ := fun (τ : Φ) (h : ℕ) ↦ γ τ (h + 1)) hq hκ₀
  obtain ⟨B, B_top, B_equiv⟩ := exists_int_branching_of_weylKernel ι hη
  -- Equivariance over `ℂ` for `diag(g, 1)`.
  have B_block (g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) :
      B.map (Int.cast : ℤ → ℂ) * schur (γ + κ') (blockScalar ι g 1) =
        (∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B.map (Int.cast : ℤ → ℂ)) := by
    simpa using B_equiv ℂ g 1
  refine ⟨B, fun R _ _ g s x hx ↦ ?_, fun L hL ξ ↦ ?_,
    spansBranchingMaps_of_equivariant ι c_pos.ne' he₀ B_top B_block⟩
  · -- Multiply `B_equiv` by the powers of the determinants, with `det (x τ) = det (g τ) * s τ`.
    have h_schur : B.map (Int.cast : ℤ → R) * schur (γ + κ') (fun τ : Φ ↦ (x τ).val) =
        (∏ τ : Φ, (s τ).val ^ diagramWeight (rankAt N) γ (τ, 0) *
            (g τ).val.det ^ κ' τ (rankAt n τ)) •
          (schur κ₀ (fun τ : Φ ↦ (g τ).val) * B.map (Int.cast : ℤ → R)) := by
      rw [funext hx]
      exact B_equiv R (fun τ : Φ ↦ (g τ).val) fun τ : Φ ↦ (s τ).val
    have h_det (τ : Φ) : (x τ).val.det = (g τ).val.det * (s τ).val := by
      simp [hx τ, blockScalar]
    simp [weylRep, h_schur, h_det, he₀, Units.smul_def, mul_zpow, _root_.zpow_add, smul_smul,
      prod_mul_distrib, mul_assoc, mul_left_comm]
  · have hc_le : (c : ℝ) ≤ ((L : ℝ) ^ L) ^ 3 := by exact_mod_cast c_le L hL
    have hc_nonneg : (0 : ℝ) ≤ c := by exact_mod_cast c_pos.le
    calc weylNormSq (B.map (Int.cast : ℤ → ℂ) *ᵥ ξ)
      _ ≤ (c : ℝ) ^ 2 * weylNormSq ξ := weylNormSq_mulVec_le_of_equivariant ι hκ₀ B_top B_block ξ
      _ ≤ (((L : ℝ) ^ L) ^ 3) ^ 2 * weylNormSq ξ := by
        gcongr
        exact weylNormSq_nonneg ξ

end New.GL

end Branching

end

end GrhPort0

-- New.Reduction.Data.Magnitudes
section GrhPort1

/-!
# Logarithmic bounds for the sizes of the data

The class `New.Data.HasLogBound D u F l` says `|F| ≤ exp l` for `u = true` (`New.Data.HasLogUpper`)
and `exp l ≤ F` for `u = false` (`New.Data.HasLogLower`). Instance search computes the exponent `l`
from the shape of `F`, and comparing exponents then proves inequalities between the numbers attached
to the data `D`. A table of the sizes is in `New.Reduction.Data.Sizes`.

## Main definitions and results

* `New.Data.HasLogBound.of_mem_Icc`: a quantity between two others inherits their exponents,
  weakened to a given one. `New.Data.HasLogBound.of_lower_of_upper` weakens the exponents of one
  quantity.
* `New.Data.lt_of_hasLogBound`, `New.Data.le_of_hasLogBound`, `New.Data.nat_lt_of_hasLogBound`,
  `New.Data.nat_le_of_hasLogBound`: an upper exponent of `F` below a lower exponent of `G` gives
  `F < G`, and so also `F ≤ G`. The comparison of exponents is a default argument, a linear problem
  in `log x`, `log x₁`, `log b`, `log log b`, `log log x₁` and `New.Parameters.constantBound` that
  `grind` decides from `New.Data.scale_inequalities`. So `D.le_of_hasLogBound` or
  `D.nat_le_of_hasLogBound` alone proves such an inequality.
* `New.Data.k_add_t_add_one_le_halfGap`: at the end, inequalities and parities of the ranks `m`,
  `k`, `r`, `t`, `n j` and of `halfGap`.

Notions from other files:
* `New.Data P`: the data for the parameters `P = (q₀, d)`, with `q₀` a modulus and `d` a prime,
  among them the scales `x`, `x₁`, `b` (`D.natX`, `D.natX₁`, `D.natB` as natural numbers) with their
  logarithms `logX`, `logX₁`, `logB`, the ranks `m`, `r`, the exponent `s = D.towerExp` with
  `2 ^ s = m ^ 22` and the primes `p₀`, `p₁` (`D.levelPrime`).
* `D.q₁ = q₀ * towerDeg s`: the order of the root of unity that generates the number field
  `E = P.E s` over `K = ℚ(√-d)`; `P.q₂ s = (q₀ d) ^ (s + 6)` is a multiple of `q₁ d`.
* `D.weight`: the weight at the places `D.Φ`; it is `b` on the set `D.bPlaces` of `b`-places and
  `offWeight = a / x₁` elsewhere, where `a = x b`.
-/

noncomputable section

open Real Set Finset Nat NeZero

namespace New.Data

variable {P : Parameters} (D : Data P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

/-- A bound on the size of the real `F` on a logarithmic scale: the upper bound `|F| ≤ exp l` if `u`
is `true` (see `hasLogUpper_iff`), the lower bound `exp l ≤ F` if `u` is `false` (see
`hasLogLower_iff`). An instance for general `u` gives both bounds; the exponent `if u then a else b`
is `a` in the upper bound and `b` in the lower bound. The inequality does not depend on `D`; the
argument lets instances and default proofs use the data. -/
class HasLogBound (D : Data P) (u : Bool) (F : ℝ) (l : outParam ℝ) where
  /-- The upper bound `|F| ≤ exp l` if `u` is `true`, the lower bound `exp l ≤ F` otherwise. -/
  out : if u then |F| ≤ exp l else exp l ≤ F

/-- The constant `P.constantBound`, which bounds the constants that depend only on the parameters
`P` (a modulus `q₀ = P.q₀` and a prime `d = P.d`), is at least each of the four numbers `64`, `q₀`,
`d` and the totient `φ q₀`. -/
lemma le_constantBound :
    64 ≤ P.constantBound ∧
    P.q₀ ≤ P.constantBound ∧
    P.d ≤ P.constantBound ∧
    φ P.q₀ ≤ P.constantBound := by
  have hq₀ : (0 : ℝ) ≤ P.q₀ := P.q₀.cast_nonneg
  have hd : (64 : ℝ) < P.d := mod_cast P.sixty_four_lt_d
  have hφ : (φ P.q₀ : ℝ) ≤ P.q₀ := mod_cast totient_le P.q₀
  -- `P.constantBound` is `q₀ + 2 d + 6` plus nonnegative terms
  have h_le : P.q₀ + (2 * P.d + 6) ≤ P.constantBound := by
    have h_const : (0 : ℝ) ≤ P.vacuumBoundConst := P.vacuumBoundConst.cast_nonneg
    have h_sum : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
        |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
      sum_nonneg fun w _ ↦ abs_nonneg _
    rw [Parameters.constantBound]
    linarith [abs_nonneg (chowlaSelbergConst P.d)]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The four bounds of `le_constantBound`, stated with the data `D` as an explicit argument so that
they can be used in the default argument of `lt_of_hasLogBound` below, which is elaborated in the
module of the caller, where the parameters `P` need not be in scope. -/
lemma constantBound_bounds (_D : Data P) :
    64 ≤ P.constantBound ∧
    P.q₀ ≤ P.constantBound ∧
    P.d ≤ P.constantBound ∧
    φ P.q₀ ≤ P.constantBound :=
  le_constantBound

/-- The five inequalities between the scales of the data, as one statement. They say that
`10¹² P.constantBound ≤ log log b`, `(log b) ^ 100 ≤ x`, `x ^ 10⁶ ≤ x₁`, `x₁ ^ 10⁶ ≤ b` and
`(log x₁) ^ 6 ≤ log b`. -/
lemma scale_inequalities :
    1e12 * P.constantBound ≤ log D.logB ∧
    100 * log D.logB ≤ D.logX ∧
    1e6 * D.logX ≤ D.logX₁ ∧
    1e6 * D.logX₁ ≤ D.logB ∧
    6 * log D.logX₁ ≤ log D.logB :=
  ⟨D.constantBound_le, D.mul_log_logB_le_logX, D.logX_le_logX₁, D.logX₁_le_logB,
    D.log_logX₁_le_log_logB⟩

/-- The first scale inequality with a plain numeral, for `linarith`. -/
lemma scale_1' : (1000000000000 : ℝ) * P.constantBound ≤ Real.log D.logB := by
  have h := D.constantBound_le
  rwa [show (1e12 : ℝ) = 1000000000000 by norm_num] at h

/-- The third scale inequality with a plain numeral, for `linarith`. -/
lemma scale_3' : (1000000 : ℝ) * D.logX ≤ D.logX₁ := by
  have h := D.logX_le_logX₁
  rwa [show (1e6 : ℝ) = 1000000 by norm_num] at h

/-- The fourth scale inequality with a plain numeral, for `linarith`. -/
lemma scale_4' : (1000000 : ℝ) * D.logX₁ ≤ D.logB := by
  have h := D.logX₁_le_logB
  rwa [show (1e6 : ℝ) = 1000000 by norm_num] at h

private lemma constantBound_pos : 0 < P.constantBound := by
  linarith [(le_constantBound (P := P)).1]

lemma log_logB_pos : 0 < Real.log D.logB := by
  have h := D.scale_1'
  linarith [constantBound_pos (P := P)]

lemma logX_pos : 0 < D.logX := by
  have h := D.mul_log_logB_le_logX
  linarith [D.log_logB_pos]

lemma logX₁_pos : 0 < D.logX₁ := by
  have h := D.scale_3'
  linarith [D.logX_pos]

lemma logB_pos : 0 < D.logB := by
  have h := D.scale_4'
  linarith [D.logX₁_pos]

lemma log_logB_ge : (64000000000000 : ℝ) ≤ Real.log D.logB := by
  have hc : (64 : ℝ) ≤ P.constantBound := (le_constantBound (P := P)).1
  have h1 : (64000000000000 : ℝ) ≤ 1000000000000 * P.constantBound := by
    have := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 1000000000000 by norm_num)
    linarith
  exact h1.trans D.scale_1'

lemma log_logX₁_pos : 0 < Real.log D.logX₁ := by
  have h1 : (1 : ℝ) < D.logX₁ := by
    have h := D.scale_3'
    have h2 := D.mul_log_logB_le_logX
    linarith [D.log_logB_ge]
  exact Real.log_pos h1

lemma constantBound_le_log_logB : P.constantBound ≤ Real.log D.logB := by
  have hc : (0 : ℝ) ≤ P.constantBound := (constantBound_pos (P := P)).le
  have h1 : P.constantBound ≤ 1000000000000 * P.constantBound := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1000000000000 by norm_num) hc
    simpa using this
  exact h1.trans D.scale_1'

lemma log_logB_le_logB : Real.log D.logB ≤ D.logB := by
  have h := add_one_le_exp (Real.log D.logB)
  rw [Real.exp_log D.logB_pos] at h
  linarith

/-- Linear arithmetic on the exponents: the comparisons between exponents that the instances
produce follow from the scale inequalities of the data. -/
local macro "lb_lin" : tactic => `(tactic|
  (try simp only [max_def]) <;> (try simp) <;> (try split_ifs) <;>
  first
    | linarith only [D.scale_1', D.mul_log_logB_le_logX, D.scale_3', D.scale_4',
        D.log_logX₁_le_log_logB, D.constantBound_le_log_logB, D.log_logB_le_logB,
        D.log_logB_pos, D.log_logB_ge, D.logX_pos, D.logX₁_pos, D.logB_pos, D.log_logX₁_pos,
        (le_constantBound (P := P)).1, (le_constantBound (P := P)).2.1,
        (le_constantBound (P := P)).2.2.1, (le_constantBound (P := P)).2.2.2]
    | linarith [D.scale_1', D.mul_log_logB_le_logX, D.scale_3', D.scale_4',
        D.log_logX₁_le_log_logB, D.constantBound_le_log_logB, D.log_logB_le_logB,
        D.log_logB_pos, D.log_logB_ge, D.logX_pos, D.logX₁_pos, D.logB_pos, D.log_logX₁_pos,
        (le_constantBound (P := P)).1, (le_constantBound (P := P)).2.1,
        (le_constantBound (P := P)).2.2.1, (le_constantBound (P := P)).2.2.2])

local macro "lb_lin_u" : tactic => `(tactic| cases u <;> lb_lin)

/-- As a real number, `D.a` is the product of the scales `D.x` and `D.b`. -/
lemma cast_a : (D.a : ℝ) = D.x * D.b := by
  rw [a, cast_mul, ← D.exp_logX, ← D.exp_logB]

/-- `q₁ x₁` divides `a = x b`. Here `x₁ = D.natX₁` is the second scale of the data and
`q₁ = D.q₁` is the order of the root of unity that generates the field `E` of the data over `K`. -/
lemma q₁_mul_natX₁_dvd_a : D.q₁ * D.natX₁ ∣ D.a := D.dvd_natB.mul_left D.natX

/-- The division in `offWeight = a / x₁` is exact, so `offWeight` is this quotient as a real
number. -/
lemma cast_offWeight : (D.offWeight : ℝ) = D.a / D.x₁ := by
  rw [offWeight, cast_div_charZero ((dvd_mul_left D.natX₁ D.q₁).trans D.q₁_mul_natX₁_dvd_a),
    ← D.exp_logX₁]

/-- The natural number `D.natB` is the scale `D.b` as a real number. -/
lemma cast_natB : (D.natB : ℝ) = D.b := D.exp_logB.symm

/-- At an infinite place `σ` of the number field `E` of the data (`D.Φ` is the type of these
places), the weight is `b` if `σ` lies in the set `D.bPlaces` of `b`-places and
`offWeight = a / x₁` otherwise. -/
lemma weight_eq_ite (σ : D.Φ) : D.weight σ = if σ ∈ D.bPlaces then D.natB else D.offWeight :=
  D.weight_eq σ

/-- Let `σ` be an infinite place of the number field `E` of the data, let `x`, `x₁`, `b` be the
three scales of the data and `a = x b`. As a real number, the weight of `σ` is `a / x` if `σ` lies
in the chosen set `D.bPlaces` of places, the `b`-places, and `a / x₁` otherwise. -/
lemma cast_weight (σ : D.Φ) : (D.weight σ : ℝ) = D.a / if σ ∈ D.bPlaces then D.x else D.x₁ := by
  rw [weight_eq_ite]
  split
  · rw [cast_natB, cast_a, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  · exact D.cast_offWeight

/-- Every weight `D.weight σ` is at most `D.natB + D.offWeight`, the sum of its two possible values:
`D.natB` (the scale `b` as a natural number) and `D.offWeight`. -/
lemma weight_le_natB_add_offWeight (σ : D.Φ) : D.weight σ ≤ D.natB + D.offWeight := by
  rw [weight_eq_ite]
  split <;> omega

/-- The weight `D.weight σ` of an infinite place `σ` of the number field `E` of the data is a
multiple of `q₁ = D.q₁`, the order of the root of unity that generates `E` over the imaginary
quadratic field `K = ℚ(√-d)`. -/
lemma q₁_dvd_weight (σ : D.Φ) : D.q₁ ∣ D.weight σ := by
  rw [weight_eq_ite]
  split
  · exact (dvd_mul_right D.q₁ D.natX₁).trans D.dvd_natB
  · exact Nat.dvd_div_of_mul_dvd ((mul_comm D.natX₁ D.q₁).dvd.trans D.q₁_mul_natX₁_dvd_a)

/-- Let `σ` be an infinite place of the number field `E` of the data and `κ(σ) = D.weight σ` the
natural number that the data assign to it. The number `D.liftWeight j σ`, the weight at `σ` of the
character used in step `j` of the chain of theta lifts, is `κ(σ) + j Δ + Δ / 2`, where
`Δ = D.gap = 2 r ^ 8` and `Δ / 2 = D.halfGap`. -/
lemma liftWeight_eq (j : ℕ) (σ : D.Φ) : D.liftWeight j σ = D.weight σ + j * D.gap + D.halfGap := by
  rw [liftWeight, shiftedWeight, gap]
  ring

/-- The primes `p₀ = D.levelPrime 0`, `p₁ = D.levelPrime 1` are `≡ 1` modulo `q₁ d`. Here `q₀` and
`d` are the modulus and the prime of the parameters `P`, `s = D.towerExp` is the exponent of the
data with `2 ^ s = m ^ 22`, and `q₁ = P.q₁ s` is `q₀ * 3 ^ (Nat.log 3 s + 5) * 2 ^ s`. -/
lemma levelPrime_modEq_one (i : Fin 2) : D.levelPrime i ≡ 1 [MOD P.q₁ D.towerExp * P.d] :=
  (D.levelPrime_modEq_one_q₂_sq i).of_dvd (Parameters.q₁_mul_d_dvd_q₂.pow two_ne_zero)

/-- For the exponent `s = D.towerExp` of the data, the square of `P.q₂ s = (q₀ d) ^ (s + 6)`
divides `p₀ - 1` and `p₁ - 1`, where `p₀`, `p₁` are the primes `D.levelPrime i`. -/
lemma dvd_levelPrime_sub_one (i : Fin 2) : P.q₂ D.towerExp ^ 2 ∣ D.levelPrime i - 1 :=
  (Nat.modEq_iff_dvd' (D.levelPrime_prime i).one_le).1 (D.levelPrime_modEq_one_q₂_sq i).symm

/-- The rank `r` is odd, since it is a power of `3`. -/
lemma r_odd : Odd D.r := by
  obtain ⟨e, hr⟩ : ∃ e : ℕ, D.r = 3 ^ (e + 1) := D.exists_r_eq_three_pow
  rw [hr]
  exact Odd.pow (by decide)

/-- The rank `m` is even, since it is a power of `2` with positive exponent. -/
lemma m_even : Even D.m := by
  obtain ⟨e, hm, -⟩ : ∃ e : ℕ, D.m = 2 ^ (e + 1) ∧ D.towerExp = (e + 1) * 22 :=
    D.exists_m_eq_two_pow
  simp [hm, parity_simps]

attribute [grind! .] le_constantBound r_odd m_even

/-! ### Upper and lower bounds, and the rules for arithmetic operations -/

/-- The upper bound `|F| ≤ exp l`; see `hasLogUpper_iff`. -/
abbrev HasLogUpper : ℝ → outParam ℝ → Prop := D.HasLogBound true

/-- The lower bound `exp l ≤ F`; see `hasLogLower_iff`. -/
abbrev HasLogLower : ℝ → outParam ℝ → Prop := D.HasLogBound false

/-- `l` is an upper exponent of `F` if and only if `|F| ≤ exp l`. -/
lemma hasLogUpper_iff : D.HasLogUpper F l ↔ |F| ≤ exp l :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- `l` is a lower exponent of `F` if and only if `exp l ≤ F`. -/
lemma hasLogLower_iff : D.HasLogLower F l ↔ exp l ≤ F :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- A number with a lower bound `exp l` is positive. -/
lemma HasLogBound.pos [D.HasLogLower F l] : 0 < F :=
  (exp_pos l).trans_le (D.hasLogLower_iff.1 inferInstance)

section

variable {D}

/-- Let `G ≤ F ≤ H` with `exp l ≤ G` and `|H| ≤ exp l'`. The Boolean `u` selects the bound. If `u`
is `true` and `l' ≤ c`, then `c` is an upper exponent of `F`. If `u` is `false` and `c ≤ l`, then
`c` is a lower exponent of `F`. -/
lemma HasLogBound.of_mem_Icc {F l l' c : ℝ} {u : Bool} (G H : ℝ)
    [D.HasLogLower G l] [D.HasLogUpper H l']
    (h_mem : F ∈ Set.Icc G H) (h_exp : if u then l' ≤ c else c ≤ l) :
    HasLogBound D u F c := by
  obtain ⟨hG, hH⟩ : G ≤ F ∧ F ≤ H := h_mem
  have h_lower : exp l ≤ F := (D.hasLogLower_iff.1 inferInstance).trans hG
  have h_upper : F ≤ exp l' :=
    hH.trans ((le_abs_self H).trans (D.hasLogUpper_iff.1 inferInstance))
  cases u
  · exact D.hasLogLower_iff.2 ((exp_le_exp.2 h_exp).trans h_lower)
  · have h_abs : |F| = F := abs_of_pos ((exp_pos l).trans_le h_lower)
    exact D.hasLogUpper_iff.2 (h_abs.trans_le (h_upper.trans (exp_le_exp.2 h_exp)))

/-- Let `exp l ≤ F` and `|F| ≤ exp l'`. If `u` is `true` and `l' ≤ c`, then `|F| ≤ exp c`. If `u` is
`false` and `c ≤ l`, then `exp c ≤ F`. -/
lemma HasLogBound.of_lower_of_upper {F l l' c : ℝ} {u : Bool}
    [D.HasLogLower F l] [D.HasLogUpper F l']
    (h_exp : if u then l' ≤ c else c ≤ l) : HasLogBound D u F c :=
  .of_mem_Icc F F ⟨le_rfl, le_rfl⟩ h_exp


/-- A non-zero natural number `A` lies between `exp 0` and `exp A`. -/
instance (priority := low) hasLogBound_natCast [NeZero A] :
    HasLogBound D u A (if u then A else 0) := by
  cases u
  · refine D.hasLogLower_iff.2 ?_
    simpa using NeZero.one_le (n := A)
  · refine D.hasLogUpper_iff.2 ?_
    have h_le : (A : ℝ) + 1 ≤ exp A := add_one_le_exp A
    rw [abs_of_nonneg A.cast_nonneg, ite_eq_left rfl]
    linarith

/-- A numeral `A ≥ 2` lies between `exp 0` and `exp A`. -/
instance (priority := low) [A.AtLeastTwo] : HasLogBound D u ofNat(A) (if u then ofNat(A) else 0) :=
  hasLogBound_natCast

/-- The exponent of `1` is `0`, in both directions. -/
instance : HasLogBound D u 1 0 := ⟨by cases u <;> simp⟩

/-- The exponent of `exp c` is `c`, in both directions. -/
instance : HasLogBound D u (Real.exp c) c := ⟨by cases u <;> simp⟩

variable [HasLogBound D u F l]

/-- Exponents are multiplied by `A` under taking `A`-th powers. -/
instance : HasLogBound D u (F ^ A) (A * l) := by
  cases u
  · refine D.hasLogLower_iff.2 ?_
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos l).le (D.hasLogLower_iff.1 inferInstance) A
  · refine D.hasLogUpper_iff.2 ?_
    rw [exp_nat_mul, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg F) (D.hasLogUpper_iff.1 inferInstance) A

/-- Exponents are halved under taking square roots. -/
instance : HasLogBound D u √F (l / 2) := by
  cases u
  · refine D.hasLogLower_iff.2 ?_
    rw [exp_half]
    exact sqrt_le_sqrt (D.hasLogLower_iff.1 inferInstance)
  · refine D.hasLogUpper_iff.2 ?_
    rw [exp_half, abs_of_nonneg (sqrt_nonneg F)]
    exact sqrt_le_sqrt ((le_abs_self F).trans (D.hasLogUpper_iff.1 inferInstance))

variable [HasLogBound D u G l']

/-- Exponents of the same kind add under products: if `l` is an exponent of `F` and `l'` one of `G`,
then `l + l'` is an exponent of `F * G`. -/
instance hasLogBound_mul : HasLogBound D u (F * G) (l + l') := by
  cases u
  · have hF : exp l ≤ F := D.hasLogLower_iff.1 inferInstance
    have hG : exp l' ≤ G := D.hasLogLower_iff.1 inferInstance
    refine D.hasLogLower_iff.2 ?_
    rw [exp_add]
    exact mul_le_mul hF hG (exp_pos l').le ((exp_pos l).le.trans hF)
  · have hF : |F| ≤ exp l := D.hasLogUpper_iff.1 inferInstance
    have hG : |G| ≤ exp l' := D.hasLogUpper_iff.1 inferInstance
    refine D.hasLogUpper_iff.2 ?_
    rw [exp_add, abs_mul]
    exact mul_le_mul hF hG (abs_nonneg G) (exp_pos l).le

/-- For sums, the larger of the two exponents is a lower exponent of `F + G`, and that exponent plus
`1` is an upper exponent of `F + G`. -/
instance hasLogBound_add : HasLogBound D u (F + G) (max l l' + if u then 1 else 0) := by
  cases u
  · have hF : exp l ≤ F := D.hasLogLower_iff.1 inferInstance
    have hG : exp l' ≤ G := D.hasLogLower_iff.1 inferInstance
    refine D.hasLogLower_iff.2 ?_
    simp only [Bool.false_eq_true, ite_false, add_zero]
    calc exp (max l l') = max (exp l) (exp l') := exp_monotone.map_max
      _ ≤ exp l + exp l' := max_le_add_of_nonneg (exp_pos l).le (exp_pos l').le
      _ ≤ F + G := add_le_add hF hG
  · have hF : |F| ≤ exp l := D.hasLogUpper_iff.1 inferInstance
    have hG : |G| ≤ exp l' := D.hasLogUpper_iff.1 inferInstance
    refine D.hasLogUpper_iff.2 ?_
    simp only [ite_true]
    calc |F + G| ≤ |F| + |G| := abs_add_le F G
      _ ≤ exp (max l l') + exp (max l l') :=
        add_le_add (hF.trans (exp_le_exp.2 (le_max_left l l')))
          (hG.trans (exp_le_exp.2 (le_max_right l l')))
      _ = exp (max l l') * 2 := (mul_two _).symm
      _ ≤ exp (max l l') * exp 1 := by gcongr; exact exp_one_gt_two.le
      _ = exp (max l l' + 1) := (exp_add (max l l') 1).symm

/-- The negative of a lower exponent of `F` is an upper exponent of `F⁻¹`. -/
instance [D.HasLogLower F l] : D.HasLogUpper F⁻¹ (-l) := by
  refine D.hasLogUpper_iff.2 ?_
  rw [abs_of_pos (inv_pos.2 (HasLogBound.pos D)), exp_neg]
  exact inv_anti₀ (exp_pos l) (D.hasLogLower_iff.1 inferInstance)

/-- The negative of an upper exponent of a positive `F` is a lower exponent of `F⁻¹`. -/
instance [D.HasLogUpper F l] [D.HasLogLower F l'] : D.HasLogLower F⁻¹ (-l) := by
  refine D.hasLogLower_iff.2 ?_
  rw [exp_neg]
  exact inv_anti₀ (HasLogBound.pos D) ((le_abs_self F).trans (D.hasLogUpper_iff.1 inferInstance))

/-- An exponent of `F` plus one of `G⁻¹` is one of `F / G`. -/
instance [HasLogBound D u (G⁻¹ : ℝ) l'] : HasLogBound D u (F / G) (l + l') := by
  have h : HasLogBound D u (F * (G⁻¹ : ℝ)) (l + l') := hasLogBound_mul
  exact h

/-- An exponent of the real product of `A` and `B` is one of the cast of `A * B`. -/
instance [HasLogBound D u (A * B) l] : HasLogBound D u ↑(A * B) l := by simpa

/-- An exponent of the real sum of `A` and `B` is one of the cast of `A + B`. -/
instance [HasLogBound D u (A + B) l] : HasLogBound D u ↑(A + B) l := by simpa

/-- An exponent of the real power `A ^ B` is one of the cast of `A ^ B`. -/
instance [HasLogBound D u (A ^ B) l] : HasLogBound D u ↑(A ^ B) l := by simpa

/-- Let `l` be an exponent of `F` of kind `u` (the instance `HasLogBound D u F l` among the
variables) and `c` an upper exponent of `|F| + 1`. Then `⌈F⌉₊` has the upper exponent `c` if `u` is
`true`, and the lower exponent `l` otherwise. -/
instance [D.HasLogUpper (|F| + 1) c] : HasLogBound D u ⌈F⌉₊ (if u then c else l) := by
  grind [HasLogBound, one_le_cast, ceil_lt_add_one, le_ceil, ceil_eq_zero]

/-- `log b` has the exponent `log log b`, in both directions. -/
instance : HasLogBound D u D.logB (Real.log D.logB) := by
  refine ⟨?_⟩
  split
  · rw [abs_of_pos D.logB_pos, Real.exp_log D.logB_pos]
  · exact (Real.exp_log D.logB_pos).le

/-- `log x₁` has the exponent `log log x₁`, in both directions. -/
instance : HasLogBound D u D.logX₁ (Real.log D.logX₁) := by
  refine ⟨?_⟩
  split
  · rw [abs_of_pos D.logX₁_pos, Real.exp_log D.logX₁_pos]
  · exact (Real.exp_log D.logX₁_pos).le

/-- The exponent `s = D.towerExp`, which satisfies `2 ^ s = m ^ 22`, is at most `log x₁`, since
`s ≤ 32 log x` and `10⁶ log x ≤ log x₁`. -/
instance : D.HasLogUpper D.towerExp (Real.log D.logX₁) := by
  refine ⟨?_⟩
  show |(D.towerExp : ℝ)| ≤ Real.exp (Real.log D.logX₁)
  rw [abs_of_nonneg (Nat.cast_nonneg D.towerExp), Real.exp_log D.logX₁_pos]
  have h1 := D.towerExp_le
  have h2 := D.scale_3'
  linarith [D.logX_pos]

/-- If `|F| ≤ exp l` and `|G| ≤ F`, then `|G| ≤ exp l`: an upper exponent of `F` is one of `G`. -/
lemma hasLogUpper_of_abs_le [D.HasLogUpper F l] (hGF : |G| ≤ F) : D.HasLogUpper G l :=
  D.hasLogUpper_iff.2 (hGF.trans ((le_abs_self F).trans (D.hasLogUpper_iff.1 inferInstance)))

/-- If `|F| ≤ exp l` and `0 ≤ G ≤ F`, then `|G| ≤ exp l`: an upper exponent of `F` is one of
`G`. -/
lemma hasLogUpper_of_le_of_nonneg [D.HasLogUpper F l] (hGF : G ≤ F) (hG : 0 ≤ G) :
    D.HasLogUpper G l :=
  hasLogUpper_of_abs_le ((abs_of_nonneg hG).trans_le hGF)

/-- An upper exponent of `F` is one of `|F|`. -/
instance [D.HasLogUpper F l] : D.HasLogUpper |F| l := by grind [HasLogBound]

/-- The larger of the upper exponents of `F` and `G`, plus `1`, is an upper exponent of `F - G`. -/
instance [D.HasLogUpper F l] [D.HasLogUpper G l'] : D.HasLogUpper (F - G) (max l l' + 1) :=
  hasLogUpper_of_abs_le (abs_sub F G)

/-- If `exp l' ≤ F ≤ exp l`, then `|log F| ≤ max l (-l')`. The upper exponent given here for
`log F` comes from the bound `max l (-l') ≤ 99 log b + exp (max l (-l') - 99 log b)`. -/
instance (priority := low) [D.HasLogUpper F l] [D.HasLogLower F l'] :
    D.HasLogUpper (Real.log F) (max (99 + Real.log D.logB) (max l (-l') - 99 * D.logB) + 1) := by
  have h_pos : 0 < F := HasLogBound.pos D
  have h_lower : l' ≤ Real.log F :=
    (le_log_iff_exp_le h_pos).2 (D.hasLogLower_iff.1 inferInstance)
  have h_upper : Real.log F ≤ l :=
    (log_le_iff_le_exp h_pos).2 ((le_abs_self F).trans (D.hasLogUpper_iff.1 inferInstance))
  have h_abs : |Real.log F| ≤ max l (-l') :=
    abs_le.2 ⟨by linarith [le_max_right l (-l')], h_upper.trans (le_max_left l (-l'))⟩
  -- `y ≤ exp y` for `y = max l (-l') - 99 * logB`
  have h_le : |Real.log F| ≤ 99 * D.logB + exp (max l (-l') - 99 * D.logB) := by
    linarith [add_one_le_exp (max l (-l') - 99 * D.logB)]
  exact hasLogUpper_of_abs_le h_le

end

/-- If `|A| ≤ exp l` and `B ≤ A` for natural numbers, then `|B| ≤ exp l`: an upper exponent of `A`
is one of every `B ≤ A`. -/
lemma hasLogUpper_of_le [D.HasLogUpper A l] (hBA : B ≤ A) : D.HasLogUpper B l :=
  hasLogUpper_of_le_of_nonneg (cast_le.2 hBA) B.cast_nonneg

/-- If `exp l' ≤ G ≤ F`, then `exp l' ≤ F`: a lower exponent of `G` is one of `F`. -/
lemma hasLogLower_of_le [D.HasLogLower G l'] (hGF : G ≤ F) : D.HasLogLower F l' :=
  D.hasLogLower_iff.2 ((D.hasLogLower_iff.1 inferInstance).trans hGF)

/-! ### Comparing two quantities by their exponents -/

section

-- The default proof of `l < l'` is the linear problem of the `lb_lin` tactic below, written out
-- here rather than as a macro: the identifiers of the body of a macro are resolved in the module
-- where the macro is declared, so a macro could not be used from another module.
-- The `max`es and the `if`s of the exponents are not split: each condition is decided by `linarith`
-- with the scale inequalities, so the proof stays linear in the number of conditions. The
-- discharger goes through `by_contra`, because `linarith` cannot close a goal with `exfalso` while
-- it runs as a `simp` discharger, and `push_cast` is needed for casts of numerals such as `↑9`,
-- which `linarith` does not read as the numeral `9`.
variable [D.HasLogUpper F l] [D.HasLogLower G l'] [D.HasLogUpper A l] [D.HasLogLower B l']
  (h_exp : l < l' := by
    (try simp only [_root_.max_def])
    (try push_cast)
    (try simp (disch := first | rfl | decide |
        (by_contra h_nc; linarith only [h_nc, D.scale_1', D.mul_log_logB_le_logX, D.scale_3',
          D.scale_4', D.log_logX₁_le_log_logB, D.constantBound_le_log_logB, D.log_logB_le_logB,
          D.log_logB_pos, D.log_logB_ge, D.logX_pos, D.logX₁_pos, D.logB_pos, D.log_logX₁_pos,
          (D.constantBound_bounds).1, (D.constantBound_bounds).2.1,
          (D.constantBound_bounds).2.2.1, (D.constantBound_bounds).2.2.2])) only
      [ite_eq_left, ite_eq_right])
    first
      | linarith only [D.scale_1', D.mul_log_logB_le_logX, D.scale_3', D.scale_4',
          D.log_logX₁_le_log_logB, D.constantBound_le_log_logB, D.log_logB_le_logB,
          D.log_logB_pos, D.log_logB_ge, D.logX_pos, D.logX₁_pos, D.logB_pos, D.log_logX₁_pos,
          (D.constantBound_bounds).1, (D.constantBound_bounds).2.1,
          (D.constantBound_bounds).2.2.1, (D.constantBound_bounds).2.2.2]
      | (try simp) <;> (try split_ifs) <;>
        linarith [D.scale_1', D.mul_log_logB_le_logX, D.scale_3', D.scale_4',
          D.log_logX₁_le_log_logB, D.constantBound_le_log_logB, D.log_logB_le_logB,
          D.log_logB_pos, D.log_logB_ge, D.logX_pos, D.logX₁_pos, D.logB_pos, D.log_logX₁_pos,
          (D.constantBound_bounds).1, (D.constantBound_bounds).2.1,
          (D.constantBound_bounds).2.2.1, (D.constantBound_bounds).2.2.2]
      | (try simp) <;> (try split_ifs) <;>
        nlinarith [D.scale_1', D.mul_log_logB_le_logX, D.scale_3', D.scale_4',
          D.log_logX₁_le_log_logB, D.constantBound_le_log_logB, D.log_logB_le_logB,
          D.log_logB_pos, D.log_logB_ge, D.logX_pos, D.logX₁_pos, D.logB_pos, D.log_logX₁_pos,
          (D.constantBound_bounds).1, (D.constantBound_bounds).2.1,
          (D.constantBound_bounds).2.2.1, (D.constantBound_bounds).2.2.2])

include D h_exp
/-- If `|F| ≤ exp l`, `exp l' ≤ G` and `l < l'`, then `F < G`. -/
protected lemma lt_of_hasLogBound : F < G :=
  calc F ≤ |F| := le_abs_self F
    _ ≤ exp l := D.hasLogUpper_iff.1 inferInstance
    _ < exp l' := exp_lt_exp.2 h_exp
    _ ≤ G := D.hasLogLower_iff.1 inferInstance

/-- If `|F| ≤ exp l`, `exp l' ≤ G` and `l < l'`, then `F ≤ G`. -/
protected lemma le_of_hasLogBound : F ≤ G := (D.lt_of_hasLogBound h_exp).le

/-- If natural numbers `A`, `B` satisfy `A ≤ exp l`, `exp l' ≤ B` and `l < l'`, then `A < B`. -/
lemma nat_lt_of_hasLogBound : A < B := cast_lt.mp (D.lt_of_hasLogBound h_exp)

/-- If natural numbers `A`, `B` satisfy `A ≤ exp l`, `exp l' ≤ B` and `l < l'`, then `A ≤ B`. -/
lemma nat_le_of_hasLogBound : A ≤ B := (D.nat_lt_of_hasLogBound h_exp).le

end

/-- `exp 0 ≤ π ≤ exp 4`. -/
instance : HasLogBound D u π (if u then 4 else 0) := by
  grind [two_le_pi, pi_le_four, HasLogBound, exp_zero, add_one_le_exp]

/-- The number `m` of lifts lies between `x^(1/2)` and `2 x^(1/2)`. -/
instance : HasLogBound D u D.m (D.logX / 2 + (if u then 2 else 0)) :=
  .of_mem_Icc (exp (D.logX / 2)) (2 * exp (D.logX / 2)) D.m_mem
    (by lb_lin_u)

/-- The rank `r` lies between `x⁵` and `3 x⁵`. -/
instance : HasLogBound D u D.r (5 * D.logX + (if u then 3 else 0)) :=
  .of_mem_Icc (exp (5 * D.logX)) (3 * exp (5 * D.logX)) D.r_mem
    (by lb_lin_u)

/-- The constant `P.constantBound` is at most `log b`, since `10¹² P.constantBound ≤ log log b`. -/
instance : D.HasLogUpper P.constantBound (Real.log D.logB) := by
  refine ⟨?_⟩
  show |P.constantBound| ≤ Real.exp (Real.log D.logB)
  have hc : (0 : ℝ) ≤ P.constantBound := (constantBound_pos (P := P)).le
  rw [abs_of_nonneg hc, Real.exp_log D.logB_pos]
  have h1 := D.constantBound_le_log_logB
  have h2 := D.log_logB_le_logB
  linarith

/-! ### Sizes of the derived parameters -/

/-- The rank `m` is at least `10000`. -/
lemma ten_thousand_le_m : 10000 ≤ D.m := D.nat_le_of_hasLogBound

/-- `r + 1 = k + m`, as the subtraction in `k = r + 1 - m` is exact. -/
@[grind! .]
lemma r_add_one : D.r + 1 = D.k + D.m := by
  have h_le : D.m ≤ D.r + 1 := D.nat_le_of_hasLogBound
  rw [k, Nat.sub_add_cancel h_le]

/-- The rank `k = r + 1 - m` is at most the rank `r`. -/
lemma k_le_r : D.k ≤ D.r := by grind [ten_thousand_le_m]

/-- The rank `k` lies between `e⁻² x⁵` and `e³ x⁵`. -/
instance : HasLogBound D u D.k (5 * D.logX + (if u then 3 else -2)) := by
  -- `k = r + 1 - m` lies between `r / 2` and `r`, since `1 ≤ m ≤ r / 2`
  have m_le : D.m ≤ (D.r / 2 : ℝ) := D.le_of_hasLogBound
  have h_mem : (D.k : ℝ) ∈ Set.Icc (D.r / 2 : ℝ) D.r := by
    grind [ten_thousand_le_m, k, cast_sub, one_le_cast]
  exact .of_mem_Icc (D.r / 2) D.r h_mem (by lb_lin_u)

/-- The number `t = 5 r` lies between `x⁵` and `e⁸ x⁵`. -/
instance : HasLogBound D u D.t (5 * D.logX + (if u then 8 else 0)) := by
  rw [t]
  exact .of_lower_of_upper (by lb_lin_u)

/-- The exponents of `m ^ 22` are those of `2 ^ s`, for the exponent `s = D.towerExp` of the data,
which satisfies `2 ^ s = m ^ 22`. -/
instance [HasLogBound D u (D.m ^ 22) l] : HasLogBound D u (ofNat(2) ^ D.towerExp) l := by
  -- `m = 2 ^ (e + 1)` and `s = 22 * (e + 1)`, so `2 ^ s = m ^ 22`
  obtain ⟨e, hm, hs⟩ : ∃ e : ℕ, D.m = 2 ^ (e + 1) ∧ D.towerExp = (e + 1) * 22 :=
    D.exists_m_eq_two_pow
  have h_pow : (2 : ℝ) ^ D.towerExp = D.m ^ 22 := by simp [hm, hs, pow_mul]
  rwa [h_pow]

/-- `x¹¹ ≤ towerDeg s ≤ x¹¹ (log b)^{1/5}`, where `s = D.towerExp` and
`towerDeg s = 3 ^ (Nat.log 3 s + 5) * 2 ^ s` is the ratio `q₁ / q₀` of the orders of the roots of
unity. -/
instance :
    HasLogBound D u (towerDeg D.towerExp)
      (11 * D.logX + (if u then Real.log D.logB / 5 else 0)) := by
  -- the power of `3` in `towerDeg D.towerExp` is controlled by
  -- `3 ^ Nat.log 3 D.towerExp ≤ D.towerExp + 1`
  have h_succ : D.HasLogUpper (D.towerExp + 1 : ℕ) (max (Real.log D.logX₁) 1 + 1) :=
    .of_lower_of_upper (by lb_lin)
  have h_pow : D.HasLogUpper (3 ^ Nat.log 3 D.towerExp : ℕ) (max (Real.log D.logX₁) 1 + 1) :=
    D.hasLogUpper_of_le (pow_log_le_add_one 3 D.towerExp)
  -- so instance search has an exponent for each factor of `3 ^ (Nat.log 3 s + 5) * 2 ^ s`
  rw [towerDeg, pow_add]
  exact .of_lower_of_upper (by lb_lin_u)

/-- `x¹¹ ≤ f ≤ exp P.constantBound * x¹¹ (log b)^{1/5}` for the number `f` of infinite places of
the number field `E = P.E D.towerExp` of the data. -/
instance hasLogBound_f :
    HasLogBound D u D.f (11 * D.logX + if u then Real.log D.logB / 5 + P.constantBound else 0) := by
  rw [f, P.numInfPlaces_E]
  exact .of_lower_of_upper (by lb_lin_u)

/-- An upper exponent of the number `f` of infinite places of `E` is one of `#S` for every set `S`
of such places. -/
instance {S : Finset D.Φ} [D.HasLogUpper D.f l] : D.HasLogUpper #S l :=
  D.hasLogUpper_of_le (card_le_univ S)

/-- The last rank `n m = k + m (t + 1)` lies between `x^{5.5}` and `e^{12} x^{5.5}`. -/
instance : HasLogBound D u (D.n D.m) (5.5 * D.logX + (if u then 12 else 0)) := by
  rw [n]
  exact .of_lower_of_upper (by lb_lin_u)

/-- The primes `p₀`, `p₁` lie between `b¹⁰` and `b¹¹`. -/
instance (i : Fin 2) : HasLogBound D u (D.levelPrime i) ((if u then 11 else 10) * D.logB) :=
  .of_mem_Icc (D.b ^ 10) (D.b ^ 11) (D.levelPrime_mem i)
    (by lb_lin_u)

/-- `b²⁰ ≤ M ≤ b²²` for `M = p₀ p₁`. -/
lemma M_mem_Icc : (D.M : ℝ) ∈ Set.Icc (D.b ^ 20) (D.b ^ 22) := by
  rw [M, cast_mul]
  constructor
  · grw [← (D.levelPrime_mem 0).1, ← (D.levelPrime_mem 1).1, ← pow_add]
  · grw [(D.levelPrime_mem 0).2, (D.levelPrime_mem 1).2, ← pow_add]

/-- `D.M`, the product `p₀ p₁` of the two primes `D.levelPrime i`, lies between `b²⁰` and `b²²`. -/
instance : HasLogBound D u D.M ((if u then 22 else 20) * D.logB) := by
  rw [M]
  exact .of_lower_of_upper (by lb_lin_u)

/-- The half-gap `halfGap = r ^ 8` lies between `x⁴⁰` and `e²⁵ x⁴⁰`. -/
instance : HasLogBound D u D.halfGap (40 * D.logX + (if u then 25 else 0)) := by
  rw [halfGap]
  exact .of_lower_of_upper (by lb_lin_u)

/-- The gap `Δ = 2 r ^ 8` lies between `x⁴⁰` and `e²⁷ x⁴⁰`. -/
instance : HasLogBound D u D.gap (40 * D.logX + (if u then 27 else 0)) := by
  rw [gap]
  exact .of_lower_of_upper (by lb_lin_u)

/-- `a = x b` has the exponent `log b + log x`. -/
instance : HasLogBound D u D.a (D.logB + D.logX) := by
  rw [cast_a]
  exact .of_lower_of_upper (by lb_lin_u)

/-- The weight `D.natB` at the `b`-places, which is the scale `b`, has the exponent `log b`. -/
instance : HasLogBound D u D.natB D.logB := by
  rw [cast_natB]
  exact .of_lower_of_upper (by lb_lin_u)

/-- `offWeight = a / x₁` has the exponent `log b - log x₁ + log x`. -/
instance : HasLogBound D u D.offWeight (D.logB - D.logX₁ + D.logX) := by
  rw [cast_offWeight]
  exact .of_lower_of_upper (by lb_lin_u)

/-- If `l` is an upper exponent of `#S` and `l'` one of every term `v y`, then `l + l'` is an upper
exponent of `∑ y ∈ S, v y`. -/
instance {κ : Type*} {S : Finset κ} {v : κ → ℝ} [D.HasLogUpper #S l]
    [hv : ∀ y : κ, D.HasLogUpper (v y) l'] :
    D.HasLogUpper (∑ y ∈ S, v y) (l + l') := by
  -- compare with `#S * exp l'`
  have h_term : ∀ y ∈ S, |v y| ≤ exp l' := fun y _ ↦ D.hasLogUpper_iff.1 (hv y)
  have h_sum : |∑ y ∈ S, v y| ≤ #S * exp l' :=
    calc |∑ y ∈ S, v y| ≤ ∑ y ∈ S, |v y| := abs_sum_le_sum_abs v S
      _ ≤ ∑ _y ∈ S, exp l' := sum_le_sum h_term
      _ = #S * exp l' := by simp
  exact hasLogUpper_of_abs_le h_sum

/-- An upper exponent of `|log F| + |log G|` is one of `log (F * G)`, also if `F` or `G` is zero. -/
instance [D.HasLogUpper (|log F| + |log G|) l] : D.HasLogUpper (Real.log (F * G)) l := by
  grind [HasLogBound, log_mul]

/-- An upper exponent of `A log F` is one of `log (F ^ A)`. -/
instance [D.HasLogUpper (A * log F) l] : D.HasLogUpper (Real.log (F ^ A)) l := by simpa

/-- An upper exponent of `A log A` is one of `log A!`. -/
instance [D.HasLogUpper (A * Real.log A) l] : D.HasLogUpper (Real.log A !) l := by
  have h_le : Real.log A ! ≤ Real.log (A ^ A) := by grw [factorial_le_pow, cast_pow]
  exact hasLogUpper_of_le_of_nonneg h_le (log_natCast_nonneg A !)

/-! ### Inequalities and parities of the ranks -/

/-- The rank `k = r + 1 - m` is at least `100 m`, for the number `m` of lifts. -/
lemma hundred_mul_m_le_k : 100 * D.m ≤ D.k := D.nat_le_of_hasLogBound

/-- The rank `k = r + 1 - m` is positive. -/
@[simp]
lemma k_pos : 0 < D.k := by
  have h_one : 1 ≤ D.k := D.nat_le_of_hasLogBound
  exact h_one

/-- The ranks `n j = k + j (t + 1)` increase with `j`. -/
lemma n_mono : Monotone D.n := fun i j hij ↦ by
  simp only [n]
  gcongr

/-- `k = r + 1 - m` is even, as `r` is odd and `m` is even. -/
lemma k_even : Even D.k := by grind

attribute [grind] t gap

attribute [grind =] liftWeight_eq

/-- `t = 5 r` is odd, as `r` is. -/
lemma t_odd : Odd D.t := by grind

/-- `r + 6 ≤ t`, as `t = 5 r` and `r` is a positive power of `3`. -/
lemma r_add_six_le_t : D.r + 6 ≤ D.t := by
  obtain ⟨e, hr⟩ : ∃ e : ℕ, D.r = 3 ^ (e + 1) := D.exists_r_eq_three_pow
  have h_three : 3 ≤ D.r := by
    rw [hr]
    exact Nat.le_self_pow e.succ_ne_zero 3
  rw [t]
  omega

/-- The number `k + t + 1` is at most the half-gap `halfGap = r ^ 8`. -/
lemma k_add_t_add_one_le_halfGap : D.k + D.t + 1 ≤ D.halfGap := D.nat_le_of_hasLogBound

attribute [grind! .] k_add_t_add_one_le_halfGap k_pos hundred_mul_m_le_k k_even t_odd k_le_r
  r_add_six_le_t

end New.Data

end

end GrhPort1

-- New.Derivatives.Field.ChosenPlaces
section GrhPort2

/-!
# Chosen places, characters of given weight, finiteness of pairs and sizes of the different

Fix admissible data `D` (`New.Data`) with primes p₀, p₁ (p_i is `D.levelPrime i`) and an integer
`D.piMBar` of K of norm p₀p₁. The chosen places are the finite places of E that divide the complex
conjugate of `D.piMBar`.

The file defines residue characters at the chosen places, characters of U(1)(𝔸) of given weight and
pairs, and proves that there are finitely many pairs. It also bounds the generator of the different
of E and the root discriminant at the infinite places between `x ^ 10` and `x ^ 12`, where `log x`
is `D.logX`.

## Main definitions and results

* `New.Data.IsChosen`, `New.Data.ChosenPlace`: the chosen places, and those above p_i. Each lies
  above p₀ or p₁ (`New.Data.exists_levelPrime_mem_of_isChosen`). A place above p_i has norm p_i
  (`New.Data.q_eq_levelPrime`).
* `New.Data.chiMLocal`: residue characters of order q₂ at the chosen places, trivial elsewhere. At a
  chosen place it is the q₂-th power of a character `New.Data.chiMLocalRoot` of order q₂².
* `New.Data.chiZero`, `New.Data.chiM`: characters of U(1)(𝔸) of weight -w₀ and trivial tame part,
  and of weight 0 and tame part `New.Data.chiMLocal`. By
  `New.AutChar.exists_hasWeight_of_prod_eq_one` they exist because the formula of
  `New.AutChar.HasWeight` gives 1 on the integral rational points of U(1), which are q₁-th roots of
  unity (`New.Data.exists_char_hasWeight`).
* `New.Data.CriticalPair`: a character of weight -c with tame part trivial off the chosen places,
  and an integer z with 1 ≤ z ≤ t and z ≤ c ≤ 4b. There are finitely many
  (`New.Data.finite_criticalPair`).
* `New.Data.hasLogBound_deltaE`: at every infinite place the generator `New.Parameters.deltaE` of
  the different has absolute value in `[x ^ 10, x ^ 12]`.
* `New.Data.rootDisc_mem_Icc`, `New.Data.hasLogBound_rootDisc`: so does the root discriminant
  `New.Data.rootDisc`, their geometric mean. The class `D.HasLogBound u F l` says `|F| ≤ exp l` for
  `u = true` and `exp l ≤ F` for `u = false`; so `(if u then 12 else 10) * log x` gives both bounds
  at once.

Notions from other files:
* `New.Data.E`: The field E = K(ζ), ζ a primitive root of unity of order q₁, a multiple of q₀ that
  depends on the exponent s = `D.towerExp` of the data; `New.Data.Φ` is the type of its infinite
  places.
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.
* `New.Parameters.q₂`: The natural number q₂ = (q₀d)^(s+6); q₂² divides p_i - 1.
* `New.Data.liftWeight`: The number w_j(σ) = κ(σ) + (j + 1/2) Δ, with κ = `New.Data.weight`, the gap
  Δ = `New.Data.gap` and Δ/2 = `New.Data.halfGap`.
-/

noncomputable section

/-! ## Chosen places and characters of given weight -/

namespace New.Data

open Ideal NumberField Finset MulChar Parameters NeZero AutChar Nat

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : Data P) {i : Fin 2} {w : FinPlace D.E}

/-- The complex conjugate of the integer `D.piMBar` of K, of norm p₀p₁, as an integer of E; the
chosen places are its prime divisors. -/
abbrev piM : 𝓞 D.E := star (algebraMap (𝓞 P.K) (𝓞 D.E) D.piMBar)

/-- The finite place w of E is chosen: it divides the complex conjugate of the integer `D.piMBar` of
K, of norm p₀p₁. -/
def IsChosen (w : FinPlace D.E) : Prop := D.piM ∈ w.asIdeal

/-! ### The chosen places -/

/-- The chosen places above the prime p_i = `D.levelPrime i`: the finite places w of E that are
chosen, that is, divide the complex conjugate of `D.piMBar` (`New.Data.IsChosen`, written out), and
divide p_i. -/
protected abbrev ChosenPlace (i : Fin 2) : Type :=
  {w : FinPlace D.E // D.piM ∈ w.asIdeal ∧ ↑(D.levelPrime i) ∈ w.asIdeal}

/-- The product of `D.piM` and its complex conjugate is `D.M = p₀ p₁` in 𝓞_E. -/
lemma piM_mul_star : D.piM * star D.piM = D.M := by
  have h_conj : algebraMap (𝓞 P.K) (𝓞 D.E) (star D.piMBar) = D.piM :=
    RingOfIntegers.ext (map_star_CM (algebraMap P.K D.E) (D.piMBar : P.K))
  rw [star_star, ← h_conj, ← map_mul, mul_comm, D.piMBar_mul_star]
  simp [M]

@[simp]
lemma piMBar_ne_zero : D.piMBar ≠ 0 := fun h_zero ↦ by
  simpa [h_zero, NeZero.ne] using D.piMBar_mul_star

lemma piM_ne_zero : D.piM ≠ 0 := by simp

/-- The data `D` carry two distinct primes p₀, p₁ and an integer `D.piMBar` of K of norm p₀p₁;
`D.piM` is the complex conjugate (`star`) of its image in 𝓞_E. For i = 0 and i = 1, the product of
`D.piM` and its conjugate is p_i = `D.levelPrime i` times a natural number prime to p_i. -/
lemma exists_piM_mul_star_eq_levelPrime_mul_coprime {i : Fin 2} : ∃ c : ℕ,
    D.piM * star D.piM = D.levelPrime i * c ∧ (D.levelPrime i).Coprime c := by
  have h_ne : i ≠ i.rev := by fin_cases i <;> decide
  have h_coprime : (D.levelPrime i).Coprime (D.levelPrime i.rev) :=
    (coprime_primes (D.levelPrime_prime i) (D.levelPrime_prime i.rev)).2
      (D.levelPrime_injective.ne h_ne)
  have h_prod : D.M = D.levelPrime i * D.levelPrime i.rev := by
    fin_cases i <;> simp [M, mul_comm]
  exact ⟨D.levelPrime i.rev, by rw [piM_mul_star, h_prod, Nat.cast_mul], h_coprime⟩

/-- If a finite place w of E is chosen, that is, its prime ideal contains `D.piM` (an integer of E
whose product with its complex conjugate is p₀p₁), then w lies above one of the two primes
p₀ = `D.levelPrime 0`, p₁ = `D.levelPrime 1` of the data `D`. -/
lemma exists_levelPrime_mem_of_isChosen (hw : D.IsChosen w) :
    ∃ i : Fin 2, ↑(D.levelPrime i) ∈ w.asIdeal := by
  -- The prime `w` contains `D.piM * star D.piM = p₀ p₁`, hence one of the two factors.
  have h_mem : D.piM * star D.piM ∈ w.asIdeal := mul_mem_right _ _ hw
  rw [piM_mul_star, M, Nat.cast_mul] at h_mem
  exact Fin.exists_fin_two.2 (w.isPrime.mem_or_mem h_mem)

/-- A finite place w of E whose prime ideal contains `D.piM` (`D.IsChosen w`) lies above p₀ or p₁.
So the set of such places is the union over i = 0, 1 of the places that contain both `D.piM` and p_i
(`D.ChosenPlace i`). -/
lemma isChosen_iff : D.IsChosen w ↔ ∃ i : Fin 2, D.IsChosen w ∧ ↑(D.levelPrime i) ∈ w.asIdeal :=
  ⟨fun hw ↦ (D.exists_levelPrime_mem_of_isChosen hw).imp fun _ h_mem ↦ ⟨hw, h_mem⟩,
    fun ⟨_, hw, _⟩ ↦ hw⟩

/-- If a finite place w of E lies above the prime p_i = `D.levelPrime i` of the data, then its
absolute norm `w.q`, the number of elements of the residue field, equals p_i; that is, w has residue
degree one. -/
lemma q_eq_levelPrime (hw : ↑(D.levelPrime i) ∈ w.asIdeal) : w.q = D.levelPrime i :=
  q_eq_of_modEq_one (D.levelPrime_modEq_one i) hw

lemma finite_isChosen : {w : FinPlace D.E | D.IsChosen w}.Finite := by
  simp [IsChosen, ← dvd_span_singleton, finite_factors]

/-! ### The residue characters ω -/

/-- Let w be a chosen place of E: its prime ideal contains `D.piM`, the complex conjugate of the
integer `D.piMBar` of K of norm p₀p₁. Then the residue field at w has a complex multiplicative
character `T` of order q₂², where q₂ = `P.q₂ D.towerExp` is (q₀d)^(s+6) for s = `D.towerExp`. -/
lemma exists_mulChar_orderOf_eq_sq_of_isChosen (hw : D.IsChosen w) :
    ∃ T : MulChar (ResField w) ℂ, orderOf T = P.q₂ D.towerExp ^ 2 := by
  -- The residue field has `p_i` elements for some `i`, and `q₂ ^ 2 ∣ p_i - 1`.
  obtain ⟨i, h_mem⟩ : ∃ i : Fin 2, ↑(D.levelPrime i) ∈ w.asIdeal :=
    D.exists_levelPrime_mem_of_isChosen hw
  have h_dvd : P.q₂ D.towerExp ^ 2 ∣ Fintype.card (ResField w) - 1 := by
    simpa [← Nat.card_eq_fintype_card, card_ResField, D.q_eq_levelPrime h_mem] using
      D.dvd_levelPrime_sub_one i
  exact exists_mulChar_orderOf _ h_dvd (Complex.isPrimitiveRoot_exp _ (NeZero.ne _))

/-- A fixed complex multiplicative character of order q₂² of the residue field at a chosen place. -/
def chiMLocalRoot (h : D.IsChosen w) : MulChar (ResField w) ℂ :=
  (D.exists_mulChar_orderOf_eq_sq_of_isChosen h).choose

lemma orderOf_chiMLocalRoot (hw : D.IsChosen w) :
    orderOf (D.chiMLocalRoot hw) = P.q₂ D.towerExp ^ 2 :=
  (D.exists_mulChar_orderOf_eq_sq_of_isChosen hw).choose_spec

open scoped Classical in
/-- The residue characters ω_w: at a chosen place the q₂-th power of the character
`New.Data.chiMLocalRoot` of order q₂², and trivial elsewhere. -/
def chiMLocal (w : FinPlace D.E) : MulChar (ResField w) ℂ :=
  if h : D.IsChosen w then D.chiMLocalRoot h ^ P.q₂ D.towerExp else 1

/-- At a chosen place, ω_w = `D.chiMLocal w` is the q₂-th power of the fixed character of order
q₂². -/
lemma chiMLocal_of_isChosen (hw : D.IsChosen w) :
    D.chiMLocal w = D.chiMLocalRoot hw ^ P.q₂ D.towerExp := dite_eq_left hw

lemma orderOf_chiMLocal (hw : D.IsChosen w) : orderOf (D.chiMLocal w) = P.q₂ D.towerExp := by
  rw [D.chiMLocal_of_isChosen hw, orderOf_pow' _ (NeZero.ne _), D.orderOf_chiMLocalRoot hw, sq,
    Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (NeZero.pos _)]

@[simp]
lemma chiMLocal_eq_one_of_not_isChosen (hw : ¬D.IsChosen w) : D.chiMLocal w = 1 := dite_eq_right hw

/-- Let w be a finite place of E and ω_w = `D.chiMLocal w` the character of its residue field that
is the q₂-th power of a fixed character of order q₂² if w divides `D.piM`, and trivial otherwise.
Then ω_w(x) = 1 for every x in the residue field with x^q₁ = 1. -/
lemma chiMLocal_apply_eq_one_of_pow_q₁_eq_one {x : ResField w} (hx : x ^ D.q₁ = 1) :
    D.chiMLocal w x = 1 := by
  by_cases hw : D.IsChosen w
  · -- At a chosen place `D.chiMLocal w` is a `q₂`-th power, and `q₁ ∣ q₂`.
    have h_dvd : D.q₁ ∣ P.q₂ D.towerExp := (dvd_mul_right _ P.d).trans q₁_mul_d_dvd_q₂
    have hx_pow : x ^ P.q₂ D.towerExp = 1 := by
      obtain ⟨c, hc⟩ := h_dvd
      rw [hc, pow_mul, hx, one_pow]
    calc D.chiMLocal w x = D.chiMLocalRoot hw (x ^ P.q₂ D.towerExp) := by
          rw [D.chiMLocal_of_isChosen hw, pow_apply' _ (NeZero.ne _), map_pow]
      _ = 1 := by rw [hx_pow, map_one]
  · have hx_unit : IsUnit x := .of_pow_eq_one hx (NeZero.ne _)
    rw [D.chiMLocal_eq_one_of_not_isChosen hw, MulChar.one_apply hx_unit]

/-- Let `ψ` give, for each finite place w of E, a complex multiplicative character of the residue
field at w. If `ψ w = 1`, then for every integer n the w-component of ωⁿψ, where ω = `D.chiMLocal`,
raised to the power q₂ = `P.q₂ D.towerExp`, is trivial. -/
lemma chiMLocal_zpow_mul_pow_eq_one {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (n : ℤ)
    (hψ : ψ w = 1) : (D.chiMLocal ^ n * ψ) w ^ P.q₂ D.towerExp = 1 := by
  by_cases hw : D.IsChosen w
  · simp [hψ, ← D.orderOf_chiMLocal hw]
  · simp [hψ, hw]

/-! ### The characters `chiZero` and `chiM`, and pairs -/

/-- Let γ be an element of `unitary D.E`, that is, γγ̄ = 1 in E, and suppose γ is integral over ℤ.
Then γ is a power of ζ = `P.ζ D.towerExp`, the primitive root of unity of order q₁. -/
lemma exists_zeta_pow_eq_of_isIntegral {γ : unitary D.E} (hγ : IsIntegral ℤ (γ : D.E)) :
    ∃ k : ℕ, P.ζ D.towerExp ^ k = γ := by
  have h_order : IsOfFinOrder (γ : D.E) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos _, pow_torsionOrder_eq_one γ hγ⟩
  exact (exists_zeta_pow_eq h_order).imp fun _ hk ↦ hk.right

/-- For every k, the product ∏_v γ_v^{w₀(v)} over the infinite places v of E is 1 at γ = ζ^k. Here
γ_v = `New.Φ v γ` is the image of γ under the complex embedding chosen at v, and
ζ = `P.ζ D.towerExp` is the primitive root of unity of order q₁ = `D.q₁` in E. The exponent
w₀(v) = `D.liftWeight 0 v` is the natural number κ(v) + r⁸, where κ(v) = `D.weight v` is a multiple
of q₁ given with the data and r⁸ = `D.halfGap` does not depend on v. -/
lemma prod_phi_zeta_pow_pow_liftWeight_zero_eq_one (k : ℕ) :
    ∏ v : D.Φ, New.Φ v (P.ζ D.towerExp ^ k) ^ D.liftWeight 0 v = 1 := by
  -- The weight `D.liftWeight 0` is `halfGap` mod `q₁` at every place, and `ζ` has norm `1` to `K`.
  have h_weight (v : D.Φ) : D.liftWeight 0 v ≡ D.halfGap [MOD D.q₁] := by
    simpa [liftWeight_eq] using (D.q₁_dvd_weight v).modEq_zero_nat.add_right D.halfGap
  have h_pow : (P.ζ D.towerExp ^ k) ^ D.q₁ = 1 := by
    rw [pow_right_comm, isPrimitiveRoot_zeta.pow_eq_one, one_pow]
  calc _ = ∏ v : D.Φ, New.Φ v ((P.ζ D.towerExp ^ k) ^ D.halfGap) :=
        prod_congr rfl fun v _ ↦ by rw [← map_pow, pow_eq_pow_of_modEq (h_weight v) h_pow]
    _ = Algebra.norm P.K ((P.ζ D.towerExp ^ k) ^ D.halfGap) := prod_phi_eq_norm
    _ = 1 := by simp [norm_zeta_eq_one]

/-- For all natural numbers a and n there is a character μ of U(1)(𝔸), the norm-one adeles of E,
trivial on the elements coming from E, of weight v ↦ -a·w₀(v) and tame part (ω_w^n)_w: for u with
integral finite part, μ(u) = ∏_v u_v^{-a·w₀(v)} · ∏_w ω_w(u mod w)^n, over the infinite places v and
the finite places w. Here w₀(v) = `D.liftWeight 0 v` is the natural number `D.weight v + D.r ^ 8`,
and ω_w = `D.chiMLocal w` is a character of the residue field at w, of order q₂ if w divides `D.piM`
and trivial otherwise. -/
lemma exists_char_hasWeight (a n : ℕ) :
    ∃ μ : AutChar D.E, HasWeight μ (fun v : InfinitePlace D.E ↦ -a * D.liftWeight 0 v)
      (D.chiMLocal ^ n) := by
  -- By `exists_hasWeight_of_prod_eq_one` it suffices that the formula of `HasWeight` gives `1` on
  -- an integer `γ` with `γ γ̄ = 1`. Such a `γ` is a root of unity, hence a power of `ζ`, and
  -- `γ ^ q₁ = 1`.
  refine exists_hasWeight_of_prod_eq_one (S := D.finite_isChosen.toFinset)
    (fun w hw ↦ by simp [D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw)]) fun γ hγ ↦ ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, P.ζ D.towerExp ^ k = γ :=
    D.exists_zeta_pow_eq_of_isIntegral (algebraMap_mem_Ô.1 hγ)
  have hγ_pow : (γ : D.E) ^ D.q₁ = 1 := by
    rw [← hk, pow_right_comm, isPrimitiveRoot_zeta.pow_eq_one, one_pow]
  have h_inf : ∏ v : D.Φ, New.Φ v (γ : D.E) ^ (-a * D.liftWeight 0 v : ℤ) = 1 := by
    simp_rw [mul_comm (-a : ℤ), zpow_mul, zpow_natCast, prod_zpow, ← hk,
      D.prod_phi_zeta_pow_pow_liftWeight_zero_eq_one, one_zpow]
  rw [h_inf, one_mul]
  -- At a finite place the residue of `γ` is a `q₁`-th root of unity.
  refine prod_eq_one fun w _ ↦ ?_
  set x : ResField w := reduceAt w ⟨algebraMap D.E (𝔸f D.E) γ, hγ⟩ with x_def
  have hx : x ^ D.q₁ = 1 := by simp [x_def, ← map_pow, hγ_pow, ← OneMemClass.one_def]
  obtain ⟨u, hu⟩ : IsUnit x := .of_pow_eq_one hx (NeZero.ne _)
  rw [← hu, Pi.pow_apply, pow_apply_coe, hu, D.chiMLocal_apply_eq_one_of_pow_q₁_eq_one hx, one_pow]

/-- A fixed character of U(1)(𝔸), trivial on rational points, of weight −w₀ (`New.Data.liftWeight`
at j = 0) and trivial tame part. -/
def chiZero : AutChar D.E := (D.exists_char_hasWeight 1 0).choose

/-- A fixed character of U(1)(𝔸), trivial on rational points, of weight 0 and tame part ω
(`New.Data.chiMLocal`). -/
def chiM : AutChar D.E := (D.exists_char_hasWeight 0 1).choose

lemma chiZero_hasWeight :
    D.chiZero.HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight 0 v) 1 := by
  simpa [chiZero] using (D.exists_char_hasWeight 1 0).choose_spec

lemma chiM_hasWeight : D.chiM.HasWeight 0 D.chiMLocal := by
  simpa [chiM, Pi.zero_def] using (D.exists_char_hasWeight 0 1).choose_spec

/-- A pair: an integer 1 ≤ z ≤ t and a character ν of U(1)(𝔸) of weight −c, with z ≤ c(v) ≤ 4b at
every infinite place v and tame part supported on the chosen places. Here t = `D.t` is the natural
number 5r, r the rank of the target, and b = `D.b` is the real scale b of the data, the weight at
the b-places. -/
structure CriticalPair where
  /-- The character ν of `U(1)(𝔸)`, trivial on rational points. -/
  character : AutChar D.E
  /-- The function c: minus the weight of ν at each infinite place. -/
  negWeight : D.Φ → ℕ
  /-- The tame part ψ of ν: a character of the residue field at each finite place. -/
  tamePart : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ
  /-- The integer of the pair, a lower bound for c. -/
  z : ℕ
  /-- ν has weight -c and tame part ψ. -/
  hasWeight : character.HasWeight (fun v : D.Φ ↦ -negWeight v) tamePart
  /-- The tame part is trivial off the chosen places. -/
  tamePart_eq_one (w : New.FinPlace D.E) (hw : ¬D.IsChosen w) : tamePart w = 1
  /-- `1 ≤ z ≤ t`. -/
  z_mem : z ∈ Set.Icc 1 D.t
  /-- c is at least `z` at every infinite place. -/
  le_negWeight (v : D.Φ) : z ≤ negWeight v
  /-- c is at most `4 b` at every infinite place. -/
  negWeight_le (v : D.Φ) : negWeight v ≤ 4 * D.b

end New.Data

/-!
## Finiteness of pairs

The type `New.Data.CriticalPair` is finite. The input is the finiteness of the set of characters of
a given weight and tame part (`New.AutChar.finite_setOf_hasWeight`).
-/

section FinitePairs

open Set New AutChar Data CriticalPair

/-- There are finitely many pairs for the data `D`: an integer `z ∈ [1, t]` with a character of
`U(1)(𝔸)` of weight `-c`, `z ≤ c v ≤ 4 b`, whose tame part is trivial off the chosen places. -/
instance New.Data.finite_criticalPair {P : Parameters} {D : Data P} : Finite D.CriticalPair := by
  -- The weight, the integer `z` and the tame part range over finite sets, and there are finitely
  -- many characters of a given weight and tame part.
  let S : Finset (FinPlace D.E) := D.finite_isChosen.toFinset
  let data (p : D.CriticalPair) :
      Iic (fun _ : D.Φ ↦ ⌊4 * D.b⌋₊) × Icc 1 D.t × ∀ w : S, MulChar (ResField w.val) ℂ :=
    (⟨p.negWeight, fun v ↦ Nat.le_floor (p.negWeight_le v)⟩, ⟨p.z, p.z_mem⟩, S.restrict p.tamePart)
  have h_data {p q : D.CriticalPair} (h_eq : data p = data q) :
    p.negWeight = q.negWeight ∧ p.z = q.z ∧ p.tamePart = q.tamePart := by
    obtain ⟨hc, hz, hψ⟩ : p.negWeight = q.negWeight ∧ p.z = q.z ∧ S.restrict p.tamePart = S.restrict
      q.tamePart := by
      simpa [data, Subtype.ext_iff] using h_eq
    refine ⟨hc, hz, funext fun w ↦ ?_⟩
    by_cases hw : D.IsChosen w
    · exact congrFun hψ ⟨w, by simpa [S] using hw⟩
    · rw [p.tamePart_eq_one w hw, q.tamePart_eq_one w hw]
  rw [← finite_univ_iff]
  refine .of_finite_fibers data (toFinite _) ?_
  rintro _ ⟨p, -, rfl⟩
  refine .of_finite_image (f := CriticalPair.character)
    ((finite_setOf_hasWeight (fun v : D.Φ ↦ -p.negWeight v) p.tamePart).subset ?_) ?_
  · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    obtain ⟨hc, -, hψ⟩ := h_data hq
    rw [← hc, ← hψ]
    exact q.hasWeight
  · -- Two pairs with the same data and the same character agree; the other fields are proofs.
    rintro q ⟨-, hq⟩ q' ⟨-, hq'⟩ hν
    obtain ⟨hc, hz, hψ⟩ := h_data (hq.trans hq'.symm)
    cases q
    cases q'
    congr

end FinitePairs

/-! ## Bounds for the different and the root discriminant at infinity -/

namespace New.Parameters

open Real Polynomial NeZero Finset NumberField

variable {P : Parameters} {s : ℕ}

/-- At every infinite place `v` of `E = P.E s`, the generator `δ = P.deltaE s` of the different has
`|δ|_v = A * towerDeg s * √d` for some `A > 0` with `|log A| ≤ P.constantBound`. Here `d = P.d` is
the prime with `K = ℚ(√-d)`, `towerDeg s = q₁ / q₀` is the quotient of the orders of the roots of
unity `ζ` and `ζ ^ towerDeg s`, `q₀ = P.q₀` the fixed modulus, and `P.constantBound` is a sum of
constants that depend only on `q₀` and `d`. -/
lemma exists_abs_log_le_and_apply_deltaE_eq (v : P.Φ s) :
    ∃ A : ℝ, 0 < A ∧ |log A| ≤ P.constantBound ∧ v (P.deltaE s).val = A * towerDeg s * √P.d := by
  -- The cyclotomic polynomial of order `q₁` is `P₀(X ^ towerDeg s)`, `P₀` that of order `q₀`, so
  -- `A = |P₀'(ξ)|` for the primitive `q₀`-th root of unity `ξ = ζ ^ towerDeg s`.
  have hζ : IsPrimitiveRoot (v.embedding (P.ζ s)) (P.q₁ s) :=
    isPrimitiveRoot_zeta.map_of_injective v.embedding.injective
  set ξ : ℂ := v.embedding (P.ζ s) ^ towerDeg s with ξ_def
  have hξ : ξ ∈ primitiveRoots P.q₀ ℂ :=
    (mem_primitiveRoots one_le).2 (hζ.pow one_le (mul_comm P.q₀ (towerDeg s)))
  set A : ℝ := ‖(cyclotomic P.q₀ ℂ).derivative.eval ξ‖ with A_def
  -- Chain rule for `P₀(X ^ towerDeg s)` at the image of `ζ`, which has absolute value `1`.
  have h_chain : v.embedding (P.relDifferentGen s) = (cyclotomic P.q₀ ℂ).derivative.eval ξ *
      (towerDeg s * v.embedding (P.ζ s) ^ (towerDeg s - 1)) :=
    calc _ = (cyclotomic (P.q₁ s) ℂ).derivative.eval (v.embedding (P.ζ s)) := by
          simp [← eval_map_apply, ← derivative_map]
      _ = _ := by simp [← expand_towerDeg_cyclotomic, derivative_expand, ξ_def]
  have h_relDiff : v (P.relDifferentGen s) = A * towerDeg s := by
    simp [← v.norm_embedding_eq, h_chain, A_def, hζ.norm'_eq_one NeZero.out]
  have hA_pos : 0 < A := by
    simpa [h_relDiff, NeZero.pos] using v.pos_iff.2 (P.relDifferentGen_ne_zero s)
  -- `|log A|` is one of the terms of the sum in `P.constantBound`.
  have h_term :
      |log A| ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ, |log ‖(cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
    single_le_sum (f := fun w : ℂ ↦ |log ‖(cyclotomic P.q₀ ℂ).derivative.eval w‖|)
      (fun _ _ ↦ abs_nonneg _) hξ
  refine ⟨A, hA_pos, h_term.trans ?_, by rw [infinitePlace_apply_deltaE, h_relDiff]⟩
  rw [constantBound, ← add_assoc]
  exact le_add_of_nonneg_left (by positivity)

/-- At every infinite place `v` of `E = P.E s`, the absolute value of the generator `P.deltaE s` of
the different has the order of magnitude of the root discriminant `rootDiscr (P.E s)` (this is
`D.rootDisc` for data `D` of exponent `s`): their logarithms differ by at most
`2 * P.constantBound`. -/
theorem abs_log_deltaE_sub_log_rootDiscr_le (v : P.Φ s) :
    |log (v (P.deltaE s).val) - log (rootDiscr (P.E s))| ≤ 2 * P.constantBound := by
  -- All `log |δ|_w`, `δ = P.deltaE s`, are within `P.constantBound` of one number `Q`, and so is
  -- their mean.
  let Q : ℝ := log (towerDeg s * √P.d)
  let f : ℕ := Core.numInfPlaces (P.E s)
  have hQ_ne : (towerDeg s * √P.d : ℝ) ≠ 0 := by simp [NeZero.ne]
  have h_place (w : P.Φ s) : w (P.deltaE s).val ≠ 0 ∧ |log (w (P.deltaE s).val) - Q| ≤
    P.constantBound := by
    obtain ⟨A, hA, h_log, h_eq⟩ := exists_abs_log_le_and_apply_deltaE_eq w
    rw [h_eq, mul_assoc, log_mul hA.ne' hQ_ne, add_sub_cancel_right]
    exact ⟨mul_ne_zero hA.ne' hQ_ne, h_log⟩
  have h_sum : f * (log (rootDiscr (P.E s)) - Q) = ∑ w : P.Φ s, (log (w (P.deltaE s).val) - Q) := by
    simp [f, ← log_prod fun w _ ↦ (h_place w).left, prod_deltaE_eq_rootDiscr_pow, mul_sub]
  have h_mean : |log (rootDiscr (P.E s)) - Q| ≤ P.constantBound := by
    refine le_of_mul_le_mul_left ?_ (mod_cast NeZero.pos f : (0 : ℝ) < f)
    calc _ = |∑ w : P.Φ s, (log (w (P.deltaE s).val) - Q)| := by rw [← h_sum, abs_mul, Nat.abs_cast]
      _ ≤ ∑ _w : P.Φ s, P.constantBound := by grw [abs_sum_le_sum_abs, (h_place _).right]
      _ = f * P.constantBound := by simp [f, Core.numInfPlaces]
  calc _ ≤ |log (v (P.deltaE s).val) - Q| + |Q - log (rootDiscr (P.E s))| := abs_sub_le _ Q _
    _ ≤ 2 * P.constantBound := by grw [(h_place v).right, abs_sub_comm, h_mean, two_mul]

end New.Parameters

namespace New.Data

open Real Polynomial NeZero Parameters Finset

variable {P : Parameters} (D : Data P)

/-- At every infinite place `v : D.Φ` of the field `E` of exponent `s = D.towerExp`, the generator
`δ = P.deltaE s` of the different has `|δ|_v` in `[x ^ 10, x ^ 12]`, where `x = exp D.logX` is the
smallest of the three scales `x`, `x₁`, `b` of the data: the upper bound for `u = true`, the lower
bound for `u = false`. -/
instance hasLogBound_deltaE (v : D.Φ) (u : Bool) :
    D.HasLogBound u (v (P.deltaE D.towerExp)) ((if u then 12 else 10) * D.logX) := by
  -- The term `log A`, bounded by `P.constantBound`, is negligible against `log x`, while
  -- `towerDeg s` has size about `x ^ 11`.
  obtain ⟨A, hA, h_log, h_eq⟩ := exists_abs_log_le_and_apply_deltaE_eq v
  rw [h_eq, ← exp_log hA]
  -- Instance search bounds the product `exp (log A) * towerDeg s * √d` factor by factor. The
  -- sum of the exponents is compared with `10 log x` and `12 log x` by `h_log` and
  -- the scale inequalities, in a `linarith` step (a `grind` proof term here overflows the
  -- kernel recursion depth).
  refine .of_lower_of_upper ?_
  have h_log' : -(P.constantBound : ℝ) ≤ log A ∧ log A ≤ P.constantBound := abs_le.mp h_log
  have hc : (64 : ℝ) ≤ P.constantBound := (le_constantBound (P := P)).1
  have h_d : (P.d : ℝ) ≤ P.constantBound := (le_constantBound (P := P)).2.2.1
  have h_c1 : (1000000000000 : ℝ) * P.constantBound ≤ Real.log D.logB := by
    have h := D.constantBound_le
    rwa [show (1e12 : ℝ) = 1000000000000 by norm_num] at h
  have h_llB : (0 : ℝ) ≤ Real.log D.logB := by linarith
  have h_cb_le : P.constantBound ≤ Real.log D.logB := by linarith
  have h_llB_le_logX : Real.log D.logB ≤ D.logX := by linarith [D.mul_log_logB_le_logX]
  cases u
  · simp
    linarith
  · simp
    linarith

/-- The root discriminant `rd_E = D.rootDisc` of the field `E = D.E` lies in `[x ^ 10, x ^ 12]`. -/
lemma rootDisc_mem_Icc : D.rootDisc ∈ Set.Icc (D.x ^ 10) (D.x ^ 12) := by
  have h_prod : D.rootDisc ^ D.f = ∏ v : D.Φ, v (P.deltaE D.towerExp) :=
    prod_deltaE_eq_rootDiscr_pow.symm
  have h_lower (v : D.Φ) : D.x ^ 10 ≤ v (P.deltaE D.towerExp) := by
    simpa [← exp_nat_mul] using D.hasLogLower_iff.1 (D.hasLogBound_deltaE v false)
  have h_upper (v : D.Φ) : v (P.deltaE D.towerExp) ≤ D.x ^ 12 := by
    simpa [← exp_nat_mul] using le_of_abs_le (D.hasLogUpper_iff.1 (D.hasLogBound_deltaE v true))
  -- Compare `f`-th powers, `f` the number of infinite places.
  constructor
  · refine le_of_pow_le_pow_left₀ (ne D.f) (rootDiscr_pos D.E).le ?_
    grw [h_prod, ← h_lower, prod_const, card_univ]
  · refine le_of_pow_le_pow_left₀ (ne D.f) (by positivity) ?_
    grw [h_prod, h_upper, prod_const, card_univ]

/-- The root discriminant of `E` has the upper exponent `12 log x` (`u = true`) and the lower
exponent `10 log x` (`u = false`), where `log x = D.logX`. -/
instance hasLogBound_rootDisc (u : Bool) :
    D.HasLogBound u D.rootDisc ((if u then 12 else 10) * D.logX) :=
  .of_mem_Icc (D.x ^ 10) (D.x ^ 12) D.rootDisc_mem_Icc (by cases u <;> simp)

end New.Data

end

end GrhPort2

-- New.Reduction.Data.LevelAndTwists
section GrhPort3

/-!
# Weight bounds, the level N, and twists and m-fold twists for chains of lifts

The data `D` (`New.Data`) fix a CM field `E = D.E`, scales `x ≤ x₁ ≤ b`, a number `m` of lifts,
weights `κ` and `κ_j = D.liftWeight j` at the infinite places and a level `N`. The file bounds the
weight `κ` (`New.Data.weight`) and the numbers `κ_s` (`New.Data.shiftedWeight`,
`New.Data.liftWeight`). For a chain of lifts one takes powers `ϑ ^ j` of an m-fold twist `ϑ`, whose
powers of exponent `1, …, m` are all twists.

## Main definitions and results

* `New.Data.targetParameter`: the row parameter, a sequence of integers at each infinite place.
  `New.Data.targetParameter_eq` writes its later entries as `Δ / 2 - κ_j`.
* `New.Data.logLevelTarget`: the logarithm of the lower end of the range for the level, between
  `m log b` and `24 m log b`. `New.Data.log_N_mem_Icc_logLevelTarget` puts `log N` within `√(log b)`
  above it, so `log N` lies between `m log b` and `30 m log b`. `New.Data.N_modEq_one` gives `N ≡ 1`
  modulo `New.Data.cyclotomicConductor`.
* `New.Data.TameChar`, `New.Data.Twist`: characters of `U(1)(𝔸)` of weight `0` with tame part
  `tamePart` supported on a finite set `Q` of places; a twist has `tamePart w ≠ 1` on `Q`.
* `New.Data.untwistedLiftChar`, `New.Data.liftChar`: the characters `μ_j⁰` and `μ_j⁰ ϑ` of weight
  `-κ_j`.
* `New.Data.MFoldTwist`: twists whose powers of exponent `1, …, m` are twists
  (`New.Data.MFoldTwist.powTwist`).
* `New.Data.chainChar`: the character `μ_j⁰ ϑ ^ j` of lift `j` of a chain. It is given by
  `New.Data.liftChar` applied to `ϑ ^ j` and `j`.

Notions from other files:
* `New.Data.weight`: the weight `κ` of an infinite place of `E`. It is `b = a / x` at the
  `b`-places, which form a chosen finite set `D.bPlaces`, and `a / x₁` at the others; `a = x b`.
* `New.Data.shiftedWeight`, `New.Data.liftWeight`: `D.shiftedWeight i σ` is `κ_s = κ + (s + 1/2) Δ`
  at `s = i / 2`, and `D.liftWeight j σ` is `κ_j`; the gap is `Δ = D.gap = 2 * D.halfGap`.
* `New.Data.HasLogBound`: `D.HasLogBound u F l` is `|F| ≤ exp l` if `u` is true (`D.HasLogUpper`)
  and `exp l ≤ F` if `u` is false (`D.HasLogLower`).
* `New.AutChar`: the group of automorphic characters of `U(1)(𝔸)`.
* `New.AutChar.HasWeight`: `μ.HasWeight e ψ` says that the character `μ` has weight `e` and tame
  part `ψ`, that is, almost all residue characters `ψ_w` are trivial and
  `μ(u) = ∏_v u_v ^ e(v) * ∏_w ψ_w(u mod w)` whenever `u` has integral finite part.
-/

noncomputable section

namespace New.Data

/-! ### Comparison of the exponents of `HasLogBound`

The comparison `l < l'` of the exponents in `New.Data.le_of_hasLogBound` is a default argument whose
default proof runs the macro `lb_lin` of `New.Reduction.Data.Magnitudes`. That macro is `local` to
`Magnitudes`, so its default value cannot be elaborated in this file. The sites below therefore pass
the argument explicitly, with the tactic `exp_lin`, which repeats `lb_lin` with the public lemmas. -/

section Exponents

variable {P : Parameters} (D : Data P)

/-- The first scale inequality with a plain numeral, for `linarith`. -/
private lemma expLin_scale1 : (1000000000000 : ℝ) * P.constantBound ≤ Real.log D.logB := by
  have h := D.constantBound_le
  rwa [show (1e12 : ℝ) = 1000000000000 by norm_num] at h

/-- The second scale inequality. -/
private lemma expLin_scale2 : 100 * Real.log D.logB ≤ D.logX := D.mul_log_logB_le_logX

/-- The third scale inequality with a plain numeral, for `linarith`. -/
private lemma expLin_scale3 : (1000000 : ℝ) * D.logX ≤ D.logX₁ := by
  have h := D.logX_le_logX₁
  rwa [show (1e6 : ℝ) = 1000000 by norm_num] at h

/-- The fourth scale inequality with a plain numeral, for `linarith`. -/
private lemma expLin_scale4 : (1000000 : ℝ) * D.logX₁ ≤ D.logB := by
  have h := D.logX₁_le_logB
  rwa [show (1e6 : ℝ) = 1000000 by norm_num] at h

/-- The fifth scale inequality. -/
private lemma expLin_scale5 : 6 * Real.log D.logX₁ ≤ Real.log D.logB :=
  D.log_logX₁_le_log_logB

private lemma expLin_constantBound_pos : 0 < P.constantBound := by
  linarith [(le_constantBound (P := P)).1]

private lemma expLin_log_logB_pos : 0 < Real.log D.logB := by
  have h := D.expLin_scale1
  linarith [expLin_constantBound_pos (P := P)]

private lemma expLin_logX_pos : 0 < D.logX := by
  have h := D.expLin_scale2
  linarith [D.expLin_log_logB_pos]

private lemma expLin_logX1_pos : 0 < D.logX₁ := by
  have h := D.expLin_scale3
  linarith [D.expLin_logX_pos]

private lemma expLin_logB_pos : 0 < D.logB := by
  have h := D.expLin_scale4
  linarith [D.expLin_logX1_pos]

private lemma expLin_log_logB_ge : (64000000000000 : ℝ) ≤ Real.log D.logB := by
  have hc : (64 : ℝ) ≤ P.constantBound := (le_constantBound (P := P)).1
  have h1 : (64000000000000 : ℝ) ≤ 1000000000000 * P.constantBound := by
    have := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 1000000000000 by norm_num)
    linarith
  exact h1.trans D.expLin_scale1

private lemma expLin_log_logX1_pos : 0 < Real.log D.logX₁ := by
  have h1 : (1 : ℝ) < D.logX₁ := by
    have h := D.expLin_scale3
    have h2 := D.expLin_scale2
    linarith [D.expLin_log_logB_ge]
  exact Real.log_pos h1

private lemma expLin_constantBound_le_log_logB : P.constantBound ≤ Real.log D.logB := by
  have hc : (0 : ℝ) ≤ P.constantBound := (expLin_constantBound_pos (P := P)).le
  have h1 : P.constantBound ≤ 1000000000000 * P.constantBound := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1000000000000 by norm_num) hc
    simpa using this
  exact h1.trans D.expLin_scale1

private lemma expLin_log_logB_le_logB : Real.log D.logB ≤ D.logB := by
  have h := Real.add_one_le_exp (Real.log D.logB)
  rw [Real.exp_log D.expLin_logB_pos] at h
  linarith

end Exponents

end New.Data

/-! ## Bounds for the weights κ and κ_j -/

section Weights

open Real Set

namespace New.Data

variable {P : Parameters} (D : Data P) {j : ℕ} (σ : D.Φ)

/-- Linear arithmetic on the exponents of `HasLogBound`, as in `New.Reduction.Data.Magnitudes`. -/
local macro "exp_lin" : tactic => `(tactic|
  (try simp only [max_def]) <;> (try simp) <;> (try split_ifs) <;>
  first
    | linarith only [D.expLin_scale1, D.expLin_scale2, D.expLin_scale3, D.expLin_scale4,
        D.expLin_scale5, D.expLin_constantBound_le_log_logB, D.expLin_log_logB_le_logB,
        D.expLin_log_logB_pos, D.expLin_log_logB_ge, D.expLin_logX_pos, D.expLin_logX1_pos,
        D.expLin_logB_pos, D.expLin_log_logX1_pos,
        (le_constantBound (P := P)).1, (le_constantBound (P := P)).2.1,
        (le_constantBound (P := P)).2.2.1, (le_constantBound (P := P)).2.2.2,
        le_abs_self (chowlaSelbergConst P.d), neg_abs_le (chowlaSelbergConst P.d),
        abs_nonneg (chowlaSelbergConst P.d)]
    | linarith [D.expLin_scale1, D.expLin_scale2, D.expLin_scale3, D.expLin_scale4,
        D.expLin_scale5, D.expLin_constantBound_le_log_logB, D.expLin_log_logB_le_logB,
        D.expLin_log_logB_pos, D.expLin_log_logB_ge, D.expLin_logX_pos, D.expLin_logX1_pos,
        D.expLin_logB_pos, D.expLin_log_logX1_pos,
        (le_constantBound (P := P)).1, (le_constantBound (P := P)).2.1,
        (le_constantBound (P := P)).2.2.1, (le_constantBound (P := P)).2.2.2,
        le_abs_self (chowlaSelbergConst P.d), neg_abs_le (chowlaSelbergConst P.d),
        abs_nonneg (chowlaSelbergConst P.d)])

/-- The weight `κ = D.weight σ` of an infinite place `σ : D.Φ` of the field `E = D.E` satisfies
`a / x₁ ≤ κ ≤ a / x`, where `x ≤ x₁ ≤ b` are the scales of the data and `a = x b`. -/
lemma weight_mem_Icc : (D.weight σ : ℝ) ∈ Icc (D.a / D.x₁) (D.a / D.x) := by
  have h_le : (D.a / D.x₁ : ℝ) ≤ D.a / D.x := (D.le_of_hasLogBound (h_exp := by exp_lin))
  rw [cast_weight]
  split_ifs
  exacts [⟨h_le, le_rfl⟩, ⟨le_rfl, h_le⟩]

/-- The size of the weight: `b / x₁ ≤ κ ≤ b` (upper bound for `u` true, lower for `u` false). -/
instance {u : Bool} : D.HasLogBound u (D.weight σ) (D.logB + if u then 0 else -D.logX₁) :=
  .of_mem_Icc (D.a / D.x₁) (D.a / D.x) (D.weight_mem_Icc σ)
    (by cases u <;> exp_lin)

/-- The weight `κ = D.weight σ` of an infinite place is at most the scale `b`. -/
lemma weight_le_b : (D.weight σ : ℝ) ≤ D.b :=
  (D.weight_mem_Icc σ).2.trans_eq <| by rw [cast_a, mul_div_cancel_left₀ _ (exp_ne_zero D.logX)]

/-- The weight `κ = D.weight σ` satisfies `κ + x⁴² ≤ 2 b`, for the scales `x ≤ b`. -/
lemma weight_add_x_pow_le_two_mul_b : (D.weight σ : ℝ) + D.x ^ 42 ≤ 2 * D.b := by
  have h_pow : D.x ^ 42 ≤ D.b := (D.le_of_hasLogBound (h_exp := by exp_lin))
  linarith [D.weight_le_b σ]

/-- The weight `κ = D.weight σ` is at most `κ_j - Δ / 2`, where
`κ_j = D.liftWeight j σ = κ + (j + 1/2) Δ` and `Δ / 2 = D.halfGap` is half the gap. -/
lemma weight_le_liftWeight_sub (j : ℕ) (σ : D.Φ) :
    (D.weight σ : ℝ) ≤ D.liftWeight j σ - D.halfGap := by
  have h_nonneg : (0 : ℝ) ≤ j * D.gap := by positivity
  rw [liftWeight_eq]
  push_cast
  linarith

/-- For `i ≤ 4 m` the shifted weight `D.shiftedWeight i σ = κ + (i + 1) Δ / 2` lies between `κ` and
`κ + x⁴²`, where `κ = D.weight σ` and `Δ / 2 = D.halfGap` is half the gap. -/
lemma shiftedWeight_mem_Icc {i : ℕ} (hi : i ≤ 4 * D.m) (σ : D.Φ) :
    (D.shiftedWeight i σ : ℝ) ∈ Icc (D.weight σ : ℝ) (D.weight σ + D.x ^ 42) := by
  have h_gap : ((4 * D.m + 1) * D.halfGap : ℝ) ≤ D.x ^ 42 := (D.le_of_hasLogBound (h_exp := by exp_lin))
  have hi_real : (i : ℝ) ≤ 4 * D.m := mod_cast hi
  rw [shiftedWeight]
  push_cast
  exact ⟨le_add_of_nonneg_right (by positivity), by grw [hi_real, h_gap]⟩

/-- For `i ≤ 4 m` one has `log (D.shiftedWeight i σ) ≤ log κ + 1 / x`. -/
lemma log_shiftedWeight_le {i : ℕ} (hi : i ≤ 4 * D.m) (σ : D.Φ) :
    log (D.shiftedWeight i σ) ≤ log (D.weight σ) + D.x⁻¹ := by
  have h_pos : (0 : ℝ) < D.weight σ := HasLogBound.pos D
  have h_pow : D.x ^ 42 ≤ D.weight σ * D.x⁻¹ := (D.le_of_hasLogBound (h_exp := by exp_lin))
  obtain ⟨h_lower, h_upper⟩ := D.shiftedWeight_mem_Icc hi σ
  rw [log_le_iff_le_exp (h_pos.trans_le h_lower), exp_add, exp_log h_pos]
  calc (D.shiftedWeight i σ : ℝ) ≤ D.weight σ + D.x ^ 42 := h_upper
    _ ≤ D.weight σ * (D.x⁻¹ + 1) := by linarith
    _ ≤ D.weight σ * exp D.x⁻¹ := by grw [add_one_le_exp]

/-- For `j ≤ 2 m` the shifted weight `κ_j = D.liftWeight j σ` is at most `κ + x⁴²`, with
`κ = D.weight σ`. -/
lemma liftWeight_le_weight_add {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    (D.liftWeight j σ : ℝ) ≤ D.weight σ + D.x ^ 42 :=
  (D.shiftedWeight_mem_Icc (by omega) σ).2

/-- For `j ≤ 2 m` the shifted weight `κ_j = D.liftWeight j σ` is at most `2 b`. -/
lemma liftWeight_le_two_mul_b {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    (D.liftWeight j σ : ℝ) ≤ 2 * D.b :=
  (D.liftWeight_le_weight_add hj σ).trans (D.weight_add_x_pow_le_two_mul_b σ)

/-- The size of `κ₀ = D.liftWeight 0 σ`: it is at most `2 b`, so at most `exp (2 + log b)`. -/
instance : D.HasLogUpper (D.liftWeight 0 σ) (2 + D.logB) :=
  hasLogUpper_of_le_of_nonneg (D.liftWeight_le_two_mul_b (Nat.zero_le (2 * D.m)) σ)
    (D.liftWeight 0 σ).cast_nonneg

/-- A lower bound `exp l ≤ κ` for the weight `κ = D.weight σ` gives `exp l ≤ κ_j` for the shifted
weight `κ_j = D.liftWeight j σ`, because `κ ≤ κ_j`. -/
instance {l : ℝ} [D.HasLogLower (D.weight σ) l] : D.HasLogLower (D.liftWeight j σ) l :=
  D.hasLogLower_of_le <| (D.weight_le_liftWeight_sub j σ).trans
    (sub_le_self _ D.halfGap.cast_nonneg)

/-- For `j ≤ 2 m` the shifted weight `κ_j = D.liftWeight j σ` has `log κ_j ≤ log κ + 1 / x`, with
`κ = D.weight σ`. -/
lemma log_liftWeight_le {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    log (D.liftWeight j σ) ≤ log (D.weight σ) + D.x⁻¹ :=
  D.log_shiftedWeight_le (by omega) σ

end New.Data

end Weights

namespace New.Data

/-!
## The row parameter, the level N, twists and the characters of the lifts

`New.Data.le_of_hasLogBound` proves an inequality by comparing bounds `New.Data.HasLogBound`, so
sizes are recorded here as instances.
-/

section Level

open NumberField Set Nat WeilData Parameters

variable {P : Parameters} (D : Data P)

/-- Linear arithmetic on the exponents of `HasLogBound`, as in `New.Reduction.Data.Magnitudes`. -/
local macro "exp_lin" : tactic => `(tactic|
  (try simp only [max_def]) <;> (try simp) <;> (try split_ifs) <;>
  first
    | linarith only [D.expLin_scale1, D.expLin_scale2, D.expLin_scale3, D.expLin_scale4,
        D.expLin_scale5, D.expLin_constantBound_le_log_logB, D.expLin_log_logB_le_logB,
        D.expLin_log_logB_pos, D.expLin_log_logB_ge, D.expLin_logX_pos, D.expLin_logX1_pos,
        D.expLin_logB_pos, D.expLin_log_logX1_pos,
        (le_constantBound (P := P)).1, (le_constantBound (P := P)).2.1,
        (le_constantBound (P := P)).2.2.1, (le_constantBound (P := P)).2.2.2,
        le_abs_self (chowlaSelbergConst P.d), neg_abs_le (chowlaSelbergConst P.d),
        abs_nonneg (chowlaSelbergConst P.d)]
    | linarith [D.expLin_scale1, D.expLin_scale2, D.expLin_scale3, D.expLin_scale4,
        D.expLin_scale5, D.expLin_constantBound_le_log_logB, D.expLin_log_logB_le_logB,
        D.expLin_log_logB_pos, D.expLin_log_logB_ge, D.expLin_logX_pos, D.expLin_logX1_pos,
        D.expLin_logB_pos, D.expLin_log_logX1_pos,
        (le_constantBound (P := P)).1, (le_constantBound (P := P)).2.1,
        (le_constantBound (P := P)).2.2.1, (le_constantBound (P := P)).2.2.2,
        le_abs_self (chowlaSelbergConst P.d), neg_abs_le (chowlaSelbergConst P.d),
        abs_nonneg (chowlaSelbergConst P.d)])

/-- The row parameter `(k/2 - 1, k/2 - 2, …; -κ_{1/2}, -κ_{3/2}, …)` at the infinite place `v` of
`E`, the sequence from which the Harish-Chandra parameters at `v` of the unitary groups in the chain
of lifts are read off. Entries are numbered from `0`, with `k - 1` entries before the semicolon.
Here `k = D.k = r + 1 - m` is the rank of the source, for the rank `r = D.r` of the target and the
number `m = D.m` of lifts; `k/2` is integer division; and `κ_s = D.shiftedWeight (2 s) v` is the
shifted weight `κ + (s + 1/2) Δ`. The rank `k` is even (`New.Data.k_even`). -/
def targetParameter (v : D.Φ) (i : ℕ) : ℤ :=
  if i + 1 < D.k then D.k / 2 - 1 - i else -D.shiftedWeight (2 * (i + 1 - D.k) + 1) v

/-- A formula for entry `i` of the row parameter `D.targetParameter v`, the integer sequence
`(k/2 - 1, k/2 - 2, …, 1 - k/2; -κ_{1/2}, -κ_{3/2}, …)` at the infinite place `v` of `E = D.E` from
which the Harish-Chandra parameters in the chain of lifts are read off. The entries with
`i < k - 1` are `k/2 - 1 - i`, and entry `i ≥ k - 1` is `Δ / 2 - κ_j` with `j = i + 2 - k`. Here the
rank `k = D.k` of the source is even (`New.Data.k_even`), so the division `k / 2` is exact;
`Δ / 2 = D.halfGap` is half the gap; and `κ_j = D.liftWeight j v = κ + (j + 1/2) Δ` is the shifted
weight, for the weight `κ` of `v`. -/
lemma targetParameter_eq (v : D.Φ) (i : ℕ) :
    D.targetParameter v i =
      if i + 1 < D.k then (D.k / 2 - 1 - i : ℤ) else D.halfGap - D.liftWeight (i + 2 - D.k) v := by
  rw [targetParameter]
  split_ifs with hi
  · rfl
  · rw [liftWeight, shiftedWeight, shiftedWeight, show i + 2 - D.k = i + 1 - D.k + 1 by omega]
    push_cast
    ring

/-- The size of `Ω = exp (γ - Re L'/L(1, χ_K)) * (2 π / rd_E)`: one has `x⁻¹³ ≤ Ω ≤ 1` (upper bound
for `u` true, lower for `u` false). Here `γ` is Euler's constant, `χ_K` is the quadratic character
of `K = ℚ(√-d)` for the prime `d = P.d`, and `rd_E` is the root discriminant of the field
`E = P.E s` of the data, where `s = D.towerExp` is the exponent with `2 ^ s = m ^ 22`. -/
instance {u : Bool} : D.HasLogBound u (P.bigOmega D.towerExp) (if u then 0 else -13 * D.logX) := by
  -- instance search finds `1 ≤ 2 π ≤ exp 6` and `x ^ 10 ≤ rd_E ≤ x ^ 12`; it remains to
  -- compare exponents, and the constants are small against `log x`
  have h_small : |chowlaSelbergConst P.d| + 6 ≤ D.logX := by
    have h_vac : (0 : ℝ) ≤ P.vacuumBoundConst := P.vacuumBoundConst.cast_nonneg
    have hq0 : (0 : ℝ) ≤ P.q₀ := P.q₀.cast_nonneg
    have hd : (0 : ℝ) ≤ P.d := P.d.cast_nonneg
    have h_sum : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
        |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
      Finset.sum_nonneg fun w _ ↦ abs_nonneg _
    have h_bound : |chowlaSelbergConst P.d| + 6 ≤ P.constantBound := by
      rw [Parameters.constantBound]
      linarith
    linarith [h_bound, D.expLin_scale1, D.expLin_scale2, D.expLin_logX_pos,
      abs_nonneg (chowlaSelbergConst P.d)]
  unfold bigOmega
  exact .of_lower_of_upper (by cases u <;> exp_lin)

/-! ### The size and the residue class of the level `N` -/

/-- The logarithm of `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`, the lower end of the range
for the level. Here `κ̄` is the geometric mean of the weights at the `f = D.f` infinite places of
`E`, the principal level `M = D.M` is the product of the two primes `D.levelPrime 0` and
`D.levelPrime 1`, and `rd_E = D.rootDisc` is the root discriminant of `E`. -/
def logLevelTarget : ℝ :=
  D.m * ((∑ v : D.Φ, Real.log (D.weight v)) / D.f) +
    (D.m - 1) * Real.log (D.M * D.rootDisc / (2 * Real.pi)) - 15 / 2 * D.logB

/-- The number `D.logLevelTarget` is `New.Parameters.logLevelMin` at the values given by the
data. -/
lemma logLevelTarget_eq_logLevelMin :
    D.logLevelTarget = P.logLevelMin D.towerExp D.m D.weight D.M D.logB :=
  rfl

/-- The prime level `N` of the data is chosen with `log N₋ ≤ log N ≤ log N₋ + √(log b)`, where
`log N₋ = D.logLevelTarget` is the logarithm of `κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`. This
lower end satisfies `m log b ≤ log N₋ ≤ 24 m log b`, for the number `m = D.m` of lifts and
`log b = D.logB`. -/
lemma logLevelTarget_mem_Icc : D.logLevelTarget ∈ Icc (D.m * D.logB) (24 * D.m * D.logB) := by
  have h_one_le_weight (τ : D.Φ) : (1 : ℝ) ≤ D.weight τ := (D.le_of_hasLogBound (h_exp := by exp_lin))
  have h_two_le_m : 2 ≤ D.m := by linarith [D.ten_thousand_le_m]
  rw [logLevelTarget_eq_logLevelMin]
  exact P.logLevelMin_mem_Icc h_two_le_m (D.le_of_hasLogBound (h_exp := by exp_lin))
    (fun τ ↦ ⟨h_one_le_weight τ, D.weight_le_b τ⟩) D.M_mem_Icc (D.le_of_hasLogBound (h_exp := by exp_lin))

/-- The level `N` is `≡ 1` modulo `n = D.cyclotomicConductor = q₁ d`. Here `d` is the prime with
`K = ℚ(√-d)` and `q₁` is the order of the root of unity that generates `E` over `K`, so `E` lies in
`ℚ(ζ_n)`. -/
lemma N_modEq_one : D.N ≡ 1 [MOD D.cyclotomicConductor] :=
  D.N_modEq_one_q₂_sq.of_dvd ((q₁_mul_d_dvd_q₂ : D.cyclotomicConductor ∣ P.q₂ D.towerExp).pow
    two_ne_zero)

/-- The level `N` satisfies `log N₋ ≤ log N ≤ log N₋ + √(log b)`, where
`log N₋ = D.logLevelTarget`. -/
lemma log_N_mem_Icc_logLevelTarget :
    Real.log D.N ∈ Icc D.logLevelTarget (D.logLevelTarget + √D.logB) := by
  rw [logLevelTarget_eq_logLevelMin, M]
  exact D.log_N_mem

/-- The level `N` satisfies `m log b ≤ log N ≤ 30 m log b`. -/
lemma log_N_mem_Icc : Real.log D.N ∈ Icc (D.m * D.logB) (30 * D.m * D.logB) := by
  have h_sqrt : √D.logB ≤ 6 * D.m * D.logB := (D.le_of_hasLogBound (h_exp := by exp_lin))
  obtain ⟨h_min_ge, h_min_le⟩ := D.logLevelTarget_mem_Icc
  obtain ⟨h_log_ge, h_log_le⟩ := D.log_N_mem_Icc_logLevelTarget
  constructor <;> linarith

/-- The size of `log N`: `√x log b ≤ log N ≤ e³² √x log b` (upper bound for `u` true, lower for `u`
false), from `m log b ≤ log N ≤ 30 m log b` and `√x ≤ m ≤ 2 √x`. -/
instance {u : Bool} :
    D.HasLogBound u (Real.log D.N) (D.logX / 2 + Real.log D.logB + (if u then 32 else 0)) :=
  .of_mem_Icc (D.m * D.logB) (30 * D.m * D.logB) D.log_N_mem_Icc
    (by cases u <;> exp_lin)

/-- The level `N` is prime. -/
instance : Fact D.N.Prime := ⟨D.N_prime⟩

/-- The level is large: `b¹⁰¹ ≤ N`. -/
instance : D.HasLogLower D.N (101 * D.logB) := by
  have h_log : 101 * D.logB ≤ Real.log D.N := (D.le_of_hasLogBound (h_exp := by exp_lin))
  exact D.hasLogLower_iff.2 ((Real.le_log_iff_exp_le (HasLogBound.pos D)).1 h_log)

/-! ### Tame characters and twists -/

/-- A character of U(1)(𝔸) of weight 0 whose tame part is supported on a finite set Q of places. The
places of Q have norm prime to M N, with M = `D.M` and N the level, and Q is disjoint from its
conjugate. -/
structure TameChar where
  /-- The automorphic character `ϑ` of `U(1)(𝔸)`. -/
  toAutChar : AutChar D.E
  /-- The modulus: a finite set of finite places of `E`. -/
  Q : Finset (New.FinPlace D.E)
  /-- The tame part: one character of the residue field at each finite place. -/
  tamePart : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ
  /-- The character has weight `0` and tame part `tamePart`. -/
  hasWeight : toAutChar.HasWeight 0 tamePart
  /-- The tame part is trivial outside `Q`. -/
  tamePart_eq_one : ∀ w ∉ Q, tamePart w = 1
  /-- `Q` is disjoint from its complex conjugate. -/
  star_notMem : ∀ w ∈ Q, star w ∉ Q
  /-- The places of `Q` have norm prime to `M N`, where `M = D.M` and `N` is the level. -/
  coprime : (D.M * D.N).Coprime (∏ w ∈ Q, w.q)

/-- The product of the norms of the places in the finite set Q of the tame character ϑ. -/
abbrev TameChar.normQ {D : Data P} (ϑ : D.TameChar) : ℕ := ∏ w ∈ ϑ.Q, w.q

/-- A twist: a tame character (`New.Data.TameChar`) whose tame part is non-trivial at every place of
its set Q. -/
structure Twist extends D.TameChar where
  /-- The tame part is non-trivial at every place of `Q`. -/
  tamePart_ne_one : ∀ w ∈ Q, tamePart w ≠ 1

/-- The trivial twist, with empty set Q and trivial tame part. -/
instance : One D.Twist where
  one :=
    { toAutChar := 1
      Q := ∅
      tamePart := 1
      hasWeight := .one
      tamePart_eq_one := by simp
      star_notMem := by simp
      coprime := by simp
      tamePart_ne_one := by simp }

/-- A twist is read as its tame character. -/
instance : Coe D.Twist D.TameChar := ⟨Twist.toTameChar⟩

/-- The trivial character, as a tame character with empty set Q and trivial tame part. -/
abbrev TameChar.one {D : Data P} : D.TameChar := Twist.toTameChar 1

/-! ### The characters of the lifts -/

/-- The character μ_j⁰ = μ♭(υ^{−Δ}χ)^j of U(1)(𝔸). Here μ♭ = `D.chiZero` has weight −κ₀ and trivial
tame part, χ = `D.chiM` has weight 0 and tame part `D.chiMLocal`, υ is the restricted splitting
character `New.WeilData.upsilonU1` and Δ = `D.gap` is the gap. -/
def untwistedLiftChar (j : ℕ) : AutChar D.E := D.chiZero * (upsilonU1 ^ (-D.gap : ℤ) * D.chiM) ^ j

/-- The character μ_j⁰ = `D.untwistedLiftChar j` of U(1)(𝔸), for the field E = `D.E`, has weight
−κ_j and tame part ω^j (`HasWeight`): almost all ω_w^j are trivial, and μ_j⁰(u) = ∏_v
u_v^{−κ_j(v)} · ∏_w ω_w^j(u mod w) whenever u has integral finite part, with v running over the
infinite places `InfinitePlace D.E` and w over the finite places of E. Here
κ_j = `D.liftWeight j` = κ₀ + jΔ for the gap Δ = `D.gap`, and μ_j⁰ = μ♭(υ^{−Δ}χ)^j, where
μ♭ = `D.chiZero` has weight −κ₀ and trivial tame part, υ = `upsilonU1` has weight 1 and trivial tame
part, and χ = `D.chiM` has weight 0 and tame part ω = `D.chiMLocal`, a family of characters ω_w of
the residue fields. -/
lemma untwistedLiftChar_hasWeight (j : ℕ) :
    (D.untwistedLiftChar j).HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight j v)
      (D.chiMLocal ^ (j : ℤ)) := by
  -- weights add and tame parts multiply
  have h_step : (upsilonU1 ^ (-D.gap : ℤ) * D.chiM).HasWeight (fun _ ↦ -D.gap) D.chiMLocal := by
    simpa only [add_zero, one_mul] using (hasWeight_upsilonU1_zpow (-D.gap : ℤ)).mul
      D.chiM_hasWeight
  have h_weight : (fun v : InfinitePlace D.E ↦ (-D.liftWeight j v : ℤ)) =
      (fun v : InfinitePlace D.E ↦ (-D.liftWeight 0 v : ℤ)) + (j : ℤ) • fun _ ↦ (-D.gap : ℤ) :=
    funext fun v ↦ by simp [liftWeight_eq, add_comm, add_left_comm]
  rw [h_weight, untwistedLiftChar, ← zpow_natCast]
  simpa only [one_mul] using D.chiZero_hasWeight.mul (h_step.zpow j)

/-- For a tame character ϑ and a natural number j, the character μ_j⁰ϑ of U(1)(𝔸). -/
def liftChar (ϑ : D.TameChar) (j : ℕ) : AutChar D.E := D.untwistedLiftChar j * ϑ.toAutChar

/-- The family of residue field characters ω_w^j ψ_w, with ω = `D.chiMLocal` and
ψ = `ϑ.tamePart`; it is the tame part of μ_j⁰ϑ. -/
def liftTamePart (ϑ : D.TameChar) (j : ℕ) : (w : New.FinPlace D.E) → MulChar (ResField w) ℂ :=
  D.chiMLocal ^ (j : ℤ) * ϑ.tamePart

/-- For a tame character ϑ, the character μ_j⁰ϑ = `D.liftChar ϑ j` has weight −κ_j, with
κ_j = `D.liftWeight j`, and tame part `D.liftTamePart ϑ j`, the product of `D.chiMLocal ^ j` and
`ϑ.tamePart`. -/
instance hasWeight_liftChar {ϑ : D.TameChar} {j : ℕ} :
    (D.liftChar ϑ j).HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight j v)
      (D.liftTamePart ϑ j) := by
  simpa only [liftChar, liftTamePart, add_zero] using (D.untwistedLiftChar_hasWeight j).mul
    ϑ.hasWeight

/-- The natural numbers j with 1 ≤ j ≤ m, for the number m of the data; they index the lifts. -/
abbrev LiftIndex : Set ℕ := Icc 1 D.m

end Level

/-! ## Powers of tame characters and m-fold twists -/

section MFoldTwists

variable {P : Parameters} (D : Data P)

/-- For a tame character ϑ and a natural number n, the tame character ϑⁿ, with the same set Q and
tame part `ϑ.tamePart ^ n`. -/
def TameChar.pow {D : Data P} (ϑ : D.TameChar) (n : ℕ) : D.TameChar where
  toAutChar := ϑ.toAutChar ^ n
  Q := ϑ.Q
  tamePart := ϑ.tamePart ^ n
  hasWeight := by simpa only [zpow_natCast, smul_zero] using ϑ.hasWeight.zpow n
  tamePart_eq_one w hw := by rw [Pi.pow_apply, ϑ.tamePart_eq_one w hw, one_pow]
  star_notMem := ϑ.star_notMem
  coprime := ϑ.coprime

/-- An m-fold twist: a twist ϑ whose tame part has `tamePart w ^ n ≠ 1` for all w in Q and
1 ≤ n ≤ m. -/
structure MFoldTwist extends D.Twist where
  /-- For `1 ≤ n ≤ m` the `n`-th power of the tame part is non-trivial at every place of `Q`. -/
  pow_ne_one : ∀ n ∈ D.LiftIndex, ∀ w ∈ Q, tamePart w ^ n ≠ 1

/-- For a tame character ϑ and a natural number j, the character μ_j⁰ϑ^j of U(1)(𝔸), used for
lift j of a chain. -/
abbrev chainChar (ϑ : D.TameChar) (j : ℕ) : AutChar D.E := D.liftChar (ϑ.pow j) j

/-- The trivial twist is an m-fold twist, since its set Q is empty. -/
instance : One D.MFoldTwist := ⟨⟨1, fun _ _ w hw ↦ absurd hw (Finset.notMem_empty w)⟩⟩

/-- An m-fold twist is read as its underlying twist. -/
instance : Coe D.MFoldTwist D.Twist := ⟨MFoldTwist.toTwist⟩

/-- For an m-fold twist ϑ and 1 ≤ n ≤ m, the power ϑⁿ as a twist. -/
def MFoldTwist.powTwist {D : Data P} (ϑ : D.MFoldTwist) (n : LiftIndex D) : D.Twist where
  toTameChar := ϑ.pow n
  tamePart_ne_one := ϑ.pow_ne_one n n.property

end MFoldTwists

end New.Data

end

end GrhPort3

-- New.Reduction.Data.Sizes
section GrhPort4

/-!
# Sizes of the data

This file proves size estimates for admissible data `D : Data P`: for the scales, the ranks, the
field and the primes. The table recalls the main sizes, including those proved in the imported
files. Each quantity has bounds `exp l ≤ F` and `|F| ≤ exp l'` that instance search finds and
carries through sums, products and powers; `le_of_hasLogBound` proves `F ≤ G` by comparing the upper
exponent of `F` with the lower exponent of `G`, using the inequalities between the scales.

| quantity | size proved | degree in `x` |
|---|---|---|
| `s`, `l₀` | `s ≤ 32 log x`, `27 s < l₀ ≤ 81 s` | `0` |
| `log x₁`, `log b` | `(log x₁)⁶ ≤ log b`, `(log b)¹⁰⁰ ≤ x` | `≤ 1 / 100` |
| `m` | `[√x, 2 √x]` | `1 / 2` |
| `k`, `r`, `t` | `r` in `[x⁵, 3 x⁵]`, `k ≤ r ≤ 2 k`, `t = 5 r` | `5` |
| `n_m` | `k + m (t + 1)` | `11 / 2` |
| `2 ^ s`, `f`, `q₁` | `x¹¹ ≤ m ^ 22 = 2 ^ s ≤ f ≤ q₁ ≤ x¹²` | `11`; the upper bound is rounded up |
| `rootDisc`, `1 / Ω` | `[x¹⁰, x¹²]`, `[1, x¹³]` | `11`; the bounds are rounded |
| the gap `Δ = D.gap` | `2 r⁸` | `40` |
| `x₁` | `x ^ 10⁶ ≤ x₁` | at least `10⁶` |
| `b`, `a = x b`, the weights `κ` | `x₁ ^ 10⁶ ≤ b`, `a / x₁ ≤ κ ≤ b` | |
| `M = p₀ p₁` | `[b²⁰, b²²]` | |
| `N` | `log N` in `[m log b, 30 m log b]` | |

Notions from other files:
* `Data P`: admissible data over the parameters `P`; among its fields are the logarithms `logX`,
  `logX₁`, `logB` of the scales `x`, `x₁`, `b`, the numbers `m`, `r`, `towerExp` (the `s` of the
  table), the primes `levelPrime 0`, `levelPrime 1` and the level `N`.
* `D.E`: the CM field `K(ζ_{q₁})` over `K = ℚ(√-d)`, with `D.f` infinite places and root
  discriminant `rd_E = D.rootDisc`.
* `P.bigOmega s`: the real number `Ω = exp (γ - Re L'/L(1, χ_K)) · 2π / rd_E`.
-/

namespace New.Data

open Real Set Parameters

variable {P : Parameters} (D : Data P)

/-! ### Scales and the exponent of the tower -/

/-- The scales `x = exp logX` (the length of the prime sum) and `x₁ = exp logX₁` of admissible data
satisfy `x ^ 10⁶ ≤ x₁`. -/
lemma x_pow_le_x₁ : D.x ^ 1000000 ≤ D.x₁ := by
  rw [← exp_nat_mul, exp_le_exp]
  push_cast
  linarith [D.logX_le_logX₁]

/-- The scales `x₁ = exp logX₁` and `b = exp logB` of admissible data satisfy `x₁ ^ 10⁶ ≤ b`. -/
lemma x₁_pow_le_b : D.x₁ ^ 1000000 ≤ D.b := by
  rw [← exp_nat_mul, exp_le_exp]
  push_cast
  linarith [D.logX₁_le_logB]

/-- The scales `x₁` and `b` of admissible data satisfy `(log x₁) ^ 6 ≤ log b`. -/
lemma logX₁_pow_le_logB : D.logX₁ ^ 6 ≤ D.logB := by
  rw [← log_le_log_iff (HasLogBound.pos D) (HasLogBound.pos D), log_pow]
  exact_mod_cast D.log_logX₁_le_log_logB

/-- The scales `x` and `b` of admissible data satisfy `(log b) ^ 100 ≤ x`. -/
lemma logB_pow_le_x : D.logB ^ 100 ≤ D.x := by
  rw [← log_le_iff_le_exp (HasLogBound.pos D), log_pow]
  exact_mod_cast D.mul_log_logB_le_logX

/-- The number `m` of admissible data has the size of `√x`, for the scale `x = exp logX`:
`x ≤ m² ≤ 4 x`. -/
lemma m_sq_mem_Icc : (D.m : ℝ) ^ 2 ∈ Icc D.x (4 * D.x) := by
  have h_sq : exp (D.logX / 2) ^ 2 = D.x := by rw [sq, ← exp_add, add_halves, x]
  obtain ⟨h_lower, h_upper⟩ : exp (D.logX / 2) ≤ D.m ∧ D.m ≤ 2 * exp (D.logX / 2) := D.m_mem
  constructor
  · calc D.x = exp (D.logX / 2) ^ 2 := h_sq.symm
      _ ≤ (D.m : ℝ) ^ 2 := by gcongr
  · calc (D.m : ℝ) ^ 2 ≤ (2 * exp (D.logX / 2)) ^ 2 := by gcongr
      _ = 4 * D.x := by linear_combination 4 * h_sq

/-- The exponent `s = D.towerExp` of the tower of admissible data `D`, for which `2 ^ s = m ^ 22`
with `m = D.m ≥ 2`, is not zero. -/
lemma towerExp_ne_zero : D.towerExp ≠ 0 := by
  obtain ⟨e, -, hs⟩ : ∃ e : ℕ, D.m = 2 ^ (e + 1) ∧ D.towerExp = (e + 1) * 22 :=
    D.exists_m_eq_two_pow
  omega

/-- The scales `x₁` and `b` of admissible data satisfy `x₁ ^ (3 l₀²) ≤ √b`, where `l₀` is the least
power of `3` above `27 s` and `s` is the exponent of the tower. -/
lemma x₁_pow_le_sqrt_b : D.x₁ ^ (3 * l₀ D.towerExp ^ 2) ≤ √D.b := by
  have hl₀_le : (l₀ D.towerExp : ℝ) ≤ 81 * D.towerExp := mod_cast l₀_le_mul D.towerExp_ne_zero
  have h_logX₁_pos : 0 < D.logX₁ := HasLogBound.pos D
  rw [x₁, b, ← exp_nat_mul, ← exp_half, exp_le_exp]
  push_cast
  -- By sizes: `s ≤ 32 log x`, `log x ≤ log x₁`, `(log x₁) ^ 6 ≤ log b`, and `log x₁` is large.
  calc 3 * (l₀ D.towerExp : ℝ) ^ 2 * D.logX₁ ≤ 3 * (81 * D.towerExp) ^ 2 * D.logX₁ := by gcongr
    _ ≤ D.logB / 2 := D.le_of_hasLogBound

/-! ### Ranks and invariants of the field

The numbers `m`, `k` are even and `r`, `t` are odd by the imported lemmas `m_even`, `k_even`,
`r_odd`, `t_odd`; hence every `n_j = k + j (t + 1)` is even (`New.Data.n_even`). -/

/-- The numbers `r ≥ x⁵` and `m ≤ 2 √x` of admissible data satisfy `r ≤ 2 k` for
`k = r + 1 - m`. -/
lemma r_le_two_mul_k : D.r ≤ 2 * D.k := by
  linarith [D.r_add_one, D.hundred_mul_m_le_k]

/-- The rank `m = D.m` and the exponent `s = D.towerExp` of the field `E = P.E s` of the data `D`
satisfy `m ^ 22 = 2 ^ s`. -/
lemma m_pow_eq_two_pow_towerExp : D.m ^ 22 = 2 ^ D.towerExp := by
  obtain ⟨e, hm, hs⟩ : ∃ e : ℕ, D.m = 2 ^ (e + 1) ∧ D.towerExp = (e + 1) * 22 :=
    D.exists_m_eq_two_pow
  rw [hm, hs, pow_mul]

/-- The number `m` of successive theta lifts of admissible data, a power of `2`, satisfies
`m ^ 594 ≤ 2 ^ l₀`. Here `s = D.towerExp` is the exponent with `m ^ 22 = 2 ^ s`, and `l₀ = l₀ s` is
the least power of `3` above `27 s`. -/
lemma m_pow_le_two_pow_l₀ : D.m ^ 594 ≤ 2 ^ l₀ D.towerExp :=
  calc D.m ^ 594 = (D.m ^ 22) ^ 27 := by rw [← pow_mul]
    _ = 2 ^ (27 * D.towerExp) := by rw [m_pow_eq_two_pow_towerExp, ← pow_mul, mul_comm]
    _ ≤ 2 ^ l₀ D.towerExp := Nat.pow_le_pow_right two_pos (mul_lt_l₀ D.towerExp).le

/-- The number `f` of infinite places of the field `E = K(ζ_{q₁})`, `K = ℚ(√-d)`, satisfies
`m ^ 22 ≤ f ≤ q₁`. Here `m` is the number of successive theta lifts, a power of `2` with
`m ^ 22 = 2 ^ s` for `s = D.towerExp`, and `q₁ = 3 l₀ 2 ^ s q₀` is the order of the root of unity,
with `l₀` the least power of `3` above `27 s` and `q₀` the fixed modulus of the parameters. -/
lemma f_mem_Icc : D.f ∈ Icc (D.m ^ 22) D.q₁ := by
  rw [show D.f = towerDeg D.towerExp * P.q₀.totient from P.numInfPlaces_E D.towerExp]
  constructor
  · calc D.m ^ 22 = 2 ^ D.towerExp := D.m_pow_eq_two_pow_towerExp
      _ ≤ towerDeg D.towerExp := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ towerDeg D.towerExp * P.q₀.totient := Nat.le_mul_of_pos_right _ (NeZero.pos _)
  · rw [q₁, Parameters.q₁, mul_comm P.q₀]
    exact Nat.mul_le_mul_left _ (Nat.totient_le _)

/-- The number `f` of infinite places of the field `E` of the data is even. -/
lemma f_even : Even D.f := by
  rw [f, P.numInfPlaces_E, towerDeg]
  simp [Nat.even_pow, D.towerExp_ne_zero]

/-- The order `q₁` of the root of unity that generates `E` over `K` is at most `x¹²`, where `x` is
the scale `D.x` of the data. -/
lemma q₁_le : (D.q₁ : ℝ) ≤ D.x ^ 12 := D.le_of_hasLogBound

/-- The modulus `q₂ s = (q₀ d) ^ (s + 6)` is at most `x ^ (33 q₀ d)`. Here `q₀`, a multiple of
`18480`, and the prime `d` with `K = ℚ(√-d)` are the fixed parameters, `s` is the exponent of the
tower and `x = exp logX` is the length of the prime sum. -/
lemma q₂_le : (P.q₂ D.towerExp : ℝ) ≤ D.x ^ (33 * (P.q₀ * P.d)) := by
  have h_exponent : (D.towerExp + 6 : ℝ) ≤ 33 * D.logX := by
    linarith [D.towerExp_le, D.constantBound_le, D.mul_log_logB_le_logX,
      (le_constantBound (P := P)).1]
  calc (P.q₂ D.towerExp : ℝ) = ((P.q₀ * P.d : ℕ) : ℝ) ^ (D.towerExp + 6) := by rw [q₂, Nat.cast_pow]
    _ ≤ exp (P.q₀ * P.d : ℕ) ^ (D.towerExp + 6) := by
      gcongr
      linarith [add_one_le_exp ((P.q₀ * P.d : ℕ) : ℝ)]
    _ = exp ((D.towerExp + 6) * (P.q₀ * P.d : ℕ)) := by
      rw [← exp_nat_mul, Nat.cast_add, Nat.cast_ofNat]
    _ ≤ exp (33 * D.logX * (P.q₀ * P.d : ℕ)) := by gcongr
    _ = D.x ^ (33 * (P.q₀ * P.d)) := by simp [← exp_nat_mul, mul_right_comm]

/-- The class number `h_E` of the CM field `E` of admissible data satisfies `log h_E ≤ x ^ 30`,
where `x = exp logX` is the length of the prime sum. -/
lemma log_classNumber_le : log (NumberField.classNumber D.E) ≤ D.x ^ 30 := by
  -- `h_E ≤ (2 ^ n |d_E|) ^ (n + 1)` with degree `n = 2 f` and `|d_E| = rd_E ^ (2 f)`.
  have h_discr : ((NumberField.discr D.E).natAbs : ℝ) = (D.rootDisc ^ D.f) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_discr_eq_rootDiscr_pow]
  have h_bound : (NumberField.classNumber D.E : ℝ) ≤
      (2 ^ (2 * D.f) * (D.rootDisc ^ D.f) ^ 2) ^ (2 * D.f + 1) := by
    rw [f, ← finrank_eq_two_mul_card_infinitePlace, ← h_discr]
    exact_mod_cast classNumber_le D.E
  -- The last step compares sizes: `f ≤ x¹²` and `log rd_E ≤ 12 log x`.
  calc _ ≤ log ((2 ^ (2 * D.f) * (D.rootDisc ^ D.f) ^ 2) ^ (2 * D.f + 1)) :=
        log_le_log (mod_cast NumberField.classNumber_pos D.E) h_bound
    _ ≤ D.x ^ 30 := D.le_of_hasLogBound

/-! ### Weights

The bounds `a / x₁ ≤ κ ≤ b` and `κ + x⁴² ≤ 2 b` for the weight `κ = D.weight σ` are the imported
lemmas `weight_mem_Icc`, `weight_le_b` and `weight_add_x_pow_le_two_mul_b`; those for the sequence
`D.shiftedWeight` are `shiftedWeight_mem_Icc` and `log_shiftedWeight_le`. -/

/-- With the scales `x = exp logX`, `x₁ = exp logX₁` and `b = exp logB` of admissible data and the
product `a = x b`, the quotient `a / x₁` satisfies `x ^ 999 ≤ a / x₁ ≤ b / x ^ 999`. -/
lemma a_div_x₁_mem_Icc : (D.a : ℝ) / D.x₁ ∈ Icc (D.x ^ 999) (D.b / D.x ^ 999) := by
  have h_logX_pos : 0 < D.logX := by
    linarith [D.constantBound_le, D.mul_log_logB_le_logX, (le_constantBound (P := P)).1]
  have h_quotient : (D.a : ℝ) / D.x₁ = exp (D.logX + D.logB - D.logX₁) := by
    rw [exp_sub, exp_add, a, Nat.cast_mul, D.exp_logX, D.exp_logB]
  -- The logarithms of the three terms are linear in `log x`, `log x₁` and `log b`.
  rw [h_quotient]
  constructor
  · calc D.x ^ 999 = exp (999 * D.logX) := by simp [← exp_nat_mul]
      _ ≤ exp (D.logX + D.logB - D.logX₁) :=
        exp_le_exp.2 (by linarith [D.logX_le_logX₁, D.logX₁_le_logB])
  · calc exp (D.logX + D.logB - D.logX₁)
        ≤ exp (D.logB - 999 * D.logX) := exp_le_exp.2 (by linarith [D.logX_le_logX₁])
      _ = D.b / D.x ^ 999 := by simp [exp_sub, ← exp_nat_mul]

/-! ### Primes, levels and the number `Ω`

The bound `b²⁰ ≤ M ≤ b²²` is `M_mem_Icc`; the range for the level is `logLevelTarget_mem_Icc`,
`log_N_mem_Icc_logLevelTarget` and `log_N_mem_Icc`. How the three primes split in `E` is in
`New.Parameters.star_mem_iff_notMem`, `New.Parameters.intValuation_eq_of_mul_star` and
`New.Data.q_eq_levelPrime`. -/

/-- Each of the two prime factors `p₀ = D.levelPrime 0`, `p₁ = D.levelPrime 1` of the number
`M = p₀ p₁` of admissible data exceeds `b²` and is smaller than the prime `N` (the level). -/
lemma levelPrime_mem_Ioo (i : Fin 2) : (D.levelPrime i : ℝ) ∈ Ioo (D.b ^ 2) D.N :=
  ⟨D.lt_of_hasLogBound, D.lt_of_hasLogBound⟩

/-- For the exponent `s = D.towerExp` of admissible data, the real number
`Ω = P.bigOmega s = exp (γ - Re L'/L(1, χ_K)) · 2π / rd_E` is at most `1`. Here `γ` is Euler's
constant, `χ_K` the quadratic character of `K = ℚ(√-d)` and `rd_E` the root discriminant of the
field `E = P.E s`, a cyclotomic extension of `K`. -/
lemma bigOmega_le_one : P.bigOmega D.towerExp ≤ 1 := by
  -- Instance search knows the upper bound `|Ω| ≤ exp 0`.
  simpa using le_of_abs_le (D.hasLogUpper_iff.1
    (inferInstance : D.HasLogUpper (P.bigOmega D.towerExp) 0))

/-- For admissible data `D` over the parameters `P`, `20 log b ≤ log (M / Ω) ≤ 23 log b`. -/
lemma log_M_div_bigOmega_mem_Icc :
    log (D.M / P.bigOmega D.towerExp) ∈ Icc (20 * D.logB) (23 * D.logB) := by
  have h_lower : D.b ^ 20 ≤ D.M / P.bigOmega D.towerExp :=
    D.M_mem_Icc.1.trans (le_div_self (by positivity) bigOmega_pos D.bigOmega_le_one)
  -- By sizes: `M ≤ b²²` and `1 / Ω ≤ x¹³`.
  have h_upper : D.M / P.bigOmega D.towerExp ≤ D.b ^ 23 := D.le_of_hasLogBound
  constructor
  · simpa using log_le_log (by positivity) h_lower
  · simpa using log_le_log (HasLogBound.pos D) h_upper

/-- For admissible data `D`, `|log (M rd_E / 2π)| ≤ 23 log b`. Here `b = exp D.logB` is the largest
scale, `M = p₀ p₁` is the product of the two distinct primes `pᵢ = D.levelPrime i`, which lie in
`[b¹⁰, b¹¹]`, and `rd_E = D.rootDisc` is the root discriminant of the CM field `E` of the data. -/
lemma abs_log_M_mul_rootDisc_le : |log (D.M * D.rootDisc / (2 * π))| ≤ 23 * D.logB := by
  -- By sizes: `b²⁰ ≤ M ≤ b²²` and `x¹⁰ ≤ rd_E ≤ x¹²`.
  have h_lower : 1 ≤ D.M * D.rootDisc / (2 * π) := D.le_of_hasLogBound
  have h_upper : D.M * D.rootDisc / (2 * π) ≤ D.b ^ 23 := D.le_of_hasLogBound
  rw [abs_of_nonneg (log_nonneg h_lower)]
  simpa using log_le_log (one_pos.trans_le h_lower) h_upper

end New.Data

end GrhPort4

-- New.UpperBound.Objects.LabelsAndIndexTypes
section GrhPort5

/-!
# Good labels, index types of hermitian spaces, the group 𝖦 and idempotent e₀

This file introduces primitive polynomials and good tuples of labels at one prime. Then, for
admissible data D, it introduces the index types and signs for the bases of the hermitian spaces
X_j, Y_j and W_j.

## Main definitions and results

* `New.IsPrimitivePolynomial`: irreducible labels with a root of order |k|^r − 1. They are stable
  under scaling the roots by an M-th root of unity if M² ∣ |k| − 1
  (`New.IsPrimitivePolynomial.scaleRoots`). The product of their roots has order |k| − 1
  (`New.IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots_and_exists_pow_eq`).
* `New.goodTuples`: tuples of labels, each without roots among the M-th roots of unity of its base
  field, of which at least one is primitive.
* `New.Data.X`, `New.Data.RowIndex`, `New.Data.Y`: the basis indices of X_j (rank `New.Data.n`), of
  Y_0 (rank r, `New.Data.card_rowIndex`) and of Y_j (`New.Data.RowIndex` and j blocks of size
  `New.Data.t`).
* `New.Data.chosenGL`, `New.Data.e₀`: the product of the groups GL_r over the residue fields at the
  chosen places above p₀, p₁, and the good idempotent in its group algebra. The idempotent is the
  sum of the idempotents `New.tupleIdem` over `New.Data.goodTupleFamilies`.
* `New.Data.isCentralProj_e₀`: `e₀` is a central idempotent.
* `New.Data.hyperplaneSum_mul_e₀`: `e₀` kills pure tensors with a factor `New.hyperplaneSum χ l`,
  `l ≠ 0`, `χ ^ q₂ = 1`.

Notions from other files:
* `New.Data`: the data D, with m lifts, block size t and ranks k, n_j = k + j (t + 1) and
  r = k + m − 1; s is its parameter `D.towerExp`, and q₂ = q₂(s) the integer `New.Parameters.q₂`.
* `New.Data.ChosenPlace`: the chosen places above the level prime p_i (i = 0, 1), the finite places
  of E that divide both p_i and the conjugate `D.piM` of an integer of K of norm p₀p₁.
* `New.IsLabel`: a label of degree r is a monic squarefree polynomial c of degree r with c(0) ≠ 0.
* `New.tupleIdem`: the tensor product of the label idempotents e_c of a tuple of polynomials.
* `New.piTensorElem`: the pure tensor ⊗ x_i in ℂ[∏ G_i] of elements x_i of ℂ[G_i].
-/

noncomputable section

/-! ## Primitive polynomials and good tuples at one prime -/

namespace New

open Polynomial Finset Nat

attribute [local instance low] Fintype.ofFinite

variable {k : Type*} [Field k] [Finite k] {c : k[X]} {r : ℕ}

/-- The polynomial `c` is a primitive polynomial: an irreducible label of degree `r` over `k` with a
root of order `|k| ^ r - 1`, that is, a root that generates the units of the field with `|k| ^ r`
elements. -/
def IsPrimitivePolynomial (r : ℕ) (c : k[X]) : Prop :=
  IsLabel r c ∧ Irreducible c ∧
    ∃ ξ : AlgebraicClosure k, c.aeval ξ = 0 ∧ IsPrimitiveRoot ξ (Nat.card k ^ r - 1)

/-- If there is a primitive polynomial of degree `r` over `k`, then `|k| ^ r ≥ 2`. -/
lemma IsPrimitivePolynomial.two_le_card_pow (hc : IsPrimitivePolynomial r c) :
    2 ≤ Nat.card k ^ r := by
  obtain ⟨⟨-, -, h_deg, h_coeff⟩, h_irr, ξ, h_root, -⟩ := hc
  obtain ⟨-, h_two_le⟩ := root_pow_card_pow_pred_eq_one h_irr h_coeff h_root
  rwa [h_deg] at h_two_le

/-- Let `k` be a finite field and `c : k[X]` a primitive polynomial of degree `r`: a monic
irreducible polynomial of degree `r` with `c(0) ≠ 0` that has a root of order `|k| ^ r - 1` in the
algebraic closure of `k`. If `M ^ 2` divides `|k| - 1` and `a` is an `M`-th root of unity of `k`,
then `c.scaleRoots a`, whose roots are those of `c` multiplied by `a`, is again a primitive
polynomial of degree `r`. -/
lemma IsPrimitivePolynomial.scaleRoots {c : k[X]} (a : kˣ) {r M : ℕ} (ha : (a : k) ^ M = 1)
    (hM : M ^ 2 ∣ Nat.card k - 1) (hc : IsPrimitivePolynomial r c) :
    IsPrimitivePolynomial r (c.scaleRoots a) := by
  have h_two_le : 2 ≤ Nat.card k ^ r := hc.two_le_card_pow
  obtain ⟨h_label, h_irr, ξ, h_root, h_prim⟩ := hc
  set b : AlgebraicClosure k := algebraMap k (AlgebraicClosure k) a with hb
  refine ⟨h_label.scaleRoots a, h_irr.map (scaleRootsEquiv a),
    b * ξ, scaleRoots_aeval_eq_zero h_root, ?_⟩
  -- It remains to see that the root `a ξ` has the order `|k| ^ r - 1` of `ξ`.
  rw [h_prim.eq_orderOf, IsPrimitiveRoot.iff_orderOf]
  refine (Commute.all _ ξ).orderOf_mul_eq_right_of_forall_prime_mul_dvd
    (h_prim.isOfFinOrder (Nat.sub_ne_zero_of_lt h_two_le)) fun p _ hp ↦ ?_
  -- A prime `p` dividing `ord a` has `p * ord a ∣ (ord a) ^ 2 ∣ M ^ 2 ∣ |k| - 1 ∣ ord ξ`.
  calc p * orderOf b ∣ orderOf b ^ 2 := by simpa [sq] using mul_dvd_mul_right hp (orderOf b)
    _ ∣ M ^ 2 := pow_dvd_pow_of_dvd (orderOf_dvd_of_pow_eq_one (by simp [hb, ← map_pow, ha])) 2
    _ ∣ Nat.card k - 1 := hM
    _ ∣ Nat.card k ^ r - 1 := Nat.sub_one_dvd_pow_sub_one _ _
    _ = orderOf ξ := h_prim.eq_orderOf

/-- With `q = |k|`, the product of the roots of a primitive polynomial of degree `r` is
`ξ ^ (1 + q + ⋯ + q ^ (r - 1))` for each root `ξ`. -/
lemma IsPrimitivePolynomial.pow_geom_sum_eq_prod_aroots (hc : IsPrimitivePolynomial r c)
    {ξ : AlgebraicClosure k} (hξ : c.aeval ξ = 0) :
    ξ ^ ∑ i ∈ range r, Nat.card k ^ i = (c.aroots (AlgebraicClosure k)).prod := by
  -- The roots of `c` are the conjugates `ξ ^ q ^ i` for `i < r`.
  obtain ⟨⟨-, -, h_deg, -⟩, h_irr, -⟩ := hc
  rw [aroots_eq_frobenius_orbit h_irr hξ, h_deg, ← prod_pow_eq_pow_sum, prod_eq_multiset_prod,
    range_val]

/-- The norm of a generator is a generator: the product of the roots of a primitive polynomial has
order `|k| - 1`. -/
lemma IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots (hc : IsPrimitivePolynomial r c) :
    IsPrimitiveRoot (c.aroots (AlgebraicClosure k)).prod (Nat.card k - 1) := by
  -- With `q = |k|`, the product is `ξ ^ e` for a root `ξ` of order `q ^ r - 1` and the
  -- geometric sum `e`, and `e * (q - 1) = q ^ r - 1`.
  obtain ⟨-, -, ξ, hξ, h_prim⟩ := id hc
  rw [← hc.pow_geom_sum_eq_prod_aroots hξ]
  exact h_prim.pow (Nat.sub_pos_of_lt hc.two_le_card_pow)
    (geom_sum_mul_of_one_le Nat.card_pos r).symm

/-- The product of the roots of a primitive polynomial has order `|k| - 1`, and it is one and the
same power of every root. This power is the norm from the field with `|k| ^ r` elements to `k`; see
`New.IsPrimitivePolynomial.pow_geom_sum_eq_prod_aroots` for the exponent. -/
lemma IsPrimitivePolynomial.isPrimitiveRoot_prod_aroots_and_exists_pow_eq
    (hc : IsPrimitivePolynomial r c) :
    IsPrimitiveRoot (c.aroots (AlgebraicClosure k)).prod (Nat.card k - 1) ∧
    ∃ e : ℕ, ∀ ξ ∈ c.aroots (AlgebraicClosure k), ξ ^ e = (c.aroots (AlgebraicClosure k)).prod :=
  ⟨hc.isPrimitiveRoot_prod_aroots, ∑ i ∈ range r, Nat.card k ^ i,
    fun _ hξ ↦ hc.pow_geom_sum_eq_prod_aroots (mem_aroots.1 hξ).2⟩

/-- The polynomial `c` is an allowed polynomial: a label of degree `r` over `k` that has no root `x`
in `k` with `x ^ M = 1`. -/
def IsAllowedPolynomial (M r : ℕ) (c : k[X]) : Prop :=
  IsLabel r c ∧ ∀ x : k, x ^ M = 1 → ¬c.IsRoot x

omit [Finite k] in
lemma IsAllowedPolynomial.isLabel {M : ℕ} (hc : IsAllowedPolynomial M r c) : IsLabel r c := hc.1

omit [Finite k] in
/-- An allowed polynomial does not vanish at an `M`-th root of unity of `k`. -/
lemma IsAllowedPolynomial.not_isRoot {M : ℕ} (hc : IsAllowedPolynomial M r c) {x : k}
    (hx : x ^ M = 1) :
    ¬c.IsRoot x := hc.2 x hx

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → Type*} [∀ w, Field (k w)]
  [∀ w, Finite (k w)]

open scoped Classical in
/-- The good tuples of labels of degree `r`, one label over each field `k w`: every label is
allowed (no root of it in its base field is an `M`-th root of unity), and at least one is
primitive. -/
noncomputable def goodTuples (M r : ℕ) : Finset (∀ w : ι, (k w)[X]) :=
  {c ∈ Fintype.piFinset fun w ↦ monicsOfDegree (k w) r |
    (∀ w : ι, IsAllowedPolynomial M r (c w)) ∧ ∃ w : ι, IsPrimitivePolynomial r (c w)}

/-- A tuple `(c_w)` of polynomials over finite fields `k w` is good for `M` and `r` exactly when
every `c_w` is allowed and some `c_w` is primitive. -/
lemma mem_goodTuples {M r : ℕ} {c : ∀ w : ι, (k w)[X]} :
    c ∈ goodTuples M r ↔ (∀ w : ι, IsAllowedPolynomial M r (c w)) ∧
      ∃ w : ι, IsPrimitivePolynomial r (c w) := by
  classical
  refine mem_filter.trans <| and_iff_right_of_imp fun ⟨h_allowed, _⟩ ↦
    Fintype.mem_piFinset.2 fun w ↦ ?_
  obtain ⟨h_monic, -, h_deg, -⟩ := (h_allowed w).isLabel
  simp [monicsOfDegree, h_monic, h_deg]

end

end New

/-!
## Basis indices and signs of the hermitian spaces, the group 𝖦 and the idempotent e₀
For admissible data D, the spaces X_j, Y_j and W_j (`New.Data.spaceY`, `New.Data.spaceW`; W_j has
rank r) are hermitian spaces whose bases are indexed by the types defined here.
-/

section IndexTypes

open Fintype

namespace New

variable {S T α : Type}

/-! ### A block followed by j equal blocks -/

/-- The disjoint union of S and j copies of T, the index type of Y_j. -/
@[instance_reducible]
def BlockIndex (S T : Type) : ℕ → Type
  | 0 => S
  | j + 1 => BlockIndex S T j ⊕ T

/-- The inclusion of the first block S into the union of S and j copies of T. -/
def BlockIndex.firstBlock : ∀ j : ℕ, S ↪ BlockIndex S T j
  | 0 => Function.Embedding.refl S
  | j + 1 => (firstBlock j).trans Function.Embedding.inl

/-- If `S` is in bijection with `α`, then `BlockIndex S T j` is in bijection with
`α ⊕ Fin j × T`. -/
lemma BlockIndex.nonempty_equiv_sum {S T α : Type} (ν : S ≃ α) (j : ℕ) :
    Nonempty (BlockIndex S T j ≃ α ⊕ Fin j × T) := by
  induction j with
  | zero => exact ⟨ν.trans (Equiv.sumEmpty α (Fin 0 × T)).symm⟩
  | succ j ih =>
    obtain ⟨e⟩ := ih
    -- The last copy of `T` becomes the block with the number `j`.
    let split_last : (Fin j × T) ⊕ T ≃ Fin (j + 1) × T :=
      calc (Fin j × T) ⊕ T ≃ (Fin j × T) ⊕ (Fin 1 × T) :=
            Equiv.sumCongr (.refl _) (Equiv.uniqueProd T (Fin 1)).symm
        _ ≃ (Fin j ⊕ Fin 1) × T := (Equiv.sumProdDistrib (Fin j) (Fin 1) T).symm
        _ ≃ Fin (j + 1) × T := finSumFinEquiv.prodCongr (.refl T)
    exact ⟨calc BlockIndex S T j ⊕ T ≃ (α ⊕ Fin j × T) ⊕ T := e.sumCongr (.refl T)
      _ ≃ α ⊕ (Fin j × T) ⊕ T := Equiv.sumAssoc α (Fin j × T) T
      _ ≃ α ⊕ Fin (j + 1) × T := Equiv.sumCongr (.refl α) split_last⟩

/-- A bijection from `BlockIndex S T j`, the union of `S` and `j` copies of `T`, to
`α ⊕ Fin j × T`, for a bijection `ν : S ≃ α`. For `j = 0` it is given by `ν`
(`New.BlockIndex.equivSum_zero_apply`); for `j > 0` it is an arbitrary such bijection, chosen from
`New.BlockIndex.nonempty_equiv_sum`, and need not respect the blocks. -/
def BlockIndex.equivSum (ν : S ≃ α) : (j : ℕ) → BlockIndex S T j ≃ α ⊕ Fin j × T
  | 0 => ν.trans (Equiv.sumEmpty α (Fin 0 × T)).symm
  | j + 1 => (nonempty_equiv_sum ν (j + 1)).some

/-- For `j = 0` the bijection `equivSum ν 0` from `BlockIndex S T 0` to `α ⊕ Fin 0 × T` sends `x` to
`Sum.inl (ν x)`, that is, it is `ν` followed by the left inclusion. -/
lemma BlockIndex.equivSum_zero_apply (ν : S ≃ α) (x : S) :
    (equivSum ν 0 : BlockIndex S T 0 ≃ α ⊕ Fin 0 × T) x = Sum.inl (ν x) :=
  rfl

variable [Fintype S] [Fintype T]

/-- The index type `BlockIndex S T j` is finite. -/
instance instFintypeBlockIndex : ∀ j : ℕ, Fintype (BlockIndex S T j)
  | 0 => ‹Fintype S›
  | j + 1 => @instFintypeSum (BlockIndex S T j) T (instFintypeBlockIndex j) ‹Fintype T›

/-- Equality in `BlockIndex S T j` is decidable if it is in `S` and `T`, by recursion on `j`. -/
instance decEqBlockIndex [DecidableEq S] [DecidableEq T] :
    ∀ j : ℕ, DecidableEq (BlockIndex S T j)
  | 0 => ‹DecidableEq S›
  | j + 1 => @instDecidableEqSum (BlockIndex S T j) T (decEqBlockIndex j) ‹DecidableEq T›

/-- The union of `S` and `j` copies of `T` has `|S| + j |T|` elements. -/
@[simp]
lemma BlockIndex.card {S T : Type} [Fintype S] [Fintype T] (j : ℕ) :
    card (BlockIndex S T j) = card S + j * card T := by
  simp [card_congr (equivSum (.refl S) j)]

namespace Data

variable {P : Parameters} (D : Data P) (j : ℕ) (τ : D.Φ) (i : Fin 2)

/-! ### Index types -/

/-- The number ϱ = ⌊m/2⌋ − 1 of hyperbolic planes of Y₀, where m is the number of lifts. -/
def ϱ : ℕ := D.m / 2 - 1

/-- The basis indices of X_j other than the last: a set with n_j − 1 elements. -/
abbrev InitIndex : Type := Fin (D.n j - 1)

/-- The basis index set of X_j: n_j − 1 indices together with one extra point for the last basis
vector. -/
abbrev X : Type := D.InitIndex j ⊕ Unit

/-- The shape of Y₀: ϱ = `New.Data.ϱ` hyperbolic planes, the basis indices of X₀, and the last
of them as distinguished index. -/
abbrev shape : Shape where
  ϱ := D.ϱ
  κ := D.X 0
  k₀ := Sum.inr ()

/-- The basis index set of Y₀: e₁, …, e_ϱ, the indices of X₀, the middle vector z, and e*₁, …,
e*_ϱ. -/
@[reducible]
def RowIndex : Type := D.shape.BesselIndex
  deriving DecidableEq, Fintype

/-- The basis index set of Y_j: `New.Data.RowIndex` followed by j blocks of t indices each. -/
abbrev Y : Type := BlockIndex D.RowIndex (Fin D.t) j

/-- The index set `New.Data.RowIndex` of the basis of the hermitian space Y₀ over E has `r = D.r`
elements. For the admissible data `D`, Y₀ is the first space of the chain of `m = D.m` theta lifts
from U(Y₀) to U(Y_m). -/
lemma card_rowIndex : card D.RowIndex = D.r := by
  -- The basis of Y₀ consists of two times ϱ vectors, the n₀ basis vectors of X₀, and z.
  have h_card : card D.RowIndex = D.ϱ + (D.n 0 - 1 + 1 + 1 + D.ϱ) := by simp
  -- Here ϱ = m/2 - 1 for an even m ≥ 2, and n₀ = k > 0.
  grind [ϱ, n, D.m_even, D.k_pos]

/-- A logarithmic bound on the rank `r` (`New.Data.HasLogBound`: `r ≤ exp l` if `u` is `true`,
`exp l ≤ r` if `u` is `false`) also holds for the number of basis indices of Y₀, which is `r`. -/
instance {u : Bool} {l : ℝ} [D.HasLogBound u D.r l] : D.HasLogBound u (card D.RowIndex) l := by
  rwa [D.card_rowIndex]

/-! ### Parameters and signs -/

/-- A chosen numbering of the basis indices of Y₀: a bijection from `New.Data.RowIndex` to
{0, …, r − 1}. -/
def basisNumber : D.RowIndex ≃ Fin D.r := equivFinOfCardEq D.card_rowIndex

/-- Twice the entry numbered `D.basisNumber i` of the target parameter `New.Data.targetParameter` at
the place τ: the doubled parameter on W_j and on Y₀. The entries of the target parameter at τ are
k/2 − 1, k/2 − 2, … (k − 1 of them), then h₂ − w₁(τ), …, h₂ − w_m(τ), with
w_a = `New.Data.liftWeight` a the weights of the lifts and h₂ = `D.halfGap` half the gap between
consecutive weights. -/
def paramW (i : D.RowIndex) : ℤ := 2 * D.targetParameter τ (D.basisNumber i)

/-- The sign `(-1) ^ (o + a + min (a - o) j)`, with the subtraction truncated at zero
(`New.Data.entrySign_eq_neg_one_pow`). In `New.Data.gridSigns` it is the sign, at the node `(i, j)`
with offset `o`, of the base index with number `n`, where `a = n + 1 - k` (truncated at zero) and
`k` is the rank `D.k`. The first branch, for `j = 0` and positive `o`, agrees with the formula. It
makes the signs for `o + 1` the negatives of those for `o` by definition, as the passage to the
opposite space in `New.Data.gridSpace` requires. -/
def entrySign : (o j a : ℕ) → ℤˣ
  | o + 1, 0, a => -entrySign o 0 a
  | o, j, a => (-1) ^ (o + a + min (a - o) j)

/-- Closed form of `entrySign`, the sign `±1` of a basis vector of the hermitian space at a node
`(i, j)` of a grid or triangle. Here `offset` is the offset of the node, `j` is its second
coordinate, and `excess = n + 1 - k` for the basis vector with number `n` and the rank `k = D.k`.
The sign is `(-1) ^ (offset + excess + min (excess - offset) j)`, with subtraction truncated at
zero. -/
lemma entrySign_eq_neg_one_pow (offset j excess : ℕ) :
    entrySign offset j excess = (-1) ^ (offset + excess + min (excess - offset) j) := by
  cases j with
  | succ j => cases offset <;> rfl
  | zero =>
    induction offset with
    | zero => rfl
    | succ offset ih =>
      calc entrySign (offset + 1) 0 excess = -entrySign offset 0 excess := rfl
        _ = (-1) ^ (offset + 1 + excess + min (excess - (offset + 1)) 0) := by
          simp [ih, add_right_comm offset 1, pow_succ]

/-- The signs ±1 of W_j on the indices i in `New.Data.RowIndex`: −1 when the number
`D.basisNumber i` in {0, …, r − 1} is at least `D.posRank j` = k + j − 1, and +1 otherwise. -/
def signsW (i : D.RowIndex) : ℤˣ := if D.posRank j ≤ D.basisNumber i then (-1 : ℤˣ) else 1

/-- The map sending a pair (i, w), with w a chosen place above the prime p_i = `D.levelPrime i`, to
the underlying finite place w of E. The chosen places above p_i (`New.Data.ChosenPlace`) are the
finite places of E that divide both p_i and `D.piM`, the complex conjugate of the integer
`D.piMBar` of K of norm p₀p₁. -/
def chosenPlace (x : Σ i : Fin 2, D.ChosenPlace i) : New.FinPlace D.E := x.2.val

/-! ### The finite group and the good idempotent -/

/-- The finite group 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w (`New.Data.ChosenPlace`) above the
two level primes p₀ and p₁ (`D.levelPrime`), where 𝔽_w is the residue field at w and the r rows are
indexed by `New.Data.RowIndex`. -/
abbrev chosenGL : Type := ∀ x : (i : Fin 2) × D.ChosenPlace i,
  GL D.RowIndex (ResField (D.chosenPlace x))

/-- There are only finitely many chosen places above the prime p_i = `D.levelPrime i`. -/
instance : Fintype (D.ChosenPlace i) := (D.finite_isChosen.sep _).fintype

open scoped Classical in
/-- The finite set of families (c_w) of polynomials over the residue fields at the chosen places w
above p₀, p₁. For each p_i, the tuple of the c_w with w above p_i lies in `New.goodTuples` for the
integer `New.Parameters.q₂` at s and the rank r. -/
def goodTupleFamilies :
    Finset
      ((x : (i : Fin 2) × D.ChosenPlace i) → Polynomial
        (ResField (D.chosenPlace ⟨x.fst, x.snd⟩))) :=
  (piFinset fun _ ↦ goodTuples (P.q₂ D.towerExp) (card D.RowIndex)).map
    (Equiv.piCurry fun i w ↦ Polynomial (ResField (D.chosenPlace ⟨i, w⟩))).symm.toEmbedding

open scoped Classical in
/-- Let `c = (c_w)` be a family of polynomials over the residue fields at the chosen places `w`, the
finite places of E that divide `D.piM` and one of the two level primes p₀, p₁ of the data `D`. Then
`c` lies in `New.Data.goodTupleFamilies` exactly when, for `i = 0, 1`, the `c_w` with `w` above p_i
form a good tuple (`New.goodTuples`): each is a label of degree `r = card D.RowIndex` with no
`q₂`-th root of unity of the residue field as a root, and at least one is primitive. -/
lemma mem_goodTupleFamilies
    {c : (x : (i : Fin 2) × D.ChosenPlace i) → Polynomial (ResField
      (D.chosenPlace ⟨x.fst, x.snd⟩))} :
    c ∈ D.goodTupleFamilies ↔
      ∀ i : Fin 2, (fun w : D.ChosenPlace i ↦ c ⟨i, w⟩) ∈
        goodTuples (P.q₂ D.towerExp) (card D.RowIndex) := by
  rw [goodTupleFamilies, Finset.mem_map_equiv, mem_piFinset]
  rfl

open scoped Classical in
/-- The element e₀ of ℂ[𝖦]: the sum of the idempotents `New.tupleIdem` over the families in
`New.Data.goodTupleFamilies`. -/
def e₀ :
    MonoidAlgebra ℂ ((i : (i : Fin 2) × D.ChosenPlace i) →
      GL D.RowIndex (ResField (D.chosenPlace ⟨i.fst, i.snd⟩))) :=
  ∑ c ∈ D.goodTupleFamilies, tupleIdem D.RowIndex c

end Data

end New

end IndexTypes

/-! ## Centrality of e₀ and hyperplane sums -/

namespace New.Data

open Finset

variable {P : Parameters} (D : Data P)

open scoped Classical in
/-- The element `D.e₀` of the group algebra ℂ[𝖦], the sum of the idempotents `New.tupleIdem` over
the families in `D.goodTupleFamilies`, is a central idempotent (self-adjoint by
`New.IsCentralProj.self_adjoint`). -/
lemma isCentralProj_e₀ : IsCentralProj D.e₀ := isCentralProj_sum_tupleIdem

open scoped Classical in
/-- The idempotent `e₀` kills a pure tensor that has a hyperplane sum as a factor. Let `x = (x_v)`
be a family of elements of the group algebras ℂ[GL_r(𝔽_v)], where `v` runs over the chosen places
(the finite places of E that divide `D.piM` and one of the two level primes p₀, p₁) and 𝔽_v is the
residue field. Suppose that at one place `v` the member `x_v` is `New.hyperplaneSum χ l`, the sum of
`χ(det h)⁻¹ h` over the invertible `h = 1 + u lᵀ`, where `l ≠ 0` and `χ` is a character of 𝔽_v with
`χ ^ q₂ = 1` for `q₂ = (q₀ d) ^ (s + 6)` (`q₀`, `d` the parameters of `P`, `s = D.towerExp`). Then
`(⊗ x_v) * e₀ = 0`. -/
lemma hyperplaneSum_mul_e₀
    {x : ∀ v : Σ i : Fin 2, D.ChosenPlace i,
      MonoidAlgebra ℂ (GL D.RowIndex (ResField (D.chosenPlace v)))}
    (v : Σ i : Fin 2, D.ChosenPlace i) {χ : MulChar (ResField (D.chosenPlace v)) ℂ}
    {l : D.RowIndex → ResField (D.chosenPlace v)} (hχ : χ ^ P.q₂ D.towerExp = 1) (hl : l ≠ 0)
    (hx : x v = hyperplaneSum χ l) : piTensorElem x * D.e₀ = 0 := by
  obtain ⟨i, w⟩ := v
  rw [e₀, mul_sum]
  refine sum_eq_zero fun c hc ↦ ?_
  rw [tupleIdem]
  refine piTensorElem_mul_eq_zero ⟨i, w⟩ ?_
  -- A good label has no `q₂`-th root of unity of the residue field as a root, and the unit
  -- `charName χ`, the image of `χ` under the isomorphism of characters with units, is such a root.
  obtain ⟨h_allowed, -⟩ := mem_goodTuples.1 (D.mem_goodTupleFamilies.1 hc i)
  rw [hx]
  exact hyperplaneSum_mul_labelIdem ((h_allowed w).not_isRoot (charName_pow_eq_one hχ)) hl
end New.Data

end

end GrhPort5

-- New.UpperBound.Objects.LiftLawsModuloN
section GrhPort6

/-!
# Direct and mirror data modulo `N`, and the operator `Up`

Let `P` contain one place of each conjugate pair above the split prime `N` of the CM field `E`. A
marked lattice at `P` is a lattice `L` with a vector `ε` of `L / N L` that is non-zero at every
place. Everything here is written in a basis of `L` whose last vector lifts `ε`, at all places of
`P` at once:
* the stabiliser of `(L, ε)` is `mirabolic`, and `diagNInv` takes `L` to `L⁺ = L + 𝒪 ε / N`;
* the direct datum `1[S L ⊆ L', S ε = ε']` is `directDatum`; in bases of `L⁺` and `L'⁺` it is
  `lastRowDatum`;
* the mirror datum `1[S L ⊆ L'⁺] ψ_N (u' (S ε))`, where `u'` is the linear form on `L'⁺` with kernel
  `L'` and `u' (ε' / N) = 1`, is `mirrorDatum` in bases of `L` and `L'⁺`;
* the operator `Up`, which replaces `L` by `L⁺` and sums against `ψ_N` over the primitive vectors
  with unit last entry, is `upOperator`.

A `LiftLaw` records how a lift depends on its datum. On ramified vectors the following hold. A
mirror lift, moved by `diagNInv`, is `Up` after a direct lift, and `Up` moves through a direct lift
up to the factor `γ` of its law. A glued double lift is the number of primitive vectors times a
mirror lift after a direct lift; hence, moved by `diagNInv`, it is a scalar times two direct lifts
after `Up`. So a chain of glued double lifts is a scalar times a chain of direct lifts after a power
of `Up`.

Notions from other files:
* `FinPlace E` is the set of finite places of `E`, `star w` the conjugate place, `LocField w` the
  completion `E_w` with valuation `v` (integral means `v x ≤ 1`) and `ResField w` its residue field.
* `LocProd P` is the product of the `E_w` over `w ∈ P`, and `O` is its ring of integers.
* `stdLattice.selfDualAddChar E` is the additive character of the finite adeles `𝔸f E` fixed by the
  Weil data.
* `liftIntegralFn r f` is `S ↦ f (r S)` on integral matrices `S` and zero elsewhere.
* `compUpTo f j` is the composite `f (j - 1) ∘ ⋯ ∘ f 0` of a chain of linear maps.
-/

noncomputable section

namespace New

open Matrix Finset Function MulAction GeneralLinearGroup Exchange SemilocalField Valued WithZero

section

variable {E n n' n'' : Type} [Field E] [CMType E]
  {P S : Finset (FinPlace E)} {N : ℕ} [Fact N.Prime] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] [Fintype n'']

/-- `P` consists of one place of each pair `w, w̄` above `N`; these places are unramified of degree
one. -/
class IsSplitLevel (P : Finset (FinPlace E)) (N : outParam ℕ) : Prop where
  /-- The conjugate of a place in `P` is not in `P`; in particular the places in `P` are split. -/
  star_notMem : ∀ w ∈ P, star w ∉ P
  /-- The residue field at each place in `P` has `N` elements. -/
  q_eq : ∀ w ∈ P, w.q = N
  /-- `N` is a uniformiser at each place in `P`. -/
  protected v_natCast : ∀ w ∈ P, v (N : LocField w) = exp (-1)
  /-- The places above `N` are those in `P` and their conjugates. -/
  natCast_mem_iff (w : FinPlace E) : ↑N ∈ w.1 ↔ w ∈ P ∨ star w ∈ P

/-- The finite adele that is `y w / N` at `w ∈ P`, with `y w` read in `[0, N)`, and `0`
elsewhere. -/
def residueOverN {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)}
    (y : P → ZMod N) : 𝔸f E := adeleOfLocal P fun w : P ↦ (y w).val / N

open scoped Classical in
omit [Fact N.Prime] in
@[simp] lemma residueOverN_apply (y : P → ZMod N) (w : FinPlace E) :
    residueOverN y w = if h : w ∈ P then ((y ⟨w, h⟩).val / N : LocField w) else 0 := rfl

/-- The adele `residueOverN y` is supported on `P`, so the idempotent `idem P` (which is `1` at the
places of `P` and `0` elsewhere) fixes it. -/
lemma idem_mul_residueOverN (y : P → ZMod N) : idem P * residueOverN y = residueOverN y := by
  refine DFunLike.ext _ _ fun w ↦ ?_
  by_cases hw : w ∈ P <;> simp [hw]

variable [WeilData E]

namespace IsSplitLevel

open scoped Classical in
variable (n S) in
/-- The matrix `diag (1, …, 1, N)` at the places of `P` that lie in `S`, and `1` at the others. -/
def diagN [_Λ : IsSplitLevel P N] : GL (n ⊕ Unit) (LocProd P) :=
  diagGL fun i : n ⊕ Unit ↦ if i.isLeft then 1 else
    MulEquiv.piUnits.symm fun w : P ↦ if ↑w ∈ S then .mk0 N NeZero.out else 1

variable [Λ : IsSplitLevel P N] (π : Rep ℂ (GL (n ⊕ Unit) (LocProd P)))
  (π' : Rep ℂ (GL (n' ⊕ Unit) (LocProd P)))

/-- The residue field at a place of `P` is `ℤ / N`. -/
def residueEquiv (w : P) : ResField w.1 ≃+* ZMod N :=
  letI : Fintype (ResField w.1) := Fintype.ofFinite (ResField w.1)
  (ZMod.ringEquivOfPrime (ResField w.1) Fact.out (by simp [← card_ResField, ← Λ.q_eq w])).symm

/-- Reduction modulo `N` of the integers at `P`. -/
def reduction : O (F := LocProd P) →+* (P → ZMod N) :=
  RingHom.pi fun w : P ↦ (Λ.residueEquiv w).toRingHom.comp (residueAt w)

section

omit [WeilData E]

/-- An integer `x` at `P` reduces to `c` modulo `N` exactly if `(x - c) / N` is integral at each
place `w` of `P`, where `c w` is read in `[0, N)`. -/
lemma reduction_eq_iff {x : O (F := LocProd P)} {c : P → ZMod N} :
    Λ.reduction x = c ↔ ∀ w : P, v (((x : LocProd P) w - (c w).val) / N) ≤ 1 := by
  -- At each place, `x - c` has residue `0` exactly if its valuation is below `1`, that is, at most
  -- the valuation of the uniformiser `N`.
  refine funext_iff.trans (forall_congr' fun w ↦ ?_)
  calc Λ.reduction x w = c w
      ↔ Λ.residueEquiv w (residueAt w (x - (c w).val)) = 0 := by
        simp only [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
        rfl
    _ ↔ v ((x : LocProd P) w - (c w).val) < 1 :=
        (residueEquiv w).map_eq_zero_iff.trans (residueAt_eq_zero w)
    _ ↔ v (((x : LocProd P) w - (c w).val) / N) ≤ 1 := by
        simp [Λ.v_natCast, div_le_iff₀, ← lt_mul_exp_iff_le, ← exp_add]

instance : IsLocalHom Λ.reduction := ⟨by simp [reduction, Pi.isUnit_iff]⟩

lemma reduction_surjective : Surjective Λ.reduction := by
  intro y
  have h_int : (fun w : P ↦ ((y w).val : LocField w.1)) ∈ O (F := LocProd P) :=
    mem_O_locProd.2 fun w ↦ (v.mem_integer_iff _).1 (natCast_mem v.integer (y w).val)
  exact ⟨⟨_, h_int⟩, by simp [reduction_eq_iff]⟩

/-- The inclusion of the integral invertible matrices into all invertible matrices at `P`. -/
abbrev inclGL {E : Type} [Field E] [NumberField E] {P : Finset (FinPlace E)} :
    GL n (O (F := LocProd P)) →* GL n (LocProd P) := map (O (F := LocProd P)).subtype

/-- Reduction modulo `N` of integral invertible matrices. -/
abbrev reductionGL : GL n (O (F := LocProd P)) →* GL n (P → ZMod N) := map Λ.reduction

/-- A section of `reductionGL`. -/
abbrev liftGL : GL n (P → ZMod N) → GL n (O (F := LocProd P)) :=
  surjInv (GL_map_surjective Λ.reduction reduction_surjective)

lemma reductionGL_liftGL (k : GL n (P → ZMod N)) : reductionGL (Λ.liftGL k) = k := surjInv_eq _ k

end

/-- The matrix `diag (1, …, 1, N⁻¹)` at all places of `P`. -/
abbrev diagNInv : GL (n ⊕ Unit) (LocProd P) := (Λ.diagN n P)⁻¹

/-- The character `ψ_N (y) = ψ (-y / N)` of the residues at `P`, where `ψ` is the additive character
`stdLattice.selfDualAddChar E` of the finite adeles and `y / N` is the adele `residueOverN y`. -/
def psiN (y : P → ZMod N) : ℂ := stdLattice.selfDualAddChar E (-residueOverN y)

/-- The last basis vector modulo `N`. -/
abbrev lastBasisVector : n ⊕ Unit → P → ZMod N := Pi.single (.inr ()) 1

/-- A vector whose last entry is a unit is both the last column and the last row of an invertible
matrix. -/
lemma exists_GL_last_col_and_row {R : Type*} [CommRing R] :
    ∃ k : (n ⊕ Unit → R) → GL (n ⊕ Unit) R, ∀ y : n ⊕ Unit → R, IsUnit (y (.inr ())) →
      (k y).val.col (.inr ()) = y ∧ (k y).val.row (.inr ()) = y := by
  classical
  -- For `y` with unit last entry `u`, multiply the identity with last column `y` by the identity
  -- with last row `u⁻¹ • y`; the determinants are `u` and `1`.
  have det_unit (y : n ⊕ Unit → R) (h : IsUnit (y (.inr ()))) :
      IsUnit (updateCol 1 (Sum.inr ()) y * updateRow 1 (Sum.inr ()) (h.unit⁻¹.val • y)).det := by
    simp [← cramer_apply, ← cramer_transpose_apply, h]
  refine ⟨fun y ↦ if h : IsUnit (y (.inr ())) then mk'' _ (det_unit y h) else 1, fun y h ↦ ?_⟩
  -- The second factor has the last basis vector as its last column, and the last row of the first
  -- factor is `u` times that vector.
  constructor <;> ext a <;> simp [h, Matrix.mul_apply, ← mul_assoc]

/-- For `y` with unit last entry, an integral invertible matrix whose last column and last row are
both `y` modulo `N`. -/
def lastRowColGL (y : n ⊕ Unit → P → ZMod N) : GL (n ⊕ Unit) (O (F := LocProd P)) :=
  Λ.liftGL (exists_GL_last_col_and_row.choose y)

section

omit [WeilData E]

/-- If the last entry of `y` is a unit, then `y` is both the last column and the last row of
`lastRowColGL y` modulo `N`. -/
lemma lastRowColGL_col_and_row {y : n ⊕ Unit → P → ZMod N} (hy : IsUnit (y (.inr ()))) :
    (reductionGL (Λ.lastRowColGL y)).val.col (.inr ()) = y ∧
      (reductionGL (Λ.lastRowColGL y)).val.row (.inr ()) = y := by
  simpa only [lastRowColGL, reductionGL_liftGL] using exists_GL_last_col_and_row.choose_spec y hy

/-- If the last entry of `y` is a unit, then `lastRowColGL y` takes the last basis vector to `y`
modulo `N`. -/
lemma lastRowColGL_smul_lastBasisVector {y : n ⊕ Unit → P → ZMod N} (hy : IsUnit (y (.inr ()))) :
    reductionGL (Λ.lastRowColGL y) • lastBasisVector = y := by
  simpa [Units.smul_def] using (lastRowColGL_col_and_row hy).left

/-- If the last entry of `y` is a unit, then `lastRowColGL y`, acting on row vectors, takes the last
basis vector to `y` modulo `N`. -/
lemma lastBasisVector_vecMul_lastRowColGL {y : n ⊕ Unit → P → ZMod N} (hy : IsUnit (y (.inr ()))) :
    lastBasisVector ᵥ* (reductionGL (Λ.lastRowColGL y)).val = y := by
  simpa using (lastRowColGL_col_and_row hy).right

open scoped Classical in
/-- The operator `Up = π (D) ∑ y, ψ_N (y_last) π (lastRowColGL y)`, where `D = diagNInv` and `y`
runs over the vectors modulo `N` whose last entry `y_last` is a unit. The matrix `D` replaces the
standard lattice by the lattice enlarged by the last basis vector divided by `N`. -/
def upOperator : Module.End ℂ π :=
  π.ρ diagNInv * ∑ y : n ⊕ Unit → P → ZMod N with IsUnit (y (.inr ())),
    psiN (y (.inr ())) • π.ρ (inclGL (lastRowColGL y))

/-- The integral invertible matrices whose last column is the last basis vector modulo `N`: the
stabiliser of the standard lattice marked with that vector. -/
def mirabolic : Subgroup (GL (n ⊕ Unit) (LocProd P)) :=
  ((stabilizer (GL (n ⊕ Unit) (P → ZMod N)) (lastBasisVector : n ⊕ Unit → P → ZMod N)).comap
    Λ.reductionGL).map inclGL

/-- An integral invertible matrix that fixes the last basis vector modulo `N` lies in `mirabolic`,
and every element of `mirabolic` has this form. -/
lemma mem_mirabolic {g : GL (n ⊕ Unit) (LocProd P)} :
    g ∈ Λ.mirabolic ↔ ∃ k : GL (n ⊕ Unit) (O (F := LocProd P)),
      Λ.reductionGL k • (lastBasisVector : n ⊕ Unit → P → ZMod N) = lastBasisVector ∧
      inclGL k = g :=
  Iff.rfl

/-- A vector is ramified if at each place `w` of `P` it has the form `ψ - x ψ` for an integral unit
scalar `x` that is `1` modulo `N` at the other places. A vector that is fixed by the scalars
congruent to `1` modulo `N` has this form if its mean over the unit scalars at each `w` is zero.
The lift laws use only this form. -/
def ramified : Set π :=
  {φ : π | ∀ w : P, ∃ x : (O (F := LocProd P))ˣ, (∀ w' : P, w' ≠ w → Λ.reduction x w' = 1) ∧
    φ ∈ (1 - π.ρ (inclGL (scalar (n ⊕ Unit) x))).range}

/-- A function of matrices modulo `N`, as a function of integral matrices at `P`, extended by
zero. -/
@[simps! -isSimp] abbrev liftFn :
    (Matrix n' n (P → ZMod N) → ℂ) →ₗ[ℂ] Matrix n' n (LocProd P) → ℂ :=
  liftIntegralFn Λ.reduction

/-- Applying `liftFn` to `T ↦ f (reductionGL b * T * reductionGL a)` gives
`T ↦ liftFn f (inclGL b * T * inclGL a)`, for integral invertible matrices `a`, `b`. -/
lemma liftFn_comp_mul (f : Matrix n' n (P → ZMod N) → ℂ) (a : GL n (O (F := LocProd P)))
    (b : GL n' (O (F := LocProd P))) :
    (Λ.liftFn fun T : Matrix n' n (P → ZMod N) ↦
        f ((reductionGL b).val * T * (reductionGL a).val)) =
      fun T : Matrix n' n (LocProd P) ↦ Λ.liftFn f ((inclGL b).val * T * (inclGL a).val) :=
  funext fun _ ↦ (liftIntegralFn_mul Λ.reduction f a b).symm

/-- At an integral invertible matrix `k`, `liftFn f` (the function `f` of matrices modulo `N`, read
on matrices at `P`) takes the value of `f` at `reductionGL k`, i.e. `k` modulo `N`. -/
lemma liftFn_inclGL (f : Matrix n n (P → ZMod N) → ℂ) (k : GL n (O (F := LocProd P))) :
    Λ.liftFn f (inclGL k).val = f (reductionGL k).val :=
  dite_eq_left fun i j ↦ (k.val i j).property

end

/-- The indicator of the integral matrices whose last row is the last basis vector modulo `N`. -/
def lastRowDatum : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
    if T (.inr ()) = lastBasisVector then 1 else 0

/-- The indicator of the integral matrices whose last column is `y` modulo `N`. -/
def lastColDatum (y : n' → P → ZMod N) : Matrix n' (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.liftFn fun T : Matrix n' (n ⊕ Unit) (P → ZMod N) ↦ if Tᵀ (.inr ()) = y then 1 else 0

/-- On integral matrices, `ψ_N` of the last row paired with `y`. -/
def charDatum (y : n → P → ZMod N) : Matrix (n' ⊕ Unit) n (LocProd P) → ℂ :=
  Λ.liftFn fun T : Matrix (n' ⊕ Unit) n (P → ZMod N) ↦ psiN (T (.inr ()) ⬝ᵥ y)

/-- The direct datum: the indicator of the integral matrices whose last column is the last basis
vector modulo `N`. For marked lattices `(L, ε)`, `(L', ε')` it is `1[S L ⊆ L', S ε = ε']`. -/
abbrev directDatum : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.lastColDatum lastBasisVector

/-- The mirror datum: `ψ_N` of the corner entry modulo `N` on integral matrices, zero elsewhere. For
marked lattices `(L, ε)`, `(L', ε')` it is `1[S L ⊆ L'⁺] ψ_N (u' (S ε))` in bases of `L` and
`L'⁺ = L' + 𝒪 ε' / N`, where `u'` is the last coordinate on `L'⁺` modulo `N`. -/
abbrev mirrorDatum : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ :=
  Λ.charDatum lastBasisVector

/-- The glued datum of a double lift: on pairs of integral matrices, `ψ_N` of the corner entry of
the product `R T`. -/
def gluedDatum (T : Matrix n' (n ⊕ Unit) (LocProd P))
    (R : Matrix (n'' ⊕ Unit) n' (LocProd P)) : ℂ :=
  Λ.liftFn (fun T' : Matrix n' (n ⊕ Unit) (P → ZMod N) ↦ Λ.charDatum (T'ᵀ (.inr ())) R) T

open scoped Classical in
omit [DecidableEq n] in
/-- The glued datum, sorted by the last column `y` of the first matrix modulo `N`: it is the sum of
the indicator `lastColDatum y` at `T` times the character `charDatum y` at `R`. -/
lemma gluedDatum_eq_sum (T : Matrix n' (n ⊕ Unit) (LocProd P))
    (R : Matrix (n'' ⊕ Unit) n' (LocProd P)) :
    Λ.gluedDatum T R = ∑ y : n' → P → ZMod N, Λ.lastColDatum y T * Λ.charDatum y R := by
  simp only [gluedDatum, lastColDatum, liftFn_apply]
  split_ifs <;> (try simp only [ite_mul]) <;> simp [Finset.sum_ite_eq]

open scoped Classical in
/-- The vectors modulo `N` that are non-zero at every place of `P`. -/
abbrev primitiveVectors (n : Type) [Fintype n] [DecidableEq n] : Finset (n → P → ZMod N) :=
  {y : n → P → ZMod N | ∀ w : P, ∃ a : n, IsUnit (y a w)}

/-- The rules for a lift `L Ψ` from `π` to `π'` that is linear in its datum `Ψ`, a function on
matrices at `P`; the constant `γ` is the cost of the change of lattices `diagNInv`. -/
structure LiftLaw (L : (Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π →ₗ[ℂ] π') (γ : ℂ) :
    Prop where
  /-- Integral invertible matrices move between the datum and the two representations with no
  factor. -/
  integral_equivariant (a : GL (n ⊕ Unit) (O (F := LocProd P)))
    (b : GL (n' ⊕ Unit) (O (F := LocProd P)))
    (f : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ℂ) (φ : π) :
    π'.ρ (inclGL b) (L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
      f ((reductionGL b).val * T * (reductionGL a).val)) (π.ρ (inclGL a) φ)) = L (liftFn f) φ
  /-- Passing in the direct datum from bases of the enlarged lattices (`lastRowDatum`) to bases of
  the original lattices (`directDatum`) costs the factor `γ`. -/
  diagNInv_lastRowDatum (φ : π) :
    π'.ρ diagNInv (L lastRowDatum φ) = γ • L directDatum (π.ρ diagNInv φ)

variable {π π'} {φ : π}
  {L : (Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π →ₗ[ℂ] π'} {γ : ℂ}

/-! ## The direct datum in terms of valuations -/

omit [WeilData E] in
/-- An integer at `P` reduces to zero modulo `N` exactly if `N` divides it at every place. -/
lemma reduction_eq_zero_iff {x : O (F := LocProd P)} :
    Λ.reduction x = 0 ↔ ∀ w : P, v ((x : LocProd P) w) ≤ exp (-1) := by
  simp [reduction_eq_iff, Λ.v_natCast, div_le_one₀]

omit [WeilData E] in
/-- An integer `x` at `P` reduces to one modulo `N` exactly if `N` divides `x - 1` at every
place. -/
lemma reduction_eq_one_iff {x : O (F := LocProd P)} :
    Λ.reduction x = 1 ↔ ∀ w : P, v ((x : LocProd P) w - 1) ≤ exp (-1) := by
  simp [reduction_eq_iff, Λ.v_natCast, div_le_one₀, ZMod.val_one]

omit [Fintype n] [WeilData E] in
/-- An integral vector is the last basis vector modulo `N` exactly if, at every place of `P`, `N`
divides its entries other than the last and the last entry minus one. -/
lemma reduction_comp_eq_lastBasisVector_iff {x : n ⊕ Unit → O (F := LocProd P)} :
    (fun j : n ⊕ Unit ↦ Λ.reduction (x j)) = lastBasisVector ↔
      (∀ (j : n) (w : P), v ((x (.inl j) : LocProd P) w) ≤ exp (-1)) ∧
        ∀ w : P, v ((x (.inr ()) : LocProd P) w - 1) ≤ exp (-1) := by
  simp [funext_iff (α := n ⊕ Unit), reduction_eq_zero_iff, reduction_eq_one_iff,
    Unique.forall_iff]

omit [DecidableEq n] [DecidableEq n'] [WeilData E] in
/-- Let `p` be a condition on matrices modulo `N`, and let `Q` be equivalent, when `T` is integral,
to `p` for the reduction of `T`. Then the lift of the indicator of `p` is `1` at `T` if `T` is
integral and `Q` holds, and `0` otherwise. -/
lemma liftFn_indicator_apply {p : Matrix n' n (P → ZMod N) → Prop} [DecidablePred p] {Q : Prop}
    [Decidable Q] (T : Matrix n' n (LocProd P))
    (hQ : ∀ hT : ∀ (i : n') (j : n), T i j ∈ O (F := LocProd P),
      p (of fun (i : n') (j : n) ↦ Λ.reduction ⟨T i j, hT i j⟩) ↔ Q) :
    Λ.liftFn (fun T' : Matrix n' n (P → ZMod N) ↦ if p T' then 1 else 0) T =
      if (∀ (i : n') (j : n) (w : P), v (T i j w) ≤ 1) ∧ Q then 1 else 0 := by
  classical
  simp only [liftFn_apply]
  by_cases h_int : ∀ (i : n') (j : n), T i j ∈ O (F := LocProd P)
  · simp [h_int, hQ h_int, fun i j ↦ mem_O_locProd.1 (h_int i j)]
  · rw [dite_eq_right h_int, ite_eq_right fun h ↦ h_int fun i j ↦ mem_O_locProd.2 (h.1 i j)]

open scoped Classical in
omit [DecidableEq n'] [WeilData E] in
/-- `lastRowDatum` in terms of valuations: it is the indicator of the matrices `T` with integral
entries whose last row is congruent to the last basis vector modulo the uniformiser `N`. -/
lemma lastRowDatum_apply (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Λ.lastRowDatum T =
      if (∀ (i : n' ⊕ Unit) (j : n ⊕ Unit) (w : P), v (T i j w) ≤ 1) ∧
        (∀ (j : n) (w : P), v (T (.inr ()) (.inl j) w) ≤ exp (-1)) ∧
        ∀ w : P, v (T (.inr ()) (.inr ()) w - 1) ≤ exp (-1) then 1 else 0 :=
  liftFn_indicator_apply T fun _ ↦ reduction_comp_eq_lastBasisVector_iff

open scoped Classical in
omit [DecidableEq n] [WeilData E] in
/-- `directDatum` in terms of valuations: it is the indicator of the matrices `T` with integral
entries whose last column is congruent to the last basis vector modulo the uniformiser `N`. -/
lemma directDatum_apply (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Λ.directDatum T =
      if (∀ (i : n' ⊕ Unit) (j : n ⊕ Unit) (w : P), v (T i j w) ≤ 1) ∧
        (∀ (i : n') (w : P), v (T (.inl i) (.inr ()) w) ≤ exp (-1)) ∧
        ∀ w : P, v (T (.inr ()) (.inr ()) w - 1) ≤ exp (-1) then 1 else 0 :=
  liftFn_indicator_apply T fun _ ↦ reduction_comp_eq_lastBasisVector_iff

omit [WeilData E] in
/-- The two descriptions of the direct datum agree. Let `D = diagNInv = diag (1, …, 1, N⁻¹)`. Then
`D⁻¹ T D` is integral with last row the last basis vector modulo `N` (`lastRowDatum`) exactly if
`T` is integral with last column the last basis vector modulo `N` (`directDatum`). -/
lemma lastRowDatum_conj_diagNInv (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    lastRowDatum ((Λ.diagNInv (n := n'))⁻¹.val * T * (Λ.diagNInv (n := n)).val) =
      directDatum T := by
  -- Conjugation multiplies the last row of `T` by `N` and the last column by `N⁻¹`, off the corner.
  set C := (Λ.diagNInv (n := n'))⁻¹.val * T * (Λ.diagNInv (n := n)).val with hC
  have h_block (i : n') (j : n) : C (.inl i) (.inl j) = T (.inl i) (.inl j) := by
    simp [hC, diagNInv, diagN, ← map_inv]
  have h_corner : C (.inr ()) (.inr ()) = T (.inr ()) (.inr ()) := by
    ext w : 1
    simp [hC, diagNInv, diagN, ← map_inv, ← div_eq_mul_inv,
      (NeZero.out : (N : LocField w.1) ≠ 0)]
  have h_row (j : n) (w : P) :
      v (C (.inr ()) (.inl j) w) = v (T (.inr ()) (.inl j) w) * exp (-1) := by
    simp [hC, diagNInv, diagN, ← map_inv, Λ.v_natCast, mul_comm]
  have h_col (i : n') (w : P) :
      v (C (.inl i) (.inr ()) w) ≤ 1 ↔ v (T (.inl i) (.inr ()) w) ≤ exp (-1) := by
    simp [hC, diagNInv, diagN, ← map_inv, Λ.v_natCast, ← div_eq_mul_inv, div_le_one₀]
  have hN : exp (-1 : ℤ) ≤ 1 := exp_le_exp.2 (by norm_num)
  simp only [lastRowDatum_apply, directDatum_apply, Sum.forall, Unique.forall_iff,
    PUnit.default_eq_unit, h_block, h_corner, h_row, h_col, exp_pos, mul_le_iff_le_one_left]
  -- Both sides say: `T` is integral, `N` divides its last column off the corner, and the corner is
  -- `1` modulo `N`. The remaining conditions follow from these because `N` is integral.
  grind [mul_le_one']

/-! ## The stabilisers fix the direct and the mirror datum -/

omit [WeilData E] in
/-- Let `liftFn f` be the extension by zero of `f` from integral matrices modulo `N`. If it is
non-zero at `g` and at `g⁻¹`, then `g` comes from an integral invertible matrix `k` (`inclGL k = g`)
and `f` is non-zero at the reduction of `k`. -/
lemma exists_inclGL_eq {f : Matrix n n (P → ZMod N) → ℂ} {g : GL n (LocProd P)}
    (hg : Λ.liftFn f g ≠ 0) (hg_inv : Λ.liftFn f ↑g⁻¹ ≠ 0) :
    ∃ k : GL n (O (F := LocProd P)), f (reductionGL k).val ≠ 0 ∧ inclGL k = g := by
  have h_int {T : Matrix n n (LocProd P)} (hT : Λ.liftFn f T ≠ 0) : ∀ i j : n, T i j ∈ O := by
    by_contra h
    simp [liftFn_apply, h] at hT
  obtain ⟨k, rfl⟩ : g ∈ intGL n O := mem_intGL.2 ⟨h_int hg, h_int hg_inv⟩
  exact ⟨k, by rwa [liftFn_inclGL] at hg, rfl⟩

omit [WeilData E] in
/-- The direct datum does not vanish on `mirabolic`, the integral invertible matrices whose last
column is the last basis vector modulo `N`. -/
lemma directDatum_ne_zero_of_mem_mirabolic {g : GL (n ⊕ Unit) (LocProd P)} (hg : g ∈ Λ.mirabolic) :
    directDatum g.val ≠ 0 := by
  obtain ⟨k, hk, rfl⟩ := mem_mirabolic.1 hg
  have h_col : (reductionGL k).valᵀ (.inr ()) = lastBasisVector := by
    rwa [Units.smul_def, smul_eq_mulVec, mulVec_single_one] at hk
  rw [directDatum, lastColDatum, liftFn_inclGL, ite_eq_left h_col]
  exact one_ne_zero

omit [WeilData E] in
/-- Let `g` lie in `mirabolic`, that is, `g` is integral invertible with last column the last basis
vector modulo `N`. Then its conjugate `D⁻¹ g D` by `D = diagNInv = diag (1, …, 1, N⁻¹)` is an
integral invertible matrix whose last row is the last basis vector modulo `N`. -/
lemma exists_inclGL_eq_conj_diagNInv {g : GL (n ⊕ Unit) (LocProd P)} (hg : g ∈ Λ.mirabolic) :
    ∃ k : GL (n ⊕ Unit) (O (F := LocProd P)),
      (Λ.reductionGL k).val (.inr ()) = lastBasisVector ∧
      inclGL k = Λ.diagNInv⁻¹ * g * Λ.diagNInv := by
  classical
  have h_conj {a : GL (n ⊕ Unit) (LocProd P)} (ha : a ∈ mirabolic) :
      lastRowDatum (Λ.diagNInv⁻¹ * a * Λ.diagNInv).val ≠ 0 := by
    rw [Units.val_mul, Units.val_mul, lastRowDatum_conj_diagNInv]
    exact directDatum_ne_zero_of_mem_mirabolic ha
  have h_conj_inv : lastRowDatum (Λ.diagNInv⁻¹ * g * Λ.diagNInv)⁻¹.val ≠ 0 := by
    simpa [mul_assoc] using h_conj (inv_mem hg)
  obtain ⟨k, hk_row, hk⟩ := exists_inclGL_eq
    (f := fun T ↦ if T (.inr ()) = lastBasisVector then 1 else 0) (h_conj hg) h_conj_inv
  exact ⟨k, by simpa using hk_row, hk⟩

omit [WeilData E] in
/-- Let `g` and `h` lie in `mirabolic`. Then `directDatum`, the indicator of the integral matrices
whose last column is the last basis vector modulo `N`, is invariant under `T ↦ h⁻¹ T g`. -/
lemma directDatum_mul_mul_of_mem_mirabolic {g : GL (n ⊕ Unit) (LocProd P)}
    {h : GL (n' ⊕ Unit) (LocProd P)}
    (hg : g ∈ Λ.mirabolic) (hh : h ∈ Λ.mirabolic)
    (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Λ.directDatum (h⁻¹.val * T * g.val) = Λ.directDatum T := by
  obtain ⟨a, ha_fix, rfl⟩ := mem_mirabolic.1 hg
  obtain ⟨b, hb_fix, hb⟩ := mem_mirabolic.1 (inv_mem hh)
  -- Write `g = a` and `h⁻¹ = b` with integral `a`, `b`. As these fix the last basis vector,
  -- `b T' a` has it as last column exactly if `T'` does.
  have h_col (T' : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N)) :
      ((Λ.reductionGL b).val * T' * (Λ.reductionGL a).val)ᵀ (.inr ()) = lastBasisVector ↔
        T'ᵀ (.inr ()) = lastBasisVector := by
    have h_last : ((Λ.reductionGL b).val * T' * (Λ.reductionGL a).val)ᵀ (.inr ()) =
        Λ.reductionGL b • (T' *ᵥ Λ.reductionGL a • lastBasisVector) := by
      simp only [Units.smul_def, smul_eq_mulVec, mulVec_mulVec, mulVec_single_one]
      rfl
    rw [h_last, ha_fix, mulVec_single_one]
    exact (MulAction.injective (Λ.reductionGL b)).eq_iff' hb_fix
  -- So the datum of `b T' a` modulo `N` is that of `T'`.
  rw [← hb]
  calc Λ.directDatum ((inclGL b).val * T * (inclGL a).val)
      = Λ.liftFn (fun T' : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
          if ((reductionGL b).val * T' * (reductionGL a).val)ᵀ (.inr ()) = lastBasisVector
          then 1 else 0) T := (congrFun (liftFn_comp_mul _ a b) T).symm
    _ = Λ.directDatum T := by simp only [h_col, directDatum, lastColDatum]

/-- Let `g` and `h` lie in `mirabolic`, that is, they are integral invertible matrices at `P` whose
last column is the last basis vector modulo `N`, and let `D = diagNInv = diag (1, …, 1, N⁻¹)`. Then
`T ↦ mirrorDatum (D⁻¹ T)` is invariant under `T ↦ h⁻¹ T g`. -/
lemma mirrorDatum_mul_mul_of_mem_mirabolic {g : GL (n ⊕ Unit) (LocProd P)}
    {h : GL (n' ⊕ Unit) (LocProd P)}
    (hg : g ∈ Λ.mirabolic) (hh : h ∈ Λ.mirabolic)
    (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (LocProd P)) :
    Λ.mirrorDatum ((Λ.diagNInv (n := n'))⁻¹.val * (h⁻¹.val * T * g.val)) =
      Λ.mirrorDatum ((Λ.diagNInv (n := n'))⁻¹.val * T) := by
  obtain ⟨a, ha_fix, rfl⟩ := mem_mirabolic.1 hg
  -- In a basis of the enlarged target lattice, that is, after conjugation by `diagNInv`, the matrix
  -- `h⁻¹` is integral and fixes the last-coordinate form modulo `N`.
  obtain ⟨b, hb_row, hb⟩ : ∃ b : GL (n' ⊕ Unit) (O (F := LocProd P)),
      (Λ.reductionGL b).val (.inr ()) = lastBasisVector ∧
        inclGL b = Λ.diagNInv⁻¹ * h⁻¹ * Λ.diagNInv :=
    exists_inclGL_eq_conj_diagNInv (inv_mem hh)
  have h_corner (T' : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N)) :
      ((Λ.reductionGL b).val * T' * (Λ.reductionGL a).val) (.inr ()) ⬝ᵥ lastBasisVector =
        T' (.inr ()) ⬝ᵥ lastBasisVector := by
    rw [Units.smul_def, smul_eq_mulVec] at ha_fix
    rw [mul_apply_eq_vecMul, mul_apply_eq_vecMul, ← dotProduct_mulVec, ha_fix, hb_row,
      single_one_vecMul, row_def]
  have h_move : (Λ.diagNInv (n := n'))⁻¹.val * (h⁻¹.val * T * (inclGL a).val) =
      (inclGL b).val * ((Λ.diagNInv (n := n'))⁻¹.val * T) * (inclGL a).val := by
    simp [hb, Matrix.mul_assoc]
  rw [h_move]
  refine (congrFun (liftFn_comp_mul _ a b) _).symm.trans ?_
  simp only [h_corner, mirrorDatum, charDatum]

/-! ## The operator `Up` -/

/-- `Up` preserves the vectors fixed by `mirabolic`, the group of integral invertible matrices at
`P` whose last column is the last basis vector modulo `N`. -/
lemma mirabolic_fix_upOperator
    (hφ : ∀ a : GL (n ⊕ Unit) (LocProd P), a ∈ Λ.mirabolic → π.ρ a φ = φ)
    {g : GL (n ⊕ Unit) (LocProd P)} (hg : g ∈ Λ.mirabolic) :
    π.ρ g (upOperator π φ) = upOperator π φ := by
  classical
  -- `k = diagNInv⁻¹ g diagNInv` is integral, and its last row is the last basis vector modulo `N`.
  obtain ⟨k, h_row, hk⟩ := exists_inclGL_eq_conj_diagNInv hg
  have h_last (y : n ⊕ Unit → P → ZMod N) : (reductionGL k • y) (.inr ()) = y (.inr ()) := by
    change (Λ.reductionGL k).val (.inr ()) ⬝ᵥ y = y (.inr ())
    rw [h_row, single_one_dotProduct]
  -- Both `k * lastRowColGL y` and `lastRowColGL (k y)` have last column `k y` modulo `N`, so they
  -- differ by an element of `mirabolic`.
  have h_term (y : n ⊕ Unit → P → ZMod N) (hy : IsUnit (y (.inr ()))) :
      π.ρ g (π.ρ (diagNInv * inclGL (lastRowColGL y)) φ) =
        π.ρ (diagNInv * inclGL (lastRowColGL (reductionGL k • y))) φ := by
    have h_mem : (diagNInv * inclGL (lastRowColGL (reductionGL k • y)))⁻¹ * g *
        (diagNInv * inclGL (lastRowColGL y)) ∈ Λ.mirabolic := by
      refine mem_mirabolic.2
        ⟨(lastRowColGL (reductionGL k • y))⁻¹ * k * lastRowColGL y, ?_, by simp [hk, mul_assoc]⟩
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff,
        lastRowColGL_smul_lastBasisVector hy,
        lastRowColGL_smul_lastBasisVector (by rwa [h_last])]
    rw [← π.ρ.inv_apply_eq_iff, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
      ← map_mul]
    exact hφ _ h_mem
  -- So `g` permutes the terms of the sum that defines `Up`, by `y ↦ k y`.
  simp only [upOperator, mul_sum, mul_smul_comm, ← map_mul, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul]
  refine sum_equiv (toPerm (reductionGL k)) (by simp [h_last]) fun y hy ↦ ?_
  rw [h_term y (mem_filter.1 hy).2, toPerm_apply, h_last]

/-- An endomorphism of `π` that commutes with the action of all matrices at `P` commutes with `Up`
(`upOperator`). -/
lemma commute_upOperator {T : Module.End ℂ π}
    (hT : ∀ g : GL (n ⊕ Unit) (LocProd P), Commute T (π.ρ g)) : Commute T (upOperator π) :=
  (hT _).mul_right (Commute.sum_right _ _ _ fun _ _ ↦ (hT _).smul_right _)

lemma scalar_commute_upOperator (x : (O (F := LocProd P))ˣ) :
    Commute (π.ρ (inclGL (scalar (n ⊕ Unit) x))) (upOperator π) := by
  simp [upOperator, commute_iff_eq, mul_sum, sum_mul, ← map_mul, map_scalar,
    GeneralLinearGroup.scalar_commute]

omit [WeilData E] in
/-- A linear map `T` from `π` to `π'` that commutes with integral unit scalars sends ramified
vectors to ramified vectors. -/
lemma map_mem_ramified (T : π →ₗ[ℂ] π')
    (hT : ∀ (x : (O (F := LocProd P))ˣ) (ψ : π),
      π'.ρ (inclGL (scalar (n' ⊕ Unit) x)) (T ψ) = T (π.ρ (inclGL (scalar (n ⊕ Unit) x)) ψ))
    (hφ : φ ∈ ramified π) : T φ ∈ ramified π' := by
  intro w
  obtain ⟨x, hx_one, ψ, rfl⟩ := hφ w
  exact ⟨x, hx_one, T ψ, by simp [hT]⟩

/-- `Up` (`upOperator`) commutes with integral unit scalars, so it preserves ramified vectors. -/
lemma upOperator_mem_ramified (hφ : φ ∈ ramified π) : upOperator π φ ∈ ramified π :=
  map_mem_ramified _ (fun x ψ ↦ LinearMap.congr_fun (scalar_commute_upOperator x).eq ψ) hφ

/-- The powers of `Up` (`upOperator`) preserve ramified vectors. -/
lemma upOperator_pow_mem_ramified (hφ : φ ∈ ramified π) (q : ℕ) :
    (upOperator π ^ q) φ ∈ ramified π := by
  induction q with
  | zero => exact hφ
  | succ q ih => simpa [pow_succ'] using upOperator_mem_ramified ih

/-! ## Cutting a datum into pieces, and consequences of the lift law -/

omit [WeilData E] in
/-- Let `L` be linear in its datum. If the datum is `g (r T)` for a function `r` of the matrix `T`
modulo `N` with finitely many values, then the lift is the sum over the values `y` of `g y` times
the lift by the indicator of `r T = y`. -/
lemma liftFn_comp_eq_sum_smul {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ι) (g : ι → ℂ) :
    L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦ g (r T)) φ =
      ∑ y : ι, g y • L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
        if r T = y then 1 else 0) φ := by
  have h_sort : (fun T ↦ g (r T)) = ∑ y : ι, g y • fun T ↦ if r T = y then 1 else 0 := by ext; simp
  simp only [h_sort, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

omit [CMType E] [WeilData E] [IsSplitLevel P N] in
/-- A vector modulo `N` that is non-zero at every place of `P` is the image of the last basis
vector under an invertible matrix modulo `N`. -/
lemma exists_GL_smul_lastBasisVector {y : n ⊕ Unit → P → ZMod N}
    (hy : ∀ w : P, ∃ a : n ⊕ Unit, IsUnit (y a w)) :
    ∃ k : GL (n ⊕ Unit) (P → ZMod N), k • lastBasisVector = y := by
  -- Choose such a matrix at each place and assemble them.
  choose g hg using fun w : P ↦ exists_GL_smul_single (hy w) (Sum.inr ())
  obtain ⟨k, hk⟩ : IsUnit (piRingEquiv.symm fun w : P ↦ (g w).val) :=
    (Pi.isUnit_iff.2 fun w ↦ (g w).isUnit).map piRingEquiv.symm
  refine ⟨k, funext₂ fun a w ↦ ?_⟩
  simpa [Units.smul_def, hk] using congrFun (hg w) a

namespace LiftLaw

section

omit [WeilData E]

/-- Let the lift `L Ψ : π → π'`, linear in its datum `Ψ`, obey the lift law. Then the lift by any
function `f` of matrices modulo `N`, extended by zero off the integral matrices (`liftFn f`),
preserves ramified vectors, because scalars pass through it. -/
lemma mem_ramified (H : LiftLaw π π' L γ) (f : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ℂ)
    (hφ : φ ∈ ramified π) : L (liftFn f) φ ∈ ramified π' := by
  refine map_mem_ramified _ (fun x ψ ↦ ?_) hφ
  rw [← H.integral_equivariant (scalar (n ⊕ Unit) x)⁻¹ (scalar (n' ⊕ Unit) x) f
    (π.ρ (inclGL (scalar (n ⊕ Unit) x)) ψ)]
  simp [← smul_eq_diagonal_mul, smul_eq_mul_diagonal, Matrix.mul_assoc]

/-- Let the lift `L Ψ : π → π'`, linear in its datum `Ψ`, obey the lift law, and let the function
`f` of matrices modulo `N` be invariant under the unit scalars that are `1` away from the place `w`.
Then the lift by `f`, extended by zero off the integral matrices (`liftFn f`), annihilates ramified
vectors: such a vector is `ψ - x ψ` for an integral unit scalar `x` that is `1` modulo `N` away from
`w`. -/
lemma apply_liftFn_eq_zero_of_smul_invariant (H : LiftLaw π π' L γ) (hφ : φ ∈ ramified π) (w : P)
    {f : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ℂ}
    (hf : ∀ c : P → ZMod N, IsUnit c → (∀ w' : P, w' ≠ w → c w' = 1) →
      ∀ T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N), f (c • T) = f T) :
    L (liftFn f) φ = 0 := by
  obtain ⟨x, hx_one, ψ, rfl⟩ := hφ w
  have h_fix : L (liftFn f) (π.ρ (inclGL (scalar (n ⊕ Unit) x)) ψ) = L (liftFn f) ψ := by
    simp [← smul_eq_mul_diagonal, ← H.integral_equivariant (scalar (n ⊕ Unit) x) 1 f ψ,
      hf _ (x.isUnit.map reduction) hx_one]
  simp [h_fix]

/-- Let the lift `L Ψ : π → π'` be linear in its datum `Ψ`, a function on matrices at `P`, and obey
the lift law; in particular integral invertible matrices move freely between the datum and the two
representations. Let `φ` be ramified: at each place `w` of `P` it is `ψ - x ψ` for an integral unit
scalar `x` that is `1` modulo `N` away from `w`. Let `r` map matrices modulo `N` to vectors modulo
`N` and commute with scalars, and let the vector `y` vanish at some place `w`. Then `φ` is
annihilated by the lift whose datum is the indicator of the integral matrices with reduction `T`
satisfying `r T = y`. -/
lemma apply_liftFn_indicator_eq_zero (H : LiftLaw π π' L γ) (hφ : φ ∈ ramified π) {ι : Type}
    [DecidableEq (ι → P → ZMod N)] (r : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) → ι → P → ZMod N)
    (hr : ∀ (c : P → ZMod N) (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N)), r (c • T) = c • r T)
    {y : ι → P → ZMod N} {w : P} (hy : ∀ a : ι, y a w = 0) :
    L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦ if r T = y then 1 else 0) φ =
      0 := by
  refine H.apply_liftFn_eq_zero_of_smul_invariant hφ w fun c hc hc_one T ↦ ?_
  have h_fix : c • y = y := funext₂ fun a w' ↦ by
    by_cases hw : w' = w <;> simp [*]
  have h_iff : c • r T = y ↔ r T = y := by rw [← hc.smul_left_cancel (x := r T), h_fix]
  simp only [hr, h_iff]

/-- Let the lift `L Ψ : π → π'` be linear in its datum `Ψ` and obey the lift law `H`; in particular
integral invertible matrices move freely between the datum and the two representations. Let `k` be
an integral invertible matrix at `P`, and let `lastColDatum y` be the indicator of the integral
matrices with last column `y` modulo `N`. For every vector `φ` of `π`, the action of `inclGL k` on
`π'` takes the lift of `φ` by `lastColDatum y` to the lift of `φ` by
`lastColDatum (reductionGL k • y)`. -/
lemma inclGL_lastColDatum (H : LiftLaw π π' L γ) (k : GL (n' ⊕ Unit) (O (F := LocProd P)))
    (y : n' ⊕ Unit → P → ZMod N) :
    π'.ρ (inclGL k) (L (lastColDatum y) φ) = L (lastColDatum (reductionGL k • y)) φ := by
  -- The last column of `k T` is `k y` exactly if that of `T` is `y`.
  have h_col (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N)) :
      ((reductionGL k).val * T)ᵀ (.inr ()) = reductionGL k • y ↔ Tᵀ (.inr ()) = y := by
    change reductionGL k • Tᵀ (.inr ()) = reductionGL k • y ↔ _
    rw [smul_left_cancel_iff]
  refine .trans ?_ (H.integral_equivariant 1 k _ φ)
  simp only [lastColDatum, map_one, Units.val_one, Matrix.mul_one, h_col, Module.End.one_apply]

end

/-- Let the lift `L Ψ : π → π'` be linear in its datum `Ψ` and obey the lift law `H`; in particular
integral invertible matrices move freely between the datum and the two representations. Let `k` be
an integral invertible matrix at `P`, with reduction `reductionGL k` modulo `N` and image `inclGL k`
among all invertible matrices. Let `charDatum y` be `ψ_N` of the last row paired with `y` modulo `N`
on integral matrices and zero elsewhere. For every vector `φ` of `π`, the lift of `π.ρ (inclGL k) φ`
by `charDatum (reductionGL k • y)` is the lift of `φ` by `charDatum y`. -/
lemma charDatum_inclGL (H : LiftLaw π π' L γ) (k : GL (n ⊕ Unit) (O (F := LocProd P)))
    (y : n ⊕ Unit → P → ZMod N) :
    L (charDatum (reductionGL k • y)) (π.ρ (inclGL k) φ) = L (charDatum y) φ := by
  have h_pair (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N)) :
      (T * (reductionGL k).val) (.inr ()) ⬝ᵥ y = T (.inr ()) ⬝ᵥ reductionGL k • y :=
    (dotProduct_mulVec (T (.inr ())) (reductionGL k).val y).symm
  refine .trans ?_ (H.integral_equivariant k 1 _ φ)
  simp only [charDatum, map_one, Units.val_one, Matrix.one_mul, h_pair, Module.End.one_apply]

open scoped Classical in
/-- Let the lift `L Ψ : π → π'` be linear in its datum `Ψ` and obey the lift law; in particular
integral invertible matrices move freely between the datum and the two representations. Let `φ` be
ramified: at each place `w` of `P` it is `ψ - x ψ` for an integral unit scalar `x` that is `1`
modulo `N` away from `w`. Then the lift of `φ` does not change if `mirrorDatum` is restricted to the
matrices whose corner entry is a unit modulo `N`. -/
lemma mirrorDatum_eq_unitCorner (H : LiftLaw π π' L γ) (hφ : φ ∈ ramified π) :
    L mirrorDatum φ = L (liftFn fun T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N) ↦
      if IsUnit (T (.inr ()) (.inr ())) then psiN (T (.inr ()) (.inr ())) else 0) φ := by
  -- The datum is `ψ_N` of the corner entry `t`; sort both sides by `t`.
  simp only [mirrorDatum, charDatum, dotProduct_single_one]
  rw [liftFn_comp_eq_sum_smul _ psiN,
    liftFn_comp_eq_sum_smul _ fun t ↦ if IsUnit t then psiN t else 0]
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs with ht
  · rfl
  obtain ⟨w, hw⟩ : ∃ w : P, t w = 0 := by simpa [Pi.isUnit_iff] using ht
  suffices h_zero : L (liftFn fun T ↦ if T (.inr ()) (.inr ()) = t then 1 else 0) φ = 0 by
    simp [h_zero]
  simpa [funext_iff (α := Unit)] using H.apply_liftFn_indicator_eq_zero hφ
    (fun T _ ↦ T (.inr ()) (.inr ())) (fun _ _ ↦ rfl) (y := fun _ : Unit ↦ t) fun _ ↦ hw

/-- **Mirror data through direct data, on the target.** Let the lift `L Ψ : π → π'` be linear in its
datum `Ψ` and obey the lift law; in particular integral invertible matrices move freely between the
datum and the two representations. Let `φ` be ramified: at each place `w` of `P` it is `ψ - x ψ` for
an integral unit scalar `x` that is `1` modulo `N` away from `w`. Then the mirror lift of `φ`, moved
by `D = diagNInv = diag (1, …, 1, N⁻¹)`, is `Up` of the direct lift of `φ`. -/
lemma mirror_eq_upOperator_direct (H : LiftLaw π π' L γ) (hφ : φ ∈ ramified π) :
    π'.ρ Λ.diagNInv (L mirrorDatum φ) = upOperator π' (L directDatum φ) := by
  classical
  -- Sort by the last column `y`; its term is the translate of the direct lift by `lastRowColGL y`.
  have h_term (y : n' ⊕ Unit → P → ZMod N) (hy : IsUnit (y (.inr ()))) :
      L (lastColDatum y) φ = π'.ρ (inclGL (lastRowColGL y)) (L directDatum φ) := by
    rw [H.inclGL_lastColDatum, lastRowColGL_smul_lastBasisVector hy]
  have h_sort : L mirrorDatum φ = ∑ y : n' ⊕ Unit → P → ZMod N,
      (if IsUnit (y (.inr ())) then psiN (y (.inr ())) else 0) • L (lastColDatum y) φ :=
    (H.mirrorDatum_eq_unitCorner hφ).trans (liftFn_comp_eq_sum_smul (fun T ↦ Tᵀ (.inr ()))
      fun y ↦ if IsUnit (y (.inr ())) then psiN (y (.inr ())) else 0)
  rw [h_sort, upOperator, Module.End.mul_apply]
  congr 1
  simp only [ite_smul, zero_smul, ← sum_filter, LinearMap.sum_apply, LinearMap.smul_apply]
  exact sum_congr rfl fun y hy ↦ by rw [h_term y (mem_filter.1 hy).2]

/-- **Mirror data through direct data, on the source.** Let `π`, `π'` be representations (action
`ρ`) of `GL (n ⊕ Unit)`, `GL (n' ⊕ Unit)` over `LocProd P`. Let the lift `L Ψ : π → π'` be linear in
its datum `Ψ` and obey the lift law `H : LiftLaw`. Also, `D = diagNInv = diag (1, …, 1, N⁻¹)` moves
from `π'` to `π` at the cost `γ`, turning `lastRowDatum` into `directDatum`. Let `φ` be ramified: at
each place `w` of `P` it is `ψ - x ψ` for an integral unit scalar `x` that is `1` modulo `N` away
from `w`. Then the lift of `φ` by `mirrorDatum`, moved by `D`, is `γ` times the direct lift
`L directDatum` of `Up φ`. -/
lemma mirror_eq_direct_upOperator (H : LiftLaw π π' L γ) (hφ : φ ∈ ramified π) :
    π'.ρ Λ.diagNInv (L mirrorDatum φ) = γ • L directDatum (upOperator π φ) := by
  classical
  -- Sort by the last row `y`; its term is the lift by `lastRowDatum` after `lastRowColGL y`.
  have h_term (y : n ⊕ Unit → P → ZMod N) (hy : IsUnit (y (.inr ()))) :
      L (liftFn fun T ↦ if T (.inr ()) = y then 1 else 0) φ =
        L lastRowDatum (π.ρ (inclGL (lastRowColGL y)) φ) := by
    have h_row (T : Matrix (n' ⊕ Unit) (n ⊕ Unit) (P → ZMod N)) :
        (T * (reductionGL (lastRowColGL y)).val) (.inr ()) = y ↔ T (.inr ()) = lastBasisVector :=
      (vecMul_injective_of_isUnit (reductionGL (lastRowColGL y)).isUnit).eq_iff'
        (lastBasisVector_vecMul_lastRowColGL hy)
    rw [← H.integral_equivariant (lastRowColGL y) 1]
    simp only [lastRowDatum, map_one, Units.val_one, Matrix.one_mul, h_row, Module.End.one_apply]
  have h_sort : L mirrorDatum φ = ∑ y : n ⊕ Unit → P → ZMod N,
      (if IsUnit (y (.inr ())) then psiN (y (.inr ())) else 0) •
        L (liftFn fun T ↦ if T (.inr ()) = y then 1 else 0) φ :=
    (H.mirrorDatum_eq_unitCorner hφ).trans (liftFn_comp_eq_sum_smul (fun T ↦ T (.inr ()))
      fun y ↦ if IsUnit (y (.inr ())) then psiN (y (.inr ())) else 0)
  rw [h_sort, upOperator, Module.End.mul_apply, ← H.diagNInv_lastRowDatum]
  congr 1
  simp only [ite_smul, zero_smul, ← sum_filter, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul]
  exact sum_congr rfl fun y hy ↦ by rw [h_term y (mem_filter.1 hy).2]

/-- Let the lift `L Ψ : π → π'`, linear in its datum `Ψ`, obey the lift law with factor `γ`, and let
`φ` be ramified: at each place `w` of `P` it is `ψ - x ψ` for an integral unit scalar `x` that is
`1` modulo `N` away from `w`. Then `Up` (`upOperator`) moves through the lift by `directDatum`, the
indicator of the integral matrices whose last column is the last basis vector modulo `N`, at the
cost of the factor `γ`. -/
lemma upOperator_direct (H : LiftLaw π π' L γ) (hφ : φ ∈ ramified π) :
    upOperator π' (L directDatum φ) = γ • L directDatum (upOperator π φ) :=
  (H.mirror_eq_upOperator_direct hφ).symm.trans (H.mirror_eq_direct_upOperator hφ)

open scoped Classical in
/-- Let the lifts `L Ψ : π → π'` and `L' Ψ : π' → π''` be linear in their data and obey the lift
law; in particular integral invertible matrices move freely between the datum and the two
representations. Let `φ` be ramified: at each place `w` of `P` it is `ψ - x ψ` for an integral unit
scalar `x` that is `1` modulo `N` away from `w`. Then the sum over `y` of
`L' (charDatum y) (L (lastColDatum y) φ)` equals the number of primitive vectors times
`L' mirrorDatum (L directDatum φ)`. -/
lemma sum_charDatum_lastColDatum (H : LiftLaw π π' L γ) [DecidableEq n'']
    {π'' : Rep ℂ (GL (n'' ⊕ Unit) (LocProd P))}
    {L' : (Matrix (n'' ⊕ Unit) (n' ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π' →ₗ[ℂ] π''} {γ' : ℂ}
    (H' : LiftLaw π' π'' L' γ') (hφ : φ ∈ ramified π) :
    ∑ y : n' ⊕ Unit → P → ZMod N, L' (charDatum y) (L (lastColDatum y) φ) =
      #(primitiveVectors (P := P) (N := N) (n' ⊕ Unit)) • L' mirrorDatum (L directDatum φ) := by
  -- A term whose `y` vanishes at some place is zero.
  have h_support (y : n' ⊕ Unit → P → ZMod N)
      (hy : L' (charDatum y) (L (lastColDatum y) φ) ≠ 0) (w : P) :
      ∃ a : n' ⊕ Unit, IsUnit (y a w) := by
    by_contra! h_nonunit
    refine hy ?_
    rw [lastColDatum, H.apply_liftFn_indicator_eq_zero hφ (fun T ↦ Tᵀ (.inr ())) (fun _ _ ↦ rfl)
      (fun a ↦ by simpa using h_nonunit a), map_zero]
  -- The integral invertible matrices permute the primitive vectors transitively and cancel between
  -- the two lifts.
  have h_term (y : n' ⊕ Unit → P → ZMod N) (hy : y ∈ primitiveVectors (n' ⊕ Unit)) :
      L' (charDatum y) (L (lastColDatum y) φ) = L' mirrorDatum (L directDatum φ) := by
    obtain ⟨k, rfl⟩ := exists_GL_smul_lastBasisVector (mem_filter.1 hy).2
    rw [← reductionGL_liftGL k, ← H.inclGL_lastColDatum, H'.charDatum_inclGL]
  rw [← sum_eq_card_nsmul h_term, sum_filter_of_ne fun y _ ↦ h_support y]

open scoped Classical in
/-- Let the lifts `L Ψ : π → π'` and `L' Ψ : π' → π''` be linear in their data and obey the lift law
with factors `γ`, `γ'`: integral invertible matrices move freely between the datum and the two
representations, and `D = diagNInv = diag (1, …, 1, N⁻¹)` moves from target to source at the cost of
the factor, turning `lastRowDatum` into `directDatum`. Let `φ` be ramified: at each place `w` of `P`
it is `ψ - x ψ` for an integral unit scalar `x` that is `1` modulo `N` away from `w`. Then the
double lift of `φ` by `∑ y, lastColDatum y ⊗ charDatum y`, moved by `D`, is a scalar times the two
direct lifts of `Up φ` (`upOperator`). The scalar is `γ' γ` times the number of primitive
vectors. -/
lemma glued_eq_direct_direct_upOperator (H : LiftLaw π π' L γ) [DecidableEq n'']
    {π'' : Rep ℂ (GL (n'' ⊕ Unit) (LocProd P))}
    {L' : (Matrix (n'' ⊕ Unit) (n' ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π' →ₗ[ℂ] π''} {γ' : ℂ}
    (H' : LiftLaw π' π'' L' γ') (hφ : φ ∈ ramified π) :
    π''.ρ Λ.diagNInv (∑ y : n' ⊕ Unit → P → ZMod N, L' (charDatum y) (L (lastColDatum y) φ)) =
      (#(primitiveVectors (P := P) (N := N) (n' ⊕ Unit)) • (γ' * γ)) •
        L' directDatum (L directDatum (upOperator π φ)) := by
  -- Separate into a mirror lift after a direct lift, replace the mirror lift by a direct lift after
  -- `Up`, and move `Up` through the first lift.
  let c : ℕ := #(primitiveVectors (P := P) (N := N) (n' ⊕ Unit))
  have h_ramified : L directDatum φ ∈ ramified π' := H.mem_ramified _ hφ
  calc π''.ρ Λ.diagNInv (∑ y : n' ⊕ Unit → P → ZMod N, L' (charDatum y) (L (lastColDatum y) φ))
      = c • π''.ρ Λ.diagNInv (L' mirrorDatum (L directDatum φ)) := by
        rw [H.sum_charDatum_lastColDatum H' hφ, map_nsmul]
    _ = c • γ' • L' directDatum (γ • L directDatum (upOperator π φ)) := by
        rw [H'.mirror_eq_direct_upOperator h_ramified, H.upOperator_direct hφ]
    _ = (c • (γ' * γ)) • L' directDatum (L directDatum (upOperator π φ)) := by
        rw [map_smul, smul_smul γ' γ, smul_assoc]

end LiftLaw

end IsSplitLevel

end

/-! ## Chains of lifts -/

namespace IsSplitLevel

variable {E : Type} [Field E] [CMType E] [WeilData E] {P : Finset (FinPlace E)}
  {N : ℕ} [Fact N.Prime] [Λ : IsSplitLevel P N]

-- A chain: `L j` is a lift from `π j` to `π (j + 1)`, with factor `γ j` in its lift law.
variable {X : ℕ → Type} [∀ j : ℕ, Fintype (X j)] [∀ j : ℕ, DecidableEq (X j)]
  (π : ∀ j : ℕ, Rep ℂ (GL (X j ⊕ Unit) (LocProd P)))
  {L : ∀ j : ℕ,
    (Matrix (X (j + 1) ⊕ Unit) (X j ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π j →ₗ[ℂ] π (j + 1)}
  {γ : ℕ → ℂ}

omit [WeilData E] in
/-- If each `L j`, a lift from `π j` to `π (j + 1)` for places `P` above the split prime `N`, obeys
the lift law, then the composite of the first `j` direct lifts preserves ramified vectors. -/
lemma compUpTo_direct_mem_ramified (law : ∀ j : ℕ, LiftLaw (π j) (π (j + 1)) (L j) (γ j))
    {φ : π 0} (hφ : φ ∈ ramified (π 0)) (j : ℕ) :
    compUpTo (fun l : ℕ ↦ L l directDatum) j φ ∈ ramified (π j) := by
  induction j with
  | zero => exact hφ
  | succ j ih => exact (law j).mem_ramified _ ih

/-- Let each lift `L j Ψ : π j → π (j + 1)` obey the lift law with factor `γ j`. On ramified vectors
`Up` (`upOperator`) moves through the composite `L (j - 1) Ψ ∘ ⋯ ∘ L 0 Ψ` of the first `j` lifts by
`Ψ = directDatum` at the cost of `∏ l < j, γ l`. -/
lemma upOperator_compUpTo_direct (law : ∀ j : ℕ, LiftLaw (π j) (π (j + 1)) (L j) (γ j))
    {φ : π 0} (hφ : φ ∈ ramified (π 0)) (j : ℕ) :
    upOperator (π j) (compUpTo (fun l : ℕ ↦ L l directDatum) j φ) =
      (∏ l ∈ range j, γ l) •
        compUpTo (fun l : ℕ ↦ L l directDatum) j (upOperator (π 0) φ) := by
  induction j with
  | zero => simp [compUpTo]
  | succ j ih =>
    simp only [compUpTo, LinearMap.comp_apply]
    rw [(law j).upOperator_direct (compUpTo_direct_mem_ramified π law hφ j), ih, map_smul,
      smul_smul, prod_range_succ_comm]

/-- The `i`-th glued double lift of a chain of lifts `L j` between representations `π j`: it is
`d i` times the sum over the vectors `y` modulo `N` of the lift `L (2 i + 1)` by `charDatum y` after
the lift `L (2 i)` by `lastColDatum y`, moved by `diagNInv`. -/
abbrev gluedLift
    (L : ∀ j : ℕ,
      (Matrix (X (j + 1) ⊕ Unit) (X j ⊕ Unit) (LocProd P) → ℂ) →ₗ[ℂ] π j →ₗ[ℂ] π (j + 1))
    (d : ℕ → ℂ) (i : ℕ) : π (2 * i) →ₗ[ℂ] π (2 * (i + 1)) :=
  open scoped Classical in
  d i • (π (2 * i + 1 + 1)).ρ diagNInv ∘ₗ
    ∑ y : X (2 * i + 1) ⊕ Unit → P → ZMod N,
      L (2 * i + 1) (charDatum y) ∘ₗ L (2 * i) (lastColDatum y)

open scoped Classical in
/-- **All lifts become direct.** Let each lift `L j Ψ : π j → π (j + 1)` be linear in its datum `Ψ`
and obey the lift law with factor `γ j`: integral invertible matrices move freely between the datum
and the two representations, and `D = diagNInv = diag (1, …, 1, N⁻¹)` moves from target to source at
the cost `γ j`, turning `lastRowDatum` into `directDatum`. The glued double lift
`gluedLift π L d i : π (2 i) → π (2 i + 2)` is `d i` times `D` after `∑ y, L (2 i + 1) (charDatum y)
∘ L (2 i) (lastColDatum y)`, and `compUpTo f j` is `f (j - 1) ∘ ⋯ ∘ f 0`. Let `φ` be ramified: at
each place `w` of `P` it is `ψ - x ψ` for an integral unit scalar `x` that is `1` modulo `N` away
from `w`. Then the composite of the first `p` glued double lifts takes `φ` to a scalar times the
composite of `2 p` direct lifts of `Up ^ p φ`. The scalar is the product over `i < p` of `d i`, the
number of primitive vectors in the middle and `∏ l < 2 i + 2, γ l`. -/
lemma compUpTo_gluedLift_eq_smul (law : ∀ j : ℕ, LiftLaw (π j) (π (j + 1)) (L j) (γ j)) {φ : π 0}
    {d : ℕ → ℂ} (hφ : φ ∈ ramified (π 0)) (p : ℕ) :
    compUpTo (M := fun i : ℕ ↦ π (2 * i)) (gluedLift π L d) p φ =
    (∏ i ∈ range p, d i * #(primitiveVectors (P := P) (N := N) (X (2 * i + 1) ⊕ Unit)) •
        ∏ l ∈ range (2 * i + 2), γ l) •
      compUpTo (fun l : ℕ ↦ L l directDatum) (2 * p) ((upOperator (π 0) ^ p) φ) := by
  induction p with
  | zero => simp [compUpTo]
  | succ q ih =>
    let directLifts (j : ℕ) : π j :=
      compUpTo (fun l ↦ L l directDatum) j ((upOperator (π 0) ^ q) φ)
    have h_ramified (j : ℕ) : directLifts j ∈ ramified (π j) :=
      compUpTo_direct_mem_ramified π law (upOperator_pow_mem_ramified hφ q) j
    -- Move the `Up` of the last double lift through the earlier lifts to the source.
    have h_up : upOperator (π (2 * q)) (directLifts (2 * q)) = (∏ l ∈ range (2 * q), γ l) •
        compUpTo (fun l ↦ L l directDatum) (2 * q) ((upOperator (π 0) ^ (q + 1)) φ) := by
      rw [pow_succ', Module.End.mul_apply]
      exact upOperator_compUpTo_direct π law (upOperator_pow_mem_ramified hφ q) (2 * q)
    -- The scalar of the last double lift, with the cost of moving its `Up` to the source.
    have h_scalar : (d q * #(primitiveVectors (P := P) (N := N) (X (2 * q + 1) ⊕ Unit)) •
          (γ (2 * q + 1) * γ (2 * q))) * ∏ l ∈ range (2 * q), γ l =
        d q * #(primitiveVectors (P := P) (N := N) (X (2 * q + 1) ⊕ Unit)) •
          ∏ l ∈ range (2 * q + 2), γ l := by
      simp only [prod_range_succ, nsmul_eq_mul]
      ring
    -- Separate the last double lift into two direct lifts after `Up`.
    have h_pair : gluedLift π L d q (directLifts (2 * q)) =
        (d q * #(primitiveVectors (P := P) (N := N) (X (2 * q + 1) ⊕ Unit)) •
          ∏ l ∈ range (2 * q + 2), γ l) •
          compUpTo (fun l ↦ L l directDatum) (2 * (q + 1)) ((upOperator (π 0) ^ (q + 1)) φ) := by
      simp only [gluedLift, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply]
      rw [(law (2 * q)).glued_eq_direct_direct_upOperator (law (2 * q + 1))
        (h_ramified (2 * q)), smul_smul (d q), h_up, map_smul, map_smul, smul_smul, h_scalar]
      -- The composite of `2 (q + 1)` lifts is by definition two lifts after the first `2 q`.
      rfl
    rw [compUpTo, LinearMap.comp_apply, ih, map_smul, prod_range_succ, mul_smul, h_pair]

end IsSplitLevel

end New

end

end GrhPort6

-- New.UpperBound.Objects.LiftChains
section GrhPort7

/-!
# Chains of theta lifts, jointly invariant combinations, and free levels

This file treats chains of theta lifts and their jointly invariant combinations for a general
tower of finite adelic unitary groups joined by theta kernels. It shows that, in bounded rank, the
levels that reduce to `1` at the chosen places are free, that is, that they have trivial
stabilisers `New.classAut`. The chosen places of `E = D.E` are the prime divisors of
`New.Data.piM`; `D.f` is the number of infinite places of `E`. For every integral level in bounded
rank, the orders of the stabilisers divide `New.Data.chosenGroupOrder`.

## Main definitions and results

* `New.chain`: the composite of the first `j` lifts. It is equivariant (`New.chain_equivariant`),
  and its values are linear in the pure tensor of the data
  (`New.exists_linearMap_chain_eq_apply_pure`).
* `New.IsJointlyInvariant.sum_chain_mem_nsmul`: at free levels, a jointly invariant combination of
  chains is a sum with one term for each tuple of double cosets, with no denominators.
* `New.Data.principalLevel_le_chosenLevel`, `New.Data.classAut_eq_bot_of_le_chosenLevel`: in bounded
  rank, levels that reduce to `1` at the chosen places are free.
* `New.Data.card_classAut_dvd_chosenGroupOrder`: in rank at most `2 * D.n D.m` and for every
  integral level the stabilisers have order dividing `chosenGroupOrder`.

Notions from other files:
* `New.TensorChain`: The complex tensor product S_{j−1} ⊗ ⋯ ⊗ S_0, equal to ℂ for j = 0.
* `New.classAut`: `classAut Γ K g` is Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK; here
  Γ = `stdRatPoints` is the rational unitary group of the standard definite space `New.stdSpace`,
  inside the finite adelic group.
* `New.Data.n`: The rank 𝗇_j = k + j(t + 1) of X_j.
-/

noncomputable section

/-!
## Chains of theta lifts and jointly invariant combinations

A tower of finite adelic unitary groups `Gf E (n j)` is joined by theta kernels `k j`
(`New.Kernel`). Each kernel lifts forms on `Gf E (n j)` to forms on `Gf E (n (j + 1))`
(`New.Kernel.lift`). The forms of stage `j` take values in the Weyl module
`WeylIndex (n j) κ → ℂ` of weight `(κ, e j)`. The kernel `k j` has a space of data `S j`, an action
`ω` of the pair of groups on `S j`, and a map `jetMap` that sends a datum to a linear map from the
Weyl module of stage `j` to that of stage `j + 1`.

For a set `A`, `n • A` is the set of sums of `n` elements of `A`.
-/

namespace New

open Finset Pointwise TensorProduct TensorChain Kernel

variable {E : Type} {M : Type*} [Field E] [CMType E] [AddCommGroup M] [Module ℚ M]
  [Module ℂ M] {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)] {κ : NumberField.InfinitePlace E → ℕ → ℕ}
  {e : ℕ → NumberField.InfinitePlace E → ℤ} {K : (j : ℕ) → Subgroup (Gf E (n j))}
  (k : ∀ j : ℕ, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j)) [∀ j, IsLevel (K j)]

/-- The chain of j theta lifts with data Φ_0, …, Φ_{j−1}. It is the composite linear map from
algebraic forms of stage 0 to algebraic forms of stage j. The forms `AlgForm (n j) κ (e j)` of
stage j are the smooth functions on `Gf E (n j)` that transform under the rational points by the
weight with `κ τ h` columns of height `h` and the power `e j τ` of the determinant at `τ`. -/
def chain (Φ : (j : ℕ) → S j) : ∀ j : ℕ, AlgForm (n 0) κ (e 0) →ₗ[ℂ] AlgForm (n j) κ (e j) :=
  compUpTo fun j ↦ (k j).lift (Φ j)

/-- Equivariance of the chain of lifts. For each `j`, `k j` is a theta kernel with data `S j` from
algebraic forms on `Gf E (n j)` of weight `(κ, e j)` to forms on `Gf E (n (j + 1))` of weight
`(κ, e (j + 1))`. Its lift `(k j).lift` sends a datum and a form to the lifted form. Its action
`(k j).ω` is an action of `Gf E (n j) × Gf E (n (j + 1))` on `S j`. The chain `lift` applies the
first `m` lifts in turn to a form `φ`, using the factors of a tensor `t` of data. Let `a j` lie in
`Gf E (n j)` for every `j`, and move each factor `j` of `t` by `(k j).ω (a j, a (j + 1))`. The chain
with the moved data, applied to the right translate of `φ` by `a 0`, is the right translate by `a m`
of the chain with the data `t` applied to `φ`. -/
theorem TensorChain.lift_kernelLift_map_omega [WeilData E] (a : ∀ j : ℕ, Gf E (n j))
    (φ : AlgForm (n 0) κ (e 0)) (m : ℕ) (t : TensorChain S m) :
    lift (fun i : ℕ ↦ (k i).lift) (algFormRep κ (e 0) (a 0) φ) m
        (map (fun i : ℕ ↦ (k i).ω (a i, a (i + 1))) m t) =
      algFormRep κ (e m) (a m) (lift (fun i : ℕ ↦ (k i).lift) φ m t) := by
  induction m with
  | zero =>
    -- A tensor of length `0` is a scalar `c`, and both sides are `c` times the translate of `φ`.
    change ((show ℂ from t) * 1) • algFormRep κ (e 0) (a 0) φ =
      algFormRep κ (e 0) (a 0) ((show ℂ from t) • φ)
    rw [mul_one, map_smul]
  | succ m ih =>
    -- Both sides are linear in `t`; on `s ⊗ r` use the equivariance of the last lift.
    have h_tmul (s : S m) (r : TensorChain S m) :
        (k m).lift ((k m).ω (a m, a (m + 1)) s)
            (lift (fun i : ℕ ↦ (k i).lift) (algFormRep κ (e 0) (a 0) φ) m
              (map (fun i : ℕ ↦ (k i).ω (a i, a (i + 1))) m r)) =
          algFormRep κ (e (m + 1)) (a (m + 1))
            ((k m).lift s (lift (fun i : ℕ ↦ (k i).lift) φ m r)) := by
      rw [ih r, lift_equivariant]
    have h_maps : lift (fun i : ℕ ↦ (k i).lift) (algFormRep κ (e 0) (a 0) φ) (m + 1) ∘ₗ
          map (fun i : ℕ ↦ (k i).ω (a i, a (i + 1))) (m + 1) =
        algFormRep κ (e (m + 1)) (a (m + 1)) ∘ₗ lift (fun i : ℕ ↦ (k i).lift) φ (m + 1) :=
      TensorProduct.ext' (M := S m) (N := TensorChain S m) h_tmul
    exact LinearMap.congr_fun h_maps t

/-- Moving an element to the source of a chain of lifts. Let `z i` lie in the group of stage `i`,
with `ω(z i, z (i + 1)) = 1` for every lift, let `t` be any tensor of the data of the first `m`
lifts, and let `j < m`. If `ω(1, z (j + 1))`, acting alone on the factor of the lift from stage
`j` to stage `j + 1`, fixes `t`, then the chain with data `t` has the same value at `φ` and at
the right translate of `φ` by `z 0`. -/
theorem TensorChain.lift_algFormRep_of_map_eq [WeilData E] {z : ∀ i : ℕ, Gf E (n i)}
    (hz : ∀ i : ℕ, (k i).ω (z i, z (i + 1)) = 1) {m j : ℕ} (hj : j < m) {t : TensorChain S m}
    (h_fix : map (fun i : ℕ ↦ if i = j then (k i).ω (1, z (i + 1)) else 1) m t = t)
    (φ : AlgForm (n 0) κ (e 0)) :
    lift (fun i : ℕ ↦ (k i).lift) (algFormRep κ (e 0) (z 0) φ) m t =
      lift (fun i : ℕ ↦ (k i).lift) φ m t := by
  -- As every `ω(z i, z (i + 1))` is trivial, `ω(1, z (j + 1))` on factor `j` is the action of the
  -- tuple `a` that is `(z i)⁻¹` up to stage `j` and `1` after it.
  set a : ∀ i : ℕ, Gf E (n i) := fun i ↦ if i ≤ j then (z i)⁻¹ else 1 with ha
  have h_absorb (i : ℕ) (g : Gf E (n i)) (g' : Gf E (n (i + 1))) :
      (k i).ω (g, g') = (k i).ω (g * z i, g' * z (i + 1)) := by
    rw [← Prod.mk_mul_mk, map_mul, hz i, mul_one]
  have h_factors : (fun i : ℕ ↦ (k i).ω (a i, a (i + 1))) =
      fun i : ℕ ↦ if i = j then (k i).ω (1, z (i + 1)) else 1 := by
    funext i
    rcases lt_trichotomy i j with h_lt | rfl | h_gt
    · simpa [ha, h_lt.le, h_lt.ne, Nat.succ_le_of_lt h_lt, Prod.mk_one_one] using
        h_absorb i (a i) (a (i + 1))
    · simpa [ha] using h_absorb i (z i)⁻¹ 1
    · simp [ha, h_gt.not_ge, h_gt.ne', (Nat.lt_succ_of_lt h_gt).not_ge, Prod.mk_one_one]
  have h_equivariant := lift_kernelLift_map_omega k a (algFormRep κ (e 0) (z 0) φ) m t
  rw [h_factors, h_fix] at h_equivariant
  simpa [ha, hj.not_ge] using h_equivariant.symm

/-- Let `φ` be fixed by the level `K 0`, and let each `a j` lie in `K j`. Acting on each datum `Φ i`
by `(a i, a (i + 1))` and applying the chain to `φ` gives the right translate by `a j` of the chain
applied to `φ`. -/
lemma chain_equivariant [WeilData E] {φ : AlgForm (n 0) κ (e 0)}
    (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0)) (a : ∀ j : ℕ, K j)
    (Φ : (j : ℕ) → S j) (j : ℕ) :
    chain k (fun i : ℕ ↦ (k i).ω (a i, (a (i + 1)).val) (Φ i)) j φ =
      algFormRep κ (e j) (a j).val (chain k Φ j φ) := by
  have h_fix : algFormRep κ (e 0) (a 0).val φ = φ := by simpa using hφ (a 0)
  simpa [chain, h_fix] using lift_kernelLift_map_omega k (fun i : ℕ ↦ (a i).val) φ j (pure Φ j)

/-- The chain of p pairs of theta lifts, the i-th pair with datum Φ_i in S_{2i} ⊗ S_{2i+1}: a
linear map from forms of stage 0 to forms of stage 2p. -/
def doubleLiftChain (Φ : (j : ℕ) → S (2 * j) ⊗[ℂ] S (2 * j + 1)) :
    ∀ p : ℕ, AlgForm (n (2 * 0)) κ (e (2 * 0)) →ₗ[ℂ] AlgForm (n (2 * p)) κ (e (2 * p)) :=
  compUpTo fun i ↦ liftInPairs (fun j ↦ (k j).lift) i (Φ i)

/-- For a_j in `Gf E (n j)`, the operator ω(a_{2i}, a_{2i+1}) ⊗ ω(a_{2i+1}, a_{2i+2}) on the space
S_{2i} ⊗ S_{2i+1}. -/
def twoKernelAction (a : ∀ j : ℕ, Gf E (n j)) (i : ℕ) :
    S (2 * i) ⊗[ℂ] S (2 * i + 1) →ₗ[ℂ] S (2 * i) ⊗[ℂ] S (2 * i + 1) :=
  map ((k (2 * i)).ω (a (2 * i), a (2 * i + 1)))
    ((k (2 * i + 1)).ω (a (2 * i + 1), a (2 * i + 1 + 1)))

/-- Fix `φ` and `g`. The value at `g` of the chain applied to `φ` is a linear function
`β : TensorChain S j →ₗ[ℂ] (WeylIndex (n j) κ → ℂ)` of the pure tensor `Φ (j - 1) ⊗ ⋯ ⊗ Φ 0` of the
data. -/
lemma exists_linearMap_chain_eq_apply_pure (j : ℕ) (φ : AlgForm (n 0) κ (e 0)) (g : Gf E (n j)) :
    ∃ β : TensorChain S j →ₗ[ℂ] WeylIndex (n j) κ → ℂ, ∀ Φ : (j : ℕ) → S j,
      (chain k Φ j φ).val g = β (TensorChain.pure Φ j) :=
  -- `β` is the linear map `TensorChain.lift` of the lifts at `φ`, followed by evaluation at `g`
  ⟨.proj g ∘ₗ Submodule.subtype _ ∘ₗ lift (fun i : ℕ ↦ (k i).lift) φ j, by simp [chain]⟩

/-- Joint invariance: the tensor ∑_{x∈s} L_x ⊗ Φ_{x,m−1} ⊗ ⋯ ⊗ Φ_{x,0} is unchanged by the joint
action of every tuple a with a_j ∈ K_j and a_j = 1 for j ≥ m, as tested against all linear maps β
from S_{m−1} ⊗ ⋯ ⊗ S_0 to the Weyl module `WeylIndex (n m) κ → ℂ` of stage m. Here a acts on Φ_{x,j}
by ω(a_j, a_{j+1}), and the coefficients L_x are linear maps from that Weyl module to `M`. -/
def IsJointlyInvariant {X : Type*} (m : ℕ) (s : Finset X) (L : X → (WeylIndex (n m) κ → ℂ) →ₗ[ℂ] M)
    (Φ : X → ∀ j : ℕ, S j) : Prop :=
  ∀ a : ∀ j : ℕ, K j, (∀ j ≥ m, a j = 1) → ∀ β : TensorChain S m →ₗ[ℂ] WeylIndex (n m) κ → ℂ,
    ∑ x ∈ s, L x (β (TensorChain.pure (fun j : ℕ ↦ (k j).ω (a j, a (j + 1)) (Φ x j)) m)) =
      ∑ x ∈ s, L x (β (TensorChain.pure (Φ x) m))

/-- Representatives of the classes `c j` for `j < m`, followed by the points `g j` for `m ≤ j`. -/
def classPoints {m : ℕ} (c : ∀ j : Fin m, StdClasses (K j)) (g : ∀ j : ℕ, Gf E (n j)) (j : ℕ) :
    Gf E (n j) :=
  if h : j < m then (c ⟨j, h⟩).out else g j

omit [∀ j, IsLevel (K j)] in
lemma classPoints_of_le {m j : ℕ} (c : ∀ j : Fin m, StdClasses (K j)) (g : ∀ j : ℕ, Gf E (n j))
    (h_le : m ≤ j) : classPoints c g j = g j := dite_eq_right h_le.not_gt

/-- The product of the first `m` kernels, applied to the value of `φ` at `g 0`. Factor `j` is the
linear map `jetMap` between the Weyl modules of stages `j` and `j + 1` that belongs to the datum
`Φ j` moved by the action `ω` of the pair of points `(g j, g (j + 1))`. -/
def kernelProduct (Φ : (j : ℕ) → S j) (φ : AlgForm (n 0) κ (e 0)) (g : ∀ j : ℕ, Gf E (n j))
    (m : ℕ) : WeylIndex (n m) κ → ℂ :=
  compUpTo (fun j ↦ (k j).jetMap ((k j).ω (g j, g (j + 1)) (Φ j))) m (φ.val (g 0))

omit [∀ j, IsLevel (K j)] in
/-- The product of `m + 1` kernels is the last kernel applied to the product of the first `m`. -/
lemma kernelProduct_succ (Φ : ∀ j : ℕ, S j) (φ : AlgForm (n 0) κ (e 0))
    (g : ∀ j : ℕ, Gf E (n j)) (m : ℕ) :
    kernelProduct k Φ φ g (m + 1) =
      (k m).jetMap ((k m).ω (g m, g (m + 1)) (Φ m)) (kernelProduct k Φ φ g m) := rfl

omit [Module ℚ M] [Module ℂ M] in
/-- A sum over tuples of `m + 1` double cosets, sorted by the last one. For a tuple `c` of classes
`c j` in `StdClasses (K j)`, the family `classPoints c g` lists their chosen representatives and
continues with the points `g j`. The sum of `F` over the tuples of length `m + 1` is the sum, over
the last class `r`, of the sums over the tuples of length `m`, where the point `g m` is replaced by
the representative `r.out`. -/
lemma sum_classPoints_succ (m : ℕ) (F : (∀ j : ℕ, Gf E (n j)) → M) (g : ∀ j : ℕ, Gf E (n j)) :
    ∑ c : ∀ j : Fin (m + 1), StdClasses (K j), F (classPoints c g) =
      ∑ r : StdClasses (K m), ∑ c : ∀ j : Fin m, StdClasses (K j),
        F (classPoints c (Function.update g m r.out)) := by
  rw [← Fintype.sum_prod_type']
  -- a tuple of `m + 1` classes is a last class with a tuple of `m` classes
  refine Fintype.sum_equiv (Fin.snocEquiv fun j : Fin (m + 1) ↦ StdClasses (K j)).symm _ _
    fun c ↦ congrArg F (funext fun j ↦ ?_)
  obtain h_lt | rfl | h_gt := lt_trichotomy j m
  · simp [classPoints, h_lt, h_lt.trans m.lt_succ_self, Fin.init]
  · simp [classPoints, Fin.last]
  · simp [classPoints, h_gt.not_gt, Nat.not_lt.2 h_gt, h_gt.ne']

/-- **A chain of lifts is a plain sum.** Let `k j` be theta kernels from stage `j` to stage `j + 1`,
and let `φ : AlgForm (n 0) κ (e 0)` be an algebraic form of stage `0` fixed by the level `K 0`. Let
`∑ x ∈ s, L x ⊗ Φ x` be jointly invariant: it is unchanged when elements `a j ∈ K j`, `j < m`, move
each datum `Φ x j` by `ω(a j, a (j + 1))`, with `a m = 1`. Let the levels `K j`, `j < m`, have
trivial stabilisers `classAut`. Then ∑_x L_x(value at `g m` of the chain with data `Φ x` applied to
`φ`) is the sum, over tuples `c` of double cosets `StdClasses (K j)`, `j < m`, of ∑_x
L_x(`kernelProduct`). -/
theorem IsJointlyInvariant.sum_chain_eq_sum_kernelProduct [WeilData E]
    {X : Type*} {m : ℕ} {s : Finset X}
    {L : X → (WeylIndex (n m) κ → ℂ) →ₗ[ℂ] M} {Φ : X → ∀ j : ℕ, S j}
    (h_inv : IsJointlyInvariant k m s L Φ)
    (h_free : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥)
    {φ : AlgForm (n 0) κ (e 0)} (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (g : ∀ j : ℕ, Gf E (n j)) :
    ∑ x ∈ s, L x ((chain k (Φ x) m φ).val (g m)) =
      ∑ c : ∀ j : Fin m, StdClasses (K j), ∑ x ∈ s,
        L x (kernelProduct k (Φ x) φ (classPoints c g) m) := by
  -- The integral over all points is taken one variable at a time, by induction on the length of
  -- the chain. The last lift is an integral whose integrand is constant on classes, and each class
  -- has volume `1`; each value of the integrand is a shorter chain.
  induction m generalizing g with
  | zero => simp [kernelProduct, classPoints, chain, compUpTo]
  | succ j ih =>
    -- `T a β` applies `β` to the first `j` factors, then the kernel at `(a, g (j + 1))` with the
    -- last one.
    let T (a : Gf E (n j)) (β : TensorChain S j →ₗ[ℂ] WeylIndex (n j) κ → ℂ) :
        TensorChain S (j + 1) →ₗ[ℂ] WeylIndex (n (j + 1)) κ → ℂ :=
      lift ((k j).jetMap.compl₁₂ ((k j).ω (a, g (j + 1))) β)
    have hT (a : Gf E (n j)) (β : TensorChain S j →ₗ[ℂ] WeylIndex (n j) κ → ℂ)
        (f : ∀ i : ℕ, S i) :
        T a β (pure f (j + 1)) = (k j).jetMap ((k j).ω (a, g (j + 1)) (f j)) (β (pure f j)) :=
      lift.tmul _ (pure f j)
    -- `F` is the integrand of the last lift, summed over `x`.
    let integrand (x : X) (a : Gf E (n j)) : WeylIndex (n (j + 1)) κ → ℂ :=
      (k j).jetMap ((k j).ω (a, g (j + 1)) (Φ x j)) ((chain k (Φ x) j φ).val a)
    let F (a : Gf E (n j)) : M := ∑ x ∈ s, L x (integrand x a)
    have h_integral : classIntegral stdRatPoints (K j) F =
        ∑ x ∈ s, L x ((chain k (Φ x) (j + 1) φ).val (g (j + 1))) :=
      classIntegral_sum (f := integrand) s (fun x : X ↦ (L x).toAddMonoidHom) (fun _ ↦ 1)
        (fun x ↦ (k j).integrand_mem_smoothInvariants ..) (by simp [F])
    -- The integrand is right `K j`-invariant: joint invariance for `b` in the slot `j` alone.
    have h_const : K j ≤ rightStabilizer F := fun b hb a ↦ by
      -- `β` is the linear map that gives the value at `a` of the chain of length `j`.
      obtain ⟨β, hβ⟩ := exists_linearMap_chain_eq_apply_pure k j φ a
      have h_eq := h_inv (Pi.mulSingle j ⟨b, hb⟩) (by simp +contextual [ne_of_gt]) (T a β)
      simp only [hT, ← hβ, chain_equivariant k hφ] at h_eq
      simpa [F, integrand, omega_omega] using h_eq
    have h_classes : classIntegral stdRatPoints (K j) F = ∑ r : StdClasses (K j), F r.out := by
      rw [classIntegral_eq_classSum h_const, classSum, finsum_eq_sum_of_fintype]
      exact sum_congr rfl fun r _ ↦ by simp [h_free j]
    rw [← h_integral, h_classes,
      sum_classPoints_succ j fun p ↦ ∑ x ∈ s, L x (kernelProduct k (Φ x) φ p (j + 1))]
    refine sum_congr rfl fun r _ ↦ ?_
    -- The value at `r` is a chain of length `j`, with the kernel absorbed in the coefficients.
    let L' (x : X) : (WeylIndex (n j) κ → ℂ) →ₗ[ℂ] M :=
      L x ∘ₗ (k j).jetMap ((k j).ω (r.out, g (j + 1)) (Φ x j))
    have h_inv' : IsJointlyInvariant k j s L' Φ := fun a ha β ↦ by
      simpa [L', hT, ha, Prod.mk_one_one] using h_inv a (fun i hi ↦ ha i (by omega)) (T r.out β)
    simpa [F, integrand, L', kernelProduct, classPoints, compUpTo] using
      ih h_inv' (fun i hi ↦ h_free i (by omega)) (Function.update g j r.out)

omit [∀ j, IsLevel (K j)] in
/-- Let `P j g v` be a property of a point `g` of the group of stage `j` and a vector `v` of the
Weyl module of stage `j`. If `P` holds for the values of the form `φ`, and each of the first `m`
kernels `k j` with datum `Φ j` takes vectors with `P` at stage `j` to vectors with `P` at stage
`j + 1`, then `P` holds for the product `kernelProduct` of these kernels at any tuple of points. -/
lemma kernelProduct_induction (P : ∀ j : ℕ, Gf E (n j) → (WeylIndex (n j) κ → ℂ) → Prop)
    {Φ : ∀ j : ℕ, S j} {m : ℕ}
    (h_step : ∀ j < m, ∀ (g : Gf E (n j)) (g' : Gf E (n (j + 1))) (v : WeylIndex (n j) κ → ℂ),
      P j g v → P (j + 1) g' ((k j).jetMap ((k j).ω (g, g') (Φ j)) v))
    {φ : AlgForm (n 0) κ (e 0)} (h_base : ∀ g : Gf E (n 0), P 0 g (φ.val g))
    (g : ∀ j : ℕ, Gf E (n j)) :
    P m (g m) (kernelProduct k Φ φ g m) := by
  induction m with
  | zero => exact h_base (g 0)
  | succ j ih => exact h_step j j.lt_succ_self _ _ _ (ih fun i hi ↦ h_step i (by omega))

omit [∀ j, IsLevel (K j)] in
/-- Let `size j g v` be a size of a vector `v` of the Weyl module of stage `j` at a point `g`, and
let `r j ≥ 0` for every `j`. If the kernel `k j` with datum `Φ j` multiplies the size by at most
`r j` for `j < m`, and the values of the form `φ` have size at most `B`, then the product
`kernelProduct` of the first `m` kernels has size at most `(∏ j < m, r j) * B`. -/
lemma apply_kernelProduct_le_prod_mul (size : ∀ j : ℕ, Gf E (n j) → (WeylIndex (n j) κ → ℂ) → ℝ)
    {r : ℕ → ℝ} (hr : ∀ j : ℕ, 0 ≤ r j) {Φ : ∀ j : ℕ, S j} {m : ℕ}
    (h_step : ∀ j < m, ∀ (g : Gf E (n j)) (g' : Gf E (n (j + 1))) (v : WeylIndex (n j) κ → ℂ),
      size (j + 1) g' ((k j).jetMap ((k j).ω (g, g') (Φ j)) v) ≤ r j * size j g v)
    {φ : AlgForm (n 0) κ (e 0)} {B : ℝ} (h_base : ∀ g : Gf E (n 0), size 0 g (φ.val g) ≤ B)
    (g : ∀ j : ℕ, Gf E (n j)) :
    size m (g m) (kernelProduct k Φ φ g m) ≤ (∏ j ∈ range m, r j) * B := by
  refine kernelProduct_induction k (fun j g v ↦ size j g v ≤ (∏ i ∈ range j, r i) * B)
    (fun j hj g g' v hv ↦ ?_) (by simpa using h_base) g
  calc size (j + 1) g' ((k j).jetMap ((k j).ω (g, g') (Φ j)) v)
      ≤ r j * size j g v := h_step j hj g g' v
    _ ≤ r j * ((∏ i ∈ range j, r i) * B) := mul_le_mul_of_nonneg_left hv (hr j)
    _ = (∏ i ∈ range (j + 1), r i) * B := by rw [prod_range_succ_comm, mul_assoc]

/-- Let `φ : AlgForm (n 0) κ (e 0)` be an algebraic form of stage `0` fixed by the level `K 0`. Let
`∑ x ∈ s, L x ⊗ Φ x` be jointly invariant for the theta kernels `k j`: it is unchanged when
`a j ∈ K j`, `j < m`, move each datum `Φ x j` by `ω(a j, a (j + 1))`, with `a m = 1`. Let the levels
`K j`, `j < m`, have trivial stabilisers `classAut`. Let the property `P` hold for the values of
`φ`, and let each kernel preserve `P`. Let `p` be a point of the group of stage `m`, and let
`∑ x ∈ s, L x (v x)` lie in `A` whenever the vectors `v x` have `P` at `p` and are the images of the
pure tensors of the data `Φ x` under one linear map. Then the value at `p` of the combination of the
chains applied to `φ` is a sum of elements of `A`, one for each tuple of double cosets in
`StdClasses (K j)`, `j < m`. -/
lemma IsJointlyInvariant.sum_chain_mem_nsmul [WeilData E] {X : Type*} {m : ℕ} {s : Finset X}
    {L : X → (WeylIndex (n m) κ → ℂ) →ₗ[ℂ] M} {Φ : X → ∀ j : ℕ, S j}
    (h_inv : IsJointlyInvariant k m s L Φ)
    (h_free : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥)
    {φ : AlgForm (n 0) κ (e 0)} (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (P : ∀ j : ℕ, Gf E (n j) → (WeylIndex (n j) κ → ℂ) → Prop)
    (h_step : ∀ x ∈ s, ∀ j < m, ∀ (g : Gf E (n j)) (g' : Gf E (n (j + 1)))
      (v : WeylIndex (n j) κ → ℂ),
      P j g v → P (j + 1) g' ((k j).jetMap ((k j).ω (g, g') (Φ x j)) v))
    (h_base : ∀ g : Gf E (n 0), P 0 g (φ.val g)) {p : Gf E (n m)} {A : Set M}
    (hA : ∀ β : TensorChain S m →ₗ[ℂ] WeylIndex (n m) κ → ℂ,
      let v (x : X) : WeylIndex (n m) κ → ℂ := β (pure (Φ x) m)
      (∀ x ∈ s, P m p (v x)) → ∑ x ∈ s, L x (v x) ∈ A) :
    ∑ x ∈ s, L x ((chain k (Φ x) m φ).val p) ∈
      (∏ j ∈ range m, Nat.card (StdClasses (K j))) • A := by
  obtain ⟨g, rfl⟩ : ∃ g : ∀ j : ℕ, Gf E (n j), g m = p := ⟨Pi.mulSingle m p, by simp⟩
  have h_term (c : ∀ j : Fin m, StdClasses (K j)) :
      ∑ x ∈ s, L x (kernelProduct k (Φ x) φ (classPoints c g) m) ∈ A := by
    let q : ∀ j : ℕ, Gf E (n j) := classPoints c g
    -- The product of the kernels is linear in the tensor of the data.
    let β : TensorChain S m →ₗ[ℂ] WeylIndex (n m) κ → ℂ :=
      lift (fun j : ℕ ↦ (k j).jetMap ∘ₗ (k j).ω (q j, q (j + 1))) (φ.val (q 0)) m
    have hβ (x : X) : β (pure (Φ x) m) = kernelProduct k (Φ x) φ q m := by simp [β, kernelProduct]
    simpa only [hβ] using hA β fun x hx ↦ by
      simpa [hβ, q, classPoints_of_le] using kernelProduct_induction k P (h_step x hx) h_base q
  rw [h_inv.sum_chain_eq_sum_kernelProduct k h_free hφ g]
  simpa [prod_range] using Set.finsetSum_mem_finsetSum univ _ _ fun c _ ↦ h_term c

end New

/-!
## Chosen places, the chosen group order and free levels

These are facts on the places of `E` that the data single out: the places above the level prime
`D.N`, and the chosen places, with `D.ChosenPlace i` the chosen places above the prime
p_i = `D.levelPrime i`. The map `D.chosenPlace` sends a pair `(i, w)` to the place `w`.

* `New.Data.chosenGroupOrder`: the order of the product of the groups `GL (r t)` over the residue
  fields at the chosen places.
* `New.Data.card_pi_GL_chosenPlace`, `New.Data.log_chosenGroupOrder_le`: the order of such a product
  in terms of the primes p_i, and the bound `log chosenGroupOrder ≤ D.x ^ 32`.
-/

namespace New.Data

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-! ### Places above the level and chosen places -/

/-- The infinite places `D.Φ` of E are in bijection with the chosen places above the prime
p_i = `D.levelPrime i`. -/
lemma nonempty_infinitePlace_equiv_chosenPlace (i : Fin 2) : Nonempty (D.Φ ≃ D.ChosenPlace i) := by
  obtain ⟨c, h_norm, h_coprime⟩ := D.exists_piM_mul_star_eq_levelPrime_mul_coprime (i := i)
  exact nonempty_infinitePlace_equiv_finPlace (levelPrime_modEq_one D i) h_norm h_coprime

/-- A chosen bijection from the infinite places of E to the chosen places above p_i. -/
def chosenEquiv : D.Φ ≃ D.ChosenPlace i := (nonempty_infinitePlace_equiv_chosenPlace i).some

lemma card_chosenPlace : Fintype.card (D.ChosenPlace i) = D.f :=
  (card_congr (D.chosenEquiv i)).symm

/-- The level prime N is a uniformiser at each finite place w of E above it: its valuation in the
completion at w is exp(−1). -/
lemma v_N_eq_exp_neg_one (hN_mem : ↑D.N ∈ w.asIdeal) :
    Valued.v (D.N : LocField w) = WithZero.exp (-1) := by
  simpa [← v_algebraMap_eq_intValuation] using
    intValuation_natCast_eq_exp_neg_one hN_mem (not_dvd_q₁_mul_d_of_modEq_one D.N_modEq_one)

/-- The equation π π̄ = N for π = `D.piN`, with the cofactor `1` written out, as the lemmas on
primes `≡ 1` modulo `P.q₁ D.towerExp * P.d` take it. -/
lemma piN_mul_star_eq_N_mul_one : D.piN * star D.piN = D.N * (1 : ℕ) := by simp [D.piN_mul_star]

/-- The factor π = `D.piN` of the level N = π π̄ is a uniformiser at each finite place `w` that
divides it: if `D.piN ∈ w`, then `w.intValuation D.piN = exp (-1)`. -/
lemma intValuation_piN (hπ_mem : D.piN ∈ w.asIdeal) : w.intValuation D.piN = WithZero.exp (-1) := by
  -- `π * star π = N`, so `w` lies above `N`, and the cofactor of `N` is `1`.
  refine intValuation_eq_of_mul_star D.N_modEq_one ?_ D.piN_mul_star_eq_N_mul_one
    D.N.coprime_one_right hπ_mem
  simpa [D.piN_mul_star] using w.asIdeal.mul_mem_right (star D.piN) hπ_mem

/-- The integer `D.piM`, whose prime divisors are the chosen places, is a uniformiser at each place
that divides it. -/
lemma intValuation_piM (hπ_mem : D.piM ∈ w.asIdeal) :
    w.intValuation D.piM = WithZero.exp (-1) := by
  -- `w` lies above one of the two primes `p = D.levelPrime k`, and `D.piM * star D.piM` is `p`
  -- times a number prime to `p`.
  obtain ⟨k, -, hp_mem⟩ := (D.isChosen_iff (w := w)).1 hπ_mem
  obtain ⟨c, h_norm, h_coprime⟩ :
      ∃ c : ℕ, D.piM * star D.piM = D.levelPrime k * c ∧ (D.levelPrime k).Coprime c :=
    D.exists_piM_mul_star_eq_levelPrime_mul_coprime
  exact intValuation_eq_of_mul_star (levelPrime_modEq_one D k) hp_mem h_norm h_coprime hπ_mem

/-- The product, over the chosen places above `D.levelPrime 0` and `D.levelPrime 1`, of the orders
of the groups `GL (r t)` over the residue fields, for the rank r = `D.r` and t = `D.t` = 5 r. It is
a common multiple of the orders of the stabilisers in
`New.Data.card_classAut_dvd_chosenGroupOrder`. -/
def chosenGroupOrder : ℕ :=
  Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL (Fin (D.r * D.t)) (ResField (D.chosenPlace x)))
  deriving NeZero

/-- The norms `w.q` of the chosen places `w` above p₀ and p₁ have product M^f, where
M = `D.M` = p₀ p₁ and f = `D.f` is the number of infinite places of E. -/
lemma prod_q_chosenPlace : ∏ x : (i : Fin 2) × D.ChosenPlace i,
  (D.chosenPlace x).q = D.M ^ D.f := by
  -- There are `f` chosen places above p_i, each of norm p_i.
  have h_norm (i : Fin 2) (w : D.ChosenPlace i) : w.val.q = D.levelPrime i :=
    D.q_eq_levelPrime w.property.right
  simp [chosenPlace, Fintype.prod_sigma, h_norm, card_chosenPlace, Data.M, mul_pow]

/-- At a chosen place `w` above the prime p_i = `D.levelPrime i`, the group GL_l over the residue
field at `w` has the same order as GL_l over the field with p_i elements. -/
lemma card_GL_resField_eq_card_GL_zmod (w : D.ChosenPlace i) (l : ℕ) :
    Nat.card (GL (Fin l) (ResField w.val)) = Nat.card (GL (Fin l) (ZMod (D.levelPrime i))) := by
  -- The residue field has p_i elements, and p_i is prime, so it is isomorphic to
  -- `ZMod (D.levelPrime i)`.
  have : Fintype (ResField w.val) := Fintype.ofFinite _
  have h_card : Fintype.card (ResField w.val) = D.levelPrime i := by
    rw [Fintype.card_eq_nat_card, card_ResField, D.q_eq_levelPrime w.property.right]
  have e : ZMod (D.levelPrime i) ≃+* ResField w.val :=
    ZMod.ringEquivOfPrime _ (D.levelPrime_prime i) h_card
  exact Nat.card_congr (Units.mapEquiv e.symm.mapMatrix.toMulEquiv).toEquiv

variable (D) in
/-- The product of the groups GL_l(𝔽_w) over the chosen places w above p₀ and p₁ has order
∏_i |GL_l(𝔽_{p_i})|^f, where p_i = `D.levelPrime i` and f is the number of infinite places of E:
there are f chosen places above each p_i. -/
lemma card_pi_GL_chosenPlace (l : ℕ) :
    Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL (Fin l) (ResField (D.chosenPlace x))) =
      ∏ i : Fin 2, Nat.card (GL (Fin l) (ZMod (D.levelPrime i))) ^ D.f :=
  calc Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL (Fin l) (ResField (D.chosenPlace x)))
      = ∏ i : Fin 2, ∏ w : D.ChosenPlace i, Nat.card (GL (Fin l) (ResField w.val)) :=
        Nat.card_pi.trans (Fintype.prod_sigma _)
    _ = ∏ i : Fin 2, Nat.card (GL (Fin l) (ZMod (D.levelPrime i))) ^ D.f := by
        simp only [card_GL_resField_eq_card_GL_zmod, prod_const, card_univ, card_chosenPlace]

/-! ### The principal level and the orders of stabilisers -/

/-- The elements of the finite adelic unitary group on the index set `n` that are integral and
reduce to `1` at every chosen place, that is, at every prime divisor of `D.piM`. -/
abbrev chosenLevel : Subgroup (Gf D.E n) := levelOf (n := n) D.chosenPlace ⊥

variable {K : Subgroup (Gf D.E n)}

/-- Of a place `w` above the prime `D.levelPrime i` and its conjugate, exactly one is chosen. -/
lemma isChosen_star_iff {i : Fin 2} {w : FinPlace D.E} (hw : ↑(D.levelPrime i) ∈ w.asIdeal) :
    D.IsChosen (star w) ↔ ¬D.IsChosen w := by
  obtain ⟨c, h_norm, h_coprime⟩ := D.exists_piM_mul_star_eq_levelPrime_mul_coprime (i := i)
  exact star_mem_iff_notMem (levelPrime_modEq_one D i) hw h_norm h_coprime

/-- For a finite index type `n` with at most `D.r * D.t` elements, the order of the product of the
groups `GL n (ResField w)`, over the chosen places w above `D.levelPrime 0` and `D.levelPrime 1`,
divides `D.chosenGroupOrder`. -/
lemma card_GL_dvd_chosenGroupOrder (hn : Fintype.card n ≤ D.r * D.t) :
    Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL n (ResField (D.chosenPlace x))) ∣
      D.chosenGroupOrder := by
  -- `g ↦ diag (g, 1)` embeds `GL n` in `GL (Fin (r * t))` at every chosen place.
  obtain ⟨u⟩ : Nonempty (n ↪ Fin (D.r * D.t)) := nonempty_of_card_le (by simpa)
  exact card_dvd_of_injective (.piMap fun _ ↦ extendGL u) (.piMap fun _ ↦ extendGL_injective u)

/-- The chosen places, indexed by the pairs (i, w) with w a chosen place above p_i, are pairwise
distinct, and none is the conjugate of one of them. -/
instance isConjApart_chosenPlace : IsConjApart D.chosenPlace where
  injective := by
    -- The norm of a chosen place above p_i is p_i, so the place determines `i`.
    rintro ⟨i, w, hw, hw_mem⟩ ⟨i', w', hw', hw'_mem⟩ (rfl : w = w')
    obtain rfl : i = i' :=
      D.levelPrime_injective ((D.q_eq_levelPrime hw_mem).symm.trans (D.q_eq_levelPrime hw'_mem))
    rfl
  star_ne := by
    -- The conjugate of a chosen place is not chosen.
    rintro ⟨i, w, hw, hw_mem⟩ ⟨i', w', hw', hw'_mem⟩ (rfl : star w = w')
    exact (D.isChosen_star_iff hw_mem).1 hw' hw

/-- The places `D.chosenPlace x`, for x = (i, w) with w a chosen place above p_i, are exactly the
chosen places. -/
lemma range_chosenPlace : Set.range D.chosenPlace = {w : FinPlace D.E | D.IsChosen w} := by
  ext w
  change w ∈ Set.range D.chosenPlace ↔ D.IsChosen w
  rw [isChosen_iff]
  refine ⟨?_, fun ⟨i, hw⟩ ↦ ⟨⟨i, w, hw⟩, rfl⟩⟩
  rintro ⟨⟨i, w, hw⟩, rfl⟩
  exact ⟨i, hw⟩

/-- If `D.piM`, whose prime divisors are the chosen places, divides the integer `a` of E, the
principal congruence subgroup of level `a` is contained in `New.Data.chosenLevel`. -/
lemma principalLevel_le_chosenLevel {a : NumberField.RingOfIntegers D.E} (ha : D.piM ∣ a) :
    principalLevel n a ≤ D.chosenLevel :=
  principalLevel_le_levelOf fun ⟨_, w, hw, _⟩ ↦ Ideal.mem_of_dvd w.asIdeal ha hw

/-- Let K be a subgroup of the integral points of the finite adelic unitary group on `n` whose
elements reduce to `1` at the chosen places above the prime `D.levelPrime i`. If `n` has at most
`4 * D.n D.m` elements, four times the rank of the last stage, the stabiliser of each coset gK in
the rational unitary group is trivial. -/
theorem classAut_eq_bot_of_le_levelOf_chosenPlace (i : Fin 2)
    (hK : K ≤ levelOf (n := n) (fun w : D.ChosenPlace i ↦ w.1) ⊥)
    (hn : Fintype.card n ≤ 4 * D.n D.m) (g : Gf D.E n) : classAut stdRatPoints K g = ⊥ := by
  -- `Variety.classAut_eq_bot` asks that the norms of the places multiply to more than
  -- `(2 * card n) ^ [E : ℚ]`. The `f` places have norm p_i, and `[E : ℚ] = 2 * f`.
  have h_size : (2 * (4 * D.n D.m)) ^ 2 < D.levelPrime i := D.nat_lt_of_hasLogBound
  refine Variety.classAut_eq_bot Subtype.val_injective ?_ hK g
  calc (2 * Fintype.card n) ^ Module.finrank ℚ D.E
      ≤ ((2 * (4 * D.n D.m)) ^ 2) ^ D.f := by
        rw [finrank_eq_two_mul_card_infinitePlace, pow_mul]
        gcongr
    _ < D.levelPrime i ^ D.f := by gcongr
    _ = ∏ w : D.ChosenPlace i, w.val.q := by
        simp [fun w : D.ChosenPlace i ↦ D.q_eq_levelPrime w.property.right, D.card_chosenPlace]

/-- If n has at most `2 * D.n D.m` elements, every subgroup K of `New.Data.chosenLevel` is
sufficiently small: the stabiliser of each point gK in the rational unitary group is trivial. -/
lemma classAut_eq_bot_of_le_chosenLevel (hK : K ≤ D.chosenLevel)
    (hn : Fintype.card n ≤ 2 * D.n D.m) : ∀ g : Gf D.E n, classAut stdRatPoints K g = ⊥ := by
  have h_le : D.chosenLevel ≤ levelOf (n := n) (fun w : D.ChosenPlace 0 ↦ w.1) ⊥ := by
    intro k hk
    obtain ⟨hk_int, hk_red⟩ := mem_levelOf.1 hk
    exact mem_levelOf.2 ⟨hk_int, mem_bot.2 (funext fun w ↦ congrFun (mem_bot.1 hk_red) ⟨0, w⟩)⟩
  exact D.classAut_eq_bot_of_le_levelOf_chosenPlace 0 (hK.trans h_le) (by lia)

/-- For the standard definite hermitian space on an index set `n` with at most `2 * D.n D.m`
elements, a subgroup K of the stabiliser of the standard lattice and any finite adelic g, the
stabiliser of gK in the rational unitary group has order dividing `New.Data.chosenGroupOrder`.

A consequence of a unitary variant of Minkowski's lemma on integral matrices of finite order. -/
lemma card_classAut_dvd_chosenGroupOrder (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hK : K ≤ stdLevel D.E n) (g : Gf D.E n) :
    Nat.card (classAut stdRatPoints K g) ∣ D.chosenGroupOrder := by
  -- Conjugate by `g⁻¹` into `K ≤ stdLevel`, then reduce at the chosen places.
  let conj : Gf D.E n →* Gf D.E n := (MulAut.conj g⁻¹).toMonoidHom
  have h_le : classAut stdRatPoints K g ≤ (stdLevel D.E n).comap conj :=
    inf_le_right.trans (comap_mono hK)
  let red : classAut stdRatPoints K g →*
      ∀ x : (i : Fin 2) × D.ChosenPlace i, GL n (ResField (D.chosenPlace x)) :=
    (stdLevel.reduceFamily D.chosenPlace).comp
      ((conj.subgroupComap (stdLevel D.E n)).comp (inclusion h_le))
  -- The kernel lies in the stabiliser for `D.chosenLevel`, which is trivial.
  have h_inj : Injective red := (injective_iff_map_eq_one red).2 fun ⟨γ, hγ_rat, hγ_K⟩ h_red ↦ by
    have h_mem : γ ∈ classAut stdRatPoints D.chosenLevel g :=
      ⟨hγ_rat, mem_levelOf.2 ⟨hK hγ_K, h_red⟩⟩
    exact Subtype.ext (by simpa [D.classAut_eq_bot_of_le_chosenLevel le_rfl hn g] using h_mem)
  have h_rank : 2 * D.n D.m ≤ D.r * D.t := D.nat_le_of_hasLogBound
  exact (card_dvd_of_injective _ h_inj).trans (D.card_GL_dvd_chosenGroupOrder (hn.trans h_rank))

/-! ### The residue characters, and size bounds -/

lemma IsChosen.not_star (hw : D.IsChosen w) : ¬D.IsChosen (star w) := by
  obtain ⟨i, -, hw_mem⟩ := D.isChosen_iff.1 hw
  exact fun hw_star ↦ (isChosen_star_iff hw_mem).1 hw_star hw

/-- The character `D.chiMLocal w` of the residue field at `w` is trivial unless `w` is chosen, and
then it has order `P.q₂ D.towerExp = (P.q₀ * P.d) ^ (D.towerExp + 6)`, which exceeds `8 * D.m`. For
an integer `n` with `n ≠ 0` and `|n| ≤ 8 * D.m`, where `D.m` is the number of lifts, its `n`-th
power is nontrivial exactly when `w` is chosen. -/
lemma chiMLocal_zpow_ne_one_iff_isChosen (n : ℤ) (hn_ne : n ≠ 0) (hn_le : n.natAbs ≤ 8 * D.m)
    (w : FinPlace D.E) : (D.chiMLocal ^ n) w ≠ 1 ↔ D.IsChosen w := by
  by_cases hw : D.IsChosen w
  · -- `D.chiMLocal w` has order `q₂`, a multiple of `q₁ d > 8 m ≥ |n|`.
    have h_size : 8 * D.m < P.q₁ D.towerExp * P.d := D.nat_lt_of_hasLogBound
    have h_not : ¬P.q₂ D.towerExp ∣ n.natAbs := fun h_dvd ↦
      Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 hn_ne) (hn_le.trans_lt h_size)
        (q₁_mul_d_dvd_q₂.trans h_dvd)
    have h_ne : D.chiMLocal w ^ n ≠ 1 := by
      rwa [Ne, ← orderOf_dvd_iff_zpow_eq_one, D.orderOf_chiMLocal hw, Int.natCast_dvd]
    exact iff_of_true h_ne hw
  · simp [hw]

/-- The number `q₂ = (q₀ d) ^ (s + 6)` with `s = D.towerExp`, which is the order of the residue
characters `D.chiMLocal w` at the chosen places, is at most `exp (log b / 9)`, where
`log b = D.logB`. -/
instance : D.HasLogUpper (P.q₂ D.towerExp) (D.logB / 9) := by
  -- `q₂` is at most a fixed power of `x`, and `log x ≤ log x₁` is negligible against `log b`.
  have h_scale : D.logX ≤ D.logX₁ := by linarith [D.scale_3', D.logX_pos]
  have h_pow : D.x ^ (33 * (P.q₀ * P.d)) ≤ exp (D.logB / 9) := by
    rw [← exp_nat_mul, exp_le_exp]
    calc _ ≤ (33 * (P.q₀ * P.d) : ℕ) * D.logX₁ := by gcongr
      _ ≤ D.logB / 9 := D.le_of_hasLogBound
  exact hasLogUpper_of_le_of_nonneg (D.q₂_le.trans h_pow) (Nat.cast_nonneg _)

variable (D) in
/-- The logarithm of `D.chosenGroupOrder` is at most `D.x ^ 32`, where `D.x = exp D.logX` is a scale
of the data `D`. -/
lemma log_chosenGroupOrder_le : log D.chosenGroupOrder ≤ D.x ^ 32 := by
  -- `GL n` over a field with `q` elements has at most `q ^ n²` elements.
  have h_order : D.chosenGroupOrder ≤ D.M ^ ((D.r * D.t) ^ 2 * D.f) :=
    calc _ = ∏ i : Fin 2, Nat.card (GL (Fin (D.r * D.t)) (ZMod (D.levelPrime i))) ^ D.f :=
          D.card_pi_GL_chosenPlace (D.r * D.t)
      _ ≤ ∏ i : Fin 2, (D.levelPrime i ^ (D.r * D.t) ^ 2) ^ D.f := by
          gcongr with i
          simpa using card_GL_le (n := Fin (D.r * D.t)) (ZMod (D.levelPrime i))
      _ = D.M ^ ((D.r * D.t) ^ 2 * D.f) := by
          simp only [← pow_mul, Fin.prod_univ_two, Data.M, mul_pow (D.levelPrime 0)]
  calc log D.chosenGroupOrder ≤ log (D.M ^ ((D.r * D.t) ^ 2 * D.f) : ℕ) :=
        log_le_log (Nat.cast_pos.2 (NeZero.pos _)) (Nat.cast_le.2 h_order)
    _ = (D.r * D.t) ^ 2 * D.f * log D.M := by simp
    _ ≤ exp (32 * D.logX) := D.le_of_hasLogBound
    _ = D.x ^ 32 := exp_nat_mul D.logX 32

/-- The bound `log chosenGroupOrder ≤ D.x ^ 32 = exp (32 * D.logX)`, as a logarithmic upper
bound. -/
instance : D.HasLogUpper (log D.chosenGroupOrder) (32 * D.logX) :=
  hasLogUpper_of_le_of_nonneg D.log_chosenGroupOrder_le (log_natCast_nonneg _)

end New.Data

end

end GrhPort7

-- New.UpperBound.Objects.Weights
section GrhPort8

/-!
# Harish-Chandra parameters, weights and lift diagrams of the definite spaces

A weight is given by its last entry and by the number of columns of each height of its Young diagram
at each infinite place of `E`. This file fixes the weights on the spaces `X_j` and `Y_m`. It defines
the Harish-Chandra parameters of the `X_j` and of `Y_m` in decreasing order, the highest weights
`μ(X_j)` and `μ(Y_m)`, and the diagrams of the lifts between the `X_j`. It computes the columns and
bounds the rows of these diagrams, and it shows that `μ(X_m)` and `μ(Y_m)` interlace. It also
computes `n_τ = |μ(X_m)_τ| - |μ(Y_m)_τ|`, where `|·|` is the sum of the entries.

## Main definitions and results

* `New.Data.columnCount`, `New.Data.lastEntry`: the columns and the last entry of the weight on
  `X_j`.
* `New.Data.keptColumns`, `New.Data.columnsY`: the columns of the weight on `Y_m`, obtained by
  branching.
* `New.Data.paramX`, `New.Data.weightX`, `New.Data.liftDiagram`: the doubled parameters and the
  weights of the `X_j`, and the diagrams of the lifts.
* `New.Data.weightX_eq`, `New.Data.weightY_eq`: the weights in terms of their columns.
* `New.Data.branchExponent_eq`: the formula for `n_τ`.

Notions from other files:
* `New.Data`: data `D` for parameters `P : New.Parameters`. They give a CM field `E`, the number
  `m = D.m` of lifts and a rank `r = D.r`. From these come `k = D.k = r + 1 - m`, `t = D.t = 5 r`,
  the ranks `n_j = D.n j = k + j (t + 1)` and the gap `Δ = D.gap = 2 * D.halfGap = 2 r ^ 8`.
* `X_j`, `Y_m`: the standard definite hermitian spaces over `E` of ranks `n_j` and `n_m - 1`. Lift
  `j + 1` is the theta lift from forms on `U(X_j)` to forms on `U(X_{j+1})`. Branching is the
  restriction of representations from `U(X_m)` to `U(Y_m)`. This file has only their weights.
* `New.Data.Φ`: the set of infinite places of `E`.
* `New.Data.a`, `New.Data.aPlaces`: the integer `a = x b`, for the scales `x` and `b` of the data,
  and the set of `a`-places, the places `≡ 1` modulo `P.q₀`.
* `New.Data.liftWeight`: the weight `κ_j(σ) = κ(σ) + (j + 1/2) Δ` at `σ`, with `κ = D.weight`. It is
  not to be confused with the column count `New.Data.columnCount`.
* `New.Data.targetParameter`: the sequence `λ^Y = (k/2 - 1, …, 1 - k/2; -κ_{1/2}, -κ_{3/2}, …)` at a
  place, where `κ_{i - 1/2} = κ_i - Δ / 2`.
-/

noncomputable section

/-! ## The column diagrams of the weights -/

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The number of columns of height `h` at the place `τ` of the weight on the definite space `X_j`
of rank `n_j = k + j (t + 1)`, for `h < n_j` (see `weightX_eq`); here `k = D.k` and `t = D.t`. For
`h = 1` it is `D.a` at the places in `D.aPlaces` and `0` elsewhere; for `h = k ≠ 1` it is
`κ_1(τ) − ⌊(k + t + 1) / 2⌋`, with `κ_1(τ) = D.liftWeight 1 τ`; for `h > k` with `h ≡ k` mod `t + 1`
it is the gap `D.gap` minus `t + 1`; else it is `0`. Subtraction is that of natural numbers. -/
def columnCount (τ : D.Φ) (h : ℕ) : ℕ :=
  if h = 1 then
    (if τ ∈ D.aPlaces then D.a else 0)
  else if h = D.k then
    D.liftWeight 1 τ - (D.k + D.t + 1) / 2
  else if D.k < h ∧ D.t + 1 ∣ h - D.k then D.gap - (D.t + 1) else 0

/-- Bound on the number of columns of height `h` at `τ`, with the count at height one replaced by
`a`: `D.columnCount τ h` (or `a` if `h = 1`) is at most `a` (if `h = 1`) plus `D.liftWeight 1 τ` (if
`h = D.k`) plus the gap `D.gap`. -/
lemma columnCount_le (τ : D.Φ) (h a : ℕ) :
    (if h = 1 then a else D.columnCount τ h) ≤
      (if h = 1 then a else 0) + (if h = D.k then D.liftWeight 1 τ else 0) + D.gap := by
  grind [columnCount]

/-- The last entry of the weight on `X_j` at the place `τ` (see `weightX_eq`): it is `0` for
`j = 0`, else `⌊n_{j−1} / 2⌋ − κ_j(τ)`, with `n_j = D.n j` the rank `k + j (t + 1)` and
`κ_j(τ) = D.liftWeight j τ`. -/
def lastEntry (j : ℕ) (τ : D.Φ) : ℤ := if j = 0 then 0 else (D.n (j - 1) / 2 - D.liftWeight j τ : ℤ)

/-- Let `m = D.m` be the number of lifts, and let `X_m`, `Y_m` be the definite spaces of ranks `n_m`
and `n_m - 1`. For `h < n_m` this is the number of columns of height `h` of the weight on `X_m` that
keep their height under branching to `Y_m` (see `weightY_eq`). It is `Δ / 2 − (t + 1) / 2`, with
`Δ / 2 = D.halfGap` half the gap, if `h ≥ k` and `h ≡ k` mod `t + 1`, and `0` otherwise. -/
def keptColumns (h : ℕ) : ℕ := if D.k ≤ h ∧ D.t + 1 ∣ h - D.k then D.reducedHalfGap else 0

/-- The number of columns of height `h` at `τ` of the weight on `Y_m`, for `h < n_m - 1` (see
`weightY_eq`): the kept columns of height `h`, and the columns of height `h + 1` of the weight on
`X_m` that are not kept. -/
def columnsY (τ : D.Φ) (h : ℕ) : ℕ :=
  D.keptColumns h + (D.columnCount τ (h + 1) - D.keptColumns (h + 1))

end New.Data

/-!
## Parameters, weights and lift diagrams of the definite spaces

Parameters are doubled, so that they are integers; weights are not doubled. Entries and rows are
numbered from `0`.
-/

section Diagrams

open Finset

namespace New

/-- Twice the entry `p` of the block `[n] = ((n - 1) / 2, (n - 3) / 2, …, (1 - n) / 2)`. -/
def twiceBlockEntry (n p : ℕ) : ℤ := n - 1 - 2 * p

/-- The entries of the block `[n]` have sum `0`. -/
lemma sum_twiceBlockEntry (n : ℕ) : ∑ p ∈ range n, twiceBlockEntry n p = 0 := by
  have h_gauss : (∑ p ∈ range n, (p : ℤ)) * 2 = n * (n - 1) := by
    induction n with
    | zero => simp
    | succ n ih => grind [sum_range_succ]
  simp only [twiceBlockEntry, sum_sub_distrib, sum_const, card_range, ← mul_sum, nsmul_eq_mul]
  linarith

namespace Data

variable {P : Parameters} (D : Data P)

lemma n_zero : D.n 0 = D.k := by simp [n]

lemma n_succ (j : ℕ) : D.n (j + 1) = D.n j + (D.t + 1) := by grind [n]

lemma k_le_n (j : ℕ) : D.k ≤ D.n j := by simp [n]

lemma n_pos (j : ℕ) : 0 < D.n j := D.k_pos.trans_le (D.k_le_n j)

/-- Each rank `n_j = k + j (t + 1)` is even, as `k` is even and `t` is odd. -/
lemma n_even (j : ℕ) : Even (D.n j) := D.k_even.add (D.t_odd.add_one.mul_left j)

lemma liftWeight_add (j : ℕ) (τ : D.Φ) (i : ℕ) :
    D.liftWeight (j + i) τ = D.liftWeight j τ + i * D.gap := by
  simp only [liftWeight_eq]
  ring

lemma liftWeight_succ (j : ℕ) (τ : D.Φ) : D.liftWeight (j + 1) τ = D.liftWeight j τ + D.gap := by
  rw [liftWeight_add, one_mul]

lemma halfGap_le_liftWeight (j : ℕ) (τ : D.Φ) :
    D.halfGap ≤ D.liftWeight j τ := by simp [liftWeight_eq]

/-! ### The parameters and weights of the spaces `X_j` -/

/-- The number `a_τ`: it is `a` at the places in `D.aPlaces` (the `a`-places) and `0` elsewhere. -/
def firstRowExcess (τ : D.Φ) : ℕ := if τ ∈ D.aPlaces then D.a else 0

/-- Twice the Harish-Chandra parameters of the `X_j` at the place `τ`, in decreasing order: first
`λ^X = [k] + (a_τ, 0, …, 0)`, then the blocks `-κ_i + [t + 1]` for `i = 1, 2, …`. The parameter of
`X_j` consists of the first `n_j` entries. That they decrease follows from `weightX_eq`. -/
def paramX (τ : D.Φ) (p : ℕ) : ℤ :=
  if p < D.k then
    twiceBlockEntry D.k p + if p = 0 then 2 * (D.firstRowExcess τ : ℤ) else 0
  else
    twiceBlockEntry (D.t + 1) ((p - D.k) % (D.t + 1)) -
      2 * D.liftWeight ((p - D.k) / (D.t + 1) + 1) τ

/-- The sequence `D.paramX τ` lists twice the Harish-Chandra parameters of the definite spaces `X_i`
at the place `τ`. For `b < t + 1`, with `t = D.t`, its entry at position `n_j + b` is twice entry
`b` of the block `-κ_{j+1} + [t + 1]`. Here `n_j = D.n j` is the rank of `X_j`,
`κ_{j+1} = D.liftWeight (j + 1) τ` and `[t + 1] = (t / 2, (t - 2) / 2, …, -t / 2)`. -/
lemma paramX_block (j : ℕ) (τ : D.Φ) {b : ℕ} (hb : b < D.t + 1) :
    D.paramX τ (D.n j + b) = twiceBlockEntry (D.t + 1) b - 2 * D.liftWeight (j + 1) τ := by
  have h_le : D.k ≤ D.n j + b := (D.k_le_n j).trans (Nat.le_add_right _ _)
  have h_index : D.n j + b - D.k = b + (D.t + 1) * j := by grind [n]
  have h_mod : (b + (D.t + 1) * j) % (D.t + 1) = b := by simp [Nat.mod_eq_of_lt hb]
  have h_div : (b + (D.t + 1) * j) / (D.t + 1) = j := by
    rw [Nat.add_mul_div_left _ _ D.t.succ_pos, Nat.div_eq_of_lt hb, zero_add]
  rw [paramX, ite_eq_right h_le.not_gt, h_index, h_mod, h_div]

/-- Entry `p` of the highest weight `μ(X_j)` at the place `τ`: the decreasing parameter less the
block `[n_j]`, where `n_j = D.n j` is the rank of `X_j`. Both `D.paramX τ` and `twiceBlockEntry` are
doubled, and the division by `2` is exact (`two_mul_weightX`). -/
def weightX (j : ℕ) (τ : D.Φ) (p : ℕ) : ℤ := (D.paramX τ p - twiceBlockEntry (D.n j) p) / 2

/-- The division by `2` in the definition of the weight `μ(X_j) = D.weightX j τ` is exact: twice the
weight is the doubled parameter `D.paramX τ` less the doubled block `[n_j]`. -/
lemma two_mul_weightX (j : ℕ) (τ : D.Φ) {p : ℕ} :
    2 * D.weightX j τ p = D.paramX τ p - twiceBlockEntry (D.n j) p := by
  obtain ⟨u, hu⟩ : Even (D.n j) := D.n_even j
  obtain ⟨v, hv⟩ : Even D.k := D.k_even
  obtain ⟨s, hs⟩ : Odd D.t := D.t_odd
  -- The ranks `k`, `t + 1` and `n_j` are even, so both terms on the right are odd.
  simp only [weightX, paramX, twiceBlockEntry]
  split_ifs <;> omega

/-- Row `p` at the place `τ` of the diagram `μ_{j+1}^+ = μ(X_j) + κ_{j+1} - n_{j+1} / 2` of lift
`j + 1`, the theta lift from forms on `U(X_j)` to forms on `U(X_{j+1})`. Here `μ(X_j)` is the weight
`D.weightX j τ`, `κ_{j+1} = D.liftWeight (j + 1) τ` and `n_j = D.n j` is the rank of `X_j`. The
diagram has `n_j` rows and is continued by `0`. -/
def liftDiagram (j : ℕ) (τ : D.Φ) (p : ℕ) : ℤ :=
  if p < D.n j then D.weightX j τ p + D.liftWeight (j + 1) τ - D.n (j + 1) / 2 else 0

/-- For each entry `p < n_{j+1}`, the weight `μ(X_{j+1})` is
`(μ_{j+1}^+, 0, …, 0) + n_j / 2 - κ_{j+1}`, where `μ_{j+1}^+` is `D.liftDiagram j τ`, `n_j` is the
rank `D.n j` and `κ_{j+1}` is `D.liftWeight (j + 1) τ`. -/
lemma weightX_succ (j : ℕ) (τ : D.Φ) {p : ℕ} (hp : p < D.n (j + 1)) :
    D.weightX (j + 1) τ p = D.liftDiagram j τ p + (D.n j / 2 - D.liftWeight (j + 1) τ) := by
  obtain ⟨s, hs⟩ : Odd D.t := D.t_odd
  have h_rank : D.n (j + 1) = D.n j + (D.t + 1) := D.n_succ j
  rcases lt_or_ge p (D.n j) with h_old | h_new
  · -- The first `n_j` entries of `[n_{j+1}]` are `[n_j] + (t + 1) / 2`.
    have h_shift : twiceBlockEntry (D.n (j + 1)) p = twiceBlockEntry (D.n j) p + (D.t + 1) := by
      grind [twiceBlockEntry]
    rw [liftDiagram, ite_eq_left h_old, weightX, weightX, h_shift]
    omega
  · -- The last `t + 1` entries of `[n_{j+1}]` are `[t + 1] - n_j / 2`.
    obtain ⟨b, rfl⟩ : ∃ b, p = D.n j + b := Nat.exists_eq_add_of_le h_new
    have h_shift :
        twiceBlockEntry (D.n (j + 1)) (D.n j + b) = twiceBlockEntry (D.t + 1) b - D.n j := by
      grind [twiceBlockEntry]
    rw [liftDiagram, ite_eq_right h_new.not_gt, weightX, h_shift, D.paramX_block j τ (by omega)]
    omega

/-- For `p < k` the rows of the first diagram are given by
`μ_1^+ = (a_τ, 0, …, 0) + κ_1 - n_1 / 2`, where `a_τ` is `D.firstRowExcess τ`, `κ_1` is
`D.liftWeight 1 τ` and `n_1` is the rank `D.n 1`. -/
lemma liftDiagram_zero (τ : D.Φ) {p : ℕ} (hp : p < D.k) :
    D.liftDiagram 0 τ p =
      (if p = 0 then (D.firstRowExcess τ : ℤ) else 0) + (D.liftWeight 1 τ - D.n 1 / 2) := by
  grind [liftDiagram, weightX, n_zero, paramX]

/-- The recursion `μ_{j+2}^+ = (μ_{j+1}^+, 0, …, 0) + Δ - t - 1` of the lift diagrams, in the rows
`p < n_{j+1}`: each further lift adds the gap `Δ = D.gap` less the step `t + 1` of the ranks. -/
lemma liftDiagram_succ (j : ℕ) (τ : D.Φ) {p : ℕ} (hp : p < D.n (j + 1)) :
    D.liftDiagram (j + 1) τ p = D.liftDiagram j τ p + (D.gap - (D.t + 1)) := by
  have h_ranks : D.n (j + 1 + 1) = D.n j + 2 * (D.t + 1) := by grind [n_succ]
  rw [liftDiagram, ite_eq_left hp, D.weightX_succ j τ hp, D.liftWeight_succ (j + 1), h_ranks]
  -- Halving `n_j + 2 (t + 1)` gives `n_j / 2 + (t + 1)`.
  omega

/-! ### The columns and rows of the diagrams -/

lemma columnCount_one (τ : D.Φ) : D.columnCount τ 1 = D.firstRowExcess τ := by
  simp [columnCount, firstRowExcess]

lemma one_lt_k : 1 < D.k := by grind [D.ten_thousand_le_m, D.hundred_mul_m_le_k]

/-- There are `κ_1 - n_1 / 2` columns of height `k`; this number is not negative. -/
lemma cast_columnCount_k (τ : D.Φ) : (D.columnCount τ D.k : ℤ) = D.liftWeight 1 τ - D.n 1 / 2 := by
  have h_le : D.k + D.t + 1 ≤ D.liftWeight 1 τ :=
    D.k_add_t_add_one_le_halfGap.trans (D.halfGap_le_liftWeight 1 τ)
  rw [columnCount, ite_eq_right D.one_lt_k.ne', ite_eq_left rfl, n_succ, n_zero]
  omega

/-- There are `Δ - t - 1` columns of height `n_{j+1}`; this number is not negative. -/
lemma cast_columnCount_n_succ (j : ℕ) (τ : D.Φ) :
    (D.columnCount τ (D.n (j + 1)) : ℤ) = D.gap - (D.t + 1) := by
  have h_le : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_lt : D.k < D.n (j + 1) := by grind [n_succ, D.k_le_n j]
  have h_dvd : D.t + 1 ∣ D.n (j + 1) - D.k := by simp [n]
  rw [columnCount, ite_eq_right (D.one_lt_k.trans h_lt).ne', ite_eq_right h_lt.ne',
    ite_eq_left ⟨h_lt, h_dvd⟩, Data.gap]
  omega

/-- No column has a height below `k` other than `1`. -/
lemma columnCount_eq_zero_of_lt_k (τ : D.Φ) {u : ℕ} (h_one : u ≠ 1) (hu : u < D.k) :
    D.columnCount τ u = 0 := by
  simp [columnCount, h_one, hu.ne, hu.not_gt]

/-- A height `u` strictly between `n_j` and `n_{j+1}` is none of the ranks `n_i`: the step
`t + 1` of the ranks does not divide `u - k`. -/
lemma not_dvd_sub_k (j : ℕ) {u : ℕ} (hu : u ∈ Ioo (D.n j) (D.n (j + 1))) : ¬D.t + 1 ∣ u - D.k := by
  rw [mem_Ioo, n, n, mul_comm j, mul_comm (j + 1)] at hu
  exact Nat.not_dvd_of_lt_of_lt_mul_succ (k := j) (by omega) (by omega)

/-- No column has a height strictly between the ranks `n_j` and `n_{j+1}`. -/
lemma columnCount_eq_zero_of_mem_Ioo (j : ℕ) (τ : D.Φ) {u : ℕ}
    (hu : u ∈ Ioo (D.n j) (D.n (j + 1))) :
    D.columnCount τ u = 0 := by
  have h_lt : D.k < u := (D.k_le_n j).trans_lt (mem_Ioo.1 hu).1
  simp [columnCount, (D.one_lt_k.trans h_lt).ne', h_lt.ne', D.not_dvd_sub_k j hu]

/-- The number of columns of height strictly between `p` and `k` is `a_τ = D.firstRowExcess τ` for
`p = 0` and `0` otherwise, as only the height `1` occurs below `k`. -/
lemma cast_sum_columnCount_Ioo_k (τ : D.Φ) {p : ℕ} :
    ((∑ u ∈ Ioo p D.k, D.columnCount τ u : ℕ) : ℤ) =
      if p = 0 then (D.firstRowExcess τ : ℤ) else 0 := by
  rw [sum_eq_ite 1 fun u hu h_one ↦ D.columnCount_eq_zero_of_lt_k τ h_one (mem_Ioo.1 hu).2]
  simp [columnCount_one, D.one_lt_k]

/-- For `p < n_j`, the columns of height strictly between `p` and `n_{j+1}` are those of height
strictly between `p` and `n_j` and those of height `n_j`. -/
lemma sum_columnCount_Ioo_succ (j : ℕ) (τ : D.Φ) {p : ℕ} (hp : p < D.n j) :
    ∑ u ∈ Ioo p (D.n (j + 1)), D.columnCount τ u =
      ∑ u ∈ Ioo p (D.n j), D.columnCount τ u + D.columnCount τ (D.n j) := by
  have h_subset : Ioc p (D.n j) ⊆ Ioo p (D.n (j + 1)) := Ioc_subset_Ioo_right (by simp [n_succ])
  have h_zero : ∀ u ∈ Ioo p (D.n (j + 1)), u ∉ Ioc p (D.n j) → D.columnCount τ u = 0 :=
    fun u hu hu_not_mem ↦ D.columnCount_eq_zero_of_mem_Ioo j τ (by grind)
  rw [sum_Ioo_add_eq_sum_Ioc hp, sum_subset h_subset h_zero]

/-- Let `μ_{j+1}^+ = D.liftDiagram j τ` be the Young diagram of lift `j + 1` at the place `τ`. It
has `D.columnCount τ u` columns of each height `u` below the rank `n_{j+1} = D.n (j + 1)`, and no
others: row `p`, numbered from `0`, has one box for each such column of height above `p`. The
numbers `D.columnCount τ u` are common to all lifts; only the range of heights depends on `j`. -/
lemma liftDiagram_eq_sum_columnCount (j : ℕ) (τ : D.Φ) (p : ℕ) :
    D.liftDiagram j τ p = (∑ u ∈ Ioo p (D.n (j + 1)), D.columnCount τ u : ℕ) := by
  -- The rows from `n_j` on are empty, and no column has a height strictly between `n_j` and
  -- `n_{j+1}`.
  have h_short (i : ℕ) (hp : D.n i ≤ p) :
      D.liftDiagram i τ p = (∑ u ∈ Ioo p (D.n (i + 1)), D.columnCount τ u : ℕ) := by
    rw [liftDiagram, ite_eq_right hp.not_gt, sum_eq_zero, Nat.cast_zero]
    exact fun u hu ↦ D.columnCount_eq_zero_of_mem_Ioo i τ (Ioo_subset_Ioo_left hp hu)
  induction j with
  | zero =>
    rcases le_or_gt (D.n 0) p with hp | hp
    · exact h_short 0 hp
    · rw [D.liftDiagram_zero τ (hp.trans_eq D.n_zero), D.sum_columnCount_Ioo_succ 0 τ hp, n_zero,
        Nat.cast_add, cast_sum_columnCount_Ioo_k, cast_columnCount_k]
  | succ j ih =>
    rcases le_or_gt (D.n (j + 1)) p with hp | hp
    · exact h_short (j + 1) hp
    · rw [D.liftDiagram_succ j τ hp, ih, D.sum_columnCount_Ioo_succ (j + 1) τ hp, Nat.cast_add,
        cast_columnCount_n_succ]

/-- Let `j < D.m`, where `D.m` is the number of lifts. Row `p` of the diagram
`μ_{j+1}^+ = D.liftDiagram j τ` of lift `j + 1` has a bound that depends on `p`. For `p = 0` the row
is at most `a_τ + κ_{j+1}`. For `0 < p < D.k` it is at most `κ_{j+1}`. Otherwise it is at most
`D.m * Δ`. -/
lemma liftDiagram_le {j : ℕ} (τ : D.Φ) (hj : j < D.m) (p : ℕ) :
    D.liftDiagram j τ p ≤
      if p = 0 then (D.firstRowExcess τ + D.liftWeight (j + 1) τ : ℤ)
      else if p < D.k then (D.liftWeight (j + 1) τ : ℤ) else D.m * D.gap := by
  -- There are at most `κ_1` columns of height `k`, and each further lift adds at most `Δ` columns.
  have h_count (i : ℕ) : D.liftDiagram i τ p ≤ (if p = 0 then (D.firstRowExcess τ : ℤ) else 0) +
      (if p < D.k then (D.liftWeight 1 τ : ℤ) else 0) + i * D.gap := by
    induction i with
    | zero =>
      rcases lt_or_ge p D.k with hp | hp
      · rw [D.liftDiagram_zero τ hp, ite_eq_left hp]
        omega
      · rw [liftDiagram, n_zero, ite_eq_right hp.not_gt]
        positivity
    | succ i ih =>
      rcases lt_or_ge p (D.n (i + 1)) with hp | hp
      · grind [D.liftDiagram_succ i τ hp]
      · rw [liftDiagram, ite_eq_right hp.not_gt]
        positivity
  have h_weight : D.liftWeight (j + 1) τ = D.liftWeight 1 τ + j * D.gap := by
    rw [add_comm j, liftWeight_add]
  have h_gap : (j * D.gap : ℤ) ≤ D.m * D.gap := by gcongr
  -- Compare the two bounds in the three ranges of rows.
  grind [h_count j, D.k_pos]

/-- The weight `μ(X_j)` at `τ` has `D.columnCount τ u` columns of each height `u < n_j`, and its
last entry is `D.lastEntry j τ`: for `p < n_j` the entry `p` is the last entry plus the number of
columns of height above `p`. -/
lemma weightX_eq (j : ℕ) (τ : D.Φ) {p : ℕ} (hp : p < D.n j) :
    D.weightX j τ p = D.lastEntry j τ + (∑ u ∈ Ioo p (D.n j), D.columnCount τ u : ℕ) := by
  cases j with
  | zero =>
    rw [n_zero] at hp ⊢
    have h_double : 2 * D.weightX 0 τ p = 2 * if p = 0 then (D.firstRowExcess τ : ℤ) else 0 := by
      simp [two_mul_weightX, paramX, n_zero, hp]
    rw [cast_sum_columnCount_Ioo_k, lastEntry, ite_eq_left rfl, zero_add]
    omega
  | succ j =>
    rw [D.weightX_succ j τ hp, liftDiagram_eq_sum_columnCount, add_comm, lastEntry,
      ite_eq_right j.succ_ne_zero, Nat.add_sub_cancel]

/-- The last entry of the weight `μ(X_j)` at `τ` is `n_{j+1} / 2 - κ_{j+1}` plus the number
`D.columnCount τ (D.n j)` of columns of full height `n_j` in the diagram `D.liftDiagram j τ` of lift
`j + 1`, which has `n_j` rows. Here `n_j = D.n j` is the (even) rank of `X_j` and
`κ_{j+1} = D.liftWeight (j + 1) τ` is the weight of the character of lift `j + 1`. -/
lemma lastEntry_eq (j : ℕ) (τ : D.Φ) :
    D.lastEntry j τ = D.n (j + 1) / 2 - D.liftWeight (j + 1) τ + D.columnCount τ (D.n j) := by
  have h_last : D.n j - 1 < D.n j := Nat.sub_one_lt (D.n_pos j).ne'
  have h_empty : Ioo (D.n j - 1) (D.n j) = ∅ := by
    grind
  -- The last row of the lift diagram has one box for each column of height `n_j`.
  have h_row : D.liftDiagram j τ (D.n j - 1) = D.columnCount τ (D.n j) := by
    simp [liftDiagram_eq_sum_columnCount, D.sum_columnCount_Ioo_succ j τ h_last, h_empty]
  have h_entry : D.weightX j τ (D.n j - 1) = D.lastEntry j τ := by
    simp [D.weightX_eq j τ h_last, h_empty]
  have h_diagram : D.liftDiagram j τ (D.n j - 1) =
      D.lastEntry j τ + D.liftWeight (j + 1) τ - D.n (j + 1) / 2 := by
    rw [liftDiagram, ite_eq_left h_last, h_entry]
  omega

/-! ### The parameter and the weight of `Y_m` -/

/-- The first `k - 1` entries of the sequence `λ^Y = D.targetParameter τ` form the block
`[k - 1] = (k / 2 - 1, …, 1 - k / 2)`, where `k = D.k` is the (even) rank of `X_0`; both sides are
doubled. -/
lemma two_mul_targetParameter_of_lt (τ : D.Φ) {p : ℕ} (hp : p + 1 < D.k) :
    2 * D.targetParameter τ p = twiceBlockEntry (D.k - 1) p := by
  obtain ⟨v, hv⟩ : Even D.k := D.k_even
  rw [targetParameter, ite_eq_left hp, twiceBlockEntry]
  omega

/-- The entry `k - 1 + i` (with `k = D.k`) of the parameter `λ^Y = D.targetParameter τ` is
`-κ_{i + 1/2} = Δ / 2 - κ_{i+1}`, where `Δ / 2 = D.halfGap` and
`κ_{i+1} = D.liftWeight (i + 1) τ`. -/
lemma targetParameter_k_sub_one_add (τ : D.Φ) (i : ℕ) :
    D.targetParameter τ (D.k - 1 + i) = D.halfGap - D.liftWeight (i + 1) τ := by
  have hk : 0 < D.k := D.k_pos
  rw [targetParameter_eq, ite_eq_right (by omega), show D.k - 1 + i + 2 - D.k = i + 1 by omega]

/-- Twice the Harish-Chandra parameter of `Y_m` at the place `τ`, in decreasing order: first
`[k - 1]`, then for `i = 1, 2, …` the entry `-κ_{i - 1/2}` followed by the block `-κ_i + [t]`. Here
`[n] = ((n - 1) / 2, …, (1 - n) / 2)` is the block of `twiceBlockEntry`, `κ_i = D.liftWeight i τ`
and `κ_{i - 1/2} = κ_i - D.halfGap`. The block `[k - 1]` and the `-κ_{i - 1/2}` are the entries of
`D.targetParameter τ`. The parameter consists of the first `n_m - 1` entries. -/
def sortedParamY (τ : D.Φ) (p : ℕ) : ℤ :=
  if p + 1 < D.k then
    2 * D.targetParameter τ p
  else if D.t + 1 ∣ p + 1 - D.k then
    2 * D.targetParameter τ (D.k - 1 + (p + 1 - D.k) / (D.t + 1))
  else
    twiceBlockEntry D.t ((p + 1 - D.k) % (D.t + 1) - 1) -
      2 * D.liftWeight ((p + 1 - D.k) / (D.t + 1) + 1) τ

/-- In `D.sortedParamY τ`, twice the Harish-Chandra parameter of `Y_m` (the definite space of rank
`n_m - 1`, `m = D.m`) at `τ` in decreasing order, entry `k - 1 + j` of `λ^Y = D.targetParameter τ`
stands at position `n_j - 1`. Here `n_j = D.n j = k + j (t + 1)` with `k = D.k` and `t = D.t`; both
sides are doubled. -/
lemma sortedParamY_n_sub_one (j : ℕ) (τ : D.Φ) :
    D.sortedParamY τ (D.n j - 1) = 2 * D.targetParameter τ (D.k - 1 + j) := by
  have hk : 0 < D.k := D.k_pos
  have h_index : D.n j - 1 + 1 - D.k = (D.t + 1) * j := by
    rw [n, mul_comm]
    omega
  have h_not_lt : ¬D.n j - 1 + 1 < D.k := by grind [D.k_le_n j]
  rw [sortedParamY, ite_eq_right h_not_lt, h_index, ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ D.t.succ_pos]

/-- In `D.sortedParamY τ`, twice the Harish-Chandra parameter of `Y_m` at `τ` in decreasing order,
entry `b < t` of the block `-κ_{j+1} + [t]` stands at position `n_j + b`, with `t = D.t`; both sides
are doubled. -/
lemma sortedParamY_block (j : ℕ) (τ : D.Φ) {b : ℕ} (hb : b < D.t) :
    D.sortedParamY τ (D.n j + b) = twiceBlockEntry D.t b - 2 * D.liftWeight (j + 1) τ := by
  have h_index : D.n j + b + 1 - D.k = b + 1 + (D.t + 1) * j := by
    rw [n, mul_comm]
    omega
  have h_not_lt : ¬D.n j + b + 1 < D.k := by grind [D.k_le_n j]
  have h_lt : b + 1 < D.t + 1 := Nat.succ_lt_succ hb
  have h_mod : (b + 1 + (D.t + 1) * j) % (D.t + 1) = b + 1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h_lt]
  have h_div : (b + 1 + (D.t + 1) * j) / (D.t + 1) = j := by
    rw [Nat.add_mul_div_left _ _ D.t.succ_pos, Nat.div_eq_of_lt h_lt, zero_add]
  simp [sortedParamY, h_not_lt, h_index, Nat.dvd_iff_mod_eq_zero, h_mod, h_div]

/-- Entry `p` of the highest weight `μ(Y_m)` at the place `τ`: the decreasing parameter less the
block `[n] = ((n - 1) / 2, …, (1 - n) / 2)` for the rank `n = n_m - 1` of `Y_m`. Both
`D.sortedParamY τ` and `twiceBlockEntry` are doubled, and the division by `2` is exact
(`two_mul_weightY`). -/
def weightY (τ : D.Φ) (p : ℕ) : ℤ := (D.sortedParamY τ p - twiceBlockEntry (D.n D.m - 1) p) / 2

/-- Let `λ`, `λ'` be the decreasing Harish-Chandra parameters of `X_m` and `Y_m` at the place `τ`,
so that `D.paramX τ` and `D.sortedParamY τ` are `2 λ` and `2 λ'`, with entries numbered from `0`.
Then `λ'_p - λ_{p+1} - 1 / 2` is the number `D.keptColumns (p + 1)` of columns of height `p + 1` of
the weight on `X_m` that keep their height under branching to `Y_m`; both sides are doubled. -/
lemma sortedParamY_sub_paramX (τ : D.Φ) (p : ℕ) :
    D.sortedParamY τ p - D.paramX τ (p + 1) - 1 = 2 * D.keptColumns (p + 1) := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, D.t = 2 * s + 1 := D.t_odd
  have h_gap : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  rw [sortedParamY, paramX, keptColumns]
  by_cases h_head : p + 1 < D.k
  · -- `λ'_p` is an entry of `[k - 1]`.
    simp only [ite_eq_left h_head, D.two_mul_targetParameter_of_lt τ h_head, h_head.not_ge,
      false_and, twiceBlockEntry, p.succ_ne_zero, ite_false]
    omega
  by_cases h_dvd : D.t + 1 ∣ p + 1 - D.k
  · -- `λ'_p` is an entry `-κ_{i - 1/2}`.
    have h_kept : D.k ≤ p + 1 ∧ D.t + 1 ∣ p + 1 - D.k := ⟨not_lt.1 h_head, h_dvd⟩
    simp only [ite_eq_right h_head, ite_eq_left h_dvd, ite_eq_left h_kept,
      targetParameter_k_sub_one_add, Nat.mod_eq_zero_of_dvd h_dvd, twiceBlockEntry, reducedHalfGap]
    omega
  · -- `λ'_p` lies in a block `-κ_i + [t]`.
    have h_mod : (p + 1 - D.k) % (D.t + 1) ≠ 0 := mt Nat.dvd_of_mod_eq_zero h_dvd
    simp only [ite_eq_right h_head, h_dvd, and_false, ite_false, twiceBlockEntry]
    omega

/-- The block `[n_m - 1]` is `[n_m]` without its first entry, raised by `1 / 2`; both sides are
doubled. Here `[n] = ((n - 1) / 2, …, (1 - n) / 2)` and `n_m = D.n D.m` is the rank of `X_m`. -/
lemma twiceBlockEntry_n_sub_one (p : ℕ) :
    twiceBlockEntry (D.n D.m - 1) p = twiceBlockEntry (D.n D.m) (p + 1) + 1 := by
  grind [twiceBlockEntry, D.n_pos D.m]

/-- The highest weights `μ = μ(X_m)` and `μ' = μ(Y_m)` at `τ` satisfy
`μ'_p = μ_{p+1} + D.keptColumns (p + 1)`, where the last term counts the columns of height `p + 1`
that keep their height under branching. -/
lemma weightY_eq_weightX_add (τ : D.Φ) (p : ℕ) :
    D.weightY τ p = D.weightX D.m τ (p + 1) + D.keptColumns (p + 1) := by
  have h_param : D.sortedParamY τ p - D.paramX τ (p + 1) - 1 = 2 * D.keptColumns (p + 1) :=
    D.sortedParamY_sub_paramX τ p
  rw [weightY, weightX, twiceBlockEntry_n_sub_one]
  omega

/-- The division by `2` in the definition of the weight `μ(Y_m) = D.weightY τ` is exact: twice the
weight is the doubled parameter `D.sortedParamY τ` less the doubled block `[n_m - 1]`. -/
lemma two_mul_weightY (τ : D.Φ) {p : ℕ} :
    2 * D.weightY τ p = D.sortedParamY τ p - twiceBlockEntry (D.n D.m - 1) p := by
  rw [weightY_eq_weightX_add, mul_add, two_mul_weightX, twiceBlockEntry_n_sub_one,
    ← D.sortedParamY_sub_paramX τ p]
  ring

/-- The columns of height `u` that keep their height under branching are at most as many as all
columns of height `u` at `τ`. With `μ = μ(X_m)`, `μ' = μ(Y_m)` and `u = p + 1 < n_m` this is
`μ'_p - μ_{p+1} ≤ μ_p - μ_{p+1}`. Together with `μ_{p+1} ≤ μ'_p` (`weightY_eq_weightX_add`) it says
that the weights interlace. -/
lemma keptColumns_le_columnCount (τ : D.Φ) (u : ℕ) : D.keptColumns u ≤ D.columnCount τ u := by
  have h_gap : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
  have h_weight : D.liftWeight 1 τ = D.liftWeight 0 τ + 2 * D.halfGap := D.liftWeight_succ 0 τ
  grind [keptColumns, columnCount, reducedHalfGap, Data.gap, D.one_lt_k]

/-- No column of height `u < k` keeps its height under branching, where `k = D.k` is the rank of
`X_0`. -/
lemma keptColumns_eq_zero_of_lt_k {u : ℕ} (hu : u < D.k) : D.keptColumns u = 0 :=
  ite_eq_right fun h_block ↦ hu.not_ge h_block.1

/-- With `m = D.m` and `n_m = D.n D.m`, `D.keptColumns (n_m - 1) = 0`: no column of height `n_m - 1`
of the weight on `X_m` keeps its height under branching to `Y_m`. Hence the weights `μ(X_m)` and
`μ(Y_m)` have the same last entry. -/
lemma keptColumns_n_sub_one : D.keptColumns (D.n D.m - 1) = 0 := by
  obtain ⟨l, hl⟩ : ∃ l : ℕ, D.m = l + 1 :=
    Nat.exists_eq_add_one.2 (by linarith [D.ten_thousand_le_m])
  obtain ⟨s, hs⟩ : Odd D.t := D.t_odd
  have h_rank : D.n (l + 1) = D.n l + (D.t + 1) := D.n_succ l
  have h_between : D.n D.m - 1 ∈ Ioo (D.n l) (D.n (l + 1)) := by
    rw [hl, mem_Ioo]
    omega
  exact ite_eq_right fun h_block ↦ D.not_dvd_sub_k l h_between h_block.2

/-- For `u ≤ N`, the sum of `D.columnsY τ v` over heights `u ≤ v < N`, plus `D.keptColumns N`,
equals the sum of `D.columnCount τ v` over `u < v ≤ N`, plus `D.keptColumns u`. The `keptColumns`
terms telescope. -/
lemma sum_columnsY_add_keptColumns (τ : D.Φ) {u N : ℕ} (hN : u ≤ N) :
    ∑ v ∈ Ico u N, D.columnsY τ v + D.keptColumns N =
      ∑ v ∈ Ico (u + 1) (N + 1), D.columnCount τ v + D.keptColumns u := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ico_succ_top hN, sum_Ico_succ_top (Nat.add_le_add_right hN 1), columnsY]
    grind [D.keptColumns_le_columnCount τ (N + 1)]

/-- The weight `μ(Y_m) = D.weightY τ` at `τ` has `D.columnsY τ u` columns of each height
`u < n_m - 1`, and its last entry is `D.lastEntry D.m τ`, the last entry of `μ(X_m)`: for
`p < n_m - 1` the entry `p` is the last entry plus the number of columns of height above `p`. -/
lemma weightY_eq (τ : D.Φ) {p : ℕ} (hp : p < D.n D.m - 1) :
    D.weightY τ p = D.lastEntry D.m τ + (∑ u ∈ Ioo p (D.n D.m - 1), D.columnsY τ u : ℕ) := by
  have h_telescope : ∑ u ∈ Ioo p (D.n D.m - 1), D.columnsY τ u =
      ∑ u ∈ Ioo (p + 1) (D.n D.m), D.columnCount τ u + D.keptColumns (p + 1) := by
    simpa only [keptColumns_n_sub_one, Nat.sub_add_cancel (D.n_pos D.m), Ico_add_one_left_eq_Ioo,
      add_zero] using D.sum_columnsY_add_keptColumns τ (u := p + 1) hp
  rw [weightY_eq_weightX_add, D.weightX_eq D.m τ (Nat.add_lt_of_lt_sub hp), h_telescope,
    Nat.cast_add, add_assoc]

/-- At most `Δ / 2 = D.halfGap` columns of each height keep their height under branching. -/
lemma keptColumns_le_halfGap (u : ℕ) : D.keptColumns u ≤ D.halfGap := by
  grind [keptColumns, reducedHalfGap]

/-- At most `Δ / 2 = D.halfGap` columns of each height `u > k` lose a box under branching. -/
lemma columnCount_sub_keptColumns_le_halfGap (τ : D.Φ) {u : ℕ} (hu : D.k < u) :
    D.columnCount τ u - D.keptColumns u ≤ D.halfGap := by
  grind [keptColumns, columnCount, reducedHalfGap, Data.gap, D.one_lt_k]

/-- The weight `μ(Y_m)` at `τ` has at most `Δ = D.gap` columns of each height `u ≥ k`. -/
lemma columnsY_le (τ : D.Φ) {u : ℕ} (hu : D.k ≤ u) : D.columnsY τ u ≤ D.gap := by
  rw [columnsY, Data.gap, two_mul]
  exact add_le_add (D.keptColumns_le_halfGap u)
    (D.columnCount_sub_keptColumns_le_halfGap τ (Nat.lt_succ_of_le hu))

/-! ### The exponent of the branching map -/

/-- The number `n_τ = |μ(X_m)_τ| - |μ(Y_m)_τ|`, where `|μ|` is the sum of the entries of `μ`. -/
def branchExponent (τ : D.Φ) : ℤ :=
  ∑ p ∈ range (D.n D.m), D.weightX D.m τ p - ∑ p ∈ range (D.n D.m - 1), D.weightY τ p

/-- The first `n_j = D.n j` entries of `D.paramX τ` are twice the Harish-Chandra parameter of `X_j`
at `τ`. Their sum is twice `a_τ - (t + 1) (κ_1 + ⋯ + κ_j)`. -/
lemma sum_paramX (j : ℕ) (τ : D.Φ) :
    ∑ p ∈ range (D.n j), D.paramX τ p =
      2 * D.firstRowExcess τ - 2 * (D.t + 1) * ∑ i ∈ range j, (D.liftWeight (i + 1) τ : ℤ) := by
  induction j with
  | zero =>
    have h_head (p : ℕ) (hp : p ∈ range D.k) : D.paramX τ p =
        twiceBlockEntry D.k p + if p = 0 then 2 * (D.firstRowExcess τ : ℤ) else 0 :=
      ite_eq_left (mem_range.1 hp)
    simp [n_zero, sum_congr rfl h_head, sum_add_distrib, sum_twiceBlockEntry, D.k_pos]
  | succ j ih =>
    have h_block : ∑ b ∈ range (D.t + 1), D.paramX τ (D.n j + b) =
        -2 * (D.t + 1) * D.liftWeight (j + 1) τ := by
      rw [sum_congr rfl fun b hb ↦ D.paramX_block j τ (mem_range.1 hb), sum_sub_distrib,
        sum_twiceBlockEntry, sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    rw [n_succ, sum_range_add, ih, h_block, sum_range_succ]
    ring

/-- The first `n_m - 1` entries of `D.sortedParamY τ` are twice the Harish-Chandra parameter of the
definite space `Y_m` at the place `τ`, in decreasing order. For each `j`, the sum of the first
`n_j - 1` entries is twice `-(κ_{1/2} + ⋯ + κ_{j - 1/2}) - t (κ_1 + ⋯ + κ_j)`. The case `j = m` is
twice the sum of the entries of the parameter of `Y_m`. -/
lemma sum_sortedParamY (j : ℕ) (τ : D.Φ) :
    ∑ p ∈ range (D.n j - 1), D.sortedParamY τ p =
      -2 * ∑ i ∈ range j, (D.liftWeight (i + 1) τ - D.halfGap : ℤ) -
        2 * D.t * ∑ i ∈ range j, (D.liftWeight (i + 1) τ : ℤ) := by
  induction j with
  | zero =>
    have h_head (p : ℕ) (hp : p ∈ range (D.k - 1)) :
        D.sortedParamY τ p = twiceBlockEntry (D.k - 1) p := by
      have hp_lt : p + 1 < D.k := Nat.add_lt_of_lt_sub (mem_range.1 hp)
      rw [sortedParamY, ite_eq_left hp_lt, D.two_mul_targetParameter_of_lt τ hp_lt]
    simp [n_zero, sum_congr rfl h_head, sum_twiceBlockEntry]
  | succ j ih =>
    have h_rank : D.n (j + 1) - 1 = D.n j + D.t := by rw [n_succ, ← add_assoc, Nat.add_sub_cancel]
    have h_first : ∑ p ∈ range (D.n j), D.sortedParamY τ p =
        ∑ p ∈ range (D.n j - 1), D.sortedParamY τ p + D.sortedParamY τ (D.n j - 1) := by
      rw [← sum_range_succ, Nat.sub_add_cancel (D.n_pos j)]
    have h_block : ∑ b ∈ range D.t, D.sortedParamY τ (D.n j + b) =
        -2 * D.t * D.liftWeight (j + 1) τ := by
      rw [sum_congr rfl fun b hb ↦ D.sortedParamY_block j τ (mem_range.1 hb), sum_sub_distrib,
        sum_twiceBlockEntry, sum_const, card_range, nsmul_eq_mul]
      ring
    rw [h_rank, sum_range_add, h_first, ih, sortedParamY_n_sub_one, targetParameter_k_sub_one_add,
      h_block, sum_range_succ, sum_range_succ]
    ring

/-- The exponent `n_τ = |μ(X_m)_τ| - |μ(Y_m)_τ|`, where `|μ|` is the sum of the entries of the
weight `μ`, equals `a_τ - m Δ / 2`. -/
lemma branchExponent_eq (τ : D.Φ) : D.branchExponent τ = D.firstRowExcess τ - D.m * D.halfGap := by
  -- The blocks have sum `0`, so `n_τ` is the difference of the sums of the parameters.
  have h_params : 2 * D.branchExponent τ = ∑ p ∈ range (D.n D.m), D.paramX τ p -
      ∑ p ∈ range (D.n D.m - 1), D.sortedParamY τ p := by
    simp only [branchExponent, mul_sub, mul_sum, two_mul_weightX, two_mul_weightY, sum_sub_distrib,
      sum_twiceBlockEntry, sub_zero]
  rw [sum_paramX, sum_sortedParamY, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    at h_params
  linarith

/-- Let `|μ|` be the sum of the entries of a weight `μ`. The exponent
`n_τ = |μ(X_m)_τ| - |μ(Y_m)_τ|` is the number of columns of `μ(X_m)` that lose a box under branching
to `Y_m`, plus the last entry of `μ(X_m)`. Of the `D.columnCount τ u` columns of height
`u < n_m = D.n D.m`, all but `D.keptColumns u` lose a box. This is the form of the exponent in
`New.exists_branching_matrix`. -/
lemma branchExponent_eq_sum_columns (τ : D.Φ) :
    D.branchExponent τ =
      (∑ u ∈ Ioo 0 (D.n D.m), (D.columnCount τ u - D.keptColumns u) : ℕ) + D.lastEntry D.m τ := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, D.n D.m = N + 1 := Nat.exists_eq_add_one.2 (D.n_pos D.m)
  -- Pair entry `p` of `μ(Y_m)` with entry `p + 1` of `μ(X_m)`; entry `0` of `μ(X_m)` is left over.
  have h_pair : D.branchExponent τ =
      D.weightX D.m τ 0 - ∑ p ∈ range N, (D.keptColumns (p + 1) : ℤ) := by
    simp [branchExponent, hN, sum_range_succ', weightY_eq_weightX_add, sum_add_distrib]
  have h_shift : ∑ p ∈ range N, (D.keptColumns (p + 1) : ℤ) =
      ∑ u ∈ Ioo 0 (D.n D.m), (D.keptColumns u : ℤ) := by
    rw [hN, ← Ico_add_one_left_eq_Ioo, ← sum_Ico_add', range_eq_Ico]
  push_cast [h_pair, h_shift, D.weightX_eq D.m τ (D.n_pos D.m), D.keptColumns_le_columnCount τ,
    sum_sub_distrib]
  ring

/-- The sum of the exponents `n_τ` over the `f` infinite places of `E` is `#Φ_a · a - f m Δ / 2`,
where `Φ_a = D.aPlaces` is the set of `a`-places and `Δ / 2 = D.halfGap`. -/
lemma sum_branchExponent :
    (∑ τ : D.Φ, D.branchExponent τ : ℝ) = #D.aPlaces * D.a - D.f * (D.m * D.halfGap) := by
  simp [branchExponent_eq, firstRowExcess, sum_sub_distrib, Finset.univ_inter]

end Data

end New

end Diagrams

end

end GrhPort8
