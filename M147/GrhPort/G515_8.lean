module

public import GrhPort.G498_9
public import GrhPort.G482_10
public import New.Spanning.Bessel.Basic

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- New.Spanning.RemainingTerms.Data
section GrhPort0

/-!
# The data of a term and of a pair of terms

The lattice `L_γ` of a term, the common lattice `L₁₂` of two terms, the gauge `𝗀*` with the factor
due to the level, the size of a term, and the terms and pairs that are counted.

We write `X₀` for the definite hermitian space with coordinates `𝔰.κ`, and `z` for the vector that
spans the rest of the middle part.

Here a term is a rational element `γ`, taken with two classes `c` and `c'`, `A` is the span of
`e₁, …, e_ϱ`, `Λ` is the lattice of the class `c`, `M = S.M` is the level and `f` is the number of
infinite places. A term in the cell `j` has `rk A / (A ∩ γ A) = min ϱ j`.

Notions from other files:
* `S.classCoordX₀ c`: the matrix of a basis of `X₀` in the coordinates of `Λ`; it is orthonormal
  for the Gram matrix `S.latticeMiddle` of the middle part of `Λ`.
* `S.translateByClassReps c c' γ`: the adelic element `h_c⁻¹ γ h_c'`, where `h_c` represents `c`.
* `S.HasCellRank j γ`: `γ` lies in the cell `j ≤ ϱ + 1`; there is at most one such `j`.
* `New.link γ`: the pairs of middle coordinates (in `X₀ ⊕ E z`) of `t` and `γ⁻¹ t`, for `t`
  orthogonal to `A` and `γ A`. `New.commonLink γ γ'`: the vectors `x` of `X₀` such that some pair
  `(x, y)` lies in both links, with `x` and `y` orthogonal to `z`.
* `S.maxGauge j c c' γ`: the larger of the gauge `𝗀♯` and `Nm 𝗀`, for a term in the cell `j`.
-/

noncomputable section

namespace New.Filling

open NumberField Matrix Module Pointwise

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} (S : Filling E 𝔰)
  (j : Fin (𝔰.ϱ + 2)) (c c' : S.Classes) (γ γ' : S.G E)

/-- The lattice `Λ ∩ X₀` of the class `c`, in rational coordinates: the vectors that
`S.classCoordX₀ c` sends to integral vectors. -/
def classLatticeX₀ : Submodule (Ô E) (𝔰.κ → 𝔸f E) := preimageLattice (Ô E) (S.classCoordX₀ c)

/-- The lattice `L_γ` of a term: the vectors `v` of `Λ ∩ X₀` such that some vector of
`v + M (Λ ∩ A)` is orthogonal to the frame of `γ`, taken in the lattice coordinates of `c` and `c'`
(the frame of `S.translateByClassReps c c' γ`). The condition says that the products of `v` with
this frame are `M` times the products of some vector of `Λ ∩ A` with it. -/
def termLattice : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
  S.classLatticeX₀ c ⊓
    (S.ideleM • colLattice (Ô E)
        (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)))ᴴ).comap
      (((frameMiddle (S.translateByClassReps c c' γ).1.1)ᴴ * S.latticeMiddle (𝔸f E) *
        S.classCoordX₀ c).mulVecLin.restrictScalars (Ô E))

/-- The part of the lattice `L_γ` of the term `γ` in `commonLink γ γ'`, the vectors of `X₀` that
are the first entry of a pair, orthogonal to `z`, lying in both links. -/
def commonPart : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
  saturatedLattice (S.gram_classCoordX₀ c) (commonLink γ γ') ⊓ S.termLattice c c' γ

/-- The common lattice `L₁₂` of two terms: the part of `L_γ ∩ L_γ'` in `commonLink γ γ'`, the
vectors of `X₀` that are the first entry of a pair, orthogonal to `z`, lying in both links. -/
def pairLattice : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
  saturatedLattice (S.gram_classCoordX₀ c) (commonLink γ γ') ⊓
    (S.termLattice c c' γ ⊓ S.termLattice c c' γ')

/-- The discriminant of the common lattice `L₁₂` of two terms, a lattice in `commonLink γ γ'`. -/
def pairDiscriminant : ℝ := discriminant (finrank E (commonLink γ γ')) (S.pairLattice c c' γ γ')

/-- The corank `c⁺` of two links: the codimension of their intersection in each of them, a link
having the dimension `k + 1`. -/
def linkCorank : ℕ := 𝔰.k + 1 - finrank E ↥(link γ ⊓ link γ')

/-- The gauge `𝗀*` of a term in the cell `j`: `S.maxGauge` times the factor `M ^ (2 j' f)`,
`j' = min ϱ j`, that is due to the congruence level `M`. Here `f` is the number of infinite
places. -/
def levelGauge : ℝ := S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) * S.maxGauge j c c' γ

/-- The bound `b ^ (n³ f)` for the gauges of near terms and for the discriminants of the pairs
that are counted, where `f` is the number of infinite places. -/
def discriminantBound : ℝ := S.b ^ (𝔰.n ^ 3 * numInfPlaces E)

/-- The cell rank of a rational element: the index `j` with `S.HasCellRank j γ`, or an unspecified
index if there is none. For an element with a cell rank, `min ϱ (cellRank γ)` is the rank of
`A / (A ∩ γ A)`. -/
def cellRank : Fin (𝔰.ϱ + 2) := Classical.epsilon fun j ↦ S.HasCellRank j γ

/-- The term is near, is the chosen element of its orbit `U⁰_c γ U⁰_c'`, where
`U⁰_c = S.classUnipotent₀ c`, and has a cell rank. -/
def IsNearRepresentativeAtCellRank : Prop :=
  S.IsNearRepresentative c c' γ ∧ S.HasCellRank (S.cellRank γ) γ

/-- Two near representatives over one block `(c, s, c')` (see `S.termsOver`) whose `s` agrees (see
`S.Agrees`). -/
def IsNearPairOverAgreeingBlock (q : S.G E × S.G E) : Prop :=
  S.IsNearRepresentativeAtCellRank c c' q.1 ∧ S.IsNearRepresentativeAtCellRank c c' q.2 ∧
    ∃ s : S.ResidueGL, S.Agrees s ∧ q.1 ∈ S.termsOver c s c' ∧ q.2 ∈ S.termsOver c s c'

/-- The size of a term: `S.orbitBound` at the cell rank and the gauge `S.maxGauge` of the term. -/
def termSize : ℝ :=
  S.orbitBound (S.cellRank γ) (S.maxGauge (S.cellRank γ) c c' γ)

/-- The near representatives of `T` over the block `(c, s, c')`, that is, with `h_c⁻¹ γ h_c'`
integral and of reduction `s`; there are none unless `s` agrees. -/
def nearRepresentativesOver (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    Set (S.G E) :=
  {γ : S.G E | γ ∈ T ∩ S.termsOver c s c' ∧ S.Agrees s ∧ S.IsNearRepresentativeAtCellRank c c' γ}

variable {S c}

omit [HasPrimitiveRoot5040 E] in
/-- If the rational element `γ` lies in some cell `j` (`S.HasCellRank j γ`:
`New.NormOnePairOccursFrom` `j` holds, the leading minor `D_j` of `S.frameProducts γ` is nonzero,
and `S.termDisc γ ≠ 0` exactly for `j = ϱ + 1`), then it lies in the cell of the index
`S.cellRank γ` chosen among these `j`. -/
lemma HasCellRank.hasCellRank_cellRank {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    (h : S.HasCellRank j γ) : S.HasCellRank (S.cellRank γ) γ :=
  Classical.epsilon_spec (p := fun i : Fin (𝔰.ϱ + 2) ↦ S.HasCellRank i γ) ⟨j, h⟩

omit [HasPrimitiveRoot5040 E] in
/-- If the rational element `γ` lies in the cell `j` (`S.HasCellRank j γ`), then the index
`S.cellRank γ`, chosen among all cells that contain `γ`, is `j`, as there is at most one. -/
lemma HasCellRank.cellRank_eq {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} (h : S.HasCellRank j γ) :
    S.cellRank γ = j :=
  h.hasCellRank_cellRank.unique h

omit [HasPrimitiveRoot5040 E] in
/-- Vectors of `Λ ∩ X₀`, for the lattice `Λ` of the class `c` in the definite space `X₀`, have
integral products. Here `S.classCoordX₀ c` changes from an orthonormal basis of `X₀` to the
coordinates of `Λ`, and integral means with entries in the ring `Ô E` of integral elements of the
finite adeles `𝔸f E`. -/
lemma isIntMatrix_conjTranspose_mul_of_classCoordX₀ {σ τ : Type} {m : Matrix 𝔰.κ σ (𝔸f E)}
    {m' : Matrix 𝔰.κ τ (𝔸f E)} (hm : IsIntMatrix (Ô E) (S.classCoordX₀ c * m))
    (hm' : IsIntMatrix (Ô E) (S.classCoordX₀ c * m')) : IsIntMatrix (Ô E) (mᴴ * m') := by
  -- The basis is orthonormal for the integral Gram matrix of the lattice.
  have h_gram : mᴴ * m' =
      (S.classCoordX₀ c * m)ᴴ * S.latticeMiddle (𝔸f E) * (S.classCoordX₀ c * m') :=
    calc mᴴ * m'
      _ = mᴴ * ((S.classCoordX₀ c)ᴴ * S.latticeMiddle (𝔸f E) * S.classCoordX₀ c) * m' := by
        rw [gram_classCoordX₀, Matrix.mul_one]
      _ = _ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h_gram]
  exact (hm.conjTranspose.mul S.isUnimodular_latticeMiddle.isIntMatrix).mul hm'

/-- For a subspace `V` of the definite space `X₀` and the lattice `Λ` of the class `c`, the real
number `S.latticeDisc c V` is at least `1`. It is the square root of the generalised index
(`New.genIndex`) of the Gram determinant of a basis of `Λ ∩ V` over `Ô E`: for an integral
determinant this is the square root of the norm of the ideal that it generates, which is at least
`1`. -/
lemma one_le_latticeDisc (V : Submodule E (𝔰.κ → E)) : 1 ≤ S.latticeDisc c V :=
  one_le_sublatticeDiscriminant (S.gram_classCoordX₀ c) V
    fun _m hm ↦ isIntMatrix_conjTranspose_mul_of_classCoordX₀ hm hm

end New.Filling

end

end GrhPort0

-- New.Spanning.RemainingTerms.FrameParts
section GrhPort1

/-!
# The part in `X₀` of a frame, moves, and lifts of a lattice

The lemmas that are used to count, round by round, the frames over a lattice `L ⊆ Λ ∩ X₀`, where `Λ`
is the lattice of a class. A move is a unipotent element of the congruence level `M` that fixes the
standard frame. For a term, `Ξ₀` consists of the first `ϱ` rows of the matrix of products, and `δ`
is the leading minor of that matrix whose order is the cell rank of the term.

Notions from other files:
* The frame is `e₁, …, e_ϱ, z`, `A` is the isotropic space spanned by the `e_i`, and `X₀` is the
  space with the indices `𝔰.κ`; `frameMiddle` takes the coordinates in `X₀ ⊕ Ez` of a frame.
* `frameProducts γ` is the matrix of products of the frame with its image under `γ`.
* `translateByClassReps c c' γ` is `h_c⁻¹ γ h_c'`, and `γ ∈ termsOver c s c'` says that it
  stabilises the standard lattice and has the reduction `s`.
* `classCoordX₀ c` gives the coordinates of vectors of `X₀` in the lattice `Λ` of the class `c`;
  `classLatticeX₀ c` is `Λ ∩ X₀`.
* `termLattice c c' γ` consists of the vectors `v` of `Λ ∩ X₀` such that some vector of
  `v + M (Λ ∩ A)` is orthogonal to the frame of `γ`.

## Main definitions and results

* `New.Filling.exists_framePartX₀_mul_eq_sub_smul`: every row `η` of vectors of `Λ ∩ X₀` gives a
  move, which subtracts `M η Ξ₀` from the part in `X₀` of a frame.
* `New.Filling.exists_isLift`, `New.Filling.exists_conjTranspose_mul_eq_of_row_mem`: if `L` lies in
  the lattice of a term, it lifts linearly to vectors orthogonal to the frame; two lifts in one
  coset of the products with vectors of `L` differ by the products with a rational row `η`.
* `New.Filling.complementLattice`: the lattice `P = Λ ∩ X₀ ∩ L^⊥`, which has the corank of `L` as
  its rank.
* `New.Filling.HasCellRank.exists_framePartX₀_sub_eq`: parts in `X₀` that are congruent modulo
  `M δ` differ by `M η Ξ₀`.
-/

namespace New.Filling

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E]

/-! ## Matrices and lattices over the finite adeles -/

lemma finAdeleMatrix_mul {l m n : Type} [Fintype m] (A : Matrix l m E) (B : Matrix m n E) :
    finAdeleMatrix (A * B) = finAdeleMatrix A * finAdeleMatrix B :=
  Matrix.map_mul (f := algebraMap E (𝔸f E))

lemma finAdeleMatrix_add {m n : Type} (A B : Matrix m n E) :
    finAdeleMatrix (A + B) = finAdeleMatrix A + finAdeleMatrix B :=
  Matrix.map_add _ (map_add (algebraMap E (𝔸f E))) A B

/-- A linear system `M w = T` over `E` that has a solution `s` over the finite adeles
(`finAdeleMatrix` reads a rational matrix there) has rational solutions near `s`: every open set
that contains `s` contains one. -/
lemma exists_mul_eq_of_finAdeleMatrix_mul_eq {m n ι : Type} [Fintype m] [Fintype n]
    {M : Matrix m n E}
    {T : Matrix m ι E} {U : Set (Matrix n ι (𝔸f E))} (hU : IsOpen U) {s : Matrix n ι (𝔸f E)}
    (hs : s ∈ U) (h_solves : finAdeleMatrix M * s = finAdeleMatrix T) :
    ∃ w : Matrix n ι E, finAdeleMatrix w ∈ U ∧ M * w = T := by
  -- Take a basis `y` of the kernel of `M` and write `1 = y e + b M`. The solutions are the matrices
  -- `y t + b T`, and `t` can be approximated by a rational matrix.
  classical
  let d : ℕ := finrank E M.mulVecLin.ker
  obtain ⟨y, -, hy⟩ : ∃ y : Matrix n (Fin d) E, HasLeftInv y ∧ colSpan y = M.mulVecLin.ker :=
    exists_hasLeftInv_colSpan_eq M.mulVecLin.ker
  obtain ⟨e, b, h_one⟩ : ∃ (e : Matrix (Fin d) n E) (b : Matrix n m E), y * e + b * M = 1 :=
    exists_mul_add_mul_eq_one hy.ge
  have h_ker : M * y = 0 := mul_eq_zero_of_colSpan_le_ker hy.le
  have h_split : finAdeleMatrix y * (finAdeleMatrix e * s) + finAdeleMatrix (b * T) = s :=
    calc finAdeleMatrix y * (finAdeleMatrix e * s) + finAdeleMatrix (b * T)
        = finAdeleMatrix (y * e + b * M) * s := by
          rw [finAdeleMatrix_mul b T, ← h_solves]
          simp [finAdeleMatrix_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = s := by simp [h_one]
  have h_special : M * (b * T) = T := by
    apply Matrix.map_injective (algebraMap E (𝔸f E)).injective
    calc finAdeleMatrix (M * (b * T))
        = finAdeleMatrix M *
          (finAdeleMatrix y * (finAdeleMatrix e * s) + finAdeleMatrix (b * T)) := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc (finAdeleMatrix M), ← finAdeleMatrix_mul,
            ← finAdeleMatrix_mul, h_ker]
          simp
      _ = finAdeleMatrix T := by rw [h_split, h_solves]
  let V : Set (Matrix (Fin d) ι (𝔸f E)) := {t | finAdeleMatrix y * t + finAdeleMatrix (b * T) ∈ U}
  have h_mem : finAdeleMatrix e * s ∈ V := by rwa [Set.mem_ofPred_eq, h_split]
  have h_dense : DenseRange (finAdeleMatrix : Matrix (Fin d) ι E → Matrix (Fin d) ι (𝔸f E)) :=
    .piMap fun _ ↦ .piMap fun _ ↦ denseRange_algebraMap_finAdele
  obtain ⟨t, ht⟩ : ∃ t : Matrix (Fin d) ι E, finAdeleMatrix t ∈ V :=
    h_dense.exists_mem_open (hU.preimage (by fun_prop)) ⟨finAdeleMatrix e * s, h_mem⟩
  refine ⟨y * t + b * T, ?_, ?_⟩
  · rwa [finAdeleMatrix_add, finAdeleMatrix_mul]
  · rw [Matrix.mul_add, ← Matrix.mul_assoc, h_ker, Matrix.zero_mul, zero_add, h_special]

/-- A matrix whose columns lie in the column lattice of `ξ` is `ξ` times an integral matrix. -/
lemma exists_isIntMatrix_mul_eq_of_col_mem {σ τ ι : Type} [Fintype ι] {M : Matrix σ τ (𝔸f E)}
    {ξ : Matrix σ ι (𝔸f E)} (h_col : ∀ j : τ, M.col j ∈ colLattice (Ô E) ξ) :
    ∃ W : Matrix ι τ (𝔸f E), IsIntMatrix (Ô E) W ∧ ξ * W = M := by
  obtain ⟨w, hw⟩ : ∃ w : τ → ι → 𝔸f E, ∀ j : τ, w j ∈ intVectors (Ô E) ι ∧ ξ *ᵥ w j = M.col j :=
    Classical.skolem.1 h_col
  exact ⟨(of w)ᵀ, fun i j ↦ (hw j).left i, Matrix.ext fun i j ↦ congrFun (hw j).right i⟩

/-- Scaling a matrix by an idele scales the lattice spanned by its columns. -/
lemma colLattice_smul {σ ι : Type} [Fintype ι] (a : (𝔸f E)ˣ) (M : Matrix σ ι (𝔸f E)) :
    colLattice (Ô E) (a • M) = a • colLattice (Ô E) M := by
  ext w
  simp [colLattice, Submodule.mem_smul_pointwise_iff_exists, Units.smul_def]

/-- Multiplication by an adelic matrix with a left inverse is injective. -/
lemma injective_restrictScalars_mulVecLin {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]
    {m : Matrix κ τ (𝔸f E)} {l : Matrix τ κ (𝔸f E)} (hl : l * m = 1) :
    Function.Injective (m.mulVecLin.restrictScalars (Ô E)) :=
  Function.LeftInverse.injective (g := l.mulVec) fun v ↦ by simp [hl]

/-- Let the idele `d` be the nonzero number `δ`. If the columns of the rational matrix `v` lie in
`d` times the lattice of the vectors that `H` makes integral, then `H` makes `δ⁻¹ v` integral. -/
lemma isIntMatrix_mul_finAdeleMatrix_inv_smul {σ κ n : Type} [Fintype κ] {H : Matrix σ κ (𝔸f E)}
    {v : Matrix κ n E} {δ : E} (hδ : δ ≠ 0) {d : (𝔸f E)ˣ} (hd : d.val = δ)
    (h_mem : ∀ i : n, ((↑) : E → 𝔸f E) ∘ v.col i ∈ d • preimageLattice (Ô E) H) :
    IsIntMatrix (Ô E) (H * finAdeleMatrix (δ⁻¹ • v)) := by
  intro r i
  obtain ⟨x, hx, h_multiple⟩ := h_mem i
  have h_col : (finAdeleMatrix (δ⁻¹ • v)).col i = x := by
    funext a
    have h_entry : d.val * x a = v a i := congrFun h_multiple a
    change ((δ⁻¹ * v a i : E) : 𝔸f E) = x a
    rw [map_mul, ← h_entry, hd, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hδ, map_one, one_mul]
  change (H *ᵥ (finAdeleMatrix (δ⁻¹ • v)).col i) r ∈ Ô E
  rw [h_col]
  exact hx r

variable [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- Let `m` have a left inverse, and let `A` be invertible over the finite adeles, with integral
entries. Then the lattice spanned by the columns of `m A` has index `[det A]`, the generalised
index, in the lattice spanned by the columns of `m`. -/
lemma submoduleIndex_colLattice_mul {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]
    {m : Matrix κ τ (𝔸f E)} (hm : HasLeftInv m) {A : GL τ (𝔸f E)} (hA : IsIntMatrix (Ô E) A.val) :
    submoduleIndex (colLattice (Ô E) (m * A.val)) (colLattice (Ô E) m) = genIndex A.val.det := by
  obtain ⟨l, hl⟩ := hm
  have h_inj : Function.Injective (m.mulVecLin.restrictScalars (Ô E)).toAddMonoidHom :=
    injective_restrictScalars_mulVecLin hl
  have h_unfold : colLattice (Ô E) m =
      (intVectors (Ô E) τ).map (m.mulVecLin.restrictScalars (Ô E)) := rfl
  rw [← submoduleIndex_colLattice_intVectors hA, colLattice_mul, h_unfold, submoduleIndex,
    Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup]
  exact congrArg Nat.cast (AddSubgroup.relIndex_map_map_of_injective _ _ h_inj)

/-- Let the columns of the rational matrix `y` be independent, and let `L` be the lattice with the
basis `B = y a`, where `Bᴴ B` is integral. The rows of the products of `B` with the vectors of `L`
are the integral combinations of the rows of `Bᴴ B`. Their index among all integral rows, that is
the index of `L` in its dual lattice, is the square of `discriminant r L`, which is by definition
the square root of the generalised index of the Gram determinant `det (Bᴴ B)`. -/
lemma submoduleIndex_colLattice_gram_transpose {κ : Type} [Fintype κ] [DecidableEq κ] {r : ℕ}
    {y : Matrix κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E))
    (h_int : IsIntMatrix (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))) :
    (submoduleIndex (colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ)
        (intVectors (Ô E) (Fin r)) : ℝ) =
      discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 := by
  have h_disc_pos : 0 < discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) :=
    IsLatticeOfRank.discriminant_pos ⟨y, a, hy, rfl⟩
  rw [discriminant_colLattice hy] at h_disc_pos ⊢
  set Γ : Matrix (Fin r) (Fin r) (𝔸f E) := (finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val)
  have h_pos : 0 < genIndex Γ.det := Real.sqrt_pos.1 h_disc_pos
  obtain ⟨G, hG⟩ : IsUnit Γᵀ := (isUnit_transpose Γ).2
    ((isUnit_iff_isUnit_det Γ).2 (genIndex.apply_ne_zero_iff.1 h_pos.ne'))
  have hG_int : IsIntMatrix (Ô E) G.val := by
    rw [hG]
    exact h_int.transpose
  rw [Real.sq_sqrt h_pos.le, ← hG, submoduleIndex_colLattice_intVectors hG_int, hG, det_transpose]

section Saturated

variable {κ P : Type} [Fintype κ] [DecidableEq κ] [Fintype P] {H' : Matrix κ P (𝔸f E)}
  {H : Matrix P κ (𝔸f E)}

/-- Let the adelic matrix `H` have a left inverse. A rational vector of the subspace `V` that `H`
makes integral lies in the saturated lattice of `V`, the lattice of the vectors in the adelic span
of `V` that `H` makes integral. -/
lemma coe_mem_saturatedLattice (h_inv : H' * H = 1) {V : Submodule E (κ → E)} {v : κ → E}
    (hv : v ∈ V) (hv_int : ((↑) : E → 𝔸f E) ∘ v ∈ preimageLattice (Ô E) H) :
    ((↑) : E → 𝔸f E) ∘ v ∈ saturatedLattice h_inv V := by
  classical
  -- The vector has coordinates `s` in the basis `m` of the saturated lattice. They are integral,
  -- since `H m` has an integral left inverse `p`.
  let m : Matrix κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis h_inv V).val
  obtain ⟨⟨-, p, hp_int, hp⟩, y, a, -, hy, hm⟩ : IsPrimitiveMatrix (Ô E) (H * m) ∧
      ∃ᵉ (y : Matrix κ (Fin (finrank E V)) E) (a : GL (Fin (finrank E V)) (𝔸f E)),
        HasLeftInv y ∧ colSpan y = V ∧ m = finAdeleMatrix y * a.val :=
    (sublatticeBasis h_inv V).property
  obtain ⟨t, rfl⟩ : ∃ t : Fin (finrank E V) → E, y *ᵥ t = v := hy.ge hv
  obtain ⟨s, hs⟩ : ∃ s : Fin (finrank E V) → 𝔸f E, m *ᵥ s = ((↑) : E → 𝔸f E) ∘ (y *ᵥ t) :=
    ⟨a⁻¹.val *ᵥ (((↑) : E → 𝔸f E) ∘ t), funext fun i ↦ by
      simp [hm, Matrix.mul_assoc, (algebraMap E (𝔸f E)).map_mulVec]⟩
  have hs_int : p *ᵥ H *ᵥ m *ᵥ s ∈ intVectors (Ô E) (Fin (finrank E V)) := by
    rw [hs]
    exact hp_int.mulVec hv_int
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hp, one_mulVec] at hs_int
  exact ⟨s, hs_int, hs⟩

/-- Let the adelic matrix `H` have the left inverse `H'`, and let `Λ` be the saturated lattice of
the subspace `V`, the lattice of the vectors in the adelic span of `V` that `H` makes integral. For
a finite idele `d` in `Ô`, the index of `d Λ` in `Λ` as additive groups is `[d] ^ dim V`. Here
`[d] = genIndex d` is the generalised index, the inverse of the factor by which `d` scales Haar
measure on the finite adeles. -/
lemma submoduleIndex_smul_saturatedLattice (h_inv : H' * H = 1) (V : Submodule E (κ → E))
    {d : (𝔸f E)ˣ} (hd : d.val ∈ Ô E) :
    (submoduleIndex (d • saturatedLattice h_inv V) (saturatedLattice h_inv V) : ℝ) =
      genIndex d.val ^ finrank E V := by
  -- If `m` is the basis of `Λ`, then `d Λ` has the basis `m A`, with `A` the scalar matrix of `d`.
  let m : Matrix κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis h_inv V).val
  let A : GL (Fin (finrank E V)) (𝔸f E) := d • 1
  obtain ⟨p, -, hp : p * (H * m) = 1⟩ := (isPrimitiveMatrix_mul_sublatticeBasis h_inv V).right
  have hm : HasLeftInv m := ⟨p * H, by rw [Matrix.mul_assoc, hp]⟩
  have hA : A.val = d.val • 1 := rfl
  have h_basis : d • saturatedLattice h_inv V = colLattice (Ô E) (m * A.val) := by
    rw [hA, Matrix.mul_smul, Matrix.mul_one, saturatedLattice, ← colLattice_smul, Units.smul_def]
  calc (submoduleIndex (d • saturatedLattice h_inv V) (saturatedLattice h_inv V) : ℝ)
      = genIndex A.val.det := by
        rw [h_basis]
        exact submoduleIndex_colLattice_mul hm (.smul hd .one)
    _ = genIndex d.val ^ finrank E V := by simp [hA]

end Saturated

/-! ## The part in `X₀` of a frame, and moves -/

/-- The part in `X₀` of the frame of `γ`: the coordinates at the indices `𝔰.κ` of the images of the
frame vectors. -/
def framePartX₀ (γ : S.G E) : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := (frameMiddle γ.val.val).toRows₁

omit [HasPrimitiveRoot5040 E] in
/-- The product of an isotropic frame vector with the image of a frame vector is the coordinate of
the image at the dual isotropic vector. -/
lemma frameProducts_castSucc_apply (γ : S.G E) (i : Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)) :
    S.frameProducts γ i.castSucc a = γ.val.val (.inr (.inr i)) (𝔰.besselFrame a) := by
  simp [frameGram, Matrix.mul_apply]

omit [HasPrimitiveRoot5040 E] in
/-- The product of `z` with the image of a frame vector is `-N` times the coordinate of the image
along `z`. -/
lemma frameProducts_top_apply (γ : S.G E) (a : Fin (𝔰.ϱ + 1)) :
    S.frameProducts γ 𝔰.top a = -(S.N : E) * γ.val.val 𝔰.z (𝔰.besselFrame a) := by
  simp [frameGram, Shape.Form.splitGram, Shape.middleGram, Matrix.mul_apply]

omit [HasPrimitiveRoot5040 E] in
/-- Two frames with the same products and the same part in `X₀` agree outside the isotropic
space. -/
lemma apply_inr_besselFrame_eq {γ γ' : S.G E} (hZ : S.frameProducts γ' = S.frameProducts γ)
    (h_part : framePartX₀ γ' = framePartX₀ γ) (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)) :
    γ'.val (.inr i) (𝔰.besselFrame a) = γ.val (.inr i) (𝔰.besselFrame a) := by
  rcases i with (i | i) | i
  · exact congrFun₂ h_part i a
  · simpa [frameProducts_top_apply, S.N_prime.ne_zero] using congrFun₂ hZ 𝔰.top a
  · simpa [frameProducts_castSucc_apply] using congrFun₂ hZ i.castSucc a

/-- Let `E` contain a primitive 5040th root of unity, let `S` be a filling of shape `𝔰` with the
congruence level `M = S.M`, and let the `ϱ` columns of `η` be rational vectors of `Λ ∩ X₀`. Then
there is a move `u`, that is, a rational unipotent element of level `M` for `Λ` that fixes the
standard frame, with the following property. For every `γ`, the coordinates in `X₀` of the frame of
`u γ` (`framePartX₀`) are those of the frame of `γ` minus `M η Ξ₀`. -/
lemma exists_framePartX₀_mul_eq_sub_smul (c : S.Classes) {η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E}
    (hη : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η)) :
    ∃ u ∈ S.classUnipotent₀ c, ∀ γ : S.G E,
      framePartX₀ (u * γ) = framePartX₀ γ - (S.M : E) •
        (η * isotropicRows (S.frameProducts γ)) := by
  -- The Eichler map made from `η` fixes the standard frame, as `η` is orthogonal to it.
  let v : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) E := fromRows 0 ((η.fromRows 0).fromRows 0)
  let x : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) E := inclMatrix E Sum.inl
  have hv_int : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix v) := by
    simpa [v, classCoord_eq_fromBlocks, IsIntMatrix, Matrix.mul_apply] using hη
  have hv_frame (b : Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)) :
      (vᴴ * S.ratGram) b (𝔰.besselFrame a) = 0 := by
    cases a using Fin.lastCases <;> simp [v, Shape.Form.splitGram, Shape.middleGram, Matrix.mul_apply]
  obtain ⟨u, -, hu, τ, hu_eq⟩ : ∃ u ∈ S.classUnipotent c,
      ((∀ (b : Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)), (vᴴ * S.ratGram) b (𝔰.besselFrame a) = 0) →
        u ∈ S.classUnipotent₀ c) ∧
      ∃ τ : E, u.val.val = 1 + (S.M : E) •
        (x * (vᴴ * S.ratGram) - (v + x * (τ • (vᴴ * S.ratGram * v) - 0)) * (xᴴ * S.ratGram)) :=
    S.exists_mem_classUnipotent_eq_one_add_smul c id v 0 (by simp [v]) (by simp) hv_int
      (by simp [IsIntMatrix]) rfl
  refine ⟨u, hu hv_frame, fun γ ↦ Matrix.ext fun i b ↦ ?_⟩
  -- In the coordinates of `X₀` the rows of `x` vanish, and those of `v` are those of `η`.
  change (u.val.val * frameImage γ.val.val) (𝔰.indexX₀ i) b =
    (framePartX₀ γ - (S.M : E) • (η * isotropicRows (S.frameProducts γ))) i b
  have h_products :
      xᴴ * (S.ratGram * frameImage γ.val.val) = isotropicRows (S.frameProducts γ) := by
    rw [← Matrix.mul_assoc, inclMatrix_conjTranspose_mul_frameImage]
  simp only [hu_eq, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.one_mul, h_products]
  simp [x, v, framePartX₀, frameMiddle, inclMatrix, Matrix.mul_apply, sub_eq_add_neg]

omit [HasPrimitiveRoot5040 E] in
/-- The middle part of the frame of the translate by class representatives `h_c⁻¹ γ h_c'`, in the
coordinates of the lattice of the class `c`: the part in `X₀` is carried over by `S.classCoordX₀ c`,
and the part along `z` stays. -/
lemma frameMiddle_translateByClassReps (c c' : S.Classes) (γ : S.G E) :
    frameMiddle (S.translateByClassReps c c' γ).val.val =
      (S.classCoordX₀ c).fromCols (fromRows 0 (1 : Matrix Unit Unit (𝔸f E))) *
        finAdeleMatrix (frameMiddle γ.val.val) := by
  refine Matrix.ext fun i b ↦ ?_
  simp [frameMiddle, frameImage_translateByClassReps, classCoord_eq_fromBlocks, Matrix.mul_apply]

omit [HasPrimitiveRoot5040 E] in
/-- The `frameMiddle` of the translate gives the coordinates in `X₀ ⊕ Ez` of the image of the frame
under `γ`, in the basis of the lattice `h_c Λ₀` of `c`. Take the products of these vectors with the
columns of `S.classCoordX₀ c`, using the Gram matrix `S.latticeMiddle (𝔸f E)` of `X₀ ⊕ Ez` in the
lattice basis. They equal the conjugate transpose of `framePartX₀ γ`, the coordinates in `X₀` of
that image, embedded in the finite adeles. -/
lemma frameMiddle_translateByClassReps_mul_classCoordX₀ (c c' : S.Classes) (γ : S.G E) :
    (frameMiddle (S.translateByClassReps c c' γ).val.val)ᴴ * S.latticeMiddle (𝔸f E) *
        S.classCoordX₀ c =
      (finAdeleMatrix (framePartX₀ γ))ᴴ := by
  -- The basis of `X₀` is orthonormal and orthogonal to `z`.
  have h_gram : ((S.classCoordX₀ c).fromCols (fromRows 0 (1 : Matrix Unit Unit (𝔸f E))))ᴴ *
      S.latticeMiddle (𝔸f E) * S.classCoordX₀ c = (S.ratMiddle (𝔸f E)).toCols₁ := by
    refine Matrix.ext fun i k ↦ ?_
    have h_entry : ((S.classCoord c)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * S.classCoord c)
        (.inr (.inl i)) (𝔰.indexX₀ k) =
          (S.ratMiddle (𝔸f E)).splitGram (.inr (.inl i)) (𝔰.indexX₀ k) :=
      congrFun₂ (classCoord_conj_splitGram c) _ _
    simpa [classCoord_eq_fromBlocks, splitGram, fromBlocks_conjTranspose, fromBlocks_multiply] using
      h_entry
  rw [frameMiddle_translateByClassReps, conjTranspose_mul,
    Matrix.mul_assoc _ _ (S.latticeMiddle (𝔸f E)),
    Matrix.mul_assoc, h_gram]
  refine Matrix.ext fun b k ↦ ?_
  simp [framePartX₀, middleGram, Matrix.mul_apply, Matrix.one_apply]

omit [HasPrimitiveRoot5040 E] in
/-- Let `Λ` be the lattice of the class `c`. The parts in `X₀` of two frames of terms over `c` with
the same matrix of products differ by vectors of `Λ ∩ X₀`. -/
lemma col_framePartX₀_sub_mem {c c' c'' : S.Classes} {s s' : S.ResidueGL} {γ γ' : S.G E}
    (h_over : γ ∈ S.termsOver c s c') (h_over' : γ' ∈ S.termsOver c s' c'')
    (hZ : S.frameProducts γ' = S.frameProducts γ) (i : Fin (𝔰.ϱ + 1)) :
    ((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i ∈ S.classLatticeX₀ c := by
  -- Both frames lie in `Λ`, and they have the same part along `z`.
  have hz_eq : γ'.val.val 𝔰.z (𝔰.besselFrame i) = γ.val.val 𝔰.z (𝔰.besselFrame i) := by
    simpa [frameProducts_top_apply, S.N_prime.ne_zero] using congrFun₂ hZ 𝔰.top i
  intro k
  have h_entry : (S.classCoordX₀ c *ᵥ ((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i) k =
      frameMiddle (S.translateByClassReps c c'' γ').val.val k i -
        frameMiddle (S.translateByClassReps c c' γ).val.val k i := by
    rw [frameMiddle_translateByClassReps, frameMiddle_translateByClassReps]
    simp [framePartX₀, hz_eq, Matrix.mul_apply, mulVec, dotProduct, mul_sub]
  change (S.classCoordX₀ c *ᵥ ((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i) k ∈ Ô E
  rw [h_entry]
  exact sub_mem (termsOver.isIntMatrix_translateByClassReps h_over' _ _)
    (termsOver.isIntMatrix_translateByClassReps h_over _ _)

/-! ## Lifts of a lattice -/

/-- Let `L` be the lattice with the basis `y a`, where `y` is rational and `a` is adelic, let
`e_1, …, e_ϱ` be the basis of the isotropic space `A` and of the lattice `Λ ∩ A`, and let `M = S.M`.
The matrix `w` gives a linear map from `L` to `M (Λ ∩ A)`, namely `y t ↦ M ∑ e_i (w t)_i`, such that
each vector of `L` plus its image is orthogonal to the frame of `γ`. -/
structure IsLift {r : ℕ} (γ : S.G E) (y : Matrix 𝔰.κ (Fin r) E) (a : GL (Fin r) (𝔸f E))
    (w : Matrix (Fin 𝔰.ϱ) (Fin r) E) : Prop where
  /-- The map takes the basis `y a` into `M (Λ ∩ A)`. -/
  isIntMatrix : IsIntMatrix (Ô E) (finAdeleMatrix w * a.val)
  /-- The lifted vectors are orthogonal to the frame of `γ`. -/
  orthogonal : (framePartX₀ γ)ᴴ * y + (S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * w) = 0

omit [HasPrimitiveRoot5040 E] in
/-- The lattice `L_γ = S.termLattice c c' γ` consists of the vectors `v` of `Λ ∩ X₀` such that some
vector of `v + M (Λ ∩ A)` is orthogonal to the frame of `γ`. If the lattice spanned by the columns
of `y a` lies in `L_γ`, then it has a rational lift: a linear map to `M (Λ ∩ A)`, given by a
rational matrix `w`, such that each vector plus its image is orthogonal to the frame of `γ`. -/
lemma exists_isLift {c c' : S.Classes} {γ : S.G E} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {a : GL (Fin r) (𝔸f E)}
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.termLattice c c' γ) :
    ∃ w : Matrix (Fin 𝔰.ϱ) (Fin r) E, IsLift γ y a w := by
  -- By the definition of `L_γ`, each vector of the basis `y a` has a lift over the finite adeles.
  let lift : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) E := (S.M : E) • (isotropicRows (S.frameProducts γ))ᴴ
  obtain ⟨W, hW_int, hW⟩ : ∃ W : Matrix (Fin 𝔰.ϱ) (Fin r) (𝔸f E), IsIntMatrix (Ô E) W ∧
      finAdeleMatrix lift * W =
        (finAdeleMatrix (framePartX₀ γ))ᴴ * (finAdeleMatrix y * a.val) := by
    refine exists_isIntMatrix_mul_eq_of_col_mem fun k ↦ ?_
    have h_lift : finAdeleMatrix lift =
        S.ideleM • (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ := by
      ext b i
      simp [lift, Units.smul_def, ideleM_val]
    obtain ⟨-, h_mem⟩ := h_le (col_mem_colLattice k)
    rwa [frameGram_translateByClassReps, frameMiddle_translateByClassReps_mul_classCoordX₀,
      ← colLattice_smul, ← h_lift] at h_mem
  -- The lifts solve a rational linear system, so there is a rational one near `-W a⁻¹`.
  obtain ⟨w, hw_int, hw⟩ : ∃ w : Matrix (Fin 𝔰.ϱ) (Fin r) E,
      IsIntMatrix (Ô E) (finAdeleMatrix w * a.val) ∧ lift * w = -((framePartX₀ γ)ᴴ * y) := by
    refine exists_mul_eq_of_finAdeleMatrix_mul_eq (U := {s | IsIntMatrix (Ô E) (s * a.val)})
      (isOpen_Ô.matrix.preimage (by fun_prop)) (s := -(W * a⁻¹.val))
      (by simpa [Matrix.mul_assoc] using hW_int.neg) ?_
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, hW]
    simp [Matrix.mul_assoc, finAdeleMatrix_conjTranspose, Matrix.map_neg]
  exact ⟨w, hw_int, by rw [← Matrix.smul_mul, hw, add_neg_cancel]⟩

/-- Let `E` contain a primitive 5040th root of unity. Let `L ⊆ Λ ∩ X₀` have the basis `B = y a`,
where `Λ` is the lattice of the class `c` and the columns of `y` are independent. The lattice
spanned by the rows of `Bᴴ B` has the index `(disc L) ^ 2` in the integral rows: this is the index
of `L` in its dual. -/
lemma submoduleIndex_gram_eq_discriminant_sq {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {a : GL (Fin r) (𝔸f E)} (hy : HasLeftInv y)
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c) :
    (submoduleIndex (colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ)
        (intVectors (Ô E) (Fin r)) : ℝ) =
      discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 := by
  have h_int : IsIntMatrix (Ô E) (S.classCoordX₀ c * (finAdeleMatrix y * a.val)) :=
    colLattice_le_preimageLattice_iff.1 h_le
  exact submoduleIndex_colLattice_gram_transpose hy a
    (isIntMatrix_conjTranspose_mul_of_classCoordX₀ h_int h_int)

omit [HasPrimitiveRoot5040 E] in
/-- Let `Λ` be the lattice of the class `c`, and let `L ⊆ Λ ∩ X₀` have the basis `m = y a`, where
the columns of the rational matrix `y` are independent. Let `w` be a rational matrix such that each
row of `w a` is an integral combination of the rows of the Gram matrix `mᴴ m`; that is, the map
`y t ↦ w t` is given by products with vectors of `L` over the finite adeles. Then it is given by the
products with a row `η` of rational vectors of `Λ ∩ X₀`. -/
lemma exists_conjTranspose_mul_eq_of_row_mem {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {a : GL (Fin r) (𝔸f E)} {w : Matrix (Fin 𝔰.ϱ) (Fin r) E} (hy : HasLeftInv y)
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_rows : ∀ i : Fin 𝔰.ϱ, (finAdeleMatrix w * a.val) i ∈
      colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ) :
    ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E,
      IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η) ∧ ηᴴ * y = w := by
  -- The row `η = y (yᴴ y)⁻¹ wᴴ` is rational and has the products `w`. If `w a = tᴴ mᴴ m` with `t`
  -- integral, then `η = m t` over the finite adeles, so `η` lies in `L`.
  let m : Matrix 𝔰.κ (Fin r) (𝔸f E) := finAdeleMatrix y * a.val
  have h_unit : IsUnit (yᴴ * y).det := (det_gram_ne_zero hy).isUnit
  obtain ⟨T, hT_int, hT⟩ : ∃ T : Matrix (Fin r) (Fin 𝔰.ϱ) (𝔸f E),
      IsIntMatrix (Ô E) T ∧ (mᴴ * m)ᵀ * T = (finAdeleMatrix w * a.val)ᵀ :=
    exists_isIntMatrix_mul_eq_of_col_mem h_rows
  let t : Matrix (Fin r) (Fin 𝔰.ϱ) (𝔸f E) := Tᵀᴴ
  have h_products : finAdeleMatrix w = (m * t)ᴴ * finAdeleMatrix y := by
    refine a.val.mul_left_inj_of_invertible.1 ?_
    rw [← transpose_transpose (finAdeleMatrix w * a.val), ← hT, transpose_mul, transpose_transpose,
      conjTranspose_mul m, conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc]
  let η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E := y * (yᴴ * y)⁻¹ * wᴴ
  have h_adelic : finAdeleMatrix η = m * t :=
    calc finAdeleMatrix η
        = finAdeleMatrix (y * (yᴴ * y)⁻¹) * ((finAdeleMatrix y)ᴴ * (m * t)) := by
          rw [finAdeleMatrix_mul, finAdeleMatrix_conjTranspose w, h_products, conjTranspose_mul,
            conjTranspose_conjTranspose]
      _ = finAdeleMatrix (y * ((yᴴ * y)⁻¹ * (yᴴ * y))) * a.val * t := by
        -- regroup, as `m = y a`
        simp only [m, Matrix.map_mul, finAdeleMatrix_conjTranspose, Matrix.mul_assoc]
      _ = m * t := by rw [nonsing_inv_mul _ h_unit, Matrix.mul_one]
  refine ⟨η, ?_, ?_⟩
  · rw [h_adelic, ← Matrix.mul_assoc]
    exact (colLattice_le_preimageLattice_iff.1 h_le).mul hT_int.transpose.conjTranspose
  · simp [η, conjTranspose_nonsing_inv, Matrix.mul_assoc, nonsing_inv_mul _ h_unit]

/-- Let `L ⊆ Λ ∩ X₀` have the basis `m = y a`, with `Λ` the lattice of the class `c` and the columns
of `y` independent. Let `M = S.M` be the congruence level, let `Ξ₀` be the first `ϱ` rows of the
matrix of products of the standard frame with its image under `γ`, and write `F(γ) = framePartX₀ γ`
for the coordinates in `X₀` of that image. Let `w` be a lift of `L` for `γ`: the matrix `w a` is
integral and `F(γ)ᴴ y + M Ξ₀ᴴ w = 0`. Let each row of `w' a - w a` be an integral combination of the
rows of `mᴴ m`. Then `F(u γ)ᴴ y = -M Ξ₀ᴴ w'` for some move `u ∈ S.classUnipotent₀ c`. -/
lemma IsLift.exists_conjTranspose_framePartX₀_mul_eq_neg {c : S.Classes} {r : ℕ}
    {y : Matrix 𝔰.κ (Fin r) E} {γ : S.G E} {a : GL (Fin r) (𝔸f E)}
    {w w' : Matrix (Fin 𝔰.ϱ) (Fin r) E}
    (hw : IsLift γ y a w) (hy : HasLeftInv y)
    (h_le : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_congr : ∀ i : Fin 𝔰.ϱ, (finAdeleMatrix w' * a.val) i - (finAdeleMatrix w * a.val) i ∈
      colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ) :
    ∃ u ∈ S.classUnipotent₀ c,
      (framePartX₀ (u * γ))ᴴ * y = -((S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * w')) := by
  have h_sub : finAdeleMatrix (w' - w) = finAdeleMatrix w' - finAdeleMatrix w :=
    Matrix.map_sub _ (map_sub (algebraMap E (𝔸f E))) w' w
  obtain ⟨η, hη, h_product⟩ : ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E,
      IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η) ∧ ηᴴ * y = w' - w := by
    refine exists_conjTranspose_mul_eq_of_row_mem hy h_le fun i ↦ ?_
    rw [h_sub, Matrix.sub_mul]
    exact h_congr i
  obtain ⟨u, hu, h_moved⟩ : ∃ u ∈ S.classUnipotent₀ c, ∀ γ : S.G E,
      framePartX₀ (u * γ) = framePartX₀ γ - (S.M : E) • (η * isotropicRows (S.frameProducts γ)) :=
    exists_framePartX₀_mul_eq_sub_smul c hη
  have h_orth : (framePartX₀ γ)ᴴ * y = -((S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * w)) :=
    eq_neg_of_add_eq_zero_left hw.orthogonal
  refine ⟨u, hu, ?_⟩
  calc (framePartX₀ (u * γ))ᴴ * y
      = (framePartX₀ γ)ᴴ * y - (S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * (ηᴴ * y)) := by
        simp [h_moved, Matrix.sub_mul, Matrix.mul_assoc]
    _ = -((S.M : E) • ((isotropicRows (S.frameProducts γ))ᴴ * w')) := by
        rw [h_orth, h_product, Matrix.mul_sub, smul_sub]
        abel

/-! ## The lattice orthogonal to `L` -/

/-- The lattice `P = Λ ∩ X₀ ∩ L^⊥`, where `Λ` is the lattice of the class `c` and the columns of `y`
span the same space as `L`. -/
noncomputable def complementLattice (S : Filling E 𝔰) {r : ℕ} (c : S.Classes)
    (y : Matrix 𝔰.κ (Fin r) E) : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
  saturatedLattice (S.gram_classCoordX₀ c) (LinearMap.ker yᴴ.mulVecLin)

/-- Let `Λ` be the lattice of the class `c`. A rational vector of `Λ ∩ X₀` that is orthogonal to the
columns of `y` lies in the lattice `P = complementLattice c y`. -/
lemma coe_mem_complementLattice {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E} {v : 𝔰.κ → E}
    (h_orthogonal : yᴴ *ᵥ v = 0) (hv : ((↑) : E → 𝔸f E) ∘ v ∈ S.classLatticeX₀ c) :
    ((↑) : E → 𝔸f E) ∘ v ∈ S.complementLattice c y :=
  coe_mem_saturatedLattice (S.gram_classCoordX₀ c) h_orthogonal hv

/-- Let `Λ` be the lattice of the class `c`, and let `P` be the lattice of the vectors of `Λ ∩ X₀`
orthogonal to the columns of `y`. If these `r` columns are independent and `r + l = k`, then `P` has
the rank `l`: for a finite idele `d` in `Ô`, the index of `d P` in `P` is `[d] ^ l`, where `[d]` is
the generalised index. -/
lemma submoduleIndex_smul_complementLattice {c : S.Classes} {r : ℕ} {y : Matrix 𝔰.κ (Fin r) E}
    {l : ℕ} (hy : HasLeftInv y) (h_rank : r + l = 𝔰.k) {d : (𝔸f E)ˣ} (hd : d.val ∈ Ô E) :
    (submoduleIndex (d • S.complementLattice c y) (S.complementLattice c y) : ℝ) =
      genIndex d.val ^ l := by
  rw [complementLattice, submoduleIndex_smul_saturatedLattice _ _ hd,
    finrank_ker_conjTranspose h_rank hy]

/-! ## Congruent parts in `X₀` -/

variable {c : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ γ' : S.G E}

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` and `γ'` have the same matrix `Z` of products of the standard frame with its image, and
the cell rank `j`. For `γ` this means, with `D_i` the leading minor of order `i` of `Z`: for some
`t` with `t star t = 1` and every index `a ≥ j`, the flags of the frame and of its image share a
vector with leading coefficients `t` and `1` at `a`; `D_j ≠ 0`; and
`S.termDisc γ = |D_{ϱ+1}|² - N² |D_ϱ|²`, with `N = S.N`, is nonzero exactly when `j = ϱ + 1`. Let
`Y` be the first `j` rows of `Z` completed by rows of `1`, and let `v` be the difference of the
coordinates in `X₀` of the two images of the frame. The last column and the columns `k ≥ j` of
`v Y⁻¹` have length below `1` under the complex embedding `Φ w` of every infinite place `w`, as each
is the difference of two vectors of squared length at most `1/5`. -/
lemma HasCellRank.sum_norm_sq_sub_mul_inv_lt_one (hγ : S.HasCellRank j γ)
    (hγ' : S.HasCellRank j γ') (hZ : S.frameProducts γ' = S.frameProducts γ) {k : Fin (𝔰.ϱ + 1)}
    (hk : j.val ≤ k.val ∨ k = 𝔰.top) (w : InfinitePlace E) :
    ∑ i : 𝔰.κ, ‖Φ w (((framePartX₀ γ' - framePartX₀ γ) *
      (paddedLeading j (S.frameProducts γ))⁻¹) i k)‖ ^ 2 < 1 := by
  let y (g : S.G E) (i : 𝔰.κ) : E :=
    (frameImage g.val.val *ᵥ (paddedLeading j (S.frameProducts γ))⁻¹.col k) (𝔰.indexX₀ i)
  have hk_top : k.val < j.val → k = 𝔰.top := fun h_lt ↦ hk.resolve_left h_lt.not_ge
  have h_short : 5 * ∑ i : 𝔰.κ, ‖Φ w (y γ i)‖ ^ 2 ≤ 1 :=
    (hγ.mulVec_eStar_eq_zero_and_sum_indexX₀_le k hk_top).right w
  have h_short' : 5 * ∑ i : 𝔰.κ, ‖Φ w (y γ' i)‖ ^ 2 ≤ 1 := by
    simpa only [y, hZ] using (hγ'.mulVec_eStar_eq_zero_and_sum_indexX₀_le k hk_top).right w
  have h_col (i : 𝔰.κ) : ((framePartX₀ γ' - framePartX₀ γ) *
      (paddedLeading j (S.frameProducts γ))⁻¹) i k = y γ' i - y γ i := by
    rw [Matrix.sub_mul]
    rfl
  calc ∑ i : 𝔰.κ, ‖Φ w (((framePartX₀ γ' - framePartX₀ γ) *
          (paddedLeading j (S.frameProducts γ))⁻¹) i k)‖ ^ 2
      = ∑ i : 𝔰.κ, ‖Φ w (y γ' i) - Φ w (y γ i)‖ ^ 2 := by simp only [h_col, map_sub]
    _ ≤ ∑ i : 𝔰.κ, 2 * (‖Φ w (y γ' i)‖ ^ 2 + ‖Φ w (y γ i)‖ ^ 2) := by
      grw [norm_sub_le, add_sq_le]
    _ < 1 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      linarith

/-- Let `E` contain a primitive 5040th root of unity, and let `S` have the congruence level
`M = S.M`. Let `γ` and `γ'` have the same integral matrix `Z = S.frameProducts γ` of products of the
standard frame with its image, with the leading minor `δ` of order `j`. Let both have the cell rank
`j`: the flags of the frame and of its image share vectors at all indices from `j` on, up to a
number of norm one, `δ ≠ 0`, and `S.termDisc`, formed from the last two leading minors of `Z`, is
nonzero exactly when `j = ϱ + 1`. Let the idele `d` be the number `M δ`. If the coordinates in `X₀`
of the images of the frame under `γ'` and `γ` (`framePartX₀`) are congruent modulo `d (Λ ∩ X₀)`,
with `Λ` the lattice of the class `c`, then they differ by `M η Ξ₀`, where the columns of `η` are
rational vectors of `Λ ∩ X₀` and `Ξ₀` consists of the first `ϱ` rows of `Z`. -/
lemma HasCellRank.exists_framePartX₀_sub_eq {d : (𝔸f E)ˣ} (hγ : S.HasCellRank j γ)
    (hγ' : S.HasCellRank j γ') (hZ : S.frameProducts γ' = S.frameProducts γ)
    (hd : d.val = ((S.M * leadingMinor (S.frameProducts γ) j : E) : 𝔸f E))
    (hZ_int : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (S.frameProducts γ a b))
    (h_congr : ∀ i : Fin (𝔰.ϱ + 1),
      ((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i ∈ d • S.classLatticeX₀ c) :
    ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E, IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η) ∧
      framePartX₀ γ' - framePartX₀ γ = (S.M : E) • (η * isotropicRows (S.frameProducts γ)) := by
  -- Let `v` be the difference and `Y` the first `j` rows of `Z` completed by rows of `1`. Then
  -- `v Y⁻¹ = M η'` with the columns of `η'` in `Λ ∩ X₀`. The last column and the columns `k ≥ j` of
  -- `M η'` are so short that they vanish.
  set Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeading j (S.frameProducts γ)
  set v : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := framePartX₀ γ' - framePartX₀ γ
  have hM_ne : (S.M : E) ≠ 0 := Nat.cast_ne_zero.2 (zero_lt_two.trans_le two_le_M).ne'
  have hδ : Y.det = leadingMinor (S.frameProducts γ) j := det_paddedLeading
  have h_det : Y.det ≠ 0 := hδ.trans_ne hγ.leadingMinor_ne_zero
  rw [← hδ] at hd
  let η' : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := (S.M * Y.det)⁻¹ • v * Y.adjugate
  have hη' : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η') := by
    rw [finAdeleMatrix_mul, ← Matrix.mul_assoc]
    exact (isIntMatrix_mul_finAdeleMatrix_inv_smul (mul_ne_zero hM_ne h_det) hd h_congr).mul
      (isIntMatrix_paddedLeading hZ_int).adjugate
  have h_inv : v * Y⁻¹ = (S.M : E) • η' := by
    simp only [η', Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_inv, mul_inv_cancel_left₀ hM_ne]
  have h_int : IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix (v * Y⁻¹)) := by
    simpa [h_inv, finAdeleMatrix_smul] using hη'.smul (natCast_mem (Ô E) S.M)
  have h_zero (i : 𝔰.κ) (k : Fin (𝔰.ϱ + 1)) (hk : j.val ≤ k.val ∨ k = 𝔰.top) : η' i k = 0 := by
    have h_col : (v * Y⁻¹).col k = 0 :=
      col_eq_zero_of_norm_lt_one h_int (hγ.sum_norm_sq_sub_mul_inv_lt_one hγ' hZ hk)
    rw [h_inv] at h_col
    exact (smul_eq_zero_iff_right hM_ne).1 (congrFun h_col i)
  refine ⟨η'.submatrix id Fin.castSucc, fun r i ↦ hη' r i.castSucc, ?_⟩
  calc v = v * Y⁻¹ * Y := (Y.nonsing_inv_mul_cancel_right v h_det.isUnit).symm
    _ = (S.M : E) • (η'.submatrix id Fin.castSucc * isotropicRows (S.frameProducts γ)) := by
      rw [h_inv, Matrix.smul_mul, mul_paddedLeading_eq_submatrix_mul_isotropicRows h_zero]

/-- Let `γ` and `γ'` have the same matrix `Z = S.frameProducts γ`, with integral entries, of
hermitian products of the standard frame `(e₁, …, e_ϱ, z)` with its image under `γ`, and let `δ` be
the leading minor of `Z` of order `j`. Let both have cell rank `j` (`S.HasCellRank j`): the flags of
the frame and of its image share vectors at all indices from `j` on, up to a number of norm one,
`δ ≠ 0`, and `S.termDisc`, formed from the last two leading minors of `Z`, is nonzero exactly when
`j = ϱ + 1`. Let the idele `d` equal `M δ`. Suppose the coordinates in the definite summand `X₀` of
the images of the frame under `γ'` and `γ` (`framePartX₀`) are congruent modulo `d (Λ ∩ X₀)`. Then
`framePartX₀ (u γ') = framePartX₀ γ` for some `u ∈ S.classUnipotent₀ c`. -/
lemma HasCellRank.exists_framePartX₀_mul_eq_of_sub_mem {d : (𝔸f E)ˣ} (hγ : S.HasCellRank j γ)
    (hγ' : S.HasCellRank j γ') (hZ : S.frameProducts γ' = S.frameProducts γ)
    (hd : d.val = ((S.M * leadingMinor (S.frameProducts γ) j : E) : 𝔸f E))
    (hZ_int : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (S.frameProducts γ a b))
    (h_congr : ∀ i : Fin (𝔰.ϱ + 1),
      ((↑) : E → 𝔸f E) ∘ (framePartX₀ γ' - framePartX₀ γ).col i ∈ d • S.classLatticeX₀ c) :
    ∃ u ∈ S.classUnipotent₀ c, framePartX₀ (u * γ') = framePartX₀ γ := by
  obtain ⟨η, hη, h_diff⟩ : ∃ η : Matrix 𝔰.κ (Fin 𝔰.ϱ) E,
      IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix η) ∧
        framePartX₀ γ' - framePartX₀ γ = (S.M : E) • (η * isotropicRows (S.frameProducts γ)) :=
    hγ.exists_framePartX₀_sub_eq hγ' hZ hd hZ_int h_congr
  obtain ⟨u, hu, h_moved⟩ : ∃ u ∈ S.classUnipotent₀ c, ∀ γ : S.G E,
      framePartX₀ (u * γ) = framePartX₀ γ - (S.M : E) • (η * isotropicRows (S.frameProducts γ)) :=
    exists_framePartX₀_mul_eq_sub_smul c hη
  exact ⟨u, hu, by rw [h_moved, hZ, ← h_diff, _root_.sub_sub_cancel]⟩

/-! ## The moduli of the second and the third round -/

variable [S.IsAdmissible]

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
/-- An element of `E` whose squared absolute value is at most `b ^ e` at every infinite place has
generalised index at most `b ^ (e f)`, where `b = S.b` and `f` is the number of infinite places. -/
lemma genIndex_algebraMap_le_pow_of_norm_sq_le {x : E} {e : ℕ}
    (h_place : ∀ v : InfinitePlace E, ‖Φ v x‖ ^ 2 ≤ S.b ^ e) :
    genIndex (x : 𝔸f E) ≤ S.b ^ (e * numInfPlaces E) := by
  grw [genIndex_algebraMap, abs_norm_eq_prod_norm_sq, pow_mul, h_place]
  simp

omit [HasPrimitiveRoot5040 E] in
/-- Let `S` be admissible, with size parameter `b = S.b` and `M = S.M`, the product of the two level
primes. Let `ϱ = 𝔰.ϱ` and `n = 𝔰.n = ϱ + 1`, and let `f` be the number of infinite places. Let `γ`
be near: for some archimedean point `y`, both `y` and `γ⁻¹ y` lie in `S.boxedPoints`. Let
`δ = leadingMinor (S.frameProducts γ) j` be the leading minor of order `j ≤ ϱ + 1` of the matrix of
products of the standard frame with its image under `γ`. The generalised index of `M δ`, the
absolute value of its norm to `ℚ`, is at most `b ^ (2 n³ f)`. -/
lemma IsNear.genIndex_M_mul_leadingMinor_le {γ : S.G E} (j : Fin (𝔰.ϱ + 2)) (h_near : S.IsNear γ) :
    genIndex ((S.M * leadingMinor (S.frameProducts γ) j : E) : 𝔸f E) ≤
      S.b ^ (2 * 𝔰.n ^ 3 * numInfPlaces E) := by
  have h_exponent : 23 * 2 + 270 * 𝔰.n ^ 2 ≤ 2 * 𝔰.n ^ 3 := by
    have h_cube : 300 * 𝔰.n ^ 2 ≤ 𝔰.n ^ 3 := S.mul_sq_le_cube (by norm_num)
    linarith [pow_pos 𝔰.ϱ.succ_pos 2]
  refine genIndex_algebraMap_le_pow_of_norm_sq_le fun v ↦ ?_
  calc ‖Φ v (S.M * leadingMinor (S.frameProducts γ) j)‖ ^ 2
      = S.M ^ 2 * ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ ^ 2 := by simp [mul_pow]
    _ ≤ (S.b ^ 23) ^ 2 * S.b ^ (270 * 𝔰.n ^ 2) := by
        grw [M_le_b_pow, h_near.norm_map_leadingMinor_sq_le]
    _ ≤ S.b ^ (2 * 𝔰.n ^ 3) := by
        rw [← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ S.one_le_b h_exponent

omit [S.IsAdmissible] in
/-- If `Z` has integral entries, then the modulus `S.frameModulus j Z = M det (Y Yᴴ)` is integral,
where `M = S.M` and `Y` consists of the first `j` rows of `Z` completed by rows of `1`. -/
lemma frameModulus_mem_integralAdeles_of_isIntegral {j : Fin (𝔰.ϱ + 2)}
    {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E}
    (hZ : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (Z a b)) :
    (S.frameModulus j Z : 𝔸f E) ∈ Ô E := by
  let O : Subring E := (Ô E).comap (algebraMap E (𝔸f E))
  have : IsStarStable O := isStarStable_comap_Ô
  have hY : IsIntMatrix O (paddedLeading j Z) := isIntMatrix_paddedLeading hZ
  exact nsmul_mem (hY.mul hY.conjTranspose).det_mem S.M

omit [HasPrimitiveRoot5040 E] in
/-- Let `S` be admissible, with the size parameter `b = S.b` and the congruence level `M = S.M`, let
`n = ϱ + 1`, and let `f` be the number of infinite places. Let `γ` be near: for some archimedean
point `y`, both `y` and `γ⁻¹ y` lie in `S.boxedPoints`. Let `δ` be the leading minor of any order
`j ≤ ϱ + 1` of the matrix of products of the standard frame with its image under `γ`. The modulus
`S.frameModulus` is `M δ star δ`. Its generalised index, the absolute value of its norm to `ℚ`, is
at most `b ^ (2 n³ f)`. -/
lemma IsNear.genIndex_frameModulus_le {j : Fin (𝔰.ϱ + 2)} {γ : S.G E} (h_near : S.IsNear γ) :
    genIndex (S.frameModulus j (S.frameProducts γ) : 𝔸f E) ≤
      S.b ^ (2 * 𝔰.n ^ 3 * numInfPlaces E) := by
  have h_exponent : 23 * 2 + 270 * 𝔰.n ^ 2 * 2 ≤ 2 * 𝔰.n ^ 3 := by
    have h_cube : 300 * 𝔰.n ^ 2 ≤ 𝔰.n ^ 3 := S.mul_sq_le_cube (by norm_num)
    linarith [pow_pos 𝔰.ϱ.succ_pos 2]
  refine genIndex_algebraMap_le_pow_of_norm_sq_le fun v ↦ ?_
  have hb : 1 ≤ S.b := S.one_le_b
  calc ‖Φ v (S.frameModulus j (S.frameProducts γ))‖ ^ 2
      = (S.M * ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ ^ 2) ^ 2 := by
        simp [frameModulus, sq, mul_assoc]
    _ ≤ (S.b ^ 23 * S.b ^ (270 * 𝔰.n ^ 2)) ^ 2 := by
        grw [M_le_b_pow, h_near.norm_map_leadingMinor_sq_le]
    _ ≤ S.b ^ (2 * 𝔰.n ^ 3) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ hb h_exponent

end New.Filling

end GrhPort1

-- New.Spanning.RemainingTerms.OrthogonalLifts
section GrhPort2

/-!
# Orthogonal lifts and the two isotropic lists of a link

Let `γ` have cell rank `j`, let `Λ` be the lattice of a class, `A` the span of `e₁, …, e_ϱ`,
`I = A ∩ γ A`, and let `z` be the last vector of the frame, of norm `-N`. This file defines
orthogonal lifts of a basis `v` of the link of `γ`. These are vectors orthogonal to `A` and `γ A`
over the columns of `(0 | v)`, whose first columns form a basis of `I`. It proves that such lifts
exist and that they are isometric to `v` for `S.linkMetric` after a correction by their products
with `z` and `γ z`. It then adjoins two vectors `z'`, `z''` of norm `N` and computes the
discriminant of the isotropic lists `(e_a, z + z')` and `(γ e_a, γ z + z'')`, `a < j`. It also
shows that `torsionIndex k` divides the index of the classes of the `e_a` and `k e_a` in the
integral vectors of their span, for finite-adelic `k`.

Notions from other files:
* `framePair γ` has the columns `e₁, …, e_ϱ, z` and their images under `γ`;
  `isotropicFramePair γ` leaves out `z` and `γ z`.
* `linkMatrix γ` sends `t` to the middle coordinates of `t` and `γ⁻¹ t`; `link γ` is its image of
  the orthogonal complement of `A + γ A`.
* `HasCellRank j γ` says that `γ` has cell rank `j`: `NormOnePairOccursFrom j γ`, the leading
  `j`-minor of the products of the two frames is nonzero, and `S.termDisc γ ≠ 0` exactly when
  `j = ϱ + 1`.
* `isotropicRowsIndex j k` is the index, among the products of `Λ ∩ A` with the frame of `k`, of
  those from the `e_a`, `a < j`; `torsionIndex k` is the index of the lattice spanned by the
  `e_a` and `k e_a` in the integral vectors of their span.

## Main definitions and results

* `New.Filling.IsOrthogonalLift`, `New.Filling.exists_orthogonal_lift`: orthogonal lifts of a basis
  of the link, and their existence for `γ` of cell rank `j`.
* `New.Filling.abs_norm_det_gram_eq_abs_norm_subframeMinor_sq`,
  `New.Filling.isotropicRowsIndex_mul_dvd_submoduleIndex`: the discriminant of the two lists, and
  a divisor of the index attached to the classes of the `e_a` and `k e_a`, `a < j`.
-/

namespace New.Filling

open Matrix Fintype Equiv Fin Algebra Sum Submodule RingHom Pointwise

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {τ : Type}
  {S : Filling E 𝔰} {c c' : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}

/-! ### A basis of `I` and lifts of a basis of the link -/

/-- The indices `b ≥ j` of the basis vectors `e_b` of `A`. -/
abbrev IndexNotBelow (j : Fin (𝔰.ϱ + 2)) : Type := {a : Fin 𝔰.ϱ // ¬a.1 < j}

/-- The vectors `z` and `k z`, as columns. -/
abbrev lastPair {R : Type} [CommRing R] [StarRing R] {T : 𝔰.Form R} (k : T.G) :
    Matrix 𝔰.BesselIndex (Unit ⊕ Unit) R :=
  (framePair k).submatrix id (.map (fun _ ↦ 𝔰.top) fun _ ↦ 𝔰.top)

/-- The matrix whose columns are the basis vectors `e*_b` with `b ≥ j`. -/
noncomputable def eStarCols (R : Type) [CommRing R] (j : Fin (𝔰.ϱ + 2)) :
    Matrix 𝔰.BesselIndex (IndexNotBelow j) R :=
  (diagonal 1).submatrix id (inr ∘ inr ∘ sumCompl (fun a : Fin 𝔰.ϱ ↦ a.1 < j) ∘ inr)

/-- An orthogonal lift of `v` at cell rank `j`. The columns of `u` are orthogonal to the isotropic
space `A = ⟨e₁, …, e_ϱ⟩` and to `γ A`. The first ones, one for each index `b ≥ j`, are dual to the
vectors `e*_b` and are sent to zero by `linkMatrix γ` (the map to the middle coordinates of `t` and
`γ⁻¹ t`). The others are orthogonal to the `e*_b` and are sent to the columns of `v`. -/
structure IsOrthogonalLift (j : Fin (𝔰.ϱ + 2)) (γ : S.G E)
    (v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E)
    (u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E) : Prop where
  /-- The columns of `u` are orthogonal to `A` and `γ A`. -/
  orthogonal : (isotropicFramePair γ)ᴴ * S.ratGram * u = 0
  /-- The map `linkMatrix γ` kills the first columns of `u` and sends the others to those of `v`. -/
  linkMatrix_mul : linkMatrix γ * u = fromCols 0 v
  /-- The first columns of `u` are dual to the `e*_b` with `b ≥ j`, the others are orthogonal to
  them. -/
  dual : (eStarCols E j)ᴴ * S.ratGram * u = fromCols 1 0

/-- Let `γ` have cell rank `j`. For any `d`, some vector of `A ∩ γ A`, where `A` is the span of the
isotropic `e_a`, has the coordinates `d a` at the indices `a ≥ j`. It is given by its coefficients
`x` in the frame `e₁, …, e_ϱ, z` (the columns of `frameImage 1`, `z` at the index `𝔰.top`), those of
its image under `γ⁻¹` being `y`. -/
lemma HasCellRank.exists_isotropic_inter_vector (hj : S.HasCellRank j γ) (d : Fin 𝔰.ϱ → E) :
    ∃ x y : Fin (𝔰.ϱ + 1) → E, x 𝔰.top = 0 ∧ y 𝔰.top = 0 ∧
      (∀ a : Fin 𝔰.ϱ, j.val ≤ a.val → x a.castSucc = d a) ∧
      γ⁻¹.val.val *ᵥ frameImage 1 *ᵥ x = frameImage 1 *ᵥ y := by
  by_cases h_low : j.val ≤ 𝔰.ϱ
  · obtain ⟨h_form, -, -⟩ := hj
    obtain ⟨y, x, hx, hxy⟩ := exists_frameImage_eq_of_normOnePairOccursFrom h_form.inv (snoc d 0)
    have hx_top : x 𝔰.top = 0 := (hx 𝔰.top h_low).trans (snoc_last ..)
    have h_last : star (y 𝔰.top) * y 𝔰.top = star (x 𝔰.top) * x 𝔰.top :=
      star_mul_last_eq_of_frameImage_eq hxy
    have hy_top : y 𝔰.top = 0 := by simpa [hx_top] using h_last
    have h_frame : γ⁻¹.val.val *ᵥ frameImage 1 *ᵥ x = frameImage 1 *ᵥ y :=
      (frameImage_mulVec _ x).symm.trans hxy.symm
    refine ⟨x, y, hx_top, hy_top, fun a ha ↦ ?_, h_frame⟩
    simpa using hx a.castSucc ha
  · exact ⟨0, 0, rfl, rfl, fun a ha ↦ by omega, by simp⟩

/-- Let `A` be the span of the isotropic basis vectors `e₁, …, e_ϱ`, and let `e*_b` be the isotropic
basis vector dual to `e_b`. If `γ` has cell rank `j` and the columns of `v` span its link, then `v`
has an orthogonal lift `u`: its columns are orthogonal to `A` and `γ A`, their images in the link
are the columns of `(0 | v)`, and their products with the `e*_b`, `b ≥ j`, form the matrix
`(1 | 0)`. -/
lemma exists_orthogonal_lift [Fintype τ] [DecidableEq τ] (hj : S.HasCellRank j γ)
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} (hL : colSpan v = link γ) :
    ∃ u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E, IsOrthogonalLift j γ v u := by
  let r : IndexBelow j ⊕ IndexNotBelow j ≃ Fin 𝔰.ϱ := sumCompl fun a : Fin 𝔰.ϱ ↦ a.1 < j
  let m : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) E := isotropicFramePair γ
  let s : Matrix 𝔰.BesselIndex (IndexNotBelow j) E := eStarCols E j
  -- The three conditions form one linear system, solved column by column.
  have hcol (b : IndexNotBelow j ⊕ τ) :
      ((fromRows 0 (fromCols 0 v)).fromRows (fromCols (diagonal 1) 0)).col b ∈
        colSpan (((mᴴ * S.ratGram).fromRows (linkMatrix γ)).fromRows (sᴴ * S.ratGram)) := by
    have hv_col : (fromCols 0 v).col b ∈ colSpan v := by
      rcases b with b | b
      · exact zero_mem (colSpan v)
      · exact ⟨Pi.single b 1, v.mulVec_single_one b⟩
    -- A vector `t` meets the first two conditions, as the column of `(0 | v)` lies in the link.
    obtain ⟨t, ht, ht_link⟩ : ∃ t : 𝔰.BesselIndex → E,
        t ∈ ((isotropicFramePair γ)ᴴ * S.ratGram).mulVecLin.ker ∧
          linkMatrix γ *ᵥ t = (fromCols 0 v).col b :=
      mem_map.1 (hL.le hv_col)
    obtain ⟨ht_eStar, ht_inv_eStar⟩ := orthogonal_isotropicFramePair_iff.1 ht
    let target : Fin 𝔰.ϱ → E := fun a ↦
      fromRows (0 : Matrix (IndexBelow j) (IndexNotBelow j ⊕ τ) E) (fromCols 1 0) (r.symm a) b
    -- A vector of `A ∩ γ A` corrects the coordinates at the indices `≥ j`.
    obtain ⟨x, y, hx_top, hy_top, hx, hframe⟩ : ∃ x y : Fin (𝔰.ϱ + 1) → E,
        x 𝔰.top = 0 ∧ y 𝔰.top = 0 ∧
          (∀ a : Fin 𝔰.ϱ, j.val ≤ a.val → x a.castSucc = target a - t (inl a)) ∧
          γ⁻¹.val.val *ᵥ frameImage 1 *ᵥ x = frameImage 1 *ᵥ y :=
      hj.exists_isotropic_inter_vector (target - t ∘ inl)
    use t + frameImage 1 *ᵥ x
    have h_orth : (mᴴ * S.ratGram) *ᵥ (t + frameImage 1 *ᵥ x) = 0 := by
      refine LinearMap.mem_ker.1 (orthogonal_isotropicFramePair_iff.2 ?_)
      rw [mulVec_add, hframe]
      simpa [frameImage_one_mulVec, ht_eStar] using ht_inv_eStar
    have h_link_zero : linkMatrix γ *ᵥ (frameImage 1 *ᵥ x) = 0 := by
      rw [linkMatrix, fromRows_mulVec]
      ext (i | i)
      · change ((1 : S.G E).val.val *ᵥ frameImage 1 *ᵥ x) (inr (inl i)) = 0
        rcases i with i | i <;> simp [frameImage_one_mulVec, hx_top]
      · change (γ⁻¹.val.val *ᵥ frameImage 1 *ᵥ x) (inr (inl i)) = 0
        rw [hframe]
        rcases i with i | i <;> simp [frameImage_one_mulVec, hy_top]
    have h_dual : (sᴴ * S.ratGram) *ᵥ (t + frameImage 1 *ᵥ x) =
        (fromCols (diagonal 1) 0).col b := by
      ext a
      -- The product with `e*_a` reads off the coordinate at `e_a`, where `x` is `target - t`.
      simpa [s, r, target, eStarCols, frameImage_one_mulVec, init, mulVec, dotProduct,
        Matrix.mul_apply, Matrix.one_apply, eq_sub_iff_add_eq'] using hx a.1 (not_lt.1 a.2)
    rw [mulVecLin_apply, fromRows_mulVec, fromRows_mulVec, h_orth,
      mulVec_add, h_link_zero, ht_link, add_zero, h_dual]
    ext ((a | a) | a) <;> rfl
  obtain ⟨u, hu⟩ : ∃ u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E,
      ((mᴴ * S.ratGram).fromRows (linkMatrix γ)).fromRows (sᴴ * S.ratGram) * u =
        (fromRows 0 (fromCols 0 v)).fromRows (fromCols (diagonal 1) 0) :=
    exists_mul_eq_of_col_mem_range hcol
  obtain ⟨⟨h_orth, h_link⟩, h_dual⟩ :
      (mᴴ * S.ratGram * u = 0 ∧ linkMatrix γ * u = fromCols 0 v) ∧
        sᴴ * S.ratGram * u = fromCols (diagonal 1) 0 := by
    simpa only [fromRows_mul, fromRows_ext_iff] using hu
  exact ⟨u, h_orth, h_link, h_dual⟩

section OrthogonalLift

variable {τ : Type} {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
  {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E}

/-- Let `u` be an orthogonal lift. In its row of the isotropic basis vector `e_i`, `i ≥ j`, it has
the identity in its first block of columns and zero in the second. -/
lemma IsOrthogonalLift.apply_inl (hu : IsOrthogonalLift j γ v u) (i : IndexNotBelow j) :
    (∀ a : IndexNotBelow j, u (inl i.val) (inl a) = if i = a then 1 else 0) ∧
      ∀ b : τ, u (inl i.val) (inr b) = 0 := by
  have h_entry (x : IndexNotBelow j ⊕ τ) : u (inl i.val) x =
      fromCols (1 : Matrix (IndexNotBelow j) (IndexNotBelow j) E) 0 i x := by
    simpa [eStarCols, -Subtype.forall, Matrix.mul_apply, Matrix.one_apply] using
      congrFun₂ hu.dual i x
  exact ⟨fun a ↦ by simpa [Matrix.one_apply] using h_entry (inl a),
    fun b ↦ by simpa using h_entry (inr b)⟩

/-- If `u` is an orthogonal lift (`IsOrthogonalLift j γ v u`), its first columns `u.toCols₁` are
orthogonal, for the form `S.ratGram`, to the columns of `isotropicFramePair γ`, which span `A` and
`γ A`. -/
lemma IsOrthogonalLift.orthogonal_toCols₁ (hu : IsOrthogonalLift j γ v u) :
    (isotropicFramePair γ)ᴴ * S.ratGram * u.toCols₁ = 0 :=
  congrArg toCols₁ hu.orthogonal

/-- The map `linkMatrix γ` kills the first columns of an orthogonal lift. -/
lemma IsOrthogonalLift.linkMatrix_mul_toCols₁ (hu : IsOrthogonalLift j γ v u) :
    linkMatrix γ * u.toCols₁ = 0 :=
  congrArg toCols₁ hu.linkMatrix_mul

/-- The first columns of an orthogonal lift lie in `A`. -/
lemma IsOrthogonalLift.toCols₁_eq_fromRows (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ = fromRows u.toCols₁.toRows₁ 0 := by
  ext (a | a | a) y
  · rfl
  · simpa [linkMatrix, Matrix.mul_apply, Matrix.one_apply] using
      congrFun₂ hu.linkMatrix_mul_toCols₁ (inl a) y
  · simpa [Matrix.mul_apply, Matrix.one_apply, splitGram, apply_ite star] using
      congrFun₂ hu.orthogonal_toCols₁ (inl a) y

/-- The first columns of an orthogonal lift are orthogonal to the frame `γ e_a`, `γ z`. This is
stated for their coordinates in `A` and the products of the `e_a` with that frame. -/
lemma IsOrthogonalLift.conjTranspose_isotropicRows_mul_eq_zero (hu : IsOrthogonalLift j γ v u) :
    (isotropicRows (S.frameProducts γ))ᴴ * u.toCols₁.toRows₁ = 0 := by
  have h_last : zRowBlockDiagonal (S.ratMiddle E) * linkMatrix γ * u.toCols₁ = 0 := by
    rw [Matrix.mul_assoc, hu.linkMatrix_mul_toCols₁, Matrix.mul_zero]
  have h_middle : u.toCols₁.toRows₂.toRows₁ = 0 :=
    congrArg (fun M ↦ M.toRows₂.toRows₁) hu.toCols₁_eq_fromRows
  rw [← neg_eq_zero, ← Matrix.mul_neg,
    isotropicRows_conjTranspose_mul_eq hu.orthogonal_toCols₁ h_last, h_middle, Matrix.mul_zero]

/-- The first columns of an orthogonal lift are orthogonal to both frames `e_a`, `z` and `γ e_a`,
`γ z`. -/
lemma IsOrthogonalLift.toCols₁_mul_framePair (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * framePair γ = 0 := by
  have h_image : u.toCols₁.toRows₁ᴴ * isotropicRows (S.frameProducts γ) = 0 := by
    simpa using congrArg conjTranspose hu.conjTranspose_isotropicRows_mul_eq_zero
  rw [hu.toCols₁_eq_fromRows]
  ext a (b | b)
  · cases b using lastCases <;> simp [Matrix.mul_apply, Matrix.one_apply, splitGram]
  · simpa [Matrix.mul_apply, Matrix.one_apply, frameGram, splitGram, mul_comm] using
      congrFun₂ h_image a b

/-- The first columns of an orthogonal lift are orthogonal to all its columns. -/
lemma IsOrthogonalLift.toCols₁_mul_self (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * u = 0 := by
  have h_row (a : Fin 𝔰.ϱ) (b : IndexNotBelow j ⊕ τ) : u (inr (inr a)) b = 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, splitGram, apply_ite star] using
      congrFun₂ hu.orthogonal (inl a) b
  conv_lhs => rw [hu.toCols₁_eq_fromRows]
  ext a b
  simp [Matrix.mul_apply, Matrix.one_apply, splitGram, h_row]

/-- The isometry: the Gram matrix of the lifts of `v`, corrected by `N⁻¹` times their products with
`z` and `γ z`, is the Gram matrix of `v` for the positive form `S.linkMetric` on pairs of middle
coordinates. -/
lemma IsOrthogonalLift.gram_add_border (hu : IsOrthogonalLift j γ v u) :
    u.toCols₂ᴴ * S.ratGram * u.toCols₂ + (S.N⁻¹ : E) •
        (((lastPair γ)ᴴ * S.ratGram * u.toCols₂)ᴴ * ((lastPair γ)ᴴ * S.ratGram * u.toCols₂)) =
      vᴴ * S.linkMetric * v := by
  -- On vectors orthogonal to `A` and `γ A` the form factors through `linkMatrix γ`.
  classical
  have h_orth : (isotropicFramePair γ)ᴴ * S.ratGram * u.toCols₂ = 0 :=
    congrArg toCols₂ hu.orthogonal
  have h_link : linkMatrix γ * u.toCols₂ = v := congrArg toCols₂ hu.linkMatrix_mul
  have h_half : vᴴ * fromBlocks ((2⁻¹ : E) • S.ratMiddle E) 0 0 ((2⁻¹ : E) • S.ratMiddle E) * v =
      u.toCols₂ᴴ * S.ratGram * u.toCols₂ := by
    -- the product formula for `linkMatrix γ`, with the scalars `2⁻¹` and `-2⁻¹`
    have h := gram_linkMatrix_mul h_orth h_orth 2⁻¹ (-2⁻¹)
    rw [neg_neg, mul_inv_cancel, OneMemClass.coe_one, Units.val_one, Matrix.one_mul, ← sub_smul,
      show (2⁻¹ - -2⁻¹ : E) = 1 by norm_num, one_smul, h_link] at h
    exact h
  have h_last :
      (lastPair γ)ᴴ * S.ratGram * u.toCols₂ = zRowBlockDiagonal (S.ratMiddle E) * v := by
    rw [framePair_last_eq_zRowBlockDiagonal_mul, Matrix.mul_assoc, h_link]
  rw [← h_half, h_last, linkMetric]
  simp [fromBlocks_smul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]

end OrthogonalLift

/-! ### The two lists and their index -/

/-- The vectors `e_a` and `k e_a` with `a < j`, as columns. -/
abbrev listPair {R : Type} [CommRing R] [StarRing R] {T : 𝔰.Form R} (j : Fin (𝔰.ϱ + 2)) (k : T.G) :
    Matrix 𝔰.BesselIndex (IndexBelow j ⊕ IndexBelow j) R :=
  (isotropicFramePair k).submatrix id (.map Subtype.val Subtype.val)

/-- Take the Gram matrix of the vectors `e_a`, `γ e_a` (`a < j`), `z`, `γ z`, and add `N` to the
diagonal entries of `z` and `γ z`. The norm to `ℚ` of its determinant has the absolute value
`(Nm δ_*)²`, where `δ_* = S.subframeMinor j γ` is the determinant of the products of the subframe
`(e_a, z)`, `a < j`, with its image under `γ`. -/
lemma abs_norm_det_gram_eq_abs_norm_subframeMinor_sq :
    |(norm ℚ ((fromCols (listPair j γ) (lastPair γ))ᴴ * S.ratGram *
        fromCols (listPair j γ) (lastPair γ) + fromBlocks 0 0 0 ((S.N : E) • 1)).det : ℝ)| =
      |(norm ℚ (S.subframeMinor j γ) : ℝ)| ^ 2 := by
  set G : Matrix ((IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit)
    ((IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit) E :=
    (fromCols (listPair j γ) (lastPair γ))ᴴ * S.ratGram *
    fromCols (listPair j γ) (lastPair γ) + fromBlocks 0 0 0 ((S.N : E) • 1)
  let index : IndexBelow j ⊕ Unit → Fin (𝔰.ϱ + 1) := Sum.elim (·.1.castSucc) fun _ ↦ 𝔰.top
  let position : (IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit → Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1) :=
    Sum.elim (.map (·.1.castSucc) (·.1.castSucc)) (.map (fun _ ↦ 𝔰.top) fun _ ↦ 𝔰.top)
  let C : Matrix (IndexBelow j ⊕ Unit) (IndexBelow j ⊕ Unit) E :=
    (S.frameProducts γ).submatrix index index
  have h_mem (x : IndexBelow j ⊕ Unit) : index x ∈ subframeIndices j := by
    rcases x with x | x
    · simp [index, x.2]
    · simp [index]
  have h_bijective : Function.Bijective fun x ↦ (⟨index x, h_mem x⟩ : subframeIndices j) := by
    refine ⟨?_, fun ⟨a, ha⟩ ↦ ?_⟩
    · -- The index of `e_a` is never the last one, that of `z`.
      rintro (x | x) (x' | x') h <;>
        simp_all [index, Subtype.ext_iff, (castSucc_lt_last _).ne, (castSucc_lt_last _).ne']
    · cases a using lastCases with
      | last => exact ⟨inr (), rfl⟩
      | cast a => exact ⟨inl ⟨a, by simpa using ha⟩, rfl⟩
  have hC : C.det = S.subframeMinor j γ :=
    det_submatrix_equiv_self (.ofBijective _ h_bijective)
      ((S.frameProducts γ).submatrix Subtype.val Subtype.val)
  -- Order the vectors list by list, and exchange the two halves of the rows.
  let e : (IndexBelow j ⊕ Unit) ⊕ (IndexBelow j ⊕ Unit) ≃
      (IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit :=
    sumSumSumComm (IndexBelow j) Unit (IndexBelow j) Unit
  let swap : Perm ((IndexBelow j ⊕ Unit) ⊕ (IndexBelow j ⊕ Unit)) :=
    sumComm (IndexBelow j ⊕ Unit) (IndexBelow j ⊕ Unit)
  have h_blocks : (G.submatrix e e).submatrix swap id = fromBlocks Cᴴ 0 0 C := by
    have h_gram : (framePair γ)ᴴ * S.ratGram * framePair γ =
        fromBlocks (single 𝔰.top 𝔰.top (-S.N : E)) (S.frameProducts γ) (S.frameProducts γ)ᴴ
          (single 𝔰.top 𝔰.top (-S.N : E)) := gram_framePair _ (by simp) γ
    have h_entry (x y : (IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit) : G x y =
        ((framePair γ)ᴴ * S.ratGram * framePair γ) (position x) (position y) +
          fromBlocks 0 0 0 ((S.N : E) • 1) x y := by
      rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;> rfl
    ext ((a | a) | (a | a)) ((b | b) | (b | b)) <;>
      simp [h_entry, h_gram, C, e, swap, index, position, (castSucc_lt_last _).ne']
  have h_det : Perm.sign swap * G.det = star C.det * C.det := by
    rw [← det_submatrix_equiv_self e G, ← det_permute, h_blocks, det_fromBlocks_zero₂₁,
      det_conjTranspose]
  rw [← hC]
  simpa [sq, abs_norm_eq_prod_norm_sq, abs_unit_intCast] using
    congrArg (fun x : E ↦ |(norm ℚ x : ℝ)|) h_det

section Index

variable {k : S.GFin} {σ μ : Type} [Fintype σ] [Fintype μ] [DecidableEq μ]
  {ι : Matrix 𝔰.BesselIndex σ (𝔸f E)} {B : Matrix 𝔰.BesselIndex μ (𝔸f E)}
  {q : Matrix μ 𝔰.BesselIndex (𝔸f E)}

/-- Let `M` and `P` be matrices over the finite adeles `𝔸f E`, and call a vector integral if its
entries lie in the ring `Ô E` of integral finite adeles. Suppose that the columns of `P` lie in the
`𝔸f E`-span of those of `M`. Then the index of the `Ô E`-span `colLattice M` of the columns of `M`
in the integral vectors of the span of `P` divides the index of the integral vectors in the module
`preimageLattice M` of the `y` with `M y` integral. -/
lemma submoduleIndex_colLattice_dvd_preimageLattice {μ : Type} [Fintype μ] [DecidableEq μ]
    {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    {M : Matrix μ α (𝔸f E)} {P : Matrix μ β (𝔸f E)}
    (h_span : ∀ x : β, P.col x ∈ colSpan M) :
    submoduleIndex (colLattice (Ô E) M)
        (intVectors (Ô E) μ ⊓ (colSpan P).restrictScalars (Ô E)) ∣
      submoduleIndex (intVectors (Ô E) α) (preimageLattice (Ô E) M) := by
  refine submoduleIndex_dvd_of_le (M.mulVecLin.restrictScalars (Ô E))
    (fun x hx ↦ ⟨x, hx, rfl⟩) fun x ⟨hx_int, hx_span⟩ ↦ mem_sup_left ?_
  obtain ⟨y, rfl⟩ : x ∈ colSpan M := by
    choose w hw using h_span
    have h_eq : M * (of w)ᵀ = P := ext_col hw
    obtain ⟨y, rfl⟩ := hx_span
    exact ⟨(of w)ᵀ *ᵥ y, by rw [mulVecLin_apply, mulVec_mulVec, h_eq, mulVecLin_apply]⟩
  exact ⟨y, hx_int, rfl⟩

/-- Let `k` be finite-adelic, acting on the standard lattice with Gram matrix
`latticeMiddle.splitGram`. The products of the vectors `k e₁, …, k e_ϱ, k z` with the `e_a` form the
conjugate transpose of the rows `isotropicRows` of the `e_a` in the matrix `frameGram k` of frame
products, and those with the `k e_a` vanish. -/
lemma toRows₂_gram_framePair_isotropicFramePair (k : S.GFin) :
    ((framePair k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * isotropicFramePair k).toRows₂ =
      fromCols (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k))ᴴ 0 := by
  refine Matrix.ext fun a b ↦ ?_
  rcases b with b | b
  · simp [frameGram, splitGram, Matrix.mul_apply, Matrix.one_apply, apply_ite star]
  · have h_form : k.val.valᴴ * (S.latticeMiddle (𝔸f E)).splitGram * k.val.val =
        (S.latticeMiddle (𝔸f E)).splitGram := k.2
    refine (congrFun₂ h_form _ _).trans ?_
    cases a using lastCases <;> simp

/-- Let `k` be finite-adelic. The products of the vectors `e₁, …, e_ϱ, z` with the `e_a` vanish,
and those with the `k e_a` form the conjugate transpose of the rows `isotropicRows` of the `e_a` in
the matrix of frame products of `k⁻¹`. -/
lemma toRows₁_gram_framePair_isotropicFramePair (k : S.GFin) :
    ((framePair k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * isotropicFramePair k).toRows₁ =
      fromCols 0 (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k⁻¹.val.val))ᴴ := by
  refine Matrix.ext fun a b ↦ ?_
  rcases b with b | b
  · cases a using lastCases <;>
      simp [splitGram, Matrix.mul_apply, Matrix.one_apply, apply_ite star]
  · rw [frameGram_inv]
    simp [frameGram, Matrix.mul_apply, Matrix.one_apply, apply_ite star]

/-- Let `(ι, B, q)` be a basis of `(Λ ∩ I^⊥)/(Λ ∩ I)`, with `B` indexed by `μ`. Suppose `Λ ∩ I` lies
in the lattice of the columns `e_a`, `k e_a` of `isotropicFramePair k` and is orthogonal to them.
Then the torsion index `S.torsionIndex k` divides the index of the classes `q e_a`, `q k e_a` in
the integral vectors of their span. Here `Λ` is the standard lattice of integral vectors, `I` is the
span of the columns of `ι`, and the vectors `k e_a` are assumed integral. -/
lemma torsionIndex_dvd_submoduleIndex
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram ι B q)
    (hk : IsIntMatrix (Ô E) (isotropicFramePair k))
    (h_orth : ιᴴ * (S.latticeMiddle (𝔸f E)).splitGram * isotropicFramePair k = 0)
    (hι : ∀ x : σ, ι.col x ∈ colLattice (Ô E) (isotropicFramePair k)) :
    S.torsionIndex k ∣ submoduleIndex (colLattice (Ô E) (q * isotropicFramePair k))
      (intVectors (Ô E) μ ⊓ (colSpan (q * isotropicFramePair k)).restrictScalars (Ô E)) := by
  classical
  obtain ⟨l, hl_int, hl⟩ := hq.exists_eq_add
  let P : Matrix μ (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) (𝔸f E) := q * isotropicFramePair k
  -- A vector in the span of the `e_a` and `k e_a` differs from the representative of its class by
  -- a vector of `I`.
  have h_class (y : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → 𝔸f E) : isotropicFramePair k *ᵥ y =
      ι *ᵥ l *ᵥ isotropicFramePair k *ᵥ y + B *ᵥ P *ᵥ y := by
    simp only [mulVec_mulVec, ← add_mulVec]
    rw [← hl h_orth]
  -- For `y` with `isotropicFramePair k *ᵥ y` integral, the correction in `I` is in the lattice of
  -- the `e_a` and `k e_a`.
  have h_correction {y : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → 𝔸f E}
      (hy : isotropicFramePair k *ᵥ y ∈ intVectors (Ô E) 𝔰.BesselIndex) :
      ι *ᵥ l *ᵥ isotropicFramePair k *ᵥ y ∈ colLattice (Ô E) (isotropicFramePair k) :=
    colLattice_le hι ⟨_, hl_int.mulVec hy, rfl⟩
  -- `B` maps the classes to representatives, which are congruent to the vectors modulo `ι`.
  refine submoduleIndex_dvd_of_le (B.mulVecLin.restrictScalars (Ô E)) ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    change B *ᵥ P *ᵥ y ∈ colLattice (Ô E) (isotropicFramePair k)
    rw [eq_sub_of_add_eq' (h_class y).symm]
    exact sub_mem ⟨y, hy, rfl⟩ (h_correction (hk.mulVec hy))
  · rintro _ ⟨hx, y, rfl⟩
    rw [mulVecLin_apply, h_class y]
    refine add_mem (mem_sup_right (h_correction hx))
      (mem_sup_left ⟨P *ᵥ y, ⟨?_, y, rfl⟩, rfl⟩)
    rw [← mulVec_mulVec]
    exact hq.isIntMatrix_coord.mulVec hx

/-- Let `k` be a finite-adelic element such that the frame `e₁, …, e_ϱ, z` and its image under `k`
(`framePair k`) are integral. Let `Λ` be the standard lattice of integral vectors and `I` the span
of the columns of `ι`. Let these columns be a basis of `Λ ∩ I`, orthogonal to the frame and its
image under `k` and in the lattice of the `e_a` and `k e_a`, and let `q` give the classes in
`(Λ ∩ I^⊥)/(Λ ∩ I)`. Suppose that the classes of the `e_a` and `k e_a` with `a < j` span those of
all `e_a` and `k e_a`. Consider the module `preimageLattice` of the coefficient vectors `y` for
which the combination `(q * listPair j k) y` of the classes with `a < j` is integral. Then the index
of the integral coefficient vectors in it (`0` if infinite) is a multiple of the product of
`S.isotropicRowsIndex j k`, `S.isotropicRowsIndex j k⁻¹` and the torsion index
`S.torsionIndex k`. -/
lemma isotropicRowsIndex_mul_dvd_submoduleIndex
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram ι B q)
    (hk : IsIntMatrix (Ô E) (framePair k))
    (h_orth : ιᴴ * (S.latticeMiddle (𝔸f E)).splitGram * framePair k = 0)
    (hι : ∀ x : σ, ι.col x ∈ colLattice (Ô E) (isotropicFramePair k))
    (h_span : ∀ x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ,
      (q * isotropicFramePair k).col x ∈ colSpan (q * listPair j k)) :
    S.isotropicRowsIndex j k * S.isotropicRowsIndex j k⁻¹ * S.torsionIndex k ∣
      submoduleIndex (intVectors (Ô E) (IndexBelow j ⊕ IndexBelow j))
        (preimageLattice (Ô E) (q * listPair j k)) := by
  -- The chain `L₁ ⊆ L₂ ⊆ L₃ ⊆ L₄` adds in turn the classes of the `e_a`, those of the `k e_a`, and
  -- the integral vectors of their span. Each step has an index divisible by one of the factors.
  classical
  set J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := (S.latticeMiddle (𝔸f E)).splitGram
  let P : Matrix μ (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) (𝔸f E) := q * isotropicFramePair k
  let L₁ : Submodule (Ô E) (μ → 𝔸f E) := colLattice (Ô E) (q * listPair j k)
  let L₂ : Submodule (Ô E) (μ → 𝔸f E) :=
    colLattice (Ô E) (P.submatrix id (.map id (Subtype.val : IndexBelow j → Fin 𝔰.ϱ)))
  let L₃ : Submodule (Ô E) (μ → 𝔸f E) := colLattice (Ô E) P
  let L₄ : Submodule (Ô E) (μ → 𝔸f E) :=
    intVectors (Ô E) μ ⊓ (colSpan P).restrictScalars (Ô E)
  have h_herm : Jᴴ = J := (S.isUnimodular_latticeMiddle.splitGram (R := Ô E)).1
  have h_pair : ιᴴ * J * isotropicFramePair k = 0 :=
    congrArg (fun M ↦ M.submatrix id (Sum.map castSucc castSucc)) h_orth
  -- The products with the two frames are defined on classes.
  have h_products : (framePair k)ᴴ * J * B * P = (framePair k)ᴴ * J * isotropicFramePair k :=
    hq.mul_basis_mul_coord (orthogonal_symm h_herm h_orth) h_pair
  have h_first : S.isotropicRowsIndex j k ∣ submoduleIndex L₁ L₂ := by
    let φ : Matrix (Fin (𝔰.ϱ + 1)) μ (𝔸f E) := ((framePair k)ᴴ * J * B).toRows₂
    have h_image : φ * P = fromCols (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k))ᴴ 0 :=
      (congrArg toRows₂ h_products).trans (toRows₂_gram_framePair_isotropicFramePair k)
    have h_col (x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) : φ *ᵥ P.col x =
        (fromCols (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k))ᴴ 0).col x :=
      congrArg (Matrix.col · x) h_image
    refine submoduleIndex_dvd_of_le (mulVecBilin ℕ _ φ) (colLattice_le ?_)
      (colLattice_le fun a ↦ mem_sup_left ⟨_, col_mem_colLattice (inl a), h_col (inl a)⟩)
    rintro (a | a)
    · change φ *ᵥ P.col (inl a.1) ∈ colLattice (Ô E) _
      rw [h_col]
      exact col_mem_colLattice a
    · change φ *ᵥ P.col (inr a.1) ∈ colLattice (Ô E) _
      rw [h_col]
      exact zero_mem _
  have h_second : S.isotropicRowsIndex j k⁻¹ ∣ submoduleIndex L₂ L₃ := by
    let φ : Matrix (Fin (𝔰.ϱ + 1)) μ (𝔸f E) := ((framePair k)ᴴ * J * B).toRows₁
    have h_frame : φ * P =
        fromCols 0 (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k⁻¹.val.val))ᴴ :=
      (congrArg toRows₁ h_products).trans (toRows₁_gram_framePair_isotropicFramePair k)
    have h_col (x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) : φ *ᵥ P.col x =
        (fromCols 0 (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k⁻¹.val.val))ᴴ).col x :=
      congrArg (Matrix.col · x) h_frame
    refine submoduleIndex_dvd_of_le (mulVecBilin ℕ _ φ) (colLattice_le ?_)
      (colLattice_le fun a ↦ mem_sup_left ⟨_, col_mem_colLattice (inr a), h_col (inr a)⟩)
    rintro (a | a)
    · change φ *ᵥ P.col (inl a) ∈ colLattice (Ô E) _
      rw [h_col]
      exact zero_mem _
    · change φ *ᵥ P.col (inr a.1) ∈ colLattice (Ô E) _
      rw [h_col]
      exact col_mem_colLattice a
  have hk' : IsIntMatrix (Ô E) (isotropicFramePair k) := fun a b ↦ hk a _
  have h_torsion : S.torsionIndex k ∣ submoduleIndex L₃ L₄ :=
    torsionIndex_dvd_submoduleIndex hq hk' h_pair hι
  have h₁₂ : L₁ ≤ L₂ := colLattice_le fun x ↦ by
    rcases x with a | a
    · exact col_mem_colLattice (inl a.1)
    · exact col_mem_colLattice (inr a)
  have h₂₃ : L₂ ≤ L₃ := colLattice_le fun x ↦ col_mem_colLattice _
  have h₃₄ : L₃ ≤ L₄ :=
    le_inf (colLattice_le fun x a ↦ hq.isIntMatrix_coord.mul hk' a x) LinearMap.map_le_range
  have h_chain : submoduleIndex L₁ L₂ * submoduleIndex L₂ L₃ * submoduleIndex L₃ L₄ =
      submoduleIndex L₁ L₄ := by
    rw [AddSubgroup.relIndex_mul_relIndex _ _ _ h₁₂ h₂₃,
      AddSubgroup.relIndex_mul_relIndex _ _ _ (h₁₂.trans h₂₃) h₃₄]
  exact (mul_dvd_mul (mul_dvd_mul h_first h_second) h_torsion).trans
    (h_chain.dvd.trans (submoduleIndex_colLattice_dvd_preimageLattice h_span))

end Index

end New.Filling

end GrhPort2

-- New.Spanning.RemainingTerms.LinkLattice
section GrhPort3

/-!
# The lattice of a link

Let `γ` be a term of cell rank `j`, `Λ` the lattice of a class, `A` the span of `e₁, …, e_ϱ`,
`I = A ∩ γ A`, `z` the last vector of the frame, of norm `-N`, and `M = S.M` the level of the
congruence group. The vectors of `Λ` orthogonal to `A` and `γ A` give a lattice `L¹` in the link of
`γ`, and those whose `e_a`-coordinates are divisible by `M` give the lattice `L⁺_γ`. The lattice
`L¹` is realized as an orthogonal complement: adjoin two vectors `z'`, `z''` of norm `N` to the
unimodular lattice `(Λ ∩ I^⊥)/(Λ ∩ I)` (`New.IsQuotientBasis`), and take the complement of the
isotropic lists `(e_a, z + z')` and `(γ e_a, γ z + z'')`, `a < j`.

Notions from other files:
* `linkMatrix γ` sends `t` to the middle coordinates of `t` and `γ⁻¹ t`; `link γ` is its image of
  the orthogonal complement of `A + γ A`.
* `HasCellRank j γ` says that `γ` has cell rank `j`: `NormOnePairOccursFrom j γ`, the leading
  `j`-minor of the products of the two frames is nonzero, and `S.termDisc γ ≠ 0` exactly when
  `j = ϱ + 1`.
* `isotropicRowsIndex j k` is the index, among the products of `Λ ∩ A` with the frame of `k`, of
  those from the `e_a`, `a < j`; `torsionIndex k` is the index of the lattice spanned by the
  `e_a` and `k e_a` in the integral vectors of their span.
* `isotropicFramePair γ` has the columns `e₁, …, e_ϱ` and their images under `γ`.
* `New.Filling.IsOrthogonalLift` (earlier file): vectors orthogonal to `A` and `γ A` over the
  columns of `(0 | v)`, whose first columns are a basis of `I`.

## Main definitions and results

* `New.Filling.exists_lifts_linkDiscSq_le`: the discriminant of `L¹`.
* `New.Filling.exists_hasLevelLifts_linkDiscSq_le`: the discriminant of `L⁺_γ`.
-/

namespace New.Filling

open Matrix Fintype Equiv Fin Algebra Sum Submodule RingHom Pointwise

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {τ : Type}
  {S : Filling E 𝔰} {c c' : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}

/-! ### The discriminant of `L¹` -/

/-- The first columns of an orthogonal lift, a basis of `I = A ∩ γ A`, extend to a basis of `I^⊥`
over `E` for the form `S.ratGram`: for some `y` the columns of `(u₁ | y)`, with `u₁` these first
columns, have a left inverse, are orthogonal to `I`, and are as many as the dimension of `I^⊥`. -/
lemma IsOrthogonalLift.exists_basis_orthogonal {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E} (hu : IsOrthogonalLift j γ v u) :
    ∃ (r : ℕ) (y : Matrix 𝔰.BesselIndex (Fin r) E), HasLeftInv (fromCols u.toCols₁ y) ∧
      u.toCols₁ᴴ * S.ratGram * fromCols u.toCols₁ y = 0 ∧
      card 𝔰.BesselIndex = card (IndexNotBelow j ⊕ Fin r) + card (IndexNotBelow j) := by
  -- The pairing with `u₁` is onto, as the vectors `e*_b`, `b ≥ j`, are dual to `u₁`, so its kernel
  -- `I^⊥` has the codimension `card (IndexNotBelow j)`. It contains the columns of `u₁`.
  let φ : (𝔰.BesselIndex → E) →ₗ[E] IndexNotBelow j → E :=
    (u.toCols₁ᴴ * S.ratGram).mulVecLin
  have h_dual : (eStarCols E j)ᴴ * S.ratGram * u.toCols₁ = 1 := congrArg toCols₁ hu.dual
  have h_self : u.toCols₁ᴴ * S.ratGram * u.toCols₁ = 0 := congrArg toCols₁ hu.toCols₁_mul_self
  have h_le : colSpan u.toCols₁ ≤ φ.ker := by
    rintro _ ⟨x, rfl⟩
    simp [φ, mulVec_mulVec, ← Matrix.mul_assoc, h_self]
  have h_det : ((eStarCols E j)ᴴ * S.ratGram * u.toCols₁).det ≠ 0 := by simp [h_dual]
  obtain ⟨r, y, h⟩ := exists_isKernelExtension h_det h_le
  refine ⟨r, y, h.hasLeftInv, mul_eq_zero_of_colSpan_le_ker h.colSpan_fromCols.le, ?_⟩
  have h_right : u.toCols₁ᴴ * S.ratGram * eStarCols E j = 1 := by
    simpa [Matrix.mul_assoc, Floors.IsHermitianUnit.conjTranspose_eq] using congrArg conjTranspose
      h_dual
  have h_range : φ.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun x ↦ ⟨eStarCols E j *ᵥ x, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, h_right, one_mulVec]
  have h_ker : Module.finrank E φ.ker = card (IndexNotBelow j ⊕ Fin r) := by
    rw [card_eq_finrank_colSpan h.hasLeftInv, h.colSpan_fromCols]
  calc
    card 𝔰.BesselIndex = Module.finrank E (𝔰.BesselIndex → E) :=
      (Module.finrank_fintype_fun_eq_card E).symm
    _ = Module.finrank E φ.range + Module.finrank E φ.ker :=
      φ.finrank_range_add_finrank_ker.symm
    _ = card (IndexNotBelow j ⊕ Fin r) + card (IndexNotBelow j) := by
      rw [h_range, finrank_top, h_ker, Module.finrank_fintype_fun_eq_card, add_comm]

section Classes

variable {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
  {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E} {μ : Type} [Fintype μ] [DecidableEq μ]
  {a : GL (IndexNotBelow j) (𝔸f E)} {B : Matrix 𝔰.BesselIndex μ (𝔸f E)}
  {q : Matrix μ 𝔰.BesselIndex (𝔸f E)} {ρ ρ' : Type}
  {t : Matrix 𝔰.BesselIndex ρ E} {t' : Matrix 𝔰.BesselIndex ρ' E}

variable (c q) in
/-- The coordinates of the classes modulo `I` of the rational vectors `t`, where `q` reads the
coordinates in `(Λ ∩ I^⊥)/(Λ ∩ I)` for the lattice `Λ` of the class `c`. -/
noncomputable abbrev classOf (t : Matrix 𝔰.BesselIndex ρ E) : Matrix μ ρ (𝔸f E) :=
  q * (S.classCoord c * finAdeleMatrix t)

/-- Let the first columns `u₁` of `u` span `I`. If the rational vectors `t` are orthogonal to `I`,
then in the lattice coordinates `S.classCoord c` of the class `c` they are orthogonal to every
adelic basis `u₁ a` of `I`. -/
lemma classCoord_orthogonal (ht : u.toCols₁ᴴ * S.ratGram * t = 0)
    (a : GL (IndexNotBelow j) (𝔸f E)) :
    (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram *
      (S.classCoord c * finAdeleMatrix t) = 0 := by
  classical
  rw [conjTranspose_mul, Matrix.mul_assoc a.valᴴ, Matrix.mul_assoc a.valᴴ, classCoord_gram, ht]
  simp

/-- Let `c` be a class in `S.Classes`, `Λ` its lattice, and `I` the span of the first columns
`u.toCols₁` of the rational matrix `u`. In `S.classCoord c`-coordinates, the invertible `a` turns
`u.toCols₁` into a basis of `Λ ∩ I`. Let `B` be a basis of `(Λ ∩ I^⊥)/(Λ ∩ I)` with coordinates `q`.
Take rational `t`, `t'` orthogonal to `I` for `S.ratGram`. Then their classes `classOf c q t`,
`classOf c q t'` have products for `Bᴴ * splitGram * B` equal to `tᴴ * S.ratGram * t'`, embedded in
the finite adeles by `finAdeleMatrix`. -/
lemma gram_classOf
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q)
    (ht : u.toCols₁ᴴ * S.ratGram * t = 0) (ht' : u.toCols₁ᴴ * S.ratGram * t' = 0) :
    (classOf c q t)ᴴ * (Bᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B) * classOf c q t' =
      finAdeleMatrix (tᴴ * S.ratGram * t') := by
  classical
  have h_herm : (S.latticeMiddle (𝔸f E)).splitGramᴴ = (S.latticeMiddle (𝔸f E)).splitGram :=
    (S.isUnimodular_latticeMiddle.splitGram (R := Ô E)).1
  rw [hq.gram_coord h_herm (classCoord_orthogonal ht a) (classCoord_orthogonal ht' a),
    classCoord_gram]

/-- If `u` is an orthogonal lift (`New.Filling.IsOrthogonalLift`), its first columns, a basis of
`I = A ∩ γ A`, are orthogonal to the others for the form `S.ratGram`. -/
lemma IsOrthogonalLift.toCols₁_mul_toCols₂ (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * u.toCols₂ = 0 :=
  congrArg toCols₂ hu.toCols₁_mul_self

/-- The first columns of an orthogonal lift are orthogonal to the `e_a` and the `γ e_a`. -/
lemma IsOrthogonalLift.toCols₁_mul_isotropicFramePair (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * isotropicFramePair γ = 0 :=
  -- These are columns of the frame pair of `γ`.
  Matrix.ext fun x _ ↦ congrFun₂ hu.toCols₁_mul_framePair x _

/-- The first columns of an orthogonal lift are orthogonal to `z` and `γ z`, for `z` the last
vector of the frame. -/
lemma IsOrthogonalLift.toCols₁_mul_lastPair (hu : IsOrthogonalLift j γ v u) :
    u.toCols₁ᴴ * S.ratGram * lastPair γ = 0 :=
  -- These are columns of the frame pair of `γ`.
  Matrix.ext fun x _ ↦ congrFun₂ hu.toCols₁_mul_framePair x _

/-- In the lattice coordinates of the class `c`, the vectors `e_a`, `γ e_a`, `a < j`, are the
vectors `e_a`, `k e_a` for `k = S.translateByClassReps c c' γ`. -/
lemma classCoord_mul_listPair :
    S.classCoord c * finAdeleMatrix (listPair j γ) = listPair j (S.translateByClassReps c c' γ) :=
  Matrix.ext fun x _ ↦ congrFun₂ classCoord_mul_isotropicFramePair x _

/-- Let `u` be an orthogonal lift of `v`, and let `B` be a basis with coordinates `q` of the
quotient `(Λ ∩ I^⊥)/(Λ ∩ I)` of the lattice `Λ` of the class `c`. The representatives `B q t` of the
classes of the lifts `t = u.toCols₂` of `v` are adelic combinations `u w` of the columns of `u`, and
`linkMatrix γ` again sends them to the columns of `v`. -/
lemma IsOrthogonalLift.exists_mul_classOf_eq_and_linkMatrix_mul_eq [Fintype τ] [DecidableEq τ]
    (hu : IsOrthogonalLift j γ v u)
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q) :
    ∃ w : Matrix (IndexNotBelow j ⊕ τ) τ (𝔸f E),
      B * classOf c q u.toCols₂ = S.classCoord c * finAdeleMatrix u * w ∧
      finAdeleMatrix (linkMatrix γ * u) * w = finAdeleMatrix v := by
  -- A vector `x` orthogonal to `I` is `ι (l x) + B (q x)`, for the basis `ι` of `I`.
  obtain ⟨l, -, hl⟩ := hq.exists_eq_add
  set t : Matrix 𝔰.BesselIndex τ (𝔸f E) := S.classCoord c * finAdeleMatrix u.toCols₂
  have h_split : S.classCoord c * finAdeleMatrix u =
      fromCols (S.classCoord c * finAdeleMatrix u.toCols₁) t :=
    (fromCols_toCols _).symm
  have h_class : t = S.classCoord c * finAdeleMatrix u.toCols₁ * a.val * (l * t) + B * (q * t) :=
    hl (classCoord_orthogonal hu.toCols₁_mul_toCols₂ a)
  refine ⟨fromRows (-(a.val * (l * t))) 1, ?_, ?_⟩
  · rw [h_split, fromCols_mul_fromRows, Matrix.mul_neg, Matrix.mul_one, ← Matrix.mul_assoc _ a.val]
    exact eq_neg_add_of_add_eq h_class.symm
  · rw [hu.linkMatrix_mul, finAdeleMatrix, fromCols_map, fromCols_mul_fromRows]
    simp

/-- Let `u` be an orthogonal lift of `v` at `j`. Its first columns `u₁ = u.toCols₁`, one for each
`b ≥ j`, then lie in `A`. Let `a` be an invertible matrix over the finite adeles `𝔸f E`. Write the
columns of `u₁ a` in the basis of the lattice of `c`, by `S.classCoord c`, and suppose that their
entries lie in the ring `Ô E` of integral finite adeles. Then for every `k` in the finite-adelic
unitary group, each of these columns lies in the `Ô E`-span `colLattice` of the columns
`e₁, …, e_ϱ, k e₁, …, k e_ϱ` of `isotropicFramePair k`. -/
lemma IsOrthogonalLift.col_mem_colLattice_isotropicFramePair {τ : Type} {S : Filling E 𝔰}
    {c : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E} {a : GL (IndexNotBelow j) (𝔸f E)}
    (hu : IsOrthogonalLift j γ v u)
    (h_int : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val)) (k : S.GFin)
    (x : IndexNotBelow j) :
    (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val).col x ∈
      colLattice (Ô E) (isotropicFramePair k) := by
  -- The column lies in `A`, so it is the combination of the `e_b` with its own integral entries.
  set ι : Matrix 𝔰.BesselIndex (IndexNotBelow j) (𝔸f E) :=
    S.classCoord c * finAdeleMatrix u.toCols₁ * a.val with hι
  have h_rows (b : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) : ι (inr b) x = 0 := by
    rw [hι, hu.toCols₁_eq_fromRows, classCoord_eq_fromBlocks]
    simp [Matrix.mul_apply]
  let y : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → 𝔸f E := Sum.elim (fun b ↦ ι (inl b) x) 0
  have hy_int : y ∈ intVectors (Ô E) (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) := by
    rintro (b | b)
    · exact h_int (inl b) x
    · exact zero_mem (Ô E)
  have hy_eq : isotropicFramePair k *ᵥ y = ι.col x := by
    ext (b | b)
    · simp [y, mulVec, dotProduct, Matrix.one_apply]
    · simp [y, mulVec, dotProduct, h_rows]
  exact ⟨y, hy_int, hy_eq⟩

/-- Let `u` be an orthogonal lift of `v`, and let `B` be a basis with coordinates `q` of the
quotient `(Λ ∩ I^⊥)/(Λ ∩ I)`, with Gram matrix `J₀`. Let `p` be the classes of `z` and `γ z`, for
`z` the last vector of the frame, of norm `-N`. When `J₀` is bordered to `J₀ + N⁻¹ J₀ p p* J₀`, the
classes of the lifts `u.toCols₂` have the Gram matrix of `v` for `S.linkMetric`, the form on pairs
of middle coordinates that is half the sum of the two middle forms plus `N⁻¹` times the norms of the
products with `z`. -/
lemma IsOrthogonalLift.gram_classOf_add_border (hu : IsOrthogonalLift j γ v u)
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q)
    (hN : (S.N : E) ≠ 0) :
    let J₀ : Matrix μ μ (𝔸f E) := Bᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B
    let p : Matrix μ (Unit ⊕ Unit) (𝔸f E) := classOf c q (lastPair γ)
    (classOf c q u.toCols₂)ᴴ * (J₀ + (principalIdele (.mk0 (S.N : E) hN))⁻¹ •
        (J₀ * p * pᴴ * J₀)) * classOf c q u.toCols₂ =
      finAdeleMatrix (vᴴ * S.linkMetric * v) := by
  intro J₀ p
  have h_lifts : u.toCols₁ᴴ * S.ratGram * u.toCols₂ = 0 := hu.toCols₁_mul_toCols₂
  have h_last : u.toCols₁ᴴ * S.ratGram * lastPair γ = 0 := hu.toCols₁_mul_lastPair
  have h_border : (classOf c q u.toCols₂)ᴴ * (J₀ * p * pᴴ * J₀) * classOf c q u.toCols₂ =
      (classOf c q u.toCols₂)ᴴ * J₀ * p * (pᴴ * J₀ * classOf c q u.toCols₂) := by
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, h_border,
    gram_classOf hq h_lifts h_lifts, gram_classOf hq h_lifts h_last,
    gram_classOf hq h_last h_lifts, ← hu.gram_add_border]
  simp [Matrix.map_add, Units.smul_def, Matrix.mul_assoc, finAdeleMatrix_conjTranspose,
    Floors.IsHermitianUnit.conjTranspose_eq]

/-- **Jacobi's identity in the quotient.** Let the columns of `v` have the orthogonal lifts `u`, let
`k = S.translateByClassReps c c' γ` be the finite-adelic form of `γ`, and let `B` be a basis with
coordinates `q` of `(Λ ∩ I^⊥)/(Λ ∩ I)`. Suppose that `γ` has cell rank `j`, that the frame pair of
`k` is integral, that the rank of the quotient is twice the number of indices `i < j` plus the
number of columns of `v`, and that the classes of the lifts of `v e` form a primitive matrix. Let
`F` be the classes of the `e_i` and `k e_i` with `i < j`, and `latticeIndex` the index of their
lattice in the integral vectors of their span. Then the squared discriminant `S.linkDiscSq v e` of
the lattice with basis `v e` times `latticeIndex ^ 2` is the square of `S.minorNorm j γ`, the
normalized norm of the leading minor of order `j` of the frame products of `γ`, and `F` spans the
classes of all `e_i` and `k e_i`. -/
lemma IsOrthogonalLift.linkDiscSq_mul_sq_eq [HasPrimitiveRoot5040 E] [Fintype τ] [DecidableEq τ]
    (hu : IsOrthogonalLift j γ v u) (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram
      (S.classCoord c * finAdeleMatrix u.toCols₁ * a.val) B q)
    (hj : S.HasCellRank j γ) (hk : IsIntMatrix (Ô E) (framePair (S.translateByClassReps c c' γ)))
    (h_rank : card μ = card (IndexBelow j ⊕ IndexBelow j) + card τ) {e : GL τ (𝔸f E)}
    (h_prim : IsPrimitiveMatrix (Ô E) (classOf c q u.toCols₂ * e.val)) :
    let F : Matrix μ (IndexBelow j ⊕ IndexBelow j) (𝔸f E) :=
      q * listPair j (S.translateByClassReps c c' γ)
    let latticeIndex : ℕ := submoduleIndex (intVectors (Ô E) (IndexBelow j ⊕ IndexBelow j))
      (preimageLattice (Ô E) F)
    S.linkDiscSq v e * latticeIndex ^ 2 = S.minorNorm j γ ^ 2 ∧
      ∀ x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ,
        (q * isotropicFramePair (S.translateByClassReps c c' γ)).col x ∈ colSpan F := by
  -- In the quotient adjoin `z'`, `z''` of norm `N`. Jacobi's identity compares the Gram matrix `G`
  -- of the isotropic lists `(e_a, z + z')`, `(γ e_a, γ z + z'')`, `a < j`, with that of the lifts
  -- of `v e`, which are orthogonal to these lists.
  intro F latticeIndex
  set J₀ : Matrix μ μ (𝔸f E) := Bᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B
  have h_isotropic : u.toCols₁ᴴ * S.ratGram * isotropicFramePair γ = 0 :=
    hu.toCols₁_mul_isotropicFramePair
  -- The two lists consist of columns of the isotropic pair.
  have h_list : u.toCols₁ᴴ * S.ratGram * listPair j γ = 0 :=
    Matrix.ext fun x b ↦ congrFun₂ h_isotropic x _
  have h_both : u.toCols₁ᴴ * S.ratGram * fromCols (listPair j γ) (lastPair γ) = 0 := by
    rw [mul_fromCols, h_list, hu.toCols₁_mul_lastPair, fromCols_zero]
  have h_lifts : u.toCols₁ᴴ * S.ratGram * u.toCols₂ = 0 := hu.toCols₁_mul_toCols₂
  have h_perp : (isotropicFramePair γ)ᴴ * S.ratGram * u.toCols₂ = 0 :=
    congrArg toCols₂ hu.orthogonal
  have h_perp_list : (listPair j γ)ᴴ * S.ratGram * u.toCols₂ = 0 :=
    Matrix.ext fun b x ↦ congrFun₂ h_perp _ x
  have hF : F = classOf c q (listPair j γ) := by rw [classOf, classCoord_mul_listPair]
  have hN : (S.N : E) ≠ 0 := by simp [Nat.Prime.ne_zero]
  let N : (𝔸f E)ˣ := principalIdele (.mk0 S.N hN)
  let G : Matrix ((IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit)
      ((IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit) E :=
    (fromCols (listPair j γ) (lastPair γ))ᴴ * S.ratGram *
      fromCols (listPair j γ) (lastPair γ) + fromBlocks 0 0 0 ((S.N : E) • 1)
  have hG : genIndex (finAdeleMatrix G).det =
      (S.N ^ (2 * numInfPlaces E) * S.minorNorm j γ) ^ 2 := by
    rw [← hj.abs_norm_subframeMinor, ← abs_norm_det_gram_eq_abs_norm_subframeMinor_sq,
      ← genIndex_algebraMap, RingHom.map_det]
    rfl
  have hG_gram : finAdeleMatrix G = (fromCols F (classOf c q (lastPair γ)))ᴴ * J₀ *
      fromCols F (classOf c q (lastPair γ)) + fromBlocks 0 0 0 (N • 1) := by
    rw [hF, ← mul_fromCols, ← mul_fromCols, ← fromCols_map, gram_classOf hq h_both h_both]
    simp [G, N, Matrix.map_add, fromBlocks_map, Units.smul_def]
  have h_orth : Fᴴ * J₀ * (classOf c q u.toCols₂ * e.val) = 0 := by
    rw [hF, ← Matrix.mul_assoc, gram_classOf hq h_list h_lifts, h_perp_list]
    simp
  have hG_ne : genIndex (finAdeleMatrix G).det ≠ 0 := by
    simp [hG, hj.minorNorm_pos.ne', Nat.Prime.ne_zero]
  have hJ₀ : IsUnimodular (Ô E) J₀ := hq.isUnimodular S.isUnimodular_latticeMiddle.splitGram
  have hF_int : IsIntMatrix (Ô E) F := hq.isIntMatrix_coord.mul fun x y ↦ hk x _
  let n : Matrix μ τ (𝔸f E) := classOf c q u.toCols₂ * e.val
  let p : Matrix μ (Unit ⊕ Unit) (𝔸f E) := classOf c q (lastPair γ)
  obtain ⟨h_span, h_jacobi⟩ :
      (∀ x : μ → 𝔸f E, nᴴ *ᵥ J₀ *ᵥ x = 0 → x ∈ colSpan F) ∧
        genIndex (nᴴ * (J₀ + N⁻¹ • (J₀ * p * pᴴ * J₀)) * n).det *
          latticeIndex ^ 2 *
          genIndex N.val ^ card (Unit ⊕ Unit) = genIndex (finAdeleMatrix G).det :=
    jacobi_perp_discriminant hJ₀ hF_int h_prim h_orth h_rank p N hG_gram (.inr hG_ne)
  constructor
  · -- The map to the complement of the two lists is an isometry for `S.linkMetric`.
    have h_det : (finAdeleMatrix (vᴴ * S.linkMetric * v)).det =
        algebraMap E (𝔸f E) (vᴴ * S.linkMetric * v).det := (RingHom.map_det _ _).symm
    rw [hG, gram_mul, genIndex_det_conj, hu.gram_classOf_add_border hq hN, h_det,
      genIndex_algebraMap] at h_jacobi
    have h_index : genIndex N.val = (S.N : ℝ) ^ (2 * numInfPlaces E) := by
      simp [N, genIndex_natCast, ← pow_mul, mul_comm 2]
    rw [h_index, card_sum, Fintype.card_unit] at h_jacobi
    refine mul_left_cancel₀ (a := ((S.N : ℝ) ^ (2 * numInfPlaces E)) ^ 2)
      (by simp [Nat.Prime.ne_zero]) ?_
    rw [← mul_pow, ← h_jacobi, linkDiscSq]
    ring
  · have h_zero : (classOf c q u.toCols₂ * e.val)ᴴ * J₀ *
        (q * isotropicFramePair (S.translateByClassReps c c' γ)) = 0 := by
      rw [← classCoord_mul_isotropicFramePair, conjTranspose_mul, Matrix.mul_assoc e.valᴴ,
        Matrix.mul_assoc e.valᴴ, gram_classOf hq h_lifts h_isotropic,
        orthogonal_symm Floors.IsHermitianUnit.conjTranspose_eq h_perp]
      simp
    intro x
    refine h_span _ ?_
    rw [mulVec_mulVec]
    exact funext fun b ↦ congrFun₂ h_zero b x

end Classes

variable [Fintype τ]

/-- Let `γ` be a rational element of cell rank `j` whose adelic form
`k = S.translateByClassReps c c' γ` keeps the standard lattice `Λ₀` and has the image `t` under the
reduction map `S.reduction` to the finite group `S.ResidueGL`. Let the columns of `v` be a basis of
the link of `γ`, and let `A` be the span of the isotropic `e₁, …, e_ϱ`. Let `w` be the product of
three lattice indices: `isotropicRowsIndex j k`, the same for `k⁻¹`, and `torsionIndex k`. Then for
some invertible finite-adelic `e` the columns of `v e` have integral lifts, and the squared
discriminant `linkDiscSq` of their lattice, times `w ^ 2`, is at most the square of
`S.minorNorm j γ`, which is `Nm (S.subframeMinor j γ) / N ^ (2 f)` for `-N` the norm of the last
frame vector and `f` the number of infinite places. Moreover `w ≠ 0`, that is, the three indices are
finite. -/
lemma exists_lifts_linkDiscSq_le [HasPrimitiveRoot5040 E] [DecidableEq τ]
    {t : S.ResidueGL} (hγ : γ ∈ S.termsOver c t c')
    (hj : S.HasCellRank j γ) {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    (hv : HasLeftInv v) (hL : colSpan v = link γ) :
    let k : S.GFin := S.translateByClassReps c c' γ
    let w : ℝ := S.isotropicRowsIndex j k * S.isotropicRowsIndex j k⁻¹ * S.torsionIndex k
    ∃ e : GL τ (𝔸f E),
      HasIntegralLifts c γ (finAdeleMatrix v * e.val) ∧
      S.linkDiscSq v e * w ^ 2 ≤ S.minorNorm j γ ^ 2 ∧
      w ≠ 0 := by
  -- Pass to the unimodular lattice `(Λ ∩ I^⊥)/(Λ ∩ I)`, and take for `v e` the lattice of the
  -- vectors whose lifts have integral classes.
  intro k w
  obtain ⟨u, hu⟩ : ∃ u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E,
      IsOrthogonalLift j γ v u :=
    exists_orthogonal_lift hj hL
  obtain ⟨r, y, ⟨l, hl⟩, hy_orth, h_card⟩ : ∃ (r : ℕ) (y : Matrix 𝔰.BesselIndex (Fin r) E),
      HasLeftInv (fromCols u.toCols₁ y) ∧ u.toCols₁ᴴ * S.ratGram * fromCols u.toCols₁ y = 0 ∧
        card 𝔰.BesselIndex = card (IndexNotBelow j ⊕ Fin r) + card (IndexNotBelow j) :=
    hu.exists_basis_orthogonal
  let ι₀ : Matrix 𝔰.BesselIndex (IndexNotBelow j) (𝔸f E) :=
    S.classCoord c * finAdeleMatrix u.toCols₁
  let y' : Matrix 𝔰.BesselIndex (Fin r) (𝔸f E) := S.classCoord c * finAdeleMatrix y
  have hy_inv : HasLeftInv (fromCols ι₀ y') := by
    refine ⟨finAdeleMatrix l * (classBasis c).val, ?_⟩
    rw [← mul_fromCols, ← fromCols_map]
    simp [classCoord, ← Matrix.map_mul, hl, Matrix.mul_assoc]
  have hy'_orth : ι₀ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * fromCols ι₀ y' = 0 := by
    rw [← mul_fromCols, ← fromCols_map, classCoord_gram, hy_orth]
    simp
  obtain ⟨a, B, q, hι_int, hq⟩ : ∃ (a : GL (IndexNotBelow j) (𝔸f E))
      (B : Matrix 𝔰.BesselIndex (Fin r) (𝔸f E)) (q : Matrix (Fin r) 𝔰.BesselIndex (𝔸f E)),
      IsIntMatrix (Ô E) (ι₀ * a.val) ∧
        IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram (ι₀ * a.val) B q :=
    exists_isQuotientBasis S.isUnimodular_latticeMiddle.splitGram hy_inv hy'_orth h_card
  obtain ⟨w', h_rep, h_image⟩ : ∃ w' : Matrix (IndexNotBelow j ⊕ τ) τ (𝔸f E),
      B * classOf c q u.toCols₂ = S.classCoord c * finAdeleMatrix u * w' ∧
        finAdeleMatrix (linkMatrix γ * u) * w' = finAdeleMatrix v :=
    hu.exists_mul_classOf_eq_and_linkMatrix_mul_eq hq
  have h_inv : HasLeftInv (classOf c q u.toCols₂) := by
    obtain ⟨l', hl'⟩ := hv
    have h_coord : finAdeleMatrix (linkMatrix γ) * (classBasis c).val *
        (S.classCoord c * finAdeleMatrix u) = finAdeleMatrix (linkMatrix γ * u) := by
      simp [classCoord, Matrix.mul_assoc]
    refine ⟨finAdeleMatrix l' * (finAdeleMatrix (linkMatrix γ) * (classBasis c).val * B), ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ B, h_rep, ← Matrix.mul_assoc _ _ w', h_coord,
      h_image, ← Matrix.map_mul, hl']
    simp
  obtain ⟨e, -, h_prim⟩ : ∃ e : GL τ (𝔸f E),
      preimageLattice (Ô E) (classOf c q u.toCols₂) = colLattice (Ô E) e.val ∧
        IsPrimitiveMatrix (Ô E) (classOf c q u.toCols₂ * e.val) :=
    exists_preimageLattice_eq_colLattice h_inv
  have hk_int : IsIntMatrix (Ô E) (framePair k) :=
    isIntMatrix_framePair (termsOver.isIntMatrix_translateByClassReps hγ)
  have h_rank : card (Fin r) = card (IndexBelow j ⊕ IndexBelow j) + card τ := by
    have h_link : card τ = card 𝔰.κ + 1 := by rw [card_eq_finrank_colSpan hv, hL, finrank_link]
    have h_levels : card (IndexBelow j) + card (IndexNotBelow j) = 𝔰.ϱ := by
      rw [← card_sum, card_congr (sumCompl fun a : Fin 𝔰.ϱ ↦ a.1 < j), Fintype.card_fin]
    simp only [card_sum, Fintype.card_unit, Fintype.card_fin] at h_card ⊢
    omega
  let latticeIndex : ℕ := submoduleIndex (intVectors (Ô E) (IndexBelow j ⊕ IndexBelow j))
    (preimageLattice (Ô E) (q * listPair j k))
  obtain ⟨h_eq, h_span⟩ : S.linkDiscSq v e * latticeIndex ^ 2 = S.minorNorm j γ ^ 2 ∧
      ∀ x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ, (q * isotropicFramePair k).col x ∈ colSpan (q * listPair j k) :=
    hu.linkDiscSq_mul_sq_eq hq hj hk_int h_rank h_prim
  have h_frames : (ι₀ * a.val)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * framePair k = 0 := by
    rw [← classCoord_mul_framePair (c := c) (c' := c')]
    exact classCoord_orthogonal hu.toCols₁_mul_framePair a
  have h_dvd : S.isotropicRowsIndex j k * S.isotropicRowsIndex j k⁻¹ * S.torsionIndex k ∣
      latticeIndex :=
    isotropicRowsIndex_mul_dvd_submoduleIndex hq hk_int h_frames
      (hu.col_mem_colLattice_isotropicFramePair hι_int k) h_span
  -- As the minor is not zero, the index is finite, so its divisor is nonzero and at most as large.
  have h_index_ne : latticeIndex ≠ 0 := by
    intro h_zero
    have h_minor : S.minorNorm j γ ^ 2 = 0 := by
      rw [← h_eq, h_zero]
      simp
    exact (pow_pos hj.minorNorm_pos 2).ne' h_minor
  obtain ⟨h_ne, h_le⟩ :
      S.isotropicRowsIndex j k * S.isotropicRowsIndex j k⁻¹ * S.torsionIndex k ≠ 0 ∧
        S.isotropicRowsIndex j k * S.isotropicRowsIndex j k⁻¹ * S.torsionIndex k ≤
          latticeIndex :=
    ne_zero_and_le_of_dvd h_index_ne h_dvd
  have h_lift_int : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix u * (w' * e.val)) := by
    rw [← Matrix.mul_assoc, ← h_rep, Matrix.mul_assoc]
    obtain ⟨hn_int, -⟩ := h_prim
    exact hq.isIntMatrix_basis.mul hn_int
  have h_lift_image :
      finAdeleMatrix (linkMatrix γ * u) * (w' * e.val) = finAdeleMatrix v * e.val := by
    rw [← Matrix.mul_assoc, h_image]
  refine ⟨e, ⟨IndexNotBelow j ⊕ τ, inferInstance, u, w' * e.val, hu.orthogonal, h_lift_int,
    h_lift_image⟩, ?_, ?_⟩
  · unfold w
    rw [← h_eq, linkDiscSq]
    gcongr
    exact_mod_cast h_le
  · unfold w
    exact_mod_cast h_ne

/-- For a term `γ` of cell rank `j` from `c'` to `c`, with reduction `s`, the lattice indices
`isotropicRowsIndex` at `k = h_c⁻¹ γ h_c'` and at `k⁻¹` and `torsionIndex` at `k` are finite,
that is, nonzero (an infinite index is `0`). -/
lemma isotropicRowsIndex_mul_torsionIndex_ne_zero [HasPrimitiveRoot5040 E]
    {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    S.isotropicRowsIndex j (S.translateByClassReps c c' γ) * S.isotropicRowsIndex j
      (S.translateByClassReps c c' γ)⁻¹ *
      S.torsionIndex (S.translateByClassReps c c' γ) ≠ 0 := by
  obtain ⟨v, hv_inv, hv_span⟩ : ∃ v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex)
      (Fin (Module.finrank E (link γ))) E, HasLeftInv v ∧ colSpan v = link γ :=
    exists_hasLeftInv_colSpan_eq (link γ)
  obtain ⟨-, -, -, h_ne⟩ := exists_lifts_linkDiscSq_le hγ hj hv_inv hv_span
  exact_mod_cast h_ne

/-- For a term of cell rank `j`, the index `isotropicRowsIndex` at `h_c⁻¹ γ h_c'` is finite, hence
positive. -/
lemma isotropicRowsIndex_pos [HasPrimitiveRoot5040 E] {s : S.ResidueGL}
    (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    0 < S.isotropicRowsIndex j (S.translateByClassReps c c' γ) :=
  (left_ne_zero_of_mul (left_ne_zero_of_mul
    (isotropicRowsIndex_mul_torsionIndex_ne_zero hγ hj))).pos
/-- For a term of cell rank `j`, the index `isotropicRowsIndex` at the inverse of `h_c⁻¹ γ h_c'` is
finite, hence positive. -/
lemma isotropicRowsIndex_inv_pos [HasPrimitiveRoot5040 E] {s : S.ResidueGL}
    (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    0 < S.isotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹ :=
  (right_ne_zero_of_mul (left_ne_zero_of_mul
    (isotropicRowsIndex_mul_torsionIndex_ne_zero hγ hj))).pos
/-- For a term `γ` over `(c, s, c')` (`termsOver`) of cell rank `j`, the index `torsionIndex` at
`h_c⁻¹ γ h_c'` is finite, hence positive. -/
lemma torsionIndex_pos [HasPrimitiveRoot5040 E] {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c')
    (hj : S.HasCellRank j γ) :
    0 < S.torsionIndex (S.translateByClassReps c c' γ) :=
  (right_ne_zero_of_mul (isotropicRowsIndex_mul_torsionIndex_ne_zero hγ hj)).pos

/-- The gauge `maxGauge` of a term of cell rank `j` is positive: it is the larger of
`termDiscNorm` and `N ^ f` times the norm `minorNorm` of the leading minor (`f` the number of
infinite places), divided by two positive indices. -/
lemma maxGauge_pos [HasPrimitiveRoot5040 E] {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c')
    (hj : S.HasCellRank j γ) :
    0 < S.maxGauge j c c' γ := by
  have h_minor : 0 < S.minorNorm j γ := hj.minorNorm_pos
  have hN : 0 < S.N := S.N_prime.pos
  have h_indices : 0 < (S.isotropicRowsIndex j (S.translateByClassReps c c' γ) : ℝ) *
      S.isotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹ :=
    mul_pos (Nat.cast_pos.2 (isotropicRowsIndex_pos hγ hj))
      (Nat.cast_pos.2 (isotropicRowsIndex_inv_pos hγ hj))
  have h_top : 0 < (S.N : ℝ) ^ numInfPlaces E * S.minorNorm j γ := by positivity
  rw [hj.maxGauge_eq]
  exact div_pos (lt_sup_of_lt_right h_top) h_indices

/-! ### The discriminant of `L⁺_γ` -/

variable (c γ) in
/-- The columns of `m` lie in the lattice `L⁺_γ`: they have integral lifts
(`New.Filling.HasIntegralLifts`) whose parts in the isotropic space `A` are divisible by the level
`M`. These are the lifts in `M (Λ ∩ A) ⊕ Λ⁺`, where `Λ` is the lattice of `c` and
`Λ⁺ = Λ ∩ (X₀ ⊕ E z)`, with `X₀ ⊕ E z` the middle space of the frame. -/
def HasLevelLifts (m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ (𝔸f E)) : Prop :=
  ∃ ρ : Type, ∃ (_ : Fintype ρ) (t : Matrix 𝔰.BesselIndex ρ E) (w : Matrix ρ τ (𝔸f E)),
    (isotropicFramePair γ)ᴴ * S.ratGram * t = 0 ∧
    IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix t * w) ∧
    IsIntMatrix (Ô E) (S.ideleM⁻¹ • (S.classCoord c * finAdeleMatrix t * w).toRows₁) ∧
    finAdeleMatrix (linkMatrix γ * t) * w = m

section LevelLifts

variable {σ : Type} {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ (𝔸f E)}

omit [Fintype τ] in
/-- Columns in the lattice `L⁺_γ` (`HasLevelLifts`) have integral lifts. -/
lemma HasLevelLifts.hasIntegralLifts (h_lift : HasLevelLifts c γ m) : HasIntegralLifts c γ m := by
  obtain ⟨ρ, _, t, w, h_orth, h_int, -, h_eq⟩ := h_lift
  exact ⟨ρ, _, t, w, h_orth, h_int, h_eq⟩

/-- If the columns of `m` lie in the lattice `L⁺_γ` (`HasLevelLifts`), so do those of `m V` for
every integral `V`. -/
lemma HasLevelLifts.mul (h_lift : HasLevelLifts c γ m) {V : Matrix τ σ (𝔸f E)}
    (hV : IsIntMatrix (Ô E) V) : HasLevelLifts c γ (m * V) := by
  classical
  obtain ⟨ρ, _, t, w, h_orth, h_int, h_level, rfl⟩ := h_lift
  refine ⟨ρ, inferInstance, t, w * V, h_orth, ?_, ?_, (Matrix.mul_assoc ..).symm⟩
  · rw [← Matrix.mul_assoc]
    exact h_int.mul hV
  · have h_assoc : S.ideleM⁻¹ • (S.classCoord c * finAdeleMatrix t * (w * V)).toRows₁ =
        S.ideleM⁻¹ • (S.classCoord c * finAdeleMatrix t * w).toRows₁ * V := by
      rw [← Matrix.mul_assoc, Matrix.smul_mul]
      rfl
    rw [h_assoc]
    exact h_level.mul hV

omit [Fintype τ] in
/-- If the columns of `m` lie in the lattice `L⁺_γ` (`HasLevelLifts`), then so do the columns of
`m.submatrix id e`, the columns of `m` chosen by `e`. -/
lemma HasLevelLifts.submatrix (h_lift : HasLevelLifts c γ m) (e : σ → τ) :
    HasLevelLifts c γ (m.submatrix id e) := by
  obtain ⟨ρ, _, t, w, h_orth, h_int, h_level, rfl⟩ := h_lift
  refine ⟨ρ, inferInstance, t, w.submatrix id e, h_orth, ?_, ?_, rfl⟩
  · exact fun a b ↦ h_int a (e b)
  · exact fun a b ↦ h_level a (e b)

end LevelLifts

variable [DecidableEq τ]

section Index

variable {n l : Type} {M N K : Submodule (Ô E) (n → 𝔸f E)}

/-- Let `g = S.ideleM` be the level as a unit of the finite adeles `𝔸f E`, and let `L' ≤ L` be
submodules of `n → 𝔸f E` over the ring `Ô E` of integral finite adeles. If `L'` has finite index in
`L` (`submoduleIndex L' L ≠ 0`, an infinite index being `0`), then `[L : g L] = [L' : g L']`. -/
lemma submoduleIndex_ideleM_smul_eq {L L' : Submodule (Ô E) (n → 𝔸f E)}
    (h_index : submoduleIndex L' L ≠ 0) (h_le : L' ≤ L) :
    submoduleIndex (S.ideleM • L) L = submoduleIndex (S.ideleM • L') L' := by
  -- Both sides times `[L : L']` equal `[L : g L']` (`g = S.ideleM`), via `g L' ≤ g L ≤ L` and via
  -- `g L' ≤ L' ≤ L`.
  have h_smul_le (K : Submodule (Ô E) (n → 𝔸f E)) : S.ideleM • K ≤ K :=
    Submodule.smul_le_self_of_tower (⟨_, S.ideleM_mem⟩ : Ô E) K
  have h_scale : submoduleIndex (S.ideleM • L') (S.ideleM • L) = submoduleIndex L' L :=
    AddSubgroup.relIndex_pointwise_smul S.ideleM L'.toAddSubgroup L.toAddSubgroup
  refine mul_right_cancel₀ h_index ?_
  calc
    submoduleIndex (S.ideleM • L) L * submoduleIndex L' L =
        submoduleIndex (S.ideleM • L') (S.ideleM • L) * submoduleIndex (S.ideleM • L) L := by
      rw [h_scale, mul_comm]
    _ = submoduleIndex (S.ideleM • L') L :=
      AddSubgroup.relIndex_mul_relIndex _ _ _ (Set.smul_set_mono h_le) (h_smul_le L)
    _ = submoduleIndex (S.ideleM • L') L' * submoduleIndex L' L :=
      (AddSubgroup.relIndex_mul_relIndex _ _ _ (h_smul_le L') h_le).symm

/-- The index of `N ⊓ K` in `M` is that of `K` in `M ⊓ N` times that of `N` in `M`. -/
lemma submoduleIndex_inf (M N K : Submodule (Ô E) (n → 𝔸f E)) :
    submoduleIndex (N ⊓ K) M = submoduleIndex K (M ⊓ N) * submoduleIndex N M := by
  rw [inf_comm N, inf_comm M]
  exact (AddSubgroup.relIndex_inf_mul_relIndex K.toAddSubgroup N.toAddSubgroup M.toAddSubgroup).symm

/-- If `M ≤ N`, then `N ⊓ K` and `K` have the same index in `M`. -/
lemma submoduleIndex_inf_of_le (h_le : M ≤ N) : submoduleIndex (N ⊓ K) M = submoduleIndex K M := by
  have h_one : submoduleIndex N M = 1 := AddSubgroup.relIndex_eq_one.2 h_le
  rw [submoduleIndex_inf, h_one, mul_one, inf_of_le_left h_le]

/-- If `M ≤ N`, the index in `M` of the elements of `N` that `f` maps into `L` is the index of `L`
in the image `f M`. -/
lemma submoduleIndex_inf_comap [HasPrimitiveRoot5040 E] {L : Submodule (Ô E) (l → 𝔸f E)}
    (f : (n → 𝔸f E) →ₗ[Ô E] l → 𝔸f E) (h_le : M ≤ N) :
    submoduleIndex (N ⊓ L.comap f) M = submoduleIndex L (M.map f) := by
  rw [submoduleIndex_inf_of_le h_le]
  exact AddSubgroup.relIndex_comap L.toAddSubgroup f.toAddMonoidHom M.toAddSubgroup

end Index

/-- Let `γ` be a term of cell rank `j` from `c'` to `c`, and put
`k = S.translateByClassReps c c' γ`. Column `a` of `P` holds the products of `e_a` with the frame
`k e₁, …, k e_ϱ, k z`. The lattice `L` spanned by the columns is a copy of `(Λ ∩ A)/(Λ ∩ I)`, for
`Λ` the lattice of `c`, `A` the span of the `e_a` and `I = A ∩ γ A`. The index of `M L` in `L`
divides `M ^ (2 i f)`, where `M = S.M` is the level (`S.ideleM` as a finite idele), `i = min ϱ j`
and `f` is the number of infinite places. -/
lemma submoduleIndex_ideleM_smul_isotropicRows_dvd [HasPrimitiveRoot5040 E]
    {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c') (hj : S.HasCellRank j γ) :
    let P : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) (𝔸f E) :=
      (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)))ᴴ
    submoduleIndex (S.ideleM • colLattice (Ô E) P) (colLattice (Ô E) P) ∣
      S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) := by
  -- The span `Lⱼ` of the columns `a < j` has finite index in `L` and at most `i` generators.
  let Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) (𝔸f E) :=
    (S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)
  let L : Submodule (Ô E) (Fin (𝔰.ϱ + 1) → 𝔸f E) := colLattice (Ô E) (isotropicRows Z)ᴴ
  let Zⱼ : Matrix (Fin (𝔰.ϱ + 1)) (IndexBelow j) (𝔸f E) :=
    (Z.submatrix (fun a : IndexBelow j ↦ a.1.castSucc) id)ᴴ
  let Lⱼ : Submodule (Ô E) (Fin (𝔰.ϱ + 1) → 𝔸f E) := colLattice (Ô E) Zⱼ
  have h_le : Lⱼ ≤ L := colLattice_le fun a ↦ col_mem_colLattice a.1
  have h_finite : submoduleIndex Lⱼ L ≠ 0 := (isotropicRowsIndex_pos hγ hj).ne'
  have h_level : submoduleIndex (S.ideleM • intVectors (Ô E) (IndexBelow j))
      (intVectors (Ô E) (IndexBelow j)) = S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) := by
    rw [← Nat.cast_inj (R := ℝ), submoduleIndex_smul_intVectors S.ideleM_mem, S.ideleM_val,
      genIndex_natCast, Fintype.card_subtype, Fin.card_filter_val_lt]
    push_cast
    ring
  have h_image : S.ideleM • intVectors (Ô E) (IndexBelow j) ≤
      (S.ideleM • Lⱼ).comap (Zⱼ.mulVecLin.restrictScalars (Ô E)) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨Zⱼ *ᵥ v, ⟨v, hv, rfl⟩, by simp⟩
  calc
    submoduleIndex (S.ideleM • L) L = submoduleIndex (S.ideleM • Lⱼ) Lⱼ :=
      submoduleIndex_ideleM_smul_eq h_finite h_le
    _ ∣ submoduleIndex (S.ideleM • intVectors (Ô E) (IndexBelow j))
        (intVectors (Ô E) (IndexBelow j)) := submoduleIndex_dvd_of_le _ h_image le_sup_left
    _ = S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) := h_level

omit [DecidableEq τ] [Fintype τ] in
/-- Let `A` be the span of `e₁, …, e_ϱ` and let `γ` have cell rank `j` (`S.HasCellRank j γ`). Let
`u` be an orthogonal lift of `v`. An adelic vector of `A` is a combination of the rational basis of
`I = A ∩ γ A` formed by the columns of `u.toCols₁` if its products with the rows `isotropicRows` of
`S.frameProducts γ` vanish. The columns of `ω`, in the coordinates of `A`, are such vectors. So `ω`
is `u.toCols₁.toRows₁` times its rows `b ≥ j`. -/
lemma IsOrthogonalLift.eq_mul_of_isotropicRows_mul_eq_zero {σ : Type}
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E} (hu : IsOrthogonalLift j γ v u)
    (hj : S.HasCellRank j γ) {ω : Matrix (Fin 𝔰.ϱ) σ (𝔸f E)}
    (hω : (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ * ω = 0) :
    ω = finAdeleMatrix u.toCols₁.toRows₁ * ω.submatrix (fun a : IndexNotBelow j ↦ a.1) id := by
  -- The difference has no coordinates at the indices `≥ j`, and the leading minor is not `0`.
  classical
  set d : Matrix (Fin 𝔰.ϱ) σ (𝔸f E) :=
    ω - finAdeleMatrix u.toCols₁.toRows₁ * ω.submatrix (fun a : IndexNotBelow j ↦ a.1) id with hd
  have h_above (a : Fin 𝔰.ϱ) (ha : ¬a.1 < j) (b : σ) : d a b = 0 := by
    have h_row (x : IndexNotBelow j) : u (.inl a) (.inl x) = if ⟨a, ha⟩ = x then 1 else 0 :=
      (hu.apply_inl ⟨a, ha⟩).1 x
    rw [hd, Matrix.sub_apply, Matrix.mul_apply]
    simp [h_row, apply_ite (algebraMap E (𝔸f E))]
  have h_orth : (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ * d = 0 := by
    have h_shared :
        (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ * finAdeleMatrix u.toCols₁.toRows₁ =
          0 := by
      change (finAdeleMatrix (isotropicRows (S.frameProducts γ)))ᴴ * finAdeleMatrix
        u.toCols₁.toRows₁ = 0
      rw [← finAdeleMatrix_conjTranspose, ← Matrix.map_mul,
        hu.conjTranspose_isotropicRows_mul_eq_zero]
      simp
    rw [hd, Matrix.mul_sub, hω, ← Matrix.mul_assoc, h_shared, Matrix.zero_mul, sub_zero]
  let Y : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E := paddedLeading j (S.frameProducts γ)
  have h_padded : (isotropicRows (finAdeleMatrix Y))ᴴ * d = 0 := by
    rw [← h_orth]
    refine Matrix.ext fun a b ↦ ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x.1 < j
    · simp [Y, paddedLeading, hx]
    · simp [h_above x hx]
  have h_left : (finAdeleMatrix Y⁻¹)ᴴ.submatrix castSucc id * (isotropicRows (finAdeleMatrix Y))ᴴ =
    1 := by
    have h_inv : (finAdeleMatrix Y⁻¹)ᴴ * (finAdeleMatrix Y)ᴴ = 1 := by
      rw [← conjTranspose_mul, ← Matrix.map_mul, hj.paddedLeading_mul_inv]
      simp
    calc
      _ = ((finAdeleMatrix Y⁻¹)ᴴ * (finAdeleMatrix Y)ᴴ).submatrix castSucc castSucc := rfl
      _ = 1 := by rw [h_inv, submatrix_one _ (castSucc_injective _)]
  rw [← sub_eq_zero, ← hd, ← Matrix.one_mul d, ← h_left, Matrix.mul_assoc, h_padded,
    Matrix.mul_zero]

omit [Fintype τ] [DecidableEq τ] in
/-- Let `γ` have cell rank `j`, and let the columns of `t w`, adelic combinations of rational
vectors orthogonal to `A` and `γ A`, be integral in the lattice `Λ` of `c`. Suppose that the part in
`A` of each has the same products with the frame of `γ` as some vector of `M (Λ ∩ A)`. Then their
images in the link lie in `L⁺_γ`, the lattice of the images of vectors of `Λ` orthogonal to `A` and
`γ A` whose part in `A` is divisible by `M` (`HasLevelLifts`): adding vectors of `I = A ∩ γ A` makes
the parts in `A` divisible by `M`. -/
lemma hasLevelLifts_of_col_mem (hj : S.HasCellRank j γ) {ρ : Type} [Fintype ρ]
    {t : Matrix 𝔰.BesselIndex ρ E} {w : Matrix ρ τ (𝔸f E)}
    (h_orth : (isotropicFramePair γ)ᴴ * S.ratGram * t = 0)
    (h_int : IsIntMatrix (Ô E) (S.classCoord c * finAdeleMatrix t * w))
    (h_mem : ∀ b : τ, (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ *ᵥ
        (S.classCoord c * finAdeleMatrix t * w).toRows₁.col b ∈
      S.ideleM • colLattice (Ô E) (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ) :
    HasLevelLifts c γ (finAdeleMatrix (linkMatrix γ * t) * w) := by
  classical
  obtain ⟨v, -, hv⟩ : ∃ v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex)
      (Fin (Module.finrank E (link γ))) E, HasLeftInv v ∧ colSpan v = link γ :=
    exists_hasLeftInv_colSpan_eq (link γ)
  obtain ⟨u, hu⟩ : ∃ u : Matrix 𝔰.BesselIndex
      (IndexNotBelow j ⊕ Fin (Module.finrank E (link γ))) E, IsOrthogonalLift j γ v u :=
    exists_orthogonal_lift hj hv
  set n : Matrix 𝔰.BesselIndex τ (𝔸f E) := S.classCoord c * finAdeleMatrix t * w with hn
  set P : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) (𝔸f E) :=
    (isotropicRows (finAdeleMatrix (S.frameProducts γ)))ᴴ
  have h_exists (b : τ) : ∃ ω ∈ intVectors (Ô E) (Fin 𝔰.ϱ),
      P *ᵥ n.toRows₁.col b = S.ideleM • (P *ᵥ ω) := by
    obtain ⟨_, ⟨ω, hω, rfl⟩, h_products⟩ := h_mem b
    exact ⟨ω, hω, h_products.symm⟩
  choose ω hω h_products using h_exists
  -- `ι`, the part in `A` minus `M ω`, is orthogonal to the frame of `γ`, so it lies in `I`.
  let ι : Matrix (Fin 𝔰.ϱ) τ (𝔸f E) := n.toRows₁ - S.ideleM • (of ω)ᵀ
  have hι : ι = finAdeleMatrix u.toCols₁.toRows₁ * ι.submatrix (fun a : IndexNotBelow j ↦ a.1)
    id := by
    refine hu.eq_mul_of_isotropicRows_mul_eq_zero hj (ext_col fun b ↦ ?_)
    change P *ᵥ (n.toRows₁.col b - S.ideleM • ω b) = 0
    rw [mulVec_sub, h_products b, mulVec_smul, sub_self]
  have h_shared :
      S.classCoord c * finAdeleMatrix u.toCols₁ = fromRows (finAdeleMatrix u.toCols₁.toRows₁)
        0 := by
    rw [hu.toCols₁_eq_fromRows, classCoord_eq_fromBlocks]
    ext (a | a) b <;> simp [Matrix.mul_apply, Matrix.one_apply]
  have h_new : S.classCoord c * finAdeleMatrix (fromCols t u.toCols₁) *
      fromRows w (-ι.submatrix (fun a : IndexNotBelow j ↦ a.1) id) =
        fromRows (S.ideleM • (of ω)ᵀ) n.toRows₂ := by
    rw [finAdeleMatrix, fromCols_map, mul_fromCols, fromCols_mul_fromRows, h_shared, ← hn,
      fromRows_mul, Matrix.mul_neg, ← hι, Matrix.zero_mul]
    ext (a | a) b <;> simp [ι]
  have hω_int : IsIntMatrix (Ô E) (of ω)ᵀ := fun a b ↦ hω b a
  refine ⟨ρ ⊕ IndexNotBelow j, inferInstance, fromCols t u.toCols₁,
    fromRows w (-ι.submatrix (fun a : IndexNotBelow j ↦ a.1) id), ?_, ?_, ?_, ?_⟩
  · rw [mul_fromCols, h_orth, hu.orthogonal_toCols₁, fromCols_zero]
  · rw [h_new]
    rintro (a | a) b
    · exact hω_int.smul S.ideleM_mem a b
    · exact h_int (.inr a) b
  · rwa [h_new, toRows₁_fromRows, inv_smul_smul]
  · rw [mul_fromCols, hu.linkMatrix_mul_toCols₁, finAdeleMatrix, fromCols_map,
    fromCols_mul_fromRows]
    simp

variable [HasPrimitiveRoot5040 E]

/-- Let `γ` be a term of cell rank `j` from `c'` to `c`, put `k = S.translateByClassReps c c' γ`,
and let `m` have integral entries. Column `a` of `P` holds the products of `e_a` with the frame
`k e₁, …, k e_ϱ, k z`; let `L` be the lattice spanned by the columns. Then some invertible integral
`B` has `P m x ∈ M L` for each of its columns `x`, and `genIndex (det B)`, the index of its lattice
in the integral vectors, is at most `M ^ (2 i f)`. Here `M = S.M` is the level, `i = min ϱ j` and
`f` is the number of infinite places. -/
lemma exists_basis_mulVec_mem_ideleM_smul {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c')
    (hj : S.HasCellRank j γ) {m : Matrix (Fin 𝔰.ϱ) τ (𝔸f E)} (hm : IsIntMatrix (Ô E) m) :
    let P : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ) (𝔸f E) :=
      (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)))ᴴ
    ∃ B : GL τ (𝔸f E), IsIntMatrix (Ô E) B.val ∧
      (∀ b : τ, P *ᵥ (m *ᵥ B.val.col b) ∈ S.ideleM • colLattice (Ô E) P) ∧
      genIndex B.val.det ≤ S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) := by
  intro P
  let F : (τ → 𝔸f E) →ₗ[Ô E] Fin (𝔰.ϱ + 1) → 𝔸f E := (P * m).mulVecLin.restrictScalars (Ô E)
  let K : Submodule (Ô E) (τ → 𝔸f E) :=
    intVectors (Ô E) τ ⊓ (S.ideleM • colLattice (Ô E) P).comap F
  have h_image : (intVectors (Ô E) τ).map F ≤ colLattice (Ô E) P := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨m *ᵥ x, hm.mulVec hx, mulVec_mulVec x P m⟩
  have h_dvd : submoduleIndex K (intVectors (Ô E) τ) ∣ S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) :=
    calc
      submoduleIndex K (intVectors (Ô E) τ) =
          submoduleIndex (S.ideleM • colLattice (Ô E) P) ((intVectors (Ô E) τ).map F) :=
        submoduleIndex_inf_comap F le_rfl
      _ ∣ submoduleIndex (S.ideleM • colLattice (Ô E) P) (colLattice (Ô E) P) :=
        submoduleIndex_dvd_of_le .id le_rfl
          (le_sup_of_le_left (h_image.trans_eq (Submodule.map_id _).symm))
      _ ∣ S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) :=
        submoduleIndex_ideleM_smul_isotropicRows_dvd hγ hj
  have hM : S.M ≠ 0 := by simp [Nat.Prime.ne_zero]
  obtain ⟨h_index_ne, h_index_le⟩ := ne_zero_and_le_of_dvd (pow_ne_zero _ hM) h_dvd
  obtain ⟨B, hB⟩ : ∃ B : GL τ (𝔸f E), colLattice (Ô E) B.val = K :=
    exists_colLattice_eq_of_submoduleIndex_ne_zero inf_le_left h_index_ne
  have hB_mem (b : τ) : B.val.col b ∈ K := hB.le (col_mem_colLattice b)
  have hB_int : IsIntMatrix (Ô E) B.val := fun a b ↦ (mem_inf.1 (hB_mem b)).1 a
  refine ⟨B, hB_int, fun b ↦ ?_, ?_⟩
  · rw [mulVec_mulVec]
    exact (mem_inf.1 (hB_mem b)).2
  · rw [← submoduleIndex_colLattice_intVectors hB_int, hB]
    exact_mod_cast h_index_le

/-- **The lattice of a link.** Let `E` be a CM field with a primitive root of unity of order `5040`,
and let `S : Filling E 𝔰` be data of the filling theorem. Let `γ` be a term from `c'` to `c` of cell
rank `j`, and let the columns of `v` be a basis of its link. For some invertible finite-adelic `e`
the columns of `v e` lie in the lattice `L⁺_γ`, and the torsion index `S.torsionIndex` times the
discriminant of their lattice is at most `M ^ (2 i f) 𝗀♯ / N ^ f`. Here `M = S.M` is the level,
`N = S.N` is minus the norm of the last frame vector, `i = min ϱ j`, `f` is the number of infinite
places and `𝗀♯ = S.minorGauge j c c' γ` is `Nm (S.subframeMinor j γ) / N ^ f` divided by the two
indices `isotropicRowsIndex` at `S.translateByClassReps c c' γ` and at its inverse. -/
theorem exists_hasLevelLifts_linkDiscSq_le {s : S.ResidueGL} (hγ : γ ∈ S.termsOver c s c')
    (hj : S.HasCellRank j γ) {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} (hv : HasLeftInv v)
    (hL : colSpan v = link γ) :
    ∃ e : GL τ (𝔸f E), HasLevelLifts c γ (finAdeleMatrix v * e.val) ∧
      S.torsionIndex (S.translateByClassReps c c' γ) ^ 2 * S.linkDiscSq v e ≤
        (S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) * S.minorGauge j c c' γ /
          S.N ^ numInfPlaces E) ^ 2 := by
  -- Start from the lattice `v e` with integral lifts `t w`, whose part in `A` is `m`. The vectors
  -- `x` for which `m x` is divisible by `M` modulo `A ∩ γ A` have a basis `B` of index at most
  -- `M ^ (2 i f)`, so the lattice of `v e B` is the one sought.
  obtain ⟨e, ⟨ρ, _, t, w, h_orth, h_int, h_eq⟩, h_disc, h_ne⟩ :=
    exists_lifts_linkDiscSq_le hγ hj hv hL
  let m : Matrix (Fin 𝔰.ϱ) τ (𝔸f E) := (S.classCoord c * finAdeleMatrix t * w).toRows₁
  have hm : IsIntMatrix (Ô E) m := fun a b ↦ h_int (.inl a) b
  obtain ⟨B, hB_int, hB_mem, hB_det⟩ := exists_basis_mulVec_mem_ideleM_smul hγ hj hm
  refine ⟨e * B, ?_, ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, ← h_eq, Matrix.mul_assoc]
    refine hasLevelLifts_of_col_mem (c := c) hj h_orth ?_ fun b ↦ ?_
    · rw [← Matrix.mul_assoc]
      exact h_int.mul hB_int
    · rw [← Matrix.mul_assoc, ← frameGram_translateByClassReps (c := c) (c' := c')]
      exact hB_mem b
  · have h_mul : S.linkDiscSq v (e * B) = S.linkDiscSq v e * genIndex B.val.det ^ 2 := by
      simp [linkDiscSq, mul_pow, mul_assoc]
    have h_nonneg : 0 ≤ S.linkDiscSq v e := by
      rw [linkDiscSq]
      positivity
    have h_det : 0 < genIndex B.val.det := genIndex_pos B.det
    have hN : (S.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
    set i₁ : ℝ := (S.isotropicRowsIndex j (S.translateByClassReps c c' γ) : ℝ)
    set i₂ : ℝ := (S.isotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹ : ℝ)
    set i₃ : ℝ := (S.torsionIndex (S.translateByClassReps c c' γ) : ℝ)
    set G : ℝ := (S.M : ℝ) ^ (2 * min 𝔰.ϱ j * numInfPlaces E)
    have h_indices : i₁ * i₂ ≠ 0 := left_ne_zero_of_mul h_ne
    calc
      i₃ ^ 2 * S.linkDiscSq v (e * B)
        ≤ i₃ ^ 2 * (S.linkDiscSq v e * G ^ 2) := by grw [h_mul, hB_det]
      _ = G ^ 2 * (S.linkDiscSq v e * (i₁ * i₂ * i₃) ^ 2) / (i₁ * i₂) ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 h_indices)]
        ring
      _ ≤ G ^ 2 * S.minorNorm j γ ^ 2 / (i₁ * i₂) ^ 2 := by grw [h_disc]
      _ = (G * S.minorGauge j c c' γ / S.N ^ numInfPlaces E) ^ 2 := by
        have h_gauge : S.minorGauge j c c' γ =
            (S.N : ℝ) ^ numInfPlaces E * S.minorNorm j γ / (i₁ * i₂) := hj.minorGauge_eq c c'
        rw [h_gauge]
        field_simp

end New.Filling

end GrhPort3

-- New.Spanning.RemainingTerms.OneRealPlace
section GrhPort4

/-!
# The weight of Schur's test at one real place

`New.Shape.G₁` is the unitary group of the form `New.Shape.J₁`, which consists of `ϱ` hyperbolic
planes, a positive part `X₀` indexed by `κ` and one negative vector `z`. The frame is
`f = (e₁, …, e_ϱ, z)`, `A` is the span of the `e_a`, and `V₋` is the `-1` eigenspace of `J₁`. The
weight is a power `ν(y) ^ (-(k + i))`, `k = dim X₀`, of the ratio of the volumes of the projections
of the frames `γ f` and `f` to the negative space `y V₋`. Let norm-one pairs occur for `γ` from
level `j` and put `i = min ϱ j`. Then `ν(y)` can be computed modulo `I = A ∩ γ A`, on the subframe
`e₁, …, e_i, z`. It is bounded from below by a multiple of `det (1 + v vᴴ)`, where the columns of
`v` lie in `X₀` and move affinely when `y` is moved by a unipotent element `g` that fixes the frame.
Since `ν` for `γ` at `g y` is `ν` for `g⁻¹ γ` at `y`, the point `y` stays fixed here and `γ` is
replaced by `g⁻¹ γ`.

Notions from other files:
* `New.Shape.frameCols`, `New.Shape.definiteCols`: the matrices with the vectors of the frame,
  respectively the basis of `X₀`, as columns.
* `New.realFrameGram γ`: the matrix of the products of `f` with `γ f`.
* `New.NormOnePairOccursFrom j γ`: at each index from `j` on, the flags of `f` and `γ f` share a
  vector, with leading coefficients `c` and `1` for one fixed `c` of modulus `1`.

## Main definitions and results

* `New.volumeRatio`: the ratio `ν(y)` of the two volumes.
* `New.RealPlace.IsNegativeBasis.volumeRatio_eq`: `ν(y)` in a basis of `y V₋ ∩ I^⊥`.
* `New.RealPlace.IsTriangularBasis.norm_det_mul_le_volumeRatio`: the lower bound for `ν(y)`.
* `New.RealPlace.differenceX₀_eq_add`: the dependence of `v` on the unipotent element.
* `New.RealPlace.exists_majorant_volumeRatio_inv_pow`: an integrable majorant of `ν ^ (-(k + i))`.
-/

noncomputable section

namespace New

open Fintype Matrix MeasureTheory Real ComplexOrder Norms.L2Operator RealPlace Fin
  IsHermitianInvolution

variable {𝔰 : Shape}

section Frame

variable (γ : 𝔰.G₁)

/-- The volume, up to a constant factor, of the projection of the frame to the negative space
`γ V₋`, where `V₋` is the `-1` eigenspace of `J₁`: the modulus of the determinant of the products
of the frame with the basis `γ (1 - J₁) frameCols` of `γ V₋`. -/
def frameVolume : ℝ := ‖(((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * γ⁻¹.val.val * 𝔰.frameCols).det‖

/-- The coordinates in `X₀` of the vectors of the frame moved by `γ`, as columns. -/
def RealPlace.frameX₀Part : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) ℂ :=
  𝔰.definiteColsᴴ * γ.val.val * 𝔰.frameCols

/-- A vector `w` whose products with the columns of `(1 - J₁) * frameCols` vanish is fixed by `J₁`:
`J₁ w = w`. -/
lemma RealPlace.J₁_mulVec_eq_self {w : 𝔰.BesselIndex → ℂ}
    (hw : ((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ *ᵥ w = 0) : 𝔰.J₁ *ᵥ w = w := by
  ext a
  obtain a | (a | a) | a := a <;>
    simp_all [inclMatrix, dotProduct, mulVec, Matrix.mul_apply,
      funext_iff, forall_fin_succ', add_neg_eq_zero, J₁_eq, Matrix.one_apply]

/-- The hermitian form `J₁` on the combination `frameCols *ᵥ x` of the frame vectors equals
`-‖x top‖ ^ 2`, where `x top` is the coefficient of `z`. -/
lemma RealPlace.form_frameCols_mulVec (x : Fin (𝔰.ϱ + 1) → ℂ) :
    star (𝔰.frameCols *ᵥ x) ⬝ᵥ 𝔰.J₁ *ᵥ 𝔰.frameCols *ᵥ x = -(‖x 𝔰.top‖ ^ 2 : ℝ) := by
  simp [inclMatrix, dotProduct, mulVec, Matrix.mul_apply, sum_univ_castSucc, J₁_eq,
    RCLike.conj_mul, Matrix.one_apply]

/-- For `γ ∈ G₁`, the volume `frameVolume γ` of the projection of the frame `e₁, …, e_ϱ, z` to the
negative space `γ V₋` is positive. -/
lemma frameVolume_pos (γ : 𝔰.G₁) : 0 < frameVolume γ := by
  -- Let `v` be in the kernel and `w = γ⁻¹ (frameCols v)`. Then `w` is fixed by `J₁`, so its form
  -- is `|w| ^ 2`; the form is `≤ 0` on the span of the frame and `γ⁻¹` preserves it, so `w = 0`
  -- and `v = 0`.
  simp_rw [frameVolume, norm_pos_iff, ← exists_mulVec_eq_zero_iff.not, ← mulVec_mulVec]
  intro ⟨v, hv, h_ker⟩
  set w : 𝔰.BesselIndex → ℂ := γ⁻¹.val.val *ᵥ 𝔰.frameCols *ᵥ v
  have h_fix : 𝔰.J₁ *ᵥ w = w := J₁_mulVec_eq_self h_ker
  have h_form : star w ⬝ᵥ w = -(‖v 𝔰.top‖ ^ 2 : ℝ) := by
    calc
      _ = star w ⬝ᵥ 𝔰.J₁ *ᵥ w := by rw [h_fix]
      _ = star (𝔰.frameCols *ᵥ v) ⬝ᵥ 𝔰.J₁ *ᵥ 𝔰.frameCols *ᵥ v := U.form_mulVec_mulVec γ⁻¹ _ _
      _ = _ := form_frameCols_mulVec v
  have hw_zero : w = 0 :=
    dotProduct_star_self_pos_iff.not_left.1 (by simp [h_form, not_lt_of_ge])
  have hv_image : 𝔰.frameCols *ᵥ v = 0 := by simpa [w] using congrArg (γ.val.val *ᵥ ·) hw_zero
  -- Apply the left inverse `frameColsᴴ` of `frameCols`.
  simpa [inclMatrix_gram_eq_one besselFrame_injective, hv] using
    congrArg (𝔰.frameColsᴴ *ᵥ ·) hv_image

/-- The volume does not change when the point `y` is moved by a unipotent element `γ` that fixes
every vector of the frame. -/
lemma frameVolume_mul_left (hγ : γ ∈ besselU0) (y : 𝔰.G₁) :
    frameVolume (γ * y) = frameVolume y := by
  -- `γ⁻¹` fixes every frame vector, so it drops out of
  -- `(γ y)⁻¹ frameCols = y⁻¹ γ⁻¹ frameCols`.
  have h_fix : γ⁻¹.val.val * 𝔰.frameCols = 𝔰.frameCols := by
    obtain ⟨q, hq⟩ := mem_besselU0_iff_unipotentOf.1 (inv_mem hγ)
    simp [val_unipotentOf_coe, hq, Matrix.sub_mul, Matrix.mul_assoc, Matrix.add_mul,
      forall_fin_succ', inclMatrix_gram_eq_zero]
  simp only [frameVolume, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc,
    h_fix]

@[fun_prop]
lemma continuous_frameVolume : Continuous (frameVolume : 𝔰.G₁ → ℝ) := by fun_prop [frameVolume]

/-- The ratio `ν(y)` of the volumes of the projections of the frame of `γ` and of the standard
frame to the negative space `y V₋`. Vectors shared by the two flags cancel in it
(`New.RealPlace.IsNegativeBasis.volumeRatio_eq`). -/
def volumeRatio (y : 𝔰.G₁) : ℝ := frameVolume (γ⁻¹ * y) / frameVolume y

lemma volumeRatio_pos (y : 𝔰.G₁) : 0 < volumeRatio γ y :=
  div_pos (frameVolume_pos _) (frameVolume_pos _)

/-- `volumeRatio` for `γ⁻¹` at the point `γ⁻¹ * y` is the inverse of `volumeRatio` for `γ` at `y`:
exchanging the two frames inverts the ratio. -/
lemma volumeRatio_inv (y : 𝔰.G₁) : volumeRatio γ⁻¹ (γ⁻¹ * y) = (volumeRatio γ y)⁻¹ := by
  rw [volumeRatio, volumeRatio, inv_inv, mul_inv_cancel_left, inv_div]

/-- For a unipotent element `u` that fixes the frame, the ratio for `γ` at the point `u y` is the
ratio for `u⁻¹ γ` at the point `y`. -/
lemma volumeRatio_mul_left {u : 𝔰.G₁} (hu : u ∈ besselU0) (y : 𝔰.G₁) :
    volumeRatio γ (u * y) = volumeRatio (u⁻¹ * γ) y := by
  rw [volumeRatio, volumeRatio, frameVolume_mul_left u hu, _root_.mul_inv_rev, inv_inv, mul_assoc]

@[fun_prop]
lemma measurable_volumeRatio : Measurable (volumeRatio γ) := by fun_prop [volumeRatio]

/-- For `γ ∈ G₁`, the form `J₁` is negative semidefinite on the span of the frame `γ f`, where
`f = (e₁, …, e_ϱ, z)` is given by the columns of `frameCols`: for any matrix `a` of coefficients,
minus the Gram matrix for `J₁` of the columns of `γ f a` is positive semidefinite. -/
lemma RealPlace.posSemidef_neg_gram_mul_frameCols (γ : 𝔰.G₁) {m : Type} [Fintype m]
    (a : Matrix (Fin 𝔰.n) m ℂ) :
    (-((γ.val.val * (𝔰.frameCols * a))ᴴ * 𝔰.J₁ *
      (γ.val.val * (𝔰.frameCols * a)))).PosSemidef := by
  have h_gram : (𝔰.frameCols * a)ᴴ * 𝔰.J₁ * (𝔰.frameCols * a) =
      -((𝔰.zColᴴ * 𝔰.frameCols * a)ᴴ * (𝔰.zColᴴ * 𝔰.frameCols * a)) := by
    simp [J₁_eq, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc, forall_fin_succ',
      inclMatrix_gram_mul_eq_zero, Matrix.sub_mul]
  rw [U.gram_invariant, h_gram, neg_neg]
  exact posSemidef_conjTranspose_mul_self _

/-- Let `X₀` be the positive definite part of the form `J₁`; its basis vectors are the columns of
`definiteCols`, so `definiteColsᴴ * Y` holds the coordinates in `X₀` of the columns of `Y`. If
these columns are orthogonal for `J₁` to the frame `e₁, …, e_ϱ, z`, their Gram matrix for `J₁` is
the Euclidean Gram matrix of their coordinates in `X₀`. -/
lemma RealPlace.gram_definiteCols_mul_eq {m : Type} {Y : Matrix 𝔰.BesselIndex m ℂ}
    (hY : 𝔰.frameColsᴴ * 𝔰.J₁ * Y = 0) :
    (𝔰.definiteColsᴴ * Y)ᴴ * (𝔰.definiteColsᴴ * Y) = Yᴴ * 𝔰.J₁ * Y := by
  obtain ⟨h_eStar, h_z⟩ :
      (∀ (a : Fin 𝔰.ϱ) (l : m), Y (eStar a) l = 0) ∧ ∀ l : m, Y 𝔰.z l = 0 := by
    simpa [← ext_iff, inclMatrix, splitGram, middleGram, Matrix.mul_apply, Matrix.one_apply,
      forall_fin_succ'] using hY
  simp [← Matrix.ext_iff, inclMatrix, splitGram, middleGram, Matrix.mul_apply, Matrix.one_apply, h_eStar,
    h_z]

/-- The left inverse of `frameCols` that vanishes on the orthogonal complement of the negative
space `y V₋`. It gives the coordinates of the projection to `y V₋` in the projected frame. -/
def RealPlace.frameLeftInverse (y : 𝔰.G₁) : Matrix (Fin 𝔰.n) 𝔰.BesselIndex ℂ :=
  (((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * y⁻¹.val.val * 𝔰.frameCols)⁻¹ *
    (((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * y⁻¹.val.val)

lemma RealPlace.frameLeftInverse_mul_frameCols (y : 𝔰.G₁) :
    frameLeftInverse y * 𝔰.frameCols = 1 := by
  simpa [frameLeftInverse, Matrix.mul_assoc] using
    nonsing_inv_mul _ (norm_pos_iff.1 (frameVolume_pos y)).isUnit

/-- The ratio is the modulus of the determinant of the projection of `γ f` to `y V₋`, written in
the basis given by the projection of `f`. -/
lemma RealPlace.volumeRatio_eq_norm_det (y : 𝔰.G₁) :
    volumeRatio γ y = ‖(frameLeftInverse y * γ.val.val * 𝔰.frameCols).det‖ := by
  simp [volumeRatio, frameVolume, frameLeftInverse, Matrix.mul_assoc, div_eq_inv_mul]

/-- The form on the span of the frame is minus the squared modulus of the coefficient of `z`. -/
lemma RealPlace.frameCols_J₁_gram :
    𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols = diagonal (Pi.single 𝔰.top (-1)) := by
  ext a b
  cases a using lastCases <;> cases b using lastCases <;>
    simp [inclMatrix, splitGram, middleGram, Matrix.mul_apply, Matrix.one_apply, diagonal_apply,
      (castSucc_lt_last _).ne']

lemma RealPlace.realFrameGram_eq :
    realFrameGram γ = 𝔰.frameColsᴴ * 𝔰.J₁ * (γ.val.val * 𝔰.frameCols) := by
  simp [← Matrix.ext_iff, inclMatrix, frameGram, Matrix.mul_apply, Matrix.one_apply]

/-- If the vector `frameCols x = γ frameCols x'` lies in the span of the frame `f` and in the span
of `γ f`, then its products with the frame `γ f` are `(0, …, 0, -x' top)`. That is,
`(realFrameGram γ)ᴴ x = Pi.single top (-x' top)`. Here `realFrameGram γ` is the matrix of the
products `h(f_j, γ f_l)` of the frame with its translate by `γ`, and `top` is the index of `z`. Also
the coefficients `x top` and `x' top` of `z` have the same modulus. -/
lemma RealPlace.conjTranspose_realFrameGram_mulVec {γ : 𝔰.G₁} {x x' : Fin 𝔰.n → ℂ}
    (h_shared : γ.val.val *ᵥ 𝔰.frameCols *ᵥ x' = 𝔰.frameCols *ᵥ x) :
    (realFrameGram γ)ᴴ *ᵥ x = Pi.single 𝔰.top (-x' 𝔰.top) ∧ ‖x' 𝔰.top‖ = ‖x 𝔰.top‖ := by
  have h_diagonal (w : Fin 𝔰.n → ℂ) :
      (𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols) *ᵥ w = Pi.single 𝔰.top (-w 𝔰.top) := by
    ext a
    rw [frameCols_J₁_gram, mulVec_diagonal]
    cases a using lastCases <;> simp
  constructor
  · rw [← h_diagonal, ← U.gram_invariant γ, ← mulVec_mulVec, ← mulVec_mulVec x', h_shared,
      realFrameGram_eq, mulVec_mulVec]
    simp [Matrix.mul_assoc, isHermitian.eq]
  · have h_form : star (γ.val.val *ᵥ 𝔰.frameCols *ᵥ x') ⬝ᵥ
        𝔰.J₁ *ᵥ γ.val.val *ᵥ 𝔰.frameCols *ᵥ x' =
        star (𝔰.frameCols *ᵥ x') ⬝ᵥ 𝔰.J₁ *ᵥ 𝔰.frameCols *ᵥ x' :=
      U.form_mulVec_mulVec γ _ _
    rw [h_shared, form_frameCols_mulVec, form_frameCols_mulVec, neg_inj, Complex.ofReal_inj]
      at h_form
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h_form.symm

/-- An element `y` preserves the form `J₁`, so `J₁ y = (y⁻¹)ᴴ J₁`. -/
lemma RealPlace.J₁_mul_coe (y : 𝔰.G₁) : 𝔰.J₁ * y.val.val = y⁻¹.val.valᴴ * 𝔰.J₁ := by
  simpa using U.form_mul_inv_eq y⁻¹

/-- The columns of `(1 - J₁) * frameCols` lie in the `-1` eigenspace of `J₁`, that is `J₁ * ((1 -
J₁) * frameCols) = -((1 - J₁) * frameCols)`. -/
lemma RealPlace.J₁_mul_one_sub_J₁_mul :
    𝔰.J₁ * ((1 - 𝔰.J₁) * 𝔰.frameCols) = -((1 - 𝔰.J₁) * 𝔰.frameCols) := by
  rw [← Matrix.mul_assoc, mul_sub, mul_one, mul_self, ← Matrix.neg_mul, neg_sub]

/-- An element `y` preserves the form `J₁`, so `J₁ (y⁻¹)ᴴ = y J₁`. -/
lemma RealPlace.J₁_mul_inv_conjTranspose (y : 𝔰.G₁) :
    𝔰.J₁ * y⁻¹.val.valᴴ = y.val.val * 𝔰.J₁ := by
  calc
    _ = 𝔰.J₁ * (y⁻¹.val.valᴴ * 𝔰.J₁) * 𝔰.J₁ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_self, Matrix.mul_one]
    _ = y.val.val * 𝔰.J₁ := by rw [← J₁_mul_coe, ← Matrix.mul_assoc 𝔰.J₁, mul_self, Matrix.one_mul]

/-- The columns of `J₁ Bᴴ`, `B = frameLeftInverse y`, are combinations of the columns of
`y (1 - J₁) frameCols`, which form a basis of the negative space `y V₋`. -/
lemma RealPlace.J₁_mul_frameLeftInverse_conjTranspose (y : 𝔰.G₁) :
    𝔰.J₁ * (frameLeftInverse y)ᴴ = -(y.val.val * ((1 - 𝔰.J₁) * 𝔰.frameCols) *
      (((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * y⁻¹.val.val * 𝔰.frameCols)ᴴ⁻¹) := by
  rw [frameLeftInverse, conjTranspose_mul, conjTranspose_mul _ y⁻¹.val.val,
    conjTranspose_conjTranspose, conjTranspose_nonsing_inv, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc 𝔰.J₁, J₁_mul_inv_conjTranspose, Matrix.mul_assoc y.val.val,
    J₁_mul_one_sub_J₁_mul, Matrix.mul_neg, Matrix.neg_mul]

/-- The `-1` eigenspace `V₋` of `J₁` is spanned by the columns of `(1 - J₁) * frameCols`: a matrix
`W` with `J₁ * W = -W` equals `(1 - J₁) * frameCols * a` for some matrix `a`. -/
lemma RealPlace.exists_eq_one_sub_J₁_mul {m : Type} {W : Matrix 𝔰.BesselIndex m ℂ}
    (hW : 𝔰.J₁ * W = -W) :
    ∃ a : Matrix (Fin 𝔰.n) m ℂ, W = (1 - 𝔰.J₁) * 𝔰.frameCols * a := by
  obtain ⟨h_eStar, h_X₀, -⟩ : (∀ (b : Fin 𝔰.ϱ) (l : m), W (eStar b) l = -W (.inl b) l) ∧
      (∀ (x : 𝔰.κ) (l : m), W (𝔰.indexX₀ x) l = -W (𝔰.indexX₀ x) l) ∧
      ∀ (b : Fin 𝔰.ϱ) (l : m), W (.inl b) l = -W (eStar b) l := by
    simpa [← ext_iff, J₁_eq, inclMatrix, Matrix.mul_apply, Matrix.one_apply, sum_univ_castSucc] using hW
  have h_X₀_zero (x : 𝔰.κ) (l : m) : W (.inr (.inl (.inl x))) l = 0 := self_eq_neg.1 (h_X₀ x l)
  refine ⟨of fun a l ↦ lastCases (W 𝔰.z l / 2) (fun b ↦ W (.inl b) l) a, ?_⟩
  ext b l
  obtain b | (b | ⟨⟩) | b := b <;>
    simp [J₁_eq, inclMatrix, Matrix.mul_apply, Matrix.one_apply, sum_univ_castSucc, h_eStar,
      h_X₀_zero, one_add_one_eq_two, mul_div_cancel₀]

/-- A vector of the negative space `y V₋` is determined by its products for `J₁` with the frame
`f`. Let `B = frameLeftInverse y` be the left inverse of `frameCols` (so `B f = 1`) that vanishes
on the orthogonal complement of `y V₋` for `J₁`. If the columns of `y⁻¹ ω` lie in the `-1`
eigenspace `V₋` of `J₁`, then `ω` is `J₁ Bᴴ` times the matrix `fᴴ J₁ ω` of these products. -/
lemma RealPlace.eq_mul_of_J₁_mul_eq_neg {m : Type} {y : 𝔰.G₁} {ω : Matrix 𝔰.BesselIndex m ℂ}
    (hω : 𝔰.J₁ * (y⁻¹.val.val * ω) = -(y⁻¹.val.val * ω)) :
    ω = 𝔰.J₁ * (frameLeftInverse y)ᴴ * (𝔰.frameColsᴴ * 𝔰.J₁ * ω) := by
  -- Write `y⁻¹ ω = (1 - J₁) f a`; both sides equal `y (1 - J₁) f a`.
  obtain ⟨a, ha⟩ :
      ∃ a : Matrix (Fin 𝔰.n) m ℂ, y⁻¹.val.val * ω = (1 - 𝔰.J₁) * 𝔰.frameCols * a :=
    exists_eq_one_sub_J₁_mul hω
  obtain rfl : ω = y.val.val * ((1 - 𝔰.J₁) * 𝔰.frameCols * a) := by
    rw [← ha, ← Matrix.mul_assoc]
    simp
  set M : 𝔰.FrameMatrix := ((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ * y⁻¹.val.val * 𝔰.frameCols with hM
  have hM_det : IsUnit Mᴴ.det := by
    rw [det_conjTranspose]
    exact (norm_pos_iff.1 (frameVolume_pos y)).isUnit.star
  have h_products :
      𝔰.frameColsᴴ * 𝔰.J₁ * (y.val.val * ((1 - 𝔰.J₁) * 𝔰.frameCols * a)) = -(Mᴴ * a) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc 𝔰.J₁, J₁_mul_coe, Matrix.mul_assoc,
      ← Matrix.mul_assoc 𝔰.J₁, J₁_mul_one_sub_J₁_mul, hM]
    simp [Matrix.mul_assoc]
  rw [h_products, J₁_mul_frameLeftInverse_conjTranspose, ← hM, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, Matrix.mul_assoc _ Mᴴ⁻¹, nonsing_inv_mul_cancel_left _ _ hM_det,
    Matrix.mul_assoc y.val.val]

/-- Let the columns of `inclMatrix ℂ e` be the basis vectors at the indices `e l`, and let `pᴴ`
be a left inverse of this matrix. Suppose that for each other index `b` the matrix `N` maps a
vector `x'` to a vector `x` in the kernel of `pᴴ`, both with last nonzero coefficient at `b`,
that of `x'` equal to `1` and that of `x` of modulus `1`. Then `|det N|` is the modulus of the
determinant of the product of `pᴴ`, `N` and `inclMatrix ℂ e`. -/
lemma RealPlace.norm_det_eq_norm_det_mul_inclMatrix {n m : ℕ} {e : Fin m → Fin n}
    {N : Matrix (Fin n) (Fin n) ℂ} {p : Matrix (Fin n) (Fin m) ℂ} (hp : pᴴ * inclMatrix ℂ e = 1)
    (h_off : ∀ b : Fin n, b ∉ Set.range e → ∃ x x' : Fin n → ℂ, N *ᵥ x' = x ∧ pᴴ *ᵥ x = 0 ∧
      ‖x b‖ = 1 ∧ x' b = 1 ∧ ∀ a : Fin n, a > b → x a = 0 ∧ x' a = 0) :
    ‖N.det‖ = ‖(pᴴ * (N * inclMatrix ℂ e)).det‖ := by
  -- `N` and `M = 1 + (N e - e) pᴴ` differ by two triangular changes of basis.
  let M : Matrix (Fin n) (Fin n) ℂ := 1 + (N * inclMatrix ℂ e - inclMatrix ℂ e) * pᴴ
  have h_col (b : Fin n) : ∃ x x' : Fin n → ℂ, N *ᵥ x' = M *ᵥ x ∧
      ‖x b‖ = 1 ∧ x' b = 1 ∧ ∀ a : Fin n, a > b → x a = 0 ∧ x' a = 0 := by
    by_cases hb : b ∈ Set.range e
    · obtain ⟨l, rfl⟩ := hb
      have h_single : Pi.single (e l) (1 : ℂ) = inclMatrix ℂ e *ᵥ Pi.single l 1 := by
        simp [funext_iff, inclMatrix, Matrix.one_apply, Pi.single_apply]
      refine ⟨Pi.single (e l) 1, Pi.single (e l) 1, ?_, by simp, by simp,
        fun a ha ↦ by simp [ha.ne']⟩
      simp only [h_single, mulVec_mulVec, M, Matrix.add_mul, Matrix.mul_assoc, hp, Matrix.one_mul,
        Matrix.mul_one, add_sub_cancel]
    · obtain ⟨x, x', h_map, h_ker, h_lead⟩ := h_off b hb
      exact ⟨x, x', by simp [M, add_mulVec, ← mulVec_mulVec, h_ker, h_map], h_lead⟩
  choose x x' h_eq h_norm h_lead h_above using h_col
  have h_mat : N * (of x')ᵀ = M * (of x)ᵀ := ext_col h_eq
  have hx : ‖(of x).det‖ = 1 := by
    simp [det_of_isLowerTriangular (of x) fun a b hab ↦ (h_above a b hab).1, h_norm]
  have hx' : (of x').det = 1 := by
    simp [det_of_isLowerTriangular (of x') fun a b hab ↦ (h_above a b hab).2, h_lead]
  have h_dets : ‖N.det‖ = ‖M.det‖ := by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ ‖A.det‖) h_mat
    rw [det_mul, det_mul, det_transpose, det_transpose, hx', mul_one, norm_mul, hx, mul_one] at h
    exact h
  rw [h_dets, det_one_add_mul_comm, Matrix.mul_sub, hp, add_sub_cancel]

end Frame

section Subframe

variable {γ : 𝔰.G₁} {i j : ℕ} (hi : i ≤ 𝔰.ϱ) {y : 𝔰.G₁}

/-- The indices of the subframe `e₁, …, e_i, z` among those of the frame. -/
def RealPlace.subframeIndex : Fin (i + 1) → Fin (𝔰.ϱ + 1) :=
  lastCases 𝔰.top fun l ↦ (castLE hi l).castSucc

@[simp]
lemma RealPlace.subframeIndex_castSucc (l : Fin i) :
    subframeIndex hi l.castSucc = (castLE hi l).castSucc :=
  lastCases_castSucc l

@[simp]
lemma RealPlace.subframeIndex_last : subframeIndex hi (last i) = 𝔰.top := lastCases_last

lemma RealPlace.subframeIndex_injective : (subframeIndex hi).Injective := by
  intro l l' h
  cases l using lastCases <;> cases l' using lastCases <;> simp_all [Fin.ext_iff] <;> lia

/-- For `i = ϱ` the subframe is the whole frame, with the same indices. -/
lemma RealPlace.subframeIndex_self (b : Fin (𝔰.ϱ + 1)) : subframeIndex le_rfl b = b := by
  cases b using lastCases <;> simp

/-- An index of the frame outside the subframe `e₁, …, e_i, z` is that of a vector `e_{b+1}` with
`i ≤ b < ϱ`. -/
lemma RealPlace.le_and_ne_top_of_notMem_range {b : Fin (𝔰.ϱ + 1)}
    (hb : b ∉ Set.range (subframeIndex hi)) : i ≤ b ∧ b ≠ 𝔰.top :=
  ⟨not_lt.1 fun h ↦ hb ⟨castSucc ⟨b, h⟩, subframeIndex_castSucc hi _⟩,
    fun h ↦ hb ⟨last i, (subframeIndex_last hi).trans h.symm⟩⟩

/-- The vectors `e₁, …, e_i, z` of the subframe, as columns. -/
abbrev RealPlace.subframeCols : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ :=
  𝔰.frameCols * inclMatrix ℂ (subframeIndex hi)

/-- The matrix of the products of the subframe `e₁, …, e_i, z` with its image, cut out of the
matrix `Z` of the products of the frames. -/
abbrev RealPlace.subframeBlock (Z : 𝔰.FrameMatrix) : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ :=
  Z.submatrix (subframeIndex hi) (subframeIndex hi)

/-- The columns of `ω` lie in the negative space at `y`, are orthogonal to `I = A ∩ γ A`, where `A`
is the isotropic space, and pair perfectly with the subframe. For `γ` with norm-one pairs occurring
from level `j` with `i = min ϱ j` they are a basis of `y V₋ ∩ I^⊥`. -/
structure RealPlace.IsNegativeBasis (γ y : 𝔰.G₁) (ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ) :
    Prop where
  /-- The columns of `y⁻¹ ω` lie in `V₋`. -/
  J₁_mul : 𝔰.J₁ * (y⁻¹.val.val * ω) = -(y⁻¹.val.val * ω)
  /-- The columns of `ω` are orthogonal to every vector `f x = γ f x'` that lies in `A`. -/
  orthogonal : ∀ x x' : Fin (𝔰.ϱ + 1) → ℂ,
    γ.val.val *ᵥ 𝔰.frameCols *ᵥ x' = 𝔰.frameCols *ᵥ x →
    x 𝔰.top = 0 → (𝔰.frameColsᴴ * 𝔰.J₁ * ω)ᴴ *ᵥ x = 0
  /-- The products of the subframe with the columns of `ω` form an invertible matrix. -/
  det_ne_zero : ((subframeCols hi)ᴴ * 𝔰.J₁ * ω).det ≠ 0

/-- **The weight modulo `I`.** Let `γ, y ∈ G₁`, let `f = (e₁, …, e_ϱ, z)` be the frame, `A` the span
of the `e_a`, `I = A ∩ γ A` and `V₋` the `-1` eigenspace of `J₁`. Let `NormOnePairOccursFrom j γ`
hold, with `i = min ϱ j`; `subframeCols` has the vectors `e₁, …, e_i, z` of the subframe as columns.
Let `ω` be a negative basis (`IsNegativeBasis`): its `i + 1` columns lie in `y V₋`, are orthogonal
to `I` for `J₁`, and their `J₁`-products with the subframe form an invertible matrix. Then
`volumeRatio γ y`, the ratio `ν(y)` of the volumes of the projections of `γ f` and `f` to `y V₋`, is
the modulus of the determinant of the products of `ω` with `γ e₁, …, γ e_i, γ z`, divided by that of
the products of `ω` with `e₁, …, e_i, z`. -/
theorem RealPlace.IsNegativeBasis.volumeRatio_eq (hi_le : i ≤ 𝔰.ϱ)
    {ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ} (hω : IsNegativeBasis hi_le γ y ω)
    (hγ : NormOnePairOccursFrom j γ) (hij : i = min 𝔰.ϱ j) :
    volumeRatio γ y =
      ‖(((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) * subframeCols hi_le)ᴴ * 𝔰.J₁ * ω).det‖ /
        ‖((subframeCols hi_le)ᴴ * 𝔰.J₁ * ω).det‖ := by
  -- `N` is the matrix of the projection of `γ f` in the basis given by the projection of `f`.
  -- `P` holds the products of the frame with `ω`, and `P * (inclᴴ * P)⁻¹` those with the basis
  -- dual to the subframe. The shared vectors reduce `det N` to a determinant on the subframe.
  obtain ⟨ζ, hζ, h_flag⟩ : ∃ ζ : ℂ, ζ * star ζ = 1 ∧
      ∀ b : Fin (𝔰.ϱ + 1), j ≤ b.val → PairOccursAt γ ζ 1 b := hγ
  have hζ_norm : ‖ζ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) two_ne_zero).1 (by simpa [sq] using congrArg norm hζ)
  let incl : Matrix (Fin 𝔰.n) (Fin (i + 1)) ℂ := inclMatrix ℂ (subframeIndex hi_le)
  let N : 𝔰.FrameMatrix := frameLeftInverse y * γ.val.val * 𝔰.frameCols
  let P : Matrix (Fin 𝔰.n) (Fin (i + 1)) ℂ := 𝔰.frameColsᴴ * 𝔰.J₁ * ω
  have h_subframe_products : (subframeCols hi_le)ᴴ * 𝔰.J₁ * ω = inclᴴ * P := by
    simp only [P, incl, conjTranspose_mul, Matrix.mul_assoc]
  have h_det : IsUnit (inclᴴ * P).det := by
    simpa only [h_subframe_products, isUnit_iff_ne_zero] using hω.det_ne_zero
  have h_image : (γ.val.val * subframeCols hi_le)ᴴ * 𝔰.J₁ * ω = (N * incl)ᴴ * P := by
    conv_lhs => rw [eq_mul_of_J₁_mul_eq_neg hω.J₁_mul]
    simp [N, P, incl, Matrix.mul_assoc, mul_mul_eq_of_mul_eq mul_self]
  have h_left_inv : (P * (inclᴴ * P)⁻¹)ᴴ * incl = 1 := by
    simpa [Matrix.mul_assoc] using congrArg conjTranspose (mul_nonsing_inv _ h_det)
  have h_reduce : ‖N.det‖ = ‖((P * (inclᴴ * P)⁻¹)ᴴ * (N * incl)).det‖ := by
    refine norm_det_eq_norm_det_mul_inclMatrix h_left_inv fun b hb ↦ ?_
    obtain ⟨h_le, h_ne⟩ : i ≤ b ∧ b ≠ 𝔰.top := le_and_ne_top_of_notMem_range hi_le hb
    have h_level : j ≤ b.val := by grind
    obtain ⟨x, x', h_shared, hx_lead, h_lead, h_above⟩ : PairOccursAt γ ζ 1 b :=
      h_flag b h_level
    have h_frames : γ.val.val *ᵥ 𝔰.frameCols *ᵥ x' = 𝔰.frameCols *ᵥ x := by
      rw [mulVec_mulVec, mul_inclMatrix]
      exact h_shared.symm
    have hx_top : x 𝔰.top = 0 := (h_above _ (lt_top_iff_ne_top.2 h_ne)).1
    refine ⟨x, x', ?_, ?_, (congrArg norm hx_lead).trans hζ_norm, h_lead, h_above⟩
    · simp [N, ← mulVec_mulVec, h_frames, mulVec_mulVec x, frameLeftInverse_mul_frameCols]
    · rw [conjTranspose_mul, ← mulVec_mulVec, hω.orthogonal x x' h_frames hx_top, mulVec_zero]
  calc
    volumeRatio γ y = ‖((P * (inclᴴ * P)⁻¹)ᴴ * (N * incl)).det‖ :=
      (volumeRatio_eq_norm_det γ y).trans h_reduce
    _ = ‖((N * incl)ᴴ * P).det‖ / ‖(inclᴴ * P).det‖ := by
      rw [← norm_star, ← det_conjTranspose]
      simp [← Matrix.mul_assoc, det_mul _ (inclᴴ * P)⁻¹, div_eq_mul_inv]
    _ = _ := by rw [h_image, h_subframe_products]

/-- The products of the frame with the basis of the span of `γ e₁, …, γ e_i, γ z` that is dual to
the subframe `e₁, …, e_i, z`, in terms of the matrix `Z` of the products of the two frames. -/
def RealPlace.dualProducts (Z : 𝔰.FrameMatrix) : Matrix (Fin 𝔰.n) (Fin (i + 1)) ℂ :=
  Z * inclMatrix ℂ (subframeIndex hi) * (subframeBlock hi Z)⁻¹

variable {Z : 𝔰.FrameMatrix}

/-- If the subframe `e₁, …, e_i, z` and its image have products of nonzero determinant, the rows of
`dualProducts` that belong to the subframe form the identity matrix. -/
lemma RealPlace.inclMatrix_mul_dualProducts (hδ : (subframeBlock hi Z).det ≠ 0) :
    (inclMatrix ℂ (subframeIndex hi))ᴴ * dualProducts hi Z = 1 := by
  rw [dualProducts, ← Matrix.mul_assoc, ← mul_nonsing_inv _ hδ.isUnit]
  congr 1
  simp [← Matrix.ext_iff, inclMatrix, Matrix.mul_apply, Matrix.one_apply]

/-- If `Z` is the matrix of the products of the two frames, the products of the frame with the
image under `γ` of the subframe `e₁, …, e_i, z` are the columns of `Z` at its indices. -/
lemma RealPlace.frameCols_mul_mul_subframeCols (hZ : realFrameGram γ = Z) :
    𝔰.frameColsᴴ * 𝔰.J₁ * (γ.val.val * subframeCols hi) = Z * inclMatrix ℂ (subframeIndex hi) := by
  rw [← Matrix.mul_assoc γ.val.val, ← Matrix.mul_assoc, ← hZ, realFrameGram_eq]

/-- The columns of `ω` are a basis with Gram matrix `-1` of a subspace of the negative space at `y`.
Their products with the subframe `e₁, …, e_i, z` form the lower triangular matrix `L`, and those
with the whole frame are the ones that orthogonality to `I = A ∩ γ A` dictates when the frames `f`
and `γ f` have the products `Z`. -/
structure RealPlace.IsTriangularBasis (y : 𝔰.G₁) (Z : 𝔰.FrameMatrix)
    (ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ) (L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ) :
    Prop where
  /-- The columns of `y⁻¹ ω` lie in `V₋`. -/
  J₁_mul : 𝔰.J₁ * (y⁻¹.val.val * ω) = -(y⁻¹.val.val * ω)
  /-- The Gram matrix of `ω` is `-1`. -/
  gram_eq_neg_one : ωᴴ * 𝔰.J₁ * ω = -1
  /-- The products of the frame with `ω` are those with the basis of the span of the image of the
  subframe whose products with the subframe form `L`. -/
  products_eq : 𝔰.frameColsᴴ * 𝔰.J₁ * ω = dualProducts hi Z * L
  /-- `L` is lower triangular. -/
  triangular : ∀ a b : Fin (i + 1), a < b → L a b = 0
  /-- `L` is invertible. -/
  det_ne_zero : L.det ≠ 0

end Subframe

/-- Let `i ≤ ϱ` and let `Z` be a square matrix indexed by the frame whose block
`B = subframeBlock hi_le Z` at the indices of the subframe `e₁, …, e_i, z` has nonzero determinant.
The matrix `dualProducts hi_le Z` consists of the columns of `Z` at these indices, times `B⁻¹`. Then
at every point `y ∈ G₁` there is a triangular basis: vectors `ω` in `y V₋` with `J₁`-Gram matrix
`-1` whose products with the frame are `dualProducts hi_le Z * L`, with `L` lower triangular and
invertible. It comes from the Gram–Schmidt process applied to the vectors of `y V₋` with products
`dualProducts hi_le Z`. -/
lemma RealPlace.exists_isTriangularBasis {i : ℕ} {Z : 𝔰.FrameMatrix} (hi_le : i ≤ 𝔰.ϱ)
    (y : 𝔰.G₁) (hδ : (subframeBlock hi_le Z).det ≠ 0) :
    ∃ (ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ) (L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ),
      IsTriangularBasis hi_le y Z ω L := by
  -- `ω₀` is the basis that is dual to the subframe, and `W = y⁻¹ ω₀` lies in `V₋`.
  let ω₀ : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ :=
    𝔰.J₁ * (frameLeftInverse y)ᴴ * dualProducts hi_le Z
  let W : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ := y⁻¹.val.val * ω₀
  have hW : 𝔰.J₁ * W = -W := by
    simp only [W, ω₀, J₁_mul_frameLeftInverse_conjTranspose, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc, Subgroup.coe_inv, Units.inv_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc 𝔰.J₁ (1 - 𝔰.J₁), J₁_mul_one_sub_J₁_mul, Matrix.neg_mul, Matrix.neg_mul]
  have h_products : 𝔰.frameColsᴴ * 𝔰.J₁ * ω₀ = dualProducts hi_le Z := by
    simp [ω₀, Matrix.mul_assoc, mul_mul_eq_of_mul_eq mul_self, ← conjTranspose_mul,
      frameLeftInverse_mul_frameCols, ← Matrix.mul_assoc 𝔰.frameColsᴴ]
  have h_gram : ω₀ᴴ * 𝔰.J₁ * ω₀ = -(Wᴴ * W) := by
    rw [← U.gram_invariant y⁻¹, Matrix.mul_assoc, hW, Matrix.mul_neg]
  have h_left :
      (inclMatrix ℂ (subframeIndex hi_le))ᴴ * (𝔰.frameColsᴴ * 𝔰.J₁ * y.val.val) * W = 1 := by
    simp [← inclMatrix_mul_dualProducts hi_le hδ, ← h_products, W, Matrix.mul_assoc]
  have h_inj : Function.Injective W.mulVec := HasLeftInv.injective_mulVec ⟨_, h_left⟩
  obtain ⟨L, h_triangular, hL⟩ : ∃ L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ,
      (∀ a b : Fin (i + 1), a < b → L a b = 0) ∧ Lᴴ * (Wᴴ * W) * L = 1 :=
    exists_lowerTriangular_conjTranspose_mul_mul_eq_one (PosDef.conjTranspose_mul_self W h_inj)
  refine ⟨ω₀ * L, L,
    { J₁_mul := ?_, gram_eq_neg_one := ?_, products_eq := ?_, triangular := h_triangular,
      det_ne_zero := fun h_zero ↦ ?_ }⟩
  · rw [← Matrix.mul_assoc y⁻¹.val.val, ← Matrix.mul_assoc, hW, Matrix.neg_mul]
  · rw [← hL, ← Matrix.neg_mul, ← Matrix.mul_neg, ← h_gram]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  · simp [← Matrix.mul_assoc, h_products]
  · simpa [h_zero] using congrArg det hL

section TriangularBasis

variable {γ : 𝔰.G₁} {i j : ℕ} (hi : i ≤ 𝔰.ϱ) {y : 𝔰.G₁} {Z : 𝔰.FrameMatrix}
  {ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ} {L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ}

namespace RealPlace.IsTriangularBasis

variable {hi}

/-- If the block of `Z` at the subframe `e₁, …, e_i, z` is invertible and `(ω, L)` is a triangular
basis at `y ∈ G₁`, the products of the subframe with `ω` form the matrix `L`. -/
lemma conjTranspose_subframeCols_mul_J₁_mul_eq (h : IsTriangularBasis hi y Z ω L)
    (hδ : (subframeBlock hi Z).det ≠ 0) : (subframeCols hi)ᴴ * 𝔰.J₁ * ω = L := by
  rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc 𝔰.frameColsᴴ,
    h.products_eq, ← Matrix.mul_assoc, inclMatrix_mul_dualProducts hi hδ, Matrix.one_mul]

/-- Let `γ, y ∈ G₁`, let `Z` be the matrix of products of the frames `f` and `γ f` and let its block
at the subframe `e₁, …, e_i, z` be invertible. Then a triangular basis `ω` is a negative basis: its
columns lie in `y V₋`, pair perfectly with the subframe and are orthogonal to `A ∩ γ A`. -/
lemma isNegativeBasis (h : IsTriangularBasis hi y Z ω L)
    (hZ : realFrameGram γ = Z) (hδ : (subframeBlock hi Z).det ≠ 0) :
    IsNegativeBasis hi γ y ω := by
  have h_det : ((subframeCols hi)ᴴ * 𝔰.J₁ * ω).det ≠ 0 := by
    rw [h.conjTranspose_subframeCols_mul_J₁_mul_eq hδ]
    exact h.det_ne_zero
  refine ⟨h.J₁_mul, fun x x' h_shared hx ↦ ?_, h_det⟩
  -- A vector of `I` lies in `γ A`, so it is orthogonal to the frame of `γ`.
  obtain ⟨h_products, h_norm⟩ :
      (realFrameGram γ)ᴴ *ᵥ x = Pi.single 𝔰.top (-x' 𝔰.top) ∧ ‖x' 𝔰.top‖ = ‖x 𝔰.top‖ :=
    conjTranspose_realFrameGram_mulVec h_shared
  have hx' : x' 𝔰.top = 0 := by rwa [hx, norm_zero, norm_eq_zero] at h_norm
  have h_orth : Zᴴ *ᵥ x = 0 := by rw [← hZ, h_products, hx', neg_zero, Pi.single_zero]
  simp [h.products_eq, dualProducts, ← mulVec_mulVec, h_orth]

/-- The vectors `y⁻¹ ω_l` of a triangular basis are orthonormal in the `-1` eigenspace `V₋` of
`J₁`, so the product for the form `J₁` of a vector `x` with `y⁻¹ ω_l` is at most the length of
`x`. -/
lemma norm_dotProduct_J₁_mul_col_le_norm (h : IsTriangularBasis hi y Z ω L)
    (x : EuclideanSpace ℂ 𝔰.BesselIndex) (l : Fin (i + 1)) :
    ‖star x.ofLp ⬝ᵥ
      (𝔰.J₁ * (((y⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) * ω)).col l‖ ≤ ‖x‖ := by
  set W : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ := y⁻¹.val.val * ω
  have h_orthonormal : Wᴴ * W = 1 := by
    rw [← neg_inj, ← h.gram_eq_neg_one, ← U.gram_invariant y⁻¹, Matrix.mul_assoc, h.J₁_mul,
      Matrix.mul_neg]
  let w : EuclideanSpace ℂ 𝔰.BesselIndex := .toLp 2 (W.col l)
  have hw : ‖w‖ = 1 := by
    have h_inner : inner ℂ w w = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact (congrFun₂ h_orthonormal l l).trans (one_apply_eq l)
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h_inner, RCLike.one_re, sqrt_one]
  have h_product : star x.ofLp ⬝ᵥ (𝔰.J₁ * W).col l = -inner ℂ x w := by
    rw [h.J₁_mul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm w.ofLp]
    exact dotProduct_neg _ _
  grw [h_product, norm_neg, norm_inner_le_norm, hw, mul_one]

/-- If the block of `Z` at the subframe `e₁, …, e_i, z` is invertible, the entry `L a l` of a
triangular basis is the product for the form `J₁` of the `a`-th vector of the subframe with `ω_l`,
both moved by `y⁻¹`. -/
lemma apply_eq_frameVector_dotProduct (h : IsTriangularBasis hi y Z ω L)
    (hδ : (subframeBlock hi Z).det ≠ 0) (a l : Fin (i + 1)) :
    L a l = star (frameVector y (subframeIndex hi a)).ofLp ⬝ᵥ
      (𝔰.J₁ * (((y⁻¹ : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) * ω)).col l := by
  have h_col : (y⁻¹.val.val * subframeCols hi).col a =
      (frameVector y (subframeIndex hi a)).ofLp := by
    rw [← Matrix.mul_assoc, mul_inclMatrix, mul_inclMatrix]
    ext b
    simp [frameVector]
  rw [← h.conjTranspose_subframeCols_mul_J₁_mul_eq hδ, ← U.gram_invariant y⁻¹, Matrix.mul_assoc,
    ← h_col]
  simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, col_apply, Pi.star_apply]

/-- If the frame vectors `y⁻¹ f_a` have length at most `ρ` and the block of `Z` at the subframe
`e₁, …, e_i, z` is invertible, then `|det L| ≤ ρ ^ (i + 1)` for every triangular basis `(ω, L)`
at `y`. -/
lemma norm_det_le (h : IsTriangularBasis hi y Z ω L)
    (hδ : (subframeBlock hi Z).det ≠ 0) {ρ : ℝ} (hρ : y ∈ frameBox ρ) :
    ‖L.det‖ ≤ ρ ^ (i + 1) := by
  rw [det_of_isLowerTriangular L h.triangular, norm_prod, ← Fin.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ ?_
  rw [h.apply_eq_frameVector_dotProduct hδ]
  exact (h.norm_dotProduct_J₁_mul_col_le_norm _ l).trans (hρ _)

/-- As `L` is triangular, its determinant has the modulus of that of its leading block of order
`i` times that of its last diagonal entry. -/
lemma norm_det_eq_mul_norm_last (h : IsTriangularBasis hi y Z ω L) :
    ‖L.det‖ = ‖(L.submatrix castSucc castSucc).det‖ * ‖L (last i) (last i)‖ := by
  rw [det_of_isLowerTriangular L h.triangular, prod_univ_castSucc, norm_mul,
    det_of_isLowerTriangular (L.submatrix castSucc castSucc) fun a b hab ↦
      h.triangular _ _ (castSucc_lt_castSucc_iff.2 hab)]
  simp only [submatrix_apply]

end RealPlace.IsTriangularBasis

/-- If `Z` is the matrix of products of the frames `f` and `γ f`, with invertible block at the
subframe `e₁, …, e_i, z`, and `L` is invertible: the basis of the span of `γ e₁, …, γ e_i, γ z`
whose products with the subframe form `L`. -/
def RealPlace.imageBasis (γ : 𝔰.G₁) (Z : 𝔰.FrameMatrix) (L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ) :
    Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ :=
  (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) * subframeCols hi * (subframeBlock hi Z)⁻¹ * L

/-- The classes `v_l` in `X₀`, that is the coordinates in `X₀`, of the differences between
`imageBasis` and `ω`. -/
def RealPlace.differenceX₀ (γ : 𝔰.G₁) (Z : 𝔰.FrameMatrix) (ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ)
    (L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ) : Matrix 𝔰.κ (Fin (i + 1)) ℂ :=
  𝔰.definiteColsᴴ * (imageBasis hi γ Z L - ω)

namespace RealPlace.IsTriangularBasis

variable {hi}

/-- Let `γ, y ∈ G₁`, let `Z` be the matrix of products of the frames `f` and `γ f` and let `(ω, L)`
be a triangular basis at `y`. Then the differences `imageBasis - ω` are orthogonal to the frame. -/
lemma conjTranspose_frameCols_mul_J₁_mul_sub_eq_zero (h : IsTriangularBasis hi y Z ω L)
    (hZ : realFrameGram γ = Z) :
    𝔰.frameColsᴴ * 𝔰.J₁ * (imageBasis hi γ Z L - ω) = 0 := by
  rw [Matrix.mul_sub, h.products_eq, imageBasis, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    frameCols_mul_mul_subframeCols hi hZ, dualProducts, sub_self]

/-- Let `γ, y ∈ G₁`, let `Z` be the matrix of products of the frames `f` and `γ f` and let `(ω, L)`
be a triangular basis at `y`. Then the differences `imageBasis - ω` have the same Gram matrix as
their classes `differenceX₀` in `X₀`. -/
lemma gram_differenceX₀ (h : IsTriangularBasis hi y Z ω L) (hZ : realFrameGram γ = Z) :
    (differenceX₀ hi γ Z ω L)ᴴ * differenceX₀ hi γ Z ω L =
      (imageBasis hi γ Z L - ω)ᴴ * 𝔰.J₁ * (imageBasis hi γ Z L - ω) :=
  gram_definiteCols_mul_eq (h.conjTranspose_frameCols_mul_J₁_mul_sub_eq_zero hZ)

/-- **A lower bound for the ratio.** Let norm-one pairs occur for `γ ∈ G₁` from level `j`, with
`i = min ϱ j` and `Z` the products of the two frames. Let the determinant `δ` of the block of the
subframe in `Z` be nonzero, let `(ω, L)` be a triangular basis at `y`, and let the columns of
`v = differenceX₀ hi γ Z ω L` be the parts in `X₀` of `ω'_l - ω_l`, for the basis `ω'` of the span
of `γ e₁, …, γ e_i, γ z` with products `L` with the subframe. Then the ratio `ν(y)` of the volumes
of the projections of `γ f` and `f` to `y V₋` satisfies
`ν(y) ≥ 2 ^ (-i - 1) |δ| det (1 + v vᴴ) / |det L|²`. -/
lemma norm_det_mul_le_volumeRatio (h : IsTriangularBasis hi y Z ω L)
    (hZ : realFrameGram γ = Z) (hγ : NormOnePairOccursFrom j γ)
    (hij : i = min 𝔰.ϱ j) (hδ : (subframeBlock hi Z).det ≠ 0) :
    ‖(subframeBlock hi Z).det‖ * ‖(1 + differenceX₀ hi γ Z ω L * (differenceX₀ hi γ Z ω L)ᴴ).det‖ ≤
      2 ^ (i + 1) * ‖L.det‖ ^ 2 * volumeRatio γ y := by
  -- With `K = ωᴴ J ω'`, expanding the products of `ω' - ω` gives `-K - Kᴴ ≥ 1 + vᴴ v`, as the
  -- form is `≤ 0` on the frame of `γ`. Apply the Ostrowski–Taussky inequality to `-K`.
  set ω' : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ := imageBasis hi γ Z L with hω'
  set v : Matrix 𝔰.κ (Fin (i + 1)) ℂ := differenceX₀ hi γ Z ω L
  let K : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ := ωᴴ * 𝔰.J₁ * ω'
  have h_expand : -K + (-K)ᴴ - (1 + vᴴ * v) = -(ω'ᴴ * 𝔰.J₁ * ω') := by
    rw [h.gram_differenceX₀ hZ, ← hω', conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, h.gram_eq_neg_one]
    simp only [K, conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose,
      isHermitian.eq, Matrix.mul_assoc]
    abel
  have h_negative : (-K + (-K)ᴴ - (1 + vᴴ * v)).PosSemidef := by
    simpa only [h_expand, hω', imageBasis, Matrix.mul_assoc] using
      posSemidef_neg_gram_mul_frameCols γ
        (inclMatrix ℂ (subframeIndex hi) * (subframeBlock hi Z)⁻¹ * L)
  have h_ostrowski : ‖(1 + vᴴ * v).det‖ ≤ 2 ^ (i + 1) * ‖(-K).det‖ := by
    simpa only [Fintype.card_fin] using
      ostrowski_taussky (PosSemidef.one.add v.posSemidef_conjTranspose_mul_self) h_negative
  have hL : 0 < ‖L.det‖ := norm_pos_iff.2 h.det_ne_zero
  have hδ_pos : 0 < ‖(subframeBlock hi Z).det‖ := norm_pos_iff.2 hδ
  have h_det : ‖(-K).det‖ = volumeRatio γ y * ‖L.det‖ ^ 2 / ‖(subframeBlock hi Z).det‖ := by
    have h_factor : K = ((γ.val.val * subframeCols hi)ᴴ * 𝔰.J₁ * ω)ᴴ * (subframeBlock hi Z)⁻¹ *
      L := by
      simp only [K, hω', imageBasis, conjTranspose_mul, conjTranspose_conjTranspose,
        isHermitian.eq, Matrix.mul_assoc]
    rw [(h.isNegativeBasis hZ hδ).volumeRatio_eq hi hγ hij,
      h.conjTranspose_subframeCols_mul_J₁_mul_eq hδ, det_neg, h_factor]
    simp only [det_mul _ L, det_mul _ _⁻¹, det_conjTranspose, det_nonsing_inv, Ring.inverse_eq_inv,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_star, norm_inv]
    field_simp
  calc
    _ = ‖(subframeBlock hi Z).det‖ * ‖(1 + vᴴ * v).det‖ := by rw [det_one_add_mul_comm]
    _ ≤ ‖(subframeBlock hi Z).det‖ * (2 ^ (i + 1) * ‖(-K).det‖) := by grw [h_ostrowski]
    _ = _ := by
      rw [h_det]
      field_simp

end RealPlace.IsTriangularBasis

/-- **The translates.** Let `γ, γ₀ ∈ G₁` and let the block `B` of `Z` at the indices of the subframe
`e₁, …, e_i, z` be invertible. The matrix `differenceX₀ hi γ Z ω L` holds the coordinates in `X₀` of
the columns of `γ (e₁, …, e_i, z) B⁻¹ L - ω`. If the part in `X₀` of the image of the subframe under
`γ` is that under `γ₀` plus `Aᴴ` times the first `i` rows of `B`, then this matrix for `γ` is the
one for `γ₀` plus `Aᴴ` times the first `i` rows of `L`. -/
lemma RealPlace.differenceX₀_eq_add (hδ : (subframeBlock hi Z).det ≠ 0) {γ₀ : 𝔰.G₁}
    {A : Matrix (Fin i) 𝔰.κ ℂ}
    (h_shift : frameX₀Part γ * inclMatrix ℂ (subframeIndex hi) =
      frameX₀Part γ₀ * inclMatrix ℂ (subframeIndex hi) +
        Aᴴ * (subframeBlock hi Z).submatrix castSucc id) :
    differenceX₀ hi γ Z ω L = differenceX₀ hi γ₀ Z ω L + Aᴴ * L.submatrix castSucc id := by
  have h_rows : (subframeBlock hi Z).submatrix castSucc id * ((subframeBlock hi Z)⁻¹ * L) =
      L.submatrix castSucc id := by
    conv_rhs => rw [← mul_nonsing_inv_cancel_left (subframeBlock hi Z) L hδ.isUnit]
    rfl
  have h_part (g : 𝔰.G₁) : 𝔰.definiteColsᴴ * imageBasis hi g Z L =
      frameX₀Part g * inclMatrix ℂ (subframeIndex hi) * ((subframeBlock hi Z)⁻¹ * L) := by
    simp only [imageBasis, frameX₀Part, Matrix.mul_assoc]
  rw [differenceX₀, differenceX₀, Matrix.mul_sub, Matrix.mul_sub, h_part, h_part, h_shift,
    Matrix.add_mul, Matrix.mul_assoc Aᴴ, h_rows, add_sub_right_comm]

/-- Let norm-one pairs occur for `γ ∈ G₁` from level `i ≤ ϱ`, with matrix `Z` of products of the two
frames. The spans of the two frames share a vector `f x` that is a combination `c` of the image of
the subframe, with coefficient `1` at `γ z`. The coefficient `x z` of `z` has modulus `1`, and the
products of the subframe with `f x` are `(0, …, 0, -x z)`. -/
lemma RealPlace.exists_common_vector_of_normOnePairOccursFrom (hi_le : i ≤ 𝔰.ϱ)
    (hZ : realFrameGram γ = Z) (hγ : NormOnePairOccursFrom i γ) :
    ∃ (x : Fin 𝔰.n → ℂ) (c : Fin (i + 1) → ℂ),
      ‖x 𝔰.top‖ = 1 ∧
      c (last i) = 1 ∧
      ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) * subframeCols hi_le) *ᵥ c = 𝔰.frameCols *ᵥ x ∧
      subframeBlock hi_le Z *ᵥ c = Pi.single (last i) (-x 𝔰.top) := by
  -- Take the shared vector with coefficient `1` at `γ z` and none at the other indices from `i` on.
  obtain ⟨x, x', hx', h_shared⟩ : ∃ x x' : Fin 𝔰.n → ℂ,
      (∀ a : Fin 𝔰.n, i ≤ a.val → x' a = Pi.single (M := fun _ ↦ ℂ) 𝔰.top 1 a) ∧
      frameImage 1 *ᵥ x = frameImage γ.val.val *ᵥ x' :=
    Filling.exists_frameImage_eq_of_normOnePairOccursFrom (j := ⟨i, by lia⟩) hγ
      (Pi.single 𝔰.top (1 : ℂ))
  have h_frames : γ.val.val *ᵥ 𝔰.frameCols *ᵥ x' = 𝔰.frameCols *ᵥ x := by
    rw [mulVec_mulVec, mul_inclMatrix]
    exact h_shared.symm
  have hx'_top : x' 𝔰.top = 1 := (hx' _ hi_le).trans (Pi.single_eq_same ..)
  have hx : ‖x 𝔰.top‖ = 1 := by
    rw [← (conjTranspose_realFrameGram_mulVec h_frames).2, hx'_top, norm_one]
  -- `x'` is supported on the subframe.
  let c : Fin (i + 1) → ℂ := x' ∘ subframeIndex hi_le
  have hc : inclMatrix ℂ (subframeIndex hi_le) *ᵥ c = x' := by
    ext b
    by_cases hb : b ∈ Set.range (subframeIndex hi_le)
    · obtain ⟨l, rfl⟩ := hb
      simp [c, inclMatrix, mulVec, dotProduct, Matrix.one_apply,
        (subframeIndex_injective hi_le).eq_iff]
    · obtain ⟨h_le, h_ne⟩ : i ≤ b ∧ b ≠ 𝔰.top := le_and_ne_top_of_notMem_range hi_le hb
      simp_all [inclMatrix, mulVec, dotProduct, eq_comm]
  have h_block_mulVec : subframeBlock hi_le Z *ᵥ c = Pi.single (last i) (-x 𝔰.top) := by
    have hZx' : Z *ᵥ x' = Pi.single 𝔰.top (-x 𝔰.top) := by
      rw [← hZ, realFrameGram_eq, ← mulVec_mulVec, ← mulVec_mulVec x', h_frames, mulVec_mulVec,
        frameCols_J₁_gram]
      ext a
      rw [mulVec_diagonal]
      cases a using lastCases <;> simp
    rw [← hc, mulVec_mulVec, mul_inclMatrix] at hZx'
    ext l
    -- The block is made of the rows of the subframe in `Z.submatrix id (subframeIndex hi_le)`.
    change (Z.submatrix id (subframeIndex hi_le) *ᵥ c) (subframeIndex hi_le l) = _
    rw [hZx']
    cases l using lastCases
    · simp
    · rw [subframeIndex_castSucc, Pi.single_eq_of_ne (castSucc_ne_last _),
        Pi.single_eq_of_ne (castSucc_ne_last _)]
  refine ⟨x, c, hx, by simpa [c] using hx'_top, ?_, h_block_mulVec⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, hc, h_frames]

end TriangularBasis

/-- Let norm-one pairs occur for `γ ∈ G₁` from level `j ≤ n = ϱ + 1`, let `Z` be the matrix of
products of the two frames and let `i = min ϱ j`. Then the determinant of the block
`subframeBlock hi_le Z` of `Z` at the indices of the subframe `e₁, …, e_i, z` has the modulus of the
leading principal minor of order `j` of `Z`. -/
lemma RealPlace.norm_det_subframeBlock {γ : 𝔰.G₁} {i j : ℕ} {Z : 𝔰.FrameMatrix}
    (hi_le : i ≤ 𝔰.ϱ) (hZ : realFrameGram γ = Z) (hγ : NormOnePairOccursFrom j γ) (hj : j ≤ 𝔰.n)
    (hij : i = min 𝔰.ϱ j) :
    ‖(subframeBlock hi_le Z).det‖ = ‖(Z.submatrix (castLE hj) (castLE hj)).det‖ := by
  obtain h_low | h_top := le_or_gt j 𝔰.ϱ
  · -- The shared vector at `γ z` gives a new last column, along which the determinant is expanded.
    obtain rfl : i = j := hij.trans (min_eq_right h_low)
    obtain ⟨x, c, hx, hc, -, h_block_mulVec⟩ :=
      exists_common_vector_of_normOnePairOccursFrom hi_le hZ hγ
    -- By Cramer's rule, as `c` is `1` at the last index, replacing the last column by the product
    -- of the block and `c` leaves the determinant unchanged.
    have h_update :
        ((subframeBlock hi_le Z).updateCol (last i) (Pi.single (last i) (-x 𝔰.top))).det =
          (subframeBlock hi_le Z).det := by
      rw [← cramer_apply, ← h_block_mulVec, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul,
        smul_mulVec, one_mulVec, Pi.smul_apply, hc, smul_eq_mul, mul_one]
    have h_minor :
        ((subframeBlock hi_le Z).updateCol (last i) (Pi.single (last i) (-x 𝔰.top))).submatrix
          castSucc castSucc = Z.submatrix (castLE hj) (castLE hj) := by
      ext a b
      simp
    rw [← h_update, det_succ_column _ (last i), sum_univ_castSucc]
    simp [h_minor, hx]
  · obtain rfl : i = 𝔰.ϱ := hij.trans (min_eq_left h_top.le)
    obtain rfl : j = 𝔰.n := hj.antisymm h_top
    have h_id : subframeIndex (le_refl 𝔰.ϱ) = id := funext subframeIndex_self
    simp [subframeBlock, h_id]

section LastColumn

variable {γ : 𝔰.G₁} {i j : ℕ} {hi : i ≤ 𝔰.ϱ} {y : 𝔰.G₁} {Z : 𝔰.FrameMatrix}
  {ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ} {L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ}

namespace RealPlace.IsTriangularBasis

/-- **The last column, top level.** Let `i = ϱ`, so that the subframe `e₁, …, e_i, z` is the whole
frame, and let `Z` be any square matrix indexed by the frame whose block of the subframe (here all
of `Z`) is invertible. If `y ∈ G₁` has length at most `θ` (`besselLength`, the infimum of
`‖s y‖ + 1` over the Bessel subgroup), then `|L (last i) (last i)| ≤ θ` for every triangular basis
`(ω, L)` at `y` for `Z`. -/
lemma norm_last_le (h : IsTriangularBasis hi y Z ω L)
    (hδ : (subframeBlock hi Z).det ≠ 0) (h_top : i = 𝔰.ϱ) {θ : ℝ}
    (hθ : besselLength y ≤ θ) : ‖L (last i) (last i)‖ ≤ θ := by
  -- Take `u` unipotent with `‖u y‖ ≤ θ`. The last vector `ω_z` is orthogonal to `A`, so its product
  -- with `z` is its product with `u⁻¹ z`.
  subst h_top
  obtain ⟨u, hu, hu_le⟩ : ∃ u ∈ besselU, ‖(u * y).val.val‖ ≤ θ :=
    exists_norm_le_of_besselLength_le hθ
  have h_sum : frameVector (u * y) 𝔰.top = ∑ b, frameMatrix u⁻¹ b 𝔰.top • frameVector y b := by
    simpa using frameVector_eq_sum (y := u * y) 𝔰.top (inv_mem hu)
  have h_product : star (frameVector (u * y) 𝔰.top).ofLp ⬝ᵥ
      (𝔰.J₁ * (y⁻¹.val.val * ω)).col 𝔰.top = L 𝔰.top 𝔰.top := by
    have h_terms (b : Fin (𝔰.ϱ + 1)) :
        star (frameVector y b).ofLp ⬝ᵥ (𝔰.J₁ * (y⁻¹.val.val * ω)).col 𝔰.top = L b 𝔰.top := by
      rw [h.apply_eq_frameVector_dotProduct hδ, subframeIndex_self]
    rw [h_sum, WithLp.ofLp_sum, star_sum, sum_dotProduct, sum_univ_castSucc]
    simp only [WithLp.ofLp_smul, star_smul, smul_dotProduct, h_terms,
      h.triangular _ _ (castSucc_lt_last _), smul_zero, Finset.sum_const_zero, zero_add,
      frameMatrix_unitriangular (inv_mem hu) 𝔰.top 𝔰.top le_rfl, one_apply_eq, one_smul]
  calc
    _ ≤ ‖frameVector (u * y) 𝔰.top‖ := by
      rw [← h_product]
      exact h.norm_dotProduct_J₁_mul_col_le_norm _ _
    _ ≤ ‖(u * y).val.val‖ := norm_frameVector_le _
    _ ≤ θ := hu_le

/-- **The last column, lower levels.** Let norm-one pairs occur for `γ ∈ G₁` from level `i ≤ ϱ`, so
that the flags of `f` and `γ f` share a vector at `z`, and let `Z` be the products of the two
frames, with invertible block of the subframe `e₁, …, e_i, z`. Let `(ω, L)` be a triangular basis at
`y`: the vectors `ω` lie in `y V₋`, have Gram matrix `-1` and lower triangular products `L` with the
subframe. Let `ω'` be the basis of the span of `γ e₁, …, γ e_i, γ z` with the same products `L`, and
let `v_z`, the last column of `differenceX₀`, be the part in `X₀` of `ω'_z - ω_z`. Then
`|L_zz|² = 1 + |v_z|²`. -/
lemma norm_last_sq_eq_one_add_dotProduct_differenceX₀ (h : IsTriangularBasis hi y Z ω L)
    (hZ : realFrameGram γ = Z)
    (hγ : NormOnePairOccursFrom i γ) (hδ : (subframeBlock hi Z).det ≠ 0) :
    (‖L (last i) (last i)‖ ^ 2 : ℝ) = 1 + star ((differenceX₀ hi γ Z ω L).col (last i)) ⬝ᵥ
      (differenceX₀ hi γ Z ω L).col (last i) := by
  -- The last vector `ω'_z` is a multiple of the shared vector `f x`, so it is orthogonal to
  -- `ω'_z - ω_z`. Hence
  -- `-1 = ⟨ω_z, ω_z⟩ = ⟨ω'_z, ω'_z⟩ + |v_z|² = -|L_zz|² + |v_z|²`.
  obtain ⟨x, c, hx, -, h_shared, h_block_mulVec⟩ :=
    exists_common_vector_of_normOnePairOccursFrom hi hZ hγ
  have hx_ne : x 𝔰.top ≠ 0 := fun h_zero ↦ by simp [h_zero] at hx
  have hL_col : L.col (last i) = Pi.single (last i) (L (last i) (last i)) := by
    ext l
    cases l using lastCases <;> simp [h.triangular _ _ (castSucc_lt_last _)]
  let t : ℂ := -L (last i) (last i) / x 𝔰.top
  have h_last : (imageBasis hi γ Z L).col (last i) = 𝔰.frameCols *ᵥ t • x := by
    have ht_mul : t * -x 𝔰.top = L (last i) (last i) := by simp [t, hx_ne]
    have h_coeff : (subframeBlock hi Z)⁻¹ *ᵥ L.col (last i) = t • c := by
      rw [← one_mulVec (t • c), ← nonsing_inv_mul _ hδ.isUnit, ← mulVec_mulVec, mulVec_smul,
        h_block_mulVec, hL_col, ← Pi.single_smul, smul_eq_mul, ht_mul]
    rw [imageBasis, ← mulVec_single_one, ← mulVec_mulVec, mulVec_single_one, ← mulVec_mulVec,
      h_coeff, mulVec_smul, h_shared, mulVec_smul]
  set ω' : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ := imageBasis hi γ Z L
  have h_orth : (ω'ᴴ * 𝔰.J₁ * (ω' - ω)) (last i) (last i) = 0 := by
    change star (ω'.col (last i)) ᵥ* 𝔰.J₁ ⬝ᵥ (ω' - ω).col (last i) = 0
    rw [h_last, star_mulVec, vecMul_vecMul, ← dotProduct_mulVec, ← mulVec_single_one,
      mulVec_mulVec, h.conjTranspose_frameCols_mul_J₁_mul_sub_eq_zero hZ, zero_mulVec,
        dotProduct_zero]
  have h_self : (ω'ᴴ * 𝔰.J₁ * ω') (last i) (last i) = -(‖L (last i) (last i)‖ ^ 2 : ℝ) := by
    change star (ω'.col (last i)) ᵥ* 𝔰.J₁ ⬝ᵥ ω'.col (last i) = _
    rw [h_last, star_mulVec, vecMul_vecMul, dotProduct_mulVec, vecMul_vecMul, frameCols_J₁_gram,
      ← dotProduct_mulVec]
    have ht : ‖t * x 𝔰.top‖ = ‖L (last i) (last i)‖ := by simp [t, hx_ne]
    rw [← ht, Complex.ofReal_pow, ← Complex.conj_mul']
    simp [dotProduct, mulVec_diagonal, Pi.single_apply]
  have h_expand : ωᴴ * 𝔰.J₁ * ω = (ω' - ω)ᴴ * 𝔰.J₁ * (ω' - ω) + ω'ᴴ * 𝔰.J₁ * ω' -
      (ω'ᴴ * 𝔰.J₁ * (ω' - ω) + (ω'ᴴ * 𝔰.J₁ * (ω' - ω))ᴴ) := by
    simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_conjTranspose, isHermitian.eq,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have h_entry : (-1 : ℂ) =
      ((differenceX₀ hi γ Z ω L)ᴴ * differenceX₀ hi γ Z ω L) (last i) (last i) -
        (‖L (last i) (last i)‖ ^ 2 : ℝ) := by
    have h_eq := congrFun₂ h_expand (last i) (last i)
    rw [h.gram_eq_neg_one, ← h.gram_differenceX₀ hZ, Matrix.sub_apply, Matrix.add_apply,
      Matrix.add_apply, conjTranspose_apply, h_orth, h_self, Matrix.neg_apply, one_apply_eq,
      star_zero] at h_eq
    linear_combination h_eq
  change _ = 1 + ((differenceX₀ hi γ Z ω L)ᴴ * differenceX₀ hi γ Z ω L) (last i) (last i)
  linear_combination h_entry

/-- **The last column.** Let norm-one pairs occur for `γ ∈ G₁` from level `j ≤ n = ϱ + 1`, let
`i = min ϱ j` and let `Z` be the products of the frames `f` and `γ f`, with invertible block of the
subframe `e₁, …, e_i, z`. Let `y` have length (`besselLength`) at most `θ`, let `(ω, L)` be a
triangular basis at `y`, and let `v_z`, the last column of `differenceX₀`, be the part in `X₀` of
`ω'_z - ω_z` for the basis `ω'` of the span of `γ e₁, …, γ e_i, γ z` with products `L` with the
subframe. Then `|L_zz|² ≤ θ ^ (2 (j - i)) (1 + |v_z|²)`. -/
lemma norm_last_sq_le (h : IsTriangularBasis hi y Z ω L) (hZ : realFrameGram γ = Z)
    (hγ : NormOnePairOccursFrom j γ) (hj : j ≤ 𝔰.n) (hij : i = min 𝔰.ϱ j)
    (hδ : (subframeBlock hi Z).det ≠ 0) {θ : ℝ} (hθ : besselLength y ≤ θ) :
    ‖L (last i) (last i)‖ ^ 2 ≤ θ ^ (2 * (j - i)) *
      ‖(1 + vecMulVec ((differenceX₀ hi γ Z ω L).col (last i))
        (star ((differenceX₀ hi γ Z ω L).col (last i)))).det‖ := by
  set w : 𝔰.κ → ℂ := (differenceX₀ hi γ Z ω L).col (last i)
  obtain h_low | h_top := le_or_gt j 𝔰.ϱ
  · obtain rfl : i = j := hij.trans (min_eq_right h_low)
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
      ← h.norm_last_sq_eq_one_add_dotProduct_differenceX₀ hZ hγ hδ]
    simp
  · have h_one_le : 1 ≤ ‖(1 + vecMulVec w (star w)).det‖ := by
      rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
      have h_nonneg : 0 ≤ (star w ⬝ᵥ w).re :=
        (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg w)).1
      grw [← Complex.re_le_norm, Complex.add_re, Complex.one_re, ← h_nonneg, add_zero]
    have h_sub : j - i = 1 := by lia
    rw [h_sub, mul_one]
    grw [h.norm_last_le hδ (hij.trans (min_eq_left h_top.le)) hθ, ← h_one_le, mul_one]

end RealPlace.IsTriangularBasis

/-- **One real place.** Let `y ∈ G₁`, let the vectors `y⁻¹ f_a` have length at most `ρ`, let `y`
have length (`besselLength`) at most `θ`, and let `k = dim X₀ ≥ 7`. Let norm-one pairs occur for
`γ₀ ∈ G₁` from level `j ≤ ϱ + 1`, with `i = min ϱ j`. Let `Z` be the matrix of products of the
frames `f` and `γ₀ f`, and let the determinant `δ` of its block of the subframe `e₁, …, e_i, z` be
nonzero. There is a measurable `φ` on `X₀ ^ i` with integral at most `(2 ρ²) ^ ((i + 1) i) (2 ^
(i + 1) θ ^ (2 (j - i))) ^ k / |δ| ^ (k + i)` such that `ν ^ (-(k + i)) ≤ φ A` whenever norm-one
pairs occur for `γ` from level `j` with the same products `Z` and the parts in `X₀` of the images of
the subframe under `γ` and `γ₀` differ by `Aᴴ` times the first `i` rows of the block. -/
theorem RealPlace.exists_majorant_volumeRatio_inv_pow (hi_le : i ≤ 𝔰.ϱ) {ρ θ : ℝ}
    (hρ : y ∈ frameBox ρ) (hθ : besselLength y ≤ θ) (hj : j ≤ 𝔰.n) (hij : i = min 𝔰.ϱ j)
    (hk : 7 ≤ 𝔰.k) {γ₀ : 𝔰.G₁} (hZ₀ : realFrameGram γ₀ = Z) (hγ₀ : NormOnePairOccursFrom j γ₀)
    (hδ : (subframeBlock hi_le Z).det ≠ 0) :
    ∃ φ : (Fin i → 𝔰.κ → ℂ) → ENNReal,
      Measurable φ ∧
      ∫⁻ A : Fin i → 𝔰.κ → ℂ, φ A ≤ ENNReal.ofReal ((2 * ρ ^ 2) ^ ((i + 1) * i) *
        (2 ^ (i + 1) * θ ^ (2 * (j - i))) ^ 𝔰.k / ‖(subframeBlock hi_le Z).det‖ ^ (𝔰.k + i)) ∧
      ∀ (γ : 𝔰.G₁) (A : Fin i → 𝔰.κ → ℂ), realFrameGram γ = Z → NormOnePairOccursFrom j γ →
        frameX₀Part γ * inclMatrix ℂ (subframeIndex hi_le) =
          frameX₀Part γ₀ * inclMatrix ℂ (subframeIndex hi_le) +
            (of A)ᴴ * (subframeBlock hi_le Z).submatrix castSucc id →
        ENNReal.ofReal ((volumeRatio γ y)⁻¹ ^ (𝔰.k + i)) ≤ φ A := by
  -- `φ A` is the bound that the lower bound for `ν(y)` gives. The last column of `v` does not
  -- depend on `A`, and the other columns are an affine function of `A`.
  obtain ⟨ω, L, h⟩ :
      ∃ (ω : Matrix 𝔰.BesselIndex (Fin (i + 1)) ℂ) (L : Matrix (Fin (i + 1)) (Fin (i + 1)) ℂ),
        IsTriangularBasis hi_le y Z ω L :=
    exists_isTriangularBasis hi_le y hδ
  let v₀ : Matrix 𝔰.κ (Fin (i + 1)) ℂ := differenceX₀ hi_le γ₀ Z ω L
  let L₁ : Matrix (Fin i) (Fin i) ℂ := L.submatrix castSucc castSucc
  let c : Matrix (Fin i) 𝔰.κ ℂ := (v₀.submatrix id castSucc)ᴴ
  let G : Matrix 𝔰.κ 𝔰.κ ℂ := 1 + vecMulVec (v₀.col (last i)) (star (v₀.col (last i)))
  let C : ℝ := (2 ^ (i + 1) * ‖L.det‖ ^ 2 / ‖(subframeBlock hi_le Z).det‖) ^ (𝔰.k + i)
  let φ (A : Fin i → 𝔰.κ → ℂ) : ENNReal :=
    .ofReal (C * ‖(G + (L₁ᴴ * of A + c)ᴴ * (L₁ᴴ * of A + c)).det‖⁻¹ ^ (𝔰.k + i))
  have hG : G.PosDef := PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star _)
  have hδ_pos : 0 < ‖(subframeBlock hi_le Z).det‖ := norm_pos_iff.2 hδ
  have h_zero (l : Fin i) : L l.castSucc (last i) = 0 := h.triangular _ _ (castSucc_lt_last l)
  refine ⟨φ, ?_, ?_, fun γ A hZ hγ h_shift ↦ ENNReal.ofReal_mono ?_⟩
  · exact (((measurable_det_add_conjTranspose_mul L₁ᴴ c G).norm.inv.pow_const _).const_mul
      _).ennreal_ofReal
  · -- The integral is Hua's; it remains to bound `det L` and the last column.
    have h_det : ‖L.det‖ = ‖L₁.det‖ * ‖L (last i) (last i)‖ := h.norm_det_eq_mul_norm_last
    obtain ⟨hL₁, hL_last⟩ : L₁.det ≠ 0 ∧ L (last i) (last i) ≠ 0 := by
      simpa [h_det] using norm_ne_zero_iff.2 h.det_ne_zero
    have h_last_ratio : ‖L (last i) (last i)‖ ^ 2 / ‖G.det‖ ≤ θ ^ (2 * (j - i)) :=
      div_le_of_le_mul₀ (norm_nonneg _) ((even_two_mul _).pow_nonneg θ)
        (h.norm_last_sq_le hZ₀ hγ₀ hj hij hδ hθ)
    have h_hua : ∫⁻ A, φ A ≤
        ENNReal.ofReal (C * (‖L₁.det‖⁻¹ ^ (2 * 𝔰.k) * ‖G.det‖⁻¹ ^ 𝔰.k)) := by
      have hC : 0 ≤ C := by positivity
      have hL₁_star : L₁ᴴ.det ≠ 0 := by simpa using hL₁
      simpa [φ] using lintegral_norm_det_add_inv_pow_le hL₁_star c hG hC (by simpa using hk)
    refine h_hua.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ = (2 ^ (i + 1) * ‖L.det‖ ^ 2) ^ i *
          (2 ^ (i + 1) * (‖L (last i) (last i)‖ ^ 2 / ‖G.det‖)) ^ 𝔰.k /
          ‖(subframeBlock hi_le Z).det‖ ^ (𝔰.k + i) := by
        simp only [C, h_det, div_pow, inv_pow, mul_pow]
        field_simp
        ring
      _ ≤ (2 ^ (i + 1) * (ρ ^ (i + 1)) ^ 2) ^ i * (2 ^ (i + 1) * θ ^ (2 * (j - i))) ^ 𝔰.k /
          ‖(subframeBlock hi_le Z).det‖ ^ (𝔰.k + i) := by
        gcongr
        exact h.norm_det_le hδ hρ
      _ = _ := by ring
  · -- At a translate, `1 + v vᴴ` splits off the last column.
    have h_lower : ‖(subframeBlock hi_le Z).det‖ *
        ‖(1 + differenceX₀ hi_le γ Z ω L * (differenceX₀ hi_le γ Z ω L)ᴴ).det‖ ≤
          2 ^ (i + 1) * ‖L.det‖ ^ 2 * volumeRatio γ y :=
      h.norm_det_mul_le_volumeRatio hZ hγ hij hδ
    have h_split : 1 + differenceX₀ hi_le γ Z ω L * (differenceX₀ hi_le γ Z ω L)ᴴ =
        G + (L₁ᴴ * of A + c)ᴴ * (L₁ᴴ * of A + c) := by
      rw [differenceX₀_eq_add hi_le hδ h_shift]
      ext a b
      simp [G, c, L₁, v₀, Matrix.mul_apply, vecMulVec_apply, sum_univ_castSucc, h_zero, add_comm,
        add_assoc]
    rw [h_split] at h_lower
    have h_pos : 0 < ‖(G + (L₁ᴴ * of A + c)ᴴ * (L₁ᴴ * of A + c)).det‖ := norm_pos_iff.2
      (hG.add_posSemidef (posSemidef_conjTranspose_mul_self _)).det_pos.ne'
    have h_ratio : 0 < volumeRatio γ y := volumeRatio_pos γ y
    have h_inv_le : (volumeRatio γ y)⁻¹ ≤
        2 ^ (i + 1) * ‖L.det‖ ^ 2 / ‖(subframeBlock hi_le Z).det‖ *
          ‖(G + (L₁ᴴ * of A + c)ᴴ * (L₁ᴴ * of A + c)).det‖⁻¹ := by
      rwa [← div_eq_mul_inv, div_div, inv_eq_one_div, div_le_div_iff₀ h_ratio (by positivity),
        one_mul]
    rw [← mul_pow]
    gcongr

end LastColumn

/-- For `γ ∈ G₁`, left multiplication by the inverse of the unipotent element `unipotentOf q` with
parameters `q = (a, b)` adds `aᴴ` times the rows of the isotropic vectors in the matrix of products
to the part in `X₀` of the frame `γ f`. -/
lemma RealPlace.frameX₀Part_unipotentOf_inv_mul (γ : 𝔰.G₁) (q : 𝔰.UnipotentParams) :
    frameX₀Part ((unipotentOf q)⁻¹ * γ) =
      frameX₀Part γ + q.1ᴴ * Filling.isotropicRows (realFrameGram γ) := by
  -- `unipotentOf q` is unitary for `J₁`, which gives its inverse; then compare entries.
  have h_inv : (unipotentOf q).val.val⁻¹ = 𝔰.J₁ * (unipotentOf q).val.valᴴ * 𝔰.J₁ := by
    simpa using U.coe_inv mul_self (unipotentOf q)
  have h_coe : ((unipotentOf q)⁻¹ * γ).val.val =
      𝔰.J₁ * (unipotentOf q).val.valᴴ * 𝔰.J₁ * γ.val.val := by
    simp [← h_inv]
  rw [frameX₀Part, h_coe]
  simp [← ext_iff, inclMatrix, splitGram, middleGram, val_unipotentOf_coe, frameX₀Part,
    Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    fromBlocks_multiply, fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows,
    frameGram, Matrix.mul_apply, Matrix.one_apply]

end New

end

end GrhPort4

-- New.Spanning.Bessel.Orthonormality
section GrhPort5

/-!
# Normalisation of a Bessel function and of its cut

Let `W` be an integrable Bessel function on G₁ whose type is an irreducible representation of the
compact group `U(κ)`. The operator `∫ W ⊗ W^*` over 𝖴∖G₁ commutes with this representation, so it
is a scalar, and its trace is the squared L² norm of `W`.

* `New.BesselSystem.orthonormal`: for the full function of a Bessel system the operator is `1`, so
  its coordinates are orthonormal in L²(𝖴∖G₁).
* `New.IsCutPair.exists_integral_cut_mul_conj_eq`: for the cut function it is a scalar between `0`
  and `1`.
* `New.IsCutPair.lintegral_sq_inner_cut_le`: the upper bound, tested on a vector.

Notions from other files:

* `New.Shape.G₁`: the unitary group G₁ of the complex hermitian form given by a shape; `U(κ)` is
  the unitary group of the standard positive form on the index set κ of the shape, embedded in G₁
  by `New.RealPlace.embedH`.
* `New.besselQuotMeasure`: the measure on G₁ that computes integrals over 𝖴∖G₁, where 𝖴 is the
  unipotent group `New.Shape.Form.besselU`.
* `New.IsBesselFunction`: a bounded measurable function on G₁ that transforms on the left by a
  fixed character under 𝖴 and by a unitary representation, its type, under `U(κ)`.
* `New.IsCutPair`: a Bessel function (`.full`) whose squared L² norm is the dimension of its
  value space, and its cut (`.cut`): a Bessel function that vanishes outside a region of bounded
  size, is close to it in L² and agrees with it where the size is small.
* `New.BesselSystem`: a cut pair of irreducible type, with further bounds.

## Relation to the literature

See `New.Spanning.Bessel.CutTailBound` for related work.
-/

open Matrix MeasureTheory Complex Subgroup ComplexConjugate

/-- Let `W : G₁ → ℂ^I` be a Bessel function: a bounded measurable function on the unitary group G₁
such that `W (u y) = ψ(u) W y` for `u` in the unipotent subgroup 𝖴, with ψ a fixed character, and
`W (h y) = rep h (W y)` for `h` in the compact unitary group `U(κ)`, which sits in G₁ by
`RealPlace.embedH`. Translating `W` on the left by `s ∈ U(κ)` does not change the integral of
`W y i * conj (W y j)` over 𝖴∖G₁. -/
lemma New.IsBesselFunction.integral_mul_conj_embedH_mul {𝔰 : Shape} {I : Type} [Fintype I]
    [DecidableEq I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {W : 𝔰.G₁ → EuclideanSpace ℂ I} (hW : IsBesselFunction rep W)
    (s : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (i j : I) :
    ∫ y : 𝔰.G₁, W (RealPlace.embedH s * y) i * conj (W (RealPlace.embedH s * y) j)
        ∂besselQuotMeasure =
      ∫ y : 𝔰.G₁, W y i * conj (W y j) ∂besselQuotMeasure := by
  -- The element normalises 𝖴, conjugation by it keeps the Haar measure of 𝖴, and the integrand
  -- is invariant under 𝖴 because the characters cancel.
  have h_meas : Measurable fun y ↦ W y i * conj (W y j) := by
    have : StronglyMeasurable W := hW.stronglyMeasurable
    fun_prop
  have h_mem_besselS : RealPlace.embedH s ∈ Shape.Form.besselS :=
    mem_partialUnitriangularGroup_of_mem_floorGroup (toBesselH_mem s)
  have h_inv (u : (𝔰.middleGram (1 : ℂ)).besselU) (y : 𝔰.G₁) :
      W (u • y) i * conj (W (u • y) j) = W y i * conj (W y j) := by
    simp [Subgroup.smul_def, hW.map_unipotent_mul, mul_mul_mul_comm _ (W y i), mul_conj']
  refine (identDistrib_orbitMeasure_comp (F := fun y ↦ W y i * conj (W y j))
    (RealPlace.measurePreserving_conj_bessel mem_besselU besselS_le_normalizer_besselU
      h_mem_besselS)
    (measurePreserving_mul_left _ (RealPlace.embedH s)) (fun u y ↦ ?_) h_inv h_meas).integral_eq
  -- Equivariance: `s * (u * y) = (s * u * s⁻¹) * (s * y)`.
  simp [Subgroup.smul_def, ← mul_assoc]

/-- Let `W : 𝔰.G₁ → ℂ^I` be a Bessel function of type `rep`: it is bounded and measurable,
`W (u y) = ψ(u) W y` for `u` in the unipotent subgroup 𝖴 of `𝔰.G₁`, with ψ a fixed character, and
`W (h y) = rep h (W y)` for `h` in the compact unitary group `U(κ)` = `U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)`
inside `𝔰.G₁`, with `rep` a unitary representation. Suppose that `W` is integrable over 𝖴∖G₁ and
that every matrix commuting with all `rep h` is scalar. Then the operator `∫ W ⊗ W^*` over 𝖴∖G₁ is
the scalar `‖W‖₂ ^ 2 / |I|`. -/
lemma New.IsBesselFunction.integral_mul_conj_eq {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {W : 𝔰.G₁ → EuclideanSpace ℂ I} (hW : IsBesselFunction rep W)
    (h_int : Integrable W besselQuotMeasure)
    (h_irred : ∀ M : Matrix I I ℂ,
      (∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), Commute M (rep h : Matrix I I ℂ)) →
        M ∈ Set.range (scalar I))
    (i j : I) :
    ∫ y : 𝔰.G₁, W y i * conj (W y j) ∂besselQuotMeasure =
      if i = j then (((∫ y : 𝔰.G₁, ‖W y‖ ^ 2 ∂besselQuotMeasure) / Fintype.card I : ℝ) : ℂ)
      else 0 := by
  -- The matrix `M` of these integrals commutes with `rep`, so it is scalar; its trace is the
  -- squared norm of the function.
  let M : Matrix I I ℂ := of fun k l ↦ ∫ y, W y k * conj (W y l) ∂besselQuotMeasure
  have h_int_prod (k l : I) : Integrable (fun y ↦ W y k * conj (W y l)) besselQuotMeasure :=
    (h_int.eval_piLp k).mul_of_top_left (hW.memLp_top.eval_piLp l).star
  have h_comm (s : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) : Commute M (rep s : Matrix I I ℂ) := by
    let R : Matrix I I ℂ := rep s
    suffices h_conj : R * M * star R = M from
      ((commute_unitary_iff_star_right_conjugate (SetLike.coe_mem (rep s))).2 h_conj).symm
    ext p q
    have h_expand (y : 𝔰.G₁) :
        W (RealPlace.embedH s * y) p * conj (W (RealPlace.embedH s * y) q) =
          ∑ l, ∑ k, R p k * (W y k * conj (W y l)) * conj (R q l) := by
      simp [R, hW.map_unitary_mul, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc,
        mul_comm (conj (W y _))]
    calc (R * M * star R) p q
        = ∑ l, ∑ k, R p k * M k l * conj (R q l) := by simp [Matrix.mul_apply, Finset.sum_mul]
      _ = ∫ y, ∑ l, ∑ k, R p k * (W y k * conj (W y l)) * conj (R q l) ∂besselQuotMeasure := by
        simp (disch := fun_prop) only [M, Matrix.of_apply, integral_finsetSum, integral_mul_const,
          integral_const_mul]
      _ = M p q := by simp only [← h_expand, hW.integral_mul_conj_embedH_mul, M, Matrix.of_apply]
  have h_trace : M.trace = (∫ y, ‖W y‖ ^ 2 ∂besselQuotMeasure : ℝ) := by
    calc M.trace = ∫ y, ∑ k, W y k * conj (W y k) ∂besselQuotMeasure :=
        (integral_finsetSum _ fun k _ ↦ h_int_prod k k).symm
      _ = _ := by simp [mul_conj', PiLp.norm_sq_eq_of_L2, ← integral_complex_ofReal]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, scalar I c = M := h_irred M h_comm
  have h_scalar : c = (∫ y, ‖W y‖ ^ 2 ∂besselQuotMeasure : ℝ) / Fintype.card I := by
    simp [← h_trace, ← hc]
  calc _ = scalar I c i j := (congrFun₂ hc i j).symm
    _ = _ := by simp [h_scalar, diagonal_apply]

/-- The coordinates of the full function of a Bessel system `B` are orthonormal in L²(𝖴∖G₁): the
integral of `B.besselFn .full y i` times the conjugate of `B.besselFn .full y j` for the measure
`besselQuotMeasure` is 1 if `i = j` and 0 otherwise. -/
lemma New.BesselSystem.orthonormal {𝔰 : Shape} {b : ℝ} {f : ℕ} (B : BesselSystem 𝔰 b f)
    (i j : B.Index) :
    ∫ y : 𝔰.G₁, B.besselFn .full y i * conj (B.besselFn .full y j) ∂besselQuotMeasure =
      if i = j then 1 else 0 := by
  have hW : IsBesselFunction B.rep (B.besselFn .full) := B.isCutPair.isBesselFunction .full
  have h_mass : ∫ y, ‖B.besselFn .full y‖ ^ 2 ∂besselQuotMeasure = Fintype.card B.Index := by
    simpa [lintegral_enorm_sq B.isCutPair.integrable hW.memLp_top] using
      B.isCutPair.lintegral_sq_full_eq
  rw [hW.integral_mul_conj_eq B.isCutPair.integrable B.irreducible, h_mass]
  simp

/-- Let `W` be a cut pair on G₁: a Bessel function `W .full` and its cut `W .cut`, a Bessel function
that vanishes outside a region whose size is bounded by a power of `b`. By hypothesis a power of the
scaled size, with an exponent proportional to `f` and a base at least 1, times the norm of either
function lies below a majorant `A` of finite integral. Hence the cut function is integrable over
𝖴∖G₁. -/
lemma New.IsCutPair.integrable_cut {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I] {b : ℝ}
    {f : ℕ} {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {W : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ I)} (hW : IsCutPair b f rep W) :
    Integrable (W .cut) besselQuotMeasure := by
  -- The function lies below the decay majorant `A`, whose integral is finite.
  obtain ⟨A, a, hA⟩ : ∃ (A : 𝔰.G₁ → ENNReal) (a : ENNReal), IsDecayMajorant b f W A a :=
    hW.exists_majorant
  have h_le (y : 𝔰.G₁) : ‖W .cut y‖ₑ ≤ A y := by
    have h_one_le_weight : 1 ≤ ENNReal.ofReal (scaledBesselLength y b ^ (3 * 𝔰.r ^ 3 * f)) :=
      ENNReal.one_le_ofReal.2 (one_le_pow₀ (one_le_scaledBesselLength y b))
    exact (le_mul_of_one_le_left' h_one_le_weight).trans (hA.pow_mul_enorm_le .cut y)
  have h_fin : ∫⁻ y, A y ∂besselQuotMeasure < ⊤ := by
    obtain rfl | ha := eq_or_ne a 0
    · have h_zero (y : 𝔰.G₁) : A y = 0 := le_zero_iff.1 (hA.le_bound y)
      simp [h_zero]
    · have h_mul : a * ∫⁻ y, A y ∂besselQuotMeasure < ⊤ :=
        hA.bound_mul_lintegral_le.trans_lt (by finiteness)
      exact ENNReal.lt_top_of_mul_ne_top_right h_mul.ne ha
  exact ⟨(W .cut).continuous.aestronglyMeasurable, (lintegral_mono h_le).trans_lt h_fin⟩

/-- Let `W` be a cut pair of type `rep` with values in `ℂ^I`: a Bessel function `W .full` and its
cut `W♭ = W .cut`, a Bessel function that vanishes outside a region of size bounded in terms of `b`.
Suppose that `rep` is irreducible: every matrix that commutes with all `rep h` is scalar. Then the
operator `∫ W♭ ⊗ W♭^*` over 𝖴∖G₁ is a scalar `c` between `0` and `1`. -/
theorem New.IsCutPair.exists_integral_cut_mul_conj_eq {𝔰 : Shape} {I : Type} [Fintype I]
    [DecidableEq I] [Nonempty I] {b : ℝ} {f : ℕ}
    {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {W : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ I)} (hW : IsCutPair b f rep W)
    (h_irred : ∀ M : Matrix I I ℂ,
      (∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), Commute M (rep h : Matrix I I ℂ)) →
        M ∈ Set.range (scalar I)) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, ∀ i j : I,
      ∫ y : 𝔰.G₁, W .cut y i * conj (W .cut y j) ∂besselQuotMeasure =
        if i = j then (c : ℂ) else 0 := by
  have h_bessel : IsBesselFunction rep (W .cut) := hW.isBesselFunction .cut
  have h_mass : ∫ y, ‖W .cut y‖ ^ 2 ∂besselQuotMeasure ≤ Fintype.card I := by
    simpa [lintegral_enorm_sq hW.integrable_cut h_bessel.memLp_top] using hW.lintegral_sq_cut_le
  refine ⟨(∫ y, ‖W .cut y‖ ^ 2 ∂besselQuotMeasure) / Fintype.card I, ⟨?_, ?_⟩,
    h_bessel.integral_mul_conj_eq hW.integrable_cut h_irred⟩
  · positivity
  · exact div_le_one_of_le₀ h_mass (Nat.cast_nonneg _)

/-- Let `W` be a cut pair of type `rep` with values in `ℂ^I`: a Bessel function `W .full` and its
cut `W♭ = W .cut`, both transforming on the left by a character under the unipotent group 𝖴 and by
`rep` under `U(κ)`, with squared L² norm over 𝖴∖G₁ at most `|I|`; `b` is the parameter of the length
at which `W` is cut, `f` the rate of decay in the length. Suppose that every matrix commuting with
all `rep h` is scalar. Then for every vector `v` the integral of `|⟪v, W♭ y⟫| ^ 2` over 𝖴∖G₁ is at
most `‖v‖ ^ 2`. -/
theorem New.IsCutPair.lintegral_sq_inner_cut_le {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] {b : ℝ} {f : ℕ} {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
    {W : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ I)} (hW : IsCutPair b f rep W)
    (h_irred : ∀ M : Matrix I I ℂ,
      (∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), Commute M (rep h : Matrix I I ℂ)) →
        M ∈ Set.range (scalar I))
    (v : EuclideanSpace ℂ I) :
    ∫⁻ y : 𝔰.G₁, ‖inner ℂ v (W .cut y)‖ₑ ^ 2 ∂besselQuotMeasure ≤ ‖v‖ₑ ^ 2 := by
  -- The operator is a scalar `c ≤ 1`, so the integral is `c * ‖v‖ ^ 2`.
  have h_int : Integrable (W .cut) besselQuotMeasure := hW.integrable_cut
  have h_memLp_top : MemLp (W .cut) ⊤ besselQuotMeasure := (hW.isBesselFunction .cut).memLp_top
  obtain ⟨c, ⟨-, hc_le⟩, h_scalar⟩ : ∃ c ∈ Set.Icc (0 : ℝ) 1, ∀ i j : I,
      ∫ y : 𝔰.G₁, W .cut y i * conj (W .cut y j) ∂besselQuotMeasure =
        if i = j then (c : ℂ) else 0 := hW.exists_integral_cut_mul_conj_eq h_irred
  have h_int_prod (i j : I) :
      Integrable (fun y ↦ W .cut y i * conj (W .cut y j)) besselQuotMeasure :=
    (h_int.eval_piLp i).mul_of_top_left (h_memLp_top.eval_piLp j).star
  have h_expand (y : 𝔰.G₁) : ((‖inner ℂ v (W .cut y)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, conj (v i) * v j * (W .cut y i * conj (W .cut y j)) := by
    rw [ofReal_pow, ← mul_conj', PiLp.inner_apply, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, map_mul, conj_conj]
    ring
  have h_integral : ∫ y, ‖inner ℂ v (W .cut y)‖ ^ 2 ∂besselQuotMeasure = c * ‖v‖ ^ 2 := by
    refine ofReal_injective ?_
    calc ((∫ y, ‖inner ℂ v (W .cut y)‖ ^ 2 ∂besselQuotMeasure : ℝ) : ℂ)
        = ∑ i, ∑ j, conj (v i) * v j *
            ∫ y, W .cut y i * conj (W .cut y j) ∂besselQuotMeasure := by
          simp (disch := fun_prop) only [← integral_complex_ofReal, h_expand, integral_finsetSum,
            integral_const_mul]
      _ = ∑ i, conj (v i) * v i * c := by simp [h_scalar]
      _ = ((c * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          simp [conj_mul', PiLp.norm_sq_eq_of_L2, Finset.sum_mul, mul_comm (c : ℂ)]
  have h_eq : ∫⁻ y : 𝔰.G₁, ‖inner ℂ v (W .cut y)‖ₑ ^ 2 ∂besselQuotMeasure =
      ENNReal.ofReal (∫ y : 𝔰.G₁, ‖inner ℂ v (W .cut y)‖ ^ 2 ∂besselQuotMeasure) :=
    lintegral_enorm_sq (h_int.const_inner v) (h_memLp_top.const_inner v)
  rw [h_eq, h_integral]
  calc ENNReal.ofReal (c * ‖v‖ ^ 2)
      ≤ ENNReal.ofReal (1 * ‖v‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (by
          rw [mul_comm, one_mul]
          exact mul_le_of_le_one_right (sq_nonneg ‖v‖) hc_le)
    _ = ‖v‖ₑ ^ 2 := by rw [one_mul, ENNReal.ofReal_pow (norm_nonneg v), ofReal_norm]

end GrhPort5

-- New.Spanning.Unfolding.Packing
section GrhPort6

/-!
# Class cutoffs and counting frames in boxes

The translates of the cutoff `S.classCutoff c` of a class `c` are shown to add up to one, and
weights bounded by cutoffs are shown to add up to at most a bound for the number of frames in a box.

## Main definitions and results

* `New.Filling.frameImage_eq_frameImage_one_of_close`: a term that moves the frame vectors of a
  point in a box very little fixes the frame.
* `New.Filling.encard_image_frameImage_le`: terms `γ` with `γ⁻¹ y` in a box have few images of the
  frame, since the frame vectors of the points `γ⁻¹ y` lie in a ball and are separated.
* `New.Filling.tsum_le_of_le_classCutoff_mul`: weights bounded by cutoffs add up to at most that
  bound for the number of frames.

Notions from other files:
* `New.frameImage`, `New.frameVector`: the image `γ f` of the frame `f = (e₁, …, e_ϱ, z)` under a
  matrix `γ`, and the vector `y⁻¹ f_a` in Euclidean space.
* `New.frameBox`, `New.besselLength`: the points whose frame vectors have norm at most `ρ`, and the
  infimum of `‖s y‖ + 1` (operator norm) over `s` in the Bessel subgroup.
* `New.Filling.frameBoxRadius`, `New.Filling.basisScale`: the number `S.b ^ (37 n)`, and the scales
  of the normalised basis at an infinite place.
* `New.Filling.classUnipotent`, `New.Filling.classCutoff`: the congruence group of rational
  unipotent elements attached to a class `c`, and a cutoff for its subgroup fixing the frame times
  the indicator of the reduced points.
* `New.Filling.termsOver`: the rational `γ` with `h_c⁻¹ γ h_c'` integral and of reduction `s`, where
  `h_c` is the representative `New.Filling.classRep` of the class `c`.
* `New.Filling.IsAdmissible`: the standing hypotheses, among them the size inequalities between
  `S.b`, `S.realM v` and `S.N`.
-/
section BoxPartition

open ENNReal Fin Matrix Module Set Norms.L2Operator Subgroup

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
/-- Let `γ`, `γ'` be rational elements of the unitary group whose images `γ f`, `γ' f` of the frame
`f = (e₁, …, e_ϱ, z)` differ only in the coordinates along the `e_a`. At an infinite place `v`, the
`b`-th frame vectors of `γ⁻¹ y` and `γ'⁻¹ y` then differ by a combination of the vectors `y⁻¹ e_a`.
The coefficient of `y⁻¹ e_a` is the difference of the coordinates along `e_a`, embedded by `Φ v` and
multiplied by the ratio of the scales of `f_b` and `e_a` in the normalised basis at `v`
(`S.basisScale v`). -/
lemma frameVector_sub_eq_sum {γ γ' : S.G E}
    (h_rows : (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).toRows₂ =
      (frameImage (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).toRows₂)
    (y : 𝔰.G₁) (v : NumberField.InfinitePlace E) (b : Fin (𝔰.ϱ + 1)) :
    frameVector ((S.ratToInf γ v)⁻¹ * y) b - frameVector ((S.ratToInf γ' v)⁻¹ * y) b =
      ∑ a : Fin 𝔰.ϱ,
        (Φ v ((γ - γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (Sum.inl a) (𝔰.besselFrame b)) *
            (S.basisScale v (𝔰.besselFrame b) / S.basisScale v (𝔰.besselFrame a.castSucc))) •
          frameVector y a.castSucc := by
  ext i
  -- The coordinates of `(u⁻¹ y)⁻¹ f_b = y⁻¹ (u f_b)`.
  have h_coord (u : S.G E) : frameVector ((S.ratToInf u v)⁻¹ * y) b i =
      ∑ j : 𝔰.BesselIndex, y⁻¹.val i j * (Φ v (u.val j (𝔰.besselFrame b)) *
        (S.basisScale v (𝔰.besselFrame b) / S.basisScale v j)) := by
    simp [frameVector, Matrix.mul_apply]
  have h_lower (j : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) :
      γ.val (Sum.inr j) (𝔰.besselFrame b) = γ'.val (Sum.inr j) (𝔰.besselFrame b) :=
    congr_fun₂ h_rows j b
  rw [PiLp.sub_apply, h_coord, h_coord, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [h_lower]
  simp [frameVector, mul_sub, mul_comm]

/-- Reduction of frames: for every class `c` and every point `y` at the infinite places, some `u` in
the congruence group `S.classUnipotent c` of rational unipotent elements makes all entries of
`gramSchmidtMatrix` of the components of `u y` at most `S.b ^ 26` in absolute value. Here
`gramSchmidtMatrix x` is the upper unitriangular matrix expressing the frame vectors
`x⁻¹ e₁, …, x⁻¹ e_ϱ, x⁻¹ z` in their Gram–Schmidt orthogonalisation. -/
lemma exists_gramSchmidtMatrix_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (c : S.Classes) (y : NumberField.InfinitePlace E → 𝔰.G₁) :
    ∃ u : S.classUnipotent c, ∀ (v : NumberField.InfinitePlace E) (a b : Fin (𝔰.ϱ + 1)),
      ‖gramSchmidtMatrix (S.ratToInf u v * y v) a b‖ ≤ S.b ^ 26 := by
  obtain ⟨D, hD⟩ : ∃ D : Set (NumberField.InfinitePlace E → ℂ), S.IsResidueDomain D :=
    S.exists_isResidueDomain
  obtain ⟨u, hu⟩ : ∃ u₀ : S.classUnipotent c, ∀ u : S.classUnipotent c,
      S.ratToInf u * y ∈ S.reducedPoints D ↔ (u * u₀⁻¹).val ∈ S.classUnipotent₀ c :=
    hD.exists_mul_mem_reducedPoints_iff_rightCoset c y
  exact ⟨u, hD.norm_gramSchmidtMatrix_le ((hu u).2 (by simp))⟩

/-- The indicator of the reduced points for the chosen set of representatives is a partition of
unity in boxes (`IsBoxPartitionOfUnity`) for every class `c`. -/
lemma isBoxPartitionOfUnity_reducedIndicator [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (c : S.Classes) :
    S.IsBoxPartitionOfUnity c S.reducedIndicator :=
  IsResidueDomain.isBoxPartitionOfUnity (Classical.epsilon_spec S.exists_isResidueDomain) c

/-- Let `ω` be a partition of unity in boxes for the class `c`: a weight whose translates under
`S.classUnipotent c` add up to one modulo the subgroup fixing the frame, and which vanishes unless
the frame vectors `(y v)⁻¹ f_a` have norm at most `b ^ 27` times `besselLength (y v)`, the infimum
of `‖s (y v)‖ + 1` over `s` in the Bessel subgroup. Here `b = S.b`. If `ω y ≠ 0` and
`besselLength (y v)` is at most `b ^ (6 n + 2) R` with `n = 𝔰.n`, then the frame vectors of `y v`
have norm at most `frameBoxRadius * R`. -/
lemma IsBoxPartitionOfUnity.mem_frameBox {c : S.Classes}
    {ω : (NumberField.InfinitePlace E → 𝔰.G₁) → ℝ≥0∞}
    (hω : S.IsBoxPartitionOfUnity c ω) {y : NumberField.InfinitePlace E → 𝔰.G₁} (hy : ω y ≠ 0)
    {v : NumberField.InfinitePlace E} {R : ℝ} (hR : 0 ≤ R)
    (h_size : besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2) * R) :
      y v ∈ frameBox (S.frameBoxRadius * R) := by
  intro a
  have hb : 1 ≤ S.b := S.one_le_b
  grw [hω.mem_frameBox_besselLength y v hy a, h_size, frameBoxRadius, ← mul_assoc, ← pow_add]
  -- Exponents of `b`: `27 + 6 n + 2 ≤ 37 n`.
  gcongr
  nlinarith [S.ten_pow_five_le_varrho]

/-- The cutoff `S.classCutoff c` of a class `c` is a cutoff for the rational unipotent elements
fixing the frame, times the indicator of the reduced points. If it is not zero at `y` and
`besselLength (y v)`, the infimum of `‖s (y v)‖ + 1` over `s` in the Bessel subgroup, is at most
`b ^ (6 n + 2) R`, with `b = S.b` and `n = 𝔰.n`, then the frame vectors `(y v)⁻¹ f_a` have norm at
most `frameBoxRadius * R`, where `frameBoxRadius = b ^ (37 n)`. -/
lemma mem_frameBox_of_classCutoff_ne_zero [HasPrimitiveRoot5040 E] [S.IsAdmissible] {c : S.Classes}
    {y : NumberField.InfinitePlace E → 𝔰.G₁} (hy : S.classCutoff c y ≠ 0)
    {v : NumberField.InfinitePlace E} {R : ℝ} (hR : 0 ≤ R)
    (h_size : besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2) * R) :
      y v ∈ frameBox (S.frameBoxRadius * R) := by
  rw [classCutoff] at hy
  exact (isBoxPartitionOfUnity_reducedIndicator c).mem_frameBox (right_ne_zero_of_mul hy) hR h_size

/-- If the cutoff of the class `c` is not zero at `y` and all components of `y` have length at most
`S.b ^ (6 n + 2)` with `n = 𝔰.n` (`InCut`), then `y` lies in the set `boxedPoints` of reduced points
in the cut. -/
lemma mem_boxedPoints_of_classCutoff_ne_zero {c : S.Classes}
    {y : NumberField.InfinitePlace E → 𝔰.G₁} (hy : S.classCutoff c y ≠ 0)
    (h_cut : ∀ v : NumberField.InfinitePlace E, InCut (y v) S.b) : y ∈ S.boxedPoints := by
  rw [classCutoff] at hy
  exact mem_boxedPoints_of_reducedIndicator_ne_zero (right_ne_zero_of_mul hy) h_cut

/-- The translates of `S.classCutoff c` under the congruence group `S.classUnipotent c` of rational
unipotent elements add up to one at every point `y`. -/
lemma tsum_classCutoff_eq_one [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (c : S.Classes) (y : NumberField.InfinitePlace E → 𝔰.G₁) :
    ∑' u : S.classUnipotent c, S.classCutoff c (S.ratToInf u * y) = 1 := by
  obtain ⟨β, hβ, -, hβ_sum⟩ := S.exists_classCutoff_eq_mul c
  -- The translates of `β` add up to one on each coset of `S.classUnipotent₀ c`.
  rw [hβ]
  refine (isBoxPartitionOfUnity_reducedIndicator c).tsum_mul_eq_one y
    (fun u ↦ β (S.ratToInf u * y)) fun γ ↦ ?_
  simpa [mul_assoc] using hβ_sum (S.ratToInf γ * y)

/-- Let `f = (e₁, …, e_ϱ, z)` be the frame. If the hermitian products `S.frameProducts g b a` of
`f_b` with `g f_a` equal those of `f_b` with `f_a` for all `b`, then `g` moves `f_a` only along the
vectors `e_i`: all other coordinates of `g f_a` and `f_a` agree. -/
lemma frameImage_inr_eq_of_frameProducts_eq {g : S.G E} {a : Fin (𝔰.ϱ + 1)}
    (h : ∀ b : Fin (𝔰.ϱ + 1), S.frameProducts g b a = S.frameProducts 1 b a) :
    ∀ i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ,
      frameImage (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (Sum.inr i) a =
        frameImage 1 (Sum.inr i) a := by
  -- `h` gives the coordinates along `e*_i` and `z`. Unitarity then says that the middle part of
  -- `g f_a - f_a` is isotropic for `S.ratMiddle E`, which is anisotropic off `z`, so that part
  -- vanishes too.
  let w (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) : E :=
    (g - 1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (Sum.inr i) (𝔰.besselFrame a)
  have h_dual (i : Fin 𝔰.ϱ) : w (Sum.inr i) = 0 := by
    cases a using lastCases <;>
      simpa [w, frameGram, splitGram, Matrix.mul_apply, Matrix.one_apply] using h i.castSucc
  have h_z : w (Sum.inl (Sum.inr ())) = 0 := by
    cases a using lastCases <;>
      simpa [w, frameGram, splitGram, middleGram, Matrix.mul_apply, Matrix.one_apply, sub_eq_zero,
        S.N_prime.ne_zero] using h (last 𝔰.ϱ)
  have h_unitary :
      ((g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)ᴴ * (S.ratMiddle E).splitGram * g).diag
        (𝔰.besselFrame a) = (S.ratMiddle E).splitGram.diag (𝔰.besselFrame a) :=
    congr_fun₂ g.prop (𝔰.besselFrame a) (𝔰.besselFrame a)
  have h_isotropic : star (w ∘ Sum.inl) ⬝ᵥ S.ratMiddle E *ᵥ (w ∘ Sum.inl) = 0 := by
    -- Expand `h_unitary`; the terms pairing `e_i` with `e*_i` vanish by `h_dual`.
    cases a using lastCases with
    | last =>
      have h_dual_zero (i : Fin 𝔰.ϱ) : g.val (Sum.inr (Sum.inr i)) 𝔰.z = 0 := by
        simpa [w, Matrix.one_apply] using h_dual i
      have h_z_one : g.val 𝔰.z 𝔰.z = 1 := by simpa [w, sub_eq_zero] using h_z
      simpa [w, splitGram, middleGram, mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
        h_dual_zero, h_z_one] using h_unitary
    | cast a =>
      have h_dual_zero (i : Fin 𝔰.ϱ) : g.val (Sum.inr (Sum.inr i)) (Sum.inl a) = 0 := by
        simpa [w, Matrix.one_apply] using h_dual i
      simpa [w, splitGram, middleGram, mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply,
        h_dual_zero, mul_assoc] using h_unitary
  have h_middle : w ∘ Sum.inl = 0 := S.eq_zero_of_ratMiddle_form_eq_zero _ h_z h_isotropic
  rintro (j | i)
  · exact sub_eq_zero.1 (congr_fun h_middle j)
  · exact sub_eq_zero.1 (h_dual i)

/-- The hermitian products `S.frameProducts` of the frame vector `f_b` with `γ f_a` and with
`γ' f_a` differ, under the embedding `Φ v` at the place `v`, by at most `S.N` times the norm of
`y⁻¹ f_b` times the distance of the `a`-th frame vectors of `γ⁻¹ y` and `γ'⁻¹ y`. -/
lemma norm_Φ_frameProducts_sub_le [S.IsAdmissible]
    (γ γ' : S.G E) (y : 𝔰.G₁) (v : NumberField.InfinitePlace E) (a b : Fin (𝔰.ϱ + 1)) :
    ‖Φ v (S.frameProducts γ b a - S.frameProducts γ' b a)‖ ≤
      S.N * (‖frameVector y b‖ *
        ‖frameVector ((S.ratToInf γ v)⁻¹ * y) a - frameVector ((S.ratToInf γ' v)⁻¹ * y) a‖) := by
  let F (u : S.G E) : EuclideanSpace ℂ 𝔰.BesselIndex := frameVector ((S.ratToInf u v)⁻¹ * y) a
  let t : ℝ := S.realM v ^ (𝔰.ϱ - b) * S.realM v ^ (𝔰.ϱ - a)
  have ht : 1 ≤ |t| := by
    rw [abs_mul, abs_pow, abs_pow]
    bound [S.one_le_abs_realM]
  have hN : (S.N : ℝ) ≠ 0 := mod_cast S.N_prime.ne_zero
  have h_inner (u : S.G E) : inner ℂ (frameVector y b) (toEuclideanLin 𝔰.J₁ (F u)) =
      (t / S.N : ℝ) * Φ v (S.frameProducts u b a) := by
    rw [← realFrameGram_eq_inner, realFrameGram_ratToInf]
  have h_sub : inner ℂ (frameVector y b) (toEuclideanLin 𝔰.J₁ (F γ - F γ')) =
      (t / S.N : ℝ) * Φ v (S.frameProducts γ b a - S.frameProducts γ' b a) := by
    rw [map_sub, inner_sub_right, h_inner, h_inner, map_sub, mul_sub]
  calc _ ≤ |t| * ‖Φ v (S.frameProducts γ b a - S.frameProducts γ' b a)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) ht
    _ = S.N * ‖inner ℂ (frameVector y b) (toEuclideanLin 𝔰.J₁ (F γ - F γ'))‖ := by
        rw [h_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast]
        field
    _ ≤ S.N * (‖frameVector y b‖ * ‖F γ - F γ'‖) := by grw [norm_inner_J₁_le]

/-- For a term `γ` over `(c, s, c')`, the coordinates along the `e_a` of the images `γ f_b` of the
frame vectors `e₁, …, e_ϱ, z` are algebraic integers. -/
lemma termsOver.isIntegral_inl_besselFrame {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}
    (hγ : γ ∈ S.termsOver c s c') (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)) :
    IsIntegral ℤ (γ.val (Sum.inl a) (𝔰.besselFrame b)) := by
  have h_int : (S.translateByClassReps c c' γ).val (Sum.inl a) (𝔰.besselFrame b) ∈ Ô E :=
    termsOver.isIntMatrix_translateByClassReps hγ (Sum.inl a) (𝔰.besselFrame b)
  -- The change to the lattice bases of `c` and `c'` keeps this entry.
  cases b using lastCases <;>
    simpa [coe_translateByClassReps, classBasis, toBesselH, besselLatticeBasis, Matrix.mul_apply,
      Matrix.one_apply] using h_int

/-- The scales `S.basisScale v` that normalise the basis at the place `v`
(`S.realM v ^ (ϱ - a + 1) / √N` on `e_a`, `1 / √N` on `z`) of two frame vectors differ by a factor
of at most `S.b ^ (23 ϱ)`. -/
lemma one_le_pow_mul_norm_basisScale_div [S.IsAdmissible]
    (v : NumberField.InfinitePlace E) (a b : Fin (𝔰.ϱ + 1)) :
    1 ≤ S.b ^ (23 * 𝔰.ϱ) *
      ‖S.basisScale v (𝔰.besselFrame b) / S.basisScale v (𝔰.besselFrame a)‖ := by
  have h_realM : 1 ≤ |S.realM v| := S.one_le_abs_realM v
  have hN : (√S.N : ℂ) ≠ 0 := by simp [S.N_prime.ne_zero]
  have h_quot : ‖S.basisScale v (𝔰.besselFrame b) / S.basisScale v (𝔰.besselFrame a)‖ =
      |S.realM v| ^ (𝔰.ϱ - b) / |S.realM v| ^ (𝔰.ϱ - a) := by
    rw [basisScale_besselFrame, basisScale_besselFrame, div_div_div_cancel_right₀ hN]
    simp
  rw [h_quot, ← mul_div_assoc, one_le_div₀ (by positivity)]
  calc |S.realM v| ^ (𝔰.ϱ - a) ≤ (S.b ^ 23) ^ 𝔰.ϱ := by grw [Nat.sub_le, abs_realM_le]
    _ ≤ S.b ^ (23 * 𝔰.ϱ) * |S.realM v| ^ (𝔰.ϱ - b) := by
        rw [← pow_mul]
        exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans S.one_le_b) _)
          (one_le_pow₀ h_realM)

/-- Let `f = (e₁, …, e_ϱ, z)` be the frame. Suppose that `γ f` and `γ' f` differ only along the
`e_x`, and that `γ f_b` and `γ' f_b` have the same coordinates along `e_x` for `x > a`. Then the
difference of their coordinates along `e_a`, times the ratio of the scales of `f_b` and `e_a` in
the normalised basis at `v` (`S.basisScale v`), is at most the operator norm `‖w y‖` times the
distance of the `b`-th frame vectors of `γ⁻¹ y` and `γ'⁻¹ y`, for every `w` in the unipotent
subgroup `besselU`, whose rows along the `e_a` are unitriangular. -/
lemma norm_Φ_sub_mul_norm_basisScale_div_le {γ γ' : S.G E}
    (h_rows : (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).toRows₂ =
      (frameImage (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).toRows₂)
    {a : Fin 𝔰.ϱ} {b : Fin (𝔰.ϱ + 1)}
    (h_later : ∀ x : Fin 𝔰.ϱ, a < x →
      γ.val (Sum.inl x) (𝔰.besselFrame b) = γ'.val (Sum.inl x) (𝔰.besselFrame b))
    {w : 𝔰.G₁} (hw : w ∈ besselU) (y : 𝔰.G₁) (v : NumberField.InfinitePlace E) :
    ‖Φ v (γ.val (Sum.inl a) (𝔰.besselFrame b) - γ'.val (Sum.inl a) (𝔰.besselFrame b))‖ *
        ‖S.basisScale v (𝔰.besselFrame b) / S.basisScale v (𝔰.besselFrame a.castSucc)‖ ≤
      ‖((w * y : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ *
        ‖frameVector ((S.ratToInf γ v)⁻¹ * y) b - frameVector ((S.ratToInf γ' v)⁻¹ * y) b‖ := by
  have h_triangular (x : Fin 𝔰.ϱ) (hx : x ≤ a) :
      w.val (Sum.inl a) (𝔰.besselFrame x.castSucc) = if a = x then 1 else 0 := by
    simpa [Matrix.one_apply] using mem_besselU.1 hw (Sum.inl a) (Sum.inl x) hx
  rw [frameVector_sub_eq_sum h_rows, ← norm_mul]
  refine Eq.trans_le ?_ (norm_sum_le_mul_norm_sum_frameVector castSucc _ (Sum.inl a))
  -- Only the term `x = a` is left in row `a` of `w` applied to the combination.
  rw [Fintype.sum_eq_single a, h_triangular a le_rfl, ite_eq_left rfl, mul_one, Matrix.sub_apply]
  intro x hx
  rcases hx.lt_or_gt with h_lt | h_gt
  · rw [h_triangular x h_lt.le, ite_eq_right hx.symm, mul_zero]
  · rw [Matrix.sub_apply, h_later x h_gt, sub_self, map_zero, zero_mul, zero_mul]

variable [S.IsAdmissible]

/-- **Rigidity of frames.** Let `E` be a CM field and `S` admissible filling data over `E`
(`IsAdmissible`), with parameters `b = S.b` and `N = S.N`, a prime. Let `g` be a term over some
`(d, r, d')`: a rational element with `h_d⁻¹ g h_d'` integral and of reduction `r`, where `h_d` is
the representative of the class `d` (`termsOver`). Let `R ≥ 1`, `n = 𝔰.n` and
`ρ = frameBoxRadius * R` with `frameBoxRadius = b ^ (37 n)`. The frame is `f = (e₁, …, e_ϱ, 𝔰.z)`.
Let `z` be a point at the infinite places such that at every place the infimum `besselLength` of
`‖s z‖ + 1` over the Bessel subgroup is at most `b ^ (6 n + 2) R` and the frame vectors `z⁻¹ f_a`
have norm at most `ρ`. If the frame vectors of `g⁻¹ z` and `z` are at distance less than `(N ρ)⁻¹`
at every place, then `g` fixes the frame, that is, `g f = f`. -/
lemma frameImage_eq_frameImage_one_of_close {g : S.G E} {d : S.Classes} {r : S.ResidueGL}
    {d' : S.Classes}
    (hg : g ∈ S.termsOver d r d') {z : NumberField.InfinitePlace E → 𝔰.G₁} {R : ℝ} (hR : 1 ≤ R)
    (h_box : ∀ v : NumberField.InfinitePlace E, z v ∈ frameBox (S.frameBoxRadius * R))
    (h_size : ∀ v : NumberField.InfinitePlace E, besselLength (z v) ≤ S.b ^ (6 * 𝔰.n + 2) * R)
    (h_close : ∀ (v : NumberField.InfinitePlace E) (a : Fin (𝔰.ϱ + 1)),
      ‖frameVector ((S.ratToInf g v)⁻¹ * z v) a - frameVector (z v) a‖ <
        (S.N * (S.frameBoxRadius * R))⁻¹) :
    frameImage (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) = frameImage 1 := by
  have hb_one : 1 ≤ S.b := S.one_le_b
  have hρ : 0 < S.frameBoxRadius * R := by
    rw [frameBoxRadius]
    positivity
  have hNρ : 0 < S.N * (S.frameBoxRadius * R) := mul_pos (mod_cast S.N_prime.pos) hρ
  let δ (v : NumberField.InfinitePlace E) (a : Fin (𝔰.ϱ + 1)) : ℝ :=
    ‖frameVector ((S.ratToInf g v)⁻¹ * z v) a - frameVector ((S.ratToInf 1 v)⁻¹ * z v) a‖
  -- An integral function whose change from `1` to `g` is at most `N ρ` times the move `δ` of a
  -- frame vector does not change: the change is an algebraic integer of norm `< 1` at all places.
  have h_rigid {f : S.G E → E}
      (h_int : ∀ {c : S.Classes} {s : S.ResidueGL} {c' : S.Classes} {γ : S.G E},
        γ ∈ S.termsOver c s c' → IsIntegral ℤ (f γ))
      (a : Fin (𝔰.ϱ + 1))
      (h_le : ∀ v : NumberField.InfinitePlace E,
        ‖Φ v (f g - f 1)‖ ≤ S.N * (S.frameBoxRadius * R) * δ v a) : f g = f 1 := by
    have h_sub : IsIntegral ℤ (f g - f 1) := (h_int hg).sub (h_int (S.classUnipotent d).one_mem.2)
    refine sub_eq_zero.1 (eq_zero_of_forall_norm_lt_one h_sub fun v ↦ (h_le v).trans_lt ?_)
    rw [← lt_div_iff₀' hNρ]
    simpa [δ] using h_close v a
  have h_gram (a b : Fin (𝔰.ϱ + 1)) : S.frameProducts g b a = S.frameProducts 1 b a := by
    refine h_rigid (fun hγ ↦ isIntegral_frameProducts hγ b a) a fun v ↦ ?_
    grw [norm_Φ_frameProducts_sub_le g 1 (z v), h_box v b, ← mul_assoc]
  have h_lower (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)) :
      frameImage (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (Sum.inr i) b =
        frameImage 1 (Sum.inr i) b :=
    frameImage_inr_eq_of_frameProducts_eq (h_gram b) i
  -- The coordinates along the `e_a` remain: downward induction on `a`.
  refine Matrix.ext (Sum.forall.2 ⟨fun a b ↦ ?_, h_lower⟩)
  induction a using WellFoundedGT.induction with | ind a ih => ?_
  refine h_rigid (f := fun γ ↦ γ.val (Sum.inl a) (𝔰.besselFrame b))
    (fun hγ ↦ termsOver.isIntegral_inl_besselFrame hγ a b) b fun v ↦ ?_
  obtain ⟨w, hw, hw_norm⟩ : ∃ w ∈ besselU,
      ‖((w * z v : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ S.b ^ (6 * 𝔰.n + 2) * R :=
    RealPlace.exists_norm_le_of_besselLength_le (h_size v)
  have h_exp : S.b ^ (23 * 𝔰.ϱ) * S.b ^ (6 * 𝔰.n + 2) ≤ S.frameBoxRadius := by
    rw [frameBoxRadius, ← pow_add]
    gcongr
    nlinarith [S.ten_pow_five_le_varrho]
  set ε : ℝ := ‖Φ v (g.val (Sum.inl a) (𝔰.besselFrame b) -
    (1 : S.G E).val (Sum.inl a) (𝔰.besselFrame b))‖
  calc ε ≤ ε * (S.b ^ (23 * 𝔰.ϱ) *
        ‖S.basisScale v (𝔰.besselFrame b) / S.basisScale v (𝔰.besselFrame a.castSucc)‖) :=
        le_mul_of_one_le_right (norm_nonneg _) (one_le_pow_mul_norm_basisScale_div v _ b)
    _ ≤ S.b ^ (23 * 𝔰.ϱ) * (S.b ^ (6 * 𝔰.n + 2) * R * δ v b) := by
        grw [mul_left_comm, norm_Φ_sub_mul_norm_basisScale_div_le (Matrix.ext h_lower) ih hw (z v),
          hw_norm]
    _ = S.b ^ (23 * 𝔰.ϱ) * S.b ^ (6 * 𝔰.n + 2) * R * δ v b := by ring
    _ ≤ S.N * (S.frameBoxRadius * R) * δ v b := by
        grw [h_exp, ← S.N_prime.one_le, Nat.cast_one, one_mul]

variable [HasPrimitiveRoot5040 E]

omit [HasPrimitiveRoot5040 E] in
/-- **Packing of frames.** Let `E` be a CM field, `𝔰` a shape (`𝔰.ϱ` hyperbolic planes), and `S`
admissible data of the filling theorem over `E` (`IsAdmissible`), with parameter `b = S.b`. Let
`n = 𝔰.n`, `R ≥ 1` and `frameBoxRadius = b ^ (37 n)`. The frame is `f = (e₁, …, e_ϱ, z)`, and the
frame vectors of `x ∈ 𝔰.G₁` are the `x⁻¹ f_a` (`frameVector x a`). Let `A` be a set of rational `γ`,
each in `termsOver c s c'` for the given class `c` and some `s`, `c'`. Let `y` be a point of `𝔰.G₁`
at each infinite place. Suppose that for `γ ∈ A` the point `x = (S.ratToInf γ)⁻¹ y` has, at every
place, infimum of `‖s x‖ + 1` over the Bessel subgroup (`besselLength`) at most `b ^ (6 n + 2) R`.
Suppose also that it has frame vectors of norm at most `frameBoxRadius * R` (`frameBox`), and that
the frame vectors of any two of these points differ by an element of the real subspace `V`. Then the
images `γ f` (`frameImage`) of the frame take at most `(b ^ (6 n ^ 2) R ^ 2) ^ dim V` values on
`A`. -/
theorem encard_image_frameImage_le {c : S.Classes} {y : NumberField.InfinitePlace E → 𝔰.G₁}
    {R : ℝ} (hR : 1 ≤ R) {A : Set (S.G E)}
    (h_over : ∀ γ ∈ A, ∃ (s : S.ResidueGL) (c' : S.Classes), γ ∈ S.termsOver c s c')
    (h_size : ∀ γ ∈ A, ∀ v : NumberField.InfinitePlace E,
      besselLength (((S.ratToInf γ)⁻¹ * y) v) ≤ S.b ^ (6 * 𝔰.n + 2) * R)
    (h_box : ∀ γ ∈ A, ∀ v : NumberField.InfinitePlace E,
      ((S.ratToInf γ)⁻¹ * y) v ∈ frameBox (S.frameBoxRadius * R))
    {V : Submodule ℝ
      (NumberField.InfinitePlace E → Fin (𝔰.ϱ + 1) → EuclideanSpace ℂ 𝔰.BesselIndex)}
    (hV : ∀ γ ∈ A, ∀ γ' ∈ A,
      (fun v : NumberField.InfinitePlace E ↦ frameVector (((S.ratToInf γ)⁻¹ * y) v)) -
        (fun v : NumberField.InfinitePlace E ↦ frameVector (((S.ratToInf γ')⁻¹ * y) v)) ∈ V) :
    ((fun γ : S.G E ↦ frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)) '' A).encard ≤
      ENNReal.ofReal ((S.b ^ (6 * 𝔰.n ^ 2) * R ^ 2) ^ finrank ℝ V) := by
  -- With `ρ = frameBoxRadius * R`, terms with different frames give points of `V` at distance at
  -- least `(N ρ)⁻¹` (`frameImage_eq_frameImage_one_of_close`) in the ball of radius `2 ρ`;
  -- `encard_le_of_separated` compares volumes.
  rcases A.eq_empty_or_nonempty with rfl | ⟨γ₀, hγ₀⟩
  · simp
  have hb : 1000 ≤ S.b := S.thousand_le_b
  set ρ : ℝ := S.frameBoxRadius * R with hρ_eq
  have hρ : 0 < ρ := by
    rw [hρ_eq, frameBoxRadius]
    positivity
  have hNρ : 0 < S.N * ρ := mul_pos (mod_cast S.N_prime.pos) hρ
  let frame (p : A) : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) E :=
    frameImage (p.val : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)
  obtain ⟨u, h_image, h_inj⟩ : ∃ u : Set A, frame '' u = range frame ∧ InjOn frame u :=
    exists_image_eq_injOn_of_subset_range le_rfl
  let F (γ : S.G E) (v : NumberField.InfinitePlace E) :
      Fin (𝔰.ϱ + 1) → EuclideanSpace ℂ 𝔰.BesselIndex :=
    frameVector (((S.ratToInf γ)⁻¹ * y) v)
  let f (p : A) : V := ⟨F γ₀ - F p, hV γ₀ hγ₀ p p.2⟩
  have h_sep : u.Pairwise fun p q ↦ (S.N * ρ)⁻¹ ≤ ‖f p - f q‖ := by
    refine fun p hp q hq h_ne ↦ not_lt.1 fun h_close ↦ h_ne (h_inj hp hq ?_)
    obtain ⟨s, d, hp_over⟩ : ∃ (s : S.ResidueGL) (d : S.Classes), p.val ∈ S.termsOver c s d :=
      h_over p p.2
    obtain ⟨s', d', hq_over⟩ : ∃ (s : S.ResidueGL) (d : S.Classes), q.val ∈ S.termsOver c s d :=
      h_over q q.2
    -- The inverse of the term `p⁻¹ q` sends `p⁻¹ y` to `q⁻¹ y`, whose frame vectors are close.
    refine frameImage_inv_mul_eq_iff.1 (frameImage_eq_frameImage_one_of_close
      (termsOver.mul (termsOver.inv hp_over) hq_over) hR
      (h_box p p.2) (h_size p p.2) fun v a ↦ lt_of_le_of_lt ?_ h_close)
    have h_point : (S.ratToInf (p.val⁻¹ * q.val) v)⁻¹ * ((S.ratToInf p.val)⁻¹ * y) v =
        ((S.ratToInf q.val)⁻¹ * y) v := by
      simp [mul_assoc]
    have h_diff : ‖f p - f q‖ = ‖F q - F p‖ := by
      rw [← Submodule.norm_coe, Submodule.coe_sub, ← sub_sub_sub_cancel_left (F p) (F q) (F γ₀)]
    rw [h_point, h_diff]
    exact (norm_le_pi_norm ((F q - F p) v) a).trans (norm_le_pi_norm (F q - F p) v)
  have h_norm (γ : S.G E) (hγ : γ ∈ A) : ‖F γ‖ ≤ ρ :=
    (pi_norm_le_iff_of_nonneg hρ.le).2 fun v ↦ (pi_norm_le_iff_of_nonneg hρ.le).2 (h_box γ hγ v)
  have h_ball (p : A) (_ : p ∈ u) : ‖f p‖ ≤ ρ + ρ :=
    norm_sub_le_of_le (h_norm γ₀ hγ₀) (h_norm p p.2)
  have h_one : 1 ≤ S.b ^ (60 * 𝔰.n) * ρ ^ 2 := by
    have hb_one : 1 ≤ S.b := S.one_le_b
    -- `bound` diverges on the exponent `60 * 𝔰.n` (`New.Shape.n` is an abbrev).
    have h_rad : (1 : ℝ) ≤ S.frameBoxRadius * R := by
      rw [frameBoxRadius]
      refine le_trans ?_ (mul_le_mul (one_le_pow₀ hb_one) hR zero_le_one
        (zero_le_one.trans (one_le_pow₀ hb_one)))
      norm_num
    rw [hρ_eq]
    refine le_trans ?_ (mul_le_mul (one_le_pow₀ hb_one) (one_le_pow₀ h_rad) zero_le_one
      (zero_le_one.trans (one_le_pow₀ hb_one)))
    norm_num
  have h_ratio : 1 + 2 * (ρ + ρ) / (S.N * ρ)⁻¹ ≤ S.b ^ (6 * 𝔰.n ^ 2) * R ^ 2 :=
    calc 1 + 2 * (ρ + ρ) / (S.N * ρ)⁻¹ = 1 + 4 * (S.N * ρ ^ 2) := by
          rw [div_inv_eq_mul]
          ring
      _ ≤ 5 * (S.b ^ (60 * 𝔰.n) * ρ ^ 2) := by
          grw [IsAdmissible.N_le]
          linarith
      _ ≤ S.b * (S.b ^ (60 * 𝔰.n) * ρ ^ 2) := by
          gcongr
          linarith
      _ = S.b ^ (74 * 𝔰.n + 60 * 𝔰.n + 1) * R ^ 2 := by
          rw [hρ_eq, frameBoxRadius]
          ring
      _ ≤ S.b ^ (6 * 𝔰.n ^ 2) * R ^ 2 := by
          -- `gcongr` diverges on the exponents containing `New.Shape.n`.
          have h_large : 23 ≤ 𝔰.n := by linarith [S.ten_pow_five_le_varrho]
          have h_exp : 74 * 𝔰.n + 60 * 𝔰.n + 1 ≤ 6 * 𝔰.n ^ 2 := by
            calc 74 * 𝔰.n + 60 * 𝔰.n + 1 ≤ 138 * 𝔰.n := by omega
              _ = 6 * 𝔰.n * 23 := by ring
              _ ≤ 6 * 𝔰.n * 𝔰.n := Nat.mul_le_mul (Nat.le_refl _) h_large
              _ = 6 * 𝔰.n ^ 2 := by ring
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ S.one_le_b h_exp) (sq_nonneg R)
  rw [image_eq_range, ← h_image, h_inj.encard_image]
  grw [encard_le_of_separated (inv_pos.2 hNρ) (add_pos hρ hρ).le h_sep h_ball, h_ratio]

/-- **Packing of weights.** Let `E` be a CM field with a primitive 5040-th root of unity and `S`
admissible filling data over `E` (`IsAdmissible`). Let `k p` be classes and `γ p` rational elements
with `p ↦ (k p, γ p)` injective, `w p` weights, `y` a point at the infinite places, `R ≥ 1`,
`b = S.b` and `n = 𝔰.n`. Suppose that for `p` in the support of `w` the element `γ p` is a term
over `(c, s, k p)` (`termsOver`), the point `x_p = (γ p)⁻¹ y` has at every place infimum of
`‖s x_p‖ + 1` over the Bessel subgroup (`besselLength`) at most `b ^ (6 n + 2) R`, and `w p` is at
most `x` times `S.classCutoff (k p)` at `x_p`, a cutoff for the rational unipotent elements fixing
the frame `f = (e₁, …, e_ϱ, z)` times the indicator of the reduced points. If the frame vectors
`x_p⁻¹ f_a` of any two of these points differ by an element of the real subspace `V`, then the
weights add up to at most `(b ^ (6 n ^ 2) R ^ 2) ^ dim V * x`. -/
lemma tsum_le_of_le_classCutoff_mul {c : S.Classes} {s : S.ResidueGL} {α : Type*}
    {y : NumberField.InfinitePlace E → 𝔰.G₁} {x : ℝ≥0∞} {R : ℝ}
    {k : α → S.Classes} {γ : α → S.G E} {w : α → ℝ≥0∞} (hR : 1 ≤ R)
    (h_inj : ∀ {p q : α}, k p = k q → γ p = γ q → p = q)
    (h_over : ∀ p ∈ w.support, γ p ∈ S.termsOver c s (k p))
    (h_size : ∀ p ∈ w.support, ∀ v : NumberField.InfinitePlace E,
      besselLength (((S.ratToInf (γ p))⁻¹ * y) v) ≤ S.b ^ (6 * 𝔰.n + 2) * R)
    (h_le : ∀ p ∈ w.support, w p ≤ S.classCutoff (k p) ((S.ratToInf (γ p))⁻¹ * y) * x)
    {V : Submodule ℝ
      (NumberField.InfinitePlace E → Fin (𝔰.ϱ + 1) → EuclideanSpace ℂ 𝔰.BesselIndex)}
    (hV : ∀ p ∈ w.support, ∀ q ∈ w.support,
      (fun v : NumberField.InfinitePlace E ↦ frameVector (((S.ratToInf (γ p))⁻¹ * y) v)) -
        (fun v : NumberField.InfinitePlace E ↦ frameVector (((S.ratToInf (γ q))⁻¹ * y) v)) ∈ V) :
    ∑' p : α, w p ≤ ENNReal.ofReal ((S.b ^ (6 * 𝔰.n ^ 2) * R ^ 2) ^ finrank ℝ V) * x := by
  -- Colour the terms by their frames. Terms with the same frame differ by an element of
  -- `S.classUnipotent₀`, so their weights are at most `x` times terms of a partition of unity and
  -- add up to at most `x`. The number of frames is bounded by `encard_image_frameImage_le`.
  have h_box (p : α) (hp : p ∈ w.support) (v : NumberField.InfinitePlace E) :
      ((S.ratToInf (γ p))⁻¹ * y) v ∈ frameBox (S.frameBoxRadius * R) := by
    have h_pos : 0 < S.classCutoff (k p) ((S.ratToInf (γ p))⁻¹ * y) * x :=
      (pos_iff_ne_zero.2 hp).trans_le (h_le p hp)
    exact mem_frameBox_of_classCutoff_ne_zero (left_ne_zero_of_mul h_pos.ne') (by positivity)
      (h_size p hp v)
  rw [← tsum_subtype_support]
  generalize w.support = A at *
  let frame (p : A) : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) E :=
    frameImage (γ p : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)
  refine tsum_le_of_encard_range_le
    (R := fun p q : α ↦ k p = k q ∧ (γ p)⁻¹ * γ q ∈ S.classUnipotent₀ (k p)) frame ?_
    (fun p q ↦ termsOver.eq_and_mem_classUnipotent₀ (h_over p p.2) (h_over q q.2))
    fun B hBA p hp h_rel ↦ ?_
  · -- The frames are those of the terms `γ p` with `p` in the support.
    have h_range : range frame =
        (fun g : S.G E ↦ frameImage (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)) '' (γ '' A) := by
      rw [image_image, image_eq_range]
    rw [h_range]
    exact encard_image_frameImage_le hR
      (forall_mem_image.2 fun p hp ↦ ⟨s, k p, h_over p hp⟩) (forall_mem_image.2 h_size)
      (forall_mem_image.2 h_box)
      (forall_mem_image.2 fun p hp ↦ forall_mem_image.2 fun q hq ↦ hV p hp q hq)
  · -- The terms `B` with the same frame: `q ↦ (γ q)⁻¹ * γ p` injects `B` into the unipotent group,
    -- over which the cutoffs sum to one.
    have h_class (q : B) : k q = k p := (h_rel q q.2 p hp).1
    have h_mem (q : B) : (γ q)⁻¹ * γ p ∈ S.classUnipotent (k p) := by
      obtain ⟨h_unipotent, -⟩ : (γ q)⁻¹ * γ p ∈ S.classUnipotent₀ (k q) := (h_rel q q.2 p hp).2
      rwa [← h_class q]
    let ι (q : B) : S.classUnipotent (k p) := ⟨(γ q)⁻¹ * γ p, h_mem q⟩
    have hι : ι.Injective := fun q q' h_eq ↦
      Subtype.ext (h_inj ((h_class q).trans (h_class q').symm) (by simpa [ι] using h_eq))
    let β (u : S.classUnipotent (k p)) : ℝ≥0∞ :=
      S.classCutoff (k p) (S.ratToInf u * (S.ratToInf (γ p)⁻¹ * y))
    calc
      ∑' q : B, w q ≤ ∑' q : B, β (ι q) * x := by
        gcongr with q
        simpa [β, ι, h_class q] using h_le q (hBA q.2)
      _ ≤ (∑' u : S.classUnipotent (k p), β u) * x := by
        grw [← ENNReal.tsum_comp_le_tsum_of_injective hι, ENNReal.tsum_mul_right]
      _ = x := by rw [tsum_classCutoff_eq_one, one_mul]

/-- Let `E` be a CM field with a primitive 5040-th root of unity, `S` admissible filling data over
`E` for the shape `𝔰` (`IsAdmissible`), and `c` a class in `S.Classes`. Suppose a point `y`
satisfies `InCut` at every infinite place `v`: `besselLength (y v)`, the infimum of ‖s (y v)‖ + 1
over `s` in the Bessel subgroup, is at most `S.b ^ (6 n + 2)`, where `n = 𝔰.n`. Then some `u` in
`S.classUnipotent c`, the congruence group of rational unipotent elements attached to `c`, has
`S.ratToInf u * y` in `boxedPoints`. The boxed points are those satisfying the same bound that are
reduced: the entries above the diagonal of their triangular matrices of Gram–Schmidt coefficients,
read in the rational frame, lie in a chosen residue domain. -/
lemma exists_classUnipotent_mul_mem_boxedPoints (c : S.Classes)
    {y : NumberField.InfinitePlace E → 𝔰.G₁}
    (h_cut : ∀ v : NumberField.InfinitePlace E, InCut (y v) S.b) :
    ∃ u ∈ S.classUnipotent c, S.ratToInf u * y ∈ S.boxedPoints := by
  -- The cutoffs of the translates add up to `1`, so one of them is not zero.
  obtain ⟨u, hu⟩ : ∃ u : S.classUnipotent c, S.classCutoff c (S.ratToInf u * y) ≠ 0 :=
    ENNReal.summable.tsum_ne_zero_iff.1 ((tsum_classCutoff_eq_one c y).trans_ne one_ne_zero)
  -- Left translation by the unipotent `u` keeps `besselLength`.
  obtain ⟨hu_unipotent, -⟩ : u.val ∈ S.classUnipotent c := u.2
  have h_cut_mul (v : NumberField.InfinitePlace E) : InCut ((S.ratToInf u * y) v) S.b :=
    (besselLength_besselS_mul (mem_partialUnitriangularGroup_of_mem_besselU
      (hu_unipotent.ratToInf_mem_agreeWithOneOn v))).trans_le (h_cut v)
  exact ⟨u, u.2, mem_boxedPoints_of_classCutoff_ne_zero hu h_cut_mul⟩

/-- The cutoff of a class is measurable. -/
@[fun_prop]
lemma measurable_classCutoff (c : S.Classes) : Measurable (S.classCutoff c) := by
  obtain ⟨β, hβ, hβ_meas, -⟩ := S.exists_classCutoff_eq_mul c
  rw [hβ]
  exact hβ_meas.mul (isBoxPartitionOfUnity_reducedIndicator c).measurable

end New.Filling

end BoxPartition

end GrhPort6

-- New.Spanning.Unfolding.CutoffIntegral
section GrhPort7

/-!
# The Bessel kernel and the integral of a class cutoff over the real unipotent group

This file proves that the kernel `New.Filling.besselKernel`, the tensor
`besselFn(y) ⊗ besselFn(γ⁻¹ y)^*` of Bessel functions at the infinite places, is continuous.
It bounds the amplitude `New.Filling.amplitude` by the integral of the norms
`New.Filling.amplitudeMajorant`. It then computes the integral of a class cutoff
`S.classCutoff c` over the real unipotent group as `S.unipotentCovolume`. The group is unfolded
one coordinate at a time (`New.Filling.rowCoords`). The integral is then a product of covolumes of
explicit lattices.

## Main definitions and results

* `New.Filling.enorm_amplitude_le`: the norm of the amplitude
  `∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` is at most the integral of the norm of its integrand.
* `New.Filling.lintegral_classCutoff_eq_unipotentCovolume`: let `E` contain a primitive 5040th
  root of unity and let `S` be admissible. For every class `c` and archimedean point `y`, the
  integral of the cutoff `u ↦ S.classCutoff c (u y)` over the real unipotent group 𝖴_∞, for the
  product of the Haar measures `New.Shape.besselHaar`, is the number `S.unipotentCovolume`.

Notions from other files:
* `New.Filling.besselFn`: for a tuple `i` of coordinates (`New.Filling.BesselCoord`), the product
  over the places `v` of the `i v`-th coordinate of `W side (y v)`.
* `New.Filling.M`, `New.Filling.classUnipotent`: the level M = p₀ p₁, the product of the two primes
  `S.levelPrime`; the rational points u of 𝖴 with h_c⁻¹ u h_c in the principal congruence
  subgroup K(M).
* `New.Shape.Form.besselU`, `New.Shape.Form.besselS`: the group 𝖴 of block upper unitriangular
  isometries, and the Bessel subgroup, which 𝖴 generates together with the unitary group of the
  standard form on κ.
* `New.Filling.IsAdmissible`: the standing hypotheses. The level `sourceLevel` is the preimage of
  K(M), `reduction` is onto, and size inequalities hold between b, M and ϖ, κ_v, N, the second
  moments, the number of Bessel coordinates, an index and the constant `scaledSiegelConst`.
* `New.Filling.unipotentCovolume`: an explicit positive number built from M, N, |κ|, ϱ, the
  discriminant of E and the scales of the frame at the infinite places.
-/

/-!
## Continuity of the Bessel kernel and the bound of an amplitude

First facts on the kernel `New.Filling.besselKernel`, the tensor `besselFn(y) ⊗ besselFn(γ⁻¹ y)^*`
of Bessel functions at the infinite places. The amplitude `New.Filling.amplitude`, its integral
against the cutoffs `New.Filling.classCutoff`, is bounded by the integral of the norms
`New.Filling.amplitudeMajorant` (`New.Filling.enorm_amplitude_le`).
-/

section AmplitudeBounds

open Fintype NumberField

namespace New.Filling

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰} {γ : S.G E}
  {side : FullOrCut}

/-- Each coordinate of the product of the local Bessel functions is continuous on G_∞. -/
@[fun_prop]
lemma continuous_besselFn (i : S.BesselCoord) :
    Continuous fun y : InfinitePlace E → 𝔰.G₁ ↦ S.besselFn side y i := by
  fun_prop [besselFn]

/-- The kernel `y ↦ W(y) ⊗ W(γ⁻¹ y)^*` is continuous on G_∞. -/
@[fun_prop]
lemma continuous_besselKernel : Continuous (S.besselKernel side γ) := by fun_prop [besselKernel]

/-- The norm of `W(y) ⊗ W(γ⁻¹ y)^*` is the product of the norms of the local factors. The factor at
the infinite place `v` is the Bessel function `(S.besselSystem v).besselFn side`, full or cut
according to `side`, and `S.ratToInf γ` is the image in G_∞ of the rational element `γ`. -/
lemma enorm_besselKernel (y : InfinitePlace E → 𝔰.G₁) :
    ‖S.besselKernel side γ y‖ₑ =
      (∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (y v)‖ₑ) *
        ∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (((S.ratToInf γ)⁻¹ * y) v)‖ₑ := by
  -- Square both sides: the sum over pairs of tuples of indices of the squared coordinates factors
  -- as a product over the places, for each of the two tensor factors.
  simp only [eNorm]
  norm_cast
  rw [← sq_eq_sq₀ zero_le zero_le]
  simp [EuclideanSpace.nnnorm_eq, besselKernel, besselFn, mul_pow, ← Finset.prod_pow, sum_prod_type,
    prod_sum, sum_mul_sum]

/-- The norm of the amplitude `∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy` is at most the integral of
the norm of its integrand. -/
lemma enorm_amplitude_le (c c' : S.Classes) :
    ‖S.amplitude side c c' γ‖ₑ ≤ S.amplitudeMajorant side c c' γ := by
  grw [amplitude, MeasureTheory.eNorm_integral_le_lintegral_eNorm, enorm_toReal_smul_le,
    amplitudeMajorant]

end New.Filling

end AmplitudeBounds

/-!
## Integral of a class cutoff over the real unipotent group

`New.Filling.lintegral_classCutoff_eq_unipotentCovolume` computes the covolume of the arithmetic
unipotent group `S.classUnipotent c` of a class `c` in the real unipotent group (a copy of
`New.Shape.Form.besselU` at each infinite place, with the Haar measure `New.Shape.besselHaar`): the
cutoff `S.classCutoff c`, whose translates under `S.classUnipotent c` sum to `1`, has integral
`S.unipotentCovolume`.

The group is unfolded one coordinate at a time by `New.Filling.existsUnique_mul_mem_box`. The basis
is e_a, the middle block, e*_a (`New.Shape.BesselIndex`); the coordinates of a unipotent element are
the free entries of each row e_a (positions `New.RealPlace.IsFreeEntry`) and the imaginary part of
its entry at e*_a. Each coordinate is additive once the earlier ones vanish; the integral is then a
product of covolumes of explicit lattices.
-/

section UnipotentCovolume

namespace New.Filling

open NumberField MeasureTheory Matrix Complex Finset RealPlace Sum ENNReal Function Fintype

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod in
/-- Additivity of an entry in the row of e_a, for x and u in the Bessel unipotent group of G₁. Let
the column j be e*_a or free for the row (`IsFreeEntry`: e_b or e*_b with b > a, or a column of the
middle block). If the free entries of u vanish in the rows e_b with b > a and in the row e_b with
j = e*_b, and the entries of u at (e_b, e*_b), b > a, are real, then the (e_a, j) entry of x·u is
the sum of those of u and x. -/
lemma besselU_mul_apply_eq_add {𝔰 : Shape} (x u : (𝔰.middleGram (1 : ℂ)).besselU) {a : Fin 𝔰.ϱ}
    {j : 𝔰.BesselIndex} (hj : j = eStar a ∨ IsFreeEntry (a, j))
    (h_im : ∀ b : Fin 𝔰.ϱ, a < b →
      ((u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl b) (eStar b)).im = 0)
    (h_zero : ∀ (b : Fin 𝔰.ϱ) (k : 𝔰.BesselIndex), a < b ∨ j = eStar b → IsFreeEntry (b, k) →
      (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl b) k = 0) :
    (↑(x * u) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j =
      (u : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j +
        (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j := by
  set X : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := ↑x with hX
  set U' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := ↑u with hU'
  -- It suffices that ((X − 1)(U' − 1))(e_a, j) = 0, and this holds term by term.
  suffices h_prod : ((X - 1) * (U' - 1)) (inl a) j = 0 by
    have h_ne : inl a ≠ j := by grind [IsFreeEntry]
    simpa [hX, hU', Matrix.one_apply, h_ne, sub_eq_iff_eq_add', mul_sub, sub_mul] using h_prod
  -- Outside the columns e*_d, the rows of U' that matter below are those of 1.
  have h_row (k l : 𝔰.BesselIndex) (hk : ∀ b, k = inl b → a < b ∨ j = eStar b)
      (hl : ∀ d, l ≠ eStar d) : U' k l = if k = l then 1 else 0 := by
    have h_low (hkl : BesselIndex.level l ≤ BesselIndex.level k) :
        U' k l = if k = l then 1 else 0 := mem_besselU.1 u.2 k l hkl
    rcases k with b | i | b <;> rcases l with b' | i' | b' <;>
      simp only [BesselIndex.level, elim_inl, elim_inr] at h_low <;>
      grind [IsFreeEntry]
  refine sum_eq_zero fun k _ ↦ mul_eq_zero.2 ?_
  by_cases hk : BesselIndex.level k ≤ BesselIndex.level (inl a : 𝔰.BesselIndex)
  · exact .inl (sub_eq_zero.2 (mem_besselU.1 x.2 _ k hk))
  -- Here k has higher level than e_a, and we show that U'(k, j) is the entry of 1.
  refine .inr (sub_eq_zero.2 ?_)
  have hk_row (b : Fin 𝔰.ϱ) (hb : k = inl b) : a < b ∨ j = eStar b :=
    .inl (by simpa [hb, BesselIndex.level] using hk)
  by_cases! hj_star : ∀ d, j ≠ eStar d
  · exact h_row k j hk_row hj_star
  obtain ⟨c, rfl⟩ := hj_star
  -- In the column e*_c use U' · (J U'ᴴ J) = 1.
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := (𝔰.middleGram (1 : ℂ)).splitGram
  have h_inv : U' * (J * U'ᴴ * J) = 1 := by
    rw [← U.coe_inv IsHermitianInvolution.mul_self u.1]
    exact u.1.1.mul_inv
  have h_unitary : ∑ d, U' k (inl d) * starRingEnd ℂ (U' (inl c) (eStar d)) + U' k (eStar c) =
      if k = eStar c then 1 else 0 := by
    simpa [Matrix.one_apply, J, Shape.Form.splitGram, h_row (inl c), Matrix.mul_apply] using
      congrFun₂ h_inv k (eStar c)
  have h_col (d : Fin 𝔰.ϱ) : U' k (inl d) = if k = inl d then 1 else 0 :=
    h_row k _ hk_row (by simp)
  rcases k with d | i | d
  · -- For c ≠ d one of the two entries is free, hence zero; for c = d the entry is real.
    have h_skew : starRingEnd ℂ (U' (inl c) (eStar d)) + U' (inl d) (eStar c) = 0 := by
      simpa [h_col] using h_unitary
    have had : a < d := by simpa [BesselIndex.level] using hk
    suffices U' (inl d) (eStar c) = 0 by simpa
    grind [conj_eq_iff_im, IsFreeEntry]
  · simpa [h_col] using h_unitary
  · simpa [h_col, Matrix.one_apply] using h_unitary

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. The basis matrix
`classBasis c` of the lattice of the class `c` differs from the identity only in its middle block
`M`, and the generalised index (`genIndex`, the inverse Haar modulus) of `det M` is `N ^ (-f)`.
Here `N = S.N` is the prime `π π̄` of `S` and `f` is the number of infinite places of `E`. -/
lemma exists_classBasis_eq_fromBlocks {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    {𝔰 : Shape} {S : Filling E 𝔰} (c : S.Classes) [S.IsAdmissible] :
    ∃ M : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex (𝔸f E),
      (classBasis c).val = fromBlocks 1 0 0 (fromBlocks M 0 0 1) ∧
      genIndex M.det = 1 / S.N ^ numInfPlaces E := by
  -- The witness `M` is read off from the product of the block matrices that define `classBasis c`.
  use ?_, by
    simp [Matrix.fromBlocks_multiply, classBasis, toBesselH, besselLatticeBasis]
    rfl
  -- det M is the determinant of the unitary representative of c over the conjugate of `S.piN`.
  -- Apply `genIndex` to the unitarity relation and to `piN_mul_star`, and take positive square
  -- roots.
  have h_unitary : genIndex c.out.val.val.det = 1 := by
    have h_sq : genIndex c.out.val.val.det ^ 2 = 1 := by
      simpa [← sq] using congrArg (fun A ↦ genIndex (det A)) c.out.2
    exact (pow_eq_one_iff_of_nonneg (genIndex_pos c.out.val.det).le two_ne_zero).1 h_sq
  have h_norm : genIndex (S.piN : 𝔸f E) = S.N ^ numInfPlaces E := by
    have h_sq : genIndex (S.piN * star S.piN.val : 𝔸f E) = genIndex (S.N : 𝔸f E) :=
      congrArg genIndex S.piN_mul_star
    simpa [genIndex_natCast, ← sq, (genIndex_pos S.piN).le] using h_sq
  simp [h_unitary, h_norm]

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. Let `γ` lie in
`S.classUnipotent c`, the rational unipotent elements that the representative of the class `c`
conjugates into the principal congruence subgroup of level `S.M`. Then the row of γ − 1 at e_a,
divided by `S.M`, has integral coordinates in the basis `classBasis c` of the lattice of `c`. -/
lemma classUnipotent_sub_one_div_M_row_integral {E : Type} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰} {c : S.Classes} [S.IsAdmissible]
    (γ : S.classUnipotent c) (a : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) :
    (finAdeleMatrix ((S.M : E)⁻¹ • ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1)) (inl a) ᵥ*
      (classBasis c).val) j ∈ Ô E := by
  -- Conjugation by the basis turns γ into `S.translateByClassReps c c γ`, which lies in
  -- `S.principalLevel`.
  let k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := S.translateByClassReps c c γ
  have h_conj : finAdeleMatrix ((S.M : E)⁻¹ • ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1)) *
      (classBasis c).val = (classBasis c).val * S.ideleM⁻¹ • (k - 1) := by
    simp [k, coe_translateByClassReps, Matrix.map_sub, -Nat.cast_mul, sub_mul, mul_assoc, mul_sub]
    rfl
  have h_level : S.translateByClassReps c c γ ∈ S.principalLevel := γ.2.2
  have h_int : (S.ideleM⁻¹ • (k - 1)) (inl a) j ∈ Ô E :=
    (S.principalLevel_eq_unitaryLevel.le h_level).2 _ j
  obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
  rw [← mul_apply_eq_vecMul, h_conj]
  simpa [Matrix.one_apply, h_basis, Matrix.mul_apply] using h_int

attribute [local simp] BesselIndex.level frameScaleSq

attribute [local grind] IsFreeEntry

section FreeBlock

variable {R : Type*} [CommRing R] {𝔰 : Shape} {b : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R}
  {M : Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex R}

open scoped Classical in
/-- If `b` differs from the identity only in its middle block, then its square block on the free
columns (`IsFreeEntry`) of the row e_a has the determinant of `b`. -/
lemma det_toSquareBlockProp_isFreeEntry (hb : b = fromBlocks 1 0 0 (fromBlocks M 0 0 1))
    (a : Fin 𝔰.ϱ) :
    (b.toSquareBlockProp fun j : 𝔰.BesselIndex ↦ IsFreeEntry (a, j)).det = b.det := by
  have h_rest : (b.toSquareBlockProp fun j ↦ ¬IsFreeEntry (a, j)) = 1 := by
    simp [Matrix.one_apply, toSquareBlockProp, ← ext_iff, hb]
  have h_triangular : ∀ i, ¬IsFreeEntry (a, i) → ∀ j, IsFreeEntry (a, j) → b i j = 0 := by
    simp [Matrix.one_apply, hb]
    omega
  simp [b.twoBlockTriangular_det (fun j ↦ IsFreeEntry (a, j)) h_triangular, h_rest]

open scoped Classical in
/-- If `b` differs from the identity only in its middle block, then the entries of `l ᵥ* b` in the
free columns (`IsFreeEntry`) of the row e_a depend only on the entries of `l` in these columns. -/
lemma transpose_toSquareBlockProp_mulVec (hb : b = fromBlocks 1 0 0 (fromBlocks M 0 0 1))
    (a : Fin 𝔰.ϱ) (l : 𝔰.BesselIndex → R) (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    ((b.toSquareBlockProp fun j : 𝔰.BesselIndex ↦ IsFreeEntry (a, j))ᵀ *ᵥ l ∘ Subtype.val) j =
      (l ᵥ* b) j := by
  refine sum_of_injective _ Subtype.val_injective _ _ ?_ fun k ↦ mul_comm _ (l k)
  revert j
  simp [Matrix.one_apply, hb]
  lia

end FreeBlock

section Coordinates

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- The embedding of `S.classUnipotent c` into the real unipotent group 𝖴_∞, the product over the
infinite places of the Bessel unipotent group of G₁. -/
noncomputable def classUnipotentToInf (c : S.Classes) :
    S.classUnipotent c →* InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU :=
  .mk' (fun γ v ↦ ⟨S.ratToInf γ v, γ.2.1.ratToInf_mem_agreeWithOneOn v⟩) (by aesop)

lemma coe_classUnipotentToInf_apply {c : S.Classes} (γ : S.classUnipotent c) (v : InfinitePlace E) :
    (classUnipotentToInf c γ v : 𝔰.G₁) = S.ratToInf γ v := rfl

lemma classUnipotentToInf_injective (c : S.Classes) : Injective (classUnipotentToInf c) := by
  intro _
  simp [funext_iff, coe_classUnipotentToInf_apply, ← SetLike.coe_eq_coe, GeneralLinearGroup.ext_iff,
    (RingHom.injective _).eq_iff]

/-- The free entries (`IsFreeEntry`) of the row e_a of a point `u` of the real unipotent group
𝖴_∞, at all infinite places. -/
def freeRowCoords (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) (a : Fin 𝔰.ϱ)
    (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) (v : InfinitePlace E) : ℂ :=
  (u v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) j

/-- The imaginary parts of the entry at (e_a, e*_a) of a point `u` of the real unipotent group
𝖴_∞, at all infinite places. -/
def imRowCoords (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) (a : Fin 𝔰.ϱ)
    (v : InfinitePlace E) : ℝ :=
  ((u v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a)).im

/-- The coordinates of a point `u` of the real unipotent group 𝖴_∞, grouped by rows: for each row
e_a, its free entries (`freeRowCoords`) and the imaginary parts of its entry at e*_a
(`imRowCoords`), at all infinite places. -/
def rowCoords (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :
    (∀ a : Fin 𝔰.ϱ, {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ) ×
      (Fin 𝔰.ϱ → InfinitePlace E → ℝ) :=
  (freeRowCoords u, imRowCoords u)

open scoped Classical in
/-- The map `rowCoords` sends a point of the real unipotent group 𝖴_∞ to the free entries of its
rows e_a and the imaginary parts (real numbers) of its entries at (e_a, e*_a), at all infinite
places of `E`. It carries the product over the infinite places of the Haar measure `besselHaar` to
Lebesgue measure on these coordinates. -/
lemma measurePreserving_rowCoords :
    MeasurePreserving (rowCoords (E := E) (𝔰 := 𝔰)) (.pi fun _ ↦ 𝔰.besselHaar)
      (volume.prod volume) := by
  -- Use `measurePreserving_freeEntries_besselHaar` at each place, then regroup the coordinates by
  -- rows instead of places.
  exact ((((measurePreserving_sigma
    (.symm (.subtypeProdEquivSigmaSubtype fun a j ↦ IsFreeEntry (𝔰 := 𝔰) (a, j)))).comp
      measurePreserving_flip).prod measurePreserving_flip).comp
        (measurePreserving_arrowProdEquivProdArrow ..)).comp
    (measurePreserving_pi _ _ fun _ : InfinitePlace E ↦ measurePreserving_freeEntries_besselHaar)

/-- Unfolding. Let `E` contain a primitive 5040th root of unity and let `S` be admissible. The
cutoff `S.classCutoff c` is a measurable function G_∞ → [0, ∞], on tuples `y` of points of `G₁` at
the infinite places, whose left translates under the congruence group `S.classUnipotent c` of
rational unipotent elements add up to `1`. Let `B` be a measurable subset of the real unipotent
group 𝖴_∞ that meets each coset `u Γ` of the image `Γ` of `S.classUnipotent c` under
`classUnipotentToInf c` in exactly one point. Then the integral over 𝖴_∞ of
`u ↦ S.classCutoff c (u y)` is the measure of `B`, both for the product of the Haar measures
`𝔰.besselHaar`. -/
lemma lintegral_classCutoff_eq_measure [HasPrimitiveRoot5040 E] [S.IsAdmissible] (c : S.Classes)
    (y : InfinitePlace E → 𝔰.G₁)
    {B : Set (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU)} (hB_meas : MeasurableSet B)
    (hB_unique : ∀ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
      ∃! γ : (classUnipotentToInf c).range, u * γ ∈ B) :
    ∫⁻ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
        S.classCutoff c (fun v : InfinitePlace E ↦ u v * y v) ∂(.pi fun _ ↦ 𝔰.besselHaar) =
      Measure.pi (fun _ ↦ 𝔰.besselHaar) B := by
  let Γ : Subgroup (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :=
    (classUnipotentToInf c).range
  -- The inverse of `B` is a fundamental domain for the left translations by `Γ`.
  have h_fund : IsFundamentalDomain Γ {u | u⁻¹ ∈ B} (.pi fun _ ↦ 𝔰.besselHaar) :=
    .mk' (hB_meas.preimage measurable_inv).nullMeasurableSet fun u ↦
      ((Equiv.inv Γ).existsUnique_congr fun γ ↦ by simp [Subgroup.smul_def]).1 (hB_unique u⁻¹)
  have h_sum (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :
      ∑' γ : Γ, S.classCutoff c (fun v ↦ (γ • u) v * y v) = 1 := by
    rw [← ((classUnipotentToInf c).ofInjective (classUnipotentToInf_injective c)).tsum_eq,
      ← tsum_classCutoff_eq_one c fun v ↦ u v * y v]
    exact tsum_congr fun γ ↦ congrArg (S.classCutoff c) (funext fun v ↦ mul_assoc ..)
  have : Countable Γ := (classUnipotentToInf c).rangeRestrict_surjective.countable
  have : MeasurableConstSMul Γ (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) :=
    ⟨fun γ ↦ measurable_const_mul γ.val⟩
  have : SMulInvariantMeasure Γ (InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU)
      (.pi fun _ ↦ 𝔰.besselHaar) :=
    ⟨fun γ s _ ↦ measure_preimage_mul _ γ.val s⟩
  -- The translates of the cutoff add up to 1, and the measure is inversion invariant.
  rw [h_fund.lintegral_eq_tsum'', ← lintegral_tsum (by fun_prop), lintegral_congr h_sum]
  simp [Set.univ_inter]
  exact Measure.measure_preimage_inv _ B

/-- Let `γ ∈ S.classUnipotent c`. If, at an infinite place `v`, right multiplication by `γ` adds the
(e_a, e*_a) entry of `γ` to that of every unipotent `x`, then the (e_a, e*_a) entry of `γ` divided
by the level `S.M` is skew: the complex conjugation `star` of the CM field `E` changes its sign. -/
lemma star_inv_mul_apply_eStar_eq_neg {c : S.Classes} (γ : S.classUnipotent c) (v : InfinitePlace E)
    (a : Fin 𝔰.ϱ)
    (h_add : ∀ x : (𝔰.middleGram (1 : ℂ)).besselU,
      (↑(x * classUnipotentToInf c γ v) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
        (classUnipotentToInf c γ v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) +
          (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a)) :
    star ((S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)) =
      -((S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)) := by
  -- Take x = γ⁻¹ = J γᴴ J.
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := (𝔰.middleGram (1 : ℂ)).splitGram
  let Y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ := classUnipotentToInf c γ v
  have h_inv : (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
      Y (inl a) (eStar a) + (J * Yᴴ * J) (inl a) (eStar a) := by
    rw [← U.coe_inv IsHermitianInvolution.mul_self]
    simpa using h_add (classUnipotentToInf c γ v)⁻¹
  apply (Φ v).injective
  simpa [Matrix.mul_apply, J, Y, coe_classUnipotentToInf_apply, basisScale, Complex.ext_iff,
    self_eq_neg, ← two_mul, Nat.Prime.ne_zero, -ofReal_div] using h_inv

/-- For admissible `S` and `γ ∈ S.classUnipotent c`, the (e_a, e*_a) entry of `γ` is the level
`S.M` times an algebraic integer. -/
lemma isIntegral_inv_mul_apply_eStar [HasPrimitiveRoot5040 E] [S.IsAdmissible] {c : S.Classes}
    (γ : S.classUnipotent c) (a : Fin 𝔰.ϱ) :
    IsIntegral ℤ
      ((S.M : E)⁻¹ * (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) (inl a) (eStar a)) := by
  obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
  -- `using!` identifies the entry of `finAdeleMatrix` with the image under `algebraMap`.
  exact algebraMap_mem_Ô.1
    (by simpa [vecMul_fromBlocks, h_basis] using! classUnipotent_sub_one_div_M_row_integral γ a
          (eStar a))

open scoped Classical in
/-- The volume of the fundamental domain for the free entries (`IsFreeEntry`) of the row e_a, of
which there are 2(ϱ − 1 − a) + k + 1, is `(∏ v, S.M ^ 2 / S.frameScaleSq v a) / volÔ E` to that
power. Here `S.basisScale v j` is the scale of the basis vector `j` at the place `v`,
`S.frameScaleSq v a` is the square of the scale of e_a, `S.M` is the level, and `volÔ E` is
2^r₂/√|disc E|, with r₂ the number of complex places. -/
lemma prod_norm_basisScale_sq_div_eq (S : Filling E 𝔰) (a : Fin 𝔰.ϱ) :
    (∏ v : InfinitePlace E, ‖∏ j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)},
        (S.M : ℂ) / S.basisScale v (inl a) * S.basisScale v j‖ ^ 2) /
        (1 / (S.N : ℝ) ^ numInfPlaces E) /
        volÔ E ^ Fintype.card {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} =
      ((∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
        (a.rev + (𝔰.k + 1) + a.rev : ℕ) := by
  -- `↓` splits the product and the count over the three blocks before they are simplified.
  simp [div_pow, prod_pow, tsub_add_eq_tsub_tsub_swap, Finset.prod_mul_distrib,
    Fintype.card_subtype, card_filter, basisScale, ↓prod_sum_type,
    ← prod_subtype _ mem_filter_univ, ↓sum_sum_type, prod_filter, filter_lt_eq_Ioi, mul_pow,
    pow_right_comm _ _ 2, prod_ite]
  field [prod_eq_zero_iff, Nat.Prime.ne_zero]

/-- The number `S.unipotentCovolume` is the product, over the rows e_a, of the covolumes of the
lattice of free entries and of the lattice of imaginary parts at e*_a. -/
lemma unipotentCovolume_eq_prod (S : Filling E 𝔰) :
    S.unipotentCovolume =
      (∏ a : Fin 𝔰.ϱ, ((∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
          (a.rev + (𝔰.k + 1) + a.rev : ℕ)) *
        ∏ a : Fin 𝔰.ϱ, ((∏ v : InfinitePlace E, |S.M / S.frameScaleSq v a|) *
          √√|NumberField.discr E|) := by
  have h_exponent (k : ℕ) (a : Fin 𝔰.ϱ) :
      k + 2 * (𝔰.ϱ - a) = a.rev + (k + 1) + a.rev + 1 := by grind
  rw [unipotentCovolume, ← sum_range_reflect, sum_range, frameScaleProd, prod_comm,
    Fin.prod_univ_castSucc]
  simp [div_pow, pow_mul', prod_pow, tsub_add_eq_tsub_tsub_swap, Finset.prod_mul_distrib,
    Finset.sum_add_distrib, mul_pow, abs_div, pow_right_comm _ _ 2,
    pow_succ _ (_ + _), prod_pow_eq_pow_sum, h_exponent]
  field [prod_eq_zero_iff, Nat.Prime.ne_zero]

lemma inl_ne_coe_isFreeEntry (a : Fin 𝔰.ϱ) (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    inl a ≠ j.val := by grind

lemma coe_isFreeEntry_ne_eStar (a : Fin 𝔰.ϱ) (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    j.val ≠ eStar a := by grind

omit [CMType E] in
lemma rowCoords_one : rowCoords (1 : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) = 0 := by
  simp [rowCoords, freeRowCoords, imRowCoords, Prod.ext_iff, funext_iff, inl_ne_coe_isFreeEntry]

omit [CMType E] in
lemma rowCoords_injective : Injective (rowCoords (E := E) (𝔰 := 𝔰)) := by
  intro u u' h_eq
  obtain ⟨h_free, h_im⟩ := Prod.ext_iff.1 h_eq
  exact funext fun v ↦ injective_freeEntries_besselU (Prod.ext
    (funext fun ⟨(a, j), hj⟩ ↦ congrFun₂ (congrFun h_free a) ⟨j, hj⟩ v)
    (funext fun a ↦ congrFun₂ h_im a v))

omit [CMType E] in
/-- If the free entries (`freeRowCoords`) and the imaginary parts of the (e_d, e*_d) entry
(`imRowCoords`) of `u` vanish in every row e_d with d > a, then the free entries of `x * u` in the
row e_a are the sum of those of `u` and of `x`. -/
lemma rowCoords_mul_fst (x : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU)
    {u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU} {a : Fin 𝔰.ϱ}
    (h_free : ∀ d : Fin 𝔰.ϱ, a < d → freeRowCoords u d = 0)
    (h_im : ∀ d : Fin 𝔰.ϱ, a < d → imRowCoords u d = 0) :
    freeRowCoords (x * u) a = freeRowCoords u a + freeRowCoords x a := by
  funext j v
  refine besselU_mul_apply_eq_add (x v) (u v) (.inr j.2) (fun d hd ↦ congrFun (h_im d hd) v)
    fun d k hd hk ↦ congrFun₂ (h_free d ?_) ⟨k, hk⟩ v
  -- If the free column `j` is e*_d, then d > a.
  grind

omit [CMType E] in
/-- If the free entries of `u` vanish in the rows e_d with d ≥ a and the imaginary parts at
(e_d, e*_d) vanish for d > a, then at each place right multiplication by `u` adds the (e_a, e*_a)
entry of `u` to that of `x`. -/
lemma mul_apply_eStar_of_rowCoords {u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU}
    {a : Fin 𝔰.ϱ} (h_free : ∀ d : Fin 𝔰.ϱ, a ≤ d → freeRowCoords u d = 0)
    (h_im : ∀ d : Fin 𝔰.ϱ, a < d → imRowCoords u d = 0) (v : InfinitePlace E)
    (x : (𝔰.middleGram (1 : ℂ)).besselU) :
    (↑(x * u v) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
      (u v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) +
        (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) := by
  refine besselU_mul_apply_eq_add x (u v) (.inl rfl) (fun d hd ↦ congrFun (h_im d hd) v)
    fun d k hd hk ↦ congrFun₂ (h_free d ?_) ⟨k, hk⟩ v
  simpa [le_iff_lt_or_eq] using hd

section Lattices

/-! In this section `c` is a class and e_a is a row; `S` is admissible unless this is omitted. -/

open scoped Classical

variable [HasPrimitiveRoot5040 E] [S.IsAdmissible]

/-- The transpose of the square block of the lattice basis `classBasis c` on the free columns
(`IsFreeEntry`) of the row e_a, as an invertible matrix. -/
noncomputable def freeBlock (c : S.Classes) (a : Fin 𝔰.ϱ) :
    GL {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} (𝔸f E) :=
  .mk'' ((classBasis c).val.toSquareBlockProp fun j ↦ IsFreeEntry (a, j))ᵀ <| by
    obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
    simp [det_toSquareBlockProp_isFreeEntry h_basis]

lemma freeBlock_mulVec (c : S.Classes) (a : Fin 𝔰.ϱ) (l : 𝔰.BesselIndex → 𝔸f E)
    (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
    ((freeBlock c a).val *ᵥ l ∘ Subtype.val) j = (l ᵥ* (classBasis c).val) j := by
  obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
  exact transpose_toSquareBlockProp_mulVec h_basis a l j

lemma genIndex_det_freeBlock (c : S.Classes) (a : Fin 𝔰.ϱ) :
    genIndex (freeBlock c a).val.det = 1 / S.N ^ numInfPlaces E := by
  obtain ⟨M, h_basis, h_index⟩ := exists_classBasis_eq_fromBlocks c
  rw [← h_index, freeBlock, GeneralLinearGroup.val_mk'', det_transpose,
    det_toSquareBlockProp_isFreeEntry h_basis, h_basis]
  simp

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
variable (S) in
/-- For each `a`, the scales `S.M / S.basisScale v (inl a) * S.basisScale v j` are nonzero for all
infinite places `v` and all `j` with `IsFreeEntry (a, j)`. Here `inl a` indexes the basis vector
e_a. So this family of scales is a unit. -/
lemma isUnit_basisScale_ratio (a : Fin 𝔰.ϱ) :
    IsUnit fun (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) (v : InfinitePlace E) ↦
      (S.M : ℂ) / S.basisScale v (inl a) * S.basisScale v j := by
  simp [Nat.Prime.ne_zero, Pi.isUnit_iff]

/-- The lattice of free entries of the row e_a for the class `c`: the vectors with entries
`S.M / S.basisScale v e_a * S.basisScale v j * Φ v (x j)`, for the rational vectors `x` on the free
columns `j` such that `freeBlock c a *ᵥ x` is integral. Here `S.basisScale v j` is the scale of the
basis vector `j` at the infinite place `v`, and `Φ v` is the chosen complex embedding at `v`. -/
noncomputable def freeLattice (c : S.Classes) (a : Fin 𝔰.ϱ) :
    AddSubmonoid ({j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ) :=
  (Variety.classLattice (freeBlock c a)⁻¹ ⊥
    (ContinuousLinearEquiv.smulLeft (isUnit_basisScale_ratio S a).unit)).toAddSubmonoid

/-- Let `S` be a filling of shape `𝔰` over the CM field `E` containing a primitive 5040th root of
unity, with `S` admissible. For `c` in `S.Classes`, the lattice `freeLattice c a` of free entries of
the row e_a has a measurable strict fundamental domain. Its volume is `((∏ v, S.M ^
2 / S.frameScaleSq v a) / volÔ E) ^ (a.rev + (𝔰.k + 1) + a.rev)`, the exponent being the number of
free columns. -/
lemma exists_fundamental_domain_freeLattice (c : S.Classes) (a : Fin 𝔰.ϱ) :
    ∃ F : Set ({j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ),
      MeasurableSet F ∧
      volume.real F = ((∏ v : InfinitePlace E, (S.M : ℝ) ^ 2 / S.frameScaleSq v a) / volÔ E) ^
        (a.rev + (𝔰.k + 1) + a.rev : ℕ) ∧
      ∀ x : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ,
        ∃! l : freeLattice c a, l.val + x ∈ F := by
  obtain ⟨F, hF_meas, hF_vol, hF_fund⟩ :=
    exists_fundamental_domain_classLattice _ (isUnit_basisScale_ratio S a) (freeBlock c a)
  exact ⟨F, hF_meas, by rw [hF_vol, genIndex_det_freeBlock, prod_norm_basisScale_sq_div_eq],
    hF_fund⟩

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. The free entries
(`IsFreeEntry`) of the row e_a of the real image of any `γ ∈ S.classUnipotent c` lie in
`freeLattice c a`, the lattice of rescaled rational vectors `x` on the free columns with
`freeBlock c a *ᵥ x` integral. -/
lemma rowCoords_fst_mem_freeLattice (c : S.Classes) (a : Fin 𝔰.ϱ) (γ : S.classUnipotent c) :
    freeRowCoords (classUnipotentToInf c γ) a ∈ freeLattice c a := by
  let row : 𝔰.BesselIndex → 𝔸f E :=
    finAdeleMatrix ((S.M : E)⁻¹ • ((γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1)) (inl a)
  have h_int (j : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)}) :
      ((freeBlock c a).val *ᵥ row ∘ Subtype.val) j ∈ Ô E := by
    simpa only [freeBlock_mulVec] using classUnipotent_sub_one_div_M_row_integral γ a j
  refine ⟨_, torsionClass_eq_zero.2 h_int, ?_⟩
  have hM : (S.M : ℂ) ≠ 0 := by simp [Nat.Prime.ne_zero]
  simp [funext_iff, mul_assoc, freeRowCoords, coe_classUnipotentToInf_apply,
    inl_ne_coe_isFreeEntry, field, -Nat.cast_mul]

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. Fix a class `c` and
a row e_a; its free columns (`IsFreeEntry`) are e_b and e*_b with b > a and the middle block. Let
`l` lie in `freeLattice c a`: its entries are the rescaled complex embeddings of a rational vector
`x` on the free columns with `freeBlock c a *ᵥ x` integral, `freeBlock c a` being the transposed
block of the lattice basis of `c` on these columns. Then `l` is the vector of free entries in the
row e_a of the real image of some `γ ∈ S.classUnipotent c`, for which all coordinates `rowCoords`
vanish in the rows e_d with d > a. -/
lemma exists_rowCoords_fst_eq (c : S.Classes) (a : Fin 𝔰.ϱ)
    {l : {j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ}
    (hl : l ∈ freeLattice c a) :
    ∃ γ : S.classUnipotent c,
      freeRowCoords (classUnipotentToInf c γ) a = l ∧
      (∀ d : Fin 𝔰.ϱ, a < d → freeRowCoords (classUnipotentToInf c γ) d = 0) ∧
      ∀ d : Fin 𝔰.ϱ, a < d → imRowCoords (classUnipotentToInf c γ) d = 0 := by
  obtain ⟨x, hx, hxl⟩ := hl
  obtain ⟨M, h_basis, -⟩ := exists_classBasis_eq_fromBlocks c
  rw [← extend_comp Subtype.val_injective x 0] at hx hxl
  -- `x`, extended by zero off the free positions, has integral coordinates in the lattice basis.
  have hx_int : algebraMap E (𝔸f E) ∘ extend Subtype.val x 0 ᵥ* (classBasis c).val ∈
      intVectors (Ô E) 𝔰.BesselIndex := by
    intro j
    by_cases hj : IsFreeEntry (a, j)
    · rw [← freeBlock_mulVec c a _ ⟨j, hj⟩]
      exact torsionClass_eq_zero.1 hx _
    · revert j
      simp +contextual [vecMul_fromBlocks, h_basis]
  -- In the rows e_d, γ differs from 1 only in the row e_a and the column e*_a.
  obtain ⟨γ, hγ⟩ :=
    exists_eichler_classUnipotent c a (fun _ hj ↦ extend_val_apply' (g := x) hj) hx_int 0
  refine ⟨γ, ?_, fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · simp [funext_iff, mul_assoc, ← hxl, freeRowCoords, coe_classUnipotentToInf_apply, basisScale,
      field, inl_ne_coe_isFreeEntry, coe_isFreeEntry_ne_eStar, hγ]
  · have h_col (j : {j : 𝔰.BesselIndex // IsFreeEntry (d, j)}) : j.val ≠ eStar a := by grind
    simp [funext_iff, freeRowCoords, coe_classUnipotentToInf_apply, inl_ne_coe_isFreeEntry, hγ,
      h_col, hd.ne']
  · simp [funext_iff, imRowCoords, coe_classUnipotentToInf_apply, hγ, hd.ne']

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. Suppose that at the
place `v`, right multiplication by the image `classUnipotentToInf c γ v` of `γ ∈ S.classUnipotent c`
adds its (e_a, e*_a) entry to that of every `x` in `besselU`. Then the imaginary parts of this entry
of `classUnipotentToInf c γ` at all places form a vector `(S.M / S.frameScaleSq w a * Im Φ_w(s))_w`
for an integer `s` of `E` with `star s = -s` (`imSkewLattice`). -/
lemma rowCoords_snd_mem_imSkewLattice (c : S.Classes) (a : Fin 𝔰.ϱ) (γ : S.classUnipotent c)
    (v : InfinitePlace E)
    (h_add : ∀ x : (𝔰.middleGram (1 : ℂ)).besselU,
      (↑(x * classUnipotentToInf c γ v) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) =
        (classUnipotentToInf c γ v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a) +
          (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (inl a) (eStar a)) :
    imRowCoords (classUnipotentToInf c γ) a ∈
      imSkewLattice fun w : InfinitePlace E ↦ S.M / S.frameScaleSq w a := by
  -- The entry of γ at (e_a, e*_a) is `S.M` times s, with s integral and skew.
  refine ⟨IsIntegralClosure.mk' (𝓞 E) _ (isIntegral_inv_mul_apply_eStar γ a), RingOfIntegers.ext ?_,
    ?_⟩
  · simpa using star_inv_mul_apply_eStar_eq_neg γ v a h_add
  · have hM : (S.M : ℝ) ≠ 0 := by simp [Nat.Prime.ne_zero]
    simp [pow_mul', funext_iff, imRowCoords, coe_classUnipotentToInf_apply, basisScale, field,
      -Nat.cast_mul, -ofReal_div]

omit [S.IsAdmissible] in
/-- Let `E` contain a primitive 5040th root of unity. Fix a class `c` and a row e_a. Let `l` be a
vector `(S.M / S.frameScaleSq v a * Im Φ_v(s))_v` for an integer `s` of `E` with `star s = -s`
(`imSkewLattice`). Then `l` is the vector of imaginary parts at (e_a, e*_a) of the real image of
some `γ ∈ S.classUnipotent c` whose other coordinates `rowCoords` vanish. -/
lemma exists_rowCoords_snd_eq (c : S.Classes) (a : Fin 𝔰.ϱ) {l : InfinitePlace E → ℝ}
    (hl : l ∈ imSkewLattice fun v : InfinitePlace E ↦ S.M / S.frameScaleSq v a) :
    ∃ γ : S.classUnipotent c,
      imRowCoords (classUnipotentToInf c γ) a = l ∧
      freeRowCoords (classUnipotentToInf c γ) = 0 ∧
      ∀ d : Fin 𝔰.ϱ, d ≠ a → imRowCoords (classUnipotentToInf c γ) d = 0 := by
  obtain ⟨s, hs, hsl⟩ := hl
  obtain ⟨γ, hγ⟩ := exists_eichler_classUnipotent c a (l := 0) (by simp) (by simp) ⟨s, hs⟩
  refine ⟨γ, ?_, ?_, fun d hd ↦ ?_⟩
  · simp [pow_mul', funext_iff, mul_assoc, ← hsl, imRowCoords, coe_classUnipotentToInf_apply,
      basisScale, field, hγ, -ofReal_div]
  · funext d j v
    by_cases hd : d = a
    · subst hd
      simp [freeRowCoords, coe_classUnipotentToInf_apply, inl_ne_coe_isFreeEntry,
        coe_isFreeEntry_ne_eStar, hγ]
    · simp [freeRowCoords, coe_classUnipotentToInf_apply, inl_ne_coe_isFreeEntry, hγ, hd]
  · simp [funext_iff, imRowCoords, coe_classUnipotentToInf_apply, hγ, hd]

end Lattices

open scoped Classical in
/-- Let `S` be admissible and `c` a class, with finite adelic representative h_c. The group
`S.classUnipotent c` consists of the rational unipotent `γ` with h_c⁻¹ γ h_c in the principal
congruence subgroup of level `S.M`; let `Γ` be its image in the real unipotent group 𝖴_∞. In the
basis e₁, …, e_ϱ, middle block, e*₁, …, e*_ϱ, the map `rowCoords` sends a point of 𝖴_∞ to the free
entries of each row e_a and the imaginary parts of the entries at (e_a, e*_a), at all infinite
places. There are measurable sets `F a` and `F' a` such that each coset `u Γ` has exactly one point
with coordinates in the box over them. The product of the volumes of all `F a` and `F' a` is the
explicit number `S.unipotentCovolume`, which does not depend on `c`. -/
lemma exists_box_existsUnique_rowCoords_mem [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (c : S.Classes) :
    ∃ (F : ∀ a : Fin 𝔰.ϱ, Set ({j : 𝔰.BesselIndex // IsFreeEntry (a, j)} → InfinitePlace E → ℂ))
      (F' : Fin 𝔰.ϱ → Set (InfinitePlace E → ℝ)),
      (∀ a : Fin 𝔰.ϱ, MeasurableSet (F a)) ∧
      (∀ a : Fin 𝔰.ϱ, MeasurableSet (F' a)) ∧
      (∏ a : Fin 𝔰.ϱ, volume.real (F a)) * ∏ a : Fin 𝔰.ϱ, volume.real (F' a) = S.unipotentCovolume ∧
      ∀ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
        ∃! γ : (classUnipotentToInf c).range,
          rowCoords (u * γ.val) ∈ Set.univ.pi F ×ˢ Set.univ.pi F' := by
  -- The group translates the coordinates by explicit lattices, in a triangular way. So
  -- `existsUnique_mul_mem_box` applies to fundamental domains of these lattices.
  choose F hF_meas hF_vol hF_fund using exists_fundamental_domain_freeLattice c
  choose F' hF'_meas hF'_vol hF'_fund using fun a : Fin 𝔰.ϱ ↦
    exists_fundamental_domain_im_skew (fun v ↦ S.M / S.frameScaleSq v a)
      (by simp [Nat.Prime.ne_zero])
  refine ⟨F, F', hF_meas, hF'_meas, ?_, fun u ↦ ?_⟩
  · simp only [hF_vol, hF'_vol, unipotentCovolume_eq_prod]
  -- The coordinates as one family: `inl a` for the free entries of the row e_a, `inr a` for the
  -- imaginary parts. The type names the additive group in which each coordinate lies.
  let coord (u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU) : ∀ i : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ,
      (Sum.elim (fun a ↦ .of ({j // IsFreeEntry (a, j)} → InfinitePlace E → ℂ))
        (fun _ ↦ .of (InfinitePlace E → ℝ)) i : AddGrpCat) :=
    Sum.rec (freeRowCoords u) (imRowCoords u)
  have h_coord_inj : coord.Injective := fun _ _ h ↦
    rowCoords_injective (Prod.ext (funext (congrFun h <| inl ·)) (funext (congrFun h <| inr ·)))
  have h_coord_one_inl (d : Fin 𝔰.ϱ) : coord 1 (inl d) = 0 :=
    congrFun (congrArg Prod.fst rowCoords_one) d
  have h_coord_one_inr (d : Fin 𝔰.ϱ) : coord 1 (inr d) = 0 :=
    congrFun (congrArg Prod.snd rowCoords_one) d
  -- The last rows come first; in one row the free entries come before the imaginary part.
  let deg : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → ℕ := Sum.elim (fun a ↦ 2 * a.rev) fun a ↦ 2 * a.rev + 1
  -- What the vanishing of the coordinates of lower degree means, row by row.
  have h_low_inl {x : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU} {a : Fin 𝔰.ϱ}
      (h_low : ∀ i, deg i < deg (inl a) → coord x i = coord 1 i) :
      (∀ d, a < d → freeRowCoords x d = 0) ∧ ∀ d, a < d → imRowCoords x d = 0 :=
    ⟨fun d hd ↦ (h_low (inl d) (by grind)).trans (h_coord_one_inl d),
      fun d hd ↦ (h_low (inr d) (by grind)).trans (h_coord_one_inr d)⟩
  have h_low_inr {x : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU} {a : Fin 𝔰.ϱ}
      (h_low : ∀ i, deg i < deg (inr a) → coord x i = coord 1 i) :
      (∀ d, a ≤ d → freeRowCoords x d = 0) ∧ ∀ d, a < d → imRowCoords x d = 0 :=
    ⟨fun d hd ↦ (h_low (inl d) (by grind)).trans (h_coord_one_inl d),
      fun d hd ↦ (h_low (inr d) (by grind)).trans (h_coord_one_inr d)⟩
  refine (existsUnique_congr fun _ ↦ Sum.forall).1
    (existsUnique_mul_mem_box deg coord h_coord_inj (classUnipotentToInf c).range
      (Sum.rec (freeLattice c)
        fun a ↦ (imSkewLattice fun v ↦ S.M / S.frameScaleSq v a).toAddSubmonoid)
      (Sum.rec F F') (Sum.rec hF_fund hF'_fund) ?attained ?in_lattice ?translates u)
  case translates =>
    rintro γ (a | a) h_low x
    · obtain ⟨h_free, h_im⟩ := h_low_inl h_low
      exact rowCoords_mul_fst x h_free h_im
    · obtain ⟨h_free, h_im⟩ := h_low_inr h_low
      exact funext fun v ↦ congrArg im (mul_apply_eStar_of_rowCoords h_free h_im v (x v))
  case in_lattice =>
    rintro ⟨_, γ, rfl⟩ (a | a) h_low
    · exact rowCoords_fst_mem_freeLattice c a γ
    · obtain ⟨h_free, h_im⟩ := h_low_inr h_low
      exact rowCoords_snd_mem_imSkewLattice c a γ Classical.ofNonempty
        (mul_apply_eStar_of_rowCoords h_free h_im _)
  case attained =>
    rintro (a | a) l hl
    · obtain ⟨γ, hγ, h_free, h_im⟩ := exists_rowCoords_fst_eq c a hl
      refine ⟨⟨_, γ, rfl⟩, hγ, ?_⟩
      rintro (d | d) h_ne h_deg
      · exact (h_free d (by grind)).trans (h_coord_one_inl d).symm
      · exact (h_im d (by grind)).trans (h_coord_one_inr d).symm
    · obtain ⟨γ, hγ, h_free, h_im⟩ := exists_rowCoords_snd_eq c a hl
      refine ⟨⟨_, γ, rfl⟩, hγ, ?_⟩
      rintro (d | d) h_ne -
      · exact (congrFun h_free d).trans (h_coord_one_inl d).symm
      · exact (h_im d fun hd ↦ h_ne (congrArg inr hd)).trans (h_coord_one_inr d).symm

end Coordinates

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. For every class `c`
and archimedean point `y`, the integral of the cutoff `u ↦ S.classCutoff c (u y)` over the real
unipotent group 𝖴_∞, for the product of the Haar measures `New.Shape.besselHaar`, is the number
`S.unipotentCovolume`, which depends neither on `c` nor on `y`.

A case of the covolume computation for Heisenberg radicals, with a fixed product Haar measure in
place of Tate's self-dual measures. -/
lemma lintegral_classCutoff_eq_unipotentCovolume {E : Type} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E] {𝔰 : Shape} (S : Filling E 𝔰) (c : S.Classes) [S.IsAdmissible]
    (y : InfinitePlace E → 𝔰.G₁) :
    ∫⁻ u : InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU,
        S.classCutoff c (fun v : InfinitePlace E ↦ u v * y v) ∂(.pi fun _ ↦ 𝔰.besselHaar) =
      .ofReal S.unipotentCovolume := by
  classical
  -- The integral is the measure of a box that meets each coset of `S.classUnipotent c` once.
  obtain ⟨F, F', hF_meas, hF'_meas, h_vol, h_unique⟩ := exists_box_existsUnique_rowCoords_mem c
  have h_box : MeasurableSet (Set.univ.pi F ×ˢ Set.univ.pi F') :=
    (MeasurableSet.univ_pi hF_meas).prod (.univ_pi hF'_meas)
  have h_real : ((∏ a, volume (F a)) * ∏ a, volume (F' a)).toReal = S.unipotentCovolume := by
    simp [← h_vol, measureReal_def]
  rw [lintegral_classCutoff_eq_measure c y (measurePreserving_rowCoords.measurable h_box) h_unique,
    measurePreserving_rowCoords.measure_preimage h_box.nullMeasurableSet, Measure.prod_prod,
    volume_pi_pi, volume_pi_pi, ← h_real, ofReal_toReal]
  -- An infinite measure would have real value 0, but `S.unipotentCovolume` is positive.
  exact fun h_top ↦ S.unipotentCovolume_pos.ne (by simpa [h_top] using h_real)

end New.Filling

end UnipotentCovolume

end GrhPort7
