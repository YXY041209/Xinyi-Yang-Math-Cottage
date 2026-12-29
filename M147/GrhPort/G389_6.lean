module

public import Lib.GLn.SchurModule.SchurNorm
public import GrhPort.G213_6
public import Lib.General.LinearAlgebra.MatrixNormBounds
public import GrhPort.G372_8
public import GrhPort.G364_8
public import GrhPort.G351_7
public import GrhPort.G222_8
public import GrhPort.G339_9
public import Lib.GLn.SchurModule.GramMatrix

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.GLn.Dual
section GrhPort0

/-!
# Duality of integral GL(n) representations, mixed weights and the Cartan product

The integral representations of `∏_τ GL(n_τ)` act on lattices with bases of products of minors, and
a weight `κ` counts the columns of each height. For the reversed weight `κ'_τ(h) = κ_τ(|n_τ| - h)`,
the representation of weight `κ` composed with `g ↦ g⁻¹ᵀ` is that of weight `κ'` twisted by a power
of the determinant, through a unimodular, isometric, equivariant integer matrix. With this matrix,
the representation of mixed weight with positive part `kp` and negative part `km` embeds integrally
into the tensor product of the representation of weight `kp` with that of weight `km` composed with
`g ↦ g⁻¹ᵀ`. For a splitting `ε : N ⊕ m ≃ n` of the letters, this embedding sends the Cartan product
of vectors of weights `kp` and `km` to their tensor, and the squared norm of the product is
multiplicative. Finally, the representations of `GL n` with parameters `l` and `-l` are paired
invariantly by an integer matrix.

## Main definitions and results

* `New.GL.exists_star_matrix`: the product of the Hodge stars of the columns, a signed bijection
  between basis tensors that replaces each column by its complement.
* `New.GL.exists_int_duality_matrix`: the integer matrix by which the star maps one Weyl module to
  the other.
* `New.GL.IsDualIsometry`, `New.exists_isDualIsometry`: this matrix is unimodular, isometric and
  equivariant; `New.exists_dual_isometry` states these properties as one conjunction.
* `New.GL.MixedCartanEmbedding`: the integer matrix of the embedding and the four properties asked
  of it; `New.GL.weylEvalAt` is the evaluation vector at the array `New.permArray` of a map of rows.
* `New.mixedWeight`: the weight with `kp τ i + km τ (card n - i)` columns of height `i`.
* `New.nonempty_mixedCartanEmbedding`, `New.mixedCartan`: such an embedding exists for this weight,
  and a chosen one.
* `New.Rows.cartanProduct`: the product; `New.Rows.mixedCartan_mulVec_cartanProduct`: `mixedCartan`
  sends it to the tensor of the factors.
* `New.exists_isDualPairing_of_isHCParam`: the pairing is invariant and computes `New.ofAlgForm` at
  `-l`. It is invertible up to the hook number. It is isometric for the Gram norms `New.weylNormSq`.

Notions from other files:
* `New.permArray`: For maps e_τ from rows to natural numbers, the array over R whose entry at row
  (τ,a), column i is 1 if e_τ(a)=i and 0 otherwise.
* `New.nablaFamily`: The module of Borel semi-invariant polynomials of weight `New.diagramWeight`,
  in which `New.nablaBasis` gives coordinates (`New.sum_coords_nablaBasis`).
* `New.weylRep`: The monoid homomorphism from ∏_τ GL(n_τ,R) to square matrices sending g to ∏_τ
  det(g_τ)^{e_τ} times the Schur matrix of g, for integers e_τ.
* `New.schur`: The Schur matrix S_κ(z) of matrices z_τ of size n'_τ×n_τ. Row i holds chosen
  coordinates of b'_i(zy) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}. Here b'_i and b_j are the
  standard basis polynomials in the rows n' and n, and d is given by `New.schurDetExp`.
* `New.weylEval`: The vector of values of the basis minor products at an array y.

## Relation to the literature

Known result: Dual of a Weyl module by Jacobi's complementary minors, and the Cartan component. Here
the results are stated for products of GL_n. The duality and the Cartan map are given by integer
matrices that are isometric and equivariant over fields of characteristic 0. The duality has an
integral inverse and the Cartan map has an integral left inverse. Source: Fulton, Harris,
Representation Theory, 1991, section 15.5; Jantzen 2003; for Jacobi's identity, Grinberg, An
Introduction to Algebraic Combinatorics, Thm 6.4.48.
-/

namespace New

/-!
## A unimodular isometry between the Weyl lattices of dual weights

Coordinates refer to the basis `New.nablaBasis` of products of minors, indexed by
`New.WeylIndexFamily`, and `New.weylGram` is the Gram matrix. Throughout, `rankAt n τ` is `|n_τ|`,
the number of rows at `τ`, and `e'` is the enumeration `e` reversed. The diagrams `κ` and `κ'` are
complementary if `κ'_τ(h) = κ_τ(|n_τ| - h)` for `1 ≤ h < |n_τ|`. Basis tensors are indexed by
`New.ColumnFilling`, and the Weyl modules lie in the tensors through `New.fillingMatrix`.
-/

section Duality

open ComplexOrder Finset Matrix MvPolynomial «GL» SetLike Equiv

variable {Φ : Type} {n : Φ → Type} [Fintype Φ] [∀ τ, Fintype (n τ)]
  [∀ τ, DecidableEq (n τ)] {κ κ' : Φ → ℕ → ℕ}

/-- Jacobi's formula for complementary minors: split the indices by `ρ` and permute the rows by
`π`; for invertible `A`, the minor of `A` on the second part is, up to the sign of `π`,
`det A` times the minor of `A⁻¹ᵀ` on the first part. -/
lemma GL.sign_mul_det_complementary_minor {R m a b : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {A : Matrix m m R} (hA : IsUnit A.det)
    (ρ : a ⊕ b ≃ m) (π : Equiv.Perm m) :
    π.sign * (A.submatrix (π ∘ ρ ∘ Sum.inr) (ρ ∘ Sum.inr)).det =
      A.det * (A⁻¹ᵀ.submatrix (π ∘ ρ ∘ Sum.inl) (ρ ∘ Sum.inl)).det := by
  -- Multiply `B`, the rearranged `A`, by `M`, whose columns are columns of `B⁻¹` on the first part
  -- and unit vectors on the second; `M` and `B * M` are block triangular.
  let B : Matrix (a ⊕ b) (a ⊕ b) R := (A.submatrix π id).submatrix ρ ρ
  let M : Matrix (a ⊕ b) (a ⊕ b) R := ((A⁻¹ᵀ.submatrix (π ∘ ρ ∘ .inl) ρ).fromRows (fromCols 0 1))ᵀ
  have hB : B.det = π.sign * A.det := by rw [det_submatrix_equiv_self, det_permute]
  have hM : M.det = (A⁻¹ᵀ.submatrix (π ∘ ρ ∘ Sum.inl) (ρ ∘ Sum.inl)).det := by
    rw [det_transpose, ← (submatrix _ _ ρ).fromCols_toCols, fromRows_fromCols_eq_fromBlocks,
      det_fromBlocks_zero₂₁, det_one, mul_one]
    rfl
  have hBM : B * M = fromBlocks 1 B.toBlocks₁₂ 0 (A.submatrix (π ∘ ρ ∘ Sum.inr) (ρ ∘ Sum.inr)) := by
    ext (s | s) (t | t)
    · simp [B, M, transpose_fromRows, hA, Matrix.one_apply]
    · simp [B, M, Matrix.mul_apply, toBlocks₁₂, Matrix.one_apply]
    · simp [B, M, transpose_fromRows, hA]
    · simp [B, M, Matrix.mul_apply, toBlocks₁₂, Matrix.one_apply]
  have h_det : (A.submatrix (π ∘ ρ ∘ Sum.inr) (ρ ∘ Sum.inr)).det = B.det * M.det := by
    rw [← det_mul, hBM, det_fromBlocks_zero₂₁, det_one, one_mul]
  -- The sign of `π` squares to `1`.
  rw [h_det, hB, hM, ← mul_assoc, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one,
    one_mul]

omit [Fintype Φ] in
/-- For an enumeration `e` of the rows, every family `A` of square matrices is the square part
`New.GL.squarePart e y` of some array `y`, the family whose matrix at `τ` has the entry
`y ((τ, a), e_τ b)` at `(a, b)`. -/
lemma GL.exists_squarePart_eq {R : Type} [CommRing R] (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (A : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    ∃ y : (Σ τ : Φ, n τ) × ℕ → R, squarePart e y = A := by
  refine ⟨fun ⟨⟨τ, b⟩, t⟩ ↦ ∑ a with e τ a = t, A τ b a, ?_⟩
  ext τ b a
  simp [squarePart, Fin.val_inj, filter_eq']

/-- The value at `(τ, 0)` of the weight of the diagram `κ` counts the columns of height `h` with
`0 < h < N τ`; the factor `min 1 h` drops the term `h = 0`. -/
lemma GL.diagramWeight_zero_eq_sum_min_mul (N : Φ → ℕ) (κ : Φ → ℕ → ℕ) (τ : Φ) :
    diagramWeight N κ (τ, 0) = ∑ h : Fin (N τ), min 1 (h : ℕ) * κ τ h := by
  have h_Ioo : Ioo 0 (N τ) = {h ∈ range (N τ) | 0 < h} := by grind
  rw [diagramWeight_apply, h_Ioo, sum_filter, sum_range]
  refine sum_congr rfl ?_
  rintro ⟨_ | h, -⟩ - <;> simp

variable [DecidableEq Φ]

lemma GL.map_intCast_mul {R a b c : Type*} [CommRing R] [Fintype b] (A : Matrix a b ℤ)
    (B : Matrix b c ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

/-- If `c'` counts the columns of the diagram complementary to that of `c`, then `c` counts those
of the diagram complementary to that of `c'`. -/
lemma GL.complementary_columns_symm {N : ℕ} {c c' : ℕ → ℕ}
    (hc : ∀ h ∈ Ico 1 N, c' h = c (N - h)) : ∀ h ∈ Ico 1 N, c h = c' (N - h) := by
  intro h hh
  rw [hc _ (by grind), Nat.sub_sub_self (mem_Ico.1 hh).2.le]

/-- A product over the columns of a diagram with `c h` columns of height `h < N` may be taken over
those of the complementary diagram, which has `c' h = c (N - h)` columns of height `h`: the factors
of matching columns agree, and the factors of empty columns are `1`. -/
lemma GL.prod_columns_eq_prod_complementary {M : Type*} [CommMonoid M] {N : ℕ} {c c' : ℕ → ℕ}
    (hc : ∀ h ∈ Ico 1 N, c' h = c (N - h)) (f : ∀ h : Fin N, Fin (c h) → M)
    (f' : ∀ h : Fin N, Fin (c' h) → M)
    (h_match : ∀ (h h' : Fin N) (j : Fin (c h)) (j' : Fin (c' h')),
      (h : ℕ) + h' = N → (j : ℕ) = j' → f h j = f' h' j')
    (h_empty : ∀ (h : Fin N) (j : Fin (c h)), (h : ℕ) = 0 → f h j = 1)
    (h_empty' : ∀ (h : Fin N) (j : Fin (c' h)), (h : ℕ) = 0 → f' h j = 1) :
    ∏ h : Fin N, ∏ j : Fin (c h), f h j = ∏ h : Fin N, ∏ j : Fin (c' h), f' h j := by
  -- Negation in `Fin N` fixes the height `0` and sends a positive height `h` to `N - h`.
  refine prod_equiv (.neg _) (by simp) ?_
  rintro ⟨_ | h, hh⟩ -
  · simp [Fin.neg_def, h_empty, h_empty']
  · let h' : Fin N := -⟨h + 1, hh⟩
    have h_neg : (h' : ℕ) = N - (h + 1) := by simp [h', Fin.neg_def, Nat.mod_eq_of_lt, hh.pos]
    have h_card : c (h + 1) = c' h' := by rw [h_neg, complementary_columns_symm hc _ (by grind)]
    exact Fintype.prod_equiv (finCongr h_card) _ _ fun j ↦ h_match ⟨h + 1, hh⟩ h' j _ (by grind) rfl

/-- The increasing sequence of the indices outside an increasing sequence. -/
noncomputable def columnComplement {N a b : ℕ} (hab : a + b = N) (I : IncreasingMap N a) :
    IncreasingMap N b :=
  have h_card : #(univ.image I.val)ᶜ = b := by
    simp [card_compl, card_image_of_injective _ I.property.injective, ← hab]
  ⟨(univ.image I.val)ᶜ.orderEmbOfFin h_card, OrderEmbedding.strictMono _⟩

lemma range_columnComplement {N a b : ℕ} (hab : a + b = N) (I : IncreasingMap N a) :
    Set.range (columnComplement hab I).val = (Set.range I.val)ᶜ := by
  simp [columnComplement]

lemma columnComplement_injective {N a b : ℕ} (hab : a + b = N) :
    (columnComplement hab : IncreasingMap N a → IncreasingMap N b).Injective := by
  intro I I' h_eq
  refine Subtype.ext ((I.property.range_inj_of_wellFoundedLT I'.property).1 (compl_injective ?_))
  rw [← range_columnComplement hab, ← range_columnComplement hab, h_eq]

/-- The rule of the Hodge star on one column. Number the columns by `e` and the rows by `pos`, and
let `I` be an increasing sequence of `a` row numbers. There is a sign `u` such that for every
invertible `A`, `u` times the minor of `A` on the rows outside `I` and the first `b` columns is
`det A` times the minor of `A⁻¹ᵀ` on the rows `I` and the last `a` columns in reverse order.

This is Jacobi's identity for complementary minors of a matrix and its inverse, for an arbitrary set
of rows and an initial segment of columns, with a sign that is independent of `A` but not
computed. -/
lemma GL.exists_sign_minor_columnComplement {m : Type*} [Fintype m] [DecidableEq m] {N a b : ℕ}
    (hab : a + b = N) (e pos : m ≃ Fin N) (I : IncreasingMap N a) :
    ∃ u : ℤˣ, ∀ {R : Type} [CommRing R] {A : Matrix m m R}, IsUnit A.det →
      (u : ℤ) * (A.submatrix (pos.symm ∘ (columnComplement hab I).val)
          (e.symm ∘ Fin.castLE (Nat.le_of_add_left_le hab.le))).det =
        A.det * (A⁻¹ᵀ.submatrix (pos.symm ∘ I.val)
          (e.symm ∘ Fin.rev ∘ Fin.castLE (Nat.le_of_add_right_le hab.le))).det := by
  -- `ρ` splits the columns into the last `a` and the first `b`, and `σ` splits the rows into `I`
  -- and its complement; `u` is the sign of the permutation between them in Jacobi's formula.
  let ρ : Fin a ⊕ Fin b ≃ m := ((Equiv.refl (Fin a)).sumCongr Fin.revPerm).trans
    (((finSumFinEquiv.trans (finCongr hab)).trans Fin.revPerm).trans e.symm)
  have h_inl (t : Fin a) : ρ (.inl t) = e.symm (Fin.castLE (by omega) t).rev := by
    simp [ρ, Fin.ext_iff]
  have h_inr (t : Fin b) : ρ (.inr t) = e.symm (Fin.castLE (by omega) t) := by
    have h_index : N - (a + (b - (t + 1)) + 1) = t := by omega
    simp [ρ, Fin.ext_iff, h_index]
  let I' : IncreasingMap N b := columnComplement hab I
  have h_bij : (Sum.elim I.val I'.val).Bijective := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, by simp [hab]⟩
    rw [← Set.range_eq_univ, Set.Sum.elim_range, range_columnComplement, Set.union_compl_self]
  let σ : Fin a ⊕ Fin b ≃ m := (Equiv.ofBijective _ h_bij).trans pos.symm
  let π : Equiv.Perm m := ρ.symm.trans σ
  have h_rows (s : Fin a ⊕ Fin b) : π (ρ s) = pos.symm (Sum.elim I.val I'.val s) := by simp [π, σ]
  refine ⟨π.sign, fun {R} _ {A} hA ↦ ?_⟩
  have h_jacobi : π.sign * (A.submatrix (pos.symm ∘ I'.val) (ρ ∘ Sum.inr)).det =
      A.det * (A⁻¹ᵀ.submatrix (pos.symm ∘ I.val) (ρ ∘ Sum.inl)).det := by
    simpa [Function.comp_def, h_rows] using sign_mul_det_complementary_minor hA ρ π
  simpa only [Function.comp_def, h_inl, h_inr] using h_jacobi

/-- For complementary diagrams `κ`, `κ'`, the filling of `κ'` whose column of height `h' > 0` is the
complement of the matching column of `T`, of height `|n_τ| - h'`. Columns of height `0` are
empty. -/
noncomputable def fillingComplement
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))
    (T : ColumnFilling n κ) : ColumnFilling n κ' :=
  fun (τ : Φ) (h' : Fin (rankAt n τ)) (j : Fin (κ' τ h')) ↦
  if h_zero : (h' : ℕ) = 0 then ⟨Fin.elim0 ∘ Fin.cast h_zero, fun s ↦ (Fin.cast h_zero s).elim0⟩
  else columnComplement (a := rankAt n τ - h') (Nat.sub_add_cancel h'.is_le')
    (T τ ⟨rankAt n τ - h', by omega⟩
      (Fin.cast (hκ τ h' (mem_Ico.2 ⟨Nat.pos_of_ne_zero h_zero, h'.isLt⟩)) j))

omit [Fintype Φ] [DecidableEq Φ] [∀ τ, DecidableEq (n τ)] in
/-- The column `j` of height `h'` of the complementary filling is the complement of the column `j`
of height `h`, when `h + h' = |n_τ|`. -/
lemma fillingComplement_apply
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))
    (T : ColumnFilling n κ) {τ : Φ} {h h' : Fin (rankAt n τ)} {j : Fin (κ τ h)}
    {j' : Fin (κ' τ h')} (hh : (h : ℕ) + h' = rankAt n τ) (hj : (j : ℕ) = j') :
    fillingComplement hκ T τ h' j' = columnComplement hh (T τ h j) := by
  obtain ⟨h, h_lt⟩ := h
  obtain ⟨j, j_lt⟩ := j
  obtain rfl : h = rankAt n τ - h' := Nat.eq_sub_of_add_eq hh
  obtain rfl : j = j' := hj
  exact dite_eq_right (by omega)

omit [∀ τ, DecidableEq (n τ)] in
/-- For complementary diagrams `κ`, `κ'`, replacing every column by its complement
(`New.fillingComplement`) is a bijection from the fillings of `κ` to those of `κ'`. -/
lemma fillingComplement_bijective
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    (fillingComplement hκ).Bijective := by
  -- It is injective, and so is the map in the other direction; both sets are finite.
  have h_injective {c c' : Φ → ℕ → ℕ}
      (hc : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), c' τ h = c τ (rankAt n τ - h)) :
      (fillingComplement hc : ColumnFilling n c → ColumnFilling n c').Injective := by
    intro T T' hT
    ext τ h j : 3
    by_cases h_zero : (h : ℕ) = 0
    · exact Subtype.ext (funext fun s ↦ (Fin.cast h_zero s).elim0)
    let h' : Fin (rankAt n τ) := ⟨rankAt n τ - h, by omega⟩
    have hh : (h : ℕ) + h' = rankAt n τ := Nat.add_sub_of_le h.is_le'
    have h_card : c τ h = c' τ h' := complementary_columns_symm (hc τ) h (by grind)
    refine columnComplement_injective hh ?_
    rw [← fillingComplement_apply hc T (j' := Fin.cast h_card j) hh rfl, hT,
      fillingComplement_apply hc T' hh rfl]
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨h_injective hκ, le_antisymm ?_ ?_⟩
  · exact Fintype.card_le_of_injective _ (h_injective hκ)
  · exact Fintype.card_le_of_injective _ (h_injective fun τ ↦ complementary_columns_symm (hκ τ))

/-- The product of the Hodge stars of all columns. Let `κ`, `κ'` be complementary diagrams and `e'`
the enumeration `e` of the rows reversed. There is an integer matrix `P` from the basis tensors of
`κ'` to those of `κ`, with `Pᵀ P = 1`, such that the following holds over every commutative ring.
If the square part `g` of the array `y` for `e` is invertible and the square part of `z` for `e'`
is `g⁻¹ᵀ`, then `P` sends the tensor of `y` to `∏_τ det (g_τ)^(λ_τ)` times the tensor of `z`, where
`λ_τ` is the value at `(τ, 0)` of the weight of `κ`. -/
lemma GL.exists_star_matrix (e e' : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (h_rev : ∀ (τ : Φ) (a : n τ), e' τ a = (e τ a).rev)
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ P : Matrix (ColumnFilling n κ) (ColumnFilling n κ') ℤ,
      Pᵀ * P = 1 ∧
      ∀ (R : Type) [CommRing R] (y z : (Σ τ : Φ, n τ) × ℕ → R),
        (∀ τ : Φ, IsUnit (squarePart e y τ).det) →
        (∀ τ : Φ, squarePart e' z τ = (squarePart e y τ)⁻¹ᵀ) →
        P.map (Int.cast : ℤ → R) *ᵥ fillingMatrixOver R n κ' *ᵥ weylEval n κ' y =
          (∏ τ : Φ, (squarePart e y τ).det ^ diagramWeight (rankAt n) κ (τ, 0)) •
            fillingMatrixOver R n κ *ᵥ weylEval n κ z := by
  -- `P` is the signed bijection that takes the complement of each column, with the product of the
  -- signs `u` in Jacobi's formula. The exponent `min 1 h` drops the empty columns (`h = 0`), which
  -- go to empty columns and not to columns of full height.
  choose u hu using fun (τ : Φ) (h : Fin (rankAt n τ)) (I : IncreasingMap (rankAt n τ) h) ↦
    exists_sign_minor_columnComplement (Nat.add_sub_of_le h.is_le') (e τ) (rowEquivFin n τ) I
  let sign (T : ColumnFilling n κ) : ℤˣ :=
    ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h), u τ h (T τ h j) ^ min 1 (h : ℕ)
  let P : Matrix (ColumnFilling n κ) (ColumnFilling n κ') ℤ :=
    of fun T T' ↦ if fillingComplement hκ T = T' then (sign T : ℤ) else 0
  refine ⟨P, ?_, fun R _ y z hy hz ↦ ?_⟩
  · ext T T'
    obtain ⟨S, rfl⟩ := (fillingComplement_bijective hκ).surjective T
    obtain ⟨S', rfl⟩ := (fillingComplement_bijective hκ).surjective T'
    simp [P, Matrix.mul_apply, Matrix.one_apply, (fillingComplement_bijective hκ).injective.eq_iff, eq_comm]
  ext T
  -- The minor of an array `x` on the rows listed by a column `I` at `τ`.
  let col (x : (Σ τ : Φ, n τ) × ℕ → R) (τ : Φ) {k : ℕ} (I : IncreasingMap (rankAt n τ) k) : R :=
    eval x (minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘ I.val))
  -- Jacobi's formula in one column, read on the arrays of coordinates.
  have h_column (τ : Φ) (h : Fin (rankAt n τ)) (I : IncreasingMap (rankAt n τ) h) :
      (u τ h I : R) * col y τ (columnComplement (Nat.add_sub_of_le h.is_le') I) =
        (squarePart e y τ).det * col z τ I := by
    have h_jacobi := hu τ h I (hy τ)
    rw [← hz τ] at h_jacobi
    simpa [col, RingHom.map_det, submatrix, Matrix.map, minor, squarePart, h_rev, -Fin.val_rev]
      using h_jacobi
  -- The complements of the columns of `T` are the columns of the complementary filling.
  have h_reindex (τ : Φ) :
      ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
          col y τ (columnComplement (Nat.add_sub_of_le h.is_le') (T τ h j)) ^ min 1 (h : ℕ) =
        ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ' τ h), col y τ (fillingComplement hκ T τ h j) := by
    refine prod_columns_eq_prod_complementary (hκ τ) _ _ ?_ (fun h j h_zero ↦ by simp [h_zero]) ?_
    · intro ⟨h, h_lt⟩ ⟨h', h'_lt⟩ j j' (hh : h + h' = rankAt n τ) hj
      obtain rfl : h' = rankAt n τ - h := by omega
      have h_min : min 1 h = 1 := by omega
      simp [h_min, fillingComplement_apply hκ T hh hj]
    · rintro ⟨_, h_lt⟩ j rfl
      simp [col, minor]
  -- An empty minor is `1`, so the exponent `min 1 h` does not change a minor of size `h`.
  have h_empty (τ : Φ) (h : Fin (rankAt n τ)) (I : IncreasingMap (rankAt n τ) h) :
      col z τ I ^ min 1 (h : ℕ) = col z τ I := by
    obtain ⟨_ | h, hh⟩ := h <;> simp [col, minor]
  have h_filling (x : (Σ τ : Φ, n τ) × ℕ → R) {c : Φ → ℕ → ℕ} (S : ColumnFilling n c) :
      eval x (fillingPoly R S) =
        ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (c τ h), col x τ (S τ h j) := by
    simp only [fillingPoly, tableauPoly, map_prod]
    rfl
  calc (P.map (Int.cast : ℤ → R) *ᵥ fillingMatrixOver R n κ' *ᵥ weylEval n κ' y) T
    _ = (sign T : R) * eval y (fillingPoly R (fillingComplement hκ T)) := by
      simp [P, mulVec, dotProduct, ← fillingMatrixOver_mulVec_weylEval, apply_ite]
    _ = ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
        ((squarePart e y τ).det * col z τ (T τ h j)) ^ min 1 (h : ℕ) := by
      simp only [sign, Units.coe_prod, Units.val_pow_eq_pow_val, Int.cast_prod, Int.cast_pow,
        h_filling, ← h_reindex, ← prod_mul_distrib, ← _root_.mul_pow, h_column]
    _ = ((∏ τ : Φ, (squarePart e y τ).det ^ diagramWeight (rankAt n) κ (τ, 0)) •
          fillingMatrixOver R n κ *ᵥ weylEval n κ z) T := by
      simp [fillingMatrixOver_mulVec_weylEval, _root_.mul_pow, h_empty, prod_mul_distrib, ← pow_mul,
        prod_pow_eq_pow_sum, diagramWeight_zero_eq_sum_min_mul, h_filling]

/-- The star maps one Weyl module to the other. Let `κ`, `κ'` be complementary diagrams and `e'`
the enumeration `e` of the rows reversed. There are an integer matrix `P` between the basis tensors,
with `Pᵀ P = 1`, and an integer matrix `J`, from coordinates of weight `κ'` to those of weight `κ`,
that is the restriction of `P` along the embeddings `New.fillingMatrix`. Over every commutative ring
and for every invertible `g`, `J S_κ'(g) ev_e = ∏_τ det (g_τ)^(λ_τ) S_κ(g⁻¹ᵀ) ev_{e'}`. Here `S` is
`New.schur`, `ev_e` is the evaluation vector at the frame `permArray e`, and `λ_τ` is the value at
`(τ, 0)` of the weight of the diagram `κ`. -/
lemma GL.exists_int_duality_matrix (e e' : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (h_rev : ∀ (τ : Φ) (a : n τ), e' τ a = (e τ a).rev)
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ (P : Matrix (ColumnFilling n κ) (ColumnFilling n κ') ℤ)
      (J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ),
      Pᵀ * P = 1 ∧
      fillingMatrix n κ * J = P * fillingMatrix n κ' ∧
      ∀ (R : Type) [CommRing R] (g : ∀ τ : Φ, Matrix (n τ) (n τ) R), (∀ τ : Φ, IsUnit (g τ).det) →
        J.map (Int.cast : ℤ → R) *ᵥ schur κ' g *ᵥ weylEval n κ' (permArray e) =
          (∏ τ : Φ, (g τ).det ^ diagramWeight (rankAt n) κ (τ, 0)) •
            schur κ (fun τ : Φ ↦ (g τ)⁻¹ᵀ) *ᵥ weylEval n κ (permArray e') := by
  -- `J` is the star `P` on tensors, followed by an integral left inverse `Q` of the embedding.
  obtain ⟨P, hP, hP_rule⟩ := exists_star_matrix e e' h_rev hκ
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (WeylIndexFamily n κ) (ColumnFilling n κ) ℤ,
      Q * fillingMatrix n κ = 1 := exists_fillingMatrix_leftInverse
  have h_left (R : Type) [CommRing R] (v : WeylIndexFamily n κ → R) :
      Q.map (Int.cast : ℤ → R) *ᵥ fillingMatrixOver R n κ *ᵥ v = v := by
    simp [← map_intCast_mul, hQ]
  have h_tensor (R : Type) [CommRing R] (g : ∀ τ : Φ, Matrix (n τ) (n τ) R)
      (hg : ∀ τ : Φ, IsUnit (g τ).det) :
      P.map (Int.cast : ℤ → R) *ᵥ
          fillingMatrixOver R n κ' *ᵥ schur κ' g *ᵥ weylEval n κ' (permArray e) =
        (∏ τ : Φ, (g τ).det ^ diagramWeight (rankAt n) κ (τ, 0)) •
          fillingMatrixOver R n κ *ᵥ schur κ (fun τ : Φ ↦ (g τ)⁻¹ᵀ) *ᵥ
            weylEval n κ (permArray e') := by
    obtain ⟨z, hz⟩ := exists_squarePart_eq e' fun τ : Φ ↦ (g τ)⁻¹ᵀ
    obtain ⟨y, rfl⟩ := exists_squarePart_eq e g
    rw [← hz, schur_squarePart_mulVec, schur_squarePart_mulVec]
    exact hP_rule R y z hg (congrFun hz)
  refine ⟨P, Q * (P * fillingMatrix n κ'), hP, map_injective (Int.cast_injective (α := ℂ)) ?_,
    fun R _ g hg ↦ ?_⟩
  · -- Compare both sides over `ℂ` on the vectors `S(g) ev_e`, which span the Weyl module.
    refine toLin'.injective (ext_schur_weylEval e fun g ↦ ?_)
    have hg (τ : Φ) : IsUnit (g τ).val.det := (isUnit_iff_isUnit_det _).1 (g τ).isUnit
    simp only [toLin'_apply, map_intCast_mul, ← mulVec_mulVec, h_tensor ℂ _ hg, mulVec_smul, h_left]
  · simp only [map_intCast_mul, ← mulVec_mulVec, h_tensor R g hg, mulVec_smul, h_left]

/-- For an enumeration `e` of the rows, the integer matrix `J`, from coordinates of weight `κ'` to
those of weight `κ`, identifies the lattice of weight `κ'` with that of weight `κ` composed with
`g ↦ g⁻¹ᵀ` (this is the dual only over `ℚ`, since the Gram matrix is not unimodular): it is
unimodular and isometric for the Gram matrices `New.weylGram`, sends the evaluation vector at the
frame `e` to that at the reversed frame, and intertwines `g` with its inverse transpose up to a
power of the determinant. -/
structure GL.IsDualIsometry (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ) : Prop where
  /-- `J` has a two-sided integer inverse. -/
  exists_inv : ∃ K : Matrix (WeylIndexFamily n κ') (WeylIndexFamily n κ) ℤ, J * K = 1 ∧ K * J = 1
  /-- `J` is an isometry for the Gram matrices: `Jᵀ G_κ J = G_κ'`. -/
  gram_eq : Jᵀ * weylGram n κ * J = weylGram n κ'
  /-- Over a field of characteristic zero, `J` sends the evaluation vector at the frame `e` to
  that at the reversed frame. -/
  mulVec_weylEval (R : Type) [Field R] [CharZero R] :
    J.map (Int.cast : ℤ → R) *ᵥ weylEval n κ' (permArray e) =
      weylEval n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a).rev)
  /-- Over a field of characteristic zero, `S_κ(g⁻¹ᵀ) J = ∏_τ det (g_τ)^(-d_τ) J S_κ'(g)` for
  invertible `g`, where `S` is `New.schur` and `d_τ = ∑_{1 ≤ h < |n_τ|} κ_τ(h)`. -/
  equivariant {R : Type} [Field R] [CharZero R] (g : ∀ τ : Φ, GL (n τ) R) :
    schur κ (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) * J.map (Int.cast : ℤ → R) =
      J.map (Int.cast : ℤ → R) * weylRep κ' (fun τ : Φ ↦ -(∑ h ∈ Ico 1 (rankAt n τ), κ τ h : ℕ)) g

/-- Suppose `κ' τ h = κ τ (|n_τ| - h)` for `1 ≤ h < |n_τ|` at every place `τ`. Then for every
enumeration `e` of the rows there is an integer matrix `J`, from coordinates of weight `κ'` to those
of weight `κ`, with the properties `New.GL.IsDualIsometry`. That is, `J` is unimodular and isometric
for the Gram matrices, sends the evaluation vector at the frame `e` to that at the reversed frame,
and intertwines `g` with its inverse transpose up to a power of the determinant. This is the
description of the dual of a Weyl module by the Hodge star in each column. -/
lemma exists_isDualIsometry (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ, IsDualIsometry e J := by
  -- `e'` is the enumeration `e` reversed; reversal is symmetric, and so is the relation `hκ`.
  obtain ⟨e', h_rev⟩ : ∃ e' : ∀ τ, n τ ≃ Fin (rankAt n τ), ∀ τ a, e' τ a = (e τ a).rev :=
    ⟨fun τ ↦ (e τ).trans Fin.revPerm, fun _ _ ↦ rfl⟩
  -- Up to a power of `det g`, `J` and `K` turn `g` into `g⁻¹ᵀ` on the vectors `S(g) ev`, which
  -- span (`ext_schur_weylEval`); so `J * K = 1`, `K * J = 1` and the rule are checked on these
  -- vectors.
  obtain ⟨P, J, hP, hPJ, hJ⟩ := exists_int_duality_matrix e e' h_rev hκ
  obtain ⟨-, K, -, -, hK⟩ := exists_int_duality_matrix e' e (by simp [h_rev])
    fun τ ↦ complementary_columns_symm (hκ τ)
  -- The exponents of the determinant in `hJ` and `hK` agree.
  have h_exp (τ : Φ) : diagramWeight (rankAt n) κ (τ, 0) = ∑ h ∈ Ico 1 (rankAt n τ), κ τ h := by
    simp [diagramWeight_apply, ← Ico_add_one_left_eq_Ioo]
  have h_exp' (τ : Φ) : diagramWeight (rankAt n) κ' (τ, 0) = ∑ h ∈ Ico 1 (rankAt n τ), κ τ h := by
    simp +contextual [diagramWeight_apply, ← Ico_add_one_left_eq_Ioo, hκ, sum_Ico_reflect]
  -- Identities of integer matrices are checked over `ℂ`.
  have hJK : J * K = 1 := by
    refine map_injective (Int.cast_injective (α := ℂ)) (toLin'.injective (ext_schur_weylEval e' ?_))
    simp +contextual [map_intCast_mul, hJ, hK, h_exp, h_exp',
      GeneralLinearGroup.det_ne_zero, transpose_nonsing_inv, prod_eq_zero_iff]
  have hKJ : K * J = 1 := by
    refine map_injective (Int.cast_injective (α := ℂ)) (toLin'.injective (ext_schur_weylEval e ?_))
    simp +contextual [map_intCast_mul, hJ, hK, h_exp, h_exp',
      GeneralLinearGroup.det_ne_zero, transpose_nonsing_inv, prod_eq_zero_iff]
  have h_ev (R : Type) [Field R] :
      J.map (Int.cast : ℤ → R) *ᵥ weylEval n κ' (permArray e) = weylEval n κ (permArray e') := by
    simpa using hJ R 1
  have h_rule (R : Type) [Field R] [CharZero R] (g : ∀ τ, GL (n τ) R) :
      schur κ (fun τ ↦ (g τ)⁻¹.valᵀ) * J.map (Int.cast : ℤ → R) =
        J.map (Int.cast : ℤ → R) *
          weylRep κ' (fun τ ↦ -(∑ h ∈ Ico 1 (rankAt n τ), κ τ h : ℕ)) g := by
    refine toLin'.injective (ext_schur_weylEval e ?_)
    simp +contextual [hJ, h_exp, Units.smul_def, Matrix.mul_inv_rev, -Nat.cast_sum,
      GeneralLinearGroup.det_ne_zero, weylRep, mul_pow, prod_mul_distrib, smul_smul,
      prod_eq_zero_iff]
  refine ⟨J, ⟨K, hJK, hKJ⟩, ?_, fun R _ _ ↦ by simpa only [h_rev] using h_ev R, h_rule _⟩
  -- Isometry: the Gram matrices are restricted from tensors, and `J` is the restriction of `P`,
  -- which has `Pᵀ P = 1`.
  rw [← fillingMatrix_transpose_mul_self, ← fillingMatrix_transpose_mul_self]
  calc Jᵀ * ((fillingMatrix n κ)ᵀ * fillingMatrix n κ) * J
    _ = (fillingMatrix n κ * J)ᵀ * (fillingMatrix n κ * J) := by simp [Matrix.mul_assoc]
    _ = (fillingMatrix n κ')ᵀ * (Pᵀ * P) * fillingMatrix n κ' := by simp [hPJ, Matrix.mul_assoc]
    _ = (fillingMatrix n κ')ᵀ * fillingMatrix n κ' := by rw [hP, Matrix.mul_one]

/-- Let `e'` be the enumeration `e` of the rows reversed, and let `κ'_τ(h) = κ_τ(|n_τ| - h)` for
`1 ≤ h < |n_τ|`. There are integer matrices `J` and `K`, inverse to each other, such that `J` is an
isometry for the Gram matrices `New.weylGram`, and over every field of characteristic zero `J`
sends the evaluation vector at the frame `e` to that at `e'` and satisfies
`S_κ(g⁻¹ᵀ) J = J W(g)`, where `S` is `New.schur` and `W = New.weylRep κ' (-d)` is
`∏_τ det(g_τ)^(-d_τ)` times `S_κ'`, with `d_τ = ∑_{1 ≤ h < |n_τ|} κ_τ(h)`. These are the fields of
`New.GL.IsDualIsometry` written out. -/
lemma exists_dual_isometry (e e' : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (h_rev : e' = fun τ : Φ ↦ (e τ).trans Fin.revPerm)
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ (J : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ') ℤ)
      (K : Matrix (WeylIndexFamily n κ') (WeylIndexFamily n κ) ℤ),
      J * K = 1 ∧ K * J = 1 ∧
      Jᵀ * weylGram n κ * J = weylGram n κ' ∧
      ∀ (R : Type) [Field R] [CharZero R],
        J.map (Int.cast : ℤ → R) *ᵥ weylEval n κ' (permArray e) = weylEval n κ (permArray e') ∧
        ∀ g : ∀ τ : Φ, GL (n τ) R,
          schur κ (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) * J.map (Int.cast : ℤ → R) =
            J.map (Int.cast : ℤ → R) *
              weylRep κ' (fun τ : Φ ↦ -(∑ h ∈ Ico 1 (rankAt n τ), κ τ h : ℕ)) g := by
  subst h_rev
  obtain ⟨J, hJ⟩ := exists_isDualIsometry e hκ
  obtain ⟨K, hJK, hKJ⟩ := hJ.exists_inv
  exact ⟨J, K, hJK, hKJ, hJ.gram_eq, fun R _ _ ↦ ⟨hJ.mulVec_weylEval R, hJ.equivariant⟩⟩

/-- Let the column counts of `κ'` be those of `κ` reversed. Then the hook number
`hookNumber κ' (rankAt n)` of `κ'`, by which the matrix of Fock pairings inverts the Gram matrix of
`κ'`, times the inverse of the Gram matrix of `κ` is an integer matrix. -/
lemma GL.exists_weylGram_mul_eq_hookNumber_dual_smul
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h)) :
    ∃ B : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℤ,
      weylGram n κ * B = hookNumber κ' (rankAt n) • 1 := by
  -- The duality `J` is unimodular and carries the Gram matrix of `κ` to that of `κ'`, which the
  -- matrix `F` of Fock pairings inverts up to the hook number of `κ'`.
  obtain ⟨J, K, hJK, -, h_gram, -⟩ := exists_dual_isometry (rowEquivFin n) _ rfl hκ
  let F : Matrix (WeylIndexFamily n κ') (WeylIndexFamily n κ') ℤ :=
    of fun i j ↦ fockPairing ℤ (nablaBasis ℤ n κ' i) (nablaBasis ℤ n κ' j)
  have h_fock : weylGram n κ' * F = hookNumber κ' (rankAt n) • 1 := weylGram_mul_fockPairing
  have h_inv : Kᵀ * Jᵀ = 1 := by rw [← transpose_mul, hJK, transpose_one]
  refine ⟨J * F * Jᵀ, ?_⟩
  calc weylGram n κ * (J * F * Jᵀ) = Kᵀ * Jᵀ * weylGram n κ * (J * F * Jᵀ) := by
        rw [h_inv, Matrix.one_mul]
    _ = Kᵀ * (Jᵀ * weylGram n κ * J * F) * Jᵀ := by simp only [Matrix.mul_assoc]
    _ = hookNumber κ' (rankAt n) • 1 := by
        rw [h_gram, h_fock, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h_inv]

/-- The hook number of the dual weight clears denominators. Let `κ'` be `κ` with its column counts
reversed, `κ' τ h = κ τ (|n_τ| - h)` for `1 ≤ h < |n_τ|`, and let `f` be a Borel semi-invariant
polynomial of weight `κ` over a commutative ring `R` (`f ∈ nablaFamily R n κ`). Then
`hookNumber κ' (rankAt n) • f` equals `toPoly n κ ζ = Σ_i (Gζ)_i b_i` for some vector `ζ` of the
Weyl module, where `ζ` has coordinates indexed by `WeylIndexFamily n κ`, `G` is the integer Gram
matrix `weylGram`, `b_i` are the basis minor products `nablaBasis`, and the hook number is the Fock
norm `F(∂)F(0)` of the product `F` of the leading principal `h×h` minors raised to `κ'_τ(h)`. -/
lemma GL.exists_toPoly_eq_hookNumber_dual_smul {R : Type} [CommRing R]
    (hκ : ∀ τ : Φ, ∀ h ∈ Ico 1 (rankAt n τ), κ' τ h = κ τ (rankAt n τ - h))
    {f : MatrixPoly (Sigma n) R} (hf : f ∈ nablaFamily R n κ) :
    ∃ ζ : WeylIndexFamily n κ → R, toPoly n κ ζ = hookNumber κ' (rankAt n) • f := by
  -- With `G B = hookNumber • 1` for the Gram matrix `G` and `c` the coordinates of `f` in
  -- `nablaBasis`, take `ζ = B *ᵥ c`.
  obtain ⟨B, hB⟩ := exists_weylGram_mul_eq_hookNumber_dual_smul hκ
  obtain ⟨c, rfl⟩ : f ∈ (nablaCombination κ).range := range_nablaCombination.ge hf
  refine ⟨B.map (↑) *ᵥ c, ?_⟩
  rw [← nablaCombination_weylGramOver_mulVec, mulVec_mulVec, ← map_mul_intCast, hB]
  simp [Matrix.map_intCast, ← C_mul']

end Duality

/-!
## Integral embedding of a mixed weight into a tensor product with an inverse-transpose twist

The embedding is the product of the multiplication table `New.GL.comulMatrix` of the bases of minor
products and the duality matrix of `New.exists_isDualIsometry`. Here `WeylIndex n κ` is
`WeylIndexFamily (fun _ : Φ ↦ n) κ`, with the same rows `n` at every place.
-/

section MixedCartan

open Finset Matrix Kronecker Fintype «GL»

variable {Φ : Type _} (n : Type _) [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
  (kp km l : Φ → ℕ → ℕ)

/-- The column multiplicity function sending (τ,i) to kp_τ(i) + km_τ(|n|−i), with truncated
subtraction of natural numbers. -/
abbrev mixedWeight (τ : Φ) (i : ℕ) : ℕ := kp τ i + km τ (Fintype.card n - i)

/-- The vector of values of the basis of weight `κ` (`New.weylEval`) at the array over `R` that
has, for every index `τ`, a `1` in row `(τ, a)` and column `p (equivFin n a)` and `0` elsewhere
(`New.permArray`). -/
noncomputable abbrev GL.weylEvalAt (R : Type) [CommRing R] (κ : Φ → ℕ → ℕ)
    (p : Fin (Fintype.card n) → ℕ) : WeylIndex n κ → R :=
  weylEval (R := R) (fun _ : Φ ↦ n) κ (permArray fun (_ : Φ) (a : n) ↦ p (Fintype.equivFin n a))

/-- For rows `n` and weights `kp`, `km` and `l`, the integer matrix `M` embeds the lattice of weight
`l` into the tensor product of those of weights `kp` and `km`: it has an integral left inverse, is
an isometry for the Gram matrices, and over every field of characteristic zero it matches the
evaluation vectors and intertwines the Schur matrices up to a determinant power. -/
structure GL.MixedCartanEmbedding where
  /-- The integer matrix `M` from the basis of weight `l` to the tensor product of the bases of
  weights `kp` and `km`. -/
  matrix : Matrix (WeylIndex n kp × WeylIndex n km) (WeylIndex n l) ℤ
  /-- `M` has an integral left inverse. -/
  hasLeftInv : HasLeftInv matrix
  /-- `M` is an isometry for the Gram matrices: the tensor product of those of `kp` and `km` pulls
  back to that of `l`. -/
  gram_eq :
    matrixᵀ * weylGram (fun _ : Φ ↦ n) kp ⊗ₖ weylGram (fun _ : Φ ↦ n) km * matrix =
      weylGram (fun _ : Φ ↦ n) l
  /-- Over a field of characteristic zero, M ev₁ = ev₁ ⊗ ev_{w₀}: `M` sends the evaluation vector
  `New.GL.weylEvalAt` of weight `l` at the identity to the tensor of that of weight `kp` at the
  identity and that of weight `km` at the reversal w₀. Here `(vecMulVec x y).vec` has the entry
  `x j * y i` at `(i, j)`. -/
  top (R : Type) [Field R] [CharZero R] :
      matrix.map ((↑) : ℤ → R) *ᵥ weylEvalAt n R l Fin.val =
        (vecMulVec (weylEvalAt n R km fun i : Fin (Fintype.card n) ↦ (i.rev : ℕ))
          (weylEvalAt n R kp Fin.val)).vec
  /-- Over a field of characteristic zero, `M` intertwines the Schur matrix of `g` for `l`, twisted
  by ∏_τ det(g_τ)^(-∑_{1 ≤ i < |n|} km τ i), with S_kp(g) ⊗ S_km(g⁻ᵀ). This identity of matrices is
  stated after applying both sides to an arbitrary vector `v`. -/
  intertwines {R : Type} [Field R] [CharZero R] (g : Φ → GL n R)
    (v : WeylIndexFamily (fun _ : Φ ↦ n) l → R) :
      matrix.map ((↑) : ℤ → R) *ᵥ
          weylRep l (fun τ : Φ ↦ -((∑ i ∈ Ico 1 (Fintype.card n), km τ i : ℕ) : ℤ)) g *ᵥ v =
        schur kp (fun τ : Φ ↦ (g τ : Matrix n n R)) ⊗ₖ schur km (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) *ᵥ
          matrix.map ((↑) : ℤ → R) *ᵥ v

/-- For rows `n` and column multiplicities `kp`, `km`, let `mixedWeight n kp km` be the weight with
`kp τ i + km τ (card n - i)` columns of height `i` (truncated subtraction). Then there is an integer
matrix embedding its lattice into the tensor product of the lattices of weights `kp` and `km`, in
the sense of `New.GL.MixedCartanEmbedding`. That is, the matrix has an integral left inverse, is an
isometry for the Gram matrices, and over every field of characteristic zero matches the evaluation
vectors and intertwines the Schur matrices up to a power of the determinant. -/
lemma nonempty_mixedCartanEmbedding :
    Nonempty (MixedCartanEmbedding n kp km (mixedWeight n kp km)) := by
  -- Let `kc` be `km` with reversed columns, so that `mixedWeight n kp km` is `kp + kc`. A witness
  -- is `(1 ⊗ J) * C`: the transposed multiplication matrix `C = comulMatrix` splits the weight
  -- `kp + kc` into `kp` and `kc`, and the duality matrix `J` of `exists_isDualIsometry`
  -- identifies the factor `kc`, up to a power of the determinant, with the factor `km` composed
  -- with `g ↦ g⁻¹ᵀ`.
  let kc : Φ → ℕ → ℕ := fun τ i ↦ km τ (card n - i)
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (WeylIndex n km) (WeylIndex n kc) ℤ,
      IsDualIsometry (rowEquivFin fun _ : Φ ↦ n) J :=
    exists_isDualIsometry _ fun _ _ _ ↦ rfl
  obtain ⟨J', -, h_J'_mul_J⟩ := hJ.exists_inv
  obtain ⟨P, h_P_mul_C⟩ : HasLeftInv (comulMatrix ℤ (fun _ : Φ ↦ n) kp kc) := hasLeftInv_comulMatrix
  -- The witness over a ring `R`; `mulLinearMap R A B` is the matrix product `A * B`.
  let K (R : Type) [CommRing R] :
      Matrix (WeylIndex n kp × WeylIndex n km) (WeylIndex n (kp + kc)) R :=
    mulLinearMap R (kronecker (diagonal 1) (J.map (↑))) (comulMatrix R (fun _ : Φ ↦ n) kp kc)
  -- The entries of `comulMatrix R` and of `J.map` are casts of integers, so `K R` is the cast of
  -- `K ℤ`.
  have hK_map (R : Type) [CommRing R] : (K ℤ).map ((↑) : ℤ → R) = K R := by
    aesop (add simp Matrix.mul_apply) (add simp Matrix.one_apply)
  have h_cast : (Int.cast : ℤ → ℤ) = fun x : ℤ ↦ x := funext fun _ ↦ Int.cast_id
  suffices h_emb : MixedCartanEmbedding n kp km (kp + kc) from ⟨h_emb⟩
  exact
    { matrix := K ℤ
      -- `J' * J = 1` and `P * comulMatrix = 1`.
      hasLeftInv := ⟨mulLinearMap ℤ P (1 ⊗ₖ J'), by
        simp [K, ← (_ ⊗ₖ _).mul_assoc, ← mul_kronecker_mul, h_cast, h_J'_mul_J, h_P_mul_C,
          Matrix.mul_assoc]⟩
      gram_eq := by
        -- `J` is an isometry, and so is `comulMatrix`.
        refine .trans ?_ comulMatrix_isometry
        simp [K, ← (_ ⊗ₖ _).mul_assoc, ← mul_kronecker_mul, ← kroneckerMap_transpose, h_cast,
          ← hJ.gram_eq, Matrix.mul_assoc]
      top R _ _ := by
        -- `comulMatrix` splits the evaluation vector, and `J` reverses the second factor.
        rw [hK_map R]
        simp [K, weylEvalAt, comulMatrix_mulVec_weylEval, ← mulVec_mulVec (weylEval _ _ _),
          hJ.mulVec_weylEval R, kronecker_mulVec_vec, mul_vecMulVec]
      intertwines {R} _ _ g v := by
        -- The equivariance of `J` up to the power of the determinant, then that of `comulMatrix`.
        have hJ_law : schur km (fun τ : Φ ↦ (g τ).val⁻¹ᵀ) * J.map (Int.cast : ℤ → R) =
            (∏ τ : Φ, (g τ).det ^ ∑ i ∈ Ico 1 (card n), (km τ i : ℤ))⁻¹ •
              (J.map (Int.cast : ℤ → R) * schur kc fun τ : Φ ↦ (g τ).val) := by
          simpa [weylRep] using hJ.equivariant g
        rw [hK_map R]
        simp [hJ_law, K, weylRep, ← (_ ⊗ₖ _).mul_assoc, ← mul_kronecker_mul,
          ← comulMatrix_equivariant, kronecker_smul, Matrix.mul_assoc] }

/-- A chosen embedding with the properties `New.GL.MixedCartanEmbedding`, from the lattice of the
weight `New.mixedWeight n kp km`, with `kp τ i + km τ (card n - i)` columns of height `i`, into the
tensor product of the lattices of weights `kp` and `km`. -/
noncomputable def mixedCartan : MixedCartanEmbedding n kp km (mixedWeight n kp km) :=
  (nonempty_mixedCartanEmbedding n kp km).some

end MixedCartan

end New

/-!
## The Cartan product in the mixed Weyl module

A splitting `ε : N ⊕ m ≃ n` of the letters `n` gives a product of a vector of weight `kp` in the
letters `N` and a vector of weight `km` in the letters `m`, with values in the mixed weight.

* `New.Rows.HasColumnsBelow`: `card N ≤ card n`, and the weight has no column of height h with
  `card N ≤ h < card n`.
* `New.Rows.cartanProduct`: the product, moved by a tuple `g` of invertible matrices.
* `New.Rows.mixedCartan_mulVec_cartanProduct`: `New.mixedCartan` sends the product to the tensor
  product of the two factors.
-/

namespace New.Rows

open Finset Matrix Fintype Kronecker Sum «GL»

variable {Φ n N m R L : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ] [Fintype n]
  [Fintype N] [Fintype m] {kp km : Φ → ℕ → ℕ} [NormedField L] [IsUltrametricDist L]

omit [Fintype n] in
/-- Casting an integer matrix product entrywise to `R` and applying it to `v` is applying the
casts of the two factors in turn. -/
lemma _root_.New.map_intCast_mul_mulVec (A : Matrix n m ℤ) (B : Matrix m N ℤ) (v : N → R) :
    (A * B).map (↑) *ᵥ v = A.map (↑) *ᵥ B.map (↑) *ᵥ v := by
  simp [← Int.coe_castRingHom]

/-- A chosen left inverse, with integer entries, of the matrix of `mixedCartan n kp km`. -/
noncomputable def mixedCartanLeftInv {Φ : Type} (n : Type) [Fintype Φ] [DecidableEq Φ] [Fintype n]
    [DecidableEq n] (kp km : Φ → ℕ → ℕ) :
    Matrix (WeylIndex n (mixedWeight n kp km)) (WeylIndex n kp × WeylIndex n km) ℤ :=
  (mixedCartan n kp km).hasLeftInv.choose

/-- `mixedCartan n kp km` embeds the lattice of weight `mixedWeight n kp km` into the tensor product
of the lattices of weights `kp` and `km`. The chosen integer matrix `mixedCartanLeftInv n kp km` is
a left inverse of the matrix of this embedding. -/
lemma mixedCartanLeftInv_mul [DecidableEq n] :
    mixedCartanLeftInv n kp km * (mixedCartan n kp km).matrix = 1 :=
  (mixedCartan n kp km).hasLeftInv.choose_spec

/-- The chosen integral left inverse of `New.mixedCartan` undoes it over any ring. -/
lemma mixedCartanLeftInv_mulVec_mixedCartan_mulVec [DecidableEq n]
    {η : WeylIndex n (mixedWeight n kp km) → R} :
    (mixedCartanLeftInv n kp km).map ((↑) : ℤ → R) *ᵥ
      (mixedCartan n kp km).matrix.map (↑) *ᵥ η = η := by
  rw [← map_intCast_mul_mulVec, mixedCartanLeftInv_mul]
  simp

/-- The Kronecker product `P ⊗ₖ Q` sends the tensor of `a` and `b`, written `(vecMulVec a b)ᵀ.vec`,
to the tensor of `P *ᵥ a` and `Q *ᵥ b`. -/
lemma _root_.Matrix.kronecker_mulVec_vec_transpose_vecMulVec {ι ι' κ κ' S : Type} [CommSemiring S]
    [Fintype ι] [Fintype κ] (P : Matrix ι' ι S) (Q : Matrix κ' κ S) (a : ι → S) (b : κ → S) :
    (P ⊗ₖ Q) *ᵥ (vecMulVec a b)ᵀ.vec = (vecMulVec (P *ᵥ a) (Q *ᵥ b))ᵀ.vec := by
  rw [kronecker_mulVec_vec, transpose_vecMulVec, transpose_vecMulVec, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose]

/-- The Hermitian product of the tensors of `a` and `b` and of `c` and `d`, each written
`(vecMulVec _ _)ᵀ.vec`, is the product of the Hermitian products of `a` with `c` and of `b`
with `d`. -/
lemma _root_.Matrix.star_vec_transpose_vecMulVec_dotProduct {ι κ S : Type} [CommSemiring S]
    [StarRing S] [Fintype ι] [Fintype κ] (a c : ι → S) (b d : κ → S) :
    star (vecMulVec a b)ᵀ.vec ⬝ᵥ (vecMulVec c d)ᵀ.vec = (star a ⬝ᵥ c) * (star b ⬝ᵥ d) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum, Pi.star_apply, vec,
    transpose_apply, vecMulVec_apply, star_mul', mul_mul_mul_comm]

/-- Let `n × N` matrices act on the weight `kp` (`New.FitsRanks`: `card N ≤ card n` and `kp` has no
column of height strictly between the two). Over an ultrametric normed field, the Schur matrix
of such matrices with entries of norm at most `1` does not increase the sup norm. -/
lemma norm_schur_mulVec_le [DecidableEq n] [DecidableEq N]
    (hF : FitsRanks (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp)
    {A : Φ → Matrix n N L} (hA : ∀ (τ : Φ) (i : n) (j : N), ‖A τ i j‖ ≤ 1)
    (v : WeylIndex N kp → L) : ‖schur kp A *ᵥ v‖ ≤ ‖v‖ := by
  -- `A` comes from the valuation ring, hence so does its Schur matrix: its entries have norm `≤ 1`.
  let 𝒪 : Subring L := (NormedField.valuation (K := L)).integer
  let A₀ (τ : Φ) : Matrix n N 𝒪 := fun i j ↦ ⟨A τ i j, hA τ i j⟩
  have h_entry (i : WeylIndex n kp) (j : WeylIndex N kp) : ‖schur kp A i j‖ ≤ 1 := by
    rw [show schur kp A = (schur kp A₀).map 𝒪.subtype from schur_map hF A₀ 𝒪.subtype]
    exact (schur kp A₀ i j).prop
  exact (norm_mulVec_le h_entry v).trans_eq (one_mul ‖v‖)

/-- `New.FitsRanks` holds and `New.schurDetExp` vanishes: `card N ≤ card n`, and `kp τ h = 0` for
every column height `h` with `card N ≤ h < card n`. -/
abbrev HasColumnsBelow {Φ : Type} (n N : Type) [Fintype n] [Fintype N] (kp : Φ → ℕ → ℕ) : Prop :=
  FitsRanks (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp ∧
    schurDetExp (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp = 0

omit [Fintype Φ] [DecidableEq Φ] in
/-- If `HasColumnsBelow n N kp`, then `kp` fits the ranks (`New.FitsRanks`): `card N ≤ card n`,
and `kp` has no column of height strictly between the two. -/
lemma HasColumnsBelow.fitsRanks (hkp : HasColumnsBelow n N kp) :
    FitsRanks (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp :=
  hkp.left

omit [Fintype Φ] [DecidableEq Φ] in
/-- If `HasColumnsBelow n N kp`, then the determinant exponent `New.schurDetExp` of `kp` for
`n × N` matrices is zero. -/
lemma HasColumnsBelow.schurDetExp_eq_zero (hkp : HasColumnsBelow n N kp) :
    schurDetExp (fun _ : Φ ↦ N) (fun _ : Φ ↦ n) kp = 0 :=
  hkp.right

variable [DecidableEq n] [DecidableEq N] [DecidableEq m] (ε : N ⊕ m ≃ n)

/-- The product of a vector of weight `kp` in the letters `N` and a vector of weight `km` in the
letters `m`, for the splitting `ε : N ⊕ m ≃ n` of the letters, moved by `g`: apply the Schur
matrix of the `N`-columns of `g` to the first and that of the `m`-columns of the inverse
transpose of `g` to the second, take the tensor product, and apply the left inverse of
`mixedCartan`. -/
noncomputable def cartanProduct (g : Φ → GL n R) :
    (WeylIndex N kp → R) →ₗ[R] (WeylIndex m km → R) →ₗ[R] WeylIndex n (mixedWeight n kp km) → R :=
  ((vecMulVecBilin R R).compl₁₂ (schur kp fun τ : Φ ↦ (g τ).val.submatrix id (ε ∘ inl)).mulVecLin
      (schur km fun τ : Φ ↦ (g τ)⁻¹.valᵀ.submatrix id (ε ∘ inr)).mulVecLin).compr₂
    (((mixedCartanLeftInv n kp km).map (↑)).mulVecLin ∘ₗ
      LinearMap.pi fun p : WeylIndex n kp × WeylIndex n km ↦ entryLinearMap R R p.1 p.2)

/-- `cartanProduct ε g y η` is the left inverse of `New.mixedCartan` applied to the tensor
product of the Schur images of `y` and `η`. -/
lemma cartanProduct_apply (g : Φ → GL n R) (y : WeylIndex N kp → R) (η : WeylIndex m km → R) :
    cartanProduct ε g y η = (mixedCartanLeftInv n kp km).map (↑) *ᵥ
      (vecMulVec (schur kp (fun τ : Φ ↦ (g τ).val.submatrix id (ε ∘ inl)) *ᵥ y)
        (schur km (fun τ : Φ ↦ (g τ)⁻¹.valᵀ.submatrix id (ε ∘ inr)) *ᵥ η))ᵀ.vec :=
  rfl

/-- For a weight that is `HasColumnsBelow`, the Schur matrices are multiplicative with no
determinant factor: `S(A) S(B) = S(A B)` for `n × N` matrices `A τ` and square matrices `B τ`. -/
lemma HasColumnsBelow.schur_mul_schur (hkp : HasColumnsBelow n N kp) (A : Φ → Matrix n N R)
    (B : Φ → Matrix N N R) : schur kp A * schur kp B = schur kp fun τ : Φ ↦ A τ * B τ := by
  simp [schur_mul_right hkp.fitsRanks, hkp.schurDetExp_eq_zero]

/-- For weights that are `HasColumnsBelow`, a ring homomorphism `f` from `ℂ` to a field `K` of
characteristic zero, applied entrywise, commutes with the product at `g = 1`. -/
lemma map_cartanProduct (hkp : HasColumnsBelow n N kp) (hkm : HasColumnsBelow n m km)
    (ε : N ⊕ m ≃ n) {K : Type} [Field K] [CharZero K] (y : WeylIndex N kp → ℂ)
    (η : WeylIndex m km → ℂ) (f : ℂ →+* K) :
    f ∘ cartanProduct ε 1 y η = cartanProduct ε 1 (f ∘ y) (f ∘ η) := by
  ext p
  simp [cartanProduct, ← mul_inclMatrix, ← map_inclMatrix f, schur_map hkp.fitsRanks,
    schur_map hkm.fitsRanks, dotProduct, mulVec, vecMulVec_apply]

/-- Let `ε : N ⊕ m ≃ n` split the letters. Let `kp` satisfy `HasColumnsBelow n N kp`:
`card N ≤ card n` and `kp` has no columns of height `h` with `card N ≤ h < card n`; let `km`
likewise satisfy `HasColumnsBelow n m km`. Let `K` be a field of characteristic zero, `y` a vector
of weight `kp` in the letters `N` and `η` one of weight `km` in `m`, and take the images of `y` and
`η` under the Schur matrices of `inclMatrix K (ε ∘ inl)` and `inclMatrix K (ε ∘ inr)`. Then the
matrix of the embedding `mixedCartan n kp km` sends `cartanProduct ε 1 y η`, which is its left
inverse applied to the tensor product of these images, back to that tensor product (written
`(vecMulVec _ _)ᵀ.vec`), so the left inverse loses nothing. -/
lemma mixedCartan_mulVec_cartanProduct {Φ n N m : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n]
    [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] {kp km : Φ → ℕ → ℕ}
    (hkp : HasColumnsBelow n N kp) (hkm : HasColumnsBelow n m km)
    (ε : N ⊕ m ≃ n) {K : Type} [Field K] [CharZero K] (y : WeylIndexFamily (fun _ : Φ ↦ N) kp → K)
    (η : WeylIndexFamily (fun _ : Φ ↦ m) km → K) :
    (mixedCartan n kp km).matrix.map (↑) *ᵥ cartanProduct ε 1 y η =
      (vecMulVec (schur kp (fun _ : Φ ↦ inclMatrix K (ε ∘ inl)) *ᵥ y)
        (schur km (fun _ : Φ ↦ inclMatrix K (ε ∘ inr)) *ᵥ η))ᵀ.vec := by
  -- Both sides are bilinear in `(y, η)`; `T` is the right side. By `ext_schur_weylEval` it suffices
  -- to take for `y` and `η` the translates of evaluation vectors by invertible `u` and `w`.
  let T : (WeylIndexFamily (fun _ : Φ ↦ N) kp → K) →ₗ[K] (WeylIndexFamily (fun _ : Φ ↦ m) km → K)
    →ₗ[K]
      WeylIndex n kp × WeylIndex n km → K :=
    ((vecMulVecBilin K K).compl₁₂ (schur kp fun _ : Φ ↦ inclMatrix K (ε ∘ inl)).mulVecLin
      (schur km fun _ : Φ ↦ inclMatrix K (ε ∘ inr)).mulVecLin).compr₂
        (.pi fun p : WeylIndex n kp × WeylIndex n km ↦ entryLinearMap K K p.1 p.2)
  have h_T (y' : WeylIndexFamily (fun _ : Φ ↦ N) kp → K)
    (η' : WeylIndexFamily (fun _ : Φ ↦ m) km → K) :
      T y' η' = (vecMulVec (schur kp (fun _ : Φ ↦ inclMatrix K (ε ∘ inl)) *ᵥ y')
        (schur km (fun _ : Φ ↦ inclMatrix K (ε ∘ inr)) *ᵥ η'))ᵀ.vec :=
    rfl
  suffices h_bilin :
      (cartanProduct ε 1).compr₂ ((mixedCartan n kp km).matrix.map (↑)).mulVecLin = T by
    rw [← h_T]
    exact LinearMap.congr_fun₂ h_bilin y η
  refine ext_schur_weylEval (rowEquivFin fun _ : Φ ↦ N) fun u ↦
    ext_schur_weylEval (rowEquivFin fun _ : Φ ↦ m) fun w ↦ ?_
  set y : WeylIndexFamily (fun _ : Φ ↦ N) kp → K := schur kp (fun τ : Φ ↦ (u τ).val) *ᵥ
    weylEval (fun _ : Φ ↦ N) kp
      (permArray fun (τ : Φ) (i : N) ↦ (rowEquivFin (fun _ : Φ ↦ N) τ i : ℕ)) with hy
  set η : WeylIndexFamily (fun _ : Φ ↦ m) km → K := schur km (fun τ : Φ ↦ (w τ).val) *ᵥ
    weylEval (fun _ : Φ ↦ m) km
      (permArray fun (τ : Φ) (i : m) ↦ (rowEquivFin (fun _ : Φ ↦ m) τ i : ℕ)) with hη
  -- `δ` puts the letters of `N` first, in order, and those of `m` last, in reverse order;
  -- `g τ` is the block matrix of `u τ` and `(w τ)ᵀ⁻¹`, with rows along `ε` and columns along `δ`.
  have h_card : card N + card m = card n := by simp [← card_congr ε]
  let δ : N ⊕ m ≃ n :=
    (((equivFin N).sumCongr ((equivFin m).trans Fin.revPerm)).trans finSumFinEquiv).trans
      ((finCongr h_card).trans (equivFin n).symm)
  have h_unit (τ : Φ) : IsUnit (reindex ε δ (fromBlocks (u τ).val 0 0 (w τ).valᵀ⁻¹)) := by simp
  let g (τ : Φ) : GL n K := (h_unit τ).unit
  -- The tensor is the image under `mixedCartan` of the translate by `g` of the evaluation vector.
  have h_range : T y η = (mixedCartan n kp km).matrix.map (↑) *ᵥ
      weylRep (mixedWeight n kp km) (fun τ : Φ ↦ -∑ i ∈ Ico 1 (card n), km τ i) g *ᵥ
        weylEval (fun _ : Φ ↦ n) (mixedWeight n kp km)
          (permArray fun (_ : Φ) (a : n) ↦ (equivFin n a).val) := by
    rw [MixedCartanEmbedding.intertwines, MixedCartanEmbedding.top]
    -- Each coordinate is a product of minors; compare the entries of the matrices, block by block.
    -- The columns read lie in the block of `N`, or of `m`, because `kp` and `km` are
    -- `HasColumnsBelow`.
    ext
    simp [hy, hη, hkp, hkm, g, T, inclMatrix, ← card_congr ε,
      schur_mulVec_weylEval_of_schurDetExp_eq_zero,
      inv_fromBlocks_zero₂₁_of_isUnit_iff, Matrix.one_apply, vecMulVec_apply, kronecker_mulVec_vec,
      mul_vecMulVec, vecMulVec_mul, vecMul_transpose, weylEvalAt]
    unfold weylEval nablaBasis tableauPoly minor
    simp [RingHom.map_det, Matrix.map]
    -- Each side is the product of the minors of the `N`-block and of the `m`-block, in the two
    -- orders; `congr!` matches them entry by entry, and each entry is closed by the case split on
    -- the block of `ε.symm`.
    refine (mul_comm _ _).trans ?_
    congr!
    all_goals
      simp [← ε.symm_apply_eq, permArray, reindex_equiv δ, δ]
      rcases ε.symm _ with i | i
      · simp
        grind [univ.sum_eq_zero, Fin]
      · simp
        grind [univ.sum_eq_zero, Fin]
  -- At `g = 1` the Schur matrices in `cartanProduct` are those of the inclusions of the letters.
  have h_one : cartanProduct ε 1 y η = (mixedCartanLeftInv n kp km).map (↑) *ᵥ T y η := by
    rw [cartanProduct_apply, h_T]
    simp [inclMatrix]
  -- On the image of `mixedCartan` the left inverse undoes `mixedCartan`.
  calc ((cartanProduct ε 1).compr₂ ((mixedCartan n kp km).matrix.map (↑)).mulVecLin) y η
      = (mixedCartan n kp km).matrix.map (↑) *ᵥ cartanProduct ε 1 y η := rfl
    _ = T y η := by rw [h_one, h_range, mixedCartanLeftInv_mulVec_mixedCartan_mulVec]

/-- Let `ε : N ⊕ m ≃ n` split the letters, suppose `kp` and `km` satisfy `HasColumnsBelow`
(`card N ≤ card n` with `kp τ h = 0` for `card N ≤ h < card n`, likewise for `m`, `km`), and let `K`
be a field of characteristic zero. Take `y` of weight `kp`, `η` of weight `km`, and
`g : Φ → GL n K`. Then `weylRep` of `g` for the weight `mixedWeight n kp km` (column multiplicities
`kp τ i + km τ (card n - i)`), twisted by `∏_τ det(g_τ)^(-∑_{1 ≤ i < card n} km τ i)` and applied to
`cartanProduct ε 1 y η`, equals `cartanProduct ε g y η`, where the Schur matrices of the `N`-columns
of `g` and of the `m`-columns of `g⁻ᵀ` first act on `y` and `η`. -/
lemma weylRep_mulVec_cartanProduct (hkp : HasColumnsBelow n N kp) (hkm : HasColumnsBelow n m km)
    (ε : N ⊕ m ≃ n) {K : Type} [Field K] [CharZero K] (y : WeylIndex N kp → K)
    (η : WeylIndex m km → K) (g : Φ → GL n K) :
    weylRep (mixedWeight n kp km) (fun τ : Φ ↦ -∑ i ∈ Ico 1 (Fintype.card n), km τ i)
        g *ᵥ cartanProduct ε 1 y η = cartanProduct ε g y η := by
  -- `MixedCartanEmbedding.intertwines` moves `g` across `mixedCartan`, and
  -- `mixedCartan_mulVec_cartanProduct` computes the vector it then acts on.
  have h_image : (mixedCartan n kp km).matrix.map (↑) *ᵥ weylRep (mixedWeight n kp km)
      (fun τ : Φ ↦ -∑ i ∈ Ico 1 (card n), km τ i) g *ᵥ cartanProduct ε 1 y η =
        (vecMulVec (schur kp (fun τ : Φ ↦ (g τ).val.submatrix id (ε ∘ inl)) *ᵥ y)
          (schur km (fun τ : Φ ↦ (g τ)⁻¹.valᵀ.submatrix id (ε ∘ inr)) *ᵥ η))ᵀ.vec := by
    calc _ = schur kp (fun τ : Φ ↦ (g τ).val) ⊗ₖ schur km (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) *ᵥ
            (mixedCartan n kp km).matrix.map (↑) *ᵥ cartanProduct ε 1 y η := by
          simpa using (mixedCartan n kp km).intertwines g (cartanProduct ε 1 y η)
      _ = (vecMulVec
            (schur kp (fun τ : Φ ↦ (g τ).val) *ᵥ schur kp (fun _ : Φ ↦ inclMatrix K (ε ∘ inl)) *ᵥ y)
            (schur km (fun τ : Φ ↦ (g τ)⁻¹.valᵀ) *ᵥ
              schur km (fun _ : Φ ↦ inclMatrix K (ε ∘ inr)) *ᵥ η))ᵀ.vec := by
          rw [mixedCartan_mulVec_cartanProduct hkp hkm, kronecker_mulVec_vec_transpose_vecMulVec]
      _ = _ := by
          -- `S(g) S(ι) = S(g ι)`, and `g ι` is the block of columns of `g` picked by the inclusion.
          simp only [mulVec_mulVec, ← schur_mul_left hkp.fitsRanks, ← schur_mul_left hkm.fitsRanks,
            mul_inclMatrix]
  rw [cartanProduct_apply ε g, ← h_image, mixedCartanLeftInv_mulVec_mixedCartan_mulVec]

/-- Let ε : N ⊕ m ≃ n split the letters, and let `kp`, `km` satisfy `HasColumnsBelow`: card N, card
m ≤ card n, and there are no columns of height from card N (resp. card m) up to below card n. Then
for y, η of weights kp, km, the squared Gram norm `New.weylNormSq` of their product
`cartanProduct ε 1 y η` at g = 1 is `weylNormSq y * weylNormSq η`. -/
lemma weylNormSq_cartanProduct (hkp : HasColumnsBelow n N kp) (hkm : HasColumnsBelow n m km)
    (ε : N ⊕ m ≃ n) (y : WeylIndex N kp → ℂ) (η : WeylIndex m km → ℂ) :
    weylNormSq (cartanProduct ε 1 y η) = weylNormSq y * weylNormSq η := by
  -- `mixedCartan` is an isometry (`gram_eq`) that sends the product to the tensor of the images
  -- `a` of `y` and `b` of `η` (`mixedCartan_mulVec_cartanProduct`). The Gram form of the tensor
  -- product factors, and the inclusions of the letters keep each squared norm.
  let c : WeylIndex n (mixedWeight n kp km) → ℂ := cartanProduct ε 1 y η
  let G : Matrix (WeylIndex n kp × WeylIndex n km) (WeylIndex n kp × WeylIndex n km) ℂ :=
    (weylGram (fun _ : Φ ↦ n) kp).map (↑) ⊗ₖ (weylGram (fun _ : Φ ↦ n) km).map (↑)
  let M : Matrix (WeylIndex n kp × WeylIndex n km) (WeylIndex n (mixedWeight n kp km)) ℂ :=
    (mixedCartan n kp km).matrix.map (↑)
  let a : WeylIndex n kp → ℂ := schur kp (fun _ : Φ ↦ inclMatrix ℂ (ε ∘ inl)) *ᵥ y
  let b : WeylIndex n km → ℂ := schur km (fun _ : Φ ↦ inclMatrix ℂ (ε ∘ inr)) *ᵥ η
  have h_gram : (weylGram (fun _ : Φ ↦ n) (mixedWeight n kp km)).map (↑) = Mᴴ * G * M := by
    rw [← (mixedCartan n kp km).gram_eq]
    ext i j
    simp [M, G, Matrix.mul_apply]
  -- An inclusion `ι` of letters has `ιᴴ ι = 1`, so `S(ι)ᴴ G S(ι) = G S(ιᴴ ι) = G`.
  have h_norm {k : Type} [Fintype k] [DecidableEq k] {κ : Φ → ℕ → ℕ} (hκ : HasColumnsBelow n k κ)
      {f : k → n} (hf : f.Injective) (v : WeylIndex k κ → ℂ) :
      weylNormSq (schur κ (fun _ : Φ ↦ inclMatrix ℂ f) *ᵥ v) = weylNormSq v := by
    have h_incl : (inclMatrix ℂ f)ᴴ * inclMatrix ℂ f = 1 := by
      ext i j
      simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply, hf.eq_iff, eq_comm]
    simp [weylNormSq, star_mulVec_dotProduct, schur_conjTranspose_weylGram_schur hκ.fitsRanks,
      hκ.schurDetExp_eq_zero, h_incl, schur_one]
  calc weylNormSq c
      = (star c ⬝ᵥ (Mᴴ * G * M) *ᵥ c).re := by rw [weylNormSq, h_gram]
    _ = (star (M *ᵥ c) ⬝ᵥ G *ᵥ M *ᵥ c).re := by
        simp only [star_mulVec_dotProduct, mulVec_mulVec, Matrix.mul_assoc]
    _ = (star (vecMulVec a b)ᵀ.vec ⬝ᵥ G *ᵥ (vecMulVec a b)ᵀ.vec).re := by
        rw [mixedCartan_mulVec_cartanProduct hkp hkm]
    _ = weylNormSq a * weylNormSq b := by
        rw [kronecker_mulVec_vec_transpose_vecMulVec, star_vec_transpose_vecMulVec_dotProduct,
          ← coe_weylNormSq, ← coe_weylNormSq, ← Complex.ofReal_mul, Complex.ofReal_re]
    _ = weylNormSq y * weylNormSq η := by
        rw [h_norm hkp (ε.injective.comp inl_injective),
          h_norm hkm (ε.injective.comp inr_injective)]

end New.Rows

/-!
## The invariant integral pairing of opposite weights

`New.IsHCParam κ e l` says that `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`.
`New.ofAlgForm` passes from vector-valued algebraic forms to functions on the adelic group.
-/

section DualWeights

open NumberField Matrix Finset Fintype

namespace New

section Parameter

variable {Φ n : Type} [Fintype Φ] [Fintype n] {κ κ' : Φ → ℕ → ℕ} {e e' : Φ → ℤ} {l : Φ → n → ℤ}

/-- In rank `N`, for `p + 1 < N`, entries `p` and `p + 1` of the parameter `New.hcParameter`
differ by twice the number `κ w (p + 1)` of columns of height `p + 1`, plus two. -/
lemma hcParameter_sub_succ {N p : ℕ} (w : Φ) (hp : p + 1 < N) :
    hcParameter κ e N w p - hcParameter κ e N w (p + 1) = 2 * κ w (p + 1) + 2 := by
  classical
  have h_row : diagramWeight (fun _ ↦ N) κ (w, p) =
      diagramWeight (fun _ ↦ N) κ (w, p + 1) + κ w (p + 1) := by
    rw [GL.diagramWeight_eq_succ_add, ite_eq_left hp]
  simp only [hcParameter, h_row]
  push_cast
  ring

/-- If `l` and `-l` list the parameters (`New.IsHCParam`) of `(κ, e)` and `(κ', e')`, then each
parameter is the negative of the other read backwards: for `p + q + 1 = card n`, entry `p` of the
parameter of `(κ', e')` is minus entry `q` of that of `(κ, e)`. -/
lemma IsHCParam.hcParameter_rev (hl : IsHCParam κ e l) (hl_neg : IsHCParam κ' e' (-l)) (w : Φ)
    {p q : ℕ} (hpq : p + q + 1 = card n) :
    hcParameter κ' e' (card n) w p = -hcParameter κ e (card n) w q := by
  classical
  -- Entry `q` of the parameter of `(κ, e)` sits at the index `i` of position `q` for `l`; for
  -- `-l` that index has the reversed position `p`.
  obtain ⟨f, hf⟩ : ∃ f : n ≃ Fin (card n), ∀ a : n,
      decreasingPosition (l w) a = f a ∧ decreasingPosition (-l w) a = (f a).rev :=
    exists_equiv_decreasingPosition (hl w).left
  obtain ⟨i, hi_pos, hi_val, -⟩ : ∃ i : n, decreasingPosition (l w) i = q ∧
      l w i = hcParameter κ e (card n) w q ∧ ∀ x < l w i, q < #{k : n | x < l w k} :=
    hl.exists_decreasingPosition_eq w (by omega)
  obtain ⟨hf_pos, hf_rev⟩ := hf i
  have hi_rev : decreasingPosition (-l w) i = p := by
    rw [hf_rev, Fin.val_rev, ← hf_pos, hi_pos]
    omega
  rw [← hi_val, ← hi_rev]
  exact (hl_neg.eq_hcParameter w i).symm

/-- If `l` and `-l` list the parameters of `(κ, e)` and `(κ', e')`, the diagrams are dual: for
`1 ≤ j < card n`, `κ` has as many columns of height `j` as `κ'` has of height `card n - j`. -/
lemma IsHCParam.columns_eq_of_neg (hl : IsHCParam κ e l) (hl_neg : IsHCParam κ' e' (-l)) (w : Φ)
    {j : ℕ} (hj : j ∈ Ico 1 (card n)) : κ w j = κ' w (card n - j) := by
  obtain ⟨hj_pos, hj_lt⟩ := mem_Ico.mp hj
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = q + 1 := ⟨j - 1, by omega⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, card n - (q + 1) = p + 1 := ⟨card n - (q + 1) - 1, by omega⟩
  have h_step : hcParameter κ e (card n) w q - hcParameter κ e (card n) w (q + 1) =
      2 * κ w (q + 1) + 2 := hcParameter_sub_succ w hj_lt
  have h_step' : hcParameter κ' e' (card n) w p - hcParameter κ' e' (card n) w (p + 1) =
      2 * κ' w (p + 1) + 2 := hcParameter_sub_succ w (by omega)
  -- Both entries of the parameter of `(κ', e')` are minus the entries of that of `(κ, e)`, read
  -- backwards.
  have h_rev_p : hcParameter κ' e' (card n) w p = -hcParameter κ e (card n) w (q + 1) :=
    hl.hcParameter_rev hl_neg w (by omega)
  have h_rev_succ : hcParameter κ' e' (card n) w (p + 1) = -hcParameter κ e (card n) w q :=
    hl.hcParameter_rev hl_neg w (by omega)
  rw [hp]
  omega

/-- If `l` and `-l` list the parameters of `(κ, e)` and `(κ', e')`, the determinant exponents
add up to minus the length of the first row of `κ'`: `e' w + e w = -∑_{1 ≤ j < card n} κ' w j`. -/
lemma IsHCParam.add_eq_neg_sum_of_neg [Nonempty n] (hl : IsHCParam κ e l)
    (hl_neg : IsHCParam κ' e' (-l)) (w : Φ) : e' w + e w = -∑ j ∈ Ico 1 (card n), (κ' w j : ℤ) := by
  -- Compare the first entry of the parameter of `-l` with the last entry of that of `l`.
  obtain ⟨q, hq⟩ : ∃ q : ℕ, card n = q + 1 := Nat.exists_eq_succ_of_ne_zero card_ne_zero
  have h_first : diagramWeight (fun _ ↦ card n) κ' (w, 0) = ∑ j ∈ Ico 1 (card n), κ' w j := by
    simp [diagramWeight_apply, ← Ico_add_one_left_eq_Ioo]
  have h_last : diagramWeight (fun _ ↦ card n) κ (w, q) = 0 := by
    simp [diagramWeight_apply, ← Ico_add_one_left_eq_Ioo, hq]
  have h_rev : hcParameter κ' e' (card n) w 0 = -hcParameter κ e (card n) w q :=
    hl.hcParameter_rev hl_neg w (by omega)
  simp only [hcParameter, h_first, h_last, Nat.cast_sum] at h_rev
  omega

end Parameter

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ κ' : InfinitePlace E → ℕ → ℕ} {e e' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ}

variable (κ κ' e e' l) in
/-- The pairing `v' ⬝ᵥ A *ᵥ v` of the integer matrix `A` is a duality between the weights
`(κ', e')` and `(κ, e)`, normalised at the highest vector of `l`. -/
structure IsDualPairing (A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ) : Prop where
  /-- The pairing is invariant under `GL n` at all places, over every field of characteristic
  zero. -/
  invariant (R : Type) [Field R] [CharZero R] (g : InfinitePlace E → GL n R)
    (v' : WeylIndex n κ' → R) (v : WeylIndex n κ → R) :
    weylRep κ' e' g *ᵥ v' ⬝ᵥ A.map (↑) *ᵥ weylRep κ e g *ᵥ v = v' ⬝ᵥ A.map (↑) *ᵥ v
  /-- The function of a form of weight `(κ', e')` is the pairing of its value with a translate of
  the highest vector of `l`. Here the pairing is written as a bilinear map; see
  `New.IsDualPairing.ofAlgForm_apply`. -/
  ofAlgForm_eq_bilin (s : n → ℤˣ) (η : AlgForm n κ' e') (x : GInf E s) (g : Gf E n) :
    ofAlgForm (-l) s η (x, g) = (dotProductBilin ℂ ℂ).compl₂ (A.map (↑)).mulVecLin (η.val g)
      (conjWeylRep κ e x (highestVector κ l))
  /-- `A` has an integral left inverse up to the hook number of `κ'`. -/
  exists_mul_eq_hookNumber :
    ∃ C : Matrix (WeylIndex n κ) (WeylIndex n κ') ℤ, ∀ v : WeylIndex n κ → ℂ,
      C.map (↑) *ᵥ A.map (↑) *ᵥ v = (hookNumber κ' (rankAt fun _ ↦ n) : ℂ) • v
  /-- Pairing with `v` is the Hermitian product with a vector of the same norm as `v`. -/
  exists_eq_gramForm (v : WeylIndex n κ → ℂ) :
    ∃ v' : WeylIndex n κ' → ℂ, weylNormSq v' = weylNormSq v ∧
      ∀ u : WeylIndex n κ' → ℂ, u ⬝ᵥ A.map (↑) *ᵥ v = gramForm v' u

lemma IsDualPairing.ofAlgForm_apply {A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ}
    (hA : IsDualPairing κ κ' e e' l A) (s : n → ℤˣ) (η : AlgForm n κ' e') (x : GInf E s)
    (g : Gf E n) :
    ofAlgForm (-l) s η (x, g) = η.val g ⬝ᵥ A.map (↑) *ᵥ conjWeylRep κ e x (highestVector κ l) :=
  hA.ofAlgForm_eq_bilin s η x g

/-- Let `l` list twice the Harish-Chandra parameter of `(κ, e)`, and `-l` that of `(κ', e')`, in the
sense of `New.IsHCParam`: at each place the entries are distinct values of `hcParameter` at
positions `< card n`. Then some integer matrix `A` makes `v' ⬝ᵥ A *ᵥ v` a duality between the
weights `(κ', e')` and `(κ, e)`, normalised at the highest vector of `l` (`New.IsDualPairing`). It
does so invariantly, computing `New.ofAlgForm` at `-l`, invertibly up to the hook number, and
isometrically. -/
lemma exists_isDualPairing_of_isHCParam [Nonempty n] (hl : IsHCParam κ e l)
    (hl_neg : IsHCParam κ' e' (-l)) :
    ∃ A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ, IsDualPairing κ κ' e e' l A := by
  -- Numbering the indices by decreasing `l` numbers them backwards for `-l`, so `κ'` is dual to
  -- `κ`. The pairing is `A = G * J`, with `G` the Gram matrix and `J` the duality of frames.
  have h_enum (w : InfinitePlace E) : ∃ f : n ≃ Fin (card n), ∀ a : n,
      decreasingPosition (l w) a = f a ∧ decreasingPosition (-l w) a = (f a).rev :=
    exists_equiv_decreasingPosition (hl w).left
  choose p hp using h_enum
  -- `J` is a unimodular isometry, and over a field it matches the evaluation vectors at the two
  -- numberings and intertwines `g` with its inverse transpose.
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ, GL.IsDualIsometry p J :=
    exists_isDualIsometry p (hl.columns_eq_of_neg hl_neg)
  obtain ⟨J', -, h_left_inv⟩ := hJ.exists_inv
  let G : Matrix (WeylIndex n κ') (WeylIndex n κ') ℤ := weylGram (fun _ ↦ n) κ'
  let A : Matrix (WeylIndex n κ') (WeylIndex n κ) ℤ := G * J
  have h_inv (R : Type) [Field R] [CharZero R] (g : InfinitePlace E → GL n R)
      (v' : WeylIndex n κ' → R) (v : WeylIndex n κ → R) :
      weylRep κ' e' g *ᵥ v' ⬝ᵥ A.map (↑) *ᵥ weylRep κ e g *ᵥ v = v' ⬝ᵥ A.map (↑) *ᵥ v := by
    -- The determinant power in the duality is `e' + e`.
    let j : Matrix (WeylIndex n κ') (WeylIndex n κ) R := J.map (↑)
    have h_dual : schur κ' (fun τ ↦ (g τ)⁻¹.valᵀ) * j = j * weylRep κ (fun τ ↦ e' τ + e τ) g := by
      simpa only [hl.add_eq_neg_sum_of_neg hl_neg, ← Nat.cast_sum] using hJ.equivariant g
    -- Move the determinant powers to the side of the inverse transpose.
    have h_schur : (∏ τ, (g τ).det ^ e τ)⁻¹ • (∏ τ, (g τ).det ^ e' τ)⁻¹ •
        (schur κ' (fun τ ↦ (g τ)⁻¹.valᵀ) * j) = j * schur κ fun τ ↦ (g τ).val := by
      simpa [weylRep, ← inv_smul_eq_iff, mul_smul, _root_.zpow_add, prod_mul_distrib] using h_dual
    -- Move `schur κ' g` across `G` by `weylGramOver_mul_schur`; it cancels the inverse transpose.
    rw [map_intCast_mul_mulVec, map_intCast_mul_mulVec]
    change weylRep κ' e' g *ᵥ v' ⬝ᵥ weylGramOver *ᵥ j *ᵥ weylRep κ e g *ᵥ v =
      v' ⬝ᵥ weylGramOver *ᵥ j *ᵥ v
    simp [weylRep, weylGramOver_mul_schur, dotProduct_mulVec, vecMul_mulVec,
      ← transpose_mul, ← h_schur, ← Matrix.mul_assoc]
  -- Pairing with `A *ᵥ v` is the Hermitian product with `star (J *ᵥ v)`, as `G` is symmetric.
  have h_pair (v : WeylIndex n κ → ℂ) (u : WeylIndex n κ' → ℂ) :
      u ⬝ᵥ A.map (↑) *ᵥ v = gramForm (star (J.map (↑) *ᵥ v)) u := by
    rw [map_intCast_mul_mulVec, gramForm_apply, star_star, ← dotProduct_transpose_mulVec,
      weylGram_isSymm.map]
  refine ⟨A, h_inv, fun s η x g ↦ ?ofAlgForm, ?left_inverse,
    fun v ↦ ⟨star (J.map (↑) *ᵥ v), ?norm, h_pair v⟩⟩
  case ofAlgForm =>
    calc ofAlgForm (-l) s η (x, g)
      _ = conjWeylRep κ' e' x⁻¹ (η.val g) ⬝ᵥ A.map (↑) *ᵥ highestVector κ l := by
        -- `J` sends the highest vector of `l` to the highest vector of `-l`.
        rw [algFormCoeff_apply, ← star_highestVector]
        simp [hp, h_pair, hJ.mulVec_weylEval, highestVector]
      _ = conjWeylRep κ' e' x (conjWeylRep κ' e' x⁻¹ (η.val g)) ⬝ᵥ
            A.map (↑) *ᵥ conjWeylRep κ e x (highestVector κ l) := (h_inv ℂ ..).symm
      _ = η.val g ⬝ᵥ A.map (↑) *ᵥ conjWeylRep κ e x (highestVector κ l) := by simp
  case left_inverse =>
    -- The matrix `F` of Fock pairings inverts `G` up to the hook number, and `J'` inverts `J`.
    let F : Matrix (WeylIndex n κ') (WeylIndex n κ') ℤ := of fun i j ↦
      fockPairing ℤ (nablaBasis ℤ (fun _ ↦ n) κ' i) (nablaBasis ℤ (fun _ ↦ n) κ' j)
    have h_fock : Fᵀ * G = hookNumber κ' (rankAt fun _ ↦ n) • 1 :=
      transpose_injective (by simp [F, G, weylGram_isSymm.eq, weylGram_mul_fockPairing])
    have h_left : J' * Fᵀ * A = hookNumber κ' (rankAt fun _ ↦ n) • 1 := by
      rw [Matrix.mul_assoc, ← Fᵀ.mul_assoc, h_fock, smul_mul, Matrix.one_mul, J'.mul_smul,
        h_left_inv]
    refine ⟨J' * Fᵀ, fun v ↦ ?_⟩
    rw [← map_intCast_mul_mulVec, h_left]
    simp [← diagonal_intCast]
  case norm =>
    -- Both squared norms are the real part of `star v ⬝ᵥ Jᵀ G J *ᵥ v`, as `J` is an isometry.
    calc weylNormSq (star (J.map (↑) *ᵥ v))
      _ = (star (J.map (↑) *ᵥ v) ⬝ᵥ A.map (↑) *ᵥ v).re := by rw [h_pair, gramForm_apply, weylNormSq]
      _ = weylNormSq v := by
        simp only [weylNormSq, ← hJ.gram_eq, A, G, map_intCast_mul_mulVec]
        -- `J` has integer entries, so `star (J *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ Jᵀ *ᵥ w`.
        simp [star_mulVec_dotProduct, conjTranspose, transpose_map, Function.comp_def]

end New

end DualWeights

end GrhPort0

-- New.UpperBound.Objects.AuxiliaryPair
section GrhPort1

/-!
# Descent pairs: descent data for theta lifts to definite unitary groups

This file sets up the theta lift from U(W), with W of rank r, to the definite group U(V), with
V = `New.stdSpace` of rank n > r, and the descent from V to W. One structure, `New.DescentPair`,
holds the data: the places of the level, the space W, an embedding of the indices of its basis into
those of V, a numbering of its basis vectors, the numbers of columns k⁺ and k⁻, and a character of
U(1)(𝔸) with its weight and tame part. The level sits at two finite families of split places
(`New.LevelPlaces`): M, the chosen places `chosenPlace`, and Q, the places `twistPlace` of the
twist. The residue field at w is k_w = `New.ResField w`. The finite datum Ψ_bl ⊗ vac is a vector of
the Weil representation `New.pairWeil` on `Hom(W, V)`: the block datum Ψ_bl, a function of the
reductions of a matrix at M and Q, with the vacuum at the other finite places.

For a descent pair `O`, the character of the descent datum is `O.u1Char`, with weight `O.weight` and
tame part `O.tamePart`. The highest weight of the forms on V is `(O.columnCount, O.detExp)`, given
by numbers of columns. Vectors of the representation of this weight are written ξ, and forms on V
are written Ξ.

## Main definitions and results

* `New.DescentPair`: the data of a descent pair; `New.DescentPair.FormV`: its forms on V, with the
  action `New.DescentPair.formAction` of ∏_M GL_r and the Hecke polynomial
  `New.DescentPair.heckePolyOnForms`.
* `New.DescentPair.fockPoly`, `New.DescentPair.blockDatum`, `New.DescentPair.conjKernel`,
  `New.DescentPair.normalizedDescent`: the Fock polynomial of a vector, the finite datum Ψ_bl ⊗ vac,
  the conjugate theta kernel as a linear form on weight vectors, and the normalized descent from
  forms on V to functions on U(W)(𝔸).
* `New.DescentPair.blockDatum_eq_sum_modDatum`: Ψ_bl ⊗ vac is the sum of the translates of Ψ¹ ⊗ vac,
  with Ψ¹ = `New.DescentPair.identityBlockIndicator`, by lifts (`New.LevelPlaces.twistResidueLift`)
  of the inverses of the elements of `∏ GL(k_w)` over `Q` (`New.LevelPlaces.TwistGL`).
* `New.DescentPair.paramV`, `New.DescentPair.isHCParam_paramV`: the doubled parameter `l'` of the
  weight of forms on `V`.
* `New.DescentPair.FitsParams`: the data of a descent pair `O` are those of a parameter `l` on `W`
  and `l'` on `V`.
* `New.DescentPair.FitsParams.exists_isJointHarmonic`, `New.DescentPair.FitsParams.isEdge`: then the
  polynomial of the highest vector is a product of joint harmonics (staircases of minors), so it is
  an edge from `l` to `l'`.
* `New.DescentPair.normalizedDescent_eq_smul_star_lift_swap`: the normalized descent
  `New.DescentPair.normalizedDescent`, defined by a class sum, is a multiple of the descent by the
  datum of the highest vector, the conjugate of the transposed lift (`New.Space.lift` from `V` to
  `W`) of the conjugate form.

Notions from other files:
* `New.levelOf w H`: the subgroup of K₀ = `New.stdLevel` of the elements whose reductions at the
  places `w i` form an element of H.
* `New.levelSpace π K χ`: the vectors on which each k in K acts through π by the scalar χ(k).
* `New.HasHeckePolynomial π hw p y`: y is spherical at the split place w, and the Hecke polynomial
  at T acts on it by p(T).
* `New.IsJointHarmonic`: a nonzero polynomial that is highest, of the lowest K-types, for the row
  and the column actions and harmonic in both directions.

## Relation to the literature

See `Lib.Adelic.Unitary.CongruenceLevels` for sources.
-/

noncomputable section

namespace New

/-!
## Descent pairs, their level and their lifts

Block 0 is the image of the embedding r ↪ n, block 1 the rest (`New.rangeParabolic`).

* `New.DescentPair.HasLiftHeckePolynomial`: a form on V has the Hecke polynomials of a lift of a
  given eigensystem.
-/

section DescentPair

open Matrix NumberField ComplexConjugate Fintype Subgroup Space WeilData Rows Sum

section

variable {E r n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] (S : LevelPlaces E) (u : r ↪ n)

/-- The finite group given by the product over the M-places w of GL_r of the residue field at w. -/
abbrev LevelPlaces.ChosenGL (r : Type) [Fintype r] [DecidableEq r] : Type :=
  ∀ i : S.ChosenIndex, GL r (ResField (S.chosenPlace i))

/-! ### Levels at the places of M and Q -/

-- Two spellings of one place are compared without unfolding its ring of integers.
attribute [local irreducible] IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers

/-- The homomorphism sending (g_w) in ∏_M GL_r(k_w) to the family equal to diag(g_w, 1) at the
places of M and 1 at those of Q. -/
def firstBlockHom :
    S.ChosenGL r →* ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)) :=
  MonoidHom.pi fun
    | .inl i => (extendGL u).comp (Pi.evalMonoidHom _ i)
    | .inr _ => 1

/-- At a place w of M the component of `firstBlockHom S u g` is diag(g_w, 1). -/
lemma firstBlockHom_apply_inl (g : S.ChosenGL r) (i : S.ChosenIndex) :
    firstBlockHom S u g (inl i) = extendGL (R := ResField (S.placeAt (inl i))) u (g i) := rfl

/-- At a place of Q the component of `firstBlockHom S u g` is 1. -/
lemma firstBlockHom_apply_inr (g : S.ChosenGL r) (i : S.TwistIndex) :
    firstBlockHom S u g (inr i) = 1 := rfl

/-- The group of families in GL_n(k_w) that at the places of M fix the basis vectors indexed by u,
and at the places of Q preserve the span of the other basis vectors. -/
def descentResidueLevel : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex,
  GL n (ResField (S.placeAt i))) :=
  pi Set.univ fun
    | .inl i => MulAction.stabilizer (GL n (ResField (S.placeAt (inl i))))
        (inclMatrix (ResField (S.placeAt (inl i))) u).col
    | .inr _ => rangeParabolic u

omit [Fintype r] [DecidableEq r] in
/-- A family `g` lies in `New.descentResidueLevel S u` if and only if two conditions hold. First, at
each chosen place (`S.ChosenIndex`) it fixes the n × r inclusion matrix of `u`, whose columns are
the basis vectors indexed by `u`. Second, at each place of the twist (`S.TwistIndex`) it lies in the
opposite parabolic `New.rangeParabolic u`. -/
lemma mem_descentResidueLevel_iff {g : ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField
  (S.placeAt i))} :
    g ∈ descentResidueLevel S u ↔
      (∀ i : S.ChosenIndex, (g (inl i)).val * inclMatrix (ResField (S.placeAt (inl i))) u =
        inclMatrix (ResField (S.placeAt (inl i))) u) ∧
      ∀ i : S.TwistIndex, g (inr i) ∈ rangeParabolic u := by
  simp only [descentResidueLevel, mem_pi, Set.mem_univ, true_implies, Sum.forall,
    mem_stabilizer_col_iff]

/-- Conjugation by `firstBlockHom S u s` does not change the components of `x` at the places of the
twist, indexed by `S.TwistIndex`. -/
lemma firstBlockHom_conj_apply_inr (s : S.ChosenGL r)
    (x : ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i))) (i : S.TwistIndex) :
    ((firstBlockHom S u s)⁻¹ * x * firstBlockHom S u s) (inr i) = x (inr i) := by
  rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, firstBlockHom_apply_inr, inv_one, one_mul, mul_one]

/-- Conjugation by an element of the image of `New.firstBlockHom`, that is, by diag(s_w, 1) at the
places w of M (indexed by `S.ChosenIndex`) and 1 at those of Q (indexed by `S.TwistIndex`), maps
the level `New.descentResidueLevel` into itself. -/
lemma firstBlockHom_conj_mem_descentResidueLevel (s : S.ChosenGL r)
    {x : ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i))}
    (hx : x ∈ descentResidueLevel S u) :
    (firstBlockHom S u s)⁻¹ * x * firstBlockHom S u s ∈ descentResidueLevel S u := by
  obtain ⟨h_fix, h_parabolic⟩ := (mem_descentResidueLevel_iff S u).1 hx
  refine (mem_descentResidueLevel_iff S u).2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · -- With `d = diag(t, 1)` and `e` the inclusion matrix, `d * e = e * t`, so `x` fixes `d * e`.
    let t : GL r (ResField (S.placeAt (inl i))) := s i
    let d : GL n (ResField (S.placeAt (inl i))) := extendGL u t
    let e : Matrix n r (ResField (S.placeAt (inl i))) := inclMatrix _ u
    have h_block : d.val * e = e * t.val := extendGL_mul_inclMatrix u t
    have h_fix_block : (x (inl i)).val * (d.val * e) = d.val * e := by
      rw [h_block, ← Matrix.mul_assoc, h_fix i]
    have h_apply : ((firstBlockHom S u s)⁻¹ * x * firstBlockHom S u s) (inl i) =
        d⁻¹ * x (inl i) * d := rfl
    rw [h_apply, Units.val_mul, Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc, h_fix_block,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · simpa only [firstBlockHom_conj_apply_inr] using h_parabolic i

end

variable (E r n : Type) [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  [WeilData E]

/-! ### Descent pairs and their forms on V -/

/-- A descent pair: places M and Q, a space W of rank r with an index `numbering` on its basis
vectors, an embedding of indices into n > r, column multiplicities k⁺ and k⁻, and a character
μ = `u1Char` whose tame part is trivial off M and Q. -/
structure DescentPair extends LevelPlaces E where
  /-- The signs of the basis vectors of `W` at the infinite places. -/
  signs : r → ℤˣ
  /-- The hermitian space `W` of rank `r` with the given signs, as a `New.Space`. -/
  W : Space E r signs
  /-- The embedding of the index set of the basis of `W` in that of `V = I_n`. -/
  incl : r ↪ n
  /-- An index for each basis vector of `W`; under `New.DescentPair.FitsParams` it numbers the
  vectors within each sign. -/
  numbering : r → ℕ
  /-- k⁺: the number of columns of height `i` of the partition at `τ` for the sign `1`, as a
  function of `τ` and `i`. -/
  colsPlus : InfinitePlace E → ℕ → ℕ
  /-- k⁻: the number of columns of height `i` of the partition at `τ` for the sign `-1`, as a
  function of `τ` and `i`. -/
  colsMinus : InfinitePlace E → ℕ → ℕ
  /-- The character μ of `U(1)(𝔸)`, trivial on rational points. -/
  u1Char : AutChar E
  /-- The weight of `u1Char`, an integer for each infinite place. -/
  weight : InfinitePlace E → ℤ
  /-- The tame part of `u1Char`, a character ψ_w of the residue field for each finite place w. -/
  tamePart : ∀ w : FinPlace E, MulChar (ResField w) ℂ
  /-- The character `u1Char` has weight `weight` and tame part `tamePart`. -/
  hasWeight : u1Char.HasWeight weight tamePart
  /-- The tame part is trivial at every place other than the chosen places of `M` and `Q`. -/
  tame_eq_one : ∀ w : FinPlace E, w ∉ toLevelPlaces.places → tamePart w = 1
  /-- `W` has smaller rank than `V`: `r < n`. -/
  rank_lt : card r < card n

namespace DescentPair

attribute [instance] hasWeight

variable {E r n} (O : DescentPair E r n)

/-- The level of the descent pair: the elements of K₀ whose reductions modulo the places of M fix
the basis vectors indexed by `incl`, and whose reductions modulo the places of Q preserve the span
of the other basis vectors. -/
abbrev levelGroup : Subgroup (Gf E n) := levelOf O.placeAt
  (descentResidueLevel O.toLevelPlaces O.incl)

open scoped Classical in
/-- The block datum Ψ_bl as a function of families X of residue matrices: it is the product over
w ∈ Q of ψ_w(det of the rows of X_w indexed by `incl`) if X_w is the inclusion matrix of `incl` at
every w in M, else 0. -/
def residueBlockDatum (X : ∀ i : O.ChosenIndex ⊕ O.TwistIndex,
  Matrix n r (ResField (O.placeAt i))) : ℂ :=
  if ∀ i : O.ChosenIndex, X (Sum.inl i) = inclMatrix (ResField (O.placeAt (inl i))) O.incl then
    ∏ i : O.TwistIndex, O.tamePart (O.placeAt (inr i)) ((X (Sum.inr i)).submatrix O.incl id).det
  else 0

/-- The column numbers (τ, i) ↦ k⁺(τ, i) + k⁻(τ, n − i) of the highest weight of the forms on
V = I_n, with n the rank of V. -/
abbrev columnCount : InfinitePlace E → ℕ → ℕ := mixedWeight n O.colsPlus O.colsMinus

/-- For an infinite place τ, the integer −∑_{1 ≤ i < n} k⁻(τ, i), the power of the determinant in
the highest weight of the forms on V. -/
abbrev detExp (τ : InfinitePlace E) : ℤ := -((∑ i ∈ Finset.Ico 1 (card n), O.colsMinus τ i :) : ℤ)

/-- The character of `New.descentResidueLevel` sending g to ∏_{w ∈ Q} ψ_w⁻¹(det g_{w,00}). Here
g_{w,00} is the diagonal block of the component of g at w on the basis vectors indexed by `incl`
(block 0 of `New.rangeParabolic`). It is multiplicative because these components are block
triangular. -/
def residueLevelChar : descentResidueLevel O.toLevelPlaces O.incl →* ℂ where
  toFun g := ∏ i : O.TwistIndex,
    O.tamePart⁻¹ (O.placeAt (inr i)) ((g.val (Sum.inr i)).val.submatrix O.incl O.incl).det
  -- `elim_inr` would change the residue field in the type of the matrix, so `simp` leaves it out.
  map_one' := by simp [-elim_inr]
  map_mul' g h := by
    -- On the opposite parabolic the first block of a product is the product of the first blocks.
    obtain ⟨-, h_parabolic⟩ := (mem_descentResidueLevel_iff O.toLevelPlaces O.incl).1 g.prop
    simp [submatrix_mul_of_mem_rangeParabolic _ (h_parabolic _), Finset.prod_mul_distrib, -elim_inr]

omit [WeilData E] in
/-- `O.residueLevelChar g` is the product over the places w = `O.placeAt (inr i)` of Q of
`O.tamePart⁻¹` at w, applied to the determinant of the block of the component of g at w on the basis
vectors indexed by `O.incl`. -/
lemma residueLevelChar_apply (g : descentResidueLevel O.toLevelPlaces O.incl) :
    O.residueLevelChar g = ∏ i : O.TwistIndex,
      O.tamePart⁻¹ (O.placeAt (inr i)) ((g.val (Sum.inr i)).val.submatrix O.incl O.incl).det := rfl

omit [WeilData E] in
/-- The character `New.DescentPair.residueLevelChar` is invariant under conjugation by the image of
`New.firstBlockHom`, as it only reads the components at the places of Q. -/
lemma residueLevelChar_firstBlockHom_conj (s : O.ChosenGL r)
    (x : descentResidueLevel O.toLevelPlaces O.incl) :
    O.residueLevelChar
        ⟨(firstBlockHom O.toLevelPlaces O.incl s)⁻¹ * x * firstBlockHom O.toLevelPlaces O.incl s,
          firstBlockHom_conj_mem_descentResidueLevel O.toLevelPlaces O.incl s x.prop⟩ =
      O.residueLevelChar x := by
  simp only [residueLevelChar_apply, firstBlockHom_conj_apply_inr]

/-- The character of `New.DescentPair.levelGroup` obtained by reduction modulo the places of M and Q
followed by `New.DescentPair.residueLevelChar`. -/
abbrev levelChar : levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl) →* ℂ :=
  O.residueLevelChar.comp (levelOf.reduction O.placeAt (descentResidueLevel O.toLevelPlaces O.incl))

/-- Algebraic forms on V = I_n of weight (`O.columnCount`, `O.detExp`) whose level fixes the basis
vectors indexed by `incl` modulo the places of M and the span of the other basis vectors modulo the
places of Q, with character ∏_Q ψ_w⁻¹(det g₀₀), g₀₀ the diagonal block on `incl`. -/
abbrev FormV : Type := O.LevelForm (descentResidueLevel O.toLevelPlaces O.incl) O.residueLevelChar
  O.columnCount O.detExp

/-- The representation of ∏_{w∈M} GL_r(k_w) on the vectors of π on which
`New.DescentPair.levelGroup` acts by `New.DescentPair.levelChar`. An element g acts by ∏_w ψ_w(det
g_w) times π of a lift of the family equal to diag(g_w, 1) at M and to 1 at Q. -/
def chosenGLRep {W : Type*} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (Gf E n) W) :
    Representation ℂ (O.ChosenGL r)
      (levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar)
        where
  toFun g := (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) •
    levelRep π O.residueLevelChar (firstBlockHom O.toLevelPlaces O.incl)
      (fun s x ↦ ⟨firstBlockHom_conj_mem_descentResidueLevel O.toLevelPlaces O.incl s x.prop,
        O.residueLevelChar_firstBlockHom_conj s x⟩) g
  map_one' := by simp
  map_mul' := by simp [← smul_mul_smul, Finset.prod_mul_distrib]

/-- The representation `New.DescentPair.chosenGLRep` on right translation of algebraic forms
(`New.algFormRep`): the action of ∏_M GL_r(k_w) on the forms on V. -/
def formAction : Representation ℂ (O.ChosenGL r) O.FormV :=
  O.chosenGLRep (algFormRep O.columnCount O.detExp)

/-! ### The theta kernel and the normalized descent -/

/-- The linear map from V_{k⁺} ⊗ V_{k⁻}, seen as functions on pairs of indices of Weyl module bases
(`New.WeylIndex`: families of standard fillings over the places), to polynomials, sending a ⊗ b to
the product of the polynomials (`New.letterPoly`) of a in the Fock variables of the basis vectors of
W of sign 1 and of b in those of sign −1. The letter h of a filling stands for the sum of the
variables of the basis vectors of that sign with `O.numbering` equal to h. -/
def tensorPoly : (WeylIndex n O.colsPlus × WeylIndex n O.colsMinus → ℂ) →ₗ[ℂ]
    MvPolynomial (InfinitePlace E × n × r) ℂ :=
  Fintype.linearCombination ℂ fun p : WeylIndex n O.colsPlus × WeylIndex n O.colsMinus ↦
    letterPoly O.signs O.numbering 1 O.colsPlus (Pi.single p.1 1) *
      letterPoly O.signs O.numbering (-1) O.colsMinus (Pi.single p.2 1)

omit [WeilData E] in
/-- The value of `New.DescentPair.tensorPoly` at a pure tensor a ⊗ b, the vector with entry a_i b_j
at (i, j) (that is, `(vecMulVec b a).vec`), is the product of the polynomials (`New.letterPoly`) of
a and b in the variables of the positive, resp. negative, sign. -/
@[simp]
lemma tensorPoly_vecMulVec (a : WeylIndex n O.colsPlus → ℂ) (b : WeylIndex n O.colsMinus → ℂ) :
    O.tensorPoly (vecMulVec b a).vec =
      letterPoly O.signs O.numbering 1 O.colsPlus a * letterPoly O.signs O.numbering (-1)
        O.colsMinus b := by
  -- Both sides are bilinear in `(a, b)`: expand `a` and `b` in the standard bases.
  rw [pi_eq_sum_univ' a, pi_eq_sum_univ' b]
  simp [tensorPoly, linearCombination_apply, sum_prod_type, sum_mul_sum, vecMulVec_apply, mul_smul,
    Pi.single_apply]

/-- The Fock polynomial of a vector: the linear map ξ ↦ P_ξ that applies the integer matrix of
`New.mixedCartan`, a chosen embedding of the module of weight
`mixedWeight n O.colsPlus O.colsMinus` into the tensor product of those of weights k⁺ and k⁻, and
reads the resulting tensor as a polynomial in the Fock variables by `New.DescentPair.tensorPoly`. -/
def fockPoly : (WeylIndex n (mixedWeight n O.colsPlus O.colsMinus) → ℂ) →ₗ[ℂ]
    MvPolynomial (InfinitePlace E × n × r) ℂ :=
  O.tensorPoly ∘ₗ ((mixedCartan n O.colsPlus O.colsMinus).matrix.map (↑)).mulVecLin

/-- The character ν_W of U(1)(𝔸) attached to W: `upsilonU1` raised to the number r₋ of basis
vectors of W with sign −1. It belongs to the standard splitting character υ^{2r₋ − r} of W, with υ
the character of the Weil data. -/
abbrev charW : AutChar E := upsilonU1 ^ Exchange.negCount O.signs

/-- The character ν_V = μ·υ^{⌊n/2⌋} of U(1)(𝔸) attached to V, for μ the character of the descent
pair, υ that of the Weil data and n the rank of V. For even n it belongs to the splitting character
of V that is the base change of μ (`New.Exchange.spaceChar_rankTwist`). -/
abbrev charV : AutChar E := rankTwist O.u1Char n

/-- The theta kernel of the pair (W, I_n) of the descent pair, with the characters
`New.DescentPair.charW` and `New.DescentPair.charV`. -/
abbrev pairThetaKernel : ThetaKernel (𝒮 (O.W.hom (stdSpace E n))) O.W (stdSpace E n) :=
  pairThetaKer O.W (stdSpace E n) O.charW O.charV

/-- The finite datum Ψ_bl ⊗ vac on Hom(W, I_n): the block datum `New.DescentPair.residueBlockDatum`
at the places of M and Q and the vacuum at the other finite places. It is the `New.vacuumDatum`, an
element of the finite part of the space of data, of the function of matrices modulo M²Q that applies
the block datum to their reductions at these places; reading it modulo MQ gives the same vector. -/
def blockDatum : (O.W.hom (stdSpace E n)).finitePart :=
  delta% vacuumDatum O.W (stdSpace E n) (O.levelModulus 2) fun X ↦
    O.residueBlockDatum fun i ↦ X.map (levelResidueAt i)

/-- The datum v_{P_ξ} ⊗ Ψ_bl ⊗ vac in 𝒮(Hom(W, V)): the Fock vector of the polynomial
P_ξ = `New.DescentPair.fockPoly` ξ tensored with the finite datum `New.DescentPair.blockDatum`. -/
@[simp]
abbrev fockDatum (ξ : WeylIndex n (mixedWeight n O.colsPlus O.colsMinus) → ℂ) :
    𝒮 (O.W.hom (stdSpace E n)) :=
  integrated (O.W.hom (stdSpace E n)) (O.fockPoly ξ) O.blockDatum.val

/-- The linear form ξ ↦ conj θ(ω_{ν_W,ν_V}(g, h)(v_{P_ξ̄} ⊗ Ψ_bl ⊗ vac)) for g in U(W)(𝔸) and finite
h in U(V). Here ν_W = `O.charW`, ν_V = `O.charV`, and v_{P_ξ} is the Fock vector of the polynomial
P_ξ. -/
def conjKernel (g : G E O.signs) (h : Gf E n) :
    (WeylIndex n (mixedWeight n O.colsPlus O.colsMinus) → ℂ) →ₗ[ℂ] ℂ :=
  IsLinearMap.mk' (R := ℂ)
    (fun ξ ↦ conj (pairTheta O.W (stdSpace E n) O.charW O.charV (O.fockDatum (star ξ)) (g, 1, h)))
    ⟨fun ξ η ↦ by simp [pairTheta], fun c ξ ↦ by simp [pairTheta]⟩

/-- The normalized descent, a linear map from forms Ξ on V to functions on U(W)(𝔸): θΞ(g) is the
class sum over h, for `New.DescentPair.levelGroup`, of `New.DescentPair.conjKernel` at g and h
applied to Ξ(h). -/
def normalizedDescent : O.FormV →ₗ[ℂ] G E O.signs → ℂ where
  toFun Ξ g := stdClassSum O.levelGroup fun h ↦ O.conjKernel g h (Ξ h)
  -- The double cosets are finite; `↓` turns each `∑ᶠ` into a sum before its summand is rewritten.
  map_add' Ξ Ξ' := funext fun g ↦ by
    simp [apply_eq_evalForm, classSum, ↓ finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  map_smul' c Ξ := funext fun g ↦ by
    simp [apply_eq_evalForm, classSum, ↓ finsum_eq_sum_of_fintype, Finset.mul_sum]

/-! ### Hecke polynomials -/

/-- For split w with w, w̄ off M and Q, the operator H_w(X) = ∑_{i≤n} (−X)^i q^{i(i−1)/2} T_{w,i} on
the forms on V, with q the norm of w. -/
def heckePolyOnForms {w : FinPlace E} (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (X : ℂ) :
    Module.End ℂ O.FormV :=
  (heckePolyOp (algFormRep O.columnCount O.detExp) hw X).restrict fun y hy ↦ by
    -- `y` is spherical at `w`, so each `T_{w,j}` keeps its level and character.
    have h_sph : y ∈ sphericalAt (algFormRep O.columnCount O.detExp) w :=
      LevelPlaces.LevelForm.mem_sphericalAt ⟨y, hy⟩ hS
    simp [heckePolyOp, heckePolyEval, sum_mem, Submodule.smul_mem,
      heckeSplit_mem_levelSpace hw _ h_sph levelOf_le_stdLevel hy]

omit [WeilData E] in
/-- Let w be split with w, w̄ off M and Q. If a form y on V, viewed as a function on the finite
points, is spherical at w and the Hecke polynomial at each T acts on it by p(T)
(`New.HasHeckePolynomial`), then `New.DescentPair.heckePolyOnForms` at X sends y to p(X) • y. -/
lemma heckePolyOnForms_eq_smul {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) {y : O.FormV} {p : ℂ → ℂ}
    (hy : HasHeckePolynomial (rightRegular ℂ (Gf E n) (WeylIndex n O.columnCount → ℂ)) hw p
      y.val.val) (X : ℂ) :
    O.heckePolyOnForms hw hS X y = p X • y := by
  obtain ⟨-, h_eigen⟩ := hy
  -- The inclusion of algebraic forms commutes with the Hecke operators.
  have h_incl : (heckePolyOp (algFormRep O.columnCount O.detExp) hw X y.val).val =
      heckePolyOp (rightRegular ℂ (Gf E n) (WeylIndex n O.columnCount → ℂ)) hw X y.val.val :=
    map_heckePolyOp (Submodule.subtype _) X fun _ _ ↦ rfl
  exact Subtype.ext (Subtype.ext (h_incl.trans (h_eigen X)))

/-- The difference of ranks t = n − r = dim V − dim W of the descent pair. -/
abbrev rankDiff (_ : DescentPair E r n) : ℕ := card n - card r

/-- The complex number q^{1−n+r/2} υ(ϖ_w)^{r−2r₋}, with υ the character of the Weil data, q the
norm of w, ϖ_w the chosen uniformiser and r₋ the number of minus signs of W. -/
def liftHeckeRoot (w : FinPlace E) : ℂ := (O.charW.frobValue r w * w.q ^ (O.rankDiff - 1))⁻¹

/-- At each split w with w, w̄ off M and Q, y is spherical with Hecke polynomial
∏_{l<n−r} (1 − q^l νT) · H_{z(w)}(q^{n−r} νT/ν'). Here q is the norm of w, H_{z(w)} is the rank r
polynomial `New.heckePolyEval` with eigenvalues z(w), and ν, ν' are the `New.AutChar.frobValue` of
the characters `O.charW`, `O.charV` in ranks r, n. -/
def HasLiftHeckePolynomial (y : O.FormV) (z : FinPlace E → ℕ → ℂ) : Prop :=
  ∀ (w : FinPlace E) (hw : star w ≠ w), w ∉ O.places.conjClosure →
    HasHeckePolynomial (rightRegular ℂ (Gf E n) (WeylIndex n O.columnCount → ℂ)) hw
      (fun T : ℂ ↦ SiegelWeil.qPochhammer w.q O.rankDiff (O.charW.frobValue r w * T) *
        heckePolyEval r w (z w) (w.q ^ O.rankDiff * O.charW.frobValue r w / O.charV.frobValue n w *
          T))
      y.val.val

end DescentPair

end DescentPair

/-!
## The block datum as a sum of translates, and the action of the level on it

In this section `n` indexes the basis of `W` and `n'` that of `V`.

* `New.DescentPair.identityBlockIndicator`: the function Ψ¹, which is Ψ_bl with the character of the
  determinant at each place of `Q` replaced by the indicator of the identity block.
-/

section AuxDatumLaw

open Matrix LevelPlaces MulChar Finset Rows stdLevel

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] (S : LevelPlaces E) (O : DescentPair E n n')

/-- The product of the groups GL_n(k_w) over the places w of Q, where k_w is the residue field at
w. -/
abbrev LevelPlaces.TwistGL (n : Type*) [Fintype n] [DecidableEq n] : Type _ :=
  ∀ i : S.TwistIndex, GL n (ResField (S.placeAt (Sum.inr i)))

/-- The group ∏_{w ∈ Q} GL_n(k_w) is finite. -/
instance : Fintype (S.TwistGL n) := .ofFinite _

/-- For A in the product of GL_n(k_w) over Q, the family of residue matrices that is 1 at the places
of M and the inverse of the component of A at each place of Q. -/
def LevelPlaces.twistResidue (A : TwistGL S n) :
    ∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i))
  | .inl _ => 1
  | .inr i => (A i)⁻¹

/-- The family `twistResidue A` is 1 at the places of M. -/
lemma LevelPlaces.twistResidue_inl (A : TwistGL S n) (i : S.ChosenIndex) :
    S.twistResidue A (.inl i) = 1 := rfl

/-- For an index `i : S.TwistIndex` of a place of the twist, the family `S.twistResidue A` at
`.inr i` is `(A i)⁻¹`, the inverse of the component of `A` at that place. -/
lemma LevelPlaces.twistResidue_inr (A : TwistGL S n) (i : S.TwistIndex) :
    S.twistResidue A (.inr i) = (A i)⁻¹ := rfl

/-- For A in the product of GL_n(k_w) over Q, a chosen element of K₀ reducing to A⁻¹ at the
places in Q and to 1 at those in M. -/
def LevelPlaces.twistResidueLift (A : TwistGL S n) : stdLevel E n := liftResidue (S.twistResidue A)

/-- The lift `twistResidueLift A` reduces to the family `twistResidue A`. -/
lemma LevelPlaces.reduceFamily_twistResidueLift (A : TwistGL S n) :
    reduceFamily S.placeAt (S.twistResidueLift A) = S.twistResidue A :=
  reduceFamily_liftResidue (S.twistResidue A)

/-- The lift `twistResidueLift A` reduces to 1 at each chosen place `S.placeAt (.inl i)`. -/
lemma LevelPlaces.reduceAt_twistResidueLift_inl (A : TwistGL S n) (i : S.ChosenIndex) :
    stdLevel.reduceAt (S.placeAt (.inl i)) (S.twistResidueLift A) = 1 :=
  (congrFun (S.reduceFamily_twistResidueLift A) (.inl i)).trans (S.twistResidue_inl A i)

/-- The lift `twistResidueLift A` reduces to `(A i)⁻¹` at each place of the twist
`S.placeAt (.inr i)`. -/
lemma LevelPlaces.reduceAt_twistResidueLift_inr (A : TwistGL S n) (i : S.TwistIndex) :
    stdLevel.reduceAt (S.placeAt (.inr i)) (S.twistResidueLift A) = (A i)⁻¹ :=
  (congrFun (S.reduceFamily_twistResidueLift A) (.inr i)).trans (S.twistResidue_inr A i)

variable [WeilData E]

open scoped Classical in
/-- The indicator Ψ¹ of the matrices `y` modulo `M Q` that reduce to the inclusion matrix of the
embedding of indices of the pair at the places of `M` and whose rows indexed by that embedding
reduce to the identity at the places of `Q`. -/
def DescentPair.identityBlockIndicator (y : Matrix n' n (O.levelModulus 1).ResidueRing) : ℂ :=
  let X (i : O.ChosenIndex ⊕ O.TwistIndex) :=
    Matrix.map y (levelResidueAt (S := O.toLevelPlaces) (c := 1) i)
  if (∀ i : O.ChosenIndex,
      X (Sum.inl i) = inclMatrix (ResField ((O.chosenPlace ⊕ᵥ O.twistPlace) (Sum.inl i))) O.incl) ∧
    ∀ i : O.TwistIndex, (X (Sum.inr i)).submatrix O.incl id = 1 then 1 else 0

omit [DecidableEq n'] in
/-- For `k` in `stdLevel E n` (integral finite points of U(W)), `O.charV` of `detFin O.signs k` is
the product over the places `O.placeAt i` of M and Q of `O.tamePart` at that place, applied to the
determinant of `stdLevel.reduceAt` of `k` there (k mod w). -/
lemma DescentPair.charV_detFin_eq_prod (k : stdLevel E n) :
    O.charV.val (detFin O.signs k.val) = ∏ i : O.ChosenIndex ⊕ O.TwistIndex,
      O.tamePart (O.placeAt i) (stdLevel.reduceAt (O.placeAt i) k).val.det :=
  O.hasWeight.hasWeight_rankTwist.apply_det_eq_prod O.apart.injective O.tame_eq_one k

omit [WeilData E] in
open scoped Classical in
/-- Here M and Q are the families of places indexed by `O.ChosenIndex` and `O.TwistIndex`, ψ_w is
`O.tamePart w`, and Ψ_bl = `New.DescentPair.residueBlockDatum`. The value of Ψ_bl at a family `X` of
residue matrices is a sum over the families `A` of invertible matrices at `Q`. The term of `A` is
`∏ ψ_w (det A_w)` if `X` is the inclusion matrix at `M` and `A` consists of the rows of `X` indexed
by `O.incl`, and `0` if not. -/
lemma DescentPair.residueBlockDatum_eq_sum
    (X : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n' n (ResField (O.placeAt i))) :
    O.residueBlockDatum X = ∑ A : O.TwistGL n,
      if (∀ i : O.ChosenIndex, X (.inl i) = inclMatrix (ResField (O.placeAt (.inl i))) O.incl) ∧
          ∀ i : O.TwistIndex, (X (.inr i)).submatrix O.incl id = (A i).val then
        ∏ i : O.TwistIndex, O.tamePart (O.placeAt (.inr i)) (A i).val.det
      else 0 := by
  rw [residueBlockDatum]
  by_cases h_blocks : ∀ i : O.TwistIndex, IsUnit ((X (.inr i)).submatrix O.incl id)
  · -- All blocks are invertible: only the family `A` of these blocks contributes.
    choose A hA using h_blocks
    simp only [← hA, Units.val_inj, ← funext_iff, ite_and, sum_ite_irrel, sum_ite_eq, mem_univ,
      ite_true, sum_const_zero]
  · -- Some block is singular: no `A` matches it, and `ψ` kills its determinant.
    obtain ⟨i, hi⟩ := not_forall.1 h_blocks
    have h_zero : O.tamePart (O.placeAt (.inr i)) ((X (.inr i)).submatrix O.incl id).det = 0 :=
      map_nonunit _ (mt (isUnit_iff_isUnit_det _).2 hi)
    rw [prod_eq_zero (mem_univ i) h_zero, ite_self, sum_eq_zero]
    exact fun A _ ↦ ite_eq_right fun ⟨_, hA⟩ ↦ hi (by simpa only [hA i] using (A i).isUnit)

/-- The finite datum Ψ_bl ⊗ vac of a descent pair (W, V) is the sum, over A in ∏_{w ∈ Q} GL_n(k_w)
(Q indexed by `O.TwistIndex`, n the rank of W), of the datum Ψ¹ ⊗ vac, moved by the element
`New.LevelPlaces.twistResidueLift` A of U(W), a lift of A⁻¹. Here Ψ¹ =
`New.DescentPair.identityBlockIndicator` is the indicator of the matrices modulo MQ that reduce to
the inclusion matrix of `O.incl` at M and whose rows indexed by `O.incl` reduce to 1 at Q, and vac
is the vacuum at the other finite places. -/
lemma DescentPair.blockDatum_eq_sum_modDatum :
    O.blockDatum.val = ∑ A : O.TwistGL n,
      O.pairThetaKernel.ω ((1, (O.twistResidueLift A).val), 1)
        (modDatum O.W (stdSpace E n') (O.levelModulus 1) O.identityBlockIndicator
          Fock.vacVector) := by
  classical
  -- Write both sides as lifts of functions of residue matrices, move the datum of
  -- `identityBlockIndicator` by `pairWeil_modDatum_stdLevel`, and compare the naming functions at a
  -- matrix `x`.
  have h_one : (1 : G E (1 : n' → ℤˣ)) = (1, (1 : stdLevel E n').val) := rfl
  simp_rw [h_one, blockDatum, liftFn_eq_residueDatum places_levelModulus,
    ← liftFn_eq_residueDatum (places_levelModulus (c := 1)), pairWeil_modDatum_stdLevel,
    modDatum_vacVector, places_levelModulus, ← _root_.smul_apply, ← _root_.sum_apply, ← map_smul,
    ← map_sum]
  congr 3 with x
  rw [Function.comp_apply, O.residueBlockDatum_eq_sum, Finset.sum_apply]
  refine sum_congr rfl fun A _ ↦ ?_
  -- As `twistResidueLift A` reduces to `1` at `M` and to `A⁻¹` at `Q`, the conditions on `x` agree,
  -- and the scalar `(O.charV (det (twistResidueLift A)))⁻¹` is `∏ ψ (det (A i))`. The lemmas
  -- `Sum.elim_inl` and `Sum.elim_inr` are removed: they would rewrite the places on which the
  -- residue fields depend.
  simp [charV_detFin_eq_prod, identityBlockIndicator, submatrix_mul (e₂ := id),
    reduceAt_twistResidueLift_inl,
    reduceAt_twistResidueLift_inr, mul_inv_eq_iff_eq_mul_of_invertible, ← inv_apply',
      inv_apply_eq_inv',
    -Sum.elim_inl, -Sum.elim_inr]

omit [WeilData E] in
/-- Here M and Q are the families of places indexed by `O.ChosenIndex` and `O.TwistIndex`, and ψ_w
is `O.tamePart w`. Let `k`, `k'` be families of invertible residue matrices of ranks `n`, `n'` and
`j` an element of `New.descentResidueLevel`, such that `k' = diag(k, 1) j` at `M` and `k' = j` at
`Q`. Replacing `X` by `k'⁻¹ X k` multiplies `New.DescentPair.residueBlockDatum` by
`New.DescentPair.residueLevelChar j`, the product over `Q` of ψ_w⁻¹ of the corner determinant of
`j`, times `∏ ψ_w (det k_w)` over `Q`. -/
lemma DescentPair.residueBlockDatum_inv_mul_mul
    {k : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, GL n (ResField (O.placeAt i))}
    {k' : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, GL n' (ResField (O.placeAt i))}
    {j : descentResidueLevel O.toLevelPlaces O.incl}
    (h_chosen : ∀ i : O.ChosenIndex, k' (.inl i) = extendGL O.incl (k (.inl i)) * j.val (.inl i))
    (h_twist : ∀ i : O.TwistIndex, k' (.inr i) = j.val (.inr i))
    (X : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n' n (ResField (O.placeAt i))) :
    O.residueBlockDatum (fun i : O.ChosenIndex ⊕ O.TwistIndex ↦ (k' i)⁻¹.val * X i * (k i).val) =
      O.residueLevelChar j * (∏ i : O.TwistIndex,
        O.tamePart (O.placeAt (.inr i)) (k (.inr i)).val.det) *
        O.residueBlockDatum X := by
  classical
  obtain ⟨h_fix, h_parabolic⟩ := (mem_descentResidueLevel_iff O.toLevelPlaces O.incl).1 j.prop
  -- The supports agree: at `M`, `j` fixes the inclusion matrix, and
  -- `diag(k, 1) * inclMatrix = inclMatrix * k`.
  have h_support (i : O.ChosenIndex) :
      (k' (.inl i))⁻¹.val * X (.inl i) * (k (.inl i)).val = inclMatrix _ O.incl ↔
        X (.inl i) = inclMatrix _ O.incl := by
    simp [h_chosen, h_fix, Matrix.mul_assoc, inv_mul_eq_iff_eq_mul_of_invertible,
      Matrix.mul_left_inj_of_invertible, -Sum.elim_inl]
  -- At `Q` the rows `O.incl` of `j⁻¹ X k` are the corner of `j⁻¹` times those of `X` times `k`.
  have h_block (i : O.TwistIndex) :
      ((k' (.inr i))⁻¹.val * X (.inr i) * (k (.inr i)).val).submatrix O.incl id =
        (j.val (.inr i))⁻¹.val.submatrix O.incl O.incl * (X (.inr i)).submatrix O.incl id *
          (k (.inr i)).val := by
    rw [submatrix_mul (e₂ := id) _ _ _ _ Function.bijective_id, submatrix_id_id, h_twist,
      submatrix_mul_of_mem_rangeParabolic _ (inv_mem (h_parabolic i))]
  have h_char : O.residueLevelChar j = ∏ i : O.TwistIndex,
      O.tamePart (O.placeAt (.inr i)) ((j.val (.inr i))⁻¹.val.submatrix O.incl O.incl).det := by
    rw [← inv_inv j, map_inv, inv_inv]
    simp [residueLevelChar, inv_apply_eq_inv', -Sum.elim_inr]
  rw [residueBlockDatum, residueBlockDatum, mul_ite, mul_zero]
  refine if_congr (forall_congr' h_support) ?_ rfl
  simp only [h_block, h_char, det_mul, map_mul, prod_mul_distrib]
  ring

/-- Here M and Q are the places `O.chosenPlace` and those indexed by `O.TwistIndex`, and ψ_w is
`O.tamePart w`. Let `k`, `k'` lie in `stdLevel`. Suppose the reduction `reduceFamily O.placeAt k'`
is `firstBlockHom` of `reduceFamily O.chosenPlace k` times `j.val`. The element `j` lies in
`New.descentResidueLevel`, so it fixes the basis vectors indexed by `O.incl` at `M` and preserves
the span of the others at `Q`. Then the Weil action `O.pairThetaKernel.ω (k, k')` multiplies
Ψ_bl ⊗ vac = `O.blockDatum` by (∏ over `M` of ψ_w (det (k mod w)))⁻¹ times
`New.DescentPair.residueLevelChar j`. -/
lemma DescentPair.omega_blockDatum_eq_smul (k : stdLevel E n) (k' : stdLevel E n')
    (j : descentResidueLevel O.toLevelPlaces O.incl)
    (h_reduction : reduceFamily O.placeAt k' =
      firstBlockHom O.toLevelPlaces O.incl (reduceFamily O.chosenPlace k) * j.val) :
    O.pairThetaKernel.ω (k, k') O.blockDatum.val =
      ((∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i)
        (reduceFamily O.chosenPlace k i).val.det)⁻¹ *
        O.residueLevelChar j) • O.blockDatum := by
  -- The reductions of `k'` at the places of `M` and of `Q`.
  have h_chosen (i : O.ChosenIndex) : reduceFamily O.placeAt k' (.inl i) =
      extendGL O.incl (reduceFamily O.placeAt k (.inl i)) * j.val (.inl i) :=
    congrFun h_reduction (.inl i)
  have h_twist (i : O.TwistIndex) : reduceFamily O.placeAt k' (.inr i) = j.val (.inr i) :=
    (congrFun h_reduction (.inr i)).trans (one_mul _)
  have h_reduce (x : Matrix n' n (O.levelModulus 2).ResidueRing)
    (i : O.ChosenIndex ⊕ O.TwistIndex) :
      (((O.levelModulus 2).reductionGL k')⁻¹.val * x *
          ((O.levelModulus 2).reductionGL k).val).map (levelResidueAt i) =
        (reduceFamily O.placeAt k' i)⁻¹.val * x.map (levelResidueAt i) *
          (reduceFamily O.placeAt k i).val := by
    simp only [← map_inv, Matrix.map_mul, reductionGL_map_modulusResidue]
    rfl
  -- The factors `tamePart (det k)⁻¹` at `Q` in the scalar of `pairWeil_modDatum_stdLevel` cancel
  -- those of `residueBlockDatum_inv_mul_mul`; the character `O.charW ∘ det` is trivial on integral
  -- points.
  have h_scalar : (O.charW.val (detFin 1 k'.val) * (O.charV.val (detFin O.signs k.val))⁻¹).val *
        ∏ i : O.TwistIndex, O.tamePart (O.placeAt (.inr i))
          (reduceFamily O.placeAt k (.inr i)).val.det =
      (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i)
        (reduceFamily O.chosenPlace k i).val.det)⁻¹ := by
    rw [mul_comm]
    simp [charV_detFin_eq_prod, reduceFamily, prod_eq_zero_iff, apply_eq_zero_iff,
      GeneralLinearGroup.det_ne_zero, -Sum.elim_inl, -Sum.elim_inr]
    rfl
  -- Move the datum by `pairWeil_modDatum_stdLevel` and compare the naming functions at a matrix
  -- `x`.
  simp_rw [blockDatum, ← modDatum_vacVector, pairWeil_modDatum_stdLevel, modDatum_vacVector,
    ← _root_.smul_apply, ← map_smul]
  congr 3 with x
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, h_reduce,
    O.residueBlockDatum_inv_mul_mul h_chosen h_twist, ← h_scalar]
  ring

end AuxDatumLaw

end New

/-!
## The real datum and the normalized descent

This section starts from the real data of a descent pair `O : New.DescentPair` (a space `W` of rank
`r` with signs `O.signs`, and `V = I_n` definite of larger rank), whose Fock polynomials are
`New.DescentPair.fockPoly`.

Throughout, r₋ = `card {c // O.signs c = -1}` is the number of minus signs of `W`, k⁺ and k⁻ are
`O.colsPlus` and `O.colsMinus`, and P_ξ is `O.fockPoly ξ`.
-/

namespace New.DescentPair

open Matrix Finset Fintype Fock Space «GL» MvPolynomial Exchange
open NumberField (InfinitePlace)

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- The doubled parameter on `V`: at the place `w`, the entry at `i` is the entry of
`New.hcParameter` of the weight `(O.columnCount, O.detExp)` in rank `card n` at the position of `i`
in the numbering of `n`. -/
noncomputable def paramV (O : DescentPair E r n) (w : InfinitePlace E) (i : n) : ℤ :=
  hcParameter O.columnCount O.detExp (Fintype.card n) w (Fintype.equivFin n i)

omit [DecidableEq n] in
/-- `O.paramV` is twice the Harish-Chandra parameter of the weight `(O.columnCount, O.detExp)` of
forms on `V`, in the sense of `New.IsHCParam`. -/
lemma isHCParam_paramV (O : DescentPair E r n) : IsHCParam O.columnCount O.detExp O.paramV :=
  isHCParam_hcParameter n O.columnCount O.detExp

/-- The doubled parameter l on W fits the descent pair O: it corresponds to l' = `O.paramV` on V
(`New.ParamsCorrespond`: at each infinite place the two satisfy the block rule `New.IsBlockRule` for
the weights), the numbering `O.numbering` lists the basis vectors of sign ±1 by decreasing ±l, and
k^± have no column higher than the number r_± of signs ±1. -/
structure FitsParams (O : DescentPair E r n) (l : InfinitePlace E → r → ℤ) where
  /-- The parameters `l` on `W` and `O.paramV` on `V` correspond, for the weights r₋ (the number of
  minus signs of `W`) and ⌊n/2⌋ plus `O.weight`, the weight of `O.u1Char`. -/
  paramsCorrespond :
      ParamsCorrespond (fun _ ↦ negCount O.signs) ((Fintype.card n / 2 : ℕ) + O.weight ·) l O.paramV
        O.signs 1
  /-- At every place the basis vectors `c` of each sign are numbered from `0` by decreasing
  `O.signs c * l w c`. -/
  numbering_eq (w : InfinitePlace E) (c : r) :
      O.numbering c = #{c' : r | O.signs c' = O.signs c ∧ O.signs c * l w c < O.signs c * l w c'}
  /-- `O.colsPlus τ i` vanishes when `i` exceeds the number r₊ of plus signs of `W`. -/
  colsPlus_eq_zero (τ : InfinitePlace E) (i : ℕ) :
      Fintype.card {c // O.signs c = 1} < i → O.colsPlus τ i = 0
  /-- `O.colsMinus τ i` vanishes when `i` exceeds the number r₋ of minus signs of `W`. -/
  colsMinus_eq_zero (τ : InfinitePlace E) (i : ℕ) : negCount O.signs < i → O.colsMinus τ i = 0

/-! ### The action of the real points of `U(V)` -/

/-- The substitution of Fock variables by which y in the compact group U(n)(ℝ) acts on the rows: the
variable (τ, i, a) goes to ∑_j (y_τ)_{j i} X(τ, j, a) if the column a has sign s(a) = 1, and to
∑_j (y_τ⁻¹)_{i j} X(τ, j, a) otherwise. -/
noncomputable def _root_.New.fockRowSubst (s : r → ℤˣ) (y : GInf E (1 : n → ℤˣ)) :
    MvPolynomial (InfinitePlace E × n × r) ℂ →ₐ[ℂ] MvPolynomial (InfinitePlace E × n × r) ℂ :=
  aeval fun ((τ, i, a) : InfinitePlace E × n × r) ↦
    if s a = 1 then ∑ j : n, (y τ).val.val j i • X (τ, j, a)
    else ∑ j : n, (y τ)⁻¹.val.val i j • X (τ, j, a)

/-- Let the pair be U(diag s) and the compact group U(n)(ℝ), so that the Fock variables have the
signs s (`New.realSigns` of `New.homSigns s 1`). In its real Weil representation `New.realPairWeil`
with first weight the number of negative signs of s and any second weight γ', (1, y) acts on the
Fock vector of a polynomial P by the substitution `New.fockRowSubst s y`. -/
lemma _root_.New.realPairWeil_one_polyVector (s : r → ℤˣ) (γ' : InfinitePlace E → ℤ)
    (y : GInf E (1 : n → ℤˣ)) (P : MvPolynomial (InfinitePlace E × n × r) ℂ) :
    realPairWeil (fun _ ↦ negCount s) γ' (1, y) (polyVector (realSigns E (homSigns s 1)) P) =
      polyVector (realSigns E (homSigns s 1)) (fockRowSubst s y P) := by
  -- The first weight makes the scalar of `realPairWeil_polyVector` trivial.
  simp [realPairWeil_polyVector, fockRowSubst, negCount, eq_comm (a := (1 : ℤˣ)),
    DiscreteSeries.principalMinor_of_forall_not, Matrix.one_apply]

omit [DecidableEq r] [CMType E] in
/-- Let F be a polynomial in an array of variables with rows (τ, i) and columns h ∈ ℕ. Then
`New.fockLetters s ord c F` replaces the variable (τ, i, h) by the sum of the X(τ, i, a) with
s a = c and ord a = h. On it the substitution `New.fockRowSubst s y` is the substitution
(`New.rowSubst`) of yᵀ in the variables of F if c = 1, and of y⁻¹ otherwise. -/
lemma _root_.New.fockRowSubst_fockLetters (s : r → ℤˣ) (ord : r → ℕ) (y : GInf E (1 : n → ℤˣ))
    (c : ℤˣ) (F : MatrixPoly ((_ : InfinitePlace E) × n) ℂ) :
    fockRowSubst s y (fockLetters s ord c F) =
      fockLetters s ord c
        (rowSubst (fun τ : InfinitePlace E ↦ if c = 1 then (y τ).val.valᵀ else (y τ)⁻¹.val.val)
          F) := by
  -- Both sides are algebra maps in `F`. Compare the images of a variable after exchanging the sum
  -- over the columns `a` of sign `c` with the sum over the rows.
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine AlgHom.congr_fun (algHom_ext fun x ↦ ?_) F
  simp only [AlgHom.comp_apply, fockLetters, rowSubst, fockRowSubst, aeval_X, map_sum, map_smul,
    smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha ↦ ?_
  obtain ⟨rfl, -⟩ : s a = c ∧ ord a = x.2 := (mem_filter.1 ha).2
  split_ifs <;> rfl

/-- If the first weight is the number of negative signs of s, then (1, y), y in the compact group
U(n)(ℝ), acts on the Fock vector of `New.fockLetters s ord c F` by substituting yᵀ in the variables
of F if c = 1, and y⁻¹ otherwise. -/
lemma _root_.New.realPairWeil_fockLetters [WeilData E]
    (s : r → ℤˣ) (ord : r → ℕ) (γ' : InfinitePlace E → ℤ)
    (y : GInf E 1) (c : ℤˣ) (F : MatrixPoly ((_ : InfinitePlace E) × n) ℂ) :
    realPairWeil (n' := n) (s := s) (fun _ ↦ negCount s) γ' (1, y) (fockLetters s ord c F) =
      fockLetters s ord c
        (rowSubst (fun τ : InfinitePlace E ↦ if c = 1 then (y τ).val.valᵀ else (y τ)⁻¹.val.val)
          F) := by
  rw [realPairWeil_one_polyVector, fockRowSubst_fockLetters]

open scoped Kronecker in
/-- Let O be a descent pair with signs `O.signs` and column numbers k⁺ = `O.colsPlus` and
k⁻ = `O.colsMinus`. Let y lie in `GInf E 1`, the compact group U(n)(ℝ). Let v be a tensor in
V_{k⁺} ⊗ V_{k⁻}, given by its coordinates at pairs of indices of the Weyl module bases
(`New.WeylIndex`). The substitution `New.fockRowSubst O.signs y` sends the Fock polynomial
`O.tensorPoly v` of v to the polynomial of (S_{k⁺}(y) ⊗ S_{k⁻}(y⁻ᵀ)) v. Here S_k is the Schur matrix
`New.schur k`, the action on the Weyl module V_k. -/
lemma fockRowSubst_tensorPoly (O : DescentPair E r n) (y : GInf E (1 : n → ℤˣ))
    (v : WeylIndex n O.colsPlus × WeylIndex n O.colsMinus → ℂ) :
    fockRowSubst O.signs y (O.tensorPoly v) =
      O.tensorPoly (schur O.colsPlus (fun τ : InfinitePlace E ↦ (y τ).val.val) ⊗ₖ
        schur O.colsMinus (fun τ : InfinitePlace E ↦ (y τ)⁻¹.val.valᵀ) *ᵥ v) := by
  -- Both sides are linear in `v`; on a basis tensor `O.tensorPoly` is a product of two
  -- polynomials, one in the letters of each sign.
  rw [pi_eq_sum_univ' v]
  simp [fockRowSubst_fockLetters, mulVec_sum, sum_prod_type, ← vec_single,
    single_eq_single_vecMulVec_single, letterPoly, -mulVec_single, mulVec_smul,
    kronecker_mulVec_vec, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- In the real Weil representation `realPairWeil` of the descent pair `O`, with weight
`negCount O.signs` at every place and any weight `γ'`, a real point `y` of U(V) sends the Fock
vector of the polynomial `O.fockPoly (star ξ)` to that of `O.fockPoly (star (ρ(y)ξ))`. Here
ρ = `New.conjWeylRep` is the action through the conjugate matrices, by which algebraic forms
transform, so that conj(ρ(y)ξ) is the image of conj(ξ) under y. -/
lemma realPairWeil_fockPoly (O : DescentPair E r n) {γ' : InfinitePlace E → ℤ} (y : GInf E 1)
    (ξ : WeylIndex n O.columnCount → ℂ) :
    realPairWeil (s := O.signs) (s' := 1) (fun _ ↦ negCount O.signs) γ' (1, y)
        (O.fockPoly (star ξ)) =
      O.fockPoly (star (conjWeylRep O.columnCount O.detExp y ξ)) := by
  have h_conj : star (conjWeylRep O.columnCount O.detExp y ξ) =
      weylRep O.columnCount O.detExp (fun τ ↦ (y τ).val) *ᵥ star ξ := by
    change star (weylRep _ _ (fun τ ↦ GeneralLinearGroup.map (starRingEnd ℂ) (y τ).val) *ᵥ ξ) = _
    simp [star_mulVec, weylRep_map, ← mulVec_transpose, conjTranspose_transpose, Function.comp_def]
  -- `MixedCartanEmbedding.intertwines` turns the action on `ξ` into a Kronecker product of two
  -- Schur matrices.
  rw [realPairWeil_one_polyVector, h_conj]
  simp only [fockPoly, LinearMap.comp_apply, mulVecLin_apply, fockRowSubst_tensorPoly,
    MixedCartanEmbedding.intertwines]
  rfl

/-! ### Joint harmonics and the edge -/

/-- The product of minors at the infinite place w. Order the rows by decreasing η·l', with
l' = `O.paramV w`, and the columns of sign η by `O.numbering`. It is the product over η = ±1 and
p < n of the minor (the determinant of `New.staircaseBlock`) on the first p rows and columns for η,
raised to the power k⁺(w, p) = `O.colsPlus w p` for η = 1 and k⁻(w, p) = `O.colsMinus w p` for
η = −1. -/
noncomputable def productOfMinors (O : DescentPair E r n) (w : InfinitePlace E) :
    MvPolynomial (n × r) ℂ :=
  ∏ η : ℤˣ, ∏ p : Fin (Fintype.card n),
    (staircaseBlock O.signs O.numbering (O.paramV w) η p).det ^
      (if η = 1 then O.colsPlus w else O.colsMinus w) p

omit [DecidableEq n] in
/-- For each place `w` and index `a`, the position `decreasingPosition` of `a` in `O.paramV w` (the
number of entries larger than the one at `a`) is `Fintype.equivFin n a`. Its position in
`-O.paramV w` is the reversed index `(Fintype.equivFin n a).rev`. -/
lemma decreasingPosition_paramV (O : DescentPair E r n) (w : InfinitePlace E) (a : n) :
    decreasingPosition (O.paramV w) a = Fintype.equivFin n a ∧
      decreasingPosition (-O.paramV w) a = (Fintype.equivFin n a).rev := by
  obtain ⟨f, hf⟩ : ∃ f : n ≃ Fin (Fintype.card n), ∀ a : n,
      decreasingPosition (O.paramV w) a = f a ∧ decreasingPosition (-O.paramV w) a = (f a).rev :=
    exists_equiv_decreasingPosition (O.isHCParam_paramV w).1
  -- `hcParameter` is strictly decreasing and takes the value `O.paramV w a` at both numbers.
  have h_eq : (Fintype.equivFin n a : ℕ) = decreasingPosition (O.paramV w) a :=
    hcParameter_strictAnti.injective (O.isHCParam_paramV.eq_hcParameter w a)
  simp [Fin.val_rev, h_eq, hf a]

/-- The Fock polynomial `O.fockPoly` of `highestVector O.columnCount O.paramV` (the highest vector
of weight `O.columnCount` for the parameter `O.paramV`) is the product over the infinite places w of
the products of minors `O.productOfMinors w`, each in the variables of w. -/
lemma fockPoly_highestVector (O : DescentPair E r n) :
    O.fockPoly (highestVector O.columnCount O.paramV) =
      ∏ w : InfinitePlace E, (O.productOfMinors w).rename (w, ·) := by
  -- An evaluation vector gives a product of powers of minors.
  have h_minors (η : ℤˣ) (k : InfinitePlace E → ℕ → ℕ) (pos : n → ℕ) :
      letterPoly O.signs O.numbering η k (weylEval (fun _ ↦ n) k (permArray fun _ (a : n) ↦ pos a))
        =
        ∏ w : InfinitePlace E, ∏ p : Fin (Fintype.card n),
          rename (w, ·) (of fun i j : Fin p ↦ ∑ a : n, ∑ c : r,
            if pos a = i ∧ O.signs c = η ∧ O.numbering c = j.val then X (a, c) else 0).det ^ k w
              p := by
    simp [letterPoly, weylKernel, highestPoly, permArray, Matrix.map, tableauPoly, minor,
      AlgHom.map_det, rowSubst, ite_and, fockLetters, apply_ite, sum_filter]
  -- `MixedCartanEmbedding.top` sends the highest vector to a tensor of two evaluation vectors.
  simp [productOfMinors, staircaseBlock, decreasingPosition_paramV, fockPoly, highestVector,
    MixedCartanEmbedding.top, prod_mul_distrib, h_minors]

/-- If l fits O, consider the standard Fock dual pair on the variables n × r with signs 1 on the
rows and `O.signs` on the columns and weights r₋ (the number of minus signs) and
−(⌊n/2⌋ + `O.weight w`). For it the product of minors `O.productOfMinors w` is nonzero, harmonic on
both sides, and highest (`IsJointHighest`) for the rows, ordered by `O.paramV w`, of weight the
lowest K-type of this parameter, and for the columns, ordered by −l_w, of weight
`New.staircaseWeight`. -/
lemma FitsParams.isJointHighest_productOfMinors {O : DescentPair E r n}
    {l : InfinitePlace E → r → ℤ} (h_fits : O.FitsParams l) (w : InfinitePlace E) :
    (FockDualPair.std 1 O.signs (negCount O.signs)
        (-((Fintype.card n / 2 : ℕ) + O.weight w))).IsJointHighest
      (O.paramV w) (-l w) (O.productOfMinors w) (toHCParam 1 (O.paramV w)).lowestKType
      (staircaseWeight n O.signs O.numbering
        (fun η : ℤˣ ↦ if η = 1 then O.colsPlus w else O.colsMinus w)
        (-((Fintype.card n / 2 : ℕ) + O.weight w))) := by
  refine isJointHighest_prod_det_pow_staircaseWeight
    (h_fits.paramsCorrespond w).hasGap_left.injective
    (O.isHCParam_paramV w).1 (h_fits.numbering_eq w) _ (fun η ↦ ?_) ?_ fun a ↦ ?_
  · -- No minor is larger than the number of columns of its sign.
    fin_cases η
    exacts [fun i hi _ ↦ h_fits.colsPlus_eq_zero w i hi,
      fun i hi _ ↦ h_fits.colsMinus_eq_zero w i hi]
  · -- Minors of opposite signs fit into the rows, as `r₊ + r₋ = card r < card n`.
    have h_signs : card {c // O.signs c = 1} + negCount O.signs = card r := by
      simpa [Fintype.card_subtype, negCount] using card_congr (.sigmaFiberEquiv O.signs)
    have h_rank : card r < card n := O.rank_lt
    intro i j hij
    by_cases hi : card {c // O.signs c = 1} < i
    · exact Or.inl (h_fits.colsPlus_eq_zero w i hi)
    · exact Or.inr (h_fits.colsMinus_eq_zero w j (by omega))
  · -- The weight on the rows is the lowest K-type of `O.paramV w`: unfold both and split the sum
    -- over the minors of sign `-1`, using that the orders of `± O.paramV w` are reverse.
    have h_lt : decreasingPosition (O.paramV w) a < card n := by simp [decreasingPosition_paramV]
    have h_split :
        ∑ i ∈ Ico 1 (card n - decreasingPosition (O.paramV w) a), (O.colsMinus w i : ℤ) +
            ∑ i ∈ Ico (decreasingPosition (-O.paramV w) a + 1) (card n), (O.colsMinus w i : ℤ) =
          ∑ i ∈ Ico 1 (card n), (O.colsMinus w i : ℤ) := by
      have h_rev : decreasingPosition (-O.paramV w) a + 1 = card n - decreasingPosition (O.paramV w)
        a := by
        grind [decreasingPosition_paramV]
      rw [h_rev, sum_Ico_consecutive _ (by omega) (by omega)]
    simp [subtype_card, Int.units_ne_iff_eq_neg, vacuumWeight, detExp, sum_Ico_reflect,
      diagramWeight_apply, ← Ico_succ_left_eq_Ioo, O.isHCParam_paramV.lowestKType_eq,
      sum_add_distrib, negCount, rankAt]
    omega

/-- If l fits O, the lowest K-type of −l_w on W is `New.staircaseWeight`, the column weight of the
staircase, that is, of the product over both signs and all p < n of the leading p × p minors to the
powers k⁺(p) = `O.colsPlus w p` (sign 1) and k⁻(p) = `O.colsMinus w p` (sign −1), for the weight
−(⌊n/2⌋ + `O.weight w`). -/
lemma FitsParams.lowestKType_eq_staircaseWeight {O : DescentPair E r n}
    {l : InfinitePlace E → r → ℤ} (h_fits : O.FitsParams l) (w : InfinitePlace E) (c : r) :
    (toHCParam O.signs (-l w)).lowestKType c =
      staircaseWeight n O.signs O.numbering
        (fun η : ℤˣ ↦ if η = 1 then O.colsPlus w else O.colsMinus w)
        (-((Fintype.card n / 2 : ℕ) + O.weight w)) c := by
  -- A joint harmonic `Q` for the two lowest K-types exists by `paramsCorrespond`, and it spans the
  -- polynomials with the properties of the product of minors. So both have the same column weight.
  let γ : ℤ := (card n / 2 : ℕ) + O.weight w
  let T : FockDualPair (1 : n → ℤˣ) O.signs (n × r) :=
    FockDualPair.std 1 O.signs (negCount O.signs) (-γ)
  let ν : r → ℤ := staircaseWeight n O.signs O.numbering
    (fun η ↦ if η = 1 then O.colsPlus w else O.colsMinus w) (-γ)
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (n × r) ℂ, IsJointHarmonic T (O.paramV w) (-l w) Q :=
    (h_fits.paramsCorrespond.isMatch w).exists_isJointHarmonic
  obtain ⟨h_ne, ⟨h_torus, h_cols⟩, h_harm, h_rows, h_harm_swap⟩ :
      T.IsJointHighest (O.paramV w) (-l w) (O.productOfMinors w)
        (toHCParam 1 (O.paramV w)).lowestKType ν :=
    h_fits.isJointHighest_productOfMinors w
  obtain ⟨a, ha⟩ : ∃ a : ℂ, O.productOfMinors w = a • Q :=
    hQ.exists_eq_smul_of_row_weight h_harm h_harm_swap h_rows h_cols
  -- Compare the eigenvalues of the column torus on the nonzero polynomial `a • Q`.
  have h_eigen : T.swap.oscRows.E c c (O.productOfMinors w) =
      ((toHCParam O.signs (-l w)).lowestKType c : ℂ) • O.productOfMinors w := by
    obtain ⟨h_torus_Q, -⟩ := hQ.isJointHighest.isKHighest_cols
    rw [ha, map_smul, h_torus_Q, smul_comm]
  have h_cast : ((toHCParam O.signs (-l w)).lowestKType c : ℂ) = ν c :=
    (smul_left_inj h_ne).1 (h_eigen.symm.trans (h_torus c))
  exact Int.cast_injective h_cast

/-- If l fits O, the product of minors at w is a joint harmonic for (V, W), with weights r₋ (the
number of minus signs of W) and −(⌊n/2⌋ + `O.weight w`) and parameters `O.paramV w` and −l_w. -/
lemma FitsParams.isJointHarmonic_productOfMinors {O : DescentPair E r n}
    {l : InfinitePlace E → r → ℤ} (h_fits : O.FitsParams l) (w : InfinitePlace E) :
    IsJointHarmonic
      (FockDualPair.std 1 O.signs (negCount O.signs) (-((Fintype.card n / 2 : ℕ) + O.weight w)))
      (O.paramV w) (-l w) (O.productOfMinors w) := by
  refine ⟨h_fits.paramsCorrespond.isMatch w, ?_⟩
  rw [funext (h_fits.lowestKType_eq_staircaseWeight w)]
  exact h_fits.isJointHighest_productOfMinors w

/-- Let the parameter l fit O, let l' = `O.paramV`, let r₋ be the number of minus signs of W and
γ_w = ⌊n/2⌋ + `O.weight w`. There are polynomials Φ_w, one for each infinite place w, such that
Φ_w is a joint harmonic for (V, W) with weights r₋, −γ_w and parameters l'_w, −l_w, and the
polynomial `O.fockPoly` of the highest vector of l' is the product of the Φ_w, each in the variables
of w. Moreover, the lowest K-type of −l_w is `New.staircaseWeight`, the column weight of a product
of leading p × p minors of the two signs to the powers k⁺ = `O.colsPlus w` and k⁻ = `O.colsMinus w`.
-/
lemma FitsParams.exists_isJointHarmonic (O : DescentPair E r n) {l : InfinitePlace E → r → ℤ}
    (h_fits : O.FitsParams l) :
    (∃ Φ : InfinitePlace E → MvPolynomial (n × r) ℂ,
      (∀ w : InfinitePlace E, IsJointHarmonic
        (FockDualPair.std 1 O.signs (negCount O.signs) (-((Fintype.card n / 2 : ℕ) + O.weight w)))
        (O.paramV w) (-l w) (Φ w)) ∧
      O.fockPoly (highestVector O.columnCount O.paramV) = ∏ w : InfinitePlace E,
        (Φ w).rename (w, ·)) ∧
    ∀ (w : InfinitePlace E) (c : r), (toHCParam O.signs (-l w)).lowestKType c =
      staircaseWeight n O.signs O.numbering
        (fun η : ℤˣ ↦ if η = 1 then O.colsPlus w else O.colsMinus w)
        (-((Fintype.card n / 2 : ℕ) + O.weight w)) c :=
  ⟨⟨O.productOfMinors, h_fits.isJointHarmonic_productOfMinors, O.fockPoly_highestVector⟩,
    h_fits.lowestKType_eq_staircaseWeight⟩

variable (O : DescentPair E r n) [WeilData E]

/-- Suppose W has positive rank (`Nonempty r`) and l fits the descent pair O (`O.FitsParams l`). Let
v⁺ = `New.highestVector` for l' = `O.paramV`, and let P_{v⁺} be its polynomial `O.fockPoly`. Then
the Fock vector of P_{v⁺} is an edge from `New.typeKernel l O.signs` to `New.typeKernel O.paramV 1`.
Here `New.typeKernel` is the product over the infinite places of the discrete series kernels, and an
edge (`New.IsEdge`) is a half edge in both directions between two such kernels. -/
lemma FitsParams.isEdge [Nonempty r] {l : InfinitePlace E → r → ℤ} (h_fits : O.FitsParams l) :
    IsEdge
      (realPairWeil (fun _ ↦ negCount O.signs)
        fun w : InfinitePlace E ↦ (Fintype.card n / 2 : ℕ) + O.weight w)
      (typeKernel l O.signs) (typeKernel O.paramV 1)
      (O.fockPoly (highestVector O.columnCount O.paramV)) := by
  obtain ⟨⟨Φ, h_joint, h_prod⟩, -⟩ := h_fits.exists_isJointHarmonic
  have : Nonempty n := .map O.incl inferInstance
  simpa only [h_prod] using isEdge_of_isJointHarmonic h_joint

/-! ### The descent as the conjugate of a lift -/

/-- For a descent pair (W, V), x real in U(V) and k in the level of V, the Weil operator of (1, (x,
k)) of the theta kernel sends `O.fockDatum` at conj ξ to `O.levelChar k` times `O.fockDatum` at
conj(ρ(x)ξ), where ρ = `New.conjWeylRep`. -/
lemma omega_fockDatum_star (x : GInf E 1) (k : O.levelGroup) (ξ : WeylIndex n O.columnCount → ℂ) :
    O.pairThetaKernel.ω (1, x, k.val) (O.fockDatum (star ξ)) =
      O.levelChar k • O.fockDatum (star (conjWeylRep O.columnCount O.detExp x ξ)) := by
  -- `x` acts on the Fock vector by `realPairWeil_fockPoly`, and `k` multiplies `O.blockDatum` by
  -- the character of the level (`omega_blockDatum_eq_smul` with trivial component in `U(W)`).
  let j := levelOf.reduction O.placeAt (descentResidueLevel O.toLevelPlaces O.incl) k
  have h_reduce : stdLevel.reduceFamily O.placeAt ⟨k, levelOf_le_stdLevel k.prop⟩ =
      firstBlockHom O.toLevelPlaces O.incl (stdLevel.reduceFamily O.chosenPlace 1) * j.val := by
    rw [map_one, map_one, one_mul]
    rfl
  have h_fin : pairWeil O.W (stdSpace E n) O.charW O.charV ((1, 1), 1, k.val) O.blockDatum.val =
      O.levelChar k • O.blockDatum.val := by
    simpa [j] using O.omega_blockDatum_eq_smul 1 ⟨k, levelOf_le_stdLevel k.prop⟩ j h_reduce
  refine (pairWeil_integrated_all 1 1 x k.val _ O.blockDatum.val).trans ?_
  rw [realPairWeil_fockPoly, h_fin, map_smul]

open ComplexConjugate in
/-- For rational γ in U(I_n) and k in the level, the kernel `New.DescentPair.conjKernel` with vector
c(k)ρ(γ)v at (g, γxk) equals that with vector v at (g, x). Here ρ = `New.Space.weightRep` and
c = `New.DescentPair.levelChar`. -/
lemma conjKernel_equivariant (γ : U (stdSpace E n).J) (k : O.levelGroup)
    (v : WeylIndex n O.columnCount → ℂ) (g : G E O.signs) (x : Gf E n) :
    O.conjKernel g (stdEmbFin γ * x * k.val)
        (O.levelChar k • (stdSpace E n).weightRep O.columnCount O.detExp γ v) =
      O.conjKernel g x v := by
  -- Move the real part of `γ` and `k⁻¹` onto the datum by `omega_fockDatum_star`; the character has
  -- modulus 1, so its value at `k⁻¹` is the conjugate of its value at `k`.
  have h_inv : O.levelChar k⁻¹ = conj (O.levelChar k) := by
    rw [map_inv, Complex.inv_eq_conj (LevelPlaces.isOfFinOrder_level_char k).norm_eq_one]
  have h_move : O.fockDatum (star (O.levelChar k • (stdSpace E n).weightRep O.columnCount O.detExp γ
    v)) =
      O.pairThetaKernel.ω (1, ((stdSpace E n).ratEmbed γ).1, (k⁻¹).val) (O.fockDatum (star v)) := by
    rw [O.omega_fockDatum_star]
    simp [h_inv, weightRep_apply]
  have h_point : ((g, 1, stdEmbFin γ * x * k.val) *
      (1, ((stdSpace E n).ratEmbed γ).1, (k⁻¹).val) : G E O.signs × G E (1 : n → ℤˣ)) =
      (g, (stdSpace E n).ratEmbed γ * (1, x)) := by
    simp [Prod.mul_def]
    rfl
  simp only [conjKernel, IsLinearMap.mk'_apply, h_move, ← pairTheta_mul, h_point]
  -- The theta kernel is left invariant under rational points.
  exact congrArg conj (O.pairThetaKernel.swap.theta_rat_mul _ ⟨γ, rfl⟩ (1, x))

/-- The normalized descent θΞ = `O.normalizedDescent Ξ`, for a form `Ξ : O.FormV` on V, equals
d · [`stdLevel` : `O.levelGroup`] times the descent of Ξ♮ from V to W by the datum
`O.fockDatum v⁺` = v_{P_{v⁺}} ⊗ `O.blockDatum`. Here d, the dimension of the Weyl module of
`O.columnCount`, is the number of elements of `WeylIndex n O.columnCount`. v⁺ is the highest vector
for `O.paramV`. Ξ♮ = `ofAlgForm O.paramV 1 Ξ` is the function g ↦ ⟨v⁺, ρ(g_∞⁻¹) Ξ(g_f)⟩ on U(V)(𝔸),
the signs 1 saying that V is definite. -/
lemma normalizedDescent_eq_smul_star_lift_swap (Ξ : O.FormV) :
    O.normalizedDescent Ξ = (Fintype.card (WeylIndex n O.columnCount) * stdLevelIndex O.levelGroup :
      ℂ) •
      star (lift O.pairThetaKernel.swap (O.fockDatum (highestVector O.columnCount O.paramV))
        (star (ofAlgForm O.paramV 1 Ξ.val))) := by
  ext y
  let v : WeylIndex n O.columnCount → ℂ := highestVector O.columnCount O.paramV
  let Φ : G E (1 : n → ℤˣ) → ℂ :=
    star fun x ↦ pairTheta O.W (stdSpace E n) O.charW O.charV (O.fockDatum (star v)) (y, x)
  -- The conjugate lift at `y` is the integral of the conjugate kernel `Φ` against the form.
  have h_lift :
      star (lift O.pairThetaKernel.swap (O.fockDatum v) (star (ofAlgForm O.paramV 1 Ξ.val))) y =
        ∫ x, Φ x * ofAlgForm O.paramV 1 Ξ.val x ∂(stdSpace E n).quotMeasure := by
    simp [lift, ← integral_conj, Φ, v, star_highestVector, pairTheta]
  have h_aut : (stdSpace E n).IsAutomorphic Φ := by
    obtain ⟨K, K', h_level⟩ := exists_level_pairWeil O.charW O.charV O.blockDatum.prop
    refine (O.pairThetaKernel.swap.isAutomorphic K' (fun k hk ↦ ?_) y).conj
    change pairWeil O.W (stdSpace E n) O.charW O.charV ((1, 1), 1, k) (O.fockDatum (star v)) = _
    rw [pairWeil_integrated_fin, h_level 1 (one_mem K) k hk]
  -- `Φ (x, g)` is `O.conjKernel y g` of the translate of the highest vector by the real point `x`.
  have h_real (x : GInf E (1 : n → ℤˣ)) (g : Gf E n) :
      Φ (x, g) = O.conjKernel y g (conjWeylRep O.columnCount O.detExp x v) := by
    have h_move : pairWeil O.W (stdSpace E n) O.charW O.charV (1, x, 1) (O.fockDatum (star v)) =
        O.fockDatum (star (conjWeylRep O.columnCount O.detExp x v)) := by
      simpa using O.omega_fockDatum_star x 1 v
    simp [conjKernel, Φ, ← h_move, ← pairTheta_mul]
  -- The function `g ↦ O.conjKernel y g (Ξ g)` is invariant under the level, so its integral over
  -- the finite points is the class sum that defines `O.normalizedDescent`.
  have h_inv : O.levelGroup ≤ rightStabilizer fun g : Gf E n ↦ O.conjKernel y g (Ξ.val.val g) := by
    intro k hk g
    have h_law := O.conjKernel_equivariant 1 ⟨k, hk⟩ (Ξ.val.val g) y g
    rw [← levelSpace_smoothFormRep_apply Ξ.prop] at h_law
    simpa using h_law
  rw [Pi.smul_apply, h_lift,
    integral_mul_eq_classIntegral O.isHCParam_paramV O.levelGroup h_aut (O.conjKernel y) h_real,
    classIntegral_eq_classSum h_inv]
  simp [field, normalizedDescent, -Fintype.card_pi]

end New.DescentPair

/-!
## Residue rings and level indices for the modulus of level places

`X.levelModulus 1` is the product of the places of `X : New.LevelPlaces E`; we consider its quotient
ring.
-/

namespace New.LevelPlaces

open Matrix Fintype

variable {N : Type} [Fintype N] [DecidableEq N] {E : Type} [Field E] [CMType E]

/-- Let `X` be a choice of level places: the chosen places and the places of the twist. An element
of `stdLevel E N`, the stabiliser of the standard lattice in the finite adelic unitary group,
reduces to `1` modulo `X.levelModulus 1`, the product of all places of `X`, exactly if it reduces
to `1` modulo each place of `X`. -/
lemma ker_reductionGL_eq (X : LevelPlaces E) :
    (X.levelModulus 1).reductionGL.ker = (stdLevel.reduceFamily (n := N) X.placeAt).ker := by
  -- By the Chinese remainder theorem for matrices, it suffices to reduce at each place of `X`.
  ext k
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, funext_iff, Units.ext_iff,
    Modulus.matrix_eq_iff_map_modulusResidue_eq X.apart.injective X.ideal_levelModulus_one]
  refine forall_congr' fun i ↦ ?_
  rw [Rows.reductionGL_map_modulusResidue, Units.ext_iff]
  simp [stdLevel.reduceFamily]

/-- The quotient ring of `X.levelModulus e`, the modulus `M ^ e Q`, has as order the `e`-th power of
the product of the norms of the places of `M`, times the product of the norms of the places of
`Q`. -/
lemma card_levelModulus_residueRing (X : LevelPlaces E) (e : ℕ) :
    card (X.levelModulus e).ResidueRing =
      (∏ i : X.ChosenIndex, (X.chosenPlace i).q) ^ e * ∏ i : X.TwistIndex, (X.twistPlace i).q := by
  -- The cardinality of the residue ring is the absolute norm of the ideal, which is multiplicative.
  rw [card_eq_nat_card]
  rw [← Ideal.absNorm_eq_natCard]
  simp [levelModulus]

variable (N)

/-- Let `R` be the residue ring of `X.levelModulus 1`, the modulus M·Q, where M and Q are the
products of the chosen places and of the places of the twist of X. Then the order of `GL N R` is the
level index `stdLevelIndex (levelOf X.placeAt ⊥)`, with ⊥ the trivial subgroup. -/
lemma card_GL_levelModulus (X : LevelPlaces E) :
    card (GL N (X.levelModulus 1).ResidueRing) = stdLevelIndex (levelOf (n := N) X.placeAt ⊥) := by
  -- The level is the kernel of reduction modulo `X.levelModulus 1`, the preimage of the trivial
  -- subgroup of `GL N ResidueRing`; its index is that of the trivial subgroup.
  have h_level : levelOf (n := N) X.placeAt ⊥ = (X.levelModulus 1).levelOfSubgroup ⊥ := by
    rw [levelOf, MonoidHom.comap_bot, ← ker_reductionGL_eq, ← MonoidHom.comap_bot]
  rw [h_level, Modulus.stdLevelIndex_levelOfSubgroup, Subgroup.index_bot, card_eq_nat_card]

end New.LevelPlaces

end

end GrhPort1

-- New.OneLift.TestedForms
section GrhPort2

/-!
# Point forms, Hecke adjoints and false lifts on the definite space of a descent pair

This file studies algebraic forms on the definite space `V = I_n` of a descent pair `O`
(`New.DescentPair`). The pair gives a space `W` of rank `r`, an embedding `O.incl` of `r` into `n`,
and places indexed by `O.ChosenIndex` (the set M of chosen places) and `O.TwistIndex` (the set Q of
the twist). For each `σ ∈ Aut ℂ`, `New.LevelPlaces.LevelForm.innerAt σ` is `σ⁻¹` of the inner
product of the `σ`-conjugates of two forms. Point forms, supported on one class, have explicit inner
products and descents, and the Hecke polynomial `H_w(X)` at a split place has an explicit adjoint
for these pairings. Let `Z` (in use, the space of lifts) lie in the image of a central idempotent
`e₀` and be killed by `H_w(X_*)`, where `X_* = O.liftHeckeRoot w`. On forms orthogonal to the false
lifts, the orthogonal projection (for `σ = 1`) to `Z` does not increase the norm at any `σ`.

## Main definitions and results

* `New.Rows.IsPointLift`, `New.Rows.exists_isPointLift`, `New.Rows.pointLift`: an element `A` of the
  integral level with prescribed columns at `O.ChosenIndex` and rows at `O.TwistIndex`.
* `New.Rows.pointForm`: the point form at `h A`; `New.Rows.inner_pointForm` and
  `New.Rows.normalizedDescent_pointForm` compute its inner products and its descent
  `New.DescentPair.normalizedDescent`, whose finite datum is `New.Rows.pointFormDatum`.
* `New.LevelPlaces.LevelForm.innerAt_heckePolyOnForms` computes the adjoint of `H_w(X)` for the
  pairing `innerAt σ`.
* `New.DescentPair.falseLiftsAt`, `New.DescentPair.IsOrthogonalToFalseLifts`,
  `New.DescentPair.IsTestForm`: false lifts, the forms orthogonal to them, and the integral ones
  among these for a fixed `e₀` and `Z = ker O.normalizedDescent`.
* `New.Selmer.DenominatorLe`: a bound on the ℓ-adic denominator of the projection to a subspace Z.
* `New.DescentPair.normSqAt_starProjection_le`: on forms orthogonal to the false lifts the
  projection to Z does not increase the norm at σ.

Notions from other files:
* `New.DescentPair`: A descent pair: places M and Q, a space W of rank r with numbered basis
  vectors, an embedding of the index set r into the larger index set n, weights k⁺ and k⁻, and a
  character μ whose tame part is trivial off these places.
* `New.DescentPair.FormV`: the algebraic forms on V = I_n with the weight, level and character of
  the pair; the level sits at two finite sets of split places, M and Q.
* `New.DescentPair.heckePolyOnForms`: the operator H_w(X) = ∑_i (−X)^i q^{i(i−1)/2} T_{w,i} on
  forms, for a split place w that, with its conjugate, is off M and Q;
  `New.DescentPair.liftHeckeRoot` w is the value X_* at which it is taken.
* `New.DescentPair.normalizedDescent`: the descent, a linear map from forms Ξ on V to functions on
  U(W)(𝔸): its value at g is the class sum over h, for `New.DescentPair.levelGroup`, of
  `New.DescentPair.conjKernel` at g and h applied to Ξ(h). It is adjoint to the lift from W
  (`New.DescentPair.inner_thetaLift`).
* `New.LevelPlaces.placeAt`: the chosen places and the places of Q as one family, indexed by
  `O.ChosenIndex ⊕ O.TwistIndex`.

## Relation to the literature

See `New.OneLift.ComparisonOperator.GluingMaps` and `New.OneLift.LiftVolumeHeight` for related
work.
-/

/-!
## Point forms with prescribed finite datum: inner products and descent

Moving the point by an element `A` of the integral level changes the block datum `Ψ(T)` of the
descent to `Ψ(A⁻¹ T)`.
-/

namespace New.Rows

open Matrix NumberField ComplexConjugate

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] {O : DescentPair E r n}

/-- The element `k` of the integral level `New.stdLevel` has component 1 at every finite place
other than those of M and Q (the set `O.places`) and their conjugates, its reductions at the chosen
places `O.placeAt (Sum.inl i)` have the columns `Y i` at the indices `O.incl`, and its reductions at
the places `O.placeAt (Sum.inr i)` of the twist have unit vectors in the rows `e`. Columns are
selected by `inclMatrix R u`, the matrix whose columns are the unit vectors at the indices `u`. -/
structure IsPointLift (Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i))))
    (e : r ↪ n) (k : stdLevel E n) : Prop where
  /-- `k` is supported on the places of `O` and their conjugates. -/
  mem_supportedOn : (k : Gf E n) ∈ Gf.supportedOn n O.places
  /-- At a place of `O.ChosenIndex` the columns `O.incl` of the reduction of `k` form `Y i`. -/
  columns_eq (i : O.ChosenIndex) :
    (stdLevel.reduceAt (O.placeAt (Sum.inl i)) k).val *
      inclMatrix (ResField (O.placeAt (Sum.inl i))) O.incl = Y i
  /-- At a place of `O.TwistIndex` the row `e j` of the reduction of `k` is the unit vector
  `O.incl j`. -/
  rows_eq (i : O.TwistIndex) :
    (stdLevel.reduceAt (O.placeAt (Sum.inr i)) k).valᵀ * inclMatrix
      (ResField (O.placeAt (Sum.inr i))) e =
      inclMatrix (ResField (O.placeAt (Sum.inr i))) O.incl

/-- Given matrices `Y i` of full column rank over the residue fields at the places of
`O.ChosenIndex` and `r` distinct rows `e`, there is an element `k` of the integral level
`New.stdLevel` with `IsPointLift Y e k`: it is supported on the places of `O`, has the columns `Y i`
at `O.ChosenIndex`, and has unit vectors in the rows `e` at `O.TwistIndex`. -/
lemma exists_isPointLift {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n) :
    ∃ k : stdLevel E n, IsPointLift Y e k := by
  -- At the places of `O.ChosenIndex` extend `Y i` to an invertible matrix `A i`; at those of
  -- `O.TwistIndex` take `B i` whose columns `e` are the unit vectors `O.incl`. Lift the family
  -- `(A, Bᵀ)` to one element of `stdLevel`.
  have h_chosen (i : O.ChosenIndex) : ∃ A : GL n (ResField (O.placeAt (.inl i))),
      A.val * inclMatrix _ O.incl = Y i :=
    exists_GL_mul_inclMatrix O.incl (hY i)
  choose A hA using h_chosen
  have h_twist (i : O.TwistIndex) : ∃ B : GL n (ResField (O.placeAt (.inr i))),
      B.val * inclMatrix _ e = inclMatrix _ O.incl :=
    exists_GL_mul_inclMatrix e (inclMatrix_mulVecLin_injective O.incl _)
  choose B hB using h_twist
  obtain ⟨k, hk_supp, h_red⟩ : ∃ k : stdLevel E n, k.val ∈ Gf.supportedOn n O.places ∧
      stdLevel.reduceFamily O.placeAt k = Sum.rec A fun i ↦ transposeGL (B i) :=
    exists_reduceFamily_eq _
  refine ⟨k, hk_supp, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [show stdLevel.reduceAt (O.placeAt (.inl i)) k = A i from congrFun h_red (.inl i)]
    exact hA i
  · rw [show stdLevel.reduceAt (O.placeAt (.inr i)) k = transposeGL (B i)
      from congrFun h_red (.inr i)]
    exact hB i

variable (O) in
/-- The map sending `v` to the form `δ_h (v)` on `V = I_n` (`New.deltaForm`), supported on the class
of the point `h` of the finite unitary group `Gf E n`: its value at `y` is the sum of
`O.levelChar (h⁻¹ γ y) • ρ γ⁻¹ v` over the rational `γ` (embedded by `embFin`) with `h⁻¹ γ y` in the
level group of `O`. Here `ρ` is the representation whose highest weight is given by `O.columnCount`
and the determinant exponents `O.detExp`, and `WeylIndex n O.columnCount` indexes the coordinates of
its vectors. -/
noncomputable def classForm (h : Gf E n) : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] O.FormV :=
  deltaForm (stdSpace E n).embFin ((stdSpace E n).weightRep O.columnCount O.detExp) O.levelChar h

/-- The inner product of two forms on `V` is the class sum of the pairings of their values under
`gramForm`, the hermitian form `(ξ, η) ↦ ξ* G η` of the integral Gram matrix `G` of the weight. The
class sum `stdClassSum` of a function `f` for the level group of `O` is the sum of
`f (g_c) / #Aut (g_c)` over the double cosets `c` of the rational points and that group. -/
lemma inner_eq_stdClassSum_gramForm (φ φ' : O.FormV) :
    inner ℂ φ φ' = stdClassSum O.levelGroup fun g : Gf E n ↦ gramForm (φ g) (φ' g) :=
  LevelPlaces.LevelForm.innerAt_eq_stdClassSum 1 φ φ'

/-- Let `h` be a point of the finite unitary group `Gf E n` of `V`. The inner product of the form
`δ_h (v) = classForm O h v`, supported on the class of `h`, with a form `φ` is the Gram pairing
`gramForm` of `v` with the value of `φ` at `h`. -/
lemma inner_classForm (h : Gf E n) (φ : O.FormV) (v : WeylIndex n O.columnCount → ℂ) :
    inner ℂ (classForm O h v) φ = gramForm v (φ h) := by
  -- The inner product is a class sum. By `classSum_deltaForm` the class sum of an invariant
  -- pairing against `δ_h (v)` is the value of the pairing at the point.
  let L (g : Gf E n) : (WeylIndex n O.columnCount → ℂ) →+ ℂ := (gramForm.flip (φ g)).toAddMonoidHom
  have h_sum : inner ℂ (classForm O h v) φ =
      stdClassSum O.levelGroup fun g : Gf E n ↦ L g (classForm O h v g) :=
    inner_eq_stdClassSum_gramForm (classForm O h v) φ
  refine h_sum.trans (classSum_deltaForm L fun γ k ↦ ?_)
  set ρ : Representation ℂ (U (stdSpace E n).J) (WeylIndex n O.columnCount → ℂ) :=
    (stdSpace E n).weightRep O.columnCount O.detExp
  have h_equivariant : φ ((stdSpace E n).embFin γ * h * k) = O.levelChar k • ρ γ (φ h) :=
    levelSpace_smoothFormRep_apply φ.property γ h k
  have h_unitary : gramForm (ρ γ v) (ρ γ (φ h)) = gramForm v (φ h) := by
    simp only [ρ, Space.weightRep_apply, gramForm_conjWeylRep]
  have h_unit : conj (O.levelChar k) * O.levelChar k = 1 := by
    rw [Complex.conj_mul', (LevelPlaces.isOfFinOrder_level_char k).norm_eq_one]
    simp
  change gramForm (O.levelChar k • ρ γ v) (φ ((stdSpace E n).embFin γ * h * k)) = gramForm v (φ h)
  rw [h_equivariant, LinearMap.map_smulₛₗ₂, map_smul, smul_smul, h_unit, one_smul, h_unitary]

/-- Let `h` be a point of the finite unitary group `Gf E n` of `V` and `g` a point of the adelic
unitary group `G E O.signs` of the space `O.W` of rank `r`. The descent `O.normalizedDescent` is the
linear map, adjoint to the theta lift from `O.W`, that takes forms on `V` to functions on that
group. Its value at `g` on the form `δ_h (v) = classForm O h v`, supported on the class of `h`, is
the complex conjugate of the theta kernel `modKernel` of the pair `(O.W, V)` at `(g, h)`, twisted
by the characters `O.charW`, `O.charV`. Its polynomial is `O.fockPoly (star v)`, the polynomial in
the Fock variables attached linearly to the conjugate weight vector. Its datum is a function of a
matrix `T` modulo `O.levelModulus 2`: it applies `O.residueBlockDatum` to the reductions
`levelResidueAt i` of `T` at the places `i` of M = `O.ChosenIndex` and Q = `O.TwistIndex`. That
datum is 0 unless each reduction at M is the inclusion matrix of `O.incl`, and is then the product
over the places w of Q of `O.tamePart w`, a character of the residue field, at the determinant of
the rows `O.incl`. -/
lemma normalizedDescent_classForm [WeilData E] (h : Gf E n) (v : WeylIndex n O.columnCount → ℂ)
    (g : G E O.signs) :
    O.normalizedDescent (classForm O h v) g = conj
      (modKernel O.W (stdSpace E n) O.charW O.charV (O.levelModulus 2)
      (fun T : Matrix n r (O.levelModulus 2).ResidueRing ↦
        O.residueBlockDatum fun i : O.ChosenIndex ⊕ O.TwistIndex ↦ T.map (levelResidueAt i))
      (O.fockPoly (star v)) g h) := by
  -- The right side is the definition of `O.conjKernel g h v`.
  change O.normalizedDescent (classForm O h v) g = O.conjKernel g h v
  exact classSum_deltaForm (fun x : Gf E n ↦ (O.conjKernel g x).toAddMonoidHom)
    fun γ k ↦ O.conjKernel_equivariant γ k v g h

/-- For matrices `Y i` of full column rank and `r` distinct rows `e`, a chosen element of the
integral level `New.stdLevel` as in `exists_isPointLift`. Its properties are stated in
`isPointLift_pointLift`. -/
noncomputable def pointLift
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n) : stdLevel E n :=
  (exists_isPointLift hY e).choose

lemma isPointLift_pointLift
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n) :
    IsPointLift Y e (pointLift hY e) :=
  (exists_isPointLift hY e).choose_spec

/-- The point form: the map sending `v` to the form `δ_{h A} (v)`, supported on the class of `h A`,
where `A = pointLift hY e`. The finite datum of its descent is `1[T = Y i]` at `O.ChosenIndex` and
`ψ (det T_e)` at `O.TwistIndex`, with `T_e` the rows `e` of `T` (`pointFormDatum`,
`normalizedDescent_pointForm`). -/
noncomputable def pointForm (h : Gf E n)
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n) :
    (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] O.FormV :=
  classForm O (h * pointLift hY e)

/-- The inner product of the point form made from `v` with a form `φ` is the Gram pairing `gramForm`
of `v` with the value of `φ` at the point `h A`, where `A = pointLift hY e`. -/
lemma inner_pointForm (h : Gf E n)
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n)
    (φ : O.FormV) (v : WeylIndex n O.columnCount → ℂ) :
    inner ℂ (pointForm h hY e v) φ = gramForm v (φ (h * pointLift hY e)) :=
  inner_classForm (h * (pointLift hY e : Gf E n)) φ v

open scoped Classical in
/-- The finite datum of the descent of a point form, as a function of families `X` of matrices over
the residue fields at the places of `O`. If `X` equals `Y` at every place of `O.ChosenIndex`, it is
the product over the places `w` of `O.TwistIndex` of `O.tamePart w` of the determinant of the rows
`e` of `X` at `w`; otherwise it is `0`. Here `O.tamePart w` is the character of the residue field at
`w` given by `O`. -/
noncomputable def pointFormDatum
    (Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))) (e : r ↪ n)
    (X : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt i))) : ℂ :=
  if ∀ i : O.ChosenIndex, X (Sum.inl i) = Y i then
    ∏ i : O.TwistIndex, O.tamePart (O.placeAt (Sum.inr i)) ((X (Sum.inr i)).submatrix e id).det
  else
    0

/-- Let `Y i` be matrices of full column rank at the places of M = `O.ChosenIndex` and `e` an
injection choosing `r` rows. Let `A = pointLift hY e` be the chosen integral element whose
reductions have the columns `Y i` at `O.incl` over M, and unit vectors in the rows `e` over
Q = `O.TwistIndex`. Let `X` be a family of matrices over the residue fields at M and Q.
`O.residueBlockDatum` is 0 unless the matrices at M are the inclusion matrix of `O.incl`, and is
then the product over w in Q of `O.tamePart w`, a character of the residue field, at the determinant
of the rows `O.incl`. At the family `A⁻¹ X` it equals `pointFormDatum Y e X`, the same expression
with `Y i` for the inclusion matrix and the rows `e` for `O.incl`. -/
lemma residueBlockDatum_inv_pointLift_mul
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n)
    (X : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt i))) :
    O.residueBlockDatum (fun i : O.ChosenIndex ⊕ O.TwistIndex ↦
        (stdLevel.reduceAt (O.placeAt i) (pointLift hY e)⁻¹).val * X i) =
      pointFormDatum Y e X := by
  classical
  set A : stdLevel E n := pointLift hY e
  have hA : IsPointLift Y e A := isPointLift_pointLift hY e
  have h_chosen (i : O.ChosenIndex) :
      (stdLevel.reduceAt (O.placeAt (.inl i)) A⁻¹).val * X (.inl i) = inclMatrix _ O.incl ↔
        X (.inl i) = Y i := by
    rw [← hA.columns_eq, map_inv, Matrix.coe_units_inv, inv_mul_eq_iff_eq_mul_of_invertible]
  have h_twist (i : O.TwistIndex) :
      ((stdLevel.reduceAt (O.placeAt (.inr i)) A⁻¹).val * X (.inr i)).submatrix O.incl id =
        (X (.inr i)).submatrix e id := by
    -- Rows are selected by transposed inclusion matrices, and those for `O.incl` and `e` differ
    -- by the reduction of `A`, which cancels against that of `A⁻¹`.
    have h_incl : (inclMatrix (ResField (O.placeAt (.inr i))) O.incl)ᵀ =
        (inclMatrix (ResField (O.placeAt (.inr i))) e)ᵀ *
          (stdLevel.reduceAt (O.placeAt (.inr i)) A).val := by
      rw [← hA.rows_eq, transpose_mul, transpose_transpose]
    rw [← inclMatrix_transpose_mul, ← inclMatrix_transpose_mul, h_incl, Matrix.mul_assoc, map_inv,
      Matrix.coe_units_inv, mul_inv_cancel_left_of_invertible]
  simp only [DescentPair.residueBlockDatum, pointFormDatum, h_chosen, h_twist]

/-- Let `Y i` be matrices of full column rank at the places of M = `O.ChosenIndex`, `e` a choice of
`r` rows, and `h` a point of the finite unitary group of `V`. The point form `pointForm h hY e v`
is the form with vector `v` supported on the class of `h A`, where `A = pointLift hY e` is an
integral element with columns `Y i` over M and unit vectors in the rows `e` over
Q = `O.TwistIndex`. Its descent `O.normalizedDescent` (adjoint to the theta lift from `O.W`), at a
point `g` of the adelic unitary group `G E O.signs` of `O.W`, is the complex conjugate of the theta
kernel `modKernel` of the pair `(O.W, V)` at `(g, h)`, twisted by the characters `O.charW`,
`O.charV`. Its polynomial is `O.fockPoly (star v)`, the polynomial in the Fock variables attached
linearly to the conjugate weight vector. Its datum applies `pointFormDatum Y e` to the reductions
`levelResidueAt i` of a matrix modulo `O.levelModulus 2`: this is 0 unless they are `Y i` at M,
and is then the product over w in Q of `O.tamePart w`, a character of the residue field, at the
determinant of the rows `e`. -/
lemma normalizedDescent_pointForm [WeilData E] (h : Gf E n)
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n)
    (v : WeylIndex n O.columnCount → ℂ) (g : G E O.signs) :
    O.normalizedDescent (pointForm h hY e v) g = conj
      (modKernel O.W (stdSpace E n) O.charW O.charV (O.levelModulus 2)
      (fun T : Matrix n r (O.levelModulus 2).ResidueRing ↦
        pointFormDatum Y e fun i : O.ChosenIndex ⊕ O.TwistIndex ↦ T.map (levelResidueAt i))
      (O.fockPoly (star v)) g h) := by
  -- Move `A` from the argument of the kernel into the datum, which becomes `O.residueBlockDatum` of
  -- the reductions of `A⁻¹ T`, times the factor `O.charW (det A) = 1`.
  let A : stdLevel E n := pointLift hY e
  have h_red (T : Matrix n r (O.levelModulus 2).ResidueRing) (i : O.ChosenIndex ⊕ O.TwistIndex) :
      (((O.levelModulus 2).reductionGL A)⁻¹.val * T).map (levelResidueAt i) =
        (stdLevel.reduceAt (O.placeAt i) A⁻¹).val * T.map (levelResidueAt i) := by
    simp [← map_inv]
  rw [pointForm, normalizedDescent_classForm, modKernel_mul_stdLevel_right,
    show (O.charW.val (detFin 1 A.val) : ℂ) = 1 by simp, one_smul]
  simp only [h_red, A, residueBlockDatum_inv_pointLift_mul]

end New.Rows

/-! ## The adjoint of the Hecke polynomial at a split place -/

namespace New

/-- The σ-conjugate pairing `New.LevelPlaces.LevelForm.innerAt σ` on forms on V is the restriction
of a pairing `B` of all smooth forms of the same weight, semilinear for σ⁻¹ ∘ conj ∘ σ in the first
variable, that is invariant under right translation `New.Space.formTranslation`. -/
lemma DescentPair.exists_invariant_pairing_eq_innerAt {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair E r n)
    (σ : ℂ ≃+* ℂ) :
    ∃ B : (stdSpace E n).forms (O.columnCount, O.detExp)
        →ₛₗ[(↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp (σ : ℂ →+* ℂ))]
        (stdSpace E n).forms (O.columnCount, O.detExp) →ₗ[ℂ] ℂ,
      (∀ φ φ' : O.FormV, φ.innerAt σ φ' = B φ.toSmoothForm φ'.toSmoothForm) ∧
      ∀ (g : Gf E n) (x y : (stdSpace E n).forms (O.columnCount, O.detExp)),
        B ((stdSpace E n).formTranslation (O.columnCount, O.detExp) g x)
          ((stdSpace E n).formTranslation (O.columnCount, O.detExp) g y) = B x y := by
  -- By definition `innerAt σ` is the restriction of `smoothPairing` for the Gram form `G`, times
  -- the index of the level.
  let G : (WeylIndex n O.columnCount → ℂ)
    →ₛₗ[(↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp (σ : ℂ →+* ℂ))]
      (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ :=
    Matrix.toLinearMapₛₗ₂' ℂ _ (RingHom.id ℂ) weylGramOver
  have hG (γ : U (stdSpace E n).J) (u v : WeylIndex n O.columnCount → ℂ) :
      G ((stdSpace E n).weightRep O.columnCount O.detExp γ u)
        ((stdSpace E n).weightRep O.columnCount O.detExp γ v) =
        G u v := by
    -- After applying `σ` this is the invariance of `gramForm` on `σ`-conjugates.
    apply σ.injective
    simpa [G, Int.cast_comm, Matrix.toLinearMapₛₗ₂'_apply, gramForm_apply, dotProduct,
      Matrix.mulVec, Finset.mul_sum] using gramForm_map_weightRep σ γ u v
  refine ⟨(stdLevelIndex O.levelGroup : ℂ) • smoothPairing (κ := (O.columnCount, O.detExp)) G hG,
    fun φ φ' ↦ ?_, fun g x y ↦ by simp only [LinearMap.smul_apply, smoothPairing_formTranslation]⟩
  unfold LevelPlaces.LevelForm.innerAt
  rfl

/-- Let w ≠ w̄ be a finite place such that w and w̄ are off the level, that is, outside the places
of M and Q and their conjugates. The operator H_w(X) = `O.heckePolyOnForms` on forms on V is the
polynomial ∑ (−X)^i q^{i(i−1)/2} T_{w,i} in the Hecke operators at w, q the norm of w. Its adjoint
for the σ-conjugate pairing `New.LevelPlaces.LevelForm.innerAt` is H_{w̄}(X'), with
X' = σ⁻¹(conj(σX)). -/
lemma LevelPlaces.LevelForm.innerAt_heckePolyOnForms {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    (σ : ℂ ≃+* ℂ) (φ φ' : O.FormV) {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (hw_star_off : star w ∉ O.places.conjClosure) (X : ℂ) :
    innerAt σ (O.heckePolyOnForms hw hw_off X φ) φ' =
      innerAt σ φ
        (O.heckePolyOnForms (star_injective.ne hw) hw_star_off (σ.symm (star (σ X))) φ') := by
  obtain ⟨B, hB_eq, hB_inv⟩ := O.exists_invariant_pairing_eq_innerAt σ
  rw [hB_eq, hB_eq]
  exact heckePolyOp_adjoint hw B (mem_sphericalAt φ hw_off) (mem_sphericalAt φ' hw_off) hB_inv X

/-!
## False lifts, denominators of lifts and the norm bound for projections

Orthogonal complements and projections refer to the inner product `innerAt 1`.
-/

namespace DescentPair

open LinearMap Complex LevelPlaces.LevelForm Submodule IsSymmetric MonoidHom Module Matrix

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

/-- The operator by which e₀, in the group algebra of ∏_{w ∈ M} GL_r(k_w), acts on forms on V
through the representation `New.DescentPair.formAction`. -/
noncomputable abbrev groupAlgAction (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) : End ℂ O.FormV :=
  O.formAction.asAlgebraHom e₀

/-- The false lifts for a split place `w` off the level: the forms in the image of `e₀` that are
killed by the Hecke polynomial operator `H_w`, at the value `O.liftHeckeRoot w`, and lie in `Z`. In
use `Z` is the orthogonal complement of a space of lifts, or the kernel of the descent
`O.normalizedDescent`. -/
noncomputable abbrev falseLiftsAt {w : FinPlace E} (hw : star w ≠ w)
    (hS : w ∉ O.places.conjClosure) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r))
    (Z : Submodule ℂ O.FormV) : Submodule ℂ O.FormV :=
  (O.groupAlgAction e₀).range ⊓ (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).ker ⊓ Z

/-- The form `y` on `V` is orthogonal to the false lifts `O.falseLiftsAt hw hS e₀ Z` for every split
place `w` off the level. -/
def IsOrthogonalToFalseLifts (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (y : O.FormV) : Prop :=
  ∀ (w : FinPlace E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure),
    y ∈ (O.falseLiftsAt hw hS e₀ Z)ᗮ

open scoped Classical in
/-- The form Ξ is integral above l (at every embedding ℂ → ℂ_l, all values of Ξ have gauge at
most 1: `integralForms`) and orthogonal to the false lifts
(`New.DescentPair.IsOrthogonalToFalseLifts`) for e₀ and Z. Here e₀ is `tupleIdem` at X − 1, that is,
the tensor product over w ∈ M of the idempotents `labelIdem` of GL_r(k_w) attached to the polynomial
X − 1; for W of rank one it is the mean over ∏_{w ∈ M} GL_1(k_w). The space Z is the kernel of the
descent `O.normalizedDescent`, the adjoint of the lift from W. -/
def IsTestForm (l : ℕ) [Fact l.Prime] (Ξ : O.FormV) : Prop :=
  (∀ j : PadicPlace l, Ξ ∈ integralForms j) ∧
  O.IsOrthogonalToFalseLifts (tupleIdem r fun _ : O.ChosenIndex ↦ Polynomial.X - 1)
    O.normalizedDescent.ker Ξ

/-- The `ℓ`-adic place of `ℂ` given by an isomorphism `ι : ℂ ≃ ℚ̄_ℓ`, followed by `ℚ̄_ℓ ⊆ ℂ_ℓ`. -/
noncomputable abbrev _root_.New.PadicPlace.ofIso {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) :
    PadicPlace ℓ :=
  ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩

/-- The place `PadicPlace.ofIso ι` is `ι` followed by `ℚ̄_ℓ ⊆ ℂ_ℓ`. -/
lemma _root_.New.PadicPlace.ιₚ_ofIso {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (z : ℂ) :
    (PadicPlace.ofIso ι).ιₚ z = algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (ι z) :=
  rfl

/-- The projection `pr` to `Z` has denominator at most `exp β` per dimension and row at `ι`: there
is an operator `Λ` on `Z` with `log |ι (det Λ)| ≥ -dim Z * #r * β` such that, for every form `y`
that is integral at `ι` and has `O.IsOrthogonalToFalseLifts e₀ Zᗮ y`, the form `Λ (pr y)` is
integral at `ι`, and its inner product with every form that is integral at every embedding `ℂ → ℂ_ℓ`
has absolute value at most 1 at `ι`. A form is integral (`integralForms`) at an embedding if all its
values have gauge at most 1 there. -/
def _root_.New.Selmer.DenominatorLe {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ)
    (O : DescentPair E r n) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (β : ℝ) : Prop :=
  ∃ Λ : Module.End ℂ Z, Real.exp (-(finrank ℂ Z * (Fintype.card r * β))) ≤ ‖ι Λ.det‖ ∧
    ∀ y ∈ integralForms (PadicPlace.ofIso ι),
      O.IsOrthogonalToFalseLifts e₀ Zᗮ y →
        (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ integralForms (PadicPlace.ofIso ι) ∧
        ∀ y' : O.FormV, (∀ j : PadicPlace ℓ, y' ∈ integralForms j) →
          ‖ι (inner ℂ y' (Λ (Z.orthogonalProjectionOnto y) : O.FormV))‖ ≤ 1

omit [WeilData E] [DecidableEq n] in
/-- For g in ∏_{w ∈ M} GL_r(k_w), the number ∏_w χ_w(det g_w) is a root of unity, where
χ_w = `O.tamePart w` is the tame part at w of the character μ of `O`, a character of the residue
field k_w. -/
lemma isOfFinOrder_prod_tamePart_det (g : O.ChosenGL r) :
    IsOfFinOrder (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) :=
  (CommMonoid.torsion ℂ).prod_mem fun i _ ↦
    isOfFinOrder (O.tamePart (O.chosenPlace i)).toMonoidHom (g i).det.isUnit.isOfFinOrder

/-- Let M = `O.ChosenIndex` be the set of chosen places w of the pair, with residue fields k_w, and
ψ_w = `O.tamePart w` the tame part at w of the character μ of `O`, a character of k_w. In the
action `O.formAction` of ∏_{w ∈ M} GL_r(k_w) on forms on V, an element g acts as ∏_w ψ_w(det g_w)
times right translation by an integral element that reduces at each w in M to the matrix equal to
g_w on the indices `O.incl` and to 1 on the others, and to 1 at the places of Q. For every
automorphism σ of ℂ this action preserves the σ-conjugate pairing: ⟨gx, gy⟩_σ = ⟨x, y⟩_σ. -/
lemma innerAt_formAction (σ : ℂ ≃+* ℂ) (g : O.ChosenGL r) (x y : O.FormV) :
    innerAt σ (O.formAction g x) (O.formAction g y) = innerAt σ x y := by
  -- `O.formAction g` is a translation `T` times a root of unity `c`.
  let c : ℂ := ∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det
  let T : End ℂ ((stdSpace E n).forms (O.columnCount, O.detExp)) :=
    (stdSpace E n).formTranslation (O.columnCount, O.detExp)
      (liftResidue (firstBlockHom O.toLevelPlaces O.incl g))
  have h_act (z : O.FormV) : (O.formAction g z).toSmoothForm = c • T z.toSmoothForm := rfl
  have h_norm : ‖σ c‖ = 1 :=
    (isOfFinOrder σ.toMonoidHom (O.isOfFinOrder_prod_tamePart_det g)).norm_eq_one
  have h_unit : σ.symm (star (σ c)) * c = 1 := by
    apply σ.injective
    simp [conj_mul', h_norm]
  obtain ⟨B, hB_eq, hB_inv⟩ := O.exists_invariant_pairing_eq_innerAt σ
  calc innerAt σ (O.formAction g x) (O.formAction g y)
      = (σ.symm (star (σ c)) * c) • B (T x.toSmoothForm) (T y.toSmoothForm) := by
        rw [hB_eq, h_act, h_act, map_smulₛₗ₂, LinearMap.map_smul, smul_smul]
        rfl
    _ = innerAt σ x y := by rw [h_unit, one_smul, hB_inv, hB_eq]

omit [WeilData E] in
/-- An operator f on forms on V that commutes with the action `New.DescentPair.formAction` of
∏_{w ∈ M} GL_r(k_w) preserves the image of every element e₀ of the group algebra. -/
lemma range_groupAlgAction_mem_invtSubmodule {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)}
    {f : End ℂ O.FormV} (h_comm : ∀ g : O.ChosenGL r, Commute f (O.formAction g)) :
    (O.groupAlgAction e₀).range ∈ End.invtSubmodule f := by
  have : Fintype (O.ChosenGL r) := Fintype.ofFinite _
  rintro _ ⟨y, rfl⟩
  have h_apply (g : O.ChosenGL r) : f (O.formAction g y) = O.formAction g (f y) :=
    LinearMap.congr_fun (h_comm g).eq y
  -- `O.groupAlgAction e₀` is a linear combination of the `O.formAction g`.
  have h_alg : O.groupAlgAction e₀ (f y) = f (O.groupAlgAction e₀ y) := by
    simp [asAlgebraHom_eq_sum, h_apply]
  exact ⟨f y, h_alg⟩

omit [WeilData E] in
/-- The Hecke polynomial operators `New.DescentPair.heckePolyOnForms` at two split places w and u
off the level commute: H_w(X) H_u(Y) y = H_u(Y) H_w(X) y for all complex X, Y and all forms y on V.
The places may be equal or conjugate. -/
lemma heckePolyOnForms_comm {w : FinPlace E} (hw : star w ≠ w) (hw_off : w ∉ O.places.conjClosure)
    {u : FinPlace E} (hu : star u ≠ u) (hu_off : u ∉ O.places.conjClosure) (X Y : ℂ) (y : O.FormV) :
    O.heckePolyOnForms hw hw_off X (O.heckePolyOnForms hu hu_off Y y) =
      O.heckePolyOnForms hu hu_off Y (O.heckePolyOnForms hw hw_off X y) := by
  -- Both sides are double sums of products of Hecke operators at `w` and `u`, which commute on
  -- `y` since it is spherical at both places.
  let π : Representation ℂ (Gf E n)
      (SmoothForm (stdSpace E n).embFin ((stdSpace E n).weightRep O.columnCount O.detExp)) :=
    algFormRep O.columnCount O.detExp
  have h_comm (i j : ℕ) :
      heckeSplit π hw i (heckeSplit π hu j y.val) = heckeSplit π hu j (heckeSplit π hw i y.val) :=
    heckeSplit_comm hw hu i j (y.mem_sphericalAt hw_off) (y.mem_sphericalAt hu_off)
  apply Subtype.ext
  change heckePolyOp π hw X (heckePolyOp π hu Y y.val) =
    heckePolyOp π hu Y (heckePolyOp π hw X y.val)
  simpa [heckePolyOp, heckePolyEval, Finset.smul_sum, smul_smul, h_comm, mul_comm] using
    Finset.sum_comm

/-- A central idempotent e₀ of the group algebra of ∏_{w ∈ M} GL_r(k_w) acts on forms on V
self-adjointly for the pairing `innerAt σ`, for every σ: ⟨e₀x, y⟩_σ = ⟨x, e₀y⟩_σ. -/
lemma innerAt_groupAlgAction {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} (he : IsCentralProj e₀)
    (σ : ℂ ≃+* ℂ) (x y : O.FormV) :
    innerAt σ (O.groupAlgAction e₀ x) y = innerAt σ x (O.groupAlgAction e₀ y) := by
  have : Fintype (O.ChosenGL r) := Fintype.ofFinite _
  exact he.self_adjoint O.formAction σ (innerAt σ) (O.innerAt_formAction σ) x y

/-- The Hecke polynomial operator H_w(X) at a split place w off the level is normal for the pairing
`innerAt σ`: it has an adjoint `A'` with which it commutes. -/
lemma exists_adjoint_heckePolyOnForms_comm {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (X : ℂ) (σ : ℂ ≃+* ℂ) :
    ∃ A' : End ℂ O.FormV,
      (∀ x y : O.FormV, innerAt σ (O.heckePolyOnForms hw hw_off X x) y = innerAt σ x (A' y)) ∧
      ∀ x : O.FormV,
        O.heckePolyOnForms hw hw_off X (A' x) = A' (O.heckePolyOnForms hw hw_off X x) := by
  have hw_star_off : star w ∉ O.places.conjClosure := by
    simpa [Set.conjClosure, and_comm] using hw_off
  exact ⟨O.heckePolyOnForms (star_injective.ne hw) hw_star_off (σ.symm (star (σ X))),
    fun x y ↦ innerAt_heckePolyOnForms σ x y hw hw_off hw_star_off X,
    O.heckePolyOnForms_comm hw hw_off (star_injective.ne hw) hw_star_off X _⟩

/-- The image of the Hecke polynomial operator H_w(X) is orthogonal to its kernel for the pairing
`innerAt σ`. -/
lemma innerAt_heckePolyOnForms_eq_zero {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (X : ℂ) (σ : ℂ ≃+* ℂ) {z : O.FormV}
    (hz : O.heckePolyOnForms hw hw_off X z = 0) (v : O.FormV) :
    innerAt σ (O.heckePolyOnForms hw hw_off X v) z = 0 := by
  obtain ⟨A', h_adj, h_comm⟩ := O.exists_adjoint_heckePolyOnForms_comm hw hw_off X σ
  have h_self : innerAt σ (A' z) (A' z) = 0 := by
    simp [← h_adj, h_comm, hz]
  rw [h_adj, eq_zero_of_innerAt_self σ (A' z) h_self, map_zero]

/-- A form orthogonal to the image of the Hecke polynomial operator H_w(X) lies in its kernel. -/
lemma orthogonal_range_heckePolyOnForms_le_ker {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (X : ℂ) :
    (O.heckePolyOnForms hw hw_off X).rangeᗮ ≤ (O.heckePolyOnForms hw hw_off X).ker := by
  intro u hu
  obtain ⟨A', h_adj, h_comm⟩ := O.exists_adjoint_heckePolyOnForms_comm hw hw_off X 1
  have h_orth : innerAt 1 u (O.heckePolyOnForms hw hw_off X (A' u)) = 0 :=
    inner_left_of_mem_orthogonal (mem_range_self _ (A' u)) hu
  exact eq_zero_of_innerAt_self 1 _ (by rw [h_adj, ← h_comm, h_orth])

omit [WeilData E] in
/-- The squared norm ‖v‖²_σ = `normSqAt v σ`, defined as the class sum of the squared Gram norms of
the vectors σ(v(g)), is the real part of σ(⟨v, v⟩_σ), where ⟨v, v⟩_σ = `innerAt σ v v`. -/
lemma normSqAt_eq_re_innerAt (v : O.FormV) (σ : ℂ ≃+* ℂ) :
    normSqAt v σ = re (σ (innerAt σ v v)) := by
  have h_sum : σ (innerAt σ v v) =
      stdClassSum O.levelGroup fun g : Gf E n ↦ gramForm (σ ∘ v g) (σ ∘ v g) :=
    (congrArg σ (innerAt_eq_stdClassSum σ v v)).trans (σ.apply_symm_apply _)
  rw [h_sum]
  exact (map_classSum reLm _).symm

omit [WeilData E] in
/-- If ⟨x, z⟩_σ = 0, then ‖z‖²_σ ≤ ‖z + x‖²_σ for the squared norm `normSqAt`, the class sum of the
squared Gram norms of the σ-conjugated values of a form. -/
lemma normSqAt_le_add_of_innerAt_eq_zero {σ : ℂ ≃+* ℂ} {x z : O.FormV}
    (h_orth : innerAt σ x z = 0) : normSqAt z σ ≤ normSqAt (z + x) σ := by
  have h_orth' : innerAt σ z x = 0 := by simp [← conj_innerAt σ z x, h_orth]
  have h_pythagoras : normSqAt (z + x) σ = normSqAt z σ + normSqAt x σ := by
    simp [normSqAt_eq_re_innerAt, h_orth, h_orth']
  linarith [show 0 ≤ normSqAt x σ from finsum_nonneg fun c ↦ by simp [smul_nonneg]]

/-- Let e₀ be a central idempotent of the group algebra of ∏_{v ∈ M} GL_r(k_v), M the chosen places
of the pair, acting on forms on V through `O.formAction`, and let Z be a space of forms. For a place
w ≠ w̄ off the level let H_w(X_*) be the Hecke polynomial operator at the explicit number
X_* = `O.liftHeckeRoot w`, built from the norm of w and a character of the Weil data. A false lift
for e₀ and Z^⊥ is a form in Z^⊥ and in the image of e₀ that such an operator kills. If y is
orthogonal to all false lifts, then for every such w it lies in the sum of Z, the kernel of e₀ and
the image of H_w(X_*). -/
lemma mem_sup_ker_sup_range_of_isOrthogonalToFalseLifts {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} (he : IsCentralProj e₀) {y : O.FormV}
      (hy : O.IsOrthogonalToFalseLifts e₀ Zᗮ y) :
    y ∈ Z ⊔
      ((O.groupAlgAction e₀).ker ⊔ (O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w)).range) := by
  -- As e₀ is self-adjoint and A = H_w(X_*) is normal, a form orthogonal to ker e₀ + range A lies in
  -- range e₀ ∩ ker A; if it is also orthogonal to Z, it is a false lift.
  set A : End ℂ O.FormV := O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w)
  have h_symm : (O.groupAlgAction e₀).IsSymmetric := O.innerAt_groupAlgAction he 1
  have h_le : (Z ⊔ ((O.groupAlgAction e₀).ker ⊔ A.range))ᗮ ≤ O.falseLiftsAt hw hw_off e₀ Zᗮ := by
    intro u hu
    obtain ⟨huZ, hu_e, hu_range⟩ : u ∈ Zᗮ ∧ u ∈ (O.groupAlgAction e₀).range ∧ u ∈ A.rangeᗮ := by
      simpa only [← inf_orthogonal, ← h_symm.orthogonal_range, orthogonal_orthogonal, mem_inf]
        using hu
    exact ⟨⟨hu_e, O.orthogonal_range_heckePolyOnForms_le_ker hw hw_off _ hu_range⟩, huZ⟩
  rw [← orthogonal_orthogonal (Z ⊔ _)]
  exact orthogonal_le h_le (hy w hw hw_off)

/-- Let e₀ be a central idempotent of the group algebra of ∏_{v ∈ M} GL_r(k_v), M the chosen places
of the pair: an idempotent whose coefficients form a class function. Let Z be a space of forms in
the image of e₀ killed by the Hecke polynomial operator H_w(X) = ∑ (−X)^i q^{i(i−1)/2} T_{w,i} at
the explicit number X = X_* = `O.liftHeckeRoot w`, for one place w ≠ w̄ off the level, q its norm.
Let y be orthogonal to the false lifts. Then the orthogonal projection of y to Z (for σ = 1) has
squared norm `normSqAt` at most that of y, at every σ. -/
lemma normSqAt_starProjection_le {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} (he : IsCentralProj e₀)
    (hZ : Z ≤ (O.groupAlgAction e₀).range ⊓
      (O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w)).ker)
    {y : O.FormV} (hy : O.IsOrthogonalToFalseLifts e₀ Zᗮ y) (σ : ℂ ≃+* ℂ) :
    normSqAt (Z.starProjection y) σ ≤ normSqAt y σ := by
  -- Write y = z + x with z in Z and x in ker e₀ + range A, where A = H_w(X_*). This space is
  -- orthogonal to range e₀ ∩ ker A, so to Z, at every σ. Hence z is the projection of y, and
  -- Pythagoras applies at σ.
  set A : End ℂ O.FormV := O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w)
  obtain ⟨z, hz, x, hx, rfl⟩ : ∃ z ∈ Z, ∃ x ∈ (O.groupAlgAction e₀).ker ⊔ A.range, z + x = y :=
    mem_sup.mp (O.mem_sup_ker_sup_range_of_isOrthogonalToFalseLifts hw hw_off he hy)
  have h_orth (τ : ℂ ≃+* ℂ) (z' : O.FormV) (hz' : z' ∈ Z) : innerAt τ x z' = 0 := by
    obtain ⟨⟨u, rfl⟩, hAz : A (O.groupAlgAction e₀ u) = 0⟩ := hZ hz'
    obtain ⟨k, hk : O.groupAlgAction e₀ k = 0, _, ⟨v, rfl⟩, rfl⟩ :
        ∃ k ∈ (O.groupAlgAction e₀).ker, ∃ m ∈ A.range, k + m = x := mem_sup.mp hx
    have h_ker : innerAt τ k (O.groupAlgAction e₀ u) = 0 := by
      rw [← O.innerAt_groupAlgAction he, hk, LinearMap.map_zero₂]
    have h_range : innerAt τ (A v) (O.groupAlgAction e₀ u) = 0 :=
      O.innerAt_heckePolyOnForms_eq_zero hw hw_off _ τ hAz v
    rw [LinearMap.map_add₂, h_ker, h_range, add_zero]
  have h_proj : Z.starProjection (z + x) = z :=
    eq_starProjection_of_mem_of_inner_eq_zero hz fun z' hz' ↦ by
      rw [add_sub_cancel_left]
      exact h_orth 1 z' hz'
  rw [h_proj]
  exact O.normSqAt_le_add_of_innerAt_eq_zero (h_orth σ z hz)

end DescentPair

end New

end GrhPort2

-- Lib.Weil.Seesaw
section GrhPort3

/-!
# Theta lifts for families of characters over a real edge and the seesaw of periods

This file constructs theta lifts between two unitary groups for a whole family of characters at
once. For hermitian spaces `S`, `T` and characters `a`, `b` of the norm-one adeles,
`New.pairWeil S T a b` is the Weil representation of the pair. `New.modDatum` is a datum given by a
Fock vector at infinity and a function modulo `𝔪`, and a "type" is a kernel on the real points that
cuts out a space of forms.

## Main definitions and results

* `New.Exchange.modLift`, `New.Exchange.modTransposedLift`: the lift of forms from `S` to `T` and
  the transposed lift back.
* `New.Exchange.IsConjKernelPair`, `New.Exchange.IsEdgeFamily`: a pair of conjugate cuspidal types;
  a family of characters with common weights for which two such pairs and a polynomial form a real
  edge (`New.IsEdge`). `New.Exchange.isEdgeFamily_of_paramsCorrespond` produces edges from
  corresponding parameters.
* `New.Exchange.pairLift`, `New.Exchange.pairTransposedLift`, `New.Exchange.IsPairEdge`: lift,
  transposed lift and edge when the two characters of the pair are given separately. `IsPairEdge`
  has one type on each group and lets the two characters have different tame parts.
* `New.Exchange.IsEdgeFamily.exists_lift_eq_realConv`,
  `New.Exchange.IsEdgeFamily.petersson_lift_eq_mul_inner_modTransposedLift`: replacing the
  polynomial of the edge by another one changes the lift by right convolution with a continuous
  compactly supported function on the real points; the Petersson product of a form with this lift is
  a constant times that of its transposed lift. The function and the constant do not depend on the
  finite data.
* `New.Space.periodPairing`: the bilinear period `∫ M z * f z * y (j z * r)` of a form `f` on `S`
  and a form `y` on `T`, for a moderate weight with function `M` and map `j` and a real point `r`.
* `New.Exchange.seesaw_periods`: suppose the theta kernels of two pairs agree up to moderate weights
  on a spanning set of polynomials (`New.Exchange.IsSeesawMatched`). Then proportionality to a fixed
  vector passes from the periods of lifts (`New.Exchange.modLift`) to the periods of transposed
  lifts (`New.Exchange.modTransposedLift`).

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places (s the signs) and 1 at the finite places.
* `New.IsEdge`: a relation between kernels e, e' on the two real groups and a Fock vector Φ. The
  kernel e is a cusp kernel and the doubling zeta integral of Φ against ē is not zero. For a form of
  type e, the lift with Φ is a form of type e' if it has a level, and for a polynomial v the lift
  with v is the convolution of the lift with Φ by some α ∈ C_c. The same holds with the groups
  exchanged and the kernels ē', ē.
* `New.IsArrow`: the datum φ is an arrow e → e' for the theta kernel K if forms of type e on S are
  rapid and their lifts by φ are forms of type e' on T.
* `New.Space.Form`: `S.Form e` is the space of bounded automorphic functions on the group of `S`
  that right convolution with `e` fixes (when `e` is integrable).
* `New.modKernel`: the theta kernel of the datum `New.modDatum` made of the Fock vector of a
  polynomial and a function on matrices modulo `𝔪`. Along an edge the lift and the transposed lift
  integrate a form against this kernel, in the first and in the second variable.

## Relation to the literature

Known result: Seesaw identity for periods of theta lifts. Here the statement holds for two unitary
pairs whose kernels agree up to moderate factors for a spanning set of Fock polynomials. Both pairs
carry edge families (`IsEdgeFamily`), and the data are taken modulo an ideal. If finite sums of
periods of the lift are proportional to a fixed family of numbers at all real translates, then so
are those of the transposed lift. Source: S. Kudla, Seesaw dual reductive pairs, in Automorphic
forms of several variables (Katata 1983), Progr. Math. 46, Birkhäuser 1984, 244–268.

See also `Lib.Weil.Lift`.
-/

noncomputable section

namespace New.Exchange

open NumberField CompactlySupported Space Fock

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']
  (l : InfinitePlace E → n → ℤ) (s : n → ℤˣ) {s' : n' → ℤˣ}

/-- The pair of kernels `New.typeKernel` (products of discrete series kernels over the infinite
places): the one of the parameter `l` at `false` and the one of `-l` at `true`
(see `New.negIf`). -/
def kernelPair (d : Bool) : GInf E s → ℂ := typeKernel (negIf d l) s

variable {l} {l' : InfinitePlace E → n' → ℤ} {s} (S : Space E n s) (T : Space E n' s')
  (a : ∀ (n : Type) [Fintype n], AutChar E)
  {𝔪 : Modulus E} (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)

/-- The theta lift of forms of type e on S to type e′ on T, for the characters `a n`, `a n'` and the
datum of the polynomial P and Ψ mod 𝔪. It is a chosen linear map (`formLift`) that equals the lift
integral whenever the lifts are forms of type e′. -/
abbrev modLift (e : GInf E s → ℂ) (e' : GInf E s' → ℂ) : S.Form e →ₗ[ℂ] T.Form e' :=
  formLift (pairThetaKer S T (a n) (a n')) e e'
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

/-- The transposed lift of forms of type e′ on T to forms of type e on S, for the same kernel and
datum as `New.Exchange.modLift`. No complex conjugation enters. -/
abbrev modTransposedLift (e' : GInf E s' → ℂ) (e : GInf E s → ℂ) : T.Form e' →ₗ[ℂ] S.Form e :=
  formLift (pairThetaKer S T (a n) (a n')).swap e' e
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

variable {S T P Ψ} {I : Type*} (a : I → ∀ (n : Type) [Fintype n], AutChar E)
  (k : Bool → GInf E s → ℂ) (k' : Bool → GInf E s' → ℂ)

/-- Let k, k' be integral finite points of the two unitary groups and x = k'⁻¹yk modulo 𝔪, where
`𝔪.reductionGL` is the reduction modulo 𝔪 (if the proof `hx` of this equation is omitted, it is
sought by `simp; rfl`). Let v be a real Fock vector and vac the vacuum outside 𝔪. For characters a,
b the representation `pairWeil` at (k, k') sends the datum v ⊗ 1_x ⊗ vac to a(det k') b(det k)⁻¹
(the value of `pairChar`) times the datum v ⊗ 1_y ⊗ vac. -/
theorem pairWeil_modDatum_single {a b : AutChar E} {x y : Matrix n' n 𝔪.ResidueRing}
    {v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E (homSigns s s')))}
      (k : stdLevel E n)
    (k' : stdLevel E n') (hx : x = (𝔪.reductionGL k')⁻¹.val * y * (𝔪.reductionGL k).val := by
      simp
      rfl) :
    let g := ((1, k.val), 1, k'.val)
    pairWeil S T a b g (modDatum S T 𝔪 (Pi.single x 1) v) =
      pairChar a b g • modDatum S T 𝔪 (Pi.single y 1) v := by
  -- By `pairWeil_modDatum_stdLevel` the indicator of `x` is precomposed with `m ↦ k'⁻¹ * m * k`
  -- modulo `𝔪`.
  have h_single : (fun m : Matrix n' n 𝔪.ResidueRing ↦ (Pi.single x 1 : _ → ℂ)
      ((𝔪.reductionGL k')⁻¹.val * m * (𝔪.reductionGL k).val)) = Pi.single y 1 := by
    ext m
    simp [hx, Pi.single_apply, Matrix.mul_left_inj_of_invertible,
      Matrix.mul_right_inj_of_invertible]
  intro g
  rw [pairWeil_modDatum_stdLevel, h_single]
  simp [g]

/-- The two functions k(false), k(true) on G_∞ are complex conjugates of each other, and each
satisfies `New.IsCuspKernel` of order 0. -/
def IsConjKernelPair : Prop := ∀ d : Bool, IsCuspKernel 0 (k d) ∧ k (!d) = star (k d)

/-- A family of characters `a i` over one real edge. (a) `k` and `k'` are pairs of conjugate
cuspidal types (`New.Exchange.IsConjKernelPair`); (b) all `a i n` have one weight `γ` and all
`a i n'` one weight `γ'`, and for each `i` both have the same tame part `ψ i`, which may vary with
`i`; (c) for the real Weil representation of weights `γ`, `γ'`, the types `k d`, `k' d` and the Fock
vector of the polynomial `Φ` form an edge in the sense of `New.IsEdge`. -/
def IsEdgeFamily (d : Bool) (Φ : MvPolynomial (InfinitePlace E × n' × n) ℂ) : Prop :=
  IsConjKernelPair k ∧ IsConjKernelPair k' ∧
  ∃ (γ γ' : InfinitePlace E → ℤ) (ψ : I → (w : FinPlace E) → MulChar (ResField w) ℂ),
    (∀ i : I, (a i n).HasWeight γ (ψ i)) ∧ (∀ i : I, (a i n').HasWeight γ' (ψ i)) ∧
    New.IsEdge (realPairWeil γ γ') (k d) (k' d) (polyVector (realSigns E (homSigns s s')) Φ)

omit [WeilData E] in
/-- Let `n` be nonempty and `l` an integer parameter at each infinite place. If the Harish-Chandra
parameter `toHCParam s` of `negIf d l` (which is `-l` if `d` is true and `l` otherwise) has a large
gap (`HasLargeGap 0`) at every infinite place, the kernels of `l` and `-l` are cuspidal and
conjugate to each other. -/
theorem isConjKernelPair_kernelPair {d : Bool} [Nonempty n]
    (h_gap_d : ∀ w : InfinitePlace E, (toHCParam s (negIf d l w)).HasLargeGap 0) :
    IsConjKernelPair (kernelPair l s) := by
  -- Both `l` and `-l` have the gap that makes the type cuspidal; by `conj_dsKernel_neg` their
  -- kernels are conjugate.
  have h_gap (w : InfinitePlace E) : (toHCParam s (l w)).HasLargeGap 0 := by
    cases d
    · exact h_gap_d w
    · simpa [HCParam.HasLargeGap] using (h_gap_d w).neg
  have h_conj : typeKernel l s = star (typeKernel (-l) s) :=
    funext fun x ↦ by simp [typeKernel, ← conj_dsKernel_neg (h_gap _)]
  rintro (_ | _)
  · exact ⟨isCuspKernel_typeKernel h_gap, eq_star_of_eq_star h_conj⟩
  · exact ⟨isCuspKernel_typeKernel fun w ↦ (h_gap w).neg, h_conj⟩

/-- Suppose the parameters `negIf d l`, `negIf d l'` (that is `±l`, `±l'`, with the sign `-` for
`d = true`) correspond for the weights `γ`, `γ'` (`New.ParamsCorrespond`). Suppose the characters
`a i n` have the weight `γ`, the characters `a i n'` have the weight `γ'`, and both have the tame
part `ψ i`. Then the `a i` form an edge family: the types are the kernels of `±l`, `±l'`, and the
polynomial is the product over the infinite places of chosen joint harmonics. -/
theorem isEdgeFamily_of_paramsCorrespond [Nonempty n] [Nonempty n'] {γ γ' : InfinitePlace E → ℤ}
    {ψ : I → (w : FinPlace E) → MulChar (ResField w) ℂ} (d : Bool)
    (hγ : ∀ i : I, (a i n).HasWeight γ (ψ i)) (hγ' : ∀ i : I, (a i n').HasWeight γ' (ψ i))
    (h_corr : ParamsCorrespond γ γ' (negIf d l) (negIf d l') s s') :
    IsEdgeFamily a (kernelPair l s) (kernelPair l' s') d
      (jointHarmonic γ γ' (negIf d l) (negIf d l') s s') := by
  have h_gap (w : InfinitePlace E) : (toHCParam s (negIf d l w)).HasLargeGap 0 := by
    -- matching gives the gap for the negative of this parameter
    simpa [HCParam.HasLargeGap] using ((h_corr.isMatch w).swap.hasLargeGap (Nat.zero_le _)).neg
  have h_gap' (w : InfinitePlace E) : (toHCParam s' (negIf d l' w)).HasLargeGap 0 :=
    (h_corr.isMatch w).hasLargeGap (Nat.zero_le _)
  exact ⟨isConjKernelPair_kernelPair h_gap, isConjKernelPair_kernelPair h_gap', γ, γ', ψ, hγ, hγ',
    h_corr.isEdge_jointHarmonic⟩

/-! ### Pairs with two separately given characters -/

section Pair

/-- The theta lift of forms of type `e` on `S` to forms of type `e'` on `T`, for characters
`a`, `b` (entering as a(det h) b(det g)⁻¹ for g on `S`, h on `T`) and the datum of the polynomial
`P` and the function `Ψ` modulo `𝔪`.
It is a chosen linear map (`formLift`) that equals the lift integral along an edge
(`New.Exchange.IsPairEdge.isArrow_lift`). -/
abbrev pairLift (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (e : GInf E s → ℂ) (e' : GInf E s' → ℂ) : S.Form e →ₗ[ℂ] T.Form e' :=
  formLift (pairThetaKer S T a b) e e'
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

/-- The transposed lift of forms of type `e'` on `T` to forms of type `e` on `S`, for the kernel
and the datum of `New.Exchange.pairLift`. No complex conjugation enters. It equals the integral
along an edge between the conjugate types (`New.Exchange.IsPairEdge.isArrow_swap`). -/
abbrev pairTransposedLift (S : Space E n s) (T : Space E n' s') (a b : AutChar E)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (e' : GInf E s' → ℂ) (e : GInf E s → ℂ) : T.Form e' →ₗ[ℂ] S.Form e :=
  formLift (pairThetaKer S T a b).swap e' e
    (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P))

/-- Characters `a i`, `b i` over one real edge: each `a i` has weight `γ` and each `b i` has weight
`γ'`, with some tame parts that may depend on `i`, and the types `e`, `e'` with the Fock vector of
`P` form an edge (`New.IsEdge`) for the weights `γ`, `γ'`. -/
def IsPairEdge (a b : I → AutChar E) (e : GInf E s → ℂ) (e' : GInf E s' → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) : Prop :=
  ∃ γ γ' : InfinitePlace E → ℤ,
    (∀ i : I, ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ, (a i).HasWeight γ ψ) ∧
    (∀ i : I, ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ, (b i).HasWeight γ' ψ) ∧
    IsEdge (realPairWeil γ γ') e e' (polyVector (realSigns E (homSigns s s')) P)

variable {a b : I → AutChar E} {e : GInf E s → ℂ} {e' : GInf E s' → ℂ}

/-- Let the characters `a i` have weight `γ` and the `b i` weight `γ'`, with some tame parts. If at
each infinite place `w` the polynomial `Φ w` is a joint harmonic for the parameters `l'`, `-l` and
the weights `γ`, `-γ'` (`New.IsJointHarmonic`), then the product of the `Φ w`, each in the variables
of `w`, gives an edge (`New.Exchange.IsPairEdge`) between the types of `l` and `l'`. This is a
corollary of `New.isEdge_of_isJointHarmonic`. -/
lemma isPairEdge_of_isJointHarmonic [Nonempty n] [Nonempty n'] {γ γ' : InfinitePlace E → ℤ}
    (ha : ∀ i : I, ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ, (a i).HasWeight γ ψ)
    (hb : ∀ i : I, ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ, (b i).HasWeight γ' ψ)
    {Φ : InfinitePlace E → MvPolynomial (n' × n) ℂ}
    (hΦ : ∀ w : InfinitePlace E, IsJointHarmonic (.std s' s (γ w) (-γ' w)) (l' w) (-l w) (Φ w)) :
    IsPairEdge a b (typeKernel l s) (typeKernel l' s')
      (∏ w : InfinitePlace E, MvPolynomial.rename (fun p : n' × n ↦ (w, p)) (Φ w)) :=
  ⟨γ, γ', ha, hb, isEdge_of_isJointHarmonic hΦ⟩

/-- An edge family (`New.Exchange.IsEdgeFamily`) of characters `c` with polynomial `P` is an edge
(`New.Exchange.IsPairEdge`) between `k d` and `k' d` for the characters that `c` attaches to the
index types `n`, `n'`. -/
lemma IsEdgeFamily.isPairEdge {c : I → ∀ (m : Type) [Fintype m], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    (hP : IsEdgeFamily c k k' d P) :
    IsPairEdge (fun i : I ↦ c i n) (fun i : I ↦ c i n') (k d) (k' d) P :=
  have ⟨_, _, γ, γ', ψ, hγ, hγ', h_edge⟩ := hP
  ⟨γ, γ', fun i ↦ ⟨ψ i, hγ i⟩, fun i ↦ ⟨ψ i, hγ' i⟩, h_edge⟩

/-- An edge family of characters `c` with polynomial `P` is an edge between `star (k !d)` and
`star (k' !d)`, the conjugates of the opposite types, which equal `k d` and `k' d`. -/
lemma IsEdgeFamily.isPairEdge_star {c : I → ∀ (m : Type) [Fintype m], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    (hP : IsEdgeFamily c k k' d P) :
    IsPairEdge (fun i : I ↦ c i n) (fun i : I ↦ c i n') (star (k !d)) (star (k' !d)) P := by
  have ⟨hk, hk', _⟩ := hP
  simpa only [(hk d).right, (hk' d).right, star_star] using hP.isPairEdge

/-- The source type `e` of an edge is a cusp kernel of order 0. -/
lemma IsPairEdge.isCuspKernel (hP : IsPairEdge a b e e' P) : IsCuspKernel 0 e :=
  have ⟨_, _, _, _, h_edge⟩ := hP
  h_edge.isCuspKernel_source

/-- The conjugate of the target type `e'` of an edge is a cusp kernel of order 0. -/
lemma IsPairEdge.isCuspKernel_star (hP : IsPairEdge a b e e' P) : IsCuspKernel 0 (star e') :=
  have ⟨_, _, _, _, h_edge⟩ := hP
  h_edge.swapped.isCuspKernel_source

/-- Along an edge, the datum of `P` and `Ψ` lifts forms of type `e` to forms of type `e'`, and its
transposed lift takes forms of the conjugate type of `e'` to the conjugate type of `e`. -/
lemma IsPairEdge.isArrow (hP : IsPairEdge a b e e' P) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)) e e'
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) ∧
    IsArrow (pairThetaKer S T (a i) (b i)).swap (star e') (star e)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by
  obtain ⟨γ, γ', ha, hb, h_edge⟩ := hP
  -- the weights of `a i` and `b i` are used as instances
  obtain ⟨ψ, hψ⟩ := ha i
  obtain ⟨ψ', hψ'⟩ := hb i
  exact h_edge.isArrow (a i) (b i) (schrodingerOp_mem_finitePart _ _)

/-- Along an edge, the datum of `P` and `Ψ` lifts forms of type `e` on `S` to forms of type `e'`
on `T`. -/
lemma IsPairEdge.isArrow_lift (hP : IsPairEdge a b e e' P) (S : Space E n s) (T : Space E n' s')
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)) e e'
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) :=
  (hP.isArrow i).left

/-- Along an edge from `e` to `e'`, the transposed lift by the datum of `P` and `Ψ` takes forms of
the conjugate type of `e'` on `T` to forms of the conjugate type of `e` on `S`. -/
lemma IsPairEdge.isArrow_swap_star (hP : IsPairEdge a b e e' P) (S : Space E n s)
    (T : Space E n' s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)).swap (star e') (star e)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) :=
  (hP.isArrow i).right

/-- Suppose the characters `a i`, `b i`, the conjugate types `star e`, `star e'` and the polynomial
`P` form an edge (`New.Exchange.IsPairEdge`). Let v_P be the Fock vector of `P`. Then for each `i`,
the datum v_P ⊗ Ψ ⊗ vac on Hom(S, T) (real part v_P, the lift of Ψ : matrices mod 𝔪 → ℂ at the
places dividing 𝔪, vacuum elsewhere) is an arrow e' → e for the swapped theta kernel of `S`, `T`,
`a i`, `b i`. That is, forms of type `e'` on the group of `T` are rapid, and their transposed lifts
are forms of type `e` on the group of `S`. -/
lemma IsPairEdge.isArrow_swap (hP : IsPairEdge a b (star e) (star e') P) (i : I) :
    IsArrow (pairThetaKer S T (a i) (b i)).swap e' e
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by
  simpa only [star_star] using hP.isArrow_swap_star S T Ψ i

/-- For an edge with polynomial `P` and any polynomial `Q` there is one continuous function `α` of
compact support on the real points of the target such that, for all finite data, the lift formed
with `Q` is the right convolution by `α` of the lift formed with `P`. -/
lemma IsPairEdge.exists_lift_eq_realConv (hP : IsPairEdge a b e e' P)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    ∃ α : C_c(GInf E s', ℂ), ∀ (i : I) (S : Space E n s) (T : Space E n' s') (𝔪 : Modulus E)
      (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (y : S.Form e),
      lift (pairThetaKer S T (a i) (b i))
          (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) Q)) y =
        realConv α (pairLift S T (a i) (b i) P Ψ e e' y) := by
  -- The same `α` serves for every theta kernel with real part `realPairWeil γ γ'`, so for all data.
  have ⟨γ, γ', ha, hb, h_edge⟩ := hP
  obtain ⟨α, hα⟩ := h_edge.exists_lift_eq_realConv _ ⟨Q, rfl⟩
  refine ⟨α, fun i S T 𝔪 Ψ y ↦ ?_⟩
  -- the weights of `a i` and `b i` are used as instances
  obtain ⟨ψ, hψ⟩ := ha i
  obtain ⟨ψ', hψ'⟩ := hb i
  rw [(hP.isArrow_lift S T Ψ i).coe_formLift]
  exact hα _ (pairWeil_integrated S T (a i) (b i)) y.prop

variable (T) in
omit [WeilData E] in
/-- Real averages against `α` and `β` multiply the pairing of forms of conjugate cuspidal types by
one number. -/
lemma exists_integral_realConv_mul_realConv (he' : IsCuspKernel 0 (star e'))
    (α β : C_c(GInf E s', ℂ)) :
    ∃ r : ℂ, ∀ (y : T.Form e') (y' : T.Form (star e')),
      ∫ g : G E s', realConv α y g * realConv β y' g ∂T.quotMeasure =
        r * ∫ g : G E s', y g * y' g ∂T.quotMeasure := by
  refine ⟨∫ x, ∫ z, α x * β z * (e' (x⁻¹ * z) / star (e' 1)), fun y y' ↦ ?_⟩
  -- The left side is the Petersson product of the averages of the conjugate of `y` and of `y'`.
  simpa [petersson, realConv, ← integral_conj] using (conjForm rfl y).prop
    |>.petersson_realConv_realConv he' y'.prop (star α).integrable β.integrable

end Pair

/-! ### Lifts along an edge family -/

variable {a k k'} {d : Bool}

omit [WeilData E] in
/-- A form of a type from a conjugate cuspidal pair decreases rapidly. -/
lemma IsConjKernelPair.form_mem_rapidFunctions (hk : IsConjKernelPair k) (y : S.Form (k d)) :
    y.val ∈ S.rapidFunctions :=
  y.prop.mem_rapidFunctions (hk d).left

/-- Along an edge, the datum with the Fock vector of `P` at infinity and any finite part `Ψ` modulo
`𝔪` lifts forms of type `k d` on `S` to forms of type `k' d` on `T` (see `New.IsArrow`). -/
theorem IsEdgeFamily.isArrow_lift (hP : IsEdgeFamily a k k' d P) (S : Space E n s)
    (T : Space E n' s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i n) (a i n')) (k d) (k' d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) :=
  hP.isPairEdge.isArrow_lift S T Ψ i

/-- Along an edge, the transposed lift by the datum of `P` and `Ψ` takes forms of the conjugate type
`k' (!d)` on `T` to forms of type `k (!d)` on `S` (see `New.IsArrow`). -/
theorem IsEdgeFamily.isArrow_swap (hP : IsEdgeFamily a k k' d P) (S : Space E n s)
    (T : Space E n' s') (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (i : I) :
    IsArrow (pairThetaKer S T (a i n) (a i n')).swap (k' !d) (k !d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) := by
  have ⟨hk, hk', _⟩ := hP
  -- The types `k (!d)` and `k' (!d)` are the conjugates of `k d` and `k' d`.
  simpa only [(hk d).right, (hk' d).right] using hP.isPairEdge.isArrow_swap_star S T Ψ i

/-- Along an edge, the datum of `P` and `Ψ` lifts forms of type `k d` on `S` to forms of type `k' d`
on `T`, and its transposed lift takes forms of type `k' (!d)` on `T` to forms of type `k (!d)` on
`S`. -/
theorem IsEdgeFamily.isArrow_modDatum (hP : IsEdgeFamily a k k' d P) {i : I} :
    IsArrow (pairThetaKer S T (a i n) (a i n')) (k d) (k' d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) ∧
    IsArrow (pairThetaKer S T (a i n) (a i n')).swap (k' !d) (k !d)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s s')) P)) :=
  ⟨hP.isArrow_lift S T Ψ i, hP.isArrow_swap S T Ψ i⟩

/-- For an edge with polynomial `P` and any polynomial `Q` there is one continuous compactly
supported function `α` on the real points of the target group such that, for all finite data, the
lift formed with `Q` is the right convolution by `α` of the lift formed with `P`. -/
theorem IsEdgeFamily.exists_lift_eq_realConv (h : IsEdgeFamily a k k' d P)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    ∃ α : C_c(GInf E s', ℂ), ∀ (i : I) (S : Space E n s) (T : Space E n' s') (𝔪 : Modulus E)
      (x : Matrix n' n 𝔪.ResidueRing → ℂ) (y : S.Form (k d)),
      lift (pairThetaKer S T (a i n) (a i n'))
          (modDatum S T 𝔪 x (polyVector (realSigns E (homSigns s s')) Q)) y.val =
        realConv α (modLift S T (a i) P x (k d) (k' d) y) :=
  h.isPairEdge.exists_lift_eq_realConv Q

/-- Let `a` be an edge family (`IsEdgeFamily a k k' d P`: characters `a i` over one real edge with
cuspidal types `k`, `k'`) and let `Q` be any polynomial. Then there is one `κ` that works for all
`i`, spaces `S`, `T`, modulus `𝔪`, functions `x` on residue matrices, and forms `y : S.Form (k !d)`,
`z : T.Form (k' !d)`. Take the Petersson product on `T` of `z` with the conjugate of the theta lift
of `star y`, whose kernel is `pairThetaKer` for `a i` and whose datum is `modDatum` of `x` and the
Fock vector of `Q`. It equals `κ` times the inner product of `modTransposedLift` of `z` (formed with
`P`, `x`) with `y`. -/
theorem IsEdgeFamily.petersson_lift_eq_mul_inner_modTransposedLift (h : IsEdgeFamily a k k' d P)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    ∃ κ : ℂ, ∀ (i : I) (S : Space E n s) (T : Space E n' s') (𝔪 : Modulus E)
      (x : Matrix n' n 𝔪.ResidueRing → ℂ) (y : S.Form (k !d)) (z : T.Form (k' !d)),
      T.petersson z.val (star (lift (pairThetaKer S T (a i n) (a i n'))
          (modDatum S T 𝔪 x (polyVector (realSigns E (homSigns s s')) Q)) (star y.val))) =
        κ * inner ℂ (modTransposedLift S T (a i) P x (k' !d) (k !d) z) y := by
  -- Conjugate the identity of `IsEdge.exists_petersson_lift_eq_mul` for the conjugate forms, and
  -- pass from the lift with `P` to its adjoint.
  have ⟨hk, hk', γ, γ', ψ, hγ, hγ', h_edge⟩ := h
  obtain ⟨κ, hκ⟩ := h_edge.exists_petersson_lift_eq_mul
  refine ⟨star (κ Q), fun i S T 𝔪 x y z ↦ ?_⟩
  have ⟨hk_star, hk'_star⟩ : k (!d) = star (k d) ∧ k' (!d) = star (k' d) :=
    ⟨(hk d).right, (hk' d).right⟩
  let y' : S.Form (k d) := conjForm (eq_star_of_eq_star hk_star) y
  let z' : T.Form (k' d) := conjForm (eq_star_of_eq_star hk'_star) z
  let w : T.Form (k' !d) := conjForm hk'_star (modLift S T (a i) P x (k d) (k' d) y')
  let liftBy (R : MvPolynomial (InfinitePlace E × n' × n) ℂ) : G E s' → ℂ :=
    lift (pairThetaKer S T (a i n) (a i n'))
      (modDatum S T 𝔪 x (polyVector (realSigns E (homSigns s s')) R)) y'
  have h_adj : inner ℂ (modTransposedLift S T (a i) P x (k' !d) (k !d) z) y = T.petersson z w :=
    (h.isArrow_swap S T x i).inner_formLift_adjoint (h.isArrow_lift S T x i)
      (eq_star_of_eq_star hk_star) hk'_star y z
  have h_conj (F : G E s' → ℂ) : T.petersson z.val (star F) = star (T.petersson z' F) := by
    simp [z', petersson, ← integral_conj]
  have h_w : w.val = star (liftBy P) := congrArg star ((h.isArrow_lift S T x i).coe_formLift y')
  have h_scale : T.petersson z' (liftBy Q) = κ Q * T.petersson z' (liftBy P) :=
    (hκ (a i n) (a i n') (schrodingerOp_mem_finitePart _ _) Q y' z').1
  change T.petersson z.val (star (liftBy Q)) = _
  rw [h_adj, h_w, h_conj, h_conj, h_scale, star_mul']

end New.Exchange

/-! ## Periods of two forms and the seesaw between lift and transposed lift -/

namespace New

open MeasureTheory Matrix Submodule Set Fintype Space Fock Exchange

variable {E n m n' m' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype n'] [DecidableEq n'] [Fintype m'] [DecidableEq m']
  {s : n → ℤˣ} {t : m → ℤˣ} {s' : n' → ℤˣ} {t' : m' → ℤˣ} {S : Space E n s} {T : Space E m t}
  {S' : Space E n' s'} {T' : Space E m' t'}

/-- Relabelling the coordinates of a hermitian space along a bijection `e` that carries the signs
`s` to `t` preserves the height of group elements. -/
lemma Space.height_reindex (e : n ≃ m) (he : s ∘ e.symm = t) (g : G E s) :
    (S.reindex e he).height (G.reindex (t := t) e he g) = S.height g := by
  -- Relabelling vectors along `e` matches the two lattices and preserves the Euclidean norm.
  let V := S.move g
  let V' := (S.reindex e he).move (G.reindex (t := t) e he g)
  have h_vec (ξ : n → E) : V'.vecAtPoint (ξ ∘ e.symm) = V.vecAtPoint ξ ∘ e.symm := by
    simp [V, V', ↓vecAtPoint_move, vecAtPoint, reindex, ← map_inv, mulVec_eq_sum, reindex_equiv e,
      funext_iff]
  have h_mem (ξ : n → E) : ξ ∘ e.symm ∈ V'.baseLattice ↔ ξ ∈ V.baseLattice := by
    simp [baseLattice, h_vec, reindex_equiv e]
  have h_norm (ξ : n → E) : ‖V'.archCoords (ξ ∘ e.symm)‖ = ‖V.archCoords ξ‖ := by
    simp [archCoords, h_vec, PiLp.norm_eq_of_L2, sum_prod_type, reindex_equiv e]
  suffices h_min : V'.firstMinimum = V.firstMinimum from congrArg (·⁻¹) h_min
  simp only [firstMinimum, image, reindex_equiv (e.piCongrLeft' fun _ ↦ E)]
  simp [show ∀ ξ, e.piCongrLeft' (fun _ ↦ E) ξ = ξ ∘ e.symm from fun _ ↦ rfl, h_mem, h_norm,
    funext_iff, reindex_equiv e]

/-- Let the types `k` form a conjugate cuspidal pair. The product of the moderate weight
`w.weightFn`, a form of type `k d` on `S` (which decreases rapidly) and a form on `T`, read along
`w.comparisonMap` and moved by `r`, is integrable. -/
lemma Space.integrable_moderate_mul_forms {k : Bool → GInf E s → ℂ} {d : Bool} {e : GInf E t → ℂ}
    {r : G E t} (hk : IsConjKernelPair k) (w : S.ModerateWeight T) (f : S.Form (k d))
    (y : T.Form e) :
    Integrable (fun z : G E s ↦ w.weightFn z * f z * y (w.comparisonMap z * r)) S.quotMeasure := by
  -- the rapid `f` times the moderate weight is integrable, and `y` is bounded
  have h_int : Integrable (⇑w.weightFn * f.val) S.quotMeasure :=
    ((hk.form_mem_rapidFunctions f).right.mul w.isModerate).integrable
      (w.weightFn.continuous.mul f.prop.continuous)
  exact y.prop.isBoundedMeasurable.integrable_mul_comp h_int fun z : G E s ↦ w.comparisonMap z * r

variable [WeilData E]

/-- The integral over the quotient of the group of `S` of the weight, a form on `S`, and a form on
`T` that is pulled back along `w.comparisonMap` and translated by the real point `r`. -/
noncomputable def Space.periodPairing {k : Bool → GInf E s → ℂ} {d : Bool} {e : GInf E t → ℂ}
    (h : IsConjKernelPair k) (w : S.ModerateWeight T) (r : GInf E t) :
    S.Form (k d) →ₗ[ℂ] T.Form e →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun f y ↦ ∫ z : G E s, w.weightFn z * f z * y (w.comparisonMap z * (r, 1)) ∂S.quotMeasure)
    -- additivity needs the integrability `integrable_moderate_mul_forms` of the two summands
    (fun f f' y ↦ by
      simp [show (f + f').val = f.val + f'.val from rfl, integrable_moderate_mul_forms h w,
        ← integral_add, mul_add, add_mul])
    (fun c f y ↦ by
      simp [show (c • f).val = c • f.val from rfl, ← integral_const_mul, mul_assoc, mul_left_comm])
    (fun f y y' ↦ by
      simp [show (y + y').val = y.val + y'.val from rfl, integrable_moderate_mul_forms h w,
        ← integral_add, mul_add])
    (fun c f y ↦ by
      simp [show (c • y).val = c • y.val from rfl, ← integral_const_mul, mul_left_comm])

/-- The types `k` on the source of an edge family form a pair of conjugate cuspidal types. -/
lemma Exchange.IsEdgeFamily.isConjKernelPair_source {I : Type*}
    {a : I → ∀ (n : Type) [Fintype n], AutChar E} {k : Bool → GInf E s → ℂ}
    {k' : Bool → GInf E t → ℂ} {d : Bool}
    {P : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ} (h : IsEdgeFamily a k k' d P) :
    IsConjKernelPair k :=
  h.left

/-- The types `k'` on the target of an edge family form a pair of conjugate cuspidal types. -/
lemma Exchange.IsEdgeFamily.isConjKernelPair_target {I : Type*}
    {a : I → ∀ (n : Type) [Fintype n], AutChar E} {k : Bool → GInf E s → ℂ}
    {k' : Bool → GInf E t → ℂ} {d : Bool}
    {P : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ} (h : IsEdgeFamily a k k' d P) :
    IsConjKernelPair k' :=
  h.right.left

section

variable {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d d' : Bool}

/-- For moderate weight `N` and forms `y` on `S` and `f` on `S'` whose types belong to conjugate
cuspidal pairs, the product of `N`, `y`, the theta kernel of `T'` and `S'` with datum `φ` and `f` is
integrable on the product of the two quotients. -/
lemma Exchange.integrable_kernel_mul_forms (hk : IsConjKernelPair k) (hk' : IsConjKernelPair k')
    (a b : AutChar E) (N : S.ModerateWeight T') (y : S.Form (k d)) (f : S'.Form (k' d'))
    (φ : 𝒮 (T'.hom S')) :
    Integrable (fun p : G E s × G E s' ↦ N.weightFn p.1 * y p.1 *
        ((T'.hom S').θ (pairWeil T' S' a b (N.comparisonMap p.1, p.2) φ) * f p.2))
      (S.quotMeasure.prod S'.quotMeasure) :=
  (pairThetaKer T' S' a b).swap.integrable_prod_weightFn (hk'.form_mem_rapidFunctions f) N
    (hk.form_mem_rapidFunctions y) φ

/-- Let `k`, `k'` be pairs of conjugate cuspidal types (`New.Exchange.IsConjKernelPair`), `y` a form
of type `k d` on `S` and `f` a form of type `k' d'` on `S'`. Let `N` be a moderate weight, with a
function on the group of `S` and a map from it to the group of `T'`. For a Fock vector `v` let θ_v
be the theta kernel of the pair `T'`, `S'` for the characters `a`, `b` and the datum
`modDatum T' S' 𝔪 Ψ v`, made of `v` at infinity and `Ψ` modulo `𝔪`. Then the integral of
`N.weightFn g * y g * θ_v (N.comparisonMap g, x) * f x` over `x` and `g` in the quotients of the
groups of `S'` and `S` is a continuous linear function of `v`. -/
lemma Exchange.exists_continuousLinearMap_eq_integral_kernel_mul_forms
    (hk : IsConjKernelPair k) (hk' : IsConjKernelPair k') (a b : AutChar E) {𝔪 : Modulus E}
    (Ψ : Matrix n' m' 𝔪.ResidueRing → ℂ) (N : S.ModerateWeight T') (y : S.Form (k d))
    (f : S'.Form (k' d')) :
    ∃ L : fockSpace (realSigns E (homSigns t' s')) →L[ℂ] ℂ,
      ∀ v : fockSpace (realSigns E (homSigns t' s')),
        L v = ∫ g : G E s, ∫ x : G E s', N.weightFn g * y g *
            ((T'.hom S').θ (pairWeil T' S' a b (N.comparisonMap g, x) (modDatum T' S' 𝔪 Ψ v)) * f x)
          ∂S'.quotMeasure ∂S.quotMeasure := by
  -- The integrand is a family `F` of bounded functionals of the datum, integrable at each datum, so
  -- its integral is a bounded functional. The datum is a continuous linear function `D` of `v`.
  let F (p : G E s × G E s') : 𝒮 (T'.hom S') →L[ℂ] ℂ := (N.weightFn p.1 * y p.1) •
    (T'.hom S').θ.smulRight (f p.2) ∘L pairWeil T' S' a b (N.comparisonMap p.1, p.2)
  have F_apply (p : G E s × G E s') (φ : 𝒮 (T'.hom S')) : F p φ = N.weightFn p.1 * y p.1 *
      ((T'.hom S').θ (pairWeil T' S' a b (N.comparisonMap p.1, p.2) φ) * f p.2) := rfl
  have F_int (φ : 𝒮 (T'.hom S')) :
      Integrable (fun p : G E s × G E s' ↦ F p φ) (S.quotMeasure.prod S'.quotMeasure) :=
    integrable_kernel_mul_forms hk hk' a b N y f φ
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : 𝒮 (T'.hom S') →L[ℂ] ℂ, ∀ φ : 𝒮 (T'.hom S'),
      Λ φ = ∫ p : G E s × G E s', F p φ ∂S.quotMeasure.prod S'.quotMeasure :=
    exists_continuousLinearMap_apply_eq_integral (S.quotMeasure.prod S'.quotMeasure) F F_int
  let D : fockSpace (realSigns E (homSigns t' s')) →L[ℂ] 𝒮 (T'.hom S') :=
    (T'.hom S').integrated.flip
      ((T'.hom S').schrodingerOp 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMatrix)) (T'.hom S').vacElem)
  have D_apply (v : fockSpace (realSigns E (homSigns t' s'))) : D v = modDatum T' S' 𝔪 Ψ v := rfl
  refine ⟨Λ ∘L D, fun v ↦ ?_⟩
  -- by Fubini the integral over the product is the iterated integral
  rw [ContinuousLinearMap.comp_apply, D_apply, hΛ, integral_prod _ (F_int _)]
  simp only [F_apply]

variable {e : GInf E t → ℂ}

omit [WeilData E] in
/-- For a continuous `α` of compact support on the real points of the group of `T`, a moderate
weight `M` and a form `U` on `T`, the product of `α r`, `M`, `f` and `U` moved by `r` is
integrable in the two variables. -/
lemma Exchange.integrable_mul_weight_mul_forms (hk' : IsConjKernelPair k')
    (α : CompactlySupportedContinuousMap (GInf E t) ℂ) (M : S'.ModerateWeight T)
    (f : S'.Form (k' d')) (U : T.Form e) :
    Integrable (fun p : GInf E t × G E s' ↦
        α p.1 * (M.weightFn p.2 * f p.2 * U (M.comparisonMap p.2 * (p.1, 1))))
      (volume.prod S'.quotMeasure) := by
  have h_int : Integrable (⇑M.weightFn * f.val) S'.quotMeasure :=
    ((hk'.form_mem_rapidFunctions f).right.mul M.isModerate).integrable
      (M.weightFn.continuous.mul f.prop.continuous)
  simpa [mul_assoc] using U.prop.isBoundedMeasurable.integrable_mul_comp
    (α.integrable.mul_prod h_int) fun p : GInf E t × G E s' ↦ M.comparisonMap p.2 * (p.1, 1)

/-- The seesaw for one pair of forms. If the lift of `y` by the datum of `Q` is the average against
`α` of the real translates of `U`, and the weight `N` times the kernel of `p` with characters `a'`,
`b'` and finite datum `Ψ'` agrees with `M` times the kernel with `a`, `b`, `Ψ` of the lift, namely
the kernel of `Q`, then the double integral of `N`, `y`, `f` and the kernel of `p` is the average
against `α` of the periods with weight `M` of `f` against the translates of `U`. -/
lemma Exchange.integral_kernel_mul_forms_eq_integral_periodPairing
    (hk : IsConjKernelPair k) (hk' : IsConjKernelPair k') {a b a' b' : AutChar E} {𝔪 : Modulus E}
    {Ψ : Matrix m n 𝔪.ResidueRing → ℂ} {Ψ' : Matrix n' m' 𝔪.ResidueRing → ℂ}
    {N : S.ModerateWeight T'} {M : S'.ModerateWeight T}
    {Q : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ}
    {p : MvPolynomial (NumberField.InfinitePlace E × n' × m') ℂ}
    {y : S.Form (k d)} (f : S'.Form (k' d')) {U : T.Form e}
    {α : CompactlySupportedContinuousMap (GInf E t) ℂ}
    (h_lift : lift (pairThetaKer S T a b)
      (modDatum S T 𝔪 Ψ (polyVector (realSigns E (homSigns s t)) Q)) y = realConv α U)
    (h_kernel : ∀ (g : G E s) (x : G E s'),
      N.weightFn g * modKernel T' S' a' b' 𝔪 Ψ' p (N.comparisonMap g) x =
        M.weightFn x * modKernel S T a b 𝔪 Ψ Q g (M.comparisonMap x)) :
    ∫ g : G E s, ∫ x : G E s', N.weightFn g * y g *
        (modKernel T' S' a' b' 𝔪 Ψ' p (N.comparisonMap g) x * f x)
          ∂S'.quotMeasure ∂S.quotMeasure =
      ∫ r : GInf E t, α r * periodPairing hk' M r f U := by
  -- By Fubini the integral over `g` may be taken inside; by the kernel identity it is then the
  -- lift of `y` with datum `Q` at `M.comparisonMap x`.
  simp_rw [modKernel, pairTheta, periodPairing, LinearMap.mk₂_apply, ← integral_const_mul (α _)]
  rw [integral_integral_swap (integrable_kernel_mul_forms hk hk' a' b' N y f _), eq_comm,
    integral_integral_swap (integrable_mul_weight_mul_forms hk' α M f U)]
  simp_rw [mul_left_comm (α _), integral_const_mul, ← realConv.eq_1, ← h_lift, lift,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun g ↦ ?_))
  simp only [modKernel, pairTheta] at h_kernel
  linear_combination -(y.val g * f.val x) * h_kernel g x

end

/-- The polynomials `p` for the pair `T' → S'` that match the pair `S → T` in the seesaw
`New.Exchange.seesaw_periods`. The data are families indexed by `o : J` and `i : X o`: forms `y` on
`S` and `f` on `S'`, moderate weights `N` and finite data `Ψ'`, with `y` of type `e₁`, lifts of type
`e₂` on `T`, and characters `a o` for `S → T` and `a' o` for `T' → S'`; sums run over `W o` with
coefficients `u o`. The polynomial `p` matches if there are a polynomial `Q`, finite data `Ψ` and
moderate weights `M` with two properties. (a) For every real point, the sums of the periods with
weight `M` of `f` against the lifts of `y` by `Φ` and `Ψ`, moved by that point, are a multiple of
the vector `c`. (b) The weight of `N` times the kernel of `p` and `Ψ'` along the map of `N` equals
the weight of `M` times the kernel of `Q` and `Ψ` along the map of `M`. -/
def Exchange.IsSeesawMatched {J : Type*} {X : J → Type} {𝔪 : J → Modulus E}
    {e₁ : GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d' : Bool} (hk' : IsConjKernelPair k')
    (T : Space E m t) (e₂ : GInf E t → ℂ) (a a' : J → ∀ (n : Type) [Fintype n], AutChar E)
    (Φ : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ)
    (W : ∀ o : J, Finset (X o)) (u : ∀ o : J, X o → ℂ) (c : J → ℂ)
    (y : ∀ o : J, X o → S.Form e₁) (f : ∀ o : J, X o → S'.Form (k' d'))
    (N : ∀ o : J, X o → S.ModerateWeight T')
      (Ψ' : ∀ o : J, X o → Matrix n' m' (𝔪 o).ResidueRing → ℂ)
    (p : MvPolynomial (NumberField.InfinitePlace E × n' × m') ℂ) : Prop :=
  ∃ (Q : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ)
    (Ψ : ∀ o : J, X o → Matrix m n (𝔪 o).ResidueRing → ℂ) (M : ∀ o : J, X o → S'.ModerateWeight T),
    -- (a) the `u`-weighted sums of the periods of the lifts to `T` are proportional to `c`
    (∀ r : GInf E t, ∃ β : ℂ, ∀ o : J,
      ∑ i ∈ W o, u o i *
          periodPairing hk' (M o i) r (f o i) (modLift S T (a o) Φ (Ψ o i) e₁ e₂ (y o i)) =
        β * c o) ∧
    -- (b) the two kernels agree up to the weights
    ∀ (o : J) (i : X o) (g : G E s) (x : G E s'),
      (N o i).weightFn g *
          modKernel T' S' (a' o m') (a' o n') (𝔪 o) (Ψ' o i) p ((N o i).comparisonMap g) x =
        (M o i).weightFn x *
          modKernel S T (a o n) (a o m) (𝔪 o) (Ψ o i) Q g ((M o i).comparisonMap x)

/-- Seesaw, for families indexed by `o : J` and `i : X o`. Take two edge families
(`New.Exchange.IsEdgeFamily`): characters `a` with polynomial `Φ` for `S → T`, and characters `a'`
with polynomial `Φ'` for `T' → S'`. Take forms `y o i` on `S` and `f o i` on `S'`, moderate weights
`N o i`, and finite data `Ψ' o i` on matrices over residue rings. Suppose the matched polynomials
(`New.Exchange.IsSeesawMatched`) span all polynomials. These are the ones whose kernel agrees, up to
moderate weights, with a kernel of `S → T` for some polynomial and finite data `Ψ`, such that the
`u`-weighted sums over `W o` of the periods of `f` against the real translates of the lifts of `y`
by `Φ` and `Ψ` are multiples of `c`. Then there is a single `β` such that, for every `o`, the sum
over `i ∈ W o` of `u o i` times the period (`New.Space.periodPairing`, with weight `N o i`, moved by
`r`) of `y o i` against the transposed lift `modTransposedLift` of `f o i` equals `β * c o`. -/
lemma Exchange.seesaw_periods (J : Type*) {X : J → Type}
    {a a' : J → ∀ (n : Type) [Fintype n], AutChar E} {𝔪 : J → Modulus E} {W : ∀ o : J, Finset (X o)}
    {c : J → ℂ} {k : Bool → GInf E s → ℂ} {l : Bool → GInf E t → ℂ} {k' : Bool → GInf E s' → ℂ}
    {l' : Bool → GInf E t' → ℂ} {d d' : Bool}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ}
    {Φ' : MvPolynomial (NumberField.InfinitePlace E × n' × m') ℂ} {r : GInf E t'}
    {u : ∀ o : J, X o → ℂ} {y : ∀ o : J, X o → S.Form (k d)} {f : ∀ o : J, X o → S'.Form (k' !d')}
    {N : ∀ o : J, X o → S.ModerateWeight T'}
      {Ψ' : ∀ o : J, X o → Matrix n' m' (𝔪 o).ResidueRing → ℂ}
    (h_edge : IsEdgeFamily a k l d Φ) (h_edge' : IsEdgeFamily a' l' k' d' Φ')
    (h_span : ⊤ ≤ span ℂ {p : MvPolynomial (NumberField.InfinitePlace E × n' × m') ℂ |
      IsSeesawMatched h_edge'.isConjKernelPair_target T (l d) a a' Φ W u c y f N Ψ' p}) :
    ∃ β : ℂ, ∀ o : J,
      ∑ i ∈ W o, u o i *
          periodPairing h_edge.isConjKernelPair_source (N o i) r (y o i)
            (modTransposedLift T' S' (a' o) Φ' (Ψ' o i) (k' !d') (l' !d') (f o i)) =
        β * c o := by
  -- For a Fock vector `v` let `L v o` be the `u o`-weighted sum over `W o` of the double integrals
  -- of the kernel of `T' → S'` against `N * y` and `f`. The family `L v` is continuous in `v`, lies
  -- on the line `ℂ ∙ c` for the matched polynomials (see-saw and Fubini), hence for all `v`; the
  -- claim is the case of a translate of `Φ'`. The characters `a'` have weights `γ`, `γ'` that do
  -- not depend on `o`.
  obtain ⟨-, hk', γ, γ', ψ, hγ, hγ', -⟩ := id h_edge'
  have hk : IsConjKernelPair k := h_edge.isConjKernelPair_source
  have h_functional (o : J) (i : X o) :
      ∃ Λ : fockSpace (realSigns E (homSigns t' s')) →L[ℂ] ℂ,
        ∀ v : fockSpace (realSigns E (homSigns t' s')),
          Λ v = ∫ g : G E s, ∫ x : G E s', (N o i).weightFn g * y o i g *
              ((T'.hom S').θ (pairWeil T' S' (a' o m') (a' o n') ((N o i).comparisonMap g, x)
                (modDatum T' S' (𝔪 o) (Ψ' o i) v)) * f o i x) ∂S'.quotMeasure ∂S.quotMeasure :=
    exists_continuousLinearMap_eq_integral_kernel_mul_forms hk hk' (a' o m') (a' o n') (Ψ' o i)
      (N o i) (y o i) (f o i)
  choose Lᵢ hLᵢ using h_functional
  let L : fockSpace (realSigns E (homSigns t' s')) →L[ℂ] J → ℂ :=
    .pi fun o ↦ ∑ i ∈ W o, u o i • Lᵢ o i
  have L_apply (v : fockSpace (realSigns E (homSigns t' s'))) (o : J) :
      L v o = ∑ i ∈ W o, u o i * Lᵢ o i v := by simp [L]
  have h_line (v : fockSpace (realSigns E (homSigns t' s'))) : L v ∈ ℂ ∙ c := by
    -- The preimage of the line is closed and polynomials are dense; matched ones span them.
    refine denseRange_polyVector.induction_on v
      ((closed_of_finiteDimensional _).preimage L.continuous) fun p ↦
        (span_le (p := (ℂ ∙ c).comap (L.toLinearMap ∘ₗ polyVector _))).2 ?_ (h_span mem_top)
    rintro p ⟨Q, Ψ, M, h_period, h_kernel⟩
    let U (o : J) (i : X o) : T.Form (l d) := modLift S T (a o) Φ (Ψ o i) (k d) (l d) (y o i)
    -- `P o i r` is the period of `f o i` against the lift `U o i` moved by `r`
    let P (o : J) (i : X o) (r : GInf E t) : ℂ := periodPairing hk' (M o i) r (f o i) (U o i)
    choose β hβ using show ∀ r, ∃ β : ℂ, ∀ o, ∑ i ∈ W o, u o i * P o i r = β * c o from h_period
    -- the lift with datum `Q` is the average against `α` of real translates of that with `Φ`
    obtain ⟨α, h_avg⟩ : ∃ α : CompactlySupportedContinuousMap (GInf E t) ℂ, ∀ (o : J) (i : X o),
        lift (pairThetaKer S T (a o n) (a o m))
            (modDatum S T (𝔪 o) (Ψ o i) (polyVector (realSigns E (homSigns s t)) Q)) (y o i) =
          realConv α (U o i) :=
      (h_edge.exists_lift_eq_realConv Q).imp fun α hα o i ↦ hα o S T (𝔪 o) (Ψ o i) (y o i)
    have h_int (o : J) (i : X o) : Integrable fun r : GInf E t ↦ α r * P o i r := by
      simpa [P, periodPairing, integral_const_mul] using
        (integrable_mul_weight_mul_forms hk' α (M o i) (f o i) (U o i)).integral_prod_left
    -- the see-saw: each double integral in `L` is the `α`-average of the periods of the lift
    have h_seesaw (o : J) (i : X o) : Lᵢ o i (polyVector _ p) = ∫ r, α r * P o i r :=
      (hLᵢ o i _).trans <| integral_kernel_mul_forms_eq_integral_periodPairing hk hk' (f o i)
        (h_avg o i) (h_kernel o i)
    -- average `hβ` against `α` and exchange the finite sum with the integral over `r`
    refine mem_span_singleton.2 ⟨∫ r, α r * β r, funext fun o ↦ ?_⟩
    calc (∫ r, α r * β r) * c o = ∫ r, ∑ i ∈ W o, u o i * (α r * P o i r) := by
          simp_rw [← integral_mul_const, mul_assoc, ← hβ, Finset.mul_sum, mul_left_comm _ (u ..)]
      _ = L (polyVector _ p) o := by
          rw [L_apply, integral_finsetSum _ fun i _ ↦ (h_int o i).const_mul _]
          simp_rw [integral_const_mul, h_seesaw]
  -- The transposed lift is the integral of the kernel against `f` (`coe_formLift`); translating it
  -- by `r` moves the datum (`lift_mul_right`), and only its real part (`pairWeil_integrated`, by
  -- the weights `hγ`, `hγ'`).
  have h_descent (o : J) (i : X o) :
      periodPairing hk (N o i) r (y o i)
          (modTransposedLift T' S' (a' o) Φ' (Ψ' o i) (k' !d') (l' !d') (f o i)) =
        Lᵢ o i (realPairWeil γ γ' (r, 1) (polyVector _ Φ')) := by
    have h_translate (g : G E t') :
        (modTransposedLift T' S' (a' o) Φ' (Ψ' o i) (k' !d') (l' !d') (f o i)).val (g * (r, 1)) =
          ∫ x : G E s', (T'.hom S').θ (pairWeil T' S' (a' o m') (a' o n') (g, x)
            (modDatum T' S' (𝔪 o) (Ψ' o i) (realPairWeil γ γ' (r, 1) (polyVector _ Φ')))) *
              f o i x ∂S'.quotMeasure := by
      rw [(h_edge'.isArrow_swap T' S' (Ψ' o i) o).coe_formLift, lift_mul_right]
      simp [lift, modDatum, ← Prod.mk_one_one, pairWeil_integrated]
    simp only [hLᵢ, periodPairing, LinearMap.mk₂_apply, h_translate, integral_const_mul]
  obtain ⟨β, hβ⟩ := mem_span_singleton.1 (h_line (realPairWeil γ γ' (r, 1) (polyVector _ Φ')))
  refine ⟨β, fun o ↦ ?_⟩
  simp_rw [h_descent, ← L_apply, ← hβ, Pi.smul_apply, smul_eq_mul]

end New

end

end GrhPort3

-- Lib.GLn.SchurModule.LeadingRows
section GrhPort4

/-!
# Fillings whose columns begin with the leading rows

At each place `τ` the rows `n τ`, in the order `rowEquivFin`, are `q τ` leading rows followed by as
many later rows as `m τ` has. A filling of the later rows, for the diagram without its first `q τ`
rows, becomes a filling of all rows: the leading rows go on top of each column, and a column of
height `h < q τ` gets the first `h` rows. The hook number of the smaller diagram times the product
of minors of this filling is the polynomial of an integral vector of the Weyl module.

* `New.leadingWedge`: puts the first `q τ` rows on top of a filling of the later rows.
* `New.aeval_fillingPoly_leadingWedge`: where the top blocks of `y` are invertible, its product of
  minors at `y` is a factor independent of the filling times the product of minors of the given
  filling at the Schur complement of `y`.
* `New.leadingWedgeMatrix_mulVec_weylEval`: the induced map on tensors sends the tensor of the
  evaluation vector at an integer array `y` to that at `diag(1, y)`.
* `New.exists_fillingMatrix_mulVec_eq_leadingWedgeMatrix_mulVec`: hence it maps the smaller Weyl
  module into the larger one.
* `New.exists_toPoly_eq_hookNumber_smul_leadingWedge`: the integrality statement.

The integrality statement follows from `New.GL.exists_toPoly_eq_hookNumber_smul` for the smaller
diagram, carried over by the map of tensors above, and the formula for the determinant of a block
matrix by the Schur complement (`Matrix.det_fromBlocks₁₁`).

Notions from other files:
* `rankAt n τ` is the number of rows at `τ`, and `rowEquivFin n τ` numbers them by
  `Fin (rankAt n τ)`.
* `ColumnFilling n κ`: for each of the `κ τ h` columns of height `h < rankAt n τ`, an
  `IncreasingMap (rankAt n τ) h`, that is a strictly increasing sequence of `h` row numbers.
* `fillingPoly ℤ T`: the product of the minors that the columns of the filling `T` cut out of the
  array of variables `X (row, column)`, as an element of `MatrixPoly`.
* `WeylIndexFamily n κ` indexes the standard basis of the Weyl module for the column counts `κ`,
  `toPoly n κ` sends a coordinate vector in this basis to its polynomial, `fillingMatrix n κ`
  embeds this module into the tensors, and `hookNumber` is the Fock pairing of the product of
  leading minors with itself.

## Relation to the literature

Part of a known result, the branching rule from GL(n+1) to GL(n), for any number of removed rows.
-/

noncomputable section

open MvPolynomial Matrix New «GL»

namespace New

/-! ### Increasing sequences -/

/-- Let `f` be an increasing sequence of `k` of the numbers below `M` (an `IncreasingMap`). The
numbers below `p`, followed by `p + f 0, p + f 1, …`, form an increasing sequence. -/
lemma strictMono_append_natAdd {p M k : ℕ} (f : IncreasingMap M k) :
    StrictMono (Fin.append (Fin.castAdd M) (Fin.natAdd p ∘ f.1)) := by
  intro s t hst
  induction s using Fin.addCases with
  | left a =>
    induction t using Fin.addCases with
    | left b => simpa only [Fin.lt_def, Fin.append_left, Fin.val_castAdd] using hst
    | right b => simpa [Fin.lt_def] using a.isLt.trans_le (Nat.le_add_right p (f.1 b))
  | right a =>
    induction t using Fin.addCases with
    | left b =>
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hst
      omega
    | right b => simpa using f.2 ((Fin.natAdd_lt_natAdd_iff p).1 hst)

/-- In an increasing sequence of numbers below `N` (an `IncreasingMap`), the term of index `a` is at
least `a`. -/
lemma le_val_of_increasingMap {N h : ℕ} (f : IncreasingMap N h) (a : ℕ) (ha : a < h) :
    a ≤ (f.1 ⟨a, ha⟩ : ℕ) := by
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih => exact (ih (Nat.lt_of_succ_lt ha)).trans_lt (f.2 (Fin.mk_lt_mk.2 a.lt_succ_self))

/-- Let `f` be an increasing sequence of `h` numbers below `N` (an `IncreasingMap`) that takes each
value less than both `p` and `h`. Then each term of index less than `p` is equal to its index. -/
lemma val_eq_of_forall_exists_val_eq {N h p : ℕ} (f : IncreasingMap N h)
    (h_onto : ∀ s : Fin h, (s : ℕ) < p → ∃ t : Fin h, (f.1 t : ℕ) = s)
    (a : ℕ) (ha : a < h) (hap : a < p) : (f.1 ⟨a, ha⟩ : ℕ) = a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    obtain ⟨⟨t, ht⟩, h_val⟩ : ∃ t : Fin h, (f.1 t : ℕ) = a := h_onto ⟨a, ha⟩ hap
    have h_le : t ≤ a := (le_val_of_increasingMap f t ht).trans_eq h_val
    rcases h_le.eq_or_lt with rfl | h_lt
    · exact h_val
    · have h_self : (f.1 ⟨t, ht⟩ : ℕ) = t := ih t h_lt ht (h_lt.trans hap)
      omega

/-! ### Putting the leading rows on top -/

section LeadingRows

variable {Φ : Type} {n m : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, Fintype (m τ)]
  {q : Φ → ℕ} {κ : Φ → ℕ → ℕ}

/-- The column counts after deleting the first `q τ` rows of the diagram with `κ τ h` columns of
height `h` at the place `τ`: the columns of height `h` are the old columns of height `q τ + h`. -/
abbrev flatColumns (q : Φ → ℕ) (κ : Φ → ℕ → ℕ) : Φ → ℕ → ℕ :=
  fun (τ : Φ) (h : ℕ) ↦ κ τ (q τ + h)

/-- A column filling gives for each column an increasing sequence of row numbers. The filling
`leadingWedge h_rank T` of the rows `n τ` puts the first `q τ` of them on top of each column of a
filling `T` of the later rows `m τ`, and fills each column of height `h < q τ` with the first `h`
rows. -/
def leadingWedge (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (T : ColumnFilling m (flatColumns q κ)) : ColumnFilling n κ :=
  fun (τ : Φ) (h : Fin (rankAt n τ)) ↦
    Fin.addCases (motive := fun h : Fin (q τ + rankAt m τ) ↦
        Fin (κ τ h) → IncreasingMap (rankAt n τ) h)
      (fun (h : Fin (q τ)) (_ : Fin (κ τ h)) ↦
        ⟨Fin.castLE ((Fin.castAdd (rankAt m τ) h).cast (h_rank τ)).isLt.le,
          Fin.strictMono_castLE _⟩)
      (fun (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) ↦
        ⟨Fin.cast (h_rank τ) ∘
            Fin.append (Fin.castAdd (rankAt m τ)) (Fin.natAdd (q τ) ∘ (T τ k j).1),
          (Fin.cast_strictMono (h_rank τ)).comp (strictMono_append_natAdd (T τ k j))⟩)
      (Fin.cast (h_rank τ).symm h)

/-- Let `T` be a filling of the later rows, where `n τ` has `q τ` rows more than `m τ`. In
`leadingWedge h_rank T`, which puts the first `q τ` rows on top of `T`, a column of height
`h < q τ` is filled with the first `h` rows: its entry of index `s` is `s`. -/
lemma leadingWedge_castAdd (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (T : ColumnFilling m (flatColumns q κ)) (τ : Φ) (h : Fin (q τ)) (j : Fin (κ τ h)) (s : Fin h) :
    ((leadingWedge h_rank T τ (Fin.cast (h_rank τ) (Fin.castAdd (rankAt m τ) h)) j).1 s : ℕ) =
      s := by
  simp [leadingWedge]

/-- Let `T` be a filling of the later rows, where `n τ` has `q τ` rows more than `m τ`. In
`leadingWedge h_rank T`, which puts the first `q τ` rows on top of `T`, a column of height
`q τ + k` consists of those rows followed by the entries of `T`, shifted by `q τ`. -/
lemma leadingWedge_natAdd (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (T : ColumnFilling m (flatColumns q κ)) (τ : Φ) (k : Fin (rankAt m τ))
    (j : Fin (κ τ (q τ + k))) :
    (leadingWedge h_rank T τ (Fin.cast (h_rank τ) (Fin.natAdd (q τ) k)) j).1 =
      Fin.cast (h_rank τ) ∘
        Fin.append (Fin.castAdd (rankAt m τ)) (Fin.natAdd (q τ) ∘ (T τ k j).1) := by
  simp [leadingWedge]

/-- The map `leadingWedge h_rank`, which puts the first `q τ` rows on top of a filling of the later
rows, is injective: the filling is recovered from the later entries of each column. -/
lemma leadingWedge_injective (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) :
    Function.Injective (leadingWedge (κ := κ) h_rank) := by
  intro T T' hT
  funext τ k j
  refine Subtype.ext (funext fun s : Fin k ↦ ?_)
  have h_rows := congrArg (fun U : ColumnFilling n κ ↦
    (U τ (Fin.cast (h_rank τ) (Fin.natAdd (q τ) k)) j).1 (Fin.natAdd (q τ) s)) hT
  simpa [leadingWedge_natAdd, Fin.ext_iff] using h_rows

/-- A filling `U` is in the range of `leadingWedge h_rank`, which puts the first `q τ` rows on top
of a filling of the later rows, if in every column of `U` the entry of index `a < q τ` is row
`a`. -/
lemma mem_range_leadingWedge (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    {U : ColumnFilling n κ}
    (h_fixed : ∀ (τ : Φ) (h : Fin (rankAt n τ)) (j : Fin (κ τ h)) (a : ℕ) (ha : a < h),
      a < q τ → ((U τ h j).1 ⟨a, ha⟩ : ℕ) = a) :
    U ∈ Set.range (leadingWedge h_rank) := by
  -- In a column of height `q τ + k` take the last `k` entries and subtract `q τ`.
  let column (τ : Φ) (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) :
      IncreasingMap (rankAt n τ) (q τ + k) :=
    U τ (Fin.cast (h_rank τ) (Fin.natAdd (q τ) k)) j
  let later (τ : Φ) (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) (s : Fin k) :
      Fin (rankAt n τ) := (column τ k j).1 (Fin.natAdd (q τ) s)
  have h_le (τ : Φ) (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) (s : Fin k) :
      q τ ≤ (later τ k j s : ℕ) :=
    (Nat.le_add_right (q τ) s).trans
      (le_val_of_increasingMap (column τ k j) (q τ + s) (Fin.natAdd (q τ) s).isLt)
  have h_lt (τ : Φ) (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) (s : Fin k) :
      later τ k j s - q τ < rankAt m τ :=
    Nat.sub_lt_left_of_lt_add (h_le τ k j s) ((later τ k j s).isLt.trans_eq (h_rank τ).symm)
  have h_mono (τ : Φ) (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) :
      StrictMono fun s : Fin k ↦ (⟨later τ k j s - q τ, h_lt τ k j s⟩ : Fin (rankAt m τ)) :=
    fun s t hst ↦ Nat.sub_lt_sub_right (h_le τ k j s)
      ((column τ k j).2 ((Fin.natAdd_lt_natAdd_iff (q τ)).2 hst))
  let T : ColumnFilling m (flatColumns q κ) := fun τ k j ↦
    ⟨fun s : Fin k ↦ ⟨later τ k j s - q τ, h_lt τ k j s⟩, h_mono τ k j⟩
  refine ⟨T, ?_⟩
  refine funext fun τ ↦ funext fun h ↦ funext fun j ↦ Subtype.ext (funext fun s ↦ Fin.ext ?_)
  obtain ⟨p, rfl⟩ : ∃ p, Fin.cast (h_rank τ) p = h := ⟨Fin.cast (h_rank τ).symm h, rfl⟩
  induction p using Fin.addCases with
  | left h =>
    exact (leadingWedge_castAdd h_rank T τ h j s).trans
      (h_fixed τ _ j s s.isLt (s.isLt.trans h.isLt)).symm
  | right k =>
    rw [leadingWedge_natAdd h_rank T τ k j]
    induction s using Fin.addCases with
    | left a =>
      simp only [Function.comp_apply, Fin.append_left, Fin.val_cast, Fin.val_castAdd]
      exact (h_fixed τ _ j a (Fin.castAdd k a).isLt a.isLt).symm
    | right s => simpa [T] using Nat.add_sub_cancel' (h_le τ k j s)

/-! ### The Schur complement of the top block -/

variable {S : Type} [CommRing S]

/-- The entry of the array `y` in column `t` and in the row of `n τ` whose position, in the order
`rowEquivFin`, is `p`. The first `q τ` positions are the leading rows, the others the later ones. -/
abbrev positionEntry (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) (τ : Φ) (p : Fin (q τ + rankAt m τ)) (t : ℕ) : S :=
  y (⟨τ, (rowEquivFin n τ).symm (Fin.cast (h_rank τ) p)⟩, t)

/-- The square block of the array `y` in the first `q τ` rows and the first `q τ` columns. -/
def topBlock (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) (y : (Σ τ : Φ, n τ) × ℕ → S)
    (τ : Φ) : Matrix (Fin (q τ)) (Fin (q τ)) S :=
  of fun a b : Fin (q τ) ↦ positionEntry h_rank y τ (Fin.castAdd (rankAt m τ) a) b

/-- Two integral polynomials in the entries of an array (`MatrixPoly`) are equal if, over every
commutative ring, they agree at every array whose top blocks, the squares in the first `q τ` rows
and columns (`topBlock`), are all invertible. -/
lemma eq_of_aeval_eq_of_isUnit_topBlock (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    {P P' : MatrixPoly (Σ τ : Φ, n τ) ℤ}
    (h_agree : ∀ (S : Type) [CommRing S] (y : (Σ τ : Φ, n τ) × ℕ → S),
      (∀ τ : Φ, IsUnit (topBlock h_rank y τ).det) → aeval y P = aeval y P') : P = P' := by
  -- Take for `y` the array of the variables, in the field of rational functions. Its top blocks
  -- are invertible: their determinants are nonzero, as each block specializes to the unit matrix.
  let A : Type := MatrixPoly (Σ τ : Φ, n τ) ℤ
  let φ : A →+* FractionRing A := algebraMap A (FractionRing A)
  have h_inj : Function.Injective φ := IsFractionRing.injective A (FractionRing A)
  have h_generic (τ : Φ) : (topBlock (S := A) h_rank X τ).det ≠ 0 := by
    let unitArray : (Σ τ : Φ, n τ) × ℕ → ℤ := permArray fun σ a ↦ (rowEquivFin n σ a : ℕ)
    have h_one : (eval unitArray).mapMatrix (topBlock (S := A) h_rank X τ) = 1 :=
      Matrix.ext fun a b ↦ by
        simp [topBlock, unitArray, permArray, Matrix.one_apply, Fin.val_inj]
    exact ne_zero_of_map (f := eval unitArray) (by simp [RingHom.map_det, h_one])
  have h_unit (τ : Φ) : IsUnit (topBlock h_rank (φ ∘ X) τ).det := by
    change IsUnit (φ.mapMatrix (topBlock h_rank X τ)).det
    rw [← RingHom.map_det, isUnit_iff_ne_zero, map_ne_zero_iff φ h_inj]
    exact h_generic τ
  have h_value : eval₂Hom (Int.castRingHom _) (φ ∘ X) = φ :=
    MvPolynomial.ringHom_ext (by simp) (by simp)
  exact h_inj (by
    simpa only [aeval_def, algebraMap_int_eq, ← coe_eval₂Hom, h_value] using
      h_agree _ (φ ∘ X) h_unit)


/-- The Schur complement of the top block: with `y = (A, B; C, D)` and `A` the top block, the array
`D - C A⁻¹ B` of the later rows and columns. The inverse is the adjugate one (`Matrix.inv`), so
this is the true Schur complement only where `A` is invertible. -/
def schurComplementArray (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) : (Σ τ : Φ, m τ) × ℕ → S :=
  fun (⟨τ, i⟩, t) ↦
    let row : Fin (q τ + rankAt m τ) := Fin.natAdd (q τ) (rowEquivFin m τ i)
    positionEntry h_rank y τ row (q τ + t) -
      (fun a : Fin (q τ) ↦ positionEntry h_rank y τ row a) ⬝ᵥ (topBlock h_rank y τ)⁻¹ *ᵥ
        fun b : Fin (q τ) ↦ positionEntry h_rank y τ (Fin.castAdd (rankAt m τ) b) (q τ + t)

/-- At the place `τ` the rows are read in the order `rowEquivFin` through `positionEntry`, and the
top block is the one in the first `q τ` rows and columns. If this block of `y` is invertible, the
minor on the first `q τ` rows, the later rows `I` and the first `q τ + k` columns is its determinant
times the minor of the Schur complement (`schurComplementArray`) on the rows `I` and the first `k`
columns. -/
lemma det_positionEntry_append (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) {τ : Φ} (hy : IsUnit (topBlock h_rank y τ).det) {k : ℕ}
    (I : Fin k → Fin (rankAt m τ)) :
    (of fun s t : Fin (q τ + k) ↦ positionEntry h_rank y τ
        (Fin.append (Fin.castAdd (rankAt m τ)) (Fin.natAdd (q τ) ∘ I) s) t).det =
      (topBlock h_rank y τ).det * (of fun s t : Fin k ↦
        schurComplementArray h_rank y (⟨τ, (rowEquivFin m τ).symm (I s)⟩, t)).det := by
  -- Split the matrix into blocks and apply the determinant formula for the Schur complement.
  let B : Matrix (Fin (q τ)) (Fin k) S :=
    of fun a t ↦ positionEntry h_rank y τ (Fin.castAdd (rankAt m τ) a) (q τ + t)
  let C : Matrix (Fin k) (Fin (q τ)) S :=
    of fun s b ↦ positionEntry h_rank y τ (Fin.natAdd (q τ) (I s)) b
  let D : Matrix (Fin k) (Fin k) S :=
    of fun s t ↦ positionEntry h_rank y τ (Fin.natAdd (q τ) (I s)) (q τ + t)
  have h_blocks : (of fun s t : Fin (q τ + k) ↦ positionEntry h_rank y τ
      (Fin.append (Fin.castAdd (rankAt m τ)) (Fin.natAdd (q τ) ∘ I) s) t).submatrix
        finSumFinEquiv finSumFinEquiv = fromBlocks (topBlock h_rank y τ) B C D := by
    ext (a | s) (b | t) <;> simp [B, C, D, topBlock]
  have h_complement : D - C * (topBlock h_rank y τ)⁻¹ * B = of fun s t : Fin k ↦
      schurComplementArray h_rank y (⟨τ, (rowEquivFin m τ).symm (I s)⟩, t) :=
    Matrix.ext fun s t ↦ by
      simp [schurComplementArray, B, C, D, Matrix.mul_assoc, Matrix.mul_apply, mulVec, dotProduct]
  let _ : Invertible (topBlock h_rank y τ) := invertibleOfIsUnitDet _ hy
  rw [← det_submatrix_equiv_self finSumFinEquiv, h_blocks, det_fromBlocks₁₁, invOf_eq_nonsing_inv,
    h_complement]

/-- The array `diag(1, y)`: an array `y` of the later rows, moved to the later columns and completed
by the unit matrix in the first `q τ` rows and columns. -/
def blockArray (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) (y : (Σ τ : Φ, m τ) × ℕ → S) :
    (Σ τ : Φ, n τ) × ℕ → S :=
  fun (⟨τ, x⟩, t) ↦
    Fin.addCases (fun a : Fin (q τ) ↦ if t = a then 1 else 0)
      (fun i : Fin (rankAt m τ) ↦
        if q τ ≤ t then y (⟨τ, (rowEquivFin m τ).symm i⟩, t - q τ) else 0)
      (Fin.cast (h_rank τ).symm (rowEquivFin n τ x))

/-- The product of the leading `h × h` minors of `y` over the columns of height `h < q τ`, times the
determinant of the top block for each column of height `h` with `q τ ≤ h < rankAt n τ`. -/
def leadingFactor [Fintype Φ] (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) (κ : Φ → ℕ → ℕ) : S :=
  ∏ τ : Φ, (∏ h : Fin (q τ), (of fun s t : Fin h ↦ positionEntry h_rank y τ
      (Fin.castAdd (rankAt m τ) (Fin.castLE h.is_le' s)) t).det ^ κ τ h) *
    ∏ k : Fin (rankAt m τ), (topBlock h_rank y τ).det ^ κ τ (q τ + k)

/-- Let `leadingWedge h_rank T` be the filling that begins each column of height `h` with the first
`min h (q τ)` rows and goes on as the filling `T` of the later rows `m τ`, whose column counts
`flatColumns q κ` are those of the diagram without its first `q τ` rows. At an array `y` with
invertible top blocks, its product of minors `fillingPoly` is the product of minors of `T` at the
Schur complement of the top blocks times `leadingFactor h_rank y κ`, a product of leading minors and
top determinants which does not depend on `T`. -/
lemma aeval_fillingPoly_leadingWedge [Fintype Φ]
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, n τ) × ℕ → S) (hy : ∀ τ : Φ, IsUnit (topBlock h_rank y τ).det)
    (T : ColumnFilling m (flatColumns q κ)) :
    aeval y (fillingPoly ℤ (leadingWedge h_rank T)) =
      leadingFactor h_rank y κ * aeval (schurComplementArray h_rank y) (fillingPoly ℤ T) := by
  -- A column of height below `q τ` gives a leading minor.
  have h_short (τ : Φ) (h : Fin (q τ)) (j : Fin (κ τ h)) :
      aeval y (minor ℤ (Sigma.mk τ ∘ fillingRows (leadingWedge h_rank T) τ
          (Fin.cast (h_rank τ) (Fin.castAdd (rankAt m τ) h)) j)) =
        (of fun s t : Fin h ↦ positionEntry h_rank y τ
          (Fin.castAdd (rankAt m τ) (Fin.castLE h.is_le' s)) t).det := by
    have h_row (s : Fin h) :
        (leadingWedge h_rank T τ (Fin.cast (h_rank τ) (Fin.castAdd (rankAt m τ) h)) j).1 s =
          Fin.cast (h_rank τ) (Fin.castAdd (rankAt m τ) (Fin.castLE h.is_le' s)) :=
      Fin.ext (leadingWedge_castAdd h_rank T τ h j s)
    simp [minor, AlgHom.map_det, fillingRows, h_row, Matrix.map]
  -- Any other column gives the determinant of the top block times a minor of the complement.
  have h_tall (τ : Φ) (k : Fin (rankAt m τ)) (j : Fin (κ τ (q τ + k))) :
      aeval y (minor ℤ (Sigma.mk τ ∘ fillingRows (leadingWedge h_rank T) τ
          (Fin.cast (h_rank τ) (Fin.natAdd (q τ) k)) j)) =
        (topBlock h_rank y τ).det *
          aeval (schurComplementArray h_rank y) (minor ℤ (Sigma.mk τ ∘ fillingRows T τ k j)) := by
    simpa [minor, AlgHom.map_det, fillingRows, Matrix.map, leadingWedge_natAdd] using
      det_positionEntry_append h_rank y (hy τ) (T τ k j).1
  simp only [fillingPoly, tableauPoly, leadingFactor, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  -- Split the heights of the columns into those below `q τ` and the others.
  rw [← Function.Bijective.prod_comp (e := Fin.cast (h_rank τ)) (finCongr (h_rank τ)).bijective,
    Fin.prod_univ_add, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · simp [h_short]
  · simp [h_tall, Finset.prod_mul_distrib]

end LeadingRows

/-! ### The tensor of `diag(1, y)` -/

variable {Φ : Type} {n m : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, Fintype (m τ)]
  {q : Φ → ℕ} {κ : Φ → ℕ → ℕ} [Fintype Φ]

/-- The product of minors `fillingPoly` of `leadingWedge h_rank T` (the first `q τ` rows on top of
the columns of a filling `T` of the later rows `m τ`, whose column counts `flatColumns q κ` are
those of `κ` without the first `q τ` rows), evaluated at the block array `diag(1, y)`, is the
product of minors of `T` at `y`. -/
lemma aeval_fillingPoly_blockArray (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, m τ) × ℕ → ℤ) (T : ColumnFilling m (flatColumns q κ)) :
    aeval (blockArray h_rank y) (fillingPoly ℤ (leadingWedge h_rank T)) =
      aeval y (fillingPoly ℤ T) := by
  have h_top (τ : Φ) : topBlock h_rank (blockArray h_rank y) τ = 1 :=
    Matrix.ext fun a b ↦ by
      simp [topBlock, blockArray, Matrix.one_apply, Fin.val_inj, eq_comm]
  have h_corner (τ : Φ) (h : Fin (q τ)) : (of fun s t : Fin h ↦ positionEntry h_rank
      (blockArray h_rank y) τ (Fin.castAdd (rankAt m τ) (Fin.castLE h.is_le' s)) t) = 1 :=
    Matrix.ext fun s t ↦ by simp [blockArray, Matrix.one_apply, Fin.val_inj, eq_comm]
  have h_complement : schurComplementArray h_rank (blockArray h_rank y) = y := funext fun _ ↦ by
    simp [schurComplementArray, blockArray, dotProduct, Fin.is_lt, not_le.2]
  rw [aeval_fillingPoly_leadingWedge h_rank _ fun τ ↦ by simp [h_top], h_complement]
  simp [leadingFactor, h_top, h_corner]

/-- Let `U` be a filling of all rows `n τ`, by their positions. If its product of minors
`fillingPoly` does not vanish at the block array `diag(1, y)`, whose unit block has size `q τ`, then
the column `j` of height `h` of `U` at `τ` holds each row `s < q τ` with `s < h`. -/
lemma exists_row_eq_of_aeval_blockArray_ne_zero (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    {y : (Σ τ : Φ, m τ) × ℕ → ℤ} {U : ColumnFilling n κ}
    (h_ne : aeval (blockArray h_rank y) (fillingPoly ℤ U) ≠ 0) (τ : Φ)
    (h : Fin (rankAt n τ)) (j : Fin (κ τ h)) (s : Fin h) (hs : (s : ℕ) < q τ) :
    ∃ t : Fin h, ((U τ h j).1 t : ℕ) = s := by
  -- At `τ`, column `s` of `diag(1, y)` vanishes outside row `s`, so a minor without it is zero.
  by_contra! h_miss
  have h_zero (p : Fin (q τ + rankAt m τ)) (hp : (p : ℕ) ≠ s) :
      positionEntry h_rank (blockArray h_rank y) τ p s = 0 := by
    induction p using Fin.addCases with
    | left a => simpa [blockArray] using hp.symm
    | right i => simp [blockArray, hs.not_ge]
  have h_minor : aeval (blockArray h_rank y) (minor ℤ (Sigma.mk τ ∘ fillingRows U τ h j)) = 0 := by
    rw [minor, AlgHom.map_det]
    refine det_eq_zero_of_column_eq_zero s fun t ↦ ?_
    simpa [fillingRows, positionEntry] using
      h_zero (Fin.cast (h_rank τ).symm ((U τ h j).1 t)) (h_miss t)
  apply h_ne
  simp only [fillingPoly, tableauPoly, map_prod, Finset.prod_eq_zero_iff]
  exact ⟨τ, by simp, h, by simp, j, by simp, h_minor⟩

/-- A filling `U` of all rows `n τ` whose product of minors `fillingPoly` does not vanish at the
block array `diag(1, y)` is `leadingWedge h_rank T` for a filling `T` of the later rows `m τ`: in
each column of height `h` at `τ` it begins with the first `min h (q τ)` rows. -/
lemma mem_range_leadingWedge_of_aeval_blockArray_ne_zero
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) {y : (Σ τ : Φ, m τ) × ℕ → ℤ}
    {U : ColumnFilling n κ} (h_ne : aeval (blockArray h_rank y) (fillingPoly ℤ U) ≠ 0) :
    U ∈ Set.range (leadingWedge h_rank) :=
  mem_range_leadingWedge h_rank fun τ h j ↦ val_eq_of_forall_exists_val_eq (U τ h j)
    (exists_row_eq_of_aeval_blockArray_ne_zero h_rank h_ne τ h j)

variable (κ) in
/-- The matrix of the map on tensors that sends the basis tensor of a filling `T` of the later rows
to the basis tensor of `leadingWedge h_rank T`. -/
def leadingWedgeMatrix (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) :
    Matrix (ColumnFilling n κ) (ColumnFilling m (flatColumns q κ)) ℤ :=
  of fun (U : ColumnFilling n κ) (T : ColumnFilling m (flatColumns q κ)) ↦
    if leadingWedge h_rank T = U then 1 else 0

/-- For an integral tensor `x` indexed by the fillings of the later rows `m τ`, pairing its image
under `leadingWedgeMatrix` with the products of minors `fillingPoly` is the same as pairing `x` with
the products of minors of the fillings `leadingWedge h_rank T`, which have the first `q τ` rows on
top of the columns of `T`. -/
lemma sum_leadingWedgeMatrix_mulVec_smul [DecidableEq Φ]
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (x : ColumnFilling m (flatColumns q κ) → ℤ) :
    ∑ U : ColumnFilling n κ, (leadingWedgeMatrix κ h_rank *ᵥ x) U • fillingPoly ℤ U =
      ∑ T : ColumnFilling m (flatColumns q κ), x T • fillingPoly ℤ (leadingWedge h_rank T) := by
  simp only [mulVec, dotProduct, leadingWedgeMatrix, of_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [ite_smul]

variable [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (m τ)]

/-- Over the integers, the image under `fillingMatrix n κ` of the evaluation vector `weylEval n κ y`
at an integer array `y` (a vector indexed by `WeylIndexFamily n κ`) has as coordinates the products
of minors `fillingPoly` of the fillings, evaluated at `y`. -/
lemma fillingMatrix_mulVec_weylEval_int (y : (Σ τ : Φ, n τ) × ℕ → ℤ) :
    fillingMatrix n κ *ᵥ weylEval n κ y =
      fun T : ColumnFilling n κ ↦ aeval y (fillingPoly ℤ T) :=
  funext fun T ↦ by rw [← fillingMatrixOver_int, fillingMatrixOver_mulVec_weylEval, aeval_eq_eval]

/-- Here `fillingMatrix` embeds the Weyl module into tensors, with basis the fillings, and
`weylEval` is its vector of evaluations at an integer array. Putting the first `q τ` rows on top of
the fillings of the rows `m τ` (the map `leadingWedgeMatrix`) sends the tensor of the evaluation
vector at `y`, for the column counts `flatColumns q κ` of the diagram without its first `q τ` rows,
to the tensor of the evaluation vector at `diag(1, y)` for the column counts `κ`. -/
lemma leadingWedgeMatrix_mulVec_weylEval (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
    (y : (Σ τ : Φ, m τ) × ℕ → ℤ) :
    leadingWedgeMatrix κ h_rank *ᵥ
        fillingMatrix m (flatColumns q κ) *ᵥ weylEval m (flatColumns q κ) y =
      fillingMatrix n κ *ᵥ weylEval n κ (blockArray h_rank y) := by
  rw [fillingMatrix_mulVec_weylEval_int, fillingMatrix_mulVec_weylEval_int]
  funext U
  simp only [mulVec, dotProduct, leadingWedgeMatrix, of_apply, ite_mul, one_mul, zero_mul]
  -- In row `U` only the filling `T` with `leadingWedge h_rank T = U` counts, if there is one.
  by_cases hU : U ∈ Set.range (leadingWedge h_rank)
  · obtain ⟨T, rfl⟩ := hU
    simp [(leadingWedge_injective h_rank).eq_iff, aeval_fillingPoly_blockArray]
  · rw [show aeval (blockArray h_rank y) (fillingPoly ℤ U) = 0 from
      by_contra fun h_ne ↦ hU (mem_range_leadingWedge_of_aeval_blockArray_ne_zero h_rank h_ne)]
    exact Finset.sum_eq_zero fun T _ ↦ ite_eq_right fun h_eq ↦ hU ⟨T, h_eq⟩

/-- Let `fillingMatrix` be the embedding of the integral Weyl module into tensors. The map
`leadingWedgeMatrix`, which puts the first `q τ` rows on top of the fillings of the later rows
`m τ`, maps the Weyl module for the column counts `flatColumns q κ` (the diagram without its first
`q τ` rows) into that for `κ`: the image of the tensor of every `ζ` is the tensor of some `η`. -/
lemma exists_fillingMatrix_mulVec_eq_leadingWedgeMatrix_mulVec
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ)
      (ζ : WeylIndexFamily m (flatColumns q κ) → ℤ) :
    ∃ η : WeylIndexFamily n κ → ℤ, fillingMatrix n κ *ᵥ η =
      leadingWedgeMatrix κ h_rank *ᵥ fillingMatrix m (flatColumns q κ) *ᵥ ζ := by
  -- With `Q` a left inverse of `F = fillingMatrix n κ`, the map `F Q` fixes the range of `F`. The
  -- images of the evaluation vectors lie in this range, and linear maps that agree on evaluation
  -- vectors are equal.
  obtain ⟨Q, hQ⟩ := exists_fillingMatrix_leftInverse (n := n) (κ := κ)
  let W : Matrix (ColumnFilling n κ) (WeylIndexFamily m (flatColumns q κ)) ℤ :=
    leadingWedgeMatrix κ h_rank * fillingMatrix m (flatColumns q κ)
  have h_agree (y : (Σ τ : Φ, m τ) × ℕ → ℤ) :
      (fillingMatrix n κ * (Q * W)) *ᵥ weylEval m (flatColumns q κ) y =
        W *ᵥ weylEval m (flatColumns q κ) y := by
    simp [W, ← mulVec_mulVec, leadingWedgeMatrix_mulVec_weylEval, mulVec_mulVec _ Q, hQ]
  have h_fix : fillingMatrix n κ * (Q * W) = W := toLin'.injective
    (ext_weylEval (d := 0) (s := Set.univ) (fun y _ _ ↦ h_agree y) Set.infinite_univ)
  exact ⟨(Q * W) *ᵥ ζ, by rw [mulVec_mulVec, h_fix, mulVec_mulVec]⟩

/-- Let `T₀` be a filling of the later rows `m τ` for the column counts `flatColumns q κ`, that is,
for the diagram without its first `q τ` rows, and let `leadingWedge h_rank T₀` be the filling of all
rows `n τ` that begins each column of height `h` with the first `min h (q τ)` rows and goes on as
`T₀`. Then the product of minors `fillingPoly` of this filling, times the hook number of the smaller
diagram (`hookNumber`, the Fock pairing of its product of leading minors with itself), is the
polynomial `toPoly` of an integral coordinate vector of the Weyl module for `κ`. -/
theorem exists_toPoly_eq_hookNumber_smul_leadingWedge
    (h_rank : ∀ τ : Φ, q τ + rankAt m τ = rankAt n τ) (T₀ : ColumnFilling m (flatColumns q κ)) :
    ∃ η : WeylIndexFamily n κ → ℤ, toPoly n κ η =
      hookNumber (flatColumns q κ) (rankAt m) • fillingPoly ℤ (leadingWedge h_rank T₀) := by
  -- Take such a vector `ζ` for the smaller diagram, and let `η` be its image. At an array with
  -- invertible top blocks the claim is the identity for `ζ` at the Schur complement, times
  -- `leadingFactor`.
  obtain ⟨ζ, hζ⟩ : ∃ ζ : WeylIndexFamily m (flatColumns q κ) → ℤ, toPoly m (flatColumns q κ) ζ =
      hookNumber (flatColumns q κ) (rankAt m) • fillingPoly ℤ T₀ :=
    exists_toPoly_eq_hookNumber_smul (prod_tableauPoly_mem_nabla (T := fillingRows T₀))
  obtain ⟨η, hη⟩ := exists_fillingMatrix_mulVec_eq_leadingWedgeMatrix_mulVec h_rank ζ
  let x : ColumnFilling m (flatColumns q κ) → ℤ := fillingMatrix m (flatColumns q κ) *ᵥ ζ
  rw [toPoly_eq_sum_fillingPoly, fillingMatrixOver_int] at hζ
  refine ⟨η, ?_⟩
  rw [toPoly_eq_sum_fillingPoly, fillingMatrixOver_int, hη, sum_leadingWedgeMatrix_mulVec_smul]
  refine eq_of_aeval_eq_of_isUnit_topBlock h_rank fun (S : Type) _ y hy ↦ ?_
  let y' : (Σ τ : Φ, m τ) × ℕ → S := schurComplementArray h_rank y
  calc aeval y (∑ T, x T • fillingPoly ℤ (leadingWedge h_rank T))
    _ = leadingFactor h_rank y κ * aeval y' (∑ T, x T • fillingPoly ℤ T) := by
      simp [aeval_fillingPoly_leadingWedge h_rank y hy, Finset.mul_sum, mul_left_comm, y']
    _ = aeval y (hookNumber (flatColumns q κ) (rankAt m) •
          fillingPoly ℤ (leadingWedge h_rank T₀)) := by
      rw [hζ, map_zsmul, map_zsmul, aeval_fillingPoly_leadingWedge h_rank y hy, mul_smul_comm]

end New

end

end GrhPort4

-- Lib.GLn.Branching.NormBound
section GrhPort5

/-!
# Branching from GL(n+1) to GL(n) × GL(1): the branching vector and the norm bound

This file treats the branching from `GL(n + 1)` to `GL(n) × GL(1)` for the representations of
`∏ τ, GL (N τ)`. The rows `N τ` are the rows `n τ` together with one new row, given by `ι τ`. A
weight `κ` is given by the numbers `κ τ h` of columns of height `h` at the place `τ`. This file
defines the branching vector and writes products of kernels as the minors of one filling. It
proves the norm bound for an equivariant matrix through the transposed contraction
`New.GL.extendedTensor`.

## Main definitions and results

* `New.GL.branchVector`: the product of the leading minors to the powers `γ`, with the new row
  first, so that every column of positive height contains it, and to the powers `κ`, with the new
  row last, so that no column contains it.
* `New.GL.weylNormSq_mulVec_le_of_equivariant`: the norm bound for an equivariant matrix whose
  transpose sends the extremal vector to a multiple of the branching vector.

Notions from other files:
* `New.MatrixPoly`: Polynomials over `R` in an array of variables `X (a, i)`, with rows `a : m` and
  columns `i : ℕ`.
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

## Relation to the literature

Known; see `Lib.GLn.Branching.IntegralMap` for sources.
-/

noncomputable section

/-!
## The branching vector and integrality of products of minors

A weight `κ` is given by the numbers `κ τ h` of columns of height `h` at the place `τ`.
`New.weylKernel n κ (permArray e)` is the product over `h < rankAt n τ` of the minors on the first
`h` rows in the order `e` and the first `h` columns, to the powers `κ τ h`; `New.rowSubst z f` is
`y ↦ f (z y)`; `New.toPoly n κ` sends a coordinate vector `ξ` to `∑ i, (G ξ) i • b i`, with `G` the
Gram matrix and `b` the basis of minor products.
-/

section BranchingVector

open Finset Matrix

namespace New.GL

variable {Φ : Type} (R : Type) [CommRing R] [Fintype Φ] {n N : Φ → Type}
  [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (N τ)]
  (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ N τ) {κ₀ γ κ' : Φ → ℕ → ℕ}

open scoped Classical in
/-- The numbering of the rows `N τ` by `0, …, rankAt N τ - 1` that gives the added row the number
`i τ` and keeps the rows of `n τ` in their fixed order. -/
def newRowOrder (i : ∀ τ : Φ, Fin (rankAt n τ + 1)) (τ : Φ) : N τ ≃ Fin (rankAt N τ) :=
  -- Insert the new row at position `i τ` into the fixed numbering `rowEquivFin n τ`, then invert.
  finCongr (rankAt_eq_succ ι τ)
    |>.trans (finSuccEquiv' (i τ))
    |>.trans (rowEquivFin n τ).symm.optionCongr
    |>.trans (Equiv.optionEquivSumPUnit (n τ))
    |>.trans (ι τ)
    |>.symm

/-- The product over `τ` and `h < rankAt N τ` of the leading `h × h` minors to the power `γ τ h`
with the added row first, and to the power `κ τ h` with it last. -/
def branchVector (γ κ : Φ → ℕ → ℕ) : MatrixPoly ((τ : Φ) × N τ) R :=
  weylKernel N γ (permArray fun (τ : Φ) (i : N τ) ↦ (newRowOrder ι 0 τ i : ℕ)) *
    weylKernel (R := R) N κ (permArray fun (τ : Φ) (i : N τ) ↦ (newRowOrder ι ⊤ τ i : ℕ))

/-- Multiplying the new row by `s τ` (substituting the matrix `blockScalar ι 1 s`, that is
`diag(1, s τ)` at each `τ`) multiplies `branchVector R ι γ κ'` by the product over `τ` of `s τ` to
the power `diagramWeight (rankAt N) γ (τ, 0)`, the number of columns of `γ` of height
`1, …, rankAt n τ`. -/
lemma rowSubst_branchVector (s : Φ → R) :
    rowSubst (blockScalar ι 1 s) (branchVector R ι γ κ') =
      (∏ τ : Φ, s τ ^ diagramWeight (rankAt N) γ (τ, 0)) • branchVector R ι γ κ' := by
  classical
  -- `blockScalar ι 1 s` is diagonal, so it multiplies each kernel by a power of `s`. The new row is
  -- first in the order for `γ`, so it lies in all columns of positive height; it is last in the
  -- order for `κ'`, so it lies in none.
  have h_triangular (e : ∀ τ : Φ, N τ ≃ Fin (rankAt N τ)) (τ : Φ) :
      (blockScalar (R := R) ι 1 s τ)ᵀ.BlockTriangular (e τ) := by
    have h_diagonal : blockScalar (R := R) ι 1 s τ =
        diagonal (Sum.elim (fun _ : n τ ↦ (1 : R)) (fun _ : Unit ↦ s τ) ∘ (ι τ).symm) := by
      rw [blockScalar, Pi.one_apply, ← diagonal_one, fromBlocks_diagonal, reindex_apply,
        submatrix_diagonal_equiv]
    rw [h_diagonal, diagonal_transpose]
    exact blockTriangular_diagonal _
  rw [branchVector, map_mul, rowSubst_weylKernel_permArray _ _ (h_triangular _),
    rowSubst_weylKernel_permArray _ _ (h_triangular _)]
  simp [newRowOrder, blockScalar, rankAt_eq_succ ι, reindex_equiv (ι _), diagramWeight_apply,
    Nat.Ioo_eq_range']

/-! ### The product of the two kernels as the minors of one filling -/

variable {R} {κ : Φ → ℕ → ℕ}

/-- For numberings `e τ` of the rows, the kernel at the array `permArray e` is the product over `τ`
and `h` of the minor on the first `h` rows in the order `e τ`, to the power `κ τ h`. -/
lemma weylKernel_permArray_eq_prod_minor (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) :
    weylKernel n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) =
      ∏ τ : Φ, ∏ h : Fin (rankAt n τ),
        minor R (Sigma.mk τ ∘ (e τ).symm ∘ Fin.castLE h.is_le') ^ κ τ h := by
  classical
  have h_entry (τ : Φ) (h : Fin (rankAt n τ)) (s t : Fin h) :
      ∑ a : n τ, permArray (R := R) (fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) (⟨τ, a⟩, s) •
          MvPolynomial.X (R := R) ((⟨τ, a⟩ : Σ τ : Φ, n τ), (t : ℕ)) =
        MvPolynomial.X (⟨τ, (e τ).symm (Fin.castLE h.is_le' s)⟩, (t : ℕ)) := by
    have h_iff (a : n τ) : (e τ a : ℕ) = s ↔ a = (e τ).symm (Fin.castLE h.is_le' s) := by
      simp [Equiv.eq_symm_apply, Fin.ext_iff]
    simp [permArray, h_iff, ite_smul]
  simp only [weylKernel, rowSubst_highestPoly, prod_range, h_entry, minor, Function.comp_apply]

omit [Fintype Φ] in
/-- Substituting the permutation matrices of `σ` carries the minor on given rows to the minor on
their images under `σ τ`. -/
lemma rowSubst_permMatrix_minor (σ : ∀ τ : Φ, Equiv.Perm (n τ)) {τ : Φ} {h : ℕ}
    (rows : Fin h → n τ) :
    rowSubst (fun τ : Φ ↦ (σ τ).permMatrix R) (minor R (Sigma.mk τ ∘ rows)) =
      minor R (Sigma.mk τ ∘ σ τ ∘ rows) := by
  rw [minor, minor, AlgHom.map_det]
  refine congrArg det (Matrix.ext fun s t ↦ ?_)
  simp [rowSubst, PEquiv.toMatrix_apply, ite_smul]

/-- The cyclic permutation of `Fin N` that moves `p` to the front and each position below `p` to the
next one; it is the identity if `N ≤ p`. -/
def frontPermutation (N p : ℕ) : Equiv.Perm (Fin N) :=
  if hp : p < N then Fin.cycleRange ⟨p, hp⟩ else 1

/-- For `p < N` the permutation sends a position below `p` to the next one and `p` to `0`, and it
fixes the later positions. -/
lemma frontPermutation_val {N p : ℕ} (hp : p < N) (i : Fin N) :
    (frontPermutation N p i : ℕ) =
      if (i : ℕ) < p then (i : ℕ) + 1 else if (i : ℕ) = p then 0 else (i : ℕ) := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
  rw [frontPermutation, dite_eq_left hp]
  split_ifs with h_lt h_eq
  · exact Fin.coe_cycleRange_of_lt h_lt
  · rw [Fin.cycleRange_of_eq (show i = ⟨p, hp⟩ from Fin.ext h_eq), Fin.val_zero]
  · rw [Fin.cycleRange_of_gt (show ⟨p, hp⟩ < i by grind)]

/-- The rotation of `Fin N` sends each position other than the last to the next one. -/
lemma finRotate_val {N : ℕ} (i : Fin N) (hi : (i : ℕ) + 1 < N) :
    (finRotate N i : ℕ) = i + 1 := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
  exact coe_finRotate_of_ne_last fun h_last ↦ by simp [h_last] at hi

variable (n) in
/-- The renaming of the rows `n τ` that moves the row at position `p τ` to the front and each
earlier row to the next position. -/
def frontRenaming (p : Φ → ℕ) (τ : Φ) : Equiv.Perm (n τ) :=
  (rowEquivFin n τ).symm.permCongr (frontPermutation (rankAt n τ) (p τ))

/-- The rows of column `j` among the columns of height `h`, when the first `k` of these columns hold
the rows at the positions `0, …, h - 1` and the others those at the positions `1, …, h`. -/
def extremalRows {τ : Φ} (k : ℕ) (h : Fin (rankAt n τ)) (j : ℕ) : Fin h → n τ :=
  if j < k then (rowEquivFin n τ).symm ∘ Fin.castLE h.is_le'
  else (rowEquivFin n τ).symm ∘ finRotate (rankAt n τ) ∘ Fin.castLE h.is_le'

/-- Let `κ₀ τ h = κ' τ h + γ τ h` for `0 < h < rankAt n τ`. The product of the kernel of `γ` at the
row order shifted by one and the kernel of `κ'` at the row order `rowEquivFin` is the product, over
the columns of `κ₀`, of the minors on the rows `extremalRows (κ' τ h) h j`. -/
lemma weylKernel_mul_weylKernel_eq_prod_minor
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = (κ' + γ) τ h) :
    weylKernel n γ (permArray fun (τ : Φ) (a : n τ) ↦
          ((finRotate (rankAt n τ)).symm (rowEquivFin n τ a) : ℕ)) *
        weylKernel n κ' (permArray fun (τ : Φ) (a : n τ) ↦ (rowEquivFin n τ a : ℕ)) =
      ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ₀ τ h),
        minor R (Sigma.mk τ ∘ extremalRows (κ' τ h) h j) := by
  -- Both sides are products over `τ` and `h`. For a height `h > 0` the first `κ' τ h` columns
  -- give the minor in the order `rowEquivFin`, and the other `γ τ h` the minor in the shifted
  -- order.
  have h_shift : weylKernel n γ (permArray fun (τ : Φ) (a : n τ) ↦
        ((finRotate (rankAt n τ)).symm (rowEquivFin n τ a) : ℕ)) =
      ∏ τ : Φ, ∏ h : Fin (rankAt n τ), minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘
        finRotate (rankAt n τ) ∘ Fin.castLE h.is_le') ^ γ τ h :=
    weylKernel_permArray_eq_prod_minor fun τ ↦ (rowEquivFin n τ).trans (finRotate _).symm
  simp only [weylKernel_permArray_eq_prod_minor (rowEquivFin n), h_shift, ← prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun h _ ↦ ?_
  obtain h_zero | h_pos : (h : ℕ) = 0 ∨ 0 < (h : ℕ) := Nat.eq_zero_or_pos h
  · have h_empty : IsEmpty (Fin h) := ⟨fun s ↦ s.pos.ne' h_zero⟩
    simp [minor]
  have h_split : κ₀ τ h = κ' τ h + γ τ h := hκ₀ τ h (mem_Ioo.mpr ⟨h_pos, h.isLt⟩)
  rw [h_split, Fin.prod_univ_add, mul_comm]
  simp [extremalRows]

/-- A filling of the diagram of `κ₀` without its first `p τ` rows, with entries in the last
`rankAt n τ - p τ` rows, numbered from `0`. Among the columns of height `k`, the first
`κ' τ (p τ + k)` hold the rows `0, …, k - 1` and the others the rows `1, …, k`. -/
def extremalFilling (p : Φ → ℕ) (κ₀ κ' : Φ → ℕ → ℕ) :
    ColumnFilling (fun τ : Φ ↦ Fin (rankAt n τ - p τ)) (flatColumns p κ₀) :=
  fun (τ : Φ) (k : Fin (rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ)) (j : Fin (κ₀ τ (p τ + k))) ↦
    if (j : ℕ) < κ' τ (p τ + k) then ⟨Fin.castLE k.is_le', Fin.strictMono_castLE _⟩
    else ⟨fun s : Fin k ↦ ⟨s + 1, by omega⟩, fun _ _ hst ↦ Nat.add_lt_add_right hst 1⟩

omit [Fintype Φ] [∀ τ, DecidableEq (n τ)] in
/-- Put the first `p τ` rows on top of `extremalFilling p κ₀ κ'`. In column `j` of height `h` the
entry of index `s` is then the position `s` if `s < p τ` or `j < κ' τ h`, and `s + 1` otherwise. -/
lemma leadingWedge_extremalFilling {p : Φ → ℕ}
    (h_rank : ∀ τ : Φ, p τ + rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ = rankAt n τ) (τ : Φ)
    (h : Fin (rankAt n τ)) (j : Fin (κ₀ τ h)) (s : Fin h) :
    ((leadingWedge h_rank (extremalFilling p κ₀ κ') τ h j).val s : ℕ) =
      if (s : ℕ) < p τ ∨ (j : ℕ) < κ' τ h then (s : ℕ) else (s : ℕ) + 1 := by
  obtain ⟨h, rfl⟩ : ∃ i : Fin (p τ + rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ),
      Fin.cast (h_rank τ) i = h := ⟨Fin.cast (h_rank τ).symm h, rfl⟩
  induction h using Fin.addCases with
  | left h =>
    rw [ite_eq_left (Or.inl (s.isLt.trans h.isLt))]
    exact leadingWedge_castAdd h_rank _ τ h j s
  | right k =>
    rw [leadingWedge_natAdd h_rank (extremalFilling p κ₀ κ') τ k j]
    induction s using Fin.addCases with
    | left a => simp [Fin.append_left]
    | right a =>
      by_cases hj : (j : ℕ) < κ' τ (p τ + k) <;>
        simp [Fin.append_right, extremalFilling, hj, add_assoc]

omit [Fintype Φ] [∀ τ, DecidableEq (n τ)] in
/-- Let a column of height `h` hold the positions `f s = s` if `s < p τ` or `j < k`, and
`f s = s + 1` otherwise, where `j < k` does not occur for `0 < h ≤ p τ`. After the row at position
`p τ` is moved to the front, its minor is that on `extremalRows k h j` up to sign. -/
lemma exists_minor_extremalRows_eq_smul {τ : Φ} {p : Φ → ℕ} {h : Fin (rankAt n τ)}
    (hp : p τ < rankAt n τ) {j k : ℕ} {f : Fin h → Fin (rankAt n τ)}
    (hf : ∀ s : Fin h, (f s : ℕ) = if (s : ℕ) < p τ ∨ j < k then (s : ℕ) else (s : ℕ) + 1)
    (h_low : 0 < (h : ℕ) → (h : ℕ) ≤ p τ → k ≤ j) :
    ∃ ε : ℤˣ, minor ℤ (Sigma.mk τ ∘ extremalRows k h j) =
      (ε : ℤ) • minor ℤ (Sigma.mk τ ∘ frontRenaming n p τ ∘ (rowEquivFin n τ).symm ∘ f) := by
  obtain h_zero | h_pos : (h : ℕ) = 0 ∨ 0 < (h : ℕ) := Nat.eq_zero_or_pos h
  · have h_empty : IsEmpty (Fin h) := ⟨fun s ↦ s.pos.ne' h_zero⟩
    exact ⟨1, by simp [minor]⟩
  by_cases hj : j < k
  · -- As `p τ < h`, the renaming permutes the first `h` rows among themselves.
    have hp_lt : p τ < h := lt_of_not_ge fun h_le ↦ (h_low h_pos h_le).not_gt hj
    let ρ : Equiv.Perm (Fin h) := (frontPermutation h (p τ)).symm
    have h_rows : extremalRows k h j = (frontRenaming n p τ ∘ (rowEquivFin n τ).symm ∘ f) ∘ ρ := by
      funext s
      obtain ⟨t, rfl⟩ := (frontPermutation h (p τ)).surjective s
      simp [extremalRows, frontRenaming, ρ, Fin.ext_iff, hj, hf, frontPermutation_val hp_lt,
        frontPermutation_val hp]
    refine ⟨Equiv.Perm.sign ρ, ?_⟩
    rw [h_rows, minor, minor, zsmul_eq_mul]
    exact det_permute ρ (of fun s t : Fin h ↦ MvPolynomial.X (R := ℤ)
      ((⟨τ, frontRenaming n p τ ((rowEquivFin n τ).symm (f s))⟩ : Σ σ : Φ, n σ), (t : ℕ)))
  · -- The renaming sends the positions of the column, which omit `p τ`, to `1, …, h` in this order.
    have h_rows : extremalRows k h j = frontRenaming n p τ ∘ (rowEquivFin n τ).symm ∘ f := by
      funext s
      have h_rotate : (finRotate (rankAt n τ) (Fin.castLE h.is_le' s) : ℕ) = s + 1 :=
        finRotate_val _ (show (s : ℕ) + 1 < rankAt n τ by omega)
      have h_front : (frontPermutation (rankAt n τ) (p τ) (f s) : ℕ) = s + 1 := by
        grind [frontPermutation_val]
      simpa [extremalRows, frontRenaming, Fin.ext_iff, hj] using h_rotate.trans h_front.symm
    exact ⟨1, by simp [h_rows]⟩

/-- Let `p τ` be below the number of rows `rankAt n τ` whenever there are rows, and let `h_rank`
say that the first `p τ` rows and the remaining `rankAt n τ - p τ` make up all the rows. Let `κ'`
have no column of height `h` with `0 < h ≤ p τ`, and let `κ₀ τ h = κ' τ h + γ τ h` for
`0 < h < rankAt n τ`. Put the first `p τ` rows on top of `extremalFilling p κ₀ κ'` and move the row
at position `p τ` to the front. Up to sign, the product of minors becomes the product of the kernel
of `γ` at the row order shifted by one and the kernel of `κ'` at the row order `rowEquivFin`. -/
lemma exists_smul_rowSubst_extremalFilling {p : Φ → ℕ}
    (h_rank : ∀ τ : Φ, p τ + rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ = rankAt n τ)
    (hp : ∀ τ : Φ, 0 < rankAt n τ → p τ < rankAt n τ)
    (h_low : ∀ (τ : Φ) (h : ℕ), 0 < h → h ≤ p τ → κ' τ h = 0)
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = (κ' + γ) τ h) :
    ∃ ε : ℤˣ, (ε : ℤ) • rowSubst (fun τ : Φ ↦ (frontRenaming n p τ).permMatrix ℤ)
        (fillingPoly ℤ (leadingWedge h_rank (extremalFilling p κ₀ κ'))) =
      weylKernel n γ (permArray fun (τ : Φ) (a : n τ) ↦
          ((finRotate (rankAt n τ)).symm (rowEquivFin n τ a) : ℕ)) *
        weylKernel n κ' (permArray fun (τ : Φ) (a : n τ) ↦ (rowEquivFin n τ a : ℕ)) := by
  set T : ColumnFilling n κ₀ := leadingWedge h_rank (extremalFilling p κ₀ κ')
  have h_column : ∀ (τ : Φ) (h : Fin (rankAt n τ)) (j : Fin (κ₀ τ h)), ∃ ε : ℤˣ,
      minor ℤ (Sigma.mk τ ∘ extremalRows (κ' τ h) h j) =
        (ε : ℤ) • minor ℤ (Sigma.mk τ ∘ frontRenaming n p τ ∘ fillingRows T τ h j) :=
    fun τ h j ↦ exists_minor_extremalRows_eq_smul (hp τ h.pos)
      (leadingWedge_extremalFilling h_rank τ h j) fun h_pos h_le ↦ by simp [h_low τ h h_pos h_le]
  choose ε hε using h_column
  have h_subst : rowSubst (fun τ : Φ ↦ (frontRenaming n p τ).permMatrix ℤ) (fillingPoly ℤ T) =
      ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ₀ τ h),
        minor ℤ (Sigma.mk τ ∘ frontRenaming n p τ ∘ fillingRows T τ h j) := by
    simp only [fillingPoly, tableauPoly, map_prod, rowSubst_permMatrix_minor]
  refine ⟨∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ₀ τ h), ε τ h j, ?_⟩
  rw [weylKernel_mul_weylKernel_eq_prod_minor hκ₀, h_subst]
  simp only [hε, zsmul_eq_mul, Units.coe_prod, Int.cast_prod, Finset.prod_mul_distrib]

/-- Let `κ'` have no column of height below `q`, and let `κ₀ τ h = κ' τ h + γ τ h` for
`0 < h < rankAt n τ`. Here `weylKernel n κ y` is the polynomial `f(yᵀx)` in `x`, with `f` the
product of leading minors for `κ`, and `toPoly n κ₀ η` is `Σ_i (Gη)_i b_i` for a Weyl vector `η`
(Gram matrix `G`, basis minor products `b_i`). Then some integer `c` with `0 < c` (a hook number)
satisfies two claims. (a) `c ≤ (L ^ L) ^ 3` for every bound `L` of the number of boxes of `κ₀` in
the columns of height `h` with `q ≤ h < rankAt n τ`. (b) `c` times `weylKernel n γ` at the
permutation array of `rowEquivFin` shifted cyclically by one, times `weylKernel n κ'` at that of
`rowEquivFin`, equals `toPoly n κ₀ η` for some `η : WeylIndexFamily n κ₀ → ℤ`. -/
lemma exists_smul_weylKernel_mul_eq_toPoly [DecidableEq Φ] {q : ℕ}
    (hq : ∀ τ : Φ, ∀ i < q, κ' τ i = 0)
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = (κ' + γ) τ h) :
    ∃ c : ℤ, 0 < c ∧
      (∀ L : ℕ, ∑ τ : Φ, ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h ≤ L → c ≤ (L ^ L) ^ 3) ∧
      ∃ η : WeylIndexFamily n κ₀ → ℤ,
        c • (weylKernel n γ (permArray fun (τ : Φ) (a : n τ) ↦
              ((finRotate (rankAt n τ)).symm (rowEquivFin n τ a) : ℕ)) *
            weylKernel n κ' (permArray fun (τ : Φ) (a : n τ) ↦ (rowEquivFin n τ a : ℕ)) :
              MatrixPoly (Σ τ : Φ, n τ) ℤ) =
          toPoly n κ₀ η := by
  -- Let `p` be `q - 1`, capped at the last position. Every column of height above `p` contains the
  -- rows at the positions `1, …, p`, and a column of height `h ≤ p` holds those at `1, …, h`. Up to
  -- a renaming of the rows and a sign, the product is thus that of a filling with `p` leading rows,
  -- and the hook number `c` of the diagram without its first `p` rows makes `c` times that product
  -- the image of an integral vector.
  let p : Φ → ℕ := fun τ ↦ min (q - 1) (rankAt n τ - 1)
  have h_rank (τ : Φ) : p τ + rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ = rankAt n τ := by
    simp [rankAt, p]
  have hp (τ : Φ) (h_pos : 0 < rankAt n τ) : p τ < rankAt n τ := by grind
  have h_low (τ : Φ) (h : ℕ) (h_pos : 0 < h) (h_le : h ≤ p τ) : κ' τ h = 0 := hq τ h (by grind)
  let c : ℤ := hookNumber (flatColumns p κ₀) (rankAt fun τ : Φ ↦ Fin (rankAt n τ - p τ))
  obtain ⟨η, hη⟩ : ∃ η : WeylIndexFamily n κ₀ → ℤ,
      toPoly n κ₀ η = c • fillingPoly ℤ (leadingWedge h_rank (extremalFilling p κ₀ κ')) :=
    exists_toPoly_eq_hookNumber_smul_leadingWedge h_rank _
  obtain ⟨ε, hε⟩ := exists_smul_rowSubst_extremalFilling h_rank hp h_low hκ₀
  -- The Schur matrix of the transposed permutation matrices acts as the renaming of the rows.
  let P (τ : Φ) : Matrix (n τ) (n τ) ℤ := (frontRenaming n p τ).permMatrix ℤ
  have h_rename :
      toPoly n κ₀ (schur κ₀ (fun τ : Φ ↦ (P τ)ᵀ) *ᵥ η) = rowSubst P (toPoly n κ₀ η) := by
    simp [toPoly_schur FitsRanks.refl, detPow]
  refine ⟨c, hookNumber_pos, fun L hL ↦ ?_, (ε : ℤ) • schur κ₀ (fun τ : Φ ↦ (P τ)ᵀ) *ᵥ η, ?_⟩
  · -- A column of height `h ≥ p τ` leaves `h - p τ` boxes below the first `p τ` rows, which is
    -- `0` if `h < q`.
    have h_boxes (τ : Φ) :
        ∑ h ∈ range (rankAt (fun σ : Φ ↦ Fin (rankAt n σ - p σ)) τ), h * flatColumns p κ₀ τ h ≤
          ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h :=
      calc
        _ = ∑ h ∈ Ico (p τ) (rankAt n τ), (h - p τ) * κ₀ τ h := by
          simp [sum_Ico_eq_sum_range, flatColumns, rankAt]
        _ ≤ ∑ h ∈ Ico q (rankAt n τ), (h - p τ) * κ₀ τ h := by
          refine sum_le_sum_of_ne_zero fun h h_mem h_ne ↦ ?_
          have h_above : h - p τ ≠ 0 := left_ne_zero_of_mul h_ne
          grind
        _ ≤ ∑ h ∈ Ico q (rankAt n τ), h * κ₀ τ h := by
          gcongr
          exact Nat.sub_le _ _
    exact hookNumber_le ((sum_le_sum fun τ _ ↦ h_boxes τ).trans hL)
  · rw [map_smul, h_rename, hη, map_smul, smul_comm (ε : ℤ) c, hε]

end New.GL

end BranchingVector

/-!
## The norm of a branching map

The matrix of a branching map is a multiple of the contraction of tensors followed by the orthogonal
projection to the Weyl module. The contraction takes the coefficient of the new basis vector in the
shortened columns and deletes the terms that contain it in the others. It is used here through its
transpose `New.GL.extendedTensor`, which is isometric on the evaluation vectors after division by
a power of the determinant. The norm bound follows because an orthogonal projection does not
increase norms.
-/

section Contraction

open MvPolynomial Finset Matrix ComplexOrder

namespace New.GL

variable {Φ : Type} [Fintype Φ] {n N : Φ → Type} [∀ τ : Φ, Fintype (n τ)]
  [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (N τ)] [∀ τ : Φ, DecidableEq (N τ)]
  (ι : ∀ τ : Φ, n τ ⊕ Unit ≃ N τ) {κ₀ γ κ' : Φ → ℕ → ℕ} {R : Type} [CommRing R]

/-- The minor of `z` on the first `h` rows and the first `h` columns in the numbering `e`. -/
def leadingMinorAlong {m : Type} {k : ℕ} (e : m ≃ Fin k) (z : Matrix m m R) {h : ℕ}
    (h_le : h ≤ k) : R :=
  (z.submatrix (e.symm ∘ Fin.castLE h_le) (e.symm ∘ Fin.castLE h_le)).det

/-- The tableau of `branchVector` at `τ`. Of the columns of height `h`, the first `γ τ h` hold the
first `h` rows in the numbering with the new row first, and the other `κ' τ h` hold the first `h`
rows in the numbering with the new row last. -/
def branchRows (γ κ' : Φ → ℕ → ℕ) (τ : Φ) : Tableau (N τ) (rankAt N τ) ((γ + κ') τ) :=
  fun h : Fin (rankAt N τ) ↦ Fin.addCases
    (fun _ : Fin (γ τ h) ↦ (newRowOrder ι 0 τ).symm ∘ Fin.castLE h.is_le')
    (fun _ : Fin (κ' τ h) ↦ (newRowOrder ι ⊤ τ).symm ∘ Fin.castLE h.is_le')

omit [∀ τ : Φ, DecidableEq (n τ)] in
/-- The branching vector is the product of the minors on the columns of `branchRows`. -/
lemma branchVector_eq_prod_tableauPoly :
    branchVector R ι γ κ' = ∏ τ : Φ, tableauPoly R (Sigma.mk τ) (branchRows ι γ κ' τ) := by
  simp [branchVector, weylKernel_permArray_eq_prod_minor, branchRows, tableauPoly,
    Fin.prod_univ_add, Finset.prod_mul_distrib]

/-- The transpose of the contraction, applied to the tensor whose factor in a column of height `h`
is the exterior product of the first `h` rows of `a`. The transpose puts the new basis vector in
front of the shortened columns and leaves the others unchanged, so the coordinate at a filling `T`
is the product over the columns of the minor of `diag(a, 1)` with rows from `branchRows` and
columns from `T`. -/
def extendedTensor (γ κ' : Φ → ℕ → ℕ) (a : ∀ τ : Φ, Matrix (n τ) (n τ) R)
    (T : ColumnFilling N (γ + κ')) : R :=
  ∏ τ : Φ, ∏ h : Fin (rankAt N τ), ∏ j : Fin ((γ + κ') τ h),
    ((blockScalar ι a 1 τ).submatrix (branchRows ι γ κ' τ h j) (fillingRows T τ h j)).det

section

omit [Fintype Φ]

omit [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (N τ)] in
/-- In the numbering `newRowOrder ι i τ` that gives the new row the number `i τ`, the old row with
number `s` has the number `s` if `s < i τ` and `s + 1` otherwise. -/
lemma newRowOrder_symm_of_val_eq_succAbove {i : ∀ τ : Φ, Fin (rankAt n τ + 1)} {τ : Φ}
    (s : Fin (rankAt n τ)) {t : Fin (rankAt N τ)} (h_val : (t : ℕ) = (i τ).succAbove s) :
    (newRowOrder ι i τ).symm t = ι τ (.inl ((rowEquivFin n τ).symm s)) := by
  obtain rfl : t = Fin.cast (rankAt_eq_succ ι τ).symm ((i τ).succAbove s) := Fin.ext h_val
  simp [newRowOrder, ← Equiv.optionCongr_symm]

omit [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (N τ)] in
/-- With the new row first, the leading minor of size `h + 1` of `diag(p, 1)` is the leading minor
of size `h` of `p`. -/
lemma leadingMinorAlong_newRowOrder_zero (p : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) {h : ℕ}
    (h_old : h ≤ rankAt n τ) (h_new : h + 1 ≤ rankAt N τ) :
    leadingMinorAlong (newRowOrder ι 0 τ) (blockScalar ι p 1 τ) h_new =
      leadingMinorAlong (rowEquivFin n τ) (p τ) h_old := by
  have h_rows : (newRowOrder ι 0 τ).symm ∘ Fin.castLE h_new =
      ι τ ∘ Fin.cons (.inr ()) fun s : Fin h ↦ .inl ((rowEquivFin n τ).symm (s.castLE h_old)) := by
    funext s
    cases s using Fin.cases with
    | zero => rfl
    | succ s => exact newRowOrder_symm_of_val_eq_succAbove ι (Fin.castLE h_old s) rfl
  rw [leadingMinorAlong, h_rows, det_succ_row_zero]
  simp [Fin.sum_univ_succ, blockScalar, leadingMinorAlong, submatrix]

omit [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (N τ)] in
/-- With the new row last, the leading minors of `diag(p, 1)` of size at most `rankAt n τ` are
those of `p`. -/
lemma leadingMinorAlong_newRowOrder_top (p : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) {h : ℕ}
    (h_old : h ≤ rankAt n τ) (h_new : h ≤ rankAt N τ) :
    leadingMinorAlong (newRowOrder ι ⊤ τ) (blockScalar ι p 1 τ) h_new =
      leadingMinorAlong (rowEquivFin n τ) (p τ) h_old := by
  have h_rows : (newRowOrder ι ⊤ τ).symm ∘ Fin.castLE h_new =
      fun s : Fin h ↦ ι τ (.inl ((rowEquivFin n τ).symm (Fin.castLE h_old s))) :=
    funext fun s ↦ newRowOrder_symm_of_val_eq_succAbove ι _ (by simp [Fin.top_eq_last])
  rw [leadingMinorAlong, h_rows]
  simp [blockScalar, leadingMinorAlong, submatrix]

omit [∀ τ : Φ, DecidableEq (N τ)] in
/-- Let `κ₀ τ h = κ' τ h + γ τ (h + 1)` for `0 < h < rankAt n τ`, and let `p τ` be square matrices
over a commutative ring `R`. In the tableau `branchRows ι γ κ' τ`, of the columns of height `h`, the
first `γ τ h` hold the first `h` rows with the new row first, and the other `κ' τ h` hold the first
`h` rows with the new row last. The product over all these columns of the principal minor of
`diag(p τ, 1)` (`blockScalar ι p 1 τ`) on the column's rows equals `det (p τ) ^ κ' τ (rankAt n τ)`
times the product over `h < rankAt n τ` of the `h`-th leading minor of `p τ` along `rowEquivFin`
raised to the power `κ₀ τ h`. -/
lemma prod_det_blockScalar_branchRows
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1))
    (p : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) :
    ∏ h : Fin (rankAt N τ), ∏ j : Fin ((γ + κ') τ h),
        ((blockScalar ι p 1 τ).submatrix (branchRows ι γ κ' τ h j) (branchRows ι γ κ' τ h j)).det =
      (p τ).det ^ κ' τ (rankAt n τ) *
        ∏ h : Fin (rankAt n τ), leadingMinorAlong (rowEquivFin n τ) (p τ) h.is_le' ^ κ₀ τ h := by
  set k : ℕ := rankAt n τ
  let A (h : Fin (k + 1)) : R := leadingMinorAlong (rowEquivFin n τ) (p τ) h.is_le
  let e : Fin (k + 1) ≃ Fin (rankAt N τ) := finCongr (rankAt_eq_succ ι τ).symm
  set Z : Matrix (N τ) (N τ) R := blockScalar ι p 1 τ
  have h_columns (h : Fin (rankAt N τ)) :
      ∏ j : Fin ((γ + κ') τ h),
          (Z.submatrix (branchRows ι γ κ' τ h j) (branchRows ι γ κ' τ h j)).det =
        leadingMinorAlong (newRowOrder ι 0 τ) Z h.is_le' ^ γ τ h *
          leadingMinorAlong (newRowOrder ι ⊤ τ) Z h.is_le' ^ κ' τ h := by
    refine (Fin.prod_univ_add _).trans ?_
    simp [branchRows, leadingMinorAlong]
  have h_first (h : Fin k) :
      leadingMinorAlong (newRowOrder ι 0 τ) Z (e h.succ).is_le' = A h.castSucc :=
    leadingMinorAlong_newRowOrder_zero ι p τ _ _
  have h_last (h : Fin (k + 1)) : leadingMinorAlong (newRowOrder ι ⊤ τ) Z (e h).is_le' = A h :=
    leadingMinorAlong_newRowOrder_top ι p τ _ _
  have h_empty : A 0 = 1 := det_fin_zero
  have h_full : A (Fin.last k) = (p τ).det := det_submatrix_equiv_self (rowEquivFin n τ).symm (p τ)
  calc
    _ = (∏ h : Fin (k + 1), leadingMinorAlong (newRowOrder ι 0 τ) Z (e h).is_le' ^ γ τ h) *
          ∏ h : Fin (k + 1), A h ^ κ' τ h := by
      rw [← e.prod_comp, ← Finset.prod_mul_distrib]
      simp only [h_columns, h_last]
      simp [e]
    _ = (∏ h : Fin k, A h.castSucc ^ γ τ (h + 1)) *
          ((∏ h : Fin k, A h.castSucc ^ κ' τ h) * (p τ).det ^ κ' τ k) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (fun h : Fin (k + 1) ↦ A h ^ κ' τ h), h_full]
      simp only [h_first]
      simp [e, leadingMinorAlong]
    _ = (p τ).det ^ κ' τ k * ∏ h : Fin k, A h.castSucc ^ κ₀ τ h := by
      rw [← mul_assoc, mul_comm, ← Finset.prod_mul_distrib]
      refine congrArg _ (Finset.prod_congr rfl fun h _ ↦ ?_)
      obtain h_zero | h_pos := Nat.eq_zero_or_pos (h : ℕ)
      · simp [show h.castSucc = 0 from Fin.ext h_zero, h_empty]
      · rw [hκ₀ τ h (mem_Ioo.2 ⟨h_pos, h.isLt⟩), pow_add, mul_comm]

end

variable [DecidableEq Φ]

omit [∀ τ : Φ, DecidableEq (N τ)] in
/-- The extended tensors of `a` and `b` pair to the product of the leading minors of `a bᵀ` for
`κ₀`, times a power of the determinant. This is the Cauchy–Binet formula in each column. -/
lemma extendedTensor_dotProduct
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1))
    (a b : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    extendedTensor ι γ κ' a ⬝ᵥ extendedTensor ι γ κ' b =
      ∏ τ : Φ, (a τ * (b τ)ᵀ).det ^ κ' τ (rankAt n τ) * ∏ h : Fin (rankAt n τ),
        leadingMinorAlong (rowEquivFin n τ) (a τ * (b τ)ᵀ) h.is_le' ^ κ₀ τ h := by
  have h_binet (τ : Φ) {h : ℕ} (U : Fin h → N τ) :
      ∑ I : IncreasingMap (rankAt N τ) h,
          ((blockScalar ι a 1 τ).submatrix U ((rowEquivFin N τ).symm ∘ I.1)).det *
            ((blockScalar ι b 1 τ).submatrix U ((rowEquivFin N τ).symm ∘ I.1)).det =
        ((blockScalar ι (fun σ : Φ ↦ a σ * (b σ)ᵀ) 1 τ).submatrix U U).det := by
    have h_prod : blockScalar ι (fun σ : Φ ↦ a σ * (b σ)ᵀ) 1 τ =
        blockScalar ι a 1 τ * (blockScalar ι b 1 τ)ᵀ := by
      simp [blockScalar, fromBlocks_transpose, fromBlocks_multiply]
    rw [h_prod, submatrix_mul _ _ U (rowEquivFin N τ).symm U (rowEquivFin N τ).symm.bijective,
      det_mul_eq_sum_increasing]
    refine Finset.sum_congr rfl fun I _ ↦ congrArg _ ?_
    rw [← det_transpose]
    rfl
  simp only [← prod_det_blockScalar_branchRows ι hκ₀ (fun σ : Φ ↦ a σ * (b σ)ᵀ), ← h_binet,
    Fintype.prod_sum, dotProduct, extendedTensor, ← Finset.prod_mul_distrib]
  -- The rows of a column filling are `fillingRows` by definition.
  rfl

/-- The Gram pairing of the evaluation vectors at `y` and `z` is the product of the leading minors
of `yᵀ z` for `κ₀`, where `y` and `z` are cut down to their square parts. -/
lemma weylEval_dotProduct_weylGram_mulVec_weylEval (y z : (Σ τ : Φ, n τ) × ℕ → R) :
    weylEval n κ₀ y ⬝ᵥ weylGramOver *ᵥ weylEval n κ₀ z =
      ∏ τ : Φ, ∏ h : Fin (rankAt n τ), leadingMinorAlong (rowEquivFin n τ)
        ((squarePart (rowEquivFin n) y τ)ᵀ * squarePart (rowEquivFin n) z τ) h.is_le' ^ κ₀ τ h := by
  rw [← eval_toPoly, toPoly_weylEval, weylKernel, rowSubst_highestPoly]
  simp only [map_prod, map_pow, RingHom.map_det, prod_range]
  refine Finset.prod_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun h _ ↦ ?_
  rw [← det_transpose]
  refine congrArg (· ^ _) (congrArg det (Matrix.ext fun s t ↦ ?_))
  simp [squarePart, Matrix.mul_apply, mul_comm, Function.swap]

/-- Let `v` be the Gram matrix `weylGramOver` times the evaluation vector at the permutation array
of `rowEquivFin`. Let the integral matrix `B` be equivariant for the block group, and let the row
vector `v ᵥ* B` be the coordinates of `c • branchVector ℂ ι γ κ'` in the basis of products of
minors. Then `B` is `c` times the contraction followed by the projection to the Weyl module, in the
following sense. Up to a power of the determinant, the Gram pairing of the evaluation vector at `y`
with `B ξ` is `c` times the pairing of the extended tensor of `y` with the tensor
`fillingMatrixOver ℂ N (γ + κ') *ᵥ ξ` of `ξ`, a vector indexed by column fillings. -/
lemma det_mul_dotProduct_mulVec_eq_extendedTensor {c : ℤ}
    {B : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ}
    (B_top : nablaCombination (γ + κ') ((weylGramOver *ᵥ weylEval n κ₀
        (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) ᵥ*
          B.map (Int.cast : ℤ → ℂ)) =
      (c : ℂ) • branchVector ℂ ι γ κ')
    (B_block : ∀ g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ,
      B.map (Int.cast : ℤ → ℂ) * schur (γ + κ') (blockScalar ι g 1) =
        (∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B.map (Int.cast : ℤ → ℂ)))
    (ξ : WeylIndexFamily N (γ + κ') → ℂ) (y : (Σ τ : Φ, n τ) × ℕ → ℂ) :
    (∏ τ : Φ, (squarePart (rowEquivFin n) y τ).det ^ κ' τ (rankAt n τ)) *
        (weylEval n κ₀ y ⬝ᵥ weylGramOver *ᵥ B.map (Int.cast : ℤ → ℂ) *ᵥ ξ) =
      c * (extendedTensor ι γ κ' (fun τ : Φ ↦ (squarePart (rowEquivFin n) y τ)ᵀ) ⬝ᵥ
        fillingMatrixOver ℂ N (γ + κ') *ᵥ ξ) := by
  -- Move the value on the extremal vector to the array `y` by the action of `diag(yᵀ, 1)`.
  let rows (τ : Φ) : Matrix (n τ) (n τ) ℂ := (squarePart (rowEquivFin n) y τ)ᵀ
  let G₀ : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily n κ₀) ℂ := weylGramOver
  let T : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℂ := B.map (↑)
  let E : Matrix (ColumnFilling N (γ + κ')) (WeylIndexFamily N (γ + κ')) ℂ :=
    fillingMatrixOver ℂ N (γ + κ')
  let top : WeylIndexFamily n κ₀ → ℂ := weylEval n κ₀ (permArray fun τ i ↦ rowEquivFin n τ i)
  have h_subst : (G₀ *ᵥ top) ᵥ* T ᵥ* schur (γ + κ') (blockScalar ι rows 1) =
      (c : ℂ) • Eᵀ *ᵥ extendedTensor ι γ κ' rows := by
    refine (vecMul_schur_eq_iff FitsRanks.refl _).2 ?_
    rw [B_top, map_smul, map_smul, branchVector_eq_prod_tableauPoly, rowSubst_prod_tableauPoly,
      nablaCombination_transpose_mulVec]
    simp [extendedTensor]
  have h_adjoint : (G₀ *ᵥ top) ᵥ* schur κ₀ rows = weylEval n κ₀ y ᵥ* G₀ := by
    have h_symm : G₀ᵀ = G₀ := by rw [← transpose_map, weylGram_isSymm.eq]
    rw [← mulVec_transpose, mulVec_mulVec,
      ← weylGramOver_mul_schur (g := squarePart (rowEquivFin n) y),
      ← mulVec_mulVec, schur_squarePart_mulVec, ← mulVec_transpose, h_symm]
  calc
    _ = ((∏ τ : Φ, (rows τ).det ^ κ' τ (rankAt n τ)) • (G₀ *ᵥ top) ᵥ* schur κ₀ rows ᵥ* T) ⬝ᵥ ξ := by
      simp only [rows, det_transpose, h_adjoint, smul_dotProduct, dotProduct_mulVec, smul_eq_mul,
        G₀, T]
    _ = ((G₀ *ᵥ top) ᵥ* T ᵥ* schur (γ + κ') (blockScalar ι rows 1)) ⬝ᵥ ξ := by
      rw [vecMul_vecMul, vecMul_vecMul, B_block, vecMul_smul]
    _ = c * (extendedTensor ι γ κ' rows ⬝ᵥ E *ᵥ ξ) := by
      rw [h_subst, smul_dotProduct, mulVec_transpose, dotProduct_mulVec, smul_eq_mul]

/-- The evaluation vectors at the arrays whose square parts have `∏ τ, det ^ d τ ≠ 0` span the
Weyl module. -/
lemma span_weylEval_eq_top (d : Φ → ℕ) :
    Submodule.span ℂ (Set.range fun y : {y : (Σ τ : Φ, n τ) × ℕ → ℂ //
      ∏ τ : Φ, (squarePart (rowEquivFin n) y τ).det ^ d τ ≠ 0} ↦ weylEval n κ₀ y.val) = ⊤ := by
  -- A linear form that kills these vectors vanishes.
  rw [← Submodule.dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff]
  intro F hF
  refine ext_weylEval (L' := 0) (s := Set.univ) d (fun y _ h_det ↦ ?_) Set.infinite_univ
  have h_eval : eval y (detPow ℂ n d) = ∏ τ : Φ, (squarePart (rowEquivFin n) y τ).det ^ d τ := by
    simp only [← det_submatrix_equiv_self (rowEquivFin n _).symm (squarePart (rowEquivFin n) y _)]
    simp [detPow, minor, squarePart, RingHom.map_det, Matrix.map, submatrix]
  exact (Submodule.mem_dualAnnihilator F).1 hF _
    (Submodule.subset_span ⟨⟨y, by rwa [← h_eval]⟩, rfl⟩)

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (N τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- Complex conjugation commutes with passing to the extended tensor. -/
lemma star_extendedTensor (a : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) :
    star (extendedTensor ι γ κ' a) =
      extendedTensor ι γ κ' fun τ : Φ ↦ (a τ).map (starRingEnd ℂ) := by
  have h_block (τ : Φ) : (blockScalar ι a 1 τ).map (starRingEnd ℂ) =
      blockScalar ι (fun σ : Φ ↦ (a σ).map (starRingEnd ℂ)) 1 τ := by
    simp [blockScalar, ← submatrix_map, fromBlocks_map]
  ext T
  simp only [Pi.star_apply, ← starRingEnd_apply, extendedTensor, map_prod, RingHom.map_det,
    RingHom.mapMatrix_apply, ← submatrix_map, h_block]

/-- Let the vectors `m y` have the same Hermitian pairings for the standard form as the vectors
`v y` have for the form `G`, and let `η` lie in the span of the `v y`. If `η` pairs with each `v y`
as `u` pairs with `m y`, so that `η` corresponds to the orthogonal projection of `u` to the span of
the `m y`, then the squared norm of `η` is at most that of `u`. -/
lemma re_dotProduct_mulVec_le_of_forall_dotProduct_eq {I J Y : Type} [Fintype I] [Fintype J]
    {G : Matrix I I ℂ} {v : Y → I → ℂ} {m : Y → J → ℂ} {η : I → ℂ} {u : J → ℂ}
    (h_isometry : ∀ y z : Y, star (v y) ⬝ᵥ G *ᵥ v z = star (m y) ⬝ᵥ m z)
    (h_span : η ∈ Submodule.span ℂ (Set.range v))
    (h_pairing : ∀ y : Y, star (v y) ⬝ᵥ G *ᵥ η = star (m y) ⬝ᵥ u) :
    (star η ⬝ᵥ G *ᵥ η).re ≤ (star u ⬝ᵥ u).re := by
  classical
  -- Write `η = ∑ a y • v y` and put `M = ∑ a y • m y`. Then `‖η‖² = ‖M‖² = ⟪M, u⟫`.
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h_span
  let M : J → ℂ := a.sum fun (y : Y) (t : ℂ) ↦ t • m y
  have h_left {ζ : I → ℂ} {w : J → ℂ} (h : ∀ y : Y, star (v y) ⬝ᵥ G *ᵥ ζ = star (m y) ⬝ᵥ w) :
      star η ⬝ᵥ G *ᵥ ζ = star M ⬝ᵥ w := by
    simp only [← ha, M, Finsupp.sum, star_sum, star_smul, sum_dotProduct, smul_dotProduct, h]
  have h_norm : star η ⬝ᵥ G *ᵥ η = star M ⬝ᵥ M := h_left fun y : Y ↦ by
    simp only [← ha, M, Finsupp.sum, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul,
      h_isometry]
  have h_cauchy : ‖star M ⬝ᵥ u‖ ^ 2 ≤ (star u ⬝ᵥ u).re * (star M ⬝ᵥ M).re := by
    simpa using posDef_cauchy_schwarz PosDef.one M u
  have h_re : (star M ⬝ᵥ M).re ≤ ‖star M ⬝ᵥ u‖ := by
    rw [← h_left h_pairing, h_norm]
    exact Complex.re_le_norm _
  have hu_nonneg : 0 ≤ (star u ⬝ᵥ u).re := (dotProduct_star_self_nonneg u).1
  rw [h_norm]
  nlinarith

/-- Let `κ₀ τ h = κ' τ h + γ τ (h + 1)` for `0 < h < rankAt n τ`, and let `B` be an integral matrix.
Assume `B * schur (γ + κ') (diag(g, 1)) = (∏ τ, det (g τ) ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B)`
for all complex `g`, with `diag(g, 1)` built by `blockScalar ι`. Let `v` be the Gram matrix
`weylGramOver` times `weylEval` at the permutation array of `rowEquivFin`, and assume also that the
row vector `v ᵥ* B` has the polynomial `c • branchVector ℂ ι γ κ'` under `nablaCombination`
(ξ ↦ Σ ξ_i b_i over the basis products of minors). Then
`weylNormSq (B *ᵥ ξ) ≤ c ^ 2 * weylNormSq ξ` for every complex vector `ξ`. -/
lemma weylNormSq_mulVec_le_of_equivariant {c : ℤ}
    (hκ₀ : ∀ τ : Φ, ∀ h ∈ Ioo 0 (rankAt n τ), κ₀ τ h = κ' τ h + γ τ (h + 1))
    {B : Matrix (WeylIndexFamily n κ₀) (WeylIndexFamily N (γ + κ')) ℤ}
    (B_top : nablaCombination (γ + κ') ((weylGramOver *ᵥ weylEval n κ₀
        (permArray fun (τ : Φ) (i : n τ) ↦ (rowEquivFin n τ i : ℕ))) ᵥ*
          B.map (Int.cast : ℤ → ℂ)) =
      (c : ℂ) • branchVector ℂ ι γ κ')
    (B_block : ∀ g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ,
      B.map (Int.cast : ℤ → ℂ) * schur (γ + κ') (blockScalar ι g 1) =
        (∏ τ : Φ, (g τ).det ^ κ' τ (rankAt n τ)) • (schur κ₀ g * B.map (Int.cast : ℤ → ℂ)))
    (ξ : WeylIndexFamily N (γ + κ') → ℂ) :
    weylNormSq (B.map (Int.cast : ℤ → ℂ) *ᵥ ξ) ≤ (c : ℝ) ^ 2 * weylNormSq ξ := by
  -- On the evaluation vectors `weylEval n κ₀ y` with `d y ≠ 0`, which span, the transposed
  -- contraction `weylEval n κ₀ y ↦ m y` is an isometry, and `B ξ` pairs with `weylEval n κ₀ y` as
  -- `c` times the tensor `E ξ` pairs with `m y`.
  let E : Matrix (ColumnFilling N (γ + κ')) (WeylIndexFamily N (γ + κ')) ℂ :=
    fillingMatrixOver ℂ N (γ + κ')
  let d (y : Sigma n × ℕ → ℂ) : ℂ := ∏ τ, (squarePart (rowEquivFin n) y τ).det ^ κ' τ (rankAt n τ)
  let m (y : Sigma n × ℕ → ℂ) : ColumnFilling N (γ + κ') → ℂ :=
    (d y)⁻¹ • extendedTensor ι γ κ' fun τ : Φ ↦ (squarePart (rowEquivFin n) y τ)ᵀ
  have star_d (y : Sigma n × ℕ → ℂ) : star (d y) = d (star y) := by
    simp only [d, ← starRingEnd_apply, map_prod, map_pow, RingHom.map_det]
    rfl
  have star_m (y : Sigma n × ℕ → ℂ) : star (m y) = m (star y) := by
    simp only [m, star_smul, star_inv₀, star_d, star_extendedTensor]
    rfl
  have h_isometry (y z : Sigma n × ℕ → ℂ) (hy : d y ≠ 0) (hz : d z ≠ 0) :
      weylEval n κ₀ y ⬝ᵥ weylGramOver *ᵥ weylEval n κ₀ z = m y ⬝ᵥ m z := by
    have h_det : ∏ τ : Φ, ((squarePart (rowEquivFin n) y τ)ᵀ * squarePart (rowEquivFin n) z τ).det ^
        κ' τ (rankAt n τ) = d y * d z := by
      simp only [d, det_mul, det_transpose, mul_pow, Finset.prod_mul_distrib]
    simp only [m, smul_dotProduct, dotProduct_smul, smul_eq_mul, extendedTensor_dotProduct ι hκ₀,
      transpose_transpose, Finset.prod_mul_distrib, h_det,
      weylEval_dotProduct_weylGram_mulVec_weylEval]
    field_simp
  have h_pairing (y : Sigma n × ℕ → ℂ) (hy : d y ≠ 0) :
      weylEval n κ₀ y ⬝ᵥ weylGramOver *ᵥ B.map (↑) *ᵥ ξ = m y ⬝ᵥ (c : ℂ) • E *ᵥ ξ := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← det_mul_dotProduct_mulVec_eq_extendedTensor ι B_top B_block ξ y, inv_mul_cancel_left₀ hy]
  have h_star_ne {y : Sigma n × ℕ → ℂ} (hy : d y ≠ 0) : d (star y) ≠ 0 := by simpa [← star_d]
  have h_tensor : star (E *ᵥ ξ) ⬝ᵥ E *ᵥ ξ = weylNormSq ξ := by
    have h_real : Eᴴ = Eᵀ := Matrix.ext fun i T ↦ by simp [E]
    rw [coe_weylNormSq, weylGramOver_eq_transpose_mul, star_mulVec, ← dotProduct_mulVec, h_real,
      mulVec_mulVec]
  calc weylNormSq (B.map (↑) *ᵥ ξ)
    _ ≤ (star ((c : ℂ) • E *ᵥ ξ) ⬝ᵥ (c : ℂ) • E *ᵥ ξ).re := by
      refine re_dotProduct_mulVec_le_of_forall_dotProduct_eq (m := fun y : {y // d y ≠ 0} ↦ m y)
        (fun y z ↦ ?_) ((span_weylEval_eq_top _).ge Submodule.mem_top) fun y ↦ ?_
      · rw [star_weylEval, star_m, h_isometry _ _ (h_star_ne y.property) z.property]
      · rw [star_weylEval, star_m, h_pairing _ (h_star_ne y.property)]
    _ = (c : ℝ) ^ 2 * weylNormSq ξ := by
      simp [h_tensor, ← mul_assoc, sq]

end New.GL

end Contraction

end

end GrhPort5
