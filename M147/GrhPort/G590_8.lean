module

public import GrhPort.G515_8
public import GrhPort.G582_8
public import GrhPort.G526_9

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Spanning.RemainingTerms.Cut
section GrhPort0

/-!
# The cut: from the lattice of a link to the vectors common to two links

Let `A` be the span of `e₁, …, e_ϱ`, `Λ` the lattice of a class and `M` the level. The vectors of
`Λ` orthogonal to `A` and `γ A` whose part in `A` is divisible by `M` give a lattice `L⁺_γ` in the
link of a term `γ`. We descend from it to its intersection with the link of a second term `γ'`,
and from there to the part orthogonal to `z⁺` and `Υ_γ⁻¹ z⁺`, which lies in
`L_γ = S.termLattice c c' γ`. The last step costs at most a principal minor of their Gram matrix.
So the discriminant of this part, times the torsion index `S.torsionIndex`, the discriminant of
the projection to the complement of the intersection and a gain `x` from the places where the
residue meets, is at most the gauge `S.levelGauge` of the term (`nonempty_linkSplitting` below).

* `New.Filling.HasCellRank.abs_norm_minor_gram_linkVectors_mul_le`,
  `New.Filling.minorNorm_sq_le_linkDiscSq_mul`: the cost of the cut, in the three cases of rank
  `0`, `1` and `2`. The first bounds the principal minors of the Gram matrix of the two vectors;
  the second is the resulting lower bound for the discriminant of a lattice in the link on whose
  span the `z`-forms are injective.
* `New.Filling.LinkSplitting`, `New.Filling.nonempty_linkSplitting`: the splitting of a link along
  its intersection with a second link.
* `New.Filling.HasIntegralLifts.isIntMatrix_linkForm`: for two terms over one block, the form
  `S.linkForm / M` is integral on pairs of lifts.

Notions from other files:

* `New.link γ`: the space of pairs (class of `y`, class of `γ⁻¹ y`) in `(A^⊥ / A)²`, with `y`
  orthogonal to `A` and `γ A`. Here `A^⊥ / A = X₀ ⊥ E z` with `z` of norm `-N`, and the link is
  the graph of an isometry `Υ_γ` of `X₀ ⊥ E z⁺`, with `z⁺` of norm `N`.
* `New.Filling.linkDiscSq`: for a rational basis `v` and an adelic change of basis `e`,
  `S.linkDiscSq v e` is the squared discriminant of the lattice `v e` for `S.linkMetric`, which on
  the link is the form of `X₀ ⊥ E z⁺`.
* `New.Filling.HasIntegralLifts`, `New.Filling.HasLevelLifts`: the columns of a matrix are the
  images in the link of vectors of `Λ` orthogonal to `A` and `γ A`, respectively lie in `L⁺_γ`.
* `New.Filling.termsOver`: `S.termsOver c s c'` is the block of rational `γ` whose matrix in the
  bases of the lattices of `c` and `c'` is integral with reduction `s`.
-/

open Matrix Submodule Module Finset Fin Fintype Pointwise

namespace New.Filling

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {τ : Type}
  {S : Filling E 𝔰}

section

omit [HasPrimitiveRoot5040 E]

/-- Let `n = S.classCoord c * finAdeleMatrix t * w` be the coordinates of the adelic combinations
`t w` of rational vectors in the basis of the lattice of the class `c`. Let
`k = S.translateByClassReps c c' γ` be the matrix of `γ` in the bases of the lattices of `c` and
`c'`. The products with `z` on both halves (`zRowBlockDiagonal`) for `S.latticeMiddle` take the same
values on `linkMatrix k * n` as those for `S.ratMiddle` take on `linkMatrix γ * t * w`. -/
lemma zRowBlockDiagonal_mul_linkMatrix_mul_classCoord {ρ : Type} [Fintype ρ] (c c' : S.Classes)
    (γ : S.G E) (t : Matrix 𝔰.BesselIndex ρ E) (w : Matrix ρ τ (𝔸f E)) :
    zRowBlockDiagonal (S.latticeMiddle (𝔸f E)) * linkMatrix (S.translateByClassReps c c' γ) *
        (S.classCoord c * finAdeleMatrix t * w) =
      finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) *
        (finAdeleMatrix (linkMatrix γ * t) * w) := by
  -- Both sides are the products with the last column of each of the two frames.
  rw [← framePair_last_eq_zRowBlockDiagonal_mul, ← Matrix.mul_assoc,
    framePair_translateByClassReps_mul_classCoord,
    framePair_last_eq_zRowBlockDiagonal_mul]
  simp [Matrix.mul_assoc]

/-- Let the columns of the rational matrix `t` be orthogonal to `A` and `γ A`
(`isotropicFramePair γ`). Then the coordinates of the adelic combinations `t w` in the basis of the
lattice of the class `c` are orthogonal to `A` and `k A`, where `k` is the matrix of `γ` in the
bases of the lattices of `c` and `c'`. -/
lemma isotropicFramePair_mul_classCoord_eq_zero {γ : S.G E} {ρ : Type} [Fintype ρ]
    (c c' : S.Classes) {t : Matrix 𝔰.BesselIndex ρ E}
    (h_orth : (isotropicFramePair γ)ᴴ * S.ratGram * t = 0) (w : Matrix ρ τ (𝔸f E)) :
    (isotropicFramePair (S.translateByClassReps c c' γ))ᴴ * (S.latticeMiddle (𝔸f E)).splitGram *
      (S.classCoord c * finAdeleMatrix t * w) = 0 := by
  rw [← Matrix.mul_assoc, framePair_translateByClassReps_mul_classCoord, h_orth]
  simp

/-- If the first half of the images `linkMatrix γ * t * w` of adelic combinations `t w` of rational
vectors is a matrix `p` in `X₀`, the middle part of the coordinates of `t w` in the basis of the
lattice of the class `c` is `S.classCoordX₀ c * p`. -/
lemma toRows_classCoord_mul {γ : S.G E} {ρ : Type} [Fintype ρ] (c : S.Classes)
    {t : Matrix 𝔰.BesselIndex ρ E} {w : Matrix ρ τ (𝔸f E)} {p : Matrix 𝔰.κ τ (𝔸f E)}
    (hp : (finAdeleMatrix (linkMatrix γ * t) * w).toRows₁ = fromRows p 0) :
    (S.classCoord c * finAdeleMatrix t * w).toRows₂.toRows₁ = S.classCoordX₀ c * p := by
  -- The first half of the images is the middle part of `t w`, and `S.classCoord c` is block
  -- diagonal.
  classical
  have h_middle : (finAdeleMatrix t * w).toRows₂.toRows₁ = fromRows p 0 := by
    rw [← hp]
    simp [← ext_iff, linkMatrix, Matrix.mul_apply, Matrix.one_apply]
  have h_block (q : Matrix 𝔰.BesselIndex τ (𝔸f E)) :
      q.toRows₂.toRows₁ = fromRows p 0 →
        (S.classCoord c * q).toRows₂.toRows₁ = S.classCoordX₀ c * p := by
    simp +contextual [← ext_iff, classCoord_eq_fromBlocks, Matrix.mul_apply]
  rw [Matrix.mul_assoc, h_block _ h_middle]

end

section

variable {c c' : S.Classes} {γ : S.G E} {j : Fin (𝔰.ϱ + 2)}

/-- Let the columns of `m` be orthogonal to those of `y` for `S.linkMetric`, and let the columns of
`(m | y) f` lie in the lattice `L⁺_γ` of the link of `γ` for the class `c` (`HasLevelLifts c γ`).
Then there are adelic changes of basis `a`, `v` and a shear `z` such that the columns of `m a` and
of `m z + y v` lie in `L⁺_γ`, and the squared discriminant `S.linkDiscSq` of `(m | y) f` is the
product of those of `m a` and `y v`. -/
lemma HasLevelLifts.exists_orthogonal_split [Fintype τ] [DecidableEq τ] {r : ℕ}
    {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    {y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) E} {f : GL (τ ⊕ Fin r) (𝔸f E)}
    (h_lift : HasLevelLifts c γ (finAdeleMatrix (fromCols m y) * f.val))
    (h_orth : mᴴ * S.linkMetric * y = 0) :
    ∃ (a : GL τ (𝔸f E)) (v : GL (Fin r) (𝔸f E)) (z : Matrix τ (Fin r) (𝔸f E)),
      HasLevelLifts c γ (finAdeleMatrix m * a.val) ∧
      HasLevelLifts c γ (finAdeleMatrix m * z + finAdeleMatrix y * v.val) ∧
      S.linkDiscSq m a * S.linkDiscSq y v = S.linkDiscSq (fromCols m y) f := by
  -- An integral change of basis `V` makes `f * V` block triangular; both block columns of
  -- `finAdeleMatrix (fromCols m y) * f * V` lift.
  obtain ⟨a, v, z, h_prim⟩ :
      ∃ (a : GL τ (𝔸f E)) (v : GL (Fin r) (𝔸f E)) (z : Matrix τ (Fin r) (𝔸f E)),
        IsPrimitiveMatrix (Ô E) (f⁻¹.val * fromBlocks a.val z 0 v.val) :=
    exists_isPrimitiveMatrix_mul_fromBlocks f⁻¹.val ⟨f.val, f.mul_inv⟩
  obtain ⟨V, hV, hV_eq⟩ :
      ∃ V ∈ intGL (τ ⊕ Fin r) (Ô E), V.val = f⁻¹.val * fromBlocks a.val z 0 v.val :=
    isPrimitiveMatrix_iff.1 h_prim
  have hV_int : IsIntMatrix (Ô E) V.val := by
    rw [hV_eq]
    exact h_prim.left
  have h_triangular : f.val * V.val = fromBlocks a.val z 0 v.val := by
    rw [hV_eq, Units.mul_inv_cancel_left]
  have h_blocks : finAdeleMatrix (fromCols m y) * f.val * V.val =
      fromCols (finAdeleMatrix m * a.val) (finAdeleMatrix m * z + finAdeleMatrix y * v.val) := by
    simp [Matrix.mul_assoc, h_triangular, fromCols_map, fromCols_mul_fromBlocks]
  have h_lift' : HasLevelLifts c γ (fromCols (finAdeleMatrix m * a.val)
      (finAdeleMatrix m * z + finAdeleMatrix y * v.val)) := by
    rw [← h_blocks]
    exact h_lift.mul hV_int
  refine ⟨a, v, z, h_lift'.submatrix Sum.inl, h_lift'.submatrix Sum.inr, ?_⟩
  obtain ⟨h_open, h_compact⟩ : IsOpen (Ô E : Set (𝔸f E)) ∧ IsCompact (Ô E : Set (𝔸f E)) :=
    IsAdelic.isOpen_isCompact
  have h_index : genIndex f.val.det = genIndex a.val.det * genIndex v.val.det := by
    rw [← map_mul, ← det_fromBlocks_zero₂₁ a.val z, ← h_triangular, det_mul, map_mul,
      genIndex_det_eq_one h_open h_compact hV, mul_one]
  have h_gram : ((fromCols m y)ᴴ * S.linkMetric * fromCols m y).det =
      (mᴴ * S.linkMetric * m).det * (yᴴ * S.linkMetric * y).det := by
    simp [h_orth, conjTranspose_fromCols_eq_fromRows_conjTranspose]
  simp only [linkDiscSq, h_gram, h_index, map_mul, Rat.cast_mul, abs_mul]
  ring

variable [Fintype τ] {s : S.ResidueGL} {x : ℕ}

/-- Let `γ` be a term over the classes `c`, `c'` with reduction `s`, where `s` is compatible with
the unipotent character (`S.Agrees s`), and let the columns of `w` have integral lifts. Let `ρ`
choose rows among the two `z`-forms `zRowBlockDiagonal`, such that the minor of their values on `w`
is a unit of the finite adeles. Then the generalised index `genIndex` of the minor is at least `x`,
if `x` is at most the norm `S.meetNorm s` of the product of the places with `S.MeetsAt s`, and if
both forms are chosen unless `x = 1`. -/
lemma HasIntegralLifts.le_genIndex_det_zRowBlockDiagonal (hs : S.Agrees s)
    (h_term : γ ∈ S.termsOver c s c') {r : ℕ}
    {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) (𝔸f E)}
    (h_lift : HasIntegralLifts c γ w) {ρ : Fin r → Unit ⊕ Unit} (hx : x ≤ S.meetNorm s)
    (hρ : x ≠ 1 → ρ.Bijective)
    (h_unit : IsUnit ((finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w).submatrix ρ
      id).det) :
    x ≤ genIndex ((finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w).submatrix ρ id).det := by
  -- The values of the `z`-forms are products of the lifts `n` with `z` and `γ z`. So the minor is
  -- integral, and divisible by the places at which `s` meets if both forms occur.
  obtain ⟨⟨k, hk_mem⟩, rfl, rfl : k = S.translateByClassReps c c' γ⟩ := h_term
  obtain ⟨ι, _, t, u, h_orth, hn_int, h_eq⟩ := h_lift
  set n : Matrix 𝔰.BesselIndex (Fin r) (𝔸f E) := S.classCoord c * finAdeleMatrix t * u
  have hn_z : zRowBlockDiagonal (S.latticeMiddle (𝔸f E)) *
        linkMatrix (S.translateByClassReps c c' γ) * n =
      finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w := by
    rw [← h_eq]
    exact zRowBlockDiagonal_mul_linkMatrix_mul_classCoord c c' γ t u
  have hn_orth :
      (isotropicFramePair (S.translateByClassReps c c' γ))ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * n
        = 0 :=
    isotropicFramePair_mul_classCoord_eq_zero c c' h_orth u
  have hJn : IsIntMatrix (Ô E) ((S.latticeMiddle (𝔸f E)).splitGram * n) :=
    S.isUnimodular_latticeMiddle.splitGram.isIntMatrix.mul hn_int
  let P : Matrix (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) (Fin r) (𝔸f E) :=
    (framePair (S.translateByClassReps c c' γ))ᴴ * ((S.latticeMiddle (𝔸f E)).splitGram * n)
  have h_products : (finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w).submatrix ρ id =
      P.submatrix (Sum.map (fun _ : Unit ↦ 𝔰.top) (fun _ : Unit ↦ 𝔰.top) ∘ ρ) id := by
    rw [← hn_z, ← framePair_last_eq_zRowBlockDiagonal_mul, Matrix.mul_assoc]
    rfl
  rw [h_products] at h_unit ⊢
  obtain rfl | h_ne := eq_or_ne x 1
  · have hP_int : IsIntMatrix (Ô E) P :=
      (isIntMatrix_framePair hk_mem.isIntMatrix).conjTranspose.mul hJn
    exact_mod_cast one_le_genIndex (IsIntMatrix.det_mem fun a b ↦ hP_int _ b) h_unit
  · have hP_zero : P.submatrix (Sum.map castSucc castSucc) id = 0 := by
      rwa [Matrix.mul_assoc] at hn_orth
    exact le_genIndex_det_of_le_meetNorm hs hJn hP_zero (.ofBijective ρ (hρ h_ne)) h_unit hx

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` have cell rank `j ≤ ϱ + 1` (`S.HasCellRank`): in particular the leading minor of order
`j` of the matrix of products of the standard frame with its image under `γ` is nonzero. Take a
principal minor of order `r`, on the indices chosen by `ρ`, of the Gram matrix of `z⁺` and
`Υ_γ⁻¹ z⁺` (`linkVectors γ`), where `r = 2` is allowed only at the top cell rank `j = ϱ + 1`. Its
absolute norm is at most `(G / μ) ^ 2`. Here `μ = S.minorNorm j γ` is the normalised norm of that
leading minor, and `G` is the maximum of `N ^ f * μ` and of `S.termDiscNorm γ`, the product of the
moduli of the discriminant `S.termDisc γ` of the frames. The prime `N = S.N` of the filling is the
norm of `z⁺`, and `f` is the number of infinite places. -/
lemma HasCellRank.abs_norm_minor_gram_linkVectors_mul_le (h_cell : S.HasCellRank j γ) {r : ℕ}
    (hr : r ≤ 1 + (j - 𝔰.ϱ)) {ρ : Fin r → Fin 2} (hρ : ρ.Injective) :
    |(Algebra.norm ℚ
        (((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).submatrix ρ ρ).det : ℝ)| *
        S.minorNorm j γ ^ 2 ≤
      (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ) ^ 2 := by
  -- The minor is `1`, `N` or the Gram determinant, of modulus `N² |S.termDisc γ| / |δ|²` at each
  -- place, where `δ` is the leading minor of order `j` of the products of the frames.
  have h_minor : 0 < S.minorNorm j γ := h_cell.minorNorm_pos
  obtain _ | _ | r := r
  · grw [← le_max_right, ← S.N_prime.one_le]
    simp
  · have h_entry : ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ) (ρ 0) (ρ 0) = S.N := by
      rw [gram_linkVectors]
      generalize ρ 0 = i
      fin_cases i <;> rfl
    have h_norm : |(Algebra.norm ℚ (S.N : E) : ℝ)| = (S.N ^ numInfPlaces E) ^ 2 := by
      simp [abs_norm_eq_prod_norm_sq, ← pow_mul, mul_comm]
    rw [det_fin_one, Matrix.submatrix_apply, h_entry, h_norm, ← mul_pow]
    grw [← le_max_right]
  · have hρ_bij : ρ.Bijective := hρ.bijective_of_nat_card_le (by simp)
    have h_det : (((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).submatrix ρ ρ).det =
        ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).det :=
      det_submatrix_equiv_self (.ofBijective ρ hρ_bij) _
    have h_top : j - 𝔰.ϱ = 1 := by lia
    have h_ne (v : NumberField.InfinitePlace E) :
        ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ ≠ 0 := by
      simpa using h_cell.leadingMinor_ne_zero
    have h_norm : |(Algebra.norm ℚ ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).det : ℝ)| *
        S.minorNorm j γ ^ 2 = S.termDiscNorm γ ^ 2 := by
      simp only [termDiscNorm, minorNorm, h_top, abs_norm_eq_prod_norm_sq,
        h_cell.norm_det_gram_linkVectors]
      have h_prod := prod_ne_zero_iff.2 fun v (_ : v ∈ univ) ↦ h_ne v
      have hN : (S.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
      simp [field, prod_pow, pow_mul, prod_mul_distrib, prod_div_distrib]
    grw [h_det, h_norm, termDiscNorm, ← le_max_left]

/-- **The part seen by the `z`-forms.** Let `γ` have cell rank `j` and be a term over the classes
`c`, `c'` with reduction `s`, where `s` is compatible with the unipotent character (`S.Agrees s`).
Let the `r` columns of `y` lie in the link, where `r ≤ 2`, and `r ≤ 1` unless `j = ϱ + 1`. Let the
two `z`-forms `zRowBlockDiagonal` be injective on their span, and let them take the same values on
the basis `y v` as on a matrix `w` that has integral lifts. Then the squared discriminant of the
lattice with basis `y v` is at least `(x * μ / G) ^ 2`. Here `μ = S.minorNorm j γ` is the normalised
norm of the leading minor of order `j` of the products of the frames, and `G` is the maximum of
`S.termDiscNorm γ` and `N ^ f * μ`, where the prime `N = S.N` of the filling is the norm of `z⁺` and
`f` is the number of infinite places. The number `x` is at most the norm `S.meetNorm s` of the
product of the places with `S.MeetsAt s`, and `x = 1` unless `r = 2`. -/
lemma minorNorm_sq_le_linkDiscSq_mul (hs : S.Agrees s) (h_term : γ ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) (hx : x ≤ S.meetNorm s) {r : ℕ} (hr_le : r ≤ 1 + (j - 𝔰.ϱ))
    (hr_eq : x ≠ 1 → r = 2) {y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) E}
    (hy_le : colSpan y ≤ link γ) (hy_inv : HasLeftInv (zRowBlockDiagonal (S.ratMiddle E) * y))
    (v : GL (Fin r) (𝔸f E)) {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) (𝔸f E)}
    (h_lift : HasIntegralLifts c γ w)
    (h_forms : finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w =
      finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E) * y) * v.val) :
    x ^ 2 * S.minorNorm j γ ^ 2 ≤
      S.linkDiscSq y v * (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ) ^ 2 := by
  -- The `z`-forms are the products with the pairs `ε` over `-z⁺` and `-Υ_γ⁻¹ z⁺`. Choose `r` of
  -- them, by `ρ`, that pair nondegenerately with `y`. The determinant of the pairing has index at
  -- least `x`, so the squared discriminant of the lattice is at least `x ^ 2 / D`, where `D` is
  -- the absolute norm of their Gram determinant.
  let ε : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Unit ⊕ Unit) E := linkVectorPairs γ
  have hε_repr : εᴴ * S.linkMetric * y = zRowBlockDiagonal (S.ratMiddle E) * y :=
    linkVectorPairs_mul_linkMetric_mul hy_le
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin r → Unit ⊕ Unit,
      ((zRowBlockDiagonal (S.ratMiddle E) * y).submatrix ρ id).det ≠ 0 :=
    not_forall.1 (det_eval_eq_zero_iff_not_linearIndependent.not_left.2
      (mulVec_injective_iff.1 hy_inv.injective_mulVec))
  have hρ_inj : ρ.Injective := by
    intro a b h_eq
    by_contra h_ne
    exact hρ (det_zero_of_row_eq h_ne (by simp [funext_iff, h_eq]))
  let e : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) E := ε.submatrix id ρ
  have he_repr : eᴴ * S.linkMetric * y = (zRowBlockDiagonal (S.ratMiddle E) * y).submatrix ρ id :=
    congrArg (fun A ↦ A.submatrix ρ id) hε_repr
  have h_pairing : (1 : GL (Fin r) (𝔸f E)).valᴴ * (finAdeleMatrix (eᴴ * S.linkMetric * y) * v.val) =
      (finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w).submatrix ρ id := by
    rw [h_forms, he_repr, Units.val_one, conjTranspose_one, Matrix.one_mul]
    rfl
  have h_gram : eᴴ * S.linkMetric * e =
      ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).submatrix
        (zFormIndex ∘ ρ) (zFormIndex ∘ ρ) :=
    congrArg (fun A ↦ A.submatrix ρ ρ) (gram_linkVectorPairs γ)
  have h_index :
      IsUnit ((finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w).submatrix ρ id).det →
      x ≤ genIndex ((finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * w).submatrix ρ id).det :=
    h_lift.le_genIndex_det_zRowBlockDiagonal hs h_term hx
      fun h_ne ↦ hρ_inj.bijective_of_nat_card_le (by simp [hr_eq h_ne])
  rw [← h_pairing] at h_index
  set D : ℝ := |(Algebra.norm ℚ (eᴴ * S.linkMetric * e).det : ℝ)| with hD
  have h_liouville : x ^ 2 ≤ S.linkDiscSq y v * D := by
    have h_det : (eᴴ * S.linkMetric * y).det ≠ 0 := by rwa [he_repr]
    refine (liouville_gram linkMetric_posDef e y 1 v h_det x.cast_nonneg h_index).trans_eq ?_
    rw [Units.val_one, det_one, map_one, linkDiscSq]
    ring
  have h_minor : D * S.minorNorm j γ ^ 2 ≤
      (S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ) ^ 2 := by
    rw [hD, h_gram]
    exact h_cell.abs_norm_minor_gram_linkVectors_mul_le hr_le (zFormIndex_injective.comp hρ_inj)
  have h_nonneg : 0 ≤ S.linkDiscSq y v := by
    unfold linkDiscSq
    positivity
  grw [h_liouville, mul_assoc, h_minor]

/-- Let `V` be a subspace of `X₀` and let `Λ` be the lattice of the class `c`. Let the frame be
`e₁, …, e_ϱ, z`, with isotropic part `A` spanned by `e₁, …, e_ϱ`, and let
`k = S.translateByClassReps c c' γ`. The index of `Λ ∩ V ∩ L_γ` in the saturated lattice `Λ ∩ V`
(`saturatedLattice`) is read on the products with the image of the frame under `k`. It is the index,
in the module of the products of vectors of `Λ ∩ V` with this image, of those products that are `M`
times the products of a vector of `Λ ∩ A`. -/
lemma submoduleIndex_termLattice (V : Submodule E (𝔰.κ → E)) :
    submoduleIndex (S.termLattice c c' γ) (saturatedLattice (S.gram_classCoordX₀ c) V) =
      sublatticeIndex (S.gram_classCoordX₀ c) V
        ((frameMiddle (S.translateByClassReps c c' γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)))ᴴ
          *
          S.latticeMiddle (𝔸f E))
        (S.ideleM • colLattice (Ô E)
          (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram
            (S.translateByClassReps c c' γ)))ᴴ) := by
  rw [termLattice, classLatticeX₀, submoduleIndex_inf_comap _ (saturatedLattice_le _ V),
    sublatticeIndex, saturatedLattice, colLattice, colLattice, colLattice, ← Submodule.map_comp,
    ← Matrix.mul_assoc _ (S.classCoordX₀ c), mulVecLin_mul _ (sublatticeBasis _ V).val]
  rfl

omit [HasPrimitiveRoot5040 E] in
/-- Let the columns of `m` be pairs of vectors of `X₀ ⊕ E z` on which both `z`-forms, the products
with `z` on the two halves, vanish. Then the first half of any adelic combination `m a` of them
lies in `X₀`: its `z`-coordinate is zero. -/
lemma toRows₁_mul_eq_fromRows_zero {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    (hm_forms : zRowBlockDiagonal (S.ratMiddle E) * m = 0) (a : Matrix τ τ (𝔸f E)) :
    (finAdeleMatrix m * a).toRows₁ = fromRows (finAdeleMatrix m.toRows₁.toRows₁ * a) 0 := by
  simp_all [← ext_iff, Matrix.mul_apply, middleGram, Nat.Prime.ne_zero]

omit [HasPrimitiveRoot5040 E] in
/-- Let the columns of `m` lie in the link of `γ`, and let both `z`-forms vanish on them. Their Gram
matrix for `S.linkMetric` is the standard Gram matrix of their parts in `X₀`. -/
lemma gram_linkMetric_eq_gram_toRows₁ {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
    (hm_link : colSpan m ≤ link γ) (hm_forms : zRowBlockDiagonal (S.ratMiddle E) * m = 0) :
    mᴴ * S.linkMetric * m = m.toRows₁.toRows₁ᴴ * m.toRows₁.toRows₁ := by
  -- The two halves of `m` have equal Gram matrices and no `z`-coordinates, and `S.linkMetric` is
  -- the mean of the forms on the two halves where the `z`-forms vanish.
  classical
  have h_isotropic : mᴴ * S.linkForm * m = 0 := gram_linkForm_eq_zero_of_le_link hm_link hm_link
  simp_all [← ext_iff, linkMetric, Matrix.mul_apply, middleGram, add_neg_eq_zero, ← two_mul,
    Nat.Prime.ne_zero, Matrix.one_apply, Matrix.mul_add, Matrix.add_mul]

end

/-- **The part in `X₀`.** Let `m` have a left inverse. Let its columns span a subspace of `link γ`
on which both `z`-forms vanish: `zRowBlockDiagonal (S.ratMiddle E) * m = 0`, the rows indexed by `z`
in each copy. Let `p = m.toRows₁.toRows₁` be the parts in `X₀`. Let the lattice with basis `m a` lie
in `L⁺_γ` (`HasLevelLifts`): it has integral lifts whose part in `A` is divisible by the level `M`.
Let `V` be the span of the columns of `p`. Let `L` be the intersection of `saturatedLattice` of `V`
with `L_γ = S.termLattice c c' γ`. Then `r = finrank E V`, and `L` is a lattice of rank `r`. Its
squared discriminant is at most `S.linkDiscSq m a`, the squared discriminant of `m a`, as `L`
contains the columns of `p a`. -/
lemma HasLevelLifts.discriminant_sq_le {c : S.Classes} {γ : S.G E} {r : ℕ}
    {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) E} (hm : HasLeftInv m)
    (hm_link : colSpan m ≤ link γ) (hm_forms : zRowBlockDiagonal (S.ratMiddle E) * m = 0)
    {a : GL (Fin r) (𝔸f E)} (h_lift : HasLevelLifts c γ (finAdeleMatrix m * a.val))
    (c' : S.Classes) :
    let V : Submodule E (𝔰.κ → E) := colSpan m.toRows₁.toRows₁
    let L : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
      saturatedLattice (S.gram_classCoordX₀ c) V ⊓ S.termLattice c c' γ
    r = finrank E V ∧
      IsLatticeOfRank (finrank E V) L ∧
      discriminant (finrank E V) L ^ 2 ≤ S.linkDiscSq m a := by
  -- The integral lifts `n` of `m a` show that the columns of `p a` lie in `L`. So `L` has finite
  -- index in the saturated lattice of `V`, and its discriminant is at most that of `p a`.
  intro V L
  let p : Matrix 𝔰.κ (Fin r) E := m.toRows₁.toRows₁
  have h_gram : mᴴ * S.linkMetric * m = pᴴ * p := gram_linkMetric_eq_gram_toRows₁ hm_link hm_forms
  have h_det : (pᴴ * p).det ≠ 0 := by
    rw [← h_gram]
    exact det_gram_linkMetric_ne_zero hm
  have hp_inv : HasLeftInv p := ⟨(pᴴ * p)⁻¹ * pᴴ, by simp [h_det, Matrix.mul_assoc]⟩
  have h_rank : r = finrank E V := by simpa using card_eq_finrank_colSpan hp_inv
  have h_disc : S.linkDiscSq m a =
      genIndex (finAdeleMatrix (pᴴ * p)).det * genIndex a.val.det ^ 2 := by
    simp [← genIndex_algebraMap, RingHom.map_det, linkDiscSq, h_gram]
  obtain ⟨ρ, _, t, w, h_orth, hn_int, hn_level, h_eq⟩ := h_lift
  set n : Matrix 𝔰.BesselIndex (Fin r) (𝔸f E) := S.classCoord c * finAdeleMatrix t * w
  let k : S.GFin := S.translateByClassReps c c' γ
  let T : 𝔰.Form (𝔸f E) := S.latticeMiddle (𝔸f E)
  have hn_z : zRowBlockDiagonal T * linkMatrix k * n =
      finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) * (finAdeleMatrix m * a.val) := by
    rw [← h_eq]
    exact zRowBlockDiagonal_mul_linkMatrix_mul_classCoord c c' γ t w
  have hn_orth : (isotropicFramePair k)ᴴ * T.splitGram * n = 0 :=
    isotropicFramePair_mul_classCoord_eq_zero c c' h_orth w
  let Y : Matrix (Fin (𝔰.ϱ + 1)) 𝔰.MiddleIndex (𝔸f E) :=
    (frameMiddle (k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)))ᴴ * T
  have h_middle : n.toRows₂.toRows₁ = S.classCoordX₀ c * (finAdeleMatrix p * a.val) := by
    apply toRows_classCoord_mul (γ := γ)
    rw [h_eq]
    exact toRows₁_mul_eq_fromRows_zero hm_forms a.val
  have h_int : IsIntMatrix (Ô E) (S.classCoordX₀ c * (finAdeleMatrix p * a.val)) := by
    rw [← h_middle]
    exact fun i ↦ hn_int (.inr (.inl i))
  -- `n` is orthogonal to both frames, so the products of its middle part with the frame of `γ` are
  -- those of its part in `A`, up to sign, and this part is divisible by `M`.
  have hn_forms : zRowBlockDiagonal T * linkMatrix k * n = 0 := by
    rw [hn_z]
    simp [← Matrix.mul_assoc, ← Matrix.map_mul, hm_forms]
  have h_products : (isotropicRows (T.frameGram k))ᴴ * -n.toRows₁ = Y * n.toRows₂.toRows₁ :=
    isotropicRows_conjTranspose_mul_eq hn_orth hn_forms
  have h_mem (i : Fin r) : (Y * (S.classCoordX₀ c * (finAdeleMatrix p * a.val))).col i ∈
      S.ideleM • colLattice (Ô E) (isotropicRows (T.frameGram k))ᴴ := by
    let u : Fin 𝔰.ϱ → 𝔸f E := -(S.ideleM⁻¹ • n.toRows₁.col i)
    have hu_mem : (isotropicRows (T.frameGram k))ᴴ *ᵥ u ∈ colLattice (Ô E)
      (isotropicRows (T.frameGram k))ᴴ :=
      ⟨u, fun b ↦ hn_level.neg b i, rfl⟩
    have h_col : S.ideleM • ((isotropicRows (T.frameGram k))ᴴ *ᵥ u) =
        ((isotropicRows (T.frameGram k))ᴴ * -n.toRows₁).col i := by
      rw [← mulVec_smul, smul_neg, smul_inv_smul]
      rfl
    rw [← h_middle, ← h_products, ← h_col]
    exact smul_mem_pointwise_smul _ _ _ hu_mem
  -- `L` has finite index in the saturated lattice `Λ` of `V`.
  let Λ : Submodule (Ô E) (𝔰.κ → 𝔸f E) := saturatedLattice (S.gram_classCoordX₀ c) V
  have h_index : submoduleIndex L Λ = sublatticeIndex (S.gram_classCoordX₀ c) V Y
      (S.ideleM • colLattice (Ô E) (isotropicRows (T.frameGram k))ᴴ) := by
    rw [submoduleIndex_inf_of_le le_rfl, submoduleIndex_termLattice]
  obtain ⟨h_le, -, h_finite⟩ :
      (sublatticeDiscriminant (S.gram_classCoordX₀ c) V * submoduleIndex L Λ) ^ 2 ≤ S.linkDiscSq m a
        ∧
        0 < sublatticeDiscriminant (S.gram_classCoordX₀ c) V ∧ 1 ≤ submoduleIndex L Λ := by
    rw [h_index, h_disc]
    exact sublatticeDiscriminant_mul_index_sq_le (S.gram_classCoordX₀ c) V h_rank.symm le_rfl h_det
      a
      h_int Y h_mem
  obtain ⟨h_lattice, h_disc_eq⟩ : IsLatticeOfRank (finrank E V) L ∧
      discriminant (finrank E V) L = discriminant (finrank E V) Λ * submoduleIndex L Λ :=
    (isLatticeOfRank_saturatedLattice _ V).of_le_and_discriminant_eq_mul_index inf_le_left
      (Nat.one_le_iff_ne_zero.1 h_finite)
  rw [h_disc_eq, discriminant_saturatedLattice]
  exact ⟨h_rank, h_lattice, h_le⟩

variable (S) in
/-- A splitting of the link of `γ` along its intersection with the link of `γ'`, with a complement
of rank `i` and a lattice in it whose vectors have integral lifts modulo the intersection. The
discriminant of this lattice, times `x`, the torsion index of `γ` and the discriminant of
`S.commonPart`, the part of `L_γ` common to the two links, is at most the gauge
`𝗀* = S.levelGauge j c c' γ`. -/
structure LinkSplitting (c c' : S.Classes) (j : Fin (𝔰.ϱ + 2)) (x : ℕ) (γ γ' : S.G E) (i : ℕ) where
  /-- The index set of a family that spans the intersection of the links. -/
  CommonIndex : Type
  [fintypeCommonIndex : Fintype CommonIndex]
  /-- A family that spans the intersection of the links. -/
  commonCols : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) CommonIndex E
  /-- A basis of a complement of the intersection in the link of `γ`. -/
  complCols : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E
  /-- The lattice in the complement has the basis `complCols * complLattice`. -/
  complLattice : GL (Fin i) (𝔸f E)
  /-- The coefficients of the vectors of the intersection that are added to the basis vectors. -/
  complShear : Matrix CommonIndex (Fin i) (𝔸f E)
  /-- The columns of `commonCols` span the intersection of the links. -/
  colSpan_common : colSpan commonCols = link γ ⊓ link γ'
  /-- The complement lies in the link of `γ`. -/
  colSpan_compl_le : colSpan complCols ≤ link γ
  /-- The columns of `complCols` are independent modulo the intersection. -/
  eq_zero_of_mulVec_mem : ∀ t : Fin i → E, complCols *ᵥ t ∈ link γ ⊓ link γ' → t = 0
  /-- The intersection and the complement span the link of `γ`. -/
  colSpan_fromCols : colSpan (fromCols commonCols complCols) = link γ
  /-- The basis vectors, moved along the intersection by `complShear`, have integral lifts. -/
  hasIntegralLifts :
    HasIntegralLifts c γ
      (finAdeleMatrix commonCols * complShear + finAdeleMatrix complCols * complLattice.val)
  /-- The part of `L_γ` common to the two links is a full lattice in `commonLink γ γ'`. -/
  isLatticeOfRank_commonPart :
    IsLatticeOfRank (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ')
  /-- The bound by the gauge, squared. -/
  discriminant_sq_mul_le :
    (S.torsionIndex (S.translateByClassReps c c' γ) *
        discriminant (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ') * x) ^ 2 *
      S.linkDiscSq complCols complLattice ≤ S.levelGauge j c c' γ ^ 2

section

omit [HasPrimitiveRoot5040 E]

/-- Let `γ` have cell rank `j ≤ ϱ + 1` (`S.HasCellRank`). The dimension of the intersection of the
links of `γ` and `γ'` exceeds that of `commonLink γ γ'`, the vectors of `X₀` that both links send
to one vector of `X₀`, by at most `2`, and by at most `1` unless `j = ϱ + 1`. -/
lemma HasCellRank.finrank_link_inf_le {γ : S.G E} {j : Fin (𝔰.ϱ + 2)}
    (h_cell : S.HasCellRank j γ) (γ' : S.G E) :
    finrank E ↥(link γ ⊓ link γ') ≤ finrank E (commonLink γ γ') + (1 + (j - 𝔰.ϱ)) := by
  have h_linked : finrank E (linkedX₀ γ) + (j - 𝔰.ϱ) = 𝔰.k := h_cell.finrank_linkedX₀_add_sub
  have h_corank : finrank E (linkedX₀ γ) + finrank E ↥(link γ ⊓ link γ') ≤
      finrank E (commonLink γ γ') + (𝔰.k + 1) := finrank_linkedX₀_add_finrank_inf_le γ γ'
  omega

/-- Let `γ` have the top cell rank `j = ϱ + 1`, and let the links of `γ` and `γ'` be equal, that is,
of corank `S.linkCorank γ γ' = 0`. Then the dimension of their intersection exceeds by `2` that of
`commonLink γ γ'`, the vectors of `X₀` that both links send to one vector of `X₀`. -/
lemma HasCellRank.finrank_link_inf_eq_add_two {γ γ' : S.G E} {j : Fin (𝔰.ϱ + 2)}
    (h_cell : S.HasCellRank j γ) (h_top : 𝔰.ϱ < j) (h_corank : S.linkCorank γ γ' = 0) :
    finrank E ↥(link γ ⊓ link γ') = finrank E (commonLink γ γ') + 2 := by
  have hj : j - 𝔰.ϱ = 1 := by omega
  have h_linked : finrank E (linkedX₀ γ) + (j - 𝔰.ϱ) = 𝔰.k := h_cell.finrank_linkedX₀_add_sub
  have h_common : finrank E (commonLink γ γ') ≤ finrank E (linkedX₀ γ) :=
    finrank_mono ((commonLink_le_linkedX₀_inf γ γ').trans inf_le_left)
  have h_le : finrank E ↥(link γ ⊓ link γ') ≤ finrank E (commonLink γ γ') + (1 + (j - 𝔰.ϱ)) :=
    h_cell.finrank_link_inf_le γ'
  rw [linkCorank] at h_corank
  omega

omit [CMType E] in
/-- Let `y` extend `x` to a basis of `L` by `r` columns in the kernel of `A` (`IsKernelExtension`).
Then the numbers of columns of `x` and `y` add up to the dimension of `L`. -/
lemma IsKernelExtension.card_add_eq_finrank [Fintype τ] {P : Type} [Fintype P] [DecidableEq τ]
    {A : Matrix τ P E} {x : Matrix P τ E} {L : Submodule E (P → E)} {r : ℕ} {y : Matrix P (Fin r) E}
    (h_ext : IsKernelExtension A x L y) : Fintype.card τ + r = finrank E L := by
  rw [← h_ext.colSpan_fromCols, ← card_eq_finrank_colSpan h_ext.hasLeftInv, card_sum,
    Fintype.card_fin]

end

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- **The splitting.** Let `γ` be a term of cell rank `j` over the classes `c`, `c'` with reduction
`s`, where `s` is compatible with the unipotent character (`S.Agrees s`). Let `x` be a natural
number that is at most the norm `S.meetNorm s` of the product of the places with `S.MeetsAt s`, and
that is `1` unless `j = ϱ + 1` and the links of `γ` and `γ'` are equal. Then there is a
`LinkSplitting`, which consists of the following. Its `complCols` are a basis of a complement of the
intersection of the two links in the link of `γ`, of rank `S.linkCorank γ γ'`, the codimension of
the intersection. Its `complLattice` is a lattice in the complement whose basis vectors have
integral lifts modulo the intersection. The part `S.commonPart c c' γ γ'` of the lattice `L_γ` of
the term that is common to the two links is a full lattice in `commonLink γ γ'`. Finally
`(t * d * x) ^ 2 * D ≤ 𝗀* ^ 2`. Here `t` is the torsion index `S.torsionIndex` of the matrix of
`γ` in the bases of the lattices of `c` and `c'`, `d` is the discriminant of the common part, `D` is
the squared discriminant of the lattice in the complement, and the gauge
`𝗀* = S.levelGauge j c c' γ` is a power of the congruence level `M` times `S.minorGauge j c c'
γ / (S.N ^ f * S.minorNorm j γ)` times the larger of `S.termDiscNorm γ` and
`S.N ^ f * S.minorNorm j γ`, with `f` the number of infinite places. -/
theorem nonempty_linkSplitting {c c' : S.Classes} {γ : S.G E} {j : Fin (𝔰.ϱ + 2)} {s : S.ResidueGL}
    {x : ℕ} (hs : S.Agrees s) (h_term : γ ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) (γ' : S.G E) (hx : x ≤ S.meetNorm s)
    (h_top : x ≠ 1 → 𝔰.ϱ < j) (h_corank : x ≠ 1 → S.linkCorank γ γ' = 0) :
    Nonempty (S.LinkSplitting c c' j x γ γ' (S.linkCorank γ γ')) := by
  -- Take a basis of `link γ` in three orthogonal parts: `m` spans the kernel of the two `z`-forms
  -- in the intersection of the links, `m` and `u` span the intersection, and `y` completes them.
  -- The discriminant of the lattice of the link is the product of those of three graded pieces.
  obtain ⟨t, m, hm, hm_span⟩ : ∃ (t : ℕ) (m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin t) E),
      HasLeftInv m ∧ colSpan m = link γ ⊓ link γ' ⊓
        (zRowBlockDiagonal (S.ratMiddle E)).mulVecLin.ker :=
    ⟨_, exists_hasLeftInv_colSpan_eq _⟩
  have hm_link : colSpan m ≤ link γ := hm_span.trans_le (inf_le_left.trans inf_le_left)
  have hm_forms : zRowBlockDiagonal (S.ratMiddle E) * m = 0 :=
    mul_eq_zero_of_colSpan_le_ker (hm_span.trans_le inf_le_right)
  obtain ⟨r, u, hu⟩ : ∃ (r : ℕ) (u : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin r) E),
      IsKernelExtension (mᴴ * S.linkMetric) m (link γ ⊓ link γ') u :=
    exists_isKernelExtension (det_gram_linkMetric_ne_zero hm) (hm_span.trans_le inf_le_left)
  have hmu_span : colSpan (fromCols m u) = link γ ⊓ link γ' := hu.colSpan_fromCols
  obtain ⟨i, y, hy⟩ : ∃ (i : ℕ) (y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E),
      IsKernelExtension ((fromCols m u)ᴴ * S.linkMetric) (fromCols m u) (link γ) y :=
    exists_isKernelExtension (det_gram_linkMetric_ne_zero hu.hasLeftInv)
      (hmu_span.trans_le inf_le_left)
  set k : S.GFin := S.translateByClassReps c c' γ
  obtain ⟨f, hf, hf_disc : S.torsionIndex k ^ 2 * S.linkDiscSq (fromCols (fromCols m u) y) f ≤
      (S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) * S.minorGauge j c c' γ /
        S.N ^ numInfPlaces E) ^ 2⟩ :=
    exists_hasLevelLifts_linkDiscSq_le h_term h_cell hy.hasLeftInv hy.colSpan_fromCols
  obtain ⟨a₁, v, z, ha₁, hv, h_split₂ : S.linkDiscSq (fromCols m u) a₁ * S.linkDiscSq y v =
      S.linkDiscSq (fromCols (fromCols m u) y) f⟩ := hf.exists_orthogonal_split hy.mul_eq_zero
  obtain ⟨a, v₀, z₀, ha, hv₀, h_split₁ : S.linkDiscSq m a * S.linkDiscSq u v₀ =
      S.linkDiscSq (fromCols m u) a₁⟩ := ha₁.exists_orthogonal_split hu.mul_eq_zero
  -- The part `m` is compared with `S.commonPart`.
  have h_common : colSpan m.toRows₁.toRows₁ = commonLink γ γ' := by
    rw [commonLink, ← hm_span, ← LinearMap.range_comp]
    rfl
  obtain ⟨h_rank₀, h_lattice, hm_disc⟩ : t = finrank E (commonLink γ γ') ∧
      IsLatticeOfRank (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ') ∧
      discriminant (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ') ^ 2 ≤
        S.linkDiscSq m a := by
    rw [commonPart, ← h_common]
    exact ha.discriminant_sq_le hm hm_link hm_forms c'
  have h_rank₁ : finrank E (commonLink γ γ') + r = finrank E ↥(link γ ⊓ link γ') := by
    simpa [← h_rank₀] using hu.card_add_eq_finrank
  have h_rank₂ : t + r + i = 𝔰.k + 1 := by simpa [finrank_link] using hy.card_add_eq_finrank
  obtain rfl : i = S.linkCorank γ γ' := by
    rw [linkCorank]
    omega
  -- The part `u` has rank `r ≤ 2`, and the two `z`-forms are injective on its span.
  have hr_le : r ≤ 1 + (j - 𝔰.ϱ) :=
    Nat.le_of_add_le_add_left (h_rank₁.trans_le (h_cell.finrank_link_inf_le γ'))
  have hr_eq (hx_ne : x ≠ 1) : r = 2 := Nat.add_left_cancel
    (h_rank₁.trans (h_cell.finrank_link_inf_eq_add_two (h_top hx_ne) (h_corank hx_ne)))
  have hu_inv : HasLeftInv (zRowBlockDiagonal (S.ratMiddle E) * u) := .of_ker_le_bot fun w hw ↦
    hu.eq_zero_of_mulVec_mem w (hm_span.ge ⟨hu.colSpan_le ⟨w, rfl⟩, by simpa using hw⟩)
  set G : ℝ := S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ
  have hu_forms : finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E)) *
      (finAdeleMatrix m * z₀ + finAdeleMatrix u * v₀.val) =
        finAdeleMatrix (zRowBlockDiagonal (S.ratMiddle E) * u) * v₀.val := by
    simp [← Matrix.mul_assoc, ← Matrix.map_mul, hm_forms, Matrix.mul_add]
  have hu_disc : x ^ 2 * S.minorNorm j γ ^ 2 ≤ S.linkDiscSq u v₀ * G ^ 2 :=
    minorNorm_sq_le_linkDiscSq_mul hs h_term h_cell hx hr_le hr_eq
      (hu.colSpan_le.trans inf_le_left) hu_inv v₀ hv₀.hasIntegralLifts hu_forms
  refine ⟨{
    CommonIndex := Fin t ⊕ Fin r
    commonCols := fromCols m u
    complCols := y
    complLattice := v
    complShear := z
    colSpan_common := hmu_span
    colSpan_compl_le := hy.colSpan_le
    eq_zero_of_mulVec_mem := fun w hw ↦ hy.eq_zero_of_mulVec_mem w (hmu_span.ge hw)
    colSpan_fromCols := hy.colSpan_fromCols
    hasIntegralLifts := hv.hasIntegralLifts
    isLatticeOfRank_commonPart := h_lattice
    discriminant_sq_mul_le := le_of_mul_le_mul_right ?_ (pow_pos h_cell.minorNorm_pos 2) }⟩
  have hN : (S.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
  calc (S.torsionIndex k *
          discriminant (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ') * x) ^ 2 *
        S.linkDiscSq y v * S.minorNorm j γ ^ 2
    _ = discriminant (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ') ^ 2 *
        S.torsionIndex k ^ 2 * S.linkDiscSq y v * (x ^ 2 * S.minorNorm j γ ^ 2) := by ring
    _ ≤ S.linkDiscSq m a * S.torsionIndex k ^ 2 * S.linkDiscSq y v *
        (S.linkDiscSq u v₀ * G ^ 2) := by
      have hm_nonneg : 0 ≤ S.linkDiscSq m a := (sq_nonneg _).trans hm_disc
      have hy_nonneg : 0 ≤ S.linkDiscSq y v := mul_nonneg (abs_nonneg _) (sq_nonneg _)
      gcongr
    _ = S.torsionIndex k ^ 2 * S.linkDiscSq ((m.fromCols u).fromCols y) f * G ^ 2 := by
      rw [← h_split₂, ← h_split₁]
      ring
    _ ≤ (S.M ^ (2 * min 𝔰.ϱ j * numInfPlaces E) * S.minorGauge j c c' γ /
        S.N ^ numInfPlaces E) ^ 2 * G ^ 2 := by gcongr
    _ = S.levelGauge j c c' γ ^ 2 * S.minorNorm j γ ^ 2 := by
      simp only [levelGauge, h_cell.maxGauge_eq, h_cell.minorGauge_eq, G]
      field_simp

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` and `γ'` be terms over the classes `c`, `c'` with the same reduction `s` modulo the
level `M = S.M`. Let `w` and `w'` have integral lifts (`HasIntegralLifts`): their columns are the
images, in the links of `γ` and `γ'`, of vectors of the lattice of `c`. Then the products of the
columns of `w` with those of `w'` for the form `S.linkForm / M` are integral adeles. Here
`S.linkForm = diag(T, -T)` on two copies of `X₀ ⊕ E z`, of Gram matrix `T`. -/
lemma HasIntegralLifts.isIntMatrix_linkForm {c c' : S.Classes} {s : S.ResidueGL} {γ γ' : S.G E}
    {σ : Type} [Fintype σ] {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ (𝔸f E)}
    {w' : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ (𝔸f E)} (h_lift : HasIntegralLifts c γ w)
    (hγ : γ ∈ S.termsOver c s c') (hγ' : γ' ∈ S.termsOver c s c')
    (h_lift' : HasIntegralLifts c γ' w') :
    IsIntMatrix (Ô E) (wᴴ * finAdeleMatrix ((S.M⁻¹ : E) • S.linkForm) * w') := by
  -- The matrix `k` of `δ = γ γ'⁻¹` in the basis of the lattice is congruent to `1` modulo `M`. The
  -- pairing is `-nᴴ J (k - 1) n' / M` for the integral lifts `n`, `n'` of `w`, `w'` and the Gram
  -- matrix `J` of the lattice.
  classical
  obtain ⟨ρ, _, t, u, ht_orth, hn_int, rfl⟩ := h_lift
  obtain ⟨ρ', _, t', u', ht'_orth, hn'_int, rfl⟩ := h_lift'
  set n : Matrix 𝔰.BesselIndex τ (𝔸f E) := S.classCoord c * finAdeleMatrix t * u with hn
  set n' : Matrix 𝔰.BesselIndex σ (𝔸f E) := S.classCoord c * finAdeleMatrix t' * u' with hn'
  let δ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := (γ * γ'⁻¹ : S.G E)
  let k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := S.translateByClassReps c c (γ * γ'⁻¹)
  let J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := (S.latticeMiddle (𝔸f E)).splitGram
  have hJ_int : IsIntMatrix (Ô E) J := S.isUnimodular_latticeMiddle.splitGram.isIntMatrix
  have hk_congr : IsIntMatrix (Ô E) (S.ideleM⁻¹ • (k - 1)) := by
    have h_one : γ * γ'⁻¹ ∈ S.termsOver c 1 c := by
      simpa using New.Filling.termsOver.mul hγ (New.Filling.termsOver.inv hγ')
    have h_level : S.translateByClassReps c c (γ * γ'⁻¹) ∈ unitaryLevel (Ô E) S.ideleM J :=
      S.principalLevel_eq_unitaryLevel.le h_one
    exact h_level.right
  -- The pairing of the rational vectors, over `E`.
  have h_rat : (linkMatrix γ * t)ᴴ * ((S.M⁻¹ : E) • S.linkForm) * (linkMatrix γ' * t') =
      (S.M⁻¹ : E) • (tᴴ * S.ratGram * t') - (S.M⁻¹ : E) • (tᴴ * S.ratGram * (δ * t')) := by
    simpa [δ, fromBlocks_smul] using gram_linkMatrix_mul ht_orth ht'_orth (S.M⁻¹ : E) (S.M⁻¹ : E)
  -- `S.classCoord c` carries `S.ratGram` to `J` and conjugates `δ` to `k`.
  have h_gram (y : Matrix 𝔰.BesselIndex ρ' E) :
      uᴴ * finAdeleMatrix (tᴴ * S.ratGram * y) * u' =
        nᴴ * J * (S.classCoord c * finAdeleMatrix y * u') := by
    rw [← classCoord_gram c, hn]
    simp only [J, conjTranspose_mul, Matrix.mul_assoc]
  have h_conj : S.classCoord c * finAdeleMatrix δ = k * S.classCoord c := by
    have hk_eq : k = S.classCoord c * finAdeleMatrix δ * (classBasis c).val :=
      congrArg Units.val (coe_translateByClassReps c c (γ * γ'⁻¹))
    rw [hk_eq, classCoord, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have h_move : S.classCoord c * finAdeleMatrix (δ * t') * u' = k * n' := by
    rw [finAdeleMatrix, Matrix.map_mul, ← Matrix.mul_assoc, h_conj, hn']
    simp only [Matrix.mul_assoc]
  have hM_inv : ((S.M⁻¹ : E) : 𝔸f E) = S.ideleM⁻¹.val := by simp [ideleM]
  have h_pairing :
      (finAdeleMatrix (linkMatrix γ * t) * u)ᴴ * finAdeleMatrix ((S.M⁻¹ : E) • S.linkForm) *
          (finAdeleMatrix (linkMatrix γ' * t') * u') =
        -(nᴴ * J * (S.ideleM⁻¹ • (k - 1) * n')) :=
    calc (finAdeleMatrix (linkMatrix γ * t) * u)ᴴ * finAdeleMatrix ((S.M⁻¹ : E) • S.linkForm) *
          (finAdeleMatrix (linkMatrix γ' * t') * u')
      _ = uᴴ * finAdeleMatrix
          ((linkMatrix γ * t)ᴴ * ((S.M⁻¹ : E) • S.linkForm) * (linkMatrix γ' * t')) * u' := by
        simp only [conjTranspose_mul, Matrix.map_mul, finAdeleMatrix_conjTranspose,
          Matrix.mul_assoc]
      _ = S.ideleM⁻¹.val • (uᴴ * finAdeleMatrix (tᴴ * S.ratGram * t') * u') -
          S.ideleM⁻¹.val • (uᴴ * finAdeleMatrix (tᴴ * S.ratGram * (δ * t')) * u') := by
        rw [h_rat, ← hM_inv]
        simp [Matrix.map_sub, Matrix.mul_sub, Matrix.sub_mul]
      _ = S.ideleM⁻¹.val • (nᴴ * J * n') - S.ideleM⁻¹.val • (nᴴ * J * (k * n')) := by
        rw [h_gram t', h_gram (δ * t'), h_move]
      _ = -(nᴴ * J * (S.ideleM⁻¹ • (k - 1) * n')) := by
        simp [Units.smul_def, smul_sub, Matrix.mul_sub, Matrix.sub_mul]
  rw [h_pairing]
  exact ((hn_int.conjTranspose.mul hJ_int).mul (hk_congr.mul hn'_int)).neg

end New.Filling

end GrhPort0

-- New.Spanning.RemainingTerms.Gain
section GrhPort1

/-!
# The gain: a discriminant bound for the common lattice of two terms over one block

Take two terms `γ`, `γ'` over one block `(c, s, c')` whose `s` agrees. The square of the
discriminant of their common lattice `L₁₂` is at most the product of their values of `S.levelGauge`,
divided by a power of `M / 2` if the links differ, and by the square of the norm of the places at
which `s` meets if the links are equal and `S.termDisc` does not vanish
(`New.Filling.pairDiscriminant_sq_le`). A block is a pair of classes `c`, `c'` with an element `s`
of the finite group `S.ResidueGL`. The element `s` agrees if the character `S.unipotentChar` takes
the same value on any two integral unipotents `u`, `u'` whose reductions satisfy `ū s = s ū'`.

The proof descends from the lattice `L⁺_γ` of each link in three steps.

* The congruence (`New.Filling.LinkSplitting.one_le_mul_linkDiscSq`): passing to the intersection of
  the two links gains a power of `M / 2`, as `γ γ'⁻¹` is `1` modulo `M` on `Λ`.
* The cut (`New.Filling.nonempty_linkSplitting`): passing to `commonLink γ γ'`, the vectors of `X₀`
  that both links send to one vector of `X₀`. This gives
  `New.Filling.torsionIndex_mul_discriminant_commonPart_le`, a bound for the parts `S.commonPart` of
  the lattices of the two terms, with the torsion indices saved.
* The index (`New.Filling.submoduleIndex_pairLattice_dvd_torsionIndex`): passing to `L₁₂` costs at
  most the torsion index of the other term.

Here `A` is the span of `e₁, …, e_ϱ`, `Λ` is the lattice of the class `c`, `M` is the level and
`L_γ = S.termLattice c c' γ`. The lattice `L⁺_γ` consists of the vectors of the link of `γ` with an
integral lift whose part in `A` is divisible by `M` (`New.Filling.HasLevelLifts`). The space `X₀`
and the line `E z` make up the middle space of the frame, and `X₀ ⊥ E z⁺` is positive definite, with
`z⁺` of norm `S.N`. The torsion index of `γ` is `S.torsionIndex (S.translateByClassReps c c' γ)`.

Notions from other files:
* `link γ`: the pairs of classes in `A^⊥ / A` of `t` and `γ⁻¹ t`, for `t` orthogonal to `A + γ A`.
* `linkIsometry γ`: the isometry `Υ_γ` of `X₀ ⊥ E z⁺` that the link of `γ` determines.
* `S.termsOver c s c'`: the rational `γ` with `h_c⁻¹ γ h_c'` in the stabilizer of the lattice and
  reducing to `s`; this product is `S.translateByClassReps c c' γ`.
* `S.HasCellRank j γ`: `γ` has cell rank `j ≤ ϱ + 1`, the top one exactly if `S.termDisc γ ≠ 0`.
* `S.levelGauge j c c' γ`: the gauge `𝗀*` of the term, a positive real bound for discriminants.
-/

namespace New.Filling

open NumberField Matrix Module Pointwise ComplexOrder

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰}
  {j j' : Fin (𝔰.ϱ + 2)} {c c' : S.Classes} {γ γ' : S.G E} {s : S.ResidueGL} {x : ℕ}

/-! ### Ranks -/

omit [HasPrimitiveRoot5040 E] in
lemma commonLink_comm : commonLink γ γ' = commonLink γ' γ := by
  rw [commonLink, commonLink, inf_comm (link γ')]

omit [HasPrimitiveRoot5040 E] in
lemma linkCorank_comm : S.linkCorank γ γ' = S.linkCorank γ' γ := by
  rw [linkCorank, linkCorank, inf_comm]

omit [HasPrimitiveRoot5040 E] in
/-- The corank `S.linkCorank γ γ'`, the codimension of the intersection of the links of `γ` and
`γ'` in each of them, vanishes exactly if the links are equal. -/
lemma linkCorank_eq_zero_iff : S.linkCorank γ γ' = 0 ↔ link γ = link γ' := by
  rw [linkCorank, Nat.sub_eq_zero_iff_le]
  refine ⟨fun h_le ↦ ?_, fun h_link ↦ by rw [← h_link, inf_idem, finrank_link]⟩
  have h_left : link γ ⊓ link γ' = link γ :=
    Submodule.eq_of_le_of_finrank_le inf_le_left ((finrank_link γ).trans_le h_le)
  have h_right : link γ ⊓ link γ' = link γ' :=
    Submodule.eq_of_le_of_finrank_le inf_le_right ((finrank_link γ').trans_le h_le)
  exact h_left.symm.trans h_right

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` have cell rank `j`. The codimension in `X₀` of `commonLink γ γ'`, the space of the
vectors that both links send to one vector of `X₀`, is at most `c⁺ + (j - ϱ)`. Here
`c⁺ = S.linkCorank γ γ'` is the codimension of the intersection of the links in each of them, and
the natural number `j - ϱ` is `1` at the top rank and `0` below. -/
lemma le_finrank_commonLink_add (h_cell : S.HasCellRank j γ) (γ' : S.G E) :
    𝔰.k ≤ finrank E (commonLink γ γ') + S.linkCorank γ γ' + (j - 𝔰.ϱ) := by
  have h_linked : finrank E (linkedX₀ γ) + (j - 𝔰.ϱ) = 𝔰.k := h_cell.finrank_linkedX₀_add_sub
  have h_inf : finrank E (linkedX₀ γ) + finrank E ↥(link γ ⊓ link γ') ≤
      finrank E (commonLink γ γ') + (𝔰.k + 1) := finrank_linkedX₀_add_finrank_inf_le γ γ'
  rw [linkCorank]
  omega

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` and `γ'` have cell ranks and the same link. Then `𝗀 = S.termDisc` vanishes at `γ` if and
only if it vanishes at `γ'`. -/
lemma termDisc_eq_zero_iff_of_link_eq (h_cell : S.HasCellRank j γ) (h_cell' : S.HasCellRank j' γ')
    (h_link : link γ = link γ') : S.termDisc γ = 0 ↔ S.termDisc γ' = 0 := by
  -- The link determines `X₀^γ`, which is `X₀` if `𝗀 = 0` and a hyperplane of `X₀` otherwise.
  have h_linked : linkedX₀ γ = linkedX₀ γ' := by
    rw [linkedX₀, linkedX₀, linkIsometry_eq_iff.2 h_link]
  have h_rank : finrank E (linkedX₀ γ) + (j.val - 𝔰.ϱ) = 𝔰.k := h_cell.finrank_linkedX₀_add_sub
  have h_rank' : finrank E (linkedX₀ γ') + (j'.val - 𝔰.ϱ) = 𝔰.k := h_cell'.finrank_linkedX₀_add_sub
  rw [h_linked] at h_rank
  have h_top : 𝔰.ϱ < j.val ↔ 𝔰.ϱ < j'.val := by omega
  rw [h_cell.lt_iff_termDisc_ne_zero, h_cell'.lt_iff_termDisc_ne_zero] at h_top
  exact not_iff_not.1 h_top

/-! ### The congruence -/

omit [HasPrimitiveRoot5040 E] in
/-- Let `a` have absolute value `r` at every complex embedding of the CM type, and let `f` be the
number of infinite places. Multiplying an `i × i` matrix by `a` multiplies the absolute norm to
`ℚ` of its determinant by `r ^ (2 i f)`. -/
lemma abs_norm_det_smul {i : ℕ} {a : E} {r : ℝ} (ha : ∀ v : InfinitePlace E, ‖Φ v a‖ = r)
    (A : Matrix (Fin i) (Fin i) E) :
    |(Algebra.norm ℚ (a • A).det : ℝ)| =
      r ^ (2 * i * numInfPlaces E) * |(Algebra.norm ℚ A.det : ℝ)| := by
  rw [abs_norm_eq_prod_norm_sq, abs_norm_eq_prod_norm_sq, det_smul]
  simp only [map_mul, map_pow, norm_mul, norm_pow, ha, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

omit [HasPrimitiveRoot5040 E] in
/-- The form of `X₀ ⊥ E z⁺` is positive definite at every complex embedding `Φ w` of the CM type. -/
lemma positiveGram_posDef (w : InfinitePlace E) : (S.positiveGram.map (Φ w)).PosDef := by
  simp [positiveGram, diagonal_map, S.N_prime.pos]

omit [HasPrimitiveRoot5040 E] in
/-- Let `b` and `b'` be `i` columns with the same Gram matrix in `X₀ ⊥ E z⁺`, so that `b' = u b`
for an isometry `u`. Then the absolute norm to `ℚ` of the Gram determinant of `b - b' = (1 - u) b`
is at most `4 ^ (2 i f)` times that of `b`, where `f` is the number of infinite places: at each
place the first is at most `4 ^ i` times the second in modulus. -/
lemma abs_norm_det_gram_sub_le {i : ℕ} {b b' : Matrix 𝔰.MiddleIndex (Fin i) E}
    (h_gram : b'ᴴ * S.positiveGram * b' = bᴴ * S.positiveGram * b) :
    |(Algebra.norm ℚ ((b - b')ᴴ * S.positiveGram * (b - b')).det : ℝ)| ≤
      (2 ^ 2) ^ (2 * i * numInfPlaces E) *
        |(Algebra.norm ℚ (bᴴ * S.positiveGram * b).det : ℝ)| := by
  -- The Gram matrices of `b - b'` and `b + b'` are positive and add up to `4` times that of `b`,
  -- which is `Θ + Θᴴ`. So the determinant of the first is at most `2 ^ i ‖det Θ‖` at each place
  -- (`ostrowski_taussky`).
  let Θ : Matrix (Fin i) (Fin i) E := (2 : E) • (bᴴ * S.positiveGram * b)
  have h_herm : S.positiveGramᴴ = S.positiveGram := by
    ext (a | a) (a' | a') <;> simp [positiveGram, diagonal_apply, eq_comm, apply_ite star]
  have h_sum : Θ + Θᴴ - (b - b')ᴴ * S.positiveGram * (b - b') =
      (b + b')ᴴ * S.positiveGram * (b + b') := by
    simp only [Θ, conjTranspose_mul, conjTranspose_conjTranspose, h_herm,
      conjTranspose_sub, conjTranspose_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul,
      Matrix.mul_add, ← Matrix.mul_assoc, h_gram, two_smul]
    abel
  have h_pos (w : InfinitePlace E) (a : Matrix 𝔰.MiddleIndex (Fin i) E) :
      ((aᴴ * S.positiveGram * a).map (Φ w)).PosSemidef := by
    simpa [map_conjTranspose] using
      (positiveGram_posDef w).posSemidef.conjTranspose_mul_mul_same (a.map (Φ w))
  have h_place (w : InfinitePlace E) :
      ‖Φ w ((b - b')ᴴ * S.positiveGram * (b - b')).det‖ ≤ 2 ^ i * ‖Φ w Θ.det‖ := by
    have h_rest : ((Θ + Θᴴ - (b - b')ᴴ * S.positiveGram * (b - b')).map (Φ w)).PosSemidef := by
      rw [h_sum]
      exact h_pos w (b + b')
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_add _ (map_add _), map_conjTranspose] at h_rest
    simpa [RingHom.map_det] using ostrowski_taussky (h_pos w (b - b')) h_rest
  have h_two (w : InfinitePlace E) : ‖Φ w (2 : E)‖ = 2 := by simp [map_ofNat]
  calc
    _ ≤ 2 ^ (2 * i * numInfPlaces E) * |(Algebra.norm ℚ Θ.det : ℝ)| := by
      rw [abs_norm_eq_prod_norm_sq, abs_norm_eq_prod_norm_sq]
      grw [h_place]
      simp [mul_pow, Finset.prod_mul_distrib, ← pow_mul, mul_comm]
    _ = (2 ^ 2) ^ (2 * i * numInfPlaces E) *
        |(Algebra.norm ℚ (bᴴ * S.positiveGram * b).det : ℝ)| := by
      rw [abs_norm_det_smul h_two, ← mul_assoc, ← mul_pow, sq]

/-- The matrix whose columns are the vectors `y₀ + λ z⁺` of `X₀ ⊥ E z⁺` attached to the columns
`(y₀ + λ' z, y₀' + λ z)` of `y`. -/
def sourceCols {σ : Type} (y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ E) :
    Matrix 𝔰.MiddleIndex σ E :=
  (of fun a : σ ↦ linkSource E 𝔰 (y.col a))ᵀ

omit [HasPrimitiveRoot5040 E] in
/-- The entries of `yᴴ Q y'` are the values of the form with matrix `Q` on the columns of `y` and
`y'`. -/
lemma conjTranspose_mul_mul_apply_eq_dotProduct {m σ : Type} [Fintype m] (Q : Matrix m m E)
    (y y' : Matrix m σ E) (a a' : σ) :
    (yᴴ * Q * y') a a' = star (y.col a) ⬝ᵥ Q *ᵥ y'.col a' := by
  rw [Matrix.mul_assoc]
  rfl

omit [HasPrimitiveRoot5040 E] in
/-- Let `y` be a matrix whose columns span a submodule of `link γ`. Its Gram matrix for
`S.linkMetric`, the positive form on pairs of middle vectors, equals the Gram matrix for
`S.positiveGram` of the vectors `sourceCols y` of `X₀ ⊥ E z⁺`. -/
lemma gram_linkMetric_eq_gram_sourceCols {i : ℕ}
    {y : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E} (hy : colSpan y ≤ link γ) :
    yᴴ * S.linkMetric * y = (sourceCols y)ᴴ * S.positiveGram * sourceCols y := by
  ext a a'
  simp only [conjTranspose_mul_mul_apply_eq_dotProduct]
  exact linkMetric_form_of_mem_link (col_mem_of_colSpan_le hy a) (col_mem_of_colSpan_le hy a')

omit [HasPrimitiveRoot5040 E] in
/-- A pair of middle vectors `(y₀ + λ' z, y₀' + λ z)` has the source `y₀ + λ z⁺` and the target
`y₀' + λ' z⁺` in `X₀ ⊥ E z⁺`. Let the columns of `y` and `y'` lie in the links of `γ` and `γ'`, and
let `Υ_γ b' = Υ_γ' (sourceCols y')`. Then the products of `y` with `y'` for `S.linkForm`, the
difference of the forms on the two middle vectors, are those of `sourceCols y` with
`sourceCols y' - b'` for the form `S.positiveGram`. -/
lemma gram_linkForm_eq_gram_sourceCols_sub {i : ℕ}
    {y y' : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E} (hy : colSpan y ≤ link γ)
    (hy' : colSpan y' ≤ link γ') {b' : Matrix 𝔰.MiddleIndex (Fin i) E}
    (hb' : ∀ l : Fin i, linkIsometry γ (b'.col l) = linkIsometry γ' ((sourceCols y').col l)) :
    yᴴ * S.linkForm * y' = (sourceCols y)ᴴ * S.positiveGram * (sourceCols y' - b') := by
  rw [Matrix.mul_sub]
  ext l l'
  simp only [Matrix.sub_apply, conjTranspose_mul_mul_apply_eq_dotProduct]
  have h_col : (sourceCols y).col l = linkSource E 𝔰 (y.col l) := rfl
  have h_col' : (sourceCols y').col l' = linkSource E 𝔰 (y'.col l') := rfl
  rw [dotProduct_linkForm_mulVec_eq_sub, ← dotProduct_positiveGram_mulVec_linkIsometry γ _
    (b'.col l'), hb', h_col, h_col',
    ← linkIsometry_linkSource (col_mem_of_colSpan_le hy l),
    ← linkIsometry_linkSource (col_mem_of_colSpan_le hy' l')]

/-- Let `y v` and `y' v'` be lattices of rank `i` in the links of `γ` and `γ'`, given by rational
columns and adelic bases. Suppose that `S.linkForm`, the difference of the forms on the two middle
vectors of a pair, pairs `y` with `y'` nondegenerately and the lattices with values in `M Ô`, for
the level `M = S.M`. Then the product of their squared discriminants `S.linkDiscSq` is at least
`(M / 2) ^ (4 i f)`, where `f` is the number of infinite places. -/
lemma one_le_mul_linkDiscSq {i : ℕ} {y y' : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E}
    (hy : colSpan y ≤ link γ) (hy' : colSpan y' ≤ link γ') {v v' : GL (Fin i) (𝔸f E)}
    (h_det : (yᴴ * S.linkForm * y').det ≠ 0)
    (h_int : IsIntMatrix (Ô E)
      (v.valᴴ * (finAdeleMatrix ((S.M⁻¹ : E) • (yᴴ * S.linkForm * y')) * v'.val))) :
    1 ≤ ((2 / S.M : ℝ) ^ (2 * i * numInfPlaces E)) ^ 2 *
      (S.linkDiscSq y v * S.linkDiscSq y' v') := by
  -- Let `a`, `b` be the vectors of `X₀ ⊥ E z⁺` under `y`, `y'`, and `u = Υ_γ⁻¹ Υ_γ'`. The pairing
  -- is that of `a` with `(1 - u) b`, so `a / M` and `(1 - u) b` pair integrally.
  let a : Matrix 𝔰.MiddleIndex (Fin i) E := sourceCols y
  let b : Matrix 𝔰.MiddleIndex (Fin i) E := sourceCols y'
  let ub : Matrix 𝔰.MiddleIndex (Fin i) E :=
    (of fun l : Fin i ↦ (linkIsometry γ).symm (linkIsometry γ' (b.col l)))ᵀ
  have h_ub (l : Fin i) : linkIsometry γ (ub.col l) = linkIsometry γ' (b.col l) :=
    (linkIsometry γ).apply_symm_apply _
  have h_isometry : ubᴴ * S.positiveGram * ub = bᴴ * S.positiveGram * b := by
    ext l l'
    simp only [conjTranspose_mul_mul_apply_eq_dotProduct]
    rw [← dotProduct_positiveGram_mulVec_linkIsometry γ, h_ub, h_ub,
      dotProduct_positiveGram_mulVec_linkIsometry]
  have h_form : yᴴ * S.linkForm * y' = aᴴ * S.positiveGram * (b - ub) :=
    gram_linkForm_eq_gram_sourceCols_sub hy hy' h_ub
  have h_pairing : ((S.M⁻¹ : E) • a)ᴴ * S.positiveGram * (b - ub) =
      (S.M⁻¹ : E) • (yᴴ * S.linkForm * y') := by
    simp [h_form]
  have h_left : ((S.M⁻¹ : E) • a)ᴴ * S.positiveGram * ((S.M⁻¹ : E) • a) =
      (S.M⁻¹ : E) ^ 2 • (aᴴ * S.positiveGram * a) := by
    simp [smul_smul, sq]
  have h_det' : (((S.M⁻¹ : E) • a)ᴴ * S.positiveGram * (b - ub)).det ≠ 0 := by
    rw [h_pairing]
    simpa [Nat.Prime.ne_zero] using h_det
  rw [← h_pairing] at h_int
  -- Liouville's inequality for this integral pairing, with the bounds for the Gram determinants.
  have h_liouville : (1 : ℝ) ^ 2 ≤ genIndex v.val.det ^ 2 *
      (|(Algebra.norm ℚ (((S.M⁻¹ : E) • a)ᴴ * S.positiveGram * ((S.M⁻¹ : E) • a)).det : ℝ)| *
          |(Algebra.norm ℚ ((b - ub)ᴴ * S.positiveGram * (b - ub)).det : ℝ)| *
        genIndex v'.val.det ^ 2) :=
    liouville_gram positiveGram_posDef ((S.M⁻¹ : E) • a) (b - ub) v v' h_det'
      zero_le_one (one_le_genIndex h_int.det_mem)
  have h_scalar (w : InfinitePlace E) : ‖Φ w ((S.M⁻¹ : E) ^ 2)‖ = (S.M : ℝ)⁻¹ ^ 2 := by simp
  rw [linkDiscSq, linkDiscSq, gram_linkMetric_eq_gram_sourceCols hy,
    gram_linkMetric_eq_gram_sourceCols hy']
  calc
    (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
    _ ≤ _ := h_liouville
    _ ≤ genIndex v.val.det ^ 2 * (((S.M : ℝ)⁻¹ ^ 2) ^ (2 * i * numInfPlaces E) *
          |(Algebra.norm ℚ (aᴴ * S.positiveGram * a).det : ℝ)| *
          ((2 ^ 2) ^ (2 * i * numInfPlaces E) *
            |(Algebra.norm ℚ (bᴴ * S.positiveGram * b).det : ℝ)|) *
        genIndex v'.val.det ^ 2) := by
      rw [h_left, abs_norm_det_smul h_scalar]
      gcongr
      exact abs_norm_det_gram_sub_le h_isometry
    _ = _ := by
      simp only [div_eq_mul_inv, mul_pow, ← pow_mul, a, b]
      ring

omit [HasPrimitiveRoot5040 E] in
/-- Let the columns of `m` lie in the link of `γ'` and span the link of `γ` together with those of
`y`. Let the columns of `y'` lie in the link of `γ'` and be independent modulo the intersection of
the links. Then `S.linkForm`, the difference of the forms on the two middle vectors of a pair,
pairs `y` and `y'` nondegenerately. -/
lemma det_conjTranspose_mul_linkForm_mul_ne_zero {ρ : Type} [Fintype ρ] {i : ℕ}
    {m : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) ρ E}
    {y y' : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Fin i) E} (hm : colSpan m ≤ link γ')
    (hmy : colSpan (fromCols m y) = link γ) (hy' : colSpan y' ≤ link γ')
    (hy'_indep : ∀ t : Fin i → E, y' *ᵥ t ∈ link γ' ⊓ link γ → t = 0) :
    (yᴴ * S.linkForm * y').det ≠ 0 := by
  classical
  -- A vector `y' t` orthogonal to `y` is orthogonal to `link γ`, which is its own orthogonal, so it
  -- lies in both links and `t = 0`.
  intro h_zero
  obtain ⟨t, ht_ne, ht⟩ : ∃ t : Fin i → E, t ≠ 0 ∧ (yᴴ * S.linkForm * y') *ᵥ t = 0 :=
    exists_mulVec_eq_zero_iff.2 h_zero
  have h_mem' : y' *ᵥ t ∈ link γ' := hy' ⟨t, rfl⟩
  suffices h_mem : y' *ᵥ t ∈ link γ from ht_ne (hy'_indep t ⟨h_mem', h_mem⟩)
  have h_orth_m : mᴴ *ᵥ S.linkForm *ᵥ y' *ᵥ t = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, gram_linkForm_eq_zero_of_le_link hm hy', zero_mulVec]
  have h_orth_y : yᴴ *ᵥ S.linkForm *ᵥ y' *ᵥ t = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, ht]
  rw [mem_link_iff_orthogonal, ← hmy]
  rintro _ ⟨w, rfl⟩
  rw [mulVecLin_apply, star_mulVec_dotProduct, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    fromRows_mulVec, h_orth_m, h_orth_y]
  simp

omit [HasPrimitiveRoot5040 E] in
/-- Let `a w` and `b w'` be adelic combinations of the rational columns `a` and `b`. Their matrix
of products for the form `r B` is `wᴴ (r aᴴ B b) w'`, with `finAdeleMatrix` the diagonal embedding
of rational matrices into adelic ones. -/
lemma gram_finAdeleMatrix_mul {n σ τ ι : Type} [Fintype n] [Fintype σ] [Fintype τ] (r : E)
    (B : Matrix n n E) (a : Matrix n σ E) (b : Matrix n τ E) (w : Matrix σ ι (𝔸f E))
    (w' : Matrix τ ι (𝔸f E)) :
    (finAdeleMatrix a * w)ᴴ * finAdeleMatrix (r • B) * (finAdeleMatrix b * w') =
      wᴴ * (finAdeleMatrix (r • (aᴴ * B * b)) * w') := by
  simp [finAdeleMatrix_conjTranspose, Matrix.mul_assoc]

/-- **The congruence.** Let `γ`, `γ'` lie in `S.termsOver c s c'`.
`D : S.LinkSplitting c c' j x γ γ' i` splits the link of `γ` into its intersection with the link of
`γ'` and a complement of rank `i` with a lattice. `D'` does the same for `γ'`, with `j'`, `x'`. The
two lattices are paired nondegenerately by `S.linkForm`, the difference of the forms on the two
middle vectors of a pair, with values in `M Ô` for `M = S.M`. So the product of their squared
discriminants `S.linkDiscSq` is at least `(M / 2) ^ (4 i f)`, where `f = numInfPlaces E` is the
number of infinite places. -/
lemma LinkSplitting.one_le_mul_linkDiscSq {x' i : ℕ} (D : S.LinkSplitting c c' j x γ γ' i)
    (D' : S.LinkSplitting c c' j' x' γ' γ i) (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') :
    1 ≤ ((2 / S.M : ℝ) ^ (2 * i * numInfPlaces E)) ^ 2 *
      (S.linkDiscSq D.complCols D.complLattice * S.linkDiscSq D'.complCols D'.complLattice) := by
  classical
  let _ : Fintype D.CommonIndex := D.fintypeCommonIndex
  let _ : Fintype D'.CommonIndex := D'.fintypeCommonIndex
  have h_common : colSpan D.commonCols ≤ link γ' := D.colSpan_common.trans_le inf_le_right
  -- In the pairing of the two lifts the terms along the intersection of the links vanish.
  have h_common_common : D.commonColsᴴ * S.linkForm * D'.commonCols = 0 :=
    gram_linkForm_eq_zero_of_le_link h_common (D'.colSpan_common.trans_le inf_le_left)
  have h_common_compl : D.commonColsᴴ * S.linkForm * D'.complCols = 0 :=
    gram_linkForm_eq_zero_of_le_link h_common D'.colSpan_compl_le
  have h_compl_common : D.complColsᴴ * S.linkForm * D'.commonCols = 0 :=
    gram_linkForm_eq_zero_of_le_link D.colSpan_compl_le (D'.colSpan_common.trans_le inf_le_right)
  refine Filling.one_le_mul_linkDiscSq D.colSpan_compl_le D'.colSpan_compl_le
    (det_conjTranspose_mul_linkForm_mul_ne_zero h_common D.colSpan_fromCols D'.colSpan_compl_le
      D'.eq_zero_of_mulVec_mem) ?_
  have h_pair : IsIntMatrix (Ô E)
      ((finAdeleMatrix D.commonCols * D.complShear +
            finAdeleMatrix D.complCols * D.complLattice.val)ᴴ *
          finAdeleMatrix ((S.M⁻¹ : E) • S.linkForm) *
        (finAdeleMatrix D'.commonCols * D'.complShear +
          finAdeleMatrix D'.complCols * D'.complLattice.val)) :=
    D.hasIntegralLifts.isIntMatrix_linkForm h_over h_over' D'.hasIntegralLifts
  simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, gram_finAdeleMatrix_mul,
    h_common_common, h_common_compl, h_compl_common] at h_pair
  simpa using h_pair

/-! ### The congruence and the cut together -/

/-- If `γ` is a term over `(c, s, c')` (it lies in `S.termsOver c s c'`) and has cell rank `j`, then
its gauge `S.levelGauge j c c' γ` is positive. -/
lemma levelGauge_pos (h_over : γ ∈ S.termsOver c s c') (h_cell : S.HasCellRank j γ) :
    0 < S.levelGauge j c c' γ := by
  have h_gauge : 0 < S.maxGauge j c c' γ := maxGauge_pos h_over h_cell
  have hM : 0 < S.M := Nat.pos_of_ne_zero (by simp [Nat.Prime.ne_zero])
  unfold levelGauge
  positivity

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- **Congruence and cut.** Let `γ`, `γ'` be rational terms over one block. Let `s` agree, let `x`
be at most `S.meetNorm s`, the product of the norms of the places at which `s` meets, and let `j`,
`j'` be the cell ranks of the terms: `S.HasCellRank j γ` puts `γ` in normal form from the index `j`
on, with a nonzero leading minor of order `j` in the products of the frame with its image.

For each term multiply its torsion index `S.torsionIndex`, the index of `Λ ∩ A + k (Λ ∩ A)` in
`Λ ∩ (A + k A)` for `k = S.translateByClassReps c c' γ`, by the discriminant of `S.commonPart`, the
part of its lattice in `commonLink γ γ'`, the subspace of `X₀` common to the two links. The product
of these two numbers is at most `(2 / M) ^ (2 c⁺ f)` times the product of the gauges `S.levelGauge`:
the gauge is the larger of `S.N ^ f * minorNorm` and `termDiscNorm` of the term, divided by its two
isotropic row indices, times `M ^ (2 min(ϱ, j) f)`, `j'` for `γ'`. Here `M = S.M` is the level,
`c⁺ = S.linkCorank γ γ'` is the codimension of the intersection of the links in each and `f` is the
number of infinite places. The bound may be divided by `x ^ 2` if `c⁺ = 0` and `γ` has the top rank
`𝔰.ϱ < j`. -/
lemma torsionIndex_mul_discriminant_commonPart_le (h_agrees : S.Agrees s)
    (h_meet : x ≤ S.meetNorm s) (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) (h_cell' : S.HasCellRank j' γ') :
    S.torsionIndex (S.translateByClassReps c c' γ) *
          discriminant (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ') *
        (S.torsionIndex (S.translateByClassReps c c' γ') *
          discriminant (finrank E (commonLink γ' γ)) (S.commonPart c c' γ' γ)) *
        (if 𝔰.ϱ < j ∧ S.linkCorank γ γ' = 0 then x else 1 : ℕ) ^ 2 ≤
      (2 / S.M) ^ (2 * S.linkCorank γ γ' * numInfPlaces E) *
        (S.levelGauge j c c' γ * S.levelGauge j' c c' γ') := by
  -- Split both links along their intersection. The complements are paired nondegenerately by
  -- `S.linkForm`, and their lattices are paired integrally by `S.linkForm / M`, so the product of
  -- their discriminants is bounded below. In each splitting, the discriminant of the complement
  -- times the torsion index, the discriminant of the common part and `X` is at most the gauge.
  set X : ℕ := if 𝔰.ϱ < j ∧ S.linkCorank γ γ' = 0 then x else 1 with hX
  have hX_le : X ≤ S.meetNorm s := by
    rw [hX]
    split_ifs
    exacts [h_meet, one_le_meetNorm s]
  have h_top (h_ne : X ≠ 1) : 𝔰.ϱ < j :=
    by_contra fun h_not ↦ h_ne (ite_eq_right fun h_both ↦ h_not h_both.left)
  have h_corank (h_ne : X ≠ 1) : S.linkCorank γ γ' = 0 :=
    by_contra fun h_not ↦ h_ne (ite_eq_right fun h_both ↦ h_not h_both.right)
  have h_link (h_ne : X ≠ 1) : link γ = link γ' := linkCorank_eq_zero_iff.1 (h_corank h_ne)
  have h_top' (h_ne : X ≠ 1) : 𝔰.ϱ < j' := by
    have h_disc : S.termDisc γ' ≠ 0 :=
      (termDisc_eq_zero_iff_of_link_eq h_cell h_cell' (h_link h_ne)).not.1
        (h_cell.lt_iff_termDisc_ne_zero.1 (h_top h_ne))
    exact h_cell'.lt_iff_termDisc_ne_zero.2 h_disc
  have h_corank' (h_ne : X ≠ 1) : S.linkCorank γ' γ = 0 :=
    linkCorank_eq_zero_iff.2 (h_link h_ne).symm
  obtain ⟨D⟩ : Nonempty (S.LinkSplitting c c' j X γ γ' (S.linkCorank γ γ')) :=
    nonempty_linkSplitting h_agrees h_over h_cell γ' hX_le h_top h_corank
  obtain ⟨D'⟩ : Nonempty (S.LinkSplitting c c' j' X γ' γ (S.linkCorank γ γ')) := by
    rw [linkCorank_comm]
    exact nonempty_linkSplitting h_agrees h_over' h_cell' γ hX_le h_top' h_corank'
  have h_congruence : 1 ≤ ((2 / S.M : ℝ) ^ (2 * S.linkCorank γ γ' * numInfPlaces E)) ^ 2 *
      (S.linkDiscSq D.complCols D.complLattice * S.linkDiscSq D'.complCols D'.complLattice) :=
    D.one_le_mul_linkDiscSq D' h_over h_over'
  have h_pos : 0 < S.levelGauge j c c' γ := levelGauge_pos h_over h_cell
  have h_pos' : 0 < S.levelGauge j' c c' γ' := levelGauge_pos h_over' h_cell'
  set d : ℝ := S.torsionIndex (S.translateByClassReps c c' γ) *
    discriminant (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ')
  set d' : ℝ := S.torsionIndex (S.translateByClassReps c c' γ') *
    discriminant (finrank E (commonLink γ' γ)) (S.commonPart c c' γ' γ)
  have h_nonneg : 0 ≤ S.linkDiscSq D'.complCols D'.complLattice := by
    rw [linkDiscSq]
    positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ ≤ (d * d' * X ^ 2) ^ 2 *
        (((2 / S.M) ^ (2 * S.linkCorank γ γ' * numInfPlaces E)) ^ 2 *
          (S.linkDiscSq D.complCols D.complLattice * S.linkDiscSq D'.complCols D'.complLattice)) :=
      le_mul_of_one_le_right (sq_nonneg _) h_congruence
    _ = ((2 / S.M) ^ (2 * S.linkCorank γ γ' * numInfPlaces E)) ^ 2 *
        ((d * X) ^ 2 * S.linkDiscSq D.complCols D.complLattice *
          ((d' * X) ^ 2 * S.linkDiscSq D'.complCols D'.complLattice)) := by ring
    _ ≤ ((2 / S.M) ^ (2 * S.linkCorank γ γ' * numInfPlaces E)) ^ 2 *
        (S.levelGauge j c c' γ ^ 2 * S.levelGauge j' c c' γ' ^ 2) := by
      gcongr
      exacts [D.discriminant_sq_mul_le, D'.discriminant_sq_mul_le]
    _ = _ := by ring

/-! ### The index -/

/-- Let `T` be a Gram matrix on the middle space `X₀ ⊕ ⟨z⟩` of the shape `𝔰`, and `T.splitGram` the
form of `𝔰.ϱ` hyperbolic planes `eᵢ, e*ᵢ` with `T` on the middle. Let `k` be a matrix indexed by
`𝔰.BesselIndex`. Let `a ⊕ᵥ (m ⊕ᵥ 0)` be a vector with coordinates `a` on `e₁, …, e_ϱ`, `m` on the
middle (indexed by `𝔰.MiddleIndex`) and `0` on `e*₁, …, e*_ϱ`. Its products with `frameImage k`, the
image under `k` of the frame `e₁, …, e_ϱ, z`, have two parts. One part pairs `a` with
`isotropicRows (T.frameGram k)`, the rows for `e₁, …, e_ϱ` of the matrix of products of the frame
with its image. The other part pairs `m` with `frameMiddle k`, the middle parts of that image,
through `T`. -/
lemma frameImage_conjTranspose_mulVec {R : Type} [CommRing R] [StarRing R] {T : 𝔰.Form R}
    (k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) (a : Fin 𝔰.ϱ → R) (m : 𝔰.MiddleIndex → R) :
    ((frameImage k)ᴴ * T.splitGram) *ᵥ (a ⊕ᵥ (m ⊕ᵥ 0)) =
      (isotropicRows (T.frameGram k))ᴴ *ᵥ a + ((frameMiddle k)ᴴ * T) *ᵥ m := by
  have h_form : T.splitGram *ᵥ (a ⊕ᵥ (m ⊕ᵥ 0)) = (0 : Fin 𝔰.ϱ → R) ⊕ᵥ (T *ᵥ m ⊕ᵥ a) :=
    splitGram_mulVec _
  rw [← mulVec_mulVec, ← mulVec_mulVec m, h_form]
  generalize T *ᵥ m = m'
  ext b
  simp [mulVec, dotProduct, frameGram, splitGram, Matrix.mul_apply, add_comm, fromBlocks_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.one_apply]

omit [HasPrimitiveRoot5040 E] in
/-- Let `t` be a vector of `A ⊕ X₀` whose part `v` in `X₀` lies in `commonLink γ γ'`, the vectors of
`X₀` that are the first entry of a pair, orthogonal to `z`, lying in the links of both `γ` and `γ'`.
If `t` is orthogonal for the form `S.ratGram` to the frame `(γ e₁, …, γ e_ϱ, γ z)` of `γ`, then
`γ' γ⁻¹ t - t` lies in `A + γ' A`, the span of the columns of `isotropicFramePair γ'`. -/
lemma mulVec_sub_mem_colSpan_isotropicFramePair {a : Fin 𝔰.ϱ → E} {v : 𝔰.κ → E}
    (hv : v ∈ commonLink γ γ') {t : 𝔰.BesselIndex → E} (ht : t = a ⊕ᵥ ((v ⊕ᵥ 0) ⊕ᵥ 0))
    (h_orth : ((frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram) *ᵥ t = 0) :
    (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ
        ((↑(γ⁻¹ : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ t) - t ∈
      colSpan (isotropicFramePair γ') := by
  -- Take `t'` in `v + A` orthogonal to the frame of `γ'`. As the link isometries agree on `v`, the
  -- vector `γ⁻¹ t - γ'⁻¹ t'` lies in `A`, and `γ' γ⁻¹ t - t = (t' - t) + γ' (γ⁻¹ t - γ'⁻¹ t')`.
  let γinv : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := (γ⁻¹ : S.G E)
  let γinv' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := (γ'⁻¹ : S.G E)
  obtain ⟨h_inv_dual, h_inv_z⟩ :
      (∀ b : Fin 𝔰.ϱ, (γinv *ᵥ t) (eStar b) = 0) ∧ (γinv *ᵥ t) 𝔰.z = 0 :=
    (frameImage_conjTranspose_mulVec_eq_zero_iff γ t).1 h_orth
  obtain ⟨ht_dual, ht_z, ht_part⟩ :
      (∀ b : Fin 𝔰.ϱ, t (eStar b) = 0) ∧ t 𝔰.z = 0 ∧ t ∘ 𝔰.indexX₀ = v := by
    rw [ht]
    exact ⟨fun _ ↦ rfl, rfl, rfl⟩
  have ht_perp : t ∈ framePerp γ :=
    mem_framePerp.2 ⟨mem_isotropicPerp.2 ⟨ht_dual, h_inv_dual⟩, ht_z, h_inv_z⟩
  have hv_linked' : v ∈ linkedX₀ γ' := (commonLink_le_linkedX₀_inf γ γ' hv).2
  obtain ⟨⟨t', ht'_perp⟩, ht'_part : t' ∘ 𝔰.indexX₀ = v⟩ : v ∈ (framePerpToX₀ γ').range :=
    (range_framePerpToX₀ γ').ge hv_linked'
  obtain ⟨ht'_orth, ht'_z, h_inv_z'⟩ := mem_framePerp.1 ht'_perp
  obtain ⟨ht'_dual, h_inv_dual'⟩ := mem_isotropicPerp.1 ht'_orth
  have h_images : (((γinv *ᵥ t) ∘ 𝔰.indexX₀) ⊕ᵥ 0 : 𝔰.MiddleIndex → E) =
      ((γinv' *ᵥ t') ∘ 𝔰.indexX₀) ⊕ᵥ 0 := by
    rw [← linkIsometry_comp_indexX₀ ht_perp, ← linkIsometry_comp_indexX₀ ht'_perp, ht_part,
      ht'_part, (mem_commonLink.1 hv).2]
  have h_fst : t' - t ∈ isotropicSpan 1 := by
    rw [mem_isotropicSpan_one]
    rintro ((i | i) | b)
    · exact sub_eq_zero.2 (congrFun (ht'_part.trans ht_part.symm) i)
    · exact sub_eq_zero.2 (ht'_z.trans ht_z.symm)
    · exact sub_eq_zero.2 ((ht'_dual b).trans (ht_dual b).symm)
  have h_snd : γinv *ᵥ t - γinv' *ᵥ t' ∈ isotropicSpan 1 := by
    rw [mem_isotropicSpan_one]
    rintro ((i | i) | b)
    · exact sub_eq_zero.2 (congrFun h_images (.inl i))
    · exact sub_eq_zero.2 (h_inv_z.trans h_inv_z'.symm)
    · exact sub_eq_zero.2 ((h_inv_dual b).trans (h_inv_dual' b).symm)
  have h_decomp : (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ (γinv *ᵥ t) - t =
      t' - t +
        (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E).mulVecLin (γinv *ᵥ t - γinv' *ᵥ t') := by
    simp [γinv', mulVec_sub]
  rw [colSpan_isotropicFramePair, isotropicSpan_eq_map (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E),
    h_decomp]
  exact Submodule.add_mem_sup h_fst (Submodule.mem_map_of_mem h_snd)

omit [HasPrimitiveRoot5040 E] in
/-- Let the columns of `p` lie in `commonLink γ γ'` and let those of `P` be the `e_a` and the
columns of `p`. Then `(γ' γ⁻¹ - 1) P = F W + Z Q` for some matrices `W` and `Z`. Here the columns of
`F = isotropicFramePair γ'` are the `e_a` and the `γ' e_a`, and `Q` is the matrix of products of `P`
with the frame `(γ e₁, …, γ e_ϱ, γ z)` for the form `S.ratGram`. -/
lemma exists_sub_one_mul_eq_isotropicFramePair_mul_add {r : ℕ} {p : Matrix 𝔰.κ (Fin r) E}
    (hp : colSpan p ≤ commonLink γ γ') {P : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ Fin r) E}
    (hP : P = fromBlocks 1 0 0 (fromRows (fromRows p 0) 0)) :
    ∃ (W : Matrix (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) (Fin 𝔰.ϱ ⊕ Fin r) E)
      (Z : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) E),
      ((↑(γ' * γ⁻¹ : S.G E) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) - 1) * P =
        isotropicFramePair γ' * W +
          Z * ((frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram * P) := by
  -- For the matrix `Q` of products below, take a basis `y` of its kernel; write `1 = y e + b Q`.
  let m : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := (γ' * γ⁻¹ : S.G E)
  set Q : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ ⊕ Fin r) E :=
    (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram * P with hQ
  obtain ⟨y, -, hy⟩ := exists_hasLeftInv_colSpan_eq Q.mulVecLin.ker
  obtain ⟨e, b, h_one : y * e + b * Q = 1⟩ := exists_mul_add_mul_eq_one (x := Q) (y := y) hy.ge
  have h_col (i : Fin (finrank E Q.mulVecLin.ker)) :
      ((m - 1) * P * y).col i ∈ colSpan (isotropicFramePair γ') := by
    have h_mem_ker : y.col i ∈ Q.mulVecLin.ker := hy.le ⟨_, y.mulVec_single_one i⟩
    have h_ker : Q *ᵥ y.col i = 0 := LinearMap.mem_ker.1 h_mem_ker
    have hp_mem : p *ᵥ (y.col i ∘ Sum.inr) ∈ commonLink γ γ' :=
      hp (LinearMap.mem_range_self p.mulVecLin _)
    have h_shape : P *ᵥ y.col i =
        y.col i ∘ Sum.inl ⊕ᵥ ((p *ᵥ (y.col i ∘ Sum.inr) ⊕ᵥ 0) ⊕ᵥ 0) := by
      rw [hP, fromBlocks_mulVec, fromRows_mulVec, fromRows_mulVec]
      simp
    have h_orth : ((frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram) *ᵥ
        (P *ᵥ y.col i) = 0 := by
      rw [mulVec_mulVec, ← hQ, h_ker]
    have h_mem : m *ᵥ P *ᵥ y.col i - P *ᵥ y.col i ∈ colSpan (isotropicFramePair γ') := by
      have h_factor : m = (γ' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) * (γ⁻¹ : S.G E) := rfl
      rw [h_factor, ← mulVec_mulVec]
      exact mulVec_sub_mem_colSpan_isotropicFramePair hp_mem h_shape h_orth
    have h_eq : ((m - 1) * P * y).col i = (m - 1) *ᵥ P *ᵥ y.col i := by
      rw [mulVec_mulVec]
      rfl
    rwa [h_eq, sub_mulVec, one_mulVec]
  obtain ⟨w, hw : isotropicFramePair γ' * w = (m - 1) * P * y⟩ :=
    exists_mul_eq_of_col_mem_range h_col
  refine ⟨w * e, (m - 1) * P * b, ?_⟩
  rw [← Matrix.mul_assoc, hw, Matrix.mul_assoc _ y, Matrix.mul_assoc _ b, ← Matrix.mul_add, h_one,
    Matrix.mul_one]

omit [HasPrimitiveRoot5040 E] in
/-- The matrix `S.classCoord c`, which passes to the coordinates of the lattice of `c`, intertwines
the rational matrix `δ` with `S.translateByClassReps c c δ`. -/
lemma translateByClassReps_mul_classCoord (δ : S.G E) :
    (S.translateByClassReps c c δ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) * S.classCoord c =
      S.classCoord c * finAdeleMatrix (δ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) := by
  rw [coe_translateByClassReps, classCoord, Units.val_mul, Units.val_mul, Matrix.mul_assoc,
    Units.mul_inv, Matrix.mul_one]
  rfl

/-- The adelic form of `mulVec_sub_mem_colSpan_isotropicFramePair`, in the coordinates of the
lattice of `c`. Let `y` be a vector of `A ⊕ X₀` whose part in `X₀` is an adelic vector `v` of the
lattice of `commonLink γ γ'`. If `y` is orthogonal to the frame of `γ`, then `(γ' γ⁻¹ - 1) y` lies
in `A + γ' A`. Here each term acts by its `S.translateByClassReps`. -/
lemma sub_one_mulVec_mem_colSpan_isotropicFramePair {a : Fin 𝔰.ϱ → 𝔸f E} {v : 𝔰.κ → 𝔸f E}
    (hv : v ∈ saturatedLattice (S.gram_classCoordX₀ c) (commonLink γ γ'))
    {y : 𝔰.BesselIndex → 𝔸f E} (hy : y = a ⊕ᵥ (S.classCoordX₀ c *ᵥ v ⊕ᵥ 0))
    (h_orth : ((frameImage (S.translateByClassReps c c' γ :
      Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)))ᴴ *
      (S.latticeMiddle (𝔸f E)).splitGram) *ᵥ y = 0) :
    ((S.translateByClassReps c c (γ' * γ⁻¹) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) - 1) *ᵥ y ∈
      colSpan (isotropicFramePair (S.translateByClassReps c c' γ')) := by
  obtain ⟨p, e, -, hp, h_basis⟩ :=
    exists_sublatticeBasis_eq_finAdeleMatrix_mul (S.gram_classCoordX₀ c) (commonLink γ γ')
  obtain ⟨r, -, hr⟩ := hv
  have hv_eq : v = finAdeleMatrix p *ᵥ (e.val *ᵥ r) := by
    rw [← hr, h_basis, mulVec_mulVec]
    rfl
  set P : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ ⊕ Fin (finrank E (commonLink γ γ'))) E :=
    fromBlocks 1 0 0 (fromRows (fromRows p 0) 0) with hP
  let m : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := (γ' * γ⁻¹ : S.G E)
  let Q : Matrix (Fin (𝔰.ϱ + 1)) (Fin 𝔰.ϱ ⊕ Fin (finrank E (commonLink γ γ'))) E :=
    (frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ * S.ratGram * P
  obtain ⟨W, Z, h_split : (m - 1) * P = isotropicFramePair γ' * W + Z * Q⟩ :=
    exists_sub_one_mul_eq_isotropicFramePair_mul_add hp.le hP
  set ξ : Fin 𝔰.ϱ ⊕ Fin (finrank E (commonLink γ γ')) → 𝔸f E := a ⊕ᵥ e.val *ᵥ r with hξ
  have hy_eq : y = (S.classCoord c * finAdeleMatrix P) *ᵥ ξ := by
    rw [hy, hv_eq, hP, hξ, classCoord_eq_fromBlocks, ← mulVec_mulVec]
    simp [fromBlocks_map, fromRows_map, fromBlocks_mulVec, fromRows_mulVec, fromCols_mulVec]
  have hξ_orth : finAdeleMatrix Q *ᵥ ξ = 0 := by
    unfold Q
    rw [← classCoord_gram c, ← frameImage_translateByClassReps (c' := c'), ← mulVec_mulVec, ← hy_eq,
      h_orth]
  have h_moved :
      ((S.translateByClassReps c c (γ' * γ⁻¹) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) - 1) *
          (S.classCoord c * finAdeleMatrix P) =
        S.classCoord c * finAdeleMatrix ((m - 1) * P) := by
    rw [Matrix.sub_mul, ← Matrix.mul_assoc, translateByClassReps_mul_classCoord, Matrix.one_mul,
      Matrix.mul_assoc, ← Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]
    simp [m, Matrix.map_sub]
  have h_map : finAdeleMatrix (isotropicFramePair γ' * W + Z * Q) =
      finAdeleMatrix (isotropicFramePair γ') * finAdeleMatrix W +
        finAdeleMatrix Z * finAdeleMatrix Q := by
    simp [Matrix.map_add]
  have h_image :
      ((S.translateByClassReps c c (γ' * γ⁻¹) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) - 1) *ᵥ
          y =
        (S.classCoord c * finAdeleMatrix (isotropicFramePair γ')) *ᵥ (finAdeleMatrix W *ᵥ ξ) := by
    rw [hy_eq, mulVec_mulVec, h_moved, h_split, h_map, ← mulVec_mulVec ξ (S.classCoord c),
      add_mulVec, ← mulVec_mulVec ξ (finAdeleMatrix Z), hξ_orth, mulVec_zero, add_zero,
      ← mulVec_mulVec ξ, mulVec_mulVec (finAdeleMatrix W *ᵥ ξ)]
  rw [h_image, classCoord_mul_isotropicFramePair]
  exact LinearMap.mem_range_self (isotropicFramePair (S.translateByClassReps c c' γ')).mulVecLin _

/-- Let `γ` and `γ'` lie in `S.termsOver c s c'`: rational elements with `h_c⁻¹ γ h_c'` in `K` that
reduce to `s`. Work in the coordinates in which the lattice `Λ` of `c` is that of the integral
vectors and `γ'` acts by `k = S.translateByClassReps c c' γ'`. Take `v` in `S.commonPart c c' γ γ'`,
the part of `L_γ = S.termLattice c c' γ` in `commonLink γ γ'`. Its products with the frame
`(k e₁, …, k e_ϱ, k z)` are `M` times those of a vector of `Λ ∩ (A + k A)` plus `M` times those of a
vector of `Λ ∩ A`. So the image of the common part under this pairing lies in the sum of the two
lattices on the right. -/
lemma map_commonPart_le (h_over : γ ∈ S.termsOver c s c') (h_over' : γ' ∈ S.termsOver c s c') :
    (S.commonPart c c' γ γ').map
        (((frameMiddle (S.translateByClassReps c c' γ' :
          Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)))ᴴ *
          S.latticeMiddle (𝔸f E) * S.classCoordX₀ c).mulVecLin.restrictScalars (Ô E)) ≤
      (intVectors (Ô E) 𝔰.BesselIndex ⊓
          (colSpan (isotropicFramePair (S.translateByClassReps c c' γ'))).restrictScalars (Ô E)).map
          (S.ideleM •
            ((frameImage (S.translateByClassReps c c' γ' :
              Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)))ᴴ *
              (S.latticeMiddle (𝔸f E)).splitGram).mulVecLin.restrictScalars (Ô E)) ⊔
        S.ideleM • colLattice (Ô E)
          (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram
            (S.translateByClassReps c c' γ')))ᴴ := by
  -- The vector `v` has a lift `y = v - M a`, `a ∈ Λ ∩ A`, orthogonal to the frame of `γ`. The
  -- element `m = γ' γ⁻¹` is congruent to `1` modulo `M`, and `m y` is orthogonal to the frame of
  -- `γ'`. So `v = M a + M w + m y` with `w = -M⁻¹ (m - 1) y` integral.
  rintro _ ⟨v, h_mem, rfl⟩
  obtain ⟨hv, hv_int, hv_products⟩ := h_mem
  let g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := S.translateByClassReps c c' γ
  let g' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := S.translateByClassReps c c' γ'
  let m : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := S.translateByClassReps c c (γ' * γ⁻¹)
  obtain ⟨a, ha, h_products⟩ : ∃ a ∈ intVectors (Ô E) (Fin 𝔰.ϱ),
      S.ideleM • (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram g))ᴴ *ᵥ a =
        ((frameMiddle g)ᴴ * S.latticeMiddle (𝔸f E) * S.classCoordX₀ c) *ᵥ v := by
    obtain ⟨_, ⟨a, ha, rfl⟩, h_products⟩ :=
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hv_products
    exact ⟨a, ha, h_products⟩
  set J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := (S.latticeMiddle (𝔸f E)).splitGram with hJ
  set y : 𝔰.BesselIndex → 𝔸f E := -(S.ideleM • a) ⊕ᵥ (S.classCoordX₀ c *ᵥ v ⊕ᵥ 0) with hy
  have hy_int : y ∈ intVectors (Ô E) 𝔰.BesselIndex := by
    rintro (i | i | i)
    · exact neg_mem (mul_mem S.ideleM_mem (ha i))
    · exact hv_int i
    · exact zero_mem _
  have hy_orth : ((frameImage g)ᴴ * J) *ᵥ y = 0 := by
    rw [hy, hJ, frameImage_conjTranspose_mulVec, mulVec_mulVec, mulVec_neg, mulVec_smul,
      neg_add_eq_zero]
    exact h_products
  have h_one : γ' * γ⁻¹ ∈ S.termsOver c 1 c := by simpa using termsOver.mul h_over' (termsOver.inv h_over)
  have h_cong : IsIntMatrix (Ô E) (S.ideleM⁻¹ • (m - 1)) :=
    (S.principalLevel_eq_unitaryLevel.le h_one).2
  have h_span : (m - 1) *ᵥ y ∈ colSpan (isotropicFramePair (S.translateByClassReps c c' γ')) :=
    sub_one_mulVec_mem_colSpan_isotropicFramePair hv hy hy_orth
  have h_frame : frameImage g' = m * frameImage g := by
    have h_mul : S.translateByClassReps c c (γ' * γ⁻¹) * S.translateByClassReps c c' γ =
        S.translateByClassReps c c' γ' := by
      simp [translateByClassReps, mul_assoc]
    unfold g g' m
    rw [← frameImage_mul, h_mul]
  have hm_isometry : mᴴ * J * m = J := mem_U.1 (S.translateByClassReps c c (γ' * γ⁻¹)).property
  have hmy_orth : ((frameImage g')ᴴ * J) *ᵥ m *ᵥ y = 0 := by
    rw [h_frame, mulVec_mulVec, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc mᴴ, hm_isometry, hy_orth]
  set w : 𝔰.BesselIndex → 𝔸f E := -((S.ideleM⁻¹ • (m - 1)) *ᵥ y) with hw
  have hw_int : w ∈ intVectors (Ô E) 𝔰.BesselIndex := neg_mem (h_cong.mulVec hy_int)
  have hw_span : w ∈ colSpan (isotropicFramePair (S.translateByClassReps c c' γ')) := by
    rw [hw, smul_mulVec]
    exact neg_mem (Submodule.smul_mem _ (S.ideleM⁻¹).val h_span)
  have hw_products :
      S.ideleM • (((frameImage g')ᴴ * J) *ᵥ w) = ((frameImage g')ᴴ * J) *ᵥ y := by
    rw [hw, smul_mulVec, mulVec_neg, mulVec_smul, smul_neg, smul_inv_smul, sub_mulVec, one_mulVec,
      mulVec_sub, hmy_orth, zero_sub, neg_neg]
  have h_value : ((frameImage g')ᴴ * J) *ᵥ y =
      -(S.ideleM • (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram g'))ᴴ *ᵥ a) +
        ((frameMiddle g')ᴴ * S.latticeMiddle (𝔸f E) * S.classCoordX₀ c) *ᵥ v := by
    rw [hy, hJ, frameImage_conjTranspose_mulVec, mulVec_mulVec, mulVec_neg, mulVec_smul]
  refine Submodule.mem_sup.2 ⟨_, Submodule.mem_map_of_mem ⟨hw_int, hw_span⟩, _,
    Submodule.smul_mem_pointwise_smul _ _ _ ⟨a, ha, rfl⟩, ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.restrictScalars_apply, mulVecLin_apply]
  rw [hw_products, h_value]
  abel

lemma pairLattice_eq_commonPart_inf :
    S.pairLattice c c' γ γ' = S.commonPart c c' γ γ' ⊓ S.termLattice c c' γ' := by
  rw [pairLattice, commonPart, inf_assoc]

/-- **The index.** Let `γ`, `γ'` both lie in `S.termsOver c s c'`, with lattices `L_γ`, `L_γ'` given
by `S.termLattice`. The part of `L_γ` in `commonLink γ γ'` is `S.commonPart c c' γ γ'`, and it
contains the common lattice `L₁₂ = S.pairLattice c c' γ γ'`, the part of `L_γ ∩ L_γ'` in that space.
The index of `L₁₂` in it (`submoduleIndex`) divides the torsion index of `γ'`: the index
`S.torsionIndex` of `Λ ∩ A + k (Λ ∩ A)` in `Λ ∩ (A + k A)`, for the standard lattice `Λ`, the
isotropic space `A` and `k = S.translateByClassReps c c' γ'`. -/
lemma submoduleIndex_pairLattice_dvd_torsionIndex (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') :
    submoduleIndex (S.pairLattice c c' γ γ') (S.commonPart c c' γ γ') ∣
      S.torsionIndex (S.translateByClassReps c c' γ') := by
  have h_le : S.commonPart c c' γ γ' ≤ preimageLattice (Ô E) (S.classCoordX₀ c) :=
    inf_le_left.trans (saturatedLattice_le _ _)
  rw [pairLattice_eq_commonPart_inf, submoduleIndex_inf_of_le le_rfl, termLattice, classLatticeX₀,
    submoduleIndex_inf_comap _ h_le]
  refine submoduleIndex_dvd_of_le _ (colLattice_le ?_) (map_commonPart_le h_over h_over')
  let k : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := S.translateByClassReps c c' γ'
  rintro (a | a)
  · -- The products of `e_a` with the frame are a column of the matrix that spans the lattice.
    have h_col : (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k))ᴴ.col a =
        ((frameImage k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram) *ᵥ
          (isotropicFramePair (S.translateByClassReps c c' γ')).col (.inl a) := by
      funext b
      simp [k, frameGram, splitGram, mulVec_eq_sum, Finset.sum_apply, ite_apply, Matrix.mul_apply,
        fromBlocks_conjTranspose, conjTranspose_fromCols_eq_fromRows_conjTranspose,
        Matrix.one_apply]
    rw [Submodule.mem_comap, LinearMap.smul_apply, LinearMap.restrictScalars_apply, mulVecLin_apply,
      ← h_col]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (col_mem_colLattice a)
  · -- The products of `k e_a` with the frame of `k` vanish, as `k` is an isometry.
    have h_isometry : kᴴ * (S.latticeMiddle (𝔸f E)).splitGram * k =
        (S.latticeMiddle (𝔸f E)).splitGram := mem_U.1 (S.translateByClassReps c c' γ').property
    have h_zero : ((frameImage k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram) *ᵥ
          (isotropicFramePair (S.translateByClassReps c c' γ')).col (.inr a) = 0 := by
      funext b
      calc
        _ = (kᴴ * (S.latticeMiddle (𝔸f E)).splitGram * k) (𝔰.besselFrame b)
            (𝔰.besselFrame a.castSucc) := rfl
        _ = (S.latticeMiddle (𝔸f E)).splitGram (𝔰.besselFrame b) (𝔰.besselFrame a.castSucc) := by
          rw [h_isometry]
        _ = 0 := by cases b using Fin.lastCases <;> simp
    rw [Submodule.mem_comap, LinearMap.smul_apply,
      LinearMap.restrictScalars_apply, mulVecLin_apply, h_zero, smul_zero]
    exact zero_mem _

/-- Let `γ`, `γ'` lie in `S.termsOver c s c'` and have cell ranks `j`, `j'` (`S.HasCellRank`), where
`s` agrees (`S.Agrees`, a condition on the unipotent character). Then
`L₁₂ = S.pairLattice c c' γ γ'`, the part of `L_γ ∩ L_γ'` in `commonLink γ γ'`, is a full lattice in
that subspace, and its discriminant `S.pairDiscriminant` is at most that of `S.commonPart`, the part
of `L_γ` there, times the torsion index of `γ'`, the index of `Λ ∩ A + k (Λ ∩ A)` in `Λ ∩ (A + k A)`
for `k = S.translateByClassReps c c' γ'`. -/
lemma isLatticeOfRank_and_pairDiscriminant_le (h_agrees : S.Agrees s)
    (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') (h_cell : S.HasCellRank j γ)
    (h_cell' : S.HasCellRank j' γ') :
    IsLatticeOfRank (finrank E (commonLink γ γ')) (S.pairLattice c c' γ γ') ∧
    S.pairDiscriminant c c' γ γ' ≤
      discriminant (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ') *
        S.torsionIndex (S.translateByClassReps c c' γ') := by
  obtain ⟨D⟩ : Nonempty (S.LinkSplitting c c' j 1 γ γ' (S.linkCorank γ γ')) :=
    nonempty_linkSplitting h_agrees h_over h_cell γ' (one_le_meetNorm s) (absurd rfl) (absurd rfl)
  have h_part : IsLatticeOfRank (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ') :=
    D.isLatticeOfRank_commonPart
  obtain ⟨h_ne, h_le⟩ :
      submoduleIndex (S.pairLattice c c' γ γ') (S.commonPart c c' γ γ') ≠ 0 ∧
        submoduleIndex (S.pairLattice c c' γ γ') (S.commonPart c c' γ γ') ≤
          S.torsionIndex (S.translateByClassReps c c' γ') :=
    ne_zero_and_le_of_dvd (torsionIndex_pos h_over' h_cell').ne'
      (submoduleIndex_pairLattice_dvd_torsionIndex h_over h_over')
  have h_pair_le : S.pairLattice c c' γ γ' ≤ S.commonPart c c' γ γ' :=
    pairLattice_eq_commonPart_inf.trans_le inf_le_left
  obtain ⟨h_lattice, h_disc⟩ := h_part.of_le_and_discriminant_eq_mul_index h_pair_le h_ne
  refine ⟨h_lattice, ?_⟩
  rw [pairDiscriminant, h_disc]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 h_le) h_part.discriminant_pos.le

/-- Suppose `s` agrees (`S.Agrees s`), and `γ`, `γ'` are terms over `(c, s, c')` with cell ranks
`j`, `j'`. Then their common lattice `S.pairLattice c c' γ γ'` is a lattice of rank
`finrank E (commonLink γ γ')`. -/
lemma isLatticeOfRank_pairLattice (h_agrees : S.Agrees s) (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') (h_cell : S.HasCellRank j γ)
    (h_cell' : S.HasCellRank j' γ') :
    IsLatticeOfRank (finrank E (commonLink γ γ')) (S.pairLattice c c' γ γ') :=
  (isLatticeOfRank_and_pairDiscriminant_le h_agrees h_over h_over' h_cell h_cell').1

/-- Let `γ` and `γ'` be terms over `(c, s, c')` with cell ranks `j` and `j'`, and let `s` agree
(`S.Agrees s`). Then `S.pairDiscriminant c c' γ γ'`, the discriminant of the common lattice of `γ`
and `γ'`, is at least `1`, as this lattice lies in an integral one. -/
lemma one_le_pairDiscriminant (h_agrees : S.Agrees s) (h_over : γ ∈ S.termsOver c s c')
    (h_over' : γ' ∈ S.termsOver c s c') (h_cell : S.HasCellRank j γ)
    (h_cell' : S.HasCellRank j' γ') :
    1 ≤ S.pairDiscriminant c c' γ γ' := by
  have h_le : S.pairLattice c c' γ γ' ≤ preimageLattice (Ô E) (S.classCoordX₀ c) :=
    inf_le_left.trans (saturatedLattice_le _ _)
  obtain ⟨V, T, -, hT_int, -, h_disc⟩ :=
    (isLatticeOfRank_pairLattice h_agrees h_over h_over' h_cell
      h_cell').exists_eq_colLattice_sublatticeBasis_mul (S.gram_classCoordX₀ c) h_le
  rw [pairDiscriminant, h_disc]
  exact one_le_mul_of_one_le_of_one_le (one_le_latticeDisc V)
    (one_le_genIndex hT_int.det_mem T.det.isUnit)

lemma pairLattice_comm : S.pairLattice c c' γ γ' = S.pairLattice c c' γ' γ := by
  rw [pairLattice, pairLattice, commonLink_comm, inf_comm (S.termLattice c c' γ)]

lemma pairDiscriminant_comm : S.pairDiscriminant c c' γ γ' = S.pairDiscriminant c c' γ' γ := by
  rw [pairDiscriminant, pairDiscriminant, commonLink_comm, pairLattice_comm]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- **Gain.** Let `γ`, `γ'` be rational terms of cell ranks `j`, `j'` over one block: two classes
`c`, `c'` and an element `s` of `S.ResidueGL` to which both reduce after translation to the lattices
of the classes. Let `s` agree and let `x` be at most `S.meetNorm s`, the product of the norms of the
places at which `s` meets (modulo such a place the spans of the frame and of its image under `s`
share a nonzero vector). The common lattice `S.pairLattice` is the part of `L_γ ∩ L_γ'` in
`commonLink γ γ'`, the subspace of `X₀` common to the two links, for the lattices `L_γ`, `L_γ'` of
the terms. Its discriminant is at most `(2 / M) ^ (c⁺ f)` times the geometric mean of the gauges
`S.levelGauge`, each the larger of `S.N ^ f * minorNorm` and `termDiscNorm`, divided by the two
isotropic row indices, times `M ^ (2 min(ϱ, j) f)`, `j'` for `γ'`. Here `M = S.M` is the level,
`c⁺ = S.linkCorank γ γ'` is the codimension in each link of the intersection of the two, and `f` is
the number of infinite places. The bound may be divided by `x` if `c⁺ = 0` and `γ` has the top rank
`𝔰.ϱ < j`. The inequality is stated squared. -/
theorem pairDiscriminant_sq_le (h_agrees : S.Agrees s) (h_meet : x ≤ S.meetNorm s)
    (h_over : γ ∈ S.termsOver c s c') (h_over' : γ' ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) (h_cell' : S.HasCellRank j' γ') :
    (S.pairDiscriminant c c' γ γ' *
        (if 𝔰.ϱ < j ∧ S.linkCorank γ γ' = 0 then x else 1 : ℕ)) ^ 2 ≤
      (2 / S.M) ^ (2 * S.linkCorank γ γ' * numInfPlaces E) *
        (S.levelGauge j c c' γ * S.levelGauge j' c c' γ') := by
  -- Bound the index of the common lattice once from each term; the torsion indices change places.
  have h_first : S.pairDiscriminant c c' γ γ' ≤
      discriminant (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ') *
        S.torsionIndex (S.translateByClassReps c c' γ') :=
    (isLatticeOfRank_and_pairDiscriminant_le h_agrees h_over h_over' h_cell h_cell').2
  have h_second : S.pairDiscriminant c c' γ' γ ≤
      discriminant (finrank E (commonLink γ' γ)) (S.commonPart c c' γ' γ) *
        S.torsionIndex (S.translateByClassReps c c' γ) :=
    (isLatticeOfRank_and_pairDiscriminant_le h_agrees h_over' h_over h_cell' h_cell).2
  rw [pairDiscriminant_comm] at h_second
  have h_nonneg : 0 ≤ S.pairDiscriminant c c' γ γ' :=
    zero_le_one.trans (one_le_pairDiscriminant h_agrees h_over h_over' h_cell h_cell')
  refine le_trans ?_
    (torsionIndex_mul_discriminant_commonPart_le h_agrees h_meet h_over h_over' h_cell h_cell')
  rw [mul_pow, sq (S.pairDiscriminant c c' γ γ')]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc
    S.pairDiscriminant c c' γ γ' * S.pairDiscriminant c c' γ γ'
      ≤ (discriminant (finrank E (commonLink γ γ')) (S.commonPart c c' γ γ') *
          S.torsionIndex (S.translateByClassReps c c' γ')) *
        (discriminant (finrank E (commonLink γ' γ)) (S.commonPart c c' γ' γ) *
          S.torsionIndex (S.translateByClassReps c c' γ)) :=
      mul_le_mul h_first h_second h_nonneg (h_nonneg.trans h_first)
    _ = _ := by ring

/-! ### The gauge of a near term -/

/-- Let the data satisfy the standing hypotheses `S.IsAdmissible`. Let `γ` be a term of cell rank
`j` over a block. Let `γ` be near: some archimedean point `y` and `γ⁻¹ y` both lie in
`S.boxedPoints`, the reduced points of bounded Bessel length at every infinite place. Then the gauge
`S.levelGauge`, the larger of `S.N ^ f * S.minorNorm j γ` and `S.termDiscNorm γ`, divided by its two
isotropic row indices, times `M ^ (2 min(ϱ, j) f)`, is at most `S.discriminantBound = b ^ (n³ f)`.
Here `M` is the congruence level, `b = S.b` the size bound, `n = ϱ + 1` and `f` the number of
infinite places. -/
lemma IsNear.levelGauge_le [S.IsAdmissible] (h_near : S.IsNear γ) (h_over : γ ∈ S.termsOver c s c')
    (h_cell : S.HasCellRank j γ) : S.levelGauge j c c' γ ≤ S.discriminantBound := by
  -- The squares of the minors of the matrix of products are at most `b ^ (270 n²)` at every place;
  -- the powers of `M` and `N` are of lower order.
  have hb : 1 ≤ S.b := S.one_le_b
  have h_prod (l : Fin (𝔰.ϱ + 2)) :
      ∏ v, ‖Φ v (leadingMinor (S.frameProducts γ) l)‖ ^ 2 ≤
        S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := by
    rw [pow_mul]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      fun v _ ↦ h_near.norm_map_leadingMinor_sq_le l v).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ]
  have h_disc : S.termDiscNorm γ ≤ S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := h_near.termDiscNorm_le
  have hN : (1 : ℝ) ≤ S.N := Nat.one_le_cast.2 S.N_prime.one_le
  have h_minor : S.minorNorm j γ ≤ S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := by
    rw [minorNorm, abs_norm_eq_prod_norm_sq]
    exact (div_le_self (by positivity) (one_le_pow₀ hN)).trans (h_prod j)
  have h_index : (1 : ℝ) ≤ S.isotropicRowsIndex j (S.translateByClassReps c c' γ) :=
    Nat.one_le_cast.2 (isotropicRowsIndex_pos h_over h_cell)
  have h_index_inv : (1 : ℝ) ≤ S.isotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹ :=
    Nat.one_le_cast.2 (isotropicRowsIndex_inv_pos h_over h_cell)
  have h_minor_pos : 0 < S.minorNorm j γ := h_cell.minorNorm_pos
  have h_max : S.termDiscNorm γ ⊔ S.N ^ numInfPlaces E * S.minorNorm j γ ≤
      (S.b ^ (60 * 𝔰.n)) ^ numInfPlaces E * S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := by
    refine sup_le ?_ ?_
    · exact h_disc.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_pow₀ hb)))
    · gcongr
      exact S.N_le
  have h_gauge : S.maxGauge j c c' γ ≤
      (S.b ^ (60 * 𝔰.n)) ^ numInfPlaces E * S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E) := by
    -- The two indices in the denominator of the gauge are at least `1`.
    rw [h_cell.maxGauge_eq]
    exact (div_le_self (le_sup_of_le_right (by positivity))
      (one_le_mul_of_one_le_of_one_le h_index h_index_inv)).trans h_max
  have h_exponent : 23 * (2 * min 𝔰.ϱ j * numInfPlaces E) +
      (60 * 𝔰.n * numInfPlaces E + 270 * 𝔰.n ^ 2 * numInfPlaces E) ≤
        𝔰.n ^ 3 * numInfPlaces E := by
    have h_min : min 𝔰.ϱ j ≤ 𝔰.n := (min_le_left _ _).trans (Nat.le_succ _)
    have h_square : 𝔰.n ≤ 𝔰.n ^ 2 := Nat.le_self_pow two_ne_zero _
    have h_cube : 376 * 𝔰.n ^ 2 ≤ 𝔰.n ^ 3 := S.mul_sq_le_cube (by norm_num)
    calc
      _ = (46 * min 𝔰.ϱ j + 60 * 𝔰.n + 270 * 𝔰.n ^ 2) * numInfPlaces E := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by linarith)
  calc
    S.levelGauge j c c' γ ≤ (S.b ^ 23) ^ (2 * min 𝔰.ϱ j * numInfPlaces E) *
        ((S.b ^ (60 * 𝔰.n)) ^ numInfPlaces E * S.b ^ (270 * 𝔰.n ^ 2 * numInfPlaces E)) := by
      have h_pos : 0 < S.maxGauge j c c' γ := maxGauge_pos h_over h_cell
      rw [levelGauge]
      gcongr
      exact S.M_le_b_pow
    _ ≤ S.discriminantBound := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hb h_exponent

end New.Filling

end GrhPort1

-- New.Spanning.RemainingTerms.FramesOverLattice
section GrhPort2

/-!
# Counting frames over a lattice of small discriminant

Modulo moves, few frames of near terms have a lattice `L_γ^M` that contains a given lattice `L` of
small discriminant (`New.Filling.IsFrameSet.encard_le`, and for the terms of one label
`New.Filling.encard_setOf_isNearTermAt_and_le_termLattice_le`). After the cell rank and the matrix
of products are fixed, the frames are sorted in three rounds: by the lift of `L`, by the part in
`X₀`, and by the part in the isotropic space.

Notions from other files:

* `New.frameImage γ`: the frame `γ f` of `γ`, the image of the standard frame
  `f = (e₁, …, e_ϱ, z)` of `n = ϱ + 1` vectors; `S.frameProducts γ` is the matrix of products of
  `f` with `γ f`.
* `S.classUnipotent₀ c`: the group of moves for the class `c`.
* `S.HasCellRank j γ`: the element `γ` has cell rank `j ≤ ϱ + 1`: from the index `j` on, the flags
  of `f` and `γ f` share vectors whose two leading coefficients have the same norm, and the leading
  minor of order `j` of the matrix of products is nonzero; a further condition singles out
  `j = ϱ + 1`.
* `S.sharedVectors j γ`: the matrix whose columns `k ≥ j` are the coordinates in the isotropic
  space of the columns of `γ f · adj Y`, the others being `0`. Here `Y` consists of the first `j`
  rows of the matrix of products completed by rows of `1`; for `γ` of cell rank `j` these columns
  lie in the spans of both frames.
* `S.termLattice c c' γ`: the lattice `L_γ^M` of the `v ∈ Λ ∩ X₀` such that some vector of
  `v + M (Λ ∩ X)` is orthogonal to `γ f`, where `Λ` is the lattice of `c` and `X` is the isotropic
  space spanned by `e₁, …, e_ϱ`.
* `New.genIndex d`: the generalised index of an idele `d`, the inverse of the factor by which `d`
  scales Haar measure.
-/

namespace New.Filling

open NumberField Matrix Module Fintype ENNReal Pointwise

/-- Colour the elements of `A` by `φ` with at most `N` colours, so that elements of one colour are
related by `R`. If every nonempty set of pairwise related elements of `A` has at most `x` elements,
then `A` has at most `N * x` elements. -/
lemma encard_le_of_encard_range_le {α β : Type} {A : Set α} {R : α → α → Prop} {N x : ℝ≥0∞}
    (φ : A → β) (h_colours : (Set.range φ).encard ≤ N) (h_rel : ∀ a b : A, φ a = φ b → R a b)
    (h_class : ∀ B : Set α, B ⊆ A → ∀ a₀ ∈ B, (∀ a ∈ B, ∀ b ∈ B, R a b) → B.encard ≤ x) :
    A.encard ≤ N * x := by
  rw [← ENNReal.tsum_set_one]
  refine tsum_le_of_encard_range_le (w := fun _ ↦ 1) φ h_colours h_rel fun B hB a ha h_pairs ↦ ?_
  rw [ENNReal.tsum_set_one]
  exact h_class B hB a ha h_pairs

/-- Let `E` be a CM field with a primitive 5040-th root of unity. Let `K` and `K'` be modules of
vectors of finite adeles over the ring `Ô E` of integral finite adeles, with `K ∩ K'` of finite
index in `K'`. Attach to each element of `A` a family `f a`, indexed by `ι`, of vectors of `K'`. If
every nonempty subset of `A` whose families are congruent modulo `K` has at most `x` elements, then
`A` has at most `[K' : K ∩ K'] ^ card ι * x` elements. -/
lemma encard_le_of_colouring {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    {α ι σ : Type} [Fintype ι] {A : Set α} (f : α → ι → σ → 𝔸f E)
    {K K' : Submodule (Ô E) (σ → 𝔸f E)} (h_index : submoduleIndex K K' ≠ 0)
    (hf : ∀ a ∈ A, ∀ i : ι, f a i ∈ K') {x : ℝ≥0∞}
    (h_class : ∀ B : Set α, B ⊆ A → ∀ a₀ ∈ B,
      (∀ a ∈ B, ∀ b ∈ B, ∀ i : ι, f a i - f b i ∈ K) → B.encard ≤ x) :
    A.encard ≤ ENNReal.ofReal (submoduleIndex K K' ^ card ι) * x := by
  rw [← ENNReal.tsum_set_one]
  refine tsum_le_relIndex_pow_mul f h_index hf (fun _ ↦ 1) x fun B hB a ha h_pairs ↦ ?_
  rw [ENNReal.tsum_set_one]
  exact h_class B hB a ha h_pairs

/-- For `b ≥ 3` we have `1 + 2 b ^ m ≤ b ^ m'` whenever `m < m'`. -/
private lemma one_add_two_mul_pow_le_pow {b : ℝ} (hb : 3 ≤ b) {m m' : ℕ} (h_lt : m < m') :
    1 + 2 * b ^ m ≤ b ^ m' := by
  calc 1 + 2 * b ^ m ≤ b ^ (m + 1) := by
        nlinarith [pow_succ b m, one_le_pow₀ (a := b) (n := m) (by linarith)]
    _ ≤ b ^ m' := pow_le_pow_right₀ (by linarith) h_lt

section FrameSets

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

section Moves

variable {c : S.Classes} {u γ : S.G E}

/-- A move fixes the standard frame. -/
private lemma mem_besselU0_of_mem_classUnipotent₀ (hu : u ∈ S.classUnipotent₀ c) : u ∈ besselU0 :=
  (Subgroup.mem_inf.1 hu).2

/-- A move for the class `c` keeps the set of terms over `(c, s, c')`. -/
private lemma mul_mem_termsOver_of_mem_classUnipotent₀ (hu : u ∈ S.classUnipotent₀ c)
    {s : S.ResidueGL}
    {c' : S.Classes} (hγ : γ ∈ S.termsOver c s c') : u * γ ∈ S.termsOver c s c' := by
  -- That `h_c⁻¹ u h_c` lies in the principal level says that `u` is a term over `(c, 1, c)`.
  have h_over : u ∈ S.termsOver c 1 c := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hu).1).2
  simpa using termsOver.mul h_over hγ

/-- A move keeps the cell rank of an element. -/
private lemma HasCellRank.mul_of_mem_classUnipotent₀ {j : Fin (𝔰.ϱ + 2)}
    (h_cellRank : S.HasCellRank j γ) (hu : u ∈ S.classUnipotent₀ c) :
    S.HasCellRank j (u * γ) := by
  have h_stable : S.HasCellRank j (u⁻¹⁻¹ * γ * 1) ↔ S.HasCellRank j γ :=
    isStable_hasCellRank j u⁻¹ (inv_mem (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hu).1).1) 1
      (one_mem _) γ
  simpa [h_cellRank] using h_stable

end Moves

variable (S) in
/-- A frame set for the class `c`: a set of near terms `(c', γ)` over blocks `(c, s, c')`, for any
`s`, whose frames are different modulo moves, the elements of the unipotent group of level `M`
that fix the standard frame. -/
structure IsFrameSet (c : S.Classes) (B : Set (S.Classes × S.G E)) : Prop where
  /-- The terms are near. -/
  near : ∀ p ∈ B, S.IsNear p.2
  /-- The terms lie over blocks with the first class `c`. -/
  mem_termsOver : ∀ p ∈ B, ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1
  /-- Terms whose frames agree after moves are equal. -/
  separated : ∀ p ∈ B, ∀ q ∈ B, ∀ u ∈ S.classUnipotent₀ c, ∀ u' ∈ S.classUnipotent₀ c,
    frameImage (u * p.2).val.val = frameImage (u' * q.2).val.val → p = q

/-- A subset of a frame set is a frame set. -/
lemma IsFrameSet.mono {c : S.Classes} {B : Set (S.Classes × S.G E)} (hB : S.IsFrameSet c B)
    {D : Set (S.Classes × S.G E)} (hD : D ⊆ B) : S.IsFrameSet c D where
  near p hp := hB.near p (hD hp)
  mem_termsOver p hp := hB.mem_termsOver p (hD hp)
  separated p hp q hq := hB.separated p (hD hp) q (hD hq)

variable [S.IsAdmissible] {c : S.Classes} {B : Set (S.Classes × S.G E)}

/-- The matrix of products of the standard frame with the frame of a term of a frame set has
integral entries. -/
lemma IsFrameSet.isIntegral_frameProducts (hB : S.IsFrameSet c B) {p : S.Classes × S.G E}
    (hp : p ∈ B) (a b : Fin (𝔰.ϱ + 1)) : IsIntegral ℤ (S.frameProducts p.2 a b) := by
  obtain ⟨_, h_over⟩ := hB.mem_termsOver p hp
  exact Filling.isIntegral_frameProducts h_over a b

/-- Let `E` be a CM field, `S` admissible filling data over `E`, and `c` a class. Let `B` be a frame
set for `c`: near terms over blocks with the first class `c`, whose frames differ modulo moves, the
unipotent elements of level `M` that fix the standard frame. The terms of `B` have at most
`b ^ (270 n³ f)` matrices of products of the standard frame with their frame. Here `b = S.b` is the
size parameter of `S`, `n` is the length of the frame and `f` the number of infinite places. -/
lemma IsFrameSet.encard_range_frameProducts_le (hB : S.IsFrameSet c B) :
    (Set.range fun p : B ↦ S.frameProducts p.val.2).encard ≤
      ENNReal.ofReal (S.b ^ (270 * 𝔰.n ^ 3 * numInfPlaces E)) := by
  -- The entries are integral and bounded at every infinite place.
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have h_packing : (Set.range fun p : B ↦ S.frameProducts p.val.2).encard ≤ ENNReal.ofReal
      ((1 + 2 * S.b ^ (134 * 𝔰.n)) ^ (card (Fin 𝔰.n × Fin 𝔰.n) * numInfPlaces E * 2)) := by
    refine encard_le_of_isIntegral_norm_le Function.uncurry (by positivity) ?_
      Function.uncurry_injective.injOn
    rintro _ ⟨⟨p, hp⟩, rfl⟩ ⟨a, b⟩
    exact ⟨hB.isIntegral_frameProducts hp a b,
      fun v ↦ (hB.near p hp).norm_frameProducts_le v a b⟩
  have h_radius : 1 + 2 * S.b ^ (134 * 𝔰.n) ≤ S.b ^ (135 * 𝔰.n) :=
    one_add_two_mul_pow_le_pow (by linarith) (by lia)
  grw [h_packing, h_radius, ← pow_mul, card_prod, Fintype.card_fin]
  exact le_of_eq (by ring_nf)

omit [S.IsAdmissible] in
/-- There are `ϱ + 2` cell ranks, and `ϱ + 2 ≤ b ^ (2 f)` with `f` the number of infinite places. -/
private lemma varrho_add_two_le_b_pow : ((𝔰.ϱ + 2 : ℕ) : ℝ) ≤ S.b ^ (2 * numInfPlaces E) :=
  calc ((𝔰.ϱ + 2 : ℕ) : ℝ) ≤ S.b ^ 2 := by
        have h_succ : ((𝔰.ϱ + 1 : ℕ) : ℝ) ≤ S.b := S.succ_le_b
        push_cast at h_succ ⊢
        nlinarith [S.thousand_le_b]
    _ ≤ S.b ^ (2 * numInfPlaces E) :=
      pow_le_pow_right₀ S.one_le_b (Nat.le_mul_of_pos_right 2 Fintype.card_pos)

end FrameSets

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰}
  [S.IsAdmissible]

section Rounds

variable {j : Fin (𝔰.ϱ + 2)} {c : S.Classes} {B : Set (S.Classes × S.G E)}
  {Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) E} {r l : ℕ} {y : Matrix 𝔰.κ (Fin r) E}

/-- Let `γ` be a term over the block `(c, s, c')`: a rational element such that `h_c⁻¹ γ h_c'`, for
the representatives of the classes `c` and `c'`, is integral with reduction `s`. The entries of its
matrix of shared vectors for the index `j` are algebraic integers. -/
lemma isIntegral_sharedVectors {γ : S.G E} {s : S.ResidueGL} {c' : S.Classes}
    (h_over : γ ∈ S.termsOver c s c') (a : Fin 𝔰.ϱ) (k : Fin (𝔰.ϱ + 1)) :
    IsIntegral ℤ (S.sharedVectors j γ a k) := by
  let O : Subring E := (Ô E).comap (algebraMap E (𝔸f E))
  have hY : IsIntMatrix O (paddedLeading j (S.frameProducts γ)) :=
    isIntMatrix_paddedLeading (isIntegral_frameProducts h_over)
  have h_frame : IsIntMatrix O (frameImage γ.val.val).toRows₁ := by
    intro i b
    have h_entry : frameImage (S.translateByClassReps c c' γ).val.val (.inl i) b ∈ Ô E :=
      termsOver.isIntMatrix_translateByClassReps h_over (.inl i) (𝔰.besselFrame b)
    -- The change to the lattice basis keeps the coordinates in the isotropic space.
    rw [frameImage_translateByClassReps, classCoord_eq_fromBlocks] at h_entry
    simpa [O, Matrix.mul_apply, Matrix.one_apply] using h_entry
  rw [sharedVectors, Matrix.of_apply]
  split_ifs
  · exact algebraMap_mem_Ô.1 (h_frame.mul hY.adjugate a k)
  · exact isIntegral_zero

/-- Let `B` be a frame set whose terms all have cell rank `j`: from the index `j` on, the flags of
the standard frame `f` and of the frame `γ f` share vectors, and the leading minor of order `j` of
their matrix of products is nonzero. Then there are at most `b ^ (366 n⁴ f')` matrices
`S.sharedVectors j γ`. Here `b = S.b` is the size parameter of `S`, `n = ϱ + 1` the length of the
frame and `f'` the number of infinite places. -/
lemma IsFrameSet.encard_range_sharedVectors_le (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) :
    (Set.range fun p : B ↦ S.sharedVectors j p.val.2).encard ≤
      ENNReal.ofReal (S.b ^ (366 * 𝔰.n ^ 4 * numInfPlaces E)) := by
  -- The entries are integral and bounded at every infinite place.
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have h_packing : (Set.range fun p : B ↦ S.sharedVectors j p.val.2).encard ≤ ENNReal.ofReal
      ((1 + 2 * S.b ^ (182 * 𝔰.n ^ 2)) ^ (card (Fin 𝔰.ϱ × Fin 𝔰.n) * numInfPlaces E * 2)) := by
    refine encard_le_of_isIntegral_norm_le Function.uncurry (by positivity) ?_
      Function.uncurry_injective.injOn
    rintro _ ⟨⟨p, hp⟩, rfl⟩ ⟨a, k⟩
    obtain ⟨s, h_over⟩ : ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1 := hB.mem_termsOver p hp
    exact ⟨isIntegral_sharedVectors h_over a k,
      fun v ↦ (h_cellRank p hp).norm_sharedVectors_le (hB.near p hp) v a k⟩
  have h_radius : 1 + 2 * S.b ^ (182 * 𝔰.n ^ 2) ≤ S.b ^ (183 * 𝔰.n ^ 2) :=
    one_add_two_mul_pow_le_pow (by linarith) (by lia)
  have h_exponent : 183 * 𝔰.n ^ 2 * (card (Fin 𝔰.ϱ × Fin 𝔰.n) * numInfPlaces E * 2) ≤
      366 * 𝔰.n ^ 4 * numInfPlaces E := by
    rw [card_prod, Fintype.card_fin, Fintype.card_fin]
    lia
  grw [h_packing, h_radius, ← pow_mul]
  exact ofReal_le_ofReal (pow_le_pow_right₀ (by linarith) h_exponent)

/-- Let `γ` and `γ'` have the same integral matrix of products `Z` with nonzero leading minor of
order `j`, the same shared vectors and the same part in the anisotropic space `X₀`. Let `c`, `c'`,
`c''` be any three classes, with representatives `h_c`, `h_c'`, `h_c''`. If the first `ϱ` rows of
the frames of `h_c⁻¹ γ h_c'` and `h_c⁻¹ γ' h_c''` are congruent modulo `d = S.frameModulus j Z`,
then some `u ∈ S.classUnipotent₀ c`, a move for `c`, carries the frame of `γ` to the frame of
`γ'`. -/
private lemma exists_frameImage_mul_eq_of_sub_mem {γ γ' : S.G E} {c' c'' : S.Classes}
    (hγ : S.frameProducts γ = Z) (hγ' : S.frameProducts γ' = Z)
    (hZ_int : ∀ a b : Fin (𝔰.ϱ + 1), IsIntegral ℤ (Z a b)) (h_minor : leadingMinor Z j ≠ 0)
    (h_shared : S.sharedVectors j γ' = S.sharedVectors j γ)
    (h_part : framePartX₀ γ' = framePartX₀ γ)
    {d : (𝔸f E)ˣ} (hd : d.val = ((S.frameModulus j Z : E) : 𝔸f E))
    (h_congr : ∀ i : Fin 𝔰.ϱ, (frameImage (S.translateByClassReps c c'' γ').val.val).toRows₁ i -
      (frameImage (S.translateByClassReps c c' γ).val.val).toRows₁ i ∈ d • intVectors (Ô E)
        (Fin 𝔰.n)) :
    ∃ u ∈ S.classUnipotent₀ c, frameImage (u * γ).val.val = frameImage γ'.val.val := by
  subst hγ
  have hd_ne : S.frameModulus j (S.frameProducts γ) ≠ 0 := frameModulus_ne_zero h_minor
  let ξ : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.n) E := (frameImage γ'.val.val - frameImage γ.val.val).toRows₁
  -- The change to the lattice basis keeps the coordinates in the isotropic space.
  have h_diff : (frameImage (S.translateByClassReps c c'' γ').val.val).toRows₁ -
      (frameImage (S.translateByClassReps c c' γ).val.val).toRows₁ = finAdeleMatrix ξ := by
    simp [ξ, frameImage_translateByClassReps, classCoord_eq_fromBlocks, ← ext_iff, Matrix.mul_apply,
      Matrix.one_apply]
  have hξ : IsIntMatrix ((Ô E).comap (algebraMap E (𝔸f E)))
      ((S.frameModulus j (S.frameProducts γ))⁻¹ • ξ) := by
    intro i a
    obtain ⟨v, hv, h_row⟩ : ∃ v ∈ intVectors (Ô E) (Fin 𝔰.n), d.val • v = finAdeleMatrix ξ i := by
      rw [← h_diff]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (h_congr i)
    have h_entry : (S.frameModulus j (S.frameProducts γ) : 𝔸f E) * v a = ξ i a := by
      simpa [← hd] using congrFun h_row a
    have h_quotient : algebraMap E (𝔸f E)
        (((S.frameModulus j (S.frameProducts γ))⁻¹ • ξ) i a) = v a := by
      rw [Matrix.smul_apply, smul_eq_mul, map_mul, ← h_entry, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hd_ne, map_one, one_mul]
    rw [Subring.mem_comap, h_quotient]
    exact hv a
  exact exists_mem_classUnipotent₀_frameImage_mul_eq c hγ' hZ_int h_minor h_shared
    (apply_inr_besselFrame_eq hγ' h_part) hξ (smul_inv_smul₀ hd_ne ξ).symm

/-- Let `E` be a CM field with a primitive 5040-th root of unity and `S` admissible filling data
over `E`. Take near terms of cell rank `j` (from the index `j` on, the flags of the standard frame
and of the frame of the term share vectors, and the leading minor of order `j` of their matrix of
products is nonzero), with frames different modulo moves and one matrix of products `Z`. Let `Y` be
the first `j` rows of `Z` completed by rows of `1`. Suppose that the terms have the same matrix of
shared vectors (the coordinates in the isotropic space of the columns `k ≥ j` of `γ f · adj Y`,
which lie in the spans of both frames) and that their frames have one part in the anisotropic space
`X₀` after the moves `u`, unipotent elements of level `M` that fix the standard frame. Let
`d = M det (Y Yᴴ)`. Then there are at most `[d] ^ (n ϱ)` terms, where `[d]` is the generalised
index and `n = ϱ + 1`. -/
lemma IsFrameSet.encard_le_of_sharedVectors_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    (h_shared : ∀ p ∈ B, ∀ q ∈ B, S.sharedVectors j p.2 = S.sharedVectors j q.2)
    {u : S.Classes × S.G E → S.G E} (hu : ∀ p ∈ B, u p ∈ S.classUnipotent₀ c)
    (h_part : ∀ p ∈ B, ∀ q ∈ B, framePartX₀ (u p * p.2) = framePartX₀ (u q * q.2))
    {d : (𝔸f E)ˣ} (hd : d.val = ((S.frameModulus j Z : E) : 𝔸f E)) :
    B.encard ≤ ENNReal.ofReal ((genIndex d.val ^ 𝔰.n) ^ 𝔰.ϱ) := by
  -- A term is determined by the first `ϱ` rows of its moved frame modulo `d`.
  obtain rfl | ⟨p₁, hp₁⟩ := B.eq_empty_or_nonempty
  · simp
  obtain rfl : S.frameProducts p₁.2 = Z := hZ p₁ hp₁
  have hZ_int (a b : Fin (𝔰.ϱ + 1)) : IsIntegral ℤ (S.frameProducts p₁.2 a b) :=
    hB.isIntegral_frameProducts hp₁ a b
  have h_fix (p : S.Classes × S.G E) (hp : p ∈ B) : u p ∈ besselU0 :=
    mem_besselU0_of_mem_classUnipotent₀ (hu p hp)
  have hZ_moved (p : S.Classes × S.G E) (hp : p ∈ B) :
      S.frameProducts (u p * p.2) = S.frameProducts p₁.2 :=
    (frameProducts_mul_of_mem_besselU0 (h_fix p hp) p.2).trans (hZ p hp)
  have hd_int : d.val ∈ Ô E := by simpa only [hd] using
                                    frameModulus_mem_integralAdeles_of_isIntegral hZ_int
  let block (p : S.Classes × S.G E) : Matrix (Fin 𝔰.ϱ) (Fin 𝔰.n) (𝔸f E) :=
    (frameImage (S.translateByClassReps c p.1 (u p * p.2)).val.val).toRows₁
  have h_block_int (p : S.Classes × S.G E) (hp : p ∈ B) (i : Fin 𝔰.ϱ) :
      block p i ∈ intVectors (Ô E) (Fin 𝔰.n) := by
    obtain ⟨_, h_over⟩ := hB.mem_termsOver p hp
    exact fun a ↦ termsOver.isIntMatrix_translateByClassReps
      (mul_mem_termsOver_of_mem_classUnipotent₀ (hu p hp) h_over) (.inl i) (𝔰.besselFrame a)
  have h_unique (p : S.Classes × S.G E) (hp : p ∈ B) (q : S.Classes × S.G E) (hq : q ∈ B)
      (h_congr : ∀ i : Fin 𝔰.ϱ, block q i - block p i ∈ d • intVectors (Ô E) (Fin 𝔰.n)) :
      p = q := by
    have h_shared_moved : S.sharedVectors j (u q * q.2) = S.sharedVectors j (u p * p.2) := by
      rw [(h_cellRank q hq).sharedVectors_mul_of_mem_besselU0 (h_fix q hq),
        (h_cellRank p hp).sharedVectors_mul_of_mem_besselU0 (h_fix p hp), h_shared q hq p hp]
    obtain ⟨v, hv, h_frame⟩ : ∃ v ∈ S.classUnipotent₀ c,
        frameImage (v * (u p * p.2)).val.val = frameImage (u q * q.2).val.val :=
      exists_frameImage_mul_eq_of_sub_mem (hZ_moved p hp) (hZ_moved q hq) hZ_int
        (h_cellRank p₁ hp₁).leadingMinor_ne_zero h_shared_moved (h_part q hq p hp) hd h_congr
    rw [← mul_assoc] at h_frame
    exact hB.separated p hp q hq (v * u p) (mul_mem hv (hu p hp)) (u q) (hu q hq) h_frame
  calc (B.encard : ℝ≥0∞)
      ≤ ENNReal.ofReal (submoduleIndex (d • intVectors (Ô E) (Fin 𝔰.n))
          (intVectors (Ô E) (Fin 𝔰.n)) ^ card (Fin 𝔰.ϱ)) * 1 := by
        refine encard_le_of_colouring block (submoduleIndex_smul_ne_zero hd_int) h_block_int
          fun C hC _ _ h_congr ↦ ?_
        exact_mod_cast Set.encard_le_one_iff.2 fun p q hp hq ↦
          h_unique p (hC hp) q (hC hq) (h_congr q hq p hp)
    _ = ENNReal.ofReal ((genIndex d.val ^ 𝔰.n) ^ 𝔰.ϱ) := by
        rw [submoduleIndex_smul_intVectors hd_int, Fintype.card_fin, Fintype.card_fin, mul_one]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- **The part in the isotropic space.** Let `E` be a CM field with a primitive 5040-th root of
unity and `S` admissible filling data over `E`. Let `B` be a frame set for the class `c`: near terms
whose frames differ modulo moves, the unipotent elements of level `M` that fix the standard frame.
Suppose the terms of `B` all have cell rank `j`: from the index `j` on, the flags of the standard
frame and of the frame of the term share vectors, and the leading minor of order `j` of their matrix
of products is nonzero. Suppose also that they all have the matrix of products `Z`. Finally, suppose
that after moves `u` in `S.classUnipotent₀ c` their frames all have one part in the anisotropic
space `X₀`. Then `B` has at most `b ^ (366 n⁴ f) · [d] ^ (n ϱ)` terms. Here `b = S.b`, `n = ϱ + 1`
is the length of the frame and `f` the number of infinite places. `[d]` is the generalised index of
`d = S.frameModulus j Z = M det(Y Yᴴ)`, where `Y` is the first `j` rows of `Z` completed by rows of
`1`. -/
lemma IsFrameSet.encard_le_of_framePartX₀_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    {u : S.Classes × S.G E → S.G E} (hu : ∀ p ∈ B, u p ∈ S.classUnipotent₀ c)
    (h_part : ∀ p ∈ B, ∀ q ∈ B, framePartX₀ (u p * p.2) = framePartX₀ (u q * q.2))
    {d : (𝔸f E)ˣ} (hd : d.val = ((S.frameModulus j Z : E) : 𝔸f E)) :
    B.encard ≤ ENNReal.ofReal (S.b ^ (366 * 𝔰.n ^ 4 * numInfPlaces E)) *
      ENNReal.ofReal ((genIndex d.val ^ 𝔰.n) ^ 𝔰.ϱ) := by
  refine encard_le_of_encard_range_le (fun p : B ↦ S.sharedVectors j p.val.2)
    (hB.encard_range_sharedVectors_le h_cellRank)
    (R := fun p q ↦ S.sharedVectors j p.2 = S.sharedVectors j q.2) (fun _ _ h ↦ h) ?_
  intro D hD _ _ h_shared
  exact (hB.mono hD).encard_le_of_sharedVectors_eq (fun p hp ↦ h_cellRank p (hD hp))
    (fun p hp ↦ hZ p (hD hp)) h_shared (fun p hp ↦ hu p (hD hp))
    (fun p hp q hq ↦ h_part p (hD hp) q (hD hq)) hd

/-- **The part in `X₀`, the anisotropic space.** Let `E` be a CM field with a primitive 5040-th root
of unity and `S` admissible filling data over `E`. Take near terms of cell rank `j`, with frames
different modulo moves and one matrix of products `Z`, whose leading minor of order `j` is `δ`.
Suppose that after the moves `u` the parts in `X₀` of the frames have the same products with the `r`
independent columns of `y`, and `r + l = k`, the rank of `X₀`. Then there are at most
`[d] ^ (l n) · b ^ (366 n⁴ f) · [d'] ^ (n ϱ)` terms, where `d = M δ`, `d' = S.frameModulus j Z`,
`[·]` is the generalised index, `b = S.b`, `n = ϱ + 1` the length of the frame and `f` the number of
infinite places. -/
lemma IsFrameSet.encard_le_of_conjTranspose_mul_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    {p₀ : S.Classes × S.G E} (hp₀ : p₀ ∈ B) (hy : HasLeftInv y) (h_rank : r + l = 𝔰.k)
    {u : S.Classes × S.G E → S.G E} (hu : ∀ p ∈ B, u p ∈ S.classUnipotent₀ c)
    (h_orth : ∀ p ∈ B, (framePartX₀ (u p * p.2))ᴴ * y = (framePartX₀ (u p₀ * p₀.2))ᴴ * y)
    {d d' : (𝔸f E)ˣ} (hd : d.val = ((S.M * leadingMinor Z j : E) : 𝔸f E))
    (hd' : d'.val = ((S.frameModulus j Z : E) : 𝔸f E)) :
    B.encard ≤ ENNReal.ofReal ((genIndex d.val ^ l) ^ 𝔰.n) *
      (ENNReal.ofReal (S.b ^ (366 * 𝔰.n ^ 4 * numInfPlaces E)) *
        ENNReal.ofReal ((genIndex d'.val ^ 𝔰.n) ^ 𝔰.ϱ)) := by
  -- The parts `x p` in `X₀` differ from `x p₀` by vectors of the lattice `P` orthogonal to `y`;
  -- sort them modulo `d P`.
  let x (p : S.Classes × S.G E) : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := framePartX₀ (u p * p.2)
  let P : Submodule (Ô E) (𝔰.κ → 𝔸f E) := S.complementLattice c y
  have hZ_moved (p : S.Classes × S.G E) (hp : p ∈ B) : S.frameProducts (u p * p.2) = Z :=
    (frameProducts_mul_of_mem_besselU0 (mem_besselU0_of_mem_classUnipotent₀ (hu p hp)) p.2).trans
      (hZ p hp)
  have hZ_int (a b : Fin (𝔰.ϱ + 1)) : IsIntegral ℤ (Z a b) :=
    by simpa [hZ p₀ hp₀] using hB.isIntegral_frameProducts hp₀ a b
  have hd_int : d.val ∈ Ô E := by
    rw [hd, ← det_paddedLeading]
    exact mul_mem (natCast_mem ((Ô E).comap (algebraMap E (𝔸f E))) S.M)
      (isIntMatrix_paddedLeading hZ_int).det_mem
  have h_mem (p : S.Classes × S.G E) (hp : p ∈ B) (i : Fin (𝔰.ϱ + 1)) :
      ((↑) : E → 𝔸f E) ∘ (x p - x p₀).col i ∈ P := by
    obtain ⟨s, h_over⟩ : ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1 := hB.mem_termsOver p hp
    obtain ⟨s₀, h_over₀⟩ : ∃ s : S.ResidueGL, p₀.2 ∈ S.termsOver c s p₀.1 := hB.mem_termsOver p₀ hp₀
    have h_zero : yᴴ * (x p - x p₀) = 0 := by
      rw [← conjTranspose_eq_zero, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_sub, Matrix.sub_mul, h_orth p hp, sub_self]
    have h_col : yᴴ *ᵥ (x p - x p₀).col i = 0 := funext fun a ↦ congrFun₂ h_zero a i
    exact coe_mem_complementLattice h_col
      (col_framePartX₀_sub_mem (mul_mem_termsOver_of_mem_classUnipotent₀ (hu p₀ hp₀) h_over₀)
        (mul_mem_termsOver_of_mem_classUnipotent₀ (hu p hp) h_over)
        ((hZ_moved p hp).trans (hZ_moved p₀ hp₀).symm) i)
  have h_index : (submoduleIndex (d • P) P : ℝ) = genIndex d.val ^ l :=
    submoduleIndex_smul_complementLattice hy h_rank hd_int
  have h_index_ne : submoduleIndex (d • P) P ≠ 0 := by
    exact_mod_cast h_index.trans_ne (pow_pos (genIndex_pos d) l).ne'
  have h_factor : ENNReal.ofReal ((genIndex d.val ^ l) ^ 𝔰.n) =
      ENNReal.ofReal ((submoduleIndex (d • P) P : ℝ) ^ card (Fin 𝔰.n)) := by
    rw [h_index, Fintype.card_fin]
  rw [h_factor]
  refine encard_le_of_colouring (fun p i ↦ ((↑) : E → 𝔸f E) ∘ (x p - x p₀).col i) h_index_ne h_mem
    fun D hD p₁ hp₁ h_congr ↦ ?_
  -- In one class `D` the parts in `X₀` are congruent modulo `d`; a move removes the difference.
  have h_join : ∀ p ∈ D, ∃ u' ∈ S.classUnipotent₀ c, framePartX₀ (u' * p.2) = x p₁ := by
    intro p hp
    have h_multiple (i : Fin (𝔰.ϱ + 1)) :
        ((↑) : E → 𝔸f E) ∘ (x p - x p₁).col i ∈ d • S.classLatticeX₀ c := by
      obtain ⟨v, hv, h_value⟩ : ∃ v ∈ P, d.val • v =
          ((↑) : E → 𝔸f E) ∘ (x p - x p₀).col i - ((↑) : E → 𝔸f E) ∘ (x p₁ - x p₀).col i :=
        (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (h_congr p hp p₁ hp₁ i)
      exact ⟨v, saturatedLattice_le _ _ hv, h_value.trans (by ext a; simp)⟩
    have h_moved_cellRank (q : S.Classes × S.G E) (hq : q ∈ B) : S.HasCellRank j (u q * q.2) :=
      (h_cellRank q hq).mul_of_mem_classUnipotent₀ (hu q hq)
    have hZ₁ : S.frameProducts (u p₁ * p₁.2) = Z := hZ_moved p₁ (hD hp₁)
    have hZ_eq : S.frameProducts (u p * p.2) = S.frameProducts (u p₁ * p₁.2) :=
      (hZ_moved p (hD hp)).trans hZ₁.symm
    obtain ⟨v, hv, h_moved⟩ : ∃ v ∈ S.classUnipotent₀ c, framePartX₀ (v * (u p * p.2)) = x p₁ :=
      (h_moved_cellRank p₁ (hD hp₁)).exists_framePartX₀_mul_eq_of_sub_mem
        (h_moved_cellRank p (hD hp)) hZ_eq (by rw [hZ₁, hd]) (by rwa [hZ₁]) h_multiple
    exact ⟨v * u p, mul_mem hv (hu p (hD hp)), by rwa [mul_assoc]⟩
  choose! u' hu' h_eq using h_join
  exact (hB.mono hD).encard_le_of_framePartX₀_eq (fun p hp ↦ h_cellRank p (hD hp))
    (fun p hp ↦ hZ p (hD hp)) hu' (fun p hp q hq ↦ (h_eq p hp).trans (h_eq q hq).symm) hd'

/-- **Lifts of `L`.** Let `E` be a CM field with a primitive 5040-th root of unity and `S`
admissible filling data over `E`. Take near terms `γ` of cell rank `j`, with frames different modulo
moves and one matrix of products `Z`, whose lattices `L_γ^M` contain the lattice `L ⊆ Λ ∩ X₀` of
corank `l` with the basis `y a`. Let `d` be `M` times the leading minor of order `j` of `Z`, and
`d' = S.frameModulus j Z`. Then there are at most `disc(L) ^ (2 ϱ) · [d] ^ (l n) · b ^ (366 n⁴
f) · [d'] ^ (n ϱ)` terms. Here `[d] = genIndex d` is the inverse of the factor by which `d` scales
Haar measure, `disc(L)` is the square root of the generalised index of the Gram determinant of a
basis of `L`, `b = S.b`, `n = ϱ + 1` and `f` is the number of infinite places. -/
lemma IsFrameSet.encard_le_of_le_termLattice (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) (hZ : ∀ p ∈ B, S.frameProducts p.2 = Z)
    (hy : HasLeftInv y) (h_rank : r + l = 𝔰.k) {a : GL (Fin r) (𝔸f E)}
    (h_le_classLattice : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_le_termLattice :
      ∀ p ∈ B, colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.termLattice c p.1 p.2)
    {d d' : (𝔸f E)ˣ} (hd : d.val = ((S.M * leadingMinor Z j : E) : 𝔸f E))
    (hd' : d'.val = ((S.frameModulus j Z : E) : 𝔸f E)) :
    B.encard ≤
      ENNReal.ofReal ((discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2) ^ 𝔰.ϱ) *
        (ENNReal.ofReal ((genIndex d.val ^ l) ^ 𝔰.n) *
          (ENNReal.ofReal (S.b ^ (366 * 𝔰.n ^ 4 * numInfPlaces E)) *
            ENNReal.ofReal ((genIndex d'.val ^ 𝔰.n) ^ 𝔰.ϱ))) := by
  -- Sort the rows of the lifts modulo the lattice `K` spanned by the Gram matrix of the basis of
  -- `L`; its index is the square of the discriminant.
  have h_lift : ∀ p ∈ B, ∃ w : Matrix (Fin 𝔰.ϱ) (Fin r) E, IsLift p.2 y a w :=
    fun p hp ↦ exists_isLift (h_le_termLattice p hp)
  choose! w hw using h_lift
  let K : Submodule (Ô E) (Fin r → 𝔸f E) :=
    colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ
  have h_index : (submoduleIndex K (intVectors (Ô E) (Fin r)) : ℝ) =
      discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 :=
    submoduleIndex_gram_eq_discriminant_sq hy h_le_classLattice
  have h_index_ne : submoduleIndex K (intVectors (Ô E) (Fin r)) ≠ 0 := by
    exact_mod_cast h_index.trans_ne
      (pow_pos (IsLatticeOfRank.discriminant_pos ⟨y, a, hy, rfl⟩) 2).ne'
  have h_factor :
      ENNReal.ofReal ((discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2) ^ 𝔰.ϱ) =
        ENNReal.ofReal ((submoduleIndex K (intVectors (Ô E) (Fin r)) : ℝ) ^ card (Fin 𝔰.ϱ)) := by
    rw [h_index, Fintype.card_fin]
  rw [h_factor]
  refine encard_le_of_colouring (fun p i ↦ (finAdeleMatrix (w p) * a.val) i) h_index_ne
    (fun p hp i ↦ (hw p hp).isIntMatrix i) fun D hD p₁ hp₁ h_congr ↦ ?_
  -- In one class `D` a move gives every frame the lift of `p₁`.
  have h_join : ∀ p ∈ D, ∃ u ∈ S.classUnipotent₀ c,
      (framePartX₀ (u * p.2))ᴴ * y = -((S.M : E) • ((isotropicRows Z)ᴴ * w p₁)) := by
    intro p hp
    rw [← hZ p (hD hp)]
    exact (hw p (hD hp)).exists_conjTranspose_framePartX₀_mul_eq_neg hy h_le_classLattice
      (h_congr p₁ hp₁ p hp)
  choose! u hu h_eq using h_join
  exact (hB.mono hD).encard_le_of_conjTranspose_mul_eq (fun p hp ↦ h_cellRank p (hD hp))
    (fun p hp ↦ hZ p (hD hp)) hp₁ hy h_rank hu
    (fun p hp ↦ (h_eq p hp).trans (h_eq p₁ hp₁).symm) hd hd'


/-- The terms of a frame set with one cell rank `j` and one matrix of products `Z`, whose lattices
`L_γ^M` contain a lattice `L` of corank `l` and discriminant at most `b ^ (n³ f)`, number at most
`b ^ ((366 n⁴ + 2 n³ (ϱ + l n + n ϱ)) f)`; here `n = ϱ + 1` is the length of the frame and `f` the
number of infinite places. -/
private lemma IsFrameSet.encard_le_of_frameProducts_eq (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, S.HasCellRank j p.2) {p₀ : S.Classes × S.G E} (hp₀ : p₀ ∈ B)
    (hZ : ∀ p ∈ B, S.frameProducts p.2 = S.frameProducts p₀.2) (hy : HasLeftInv y)
    (h_rank : r + l = 𝔰.k) {a : GL (Fin r) (𝔸f E)}
    (h_le_classLattice : colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.classLatticeX₀ c)
    (h_disc : discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ≤ S.discriminantBound)
    (h_le_termLattice :
      ∀ p ∈ B, colLattice (Ô E) (finAdeleMatrix y * a.val) ≤ S.termLattice c p.1 p.2) :
    B.encard ≤ ENNReal.ofReal (S.b ^ ((366 * 𝔰.n ^ 4 +
      2 * 𝔰.n ^ 3 * (𝔰.ϱ + l * 𝔰.n + 𝔰.n * 𝔰.ϱ)) * numInfPlaces E)) := by
  have hb : 1 ≤ S.b := S.one_le_b
  let N : ℝ := S.b ^ (2 * 𝔰.n ^ 3 * numInfPlaces E)
  have h_pos : 0 < discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) :=
    IsLatticeOfRank.discriminant_pos ⟨y, a, hy, rfl⟩
  have h_disc_sq : discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 ≤ N := by
    grw [h_disc, discriminantBound, ← pow_mul]
    exact pow_le_pow_right₀ hb (by lia)
  have h_minor : leadingMinor (S.frameProducts p₀.2) j ≠ 0 :=
    (h_cellRank p₀ hp₀).leadingMinor_ne_zero
  have hM_ne : (S.M : E) ≠ 0 := by simp [S.levelPrime_prime_and_ne, Nat.Prime.ne_zero]
  let d : (𝔸f E)ˣ := principalIdele
    (Units.mk0 (S.M * leadingMinor (S.frameProducts p₀.2) j) (mul_ne_zero hM_ne h_minor))
  let d' : (𝔸f E)ˣ := principalIdele
    (Units.mk0 (S.frameModulus j (S.frameProducts p₀.2)) (S.frameModulus_ne_zero h_minor))
  have hd_pos : 0 < genIndex d.val := genIndex_pos d
  have hd'_pos : 0 < genIndex d'.val := genIndex_pos d'
  have hd_le : genIndex d.val ≤ N := (hB.near p₀ hp₀).genIndex_M_mul_leadingMinor_le j
  have hd'_le : genIndex d'.val ≤ N := (hB.near p₀ hp₀).genIndex_frameModulus_le
  -- The three rounds, with every index replaced by the common bound `N = b ^ (2 n³ f)`.
  grw [hB.encard_le_of_le_termLattice (d := d) (d' := d') h_cellRank hZ hy h_rank h_le_classLattice
    h_le_termLattice (hd := rfl) (hd' := rfl), h_disc_sq, hd_le, hd'_le]
  simp (disch := positivity) only [← ofReal_mul]
  simp only [N, ← pow_mul, ← pow_add]
  exact le_of_eq (by ring_nf)

/-- **Frames over a lattice.** Let `L ⊆ Λ ∩ X₀` be a lattice of corank `l` and discriminant at most
`b ^ (n³ f)`, and `B` a frame set for the class `c`: near terms `(c', γ)` with `γ` over some block
`(c, s, c')` (that is, `h_c⁻¹ γ h_c'` is integral with reduction `s`), whose frames are different
modulo moves. Suppose that each term has a cell rank `j` and that `L ⊆ L_γ^M`. Then `B` has at most
`b ^ (2000 n⁶ (l + 1) f)` elements. Here `L_γ^M` is the lattice of the `v ∈ Λ ∩ X₀` such that some
vector of `v + M (Λ ∩ X)` is orthogonal to the frame of `γ`, where `Λ` is the lattice of `c`, `X`
the isotropic and `X₀` the anisotropic space; `b = S.b` is the size parameter, `n` the length of the
frame and `f` the number of infinite places. -/
theorem IsFrameSet.encard_le (hB : S.IsFrameSet c B)
    (h_cellRank : ∀ p ∈ B, ∃ j : Fin (𝔰.ϱ + 2), S.HasCellRank j p.2)
    (h_rank : r + l = 𝔰.k) {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (hL : IsLatticeOfRank r L)
    (h_le_classLattice : L ≤ S.classLatticeX₀ c) (h_disc : discriminant r L ≤ S.discriminantBound)
    (h_le_termLattice : ∀ p ∈ B, L ≤ S.termLattice c p.1 p.2) :
    B.encard ≤ ENNReal.ofReal (S.b ^ (2000 * 𝔰.n ^ 6 * (l + 1) * numInfPlaces E)) := by
  -- Fix the cell rank and the matrix of products; then sort in three rounds.
  have hb : 1 ≤ S.b := S.one_le_b
  obtain ⟨y, a, hy, rfl⟩ : ∃ (y : Matrix 𝔰.κ (Fin r) E) (a : GL (Fin r) (𝔸f E)),
      HasLeftInv y ∧ colLattice (Ô E) (finAdeleMatrix y * a.val) = L := hL
  choose! rankOf h_rankOf using h_cellRank
  have h_ranks : (Set.range fun p : B ↦ rankOf p).encard ≤
      ENNReal.ofReal (S.b ^ (2 * numInfPlaces E)) := by
    grw [Set.encard_le_card, ← varrho_add_two_le_b_pow, ofReal_natCast]
    simp
  let count : ℝ≥0∞ := ENNReal.ofReal (S.b ^ ((366 * 𝔰.n ^ 4 +
    2 * 𝔰.n ^ 3 * (𝔰.ϱ + l * 𝔰.n + 𝔰.n * 𝔰.ϱ)) * numInfPlaces E))
  have h_one_rank (j : Fin (𝔰.ϱ + 2)) (D : Set (S.Classes × S.G E)) (hD : D ⊆ B)
      (h_cellRank : ∀ p ∈ D, S.HasCellRank j p.2) :
      D.encard ≤ ENNReal.ofReal (S.b ^ (270 * 𝔰.n ^ 3 * numInfPlaces E)) * count := by
    refine encard_le_of_encard_range_le (fun p : D ↦ S.frameProducts p.val.2)
      (hB.mono hD).encard_range_frameProducts_le
      (R := fun p q ↦ S.frameProducts p.2 = S.frameProducts q.2) (fun _ _ h ↦ h) ?_
    intro C hC p₀ hp₀ hZ
    exact (hB.mono (hC.trans hD)).encard_le_of_frameProducts_eq
      (fun p hp ↦ h_cellRank p (hC hp)) hp₀ (fun p hp ↦ hZ p hp p₀ hp₀) hy h_rank
      h_le_classLattice h_disc fun p hp ↦ h_le_termLattice p (hD (hC hp))
  calc (B.encard : ℝ≥0∞)
      ≤ ENNReal.ofReal (S.b ^ (2 * numInfPlaces E)) *
          (ENNReal.ofReal (S.b ^ (270 * 𝔰.n ^ 3 * numInfPlaces E)) * count) := by
        refine encard_le_of_encard_range_le (fun p : B ↦ rankOf p) h_ranks
          (R := fun p q ↦ rankOf p = rankOf q) (fun _ _ h ↦ h) ?_
        intro D hD p₀ hp₀ h_same
        refine h_one_rank (rankOf p₀) D hD fun p hp ↦ ?_
        rw [← h_same p hp p₀ hp₀]
        exact h_rankOf p (hD hp)
    _ = ENNReal.ofReal (S.b ^ ((2 + 270 * 𝔰.n ^ 3 + (366 * 𝔰.n ^ 4 +
          2 * 𝔰.n ^ 3 * (𝔰.ϱ + l * 𝔰.n + 𝔰.n * 𝔰.ϱ))) * numInfPlaces E)) := by
        simp (disch := positivity) only [count, ← ofReal_mul, ← pow_add]
        ring_nf
    _ ≤ ENNReal.ofReal (S.b ^ (2000 * 𝔰.n ^ 6 * (l + 1) * numInfPlaces E)) :=
        ofReal_le_ofReal (pow_le_pow_right₀ hb (Nat.mul_le_mul_right _ (by lia)))

end Rounds

/-- Let `E` be a CM field with a primitive 5040-th root of unity and `S` admissible filling data
over `E`, of level `M = p₀ p₁` (`S.M`) and size parameter `b = S.b`. Let `Λ` be the lattice of the
class `c`, `X₀` the anisotropic space (of dimension `𝔰.k`), `X` the isotropic space, `n` the length
of the frame and `f` the number of infinite places. Let `L ⊆ Λ ∩ X₀` be a lattice of rank `r`, with
`r + l = 𝔰.k`, and discriminant at most `b ^ (n³ f)`. Then at most `b ^ (2000 n⁶ (l + 1) f)` pairs
`p = (c', γ)` with `S.IsNearTermAt c t p` have `L ⊆ S.termLattice c c' γ`. The condition
`S.IsNearTermAt c t p` says three things. First, `γ` is a near term from `c'` to `c` and is the
representative picked in its double coset. Second, `γ` has some cell rank `j`: from the index `j`
on, the flags of the standard frame and of `γ`'s frame share vectors, and the leading minor of order
`j` of their matrix of products is nonzero. Third, `γ` has label `t`, the position of its reduction
in its coset of `S.reducedImage besselS`, the image in `S.ResidueGL` of the integral points of the
Bessel group. -/
theorem encard_setOf_isNearTermAt_and_le_termLattice_le {c : S.Classes} {r l : ℕ}
    (t : S.reducedImage besselS)
    (h_rank : r + l = 𝔰.k) {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (hL : IsLatticeOfRank r L)
    (h_le_classLattice : L ≤ S.classLatticeX₀ c)
    (h_disc : discriminant r L ≤ S.discriminantBound) :
    {p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ L ≤ S.termLattice c p.1 p.2}.encard ≤
      ENNReal.ofReal (S.b ^ (2000 * 𝔰.n ^ 6 * (l + 1) * numInfPlaces E)) := by
  let B : Set (S.Classes × S.G E) :=
    {p : S.Classes × S.G E | S.IsNearTermAt c t p ∧ L ≤ S.termLattice c p.1 p.2}
  have h_near : ∀ p ∈ B, S.IsNear p.2 := by
    rintro p ⟨⟨⟨⟨h_near, -⟩, -⟩, -⟩, -⟩
    exact h_near
  have h_over : ∀ p ∈ B, ∃ s : S.ResidueGL, p.2 ∈ S.termsOver c s p.1 := by
    rintro p ⟨⟨-, s, h_over, -⟩, -⟩
    exact ⟨s, h_over⟩
  have h_cellRank : ∀ p ∈ B, ∃ i : Fin (𝔰.ϱ + 2), S.HasCellRank i p.2 := by
    rintro p ⟨⟨⟨-, h_cellRank⟩, -⟩, -⟩
    exact h_cellRank
  -- Terms of one label are determined by their frames modulo moves.
  have h_frames : S.IsFrameSet c B :=
    ⟨h_near, h_over, fun p hp q hq u hu u' hu' ↦ hp.1.eq_of_frameImage_eq hu hu' hq.1⟩
  exact h_frames.encard_le h_cellRank h_rank hL h_le_classLattice h_disc fun p hp ↦ hp.2

end New.Filling

end GrhPort2

-- New.Spanning.RemainingTerms.LatticesOfCorank
section GrhPort3

/-!
# Sums over lattices of given corank and small discriminant

This file bounds the sum of `(disc L) ^ (-k)` over all classes and all lattices `L ⊂ Λ ∩ X₀` of
given corank and small discriminant (`sum_discriminant_inv_le`).

Notions from other files:
* `X₀ = E ^ κ` is the hermitian space with the standard form, `k` is the cardinality of `κ`, and
  `k₀ = 𝔰.k₀` is a distinguished element of `κ`. `Gf E κ` is the finite adelic unitary group of
  `X₀`, and `stdLevel E κ` is the stabiliser of the standard lattice `Ô ^ κ` in it.
* `S.piN` is the finite idele `π̄` with `π π̄ = N`, and in the bounds `f = numInfPlaces E`.
* `S.Classes` is the set of double cosets of `Gf E κ` under the rational points and the level
  `S.sourceLevel`. If `g` is the chosen representative of the class `c`, then the lattice
  `S.classLatticeX₀ c`, also written `Λ ∩ X₀`, consists of the vectors `v` for which `g⁻¹ v` is
  integral with entry `k₀` divisible by `π̄`.
* `discriminant r L` is the square root of the generalised index `genIndex` of the Gram determinant
  of a basis of the lattice `L` of rank `r`.
-/

noncomputable section

namespace New.Filling

/-! ## Means over the classes, and cosets told apart by one row -/

section ClassesAndCosets

open Matrix ENNReal Finset Fintype DoubleCoset Subgroup

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- Let `A` be finite and nonempty with elements mapped by `a` into the finite adelic unitary group
`Gf E κ`, and let `f` be a function on `S.Classes`, the double cosets of this group under the
rational points and the level. If for every `u` the sum of `f` over the classes of the translates
`u * a φ`, `φ ∈ A`, is at most `card A * b`, then the sum of `f` over all classes is at most
`card S.Classes * b` (for `b ≥ 0`). -/
lemma sum_classes_le_of_sum_translates_le {A : Type} [Fintype A] [Nonempty A] (a : A → Gf E 𝔰.κ)
    (f : S.Classes → ℝ≥0∞) {b : ℝ} (hb : 0 ≤ b)
    (h_translates : ∀ u : Gf E 𝔰.κ, ∑ φ : A, f ⟦u * a φ⟧ ≤ .ofReal (card A * b)) :
    ∑ c : S.Classes, f c ≤ .ofReal (card S.Classes * b) := by
  -- `f` is finite, since every class is a term of one of the sums.
  have f_ne_top : ∀ c : S.Classes, f c ≠ ∞ := Quotient.ind fun g ↦ by
    obtain ⟨φ⟩ : Nonempty A := inferInstance
    simpa using
      sum_ne_top.mp (ne_top_of_le_ne_top ofReal_ne_top (h_translates (g / a φ))) φ (mem_univ φ)
  lift f to S.Classes → NNReal using f_ne_top
  -- The defect `δ = b - f` is a function on the double cosets.
  let δ (g : Gf E 𝔰.κ) : ℝ := b - f ⟦g⟧
  have δ_inv : ∀ γ ∈ stdRatPoints, ∀ k ∈ S.sourceLevel, ∀ g : Gf E 𝔰.κ, δ (γ * g * k) = δ g := by
    intro γ hγ k hk g
    have same_class : (⟦g⟧ : S.Classes) = ⟦γ * g * k⟧ :=
      Quotient.sound (DoubleCoset.rel_iff.mpr ⟨γ, hγ, k, hk, rfl⟩)
    simp only [δ, same_class]
  have δ_fixed : S.sourceLevel ≤ rightStabilizer δ := fun k hk g ↦ by
    simpa using δ_inv 1 (one_mem _) k hk g
  have δ_smooth : δ ∈ smoothInvariants stdRatPoints :=
    ⟨fun γ hγ g ↦ by simpa using δ_inv γ hγ 1 (one_mem _) g,
      isOpen_mono δ_fixed S.isLevel_sourceLevel.isOpen⟩
  -- The sum of the translates of `δ` is nonnegative, and the integral is translation invariant.
  have translates_nonneg (g : Gf E 𝔰.κ) : 0 ≤ ∑ φ : A, δ (g * a φ) := by
    have h_real : ((∑ φ : A, f ⟦g * a φ⟧ : NNReal) : ℝ) ≤ card A * b :=
      (le_ofReal_iff_toReal_le coe_ne_top (by positivity)).mp
        ((ofNNReal_finsetSum _ _).trans_le (h_translates g))
    simpa [δ] using h_real
  have integral_nonneg : 0 ≤ ∑ _φ : A, classIntegral stdRatPoints S.sourceLevel δ :=
    calc 0 ≤ classIntegral stdRatPoints S.sourceLevel fun g ↦ ∑ φ : A, δ (g * a φ) := by
          -- The integral is a weighted sum of values with nonnegative weights.
          refine mul_nonneg (by simp) (finsum_nonneg fun q ↦ mul_nonneg (by simp) ?_)
          exact translates_nonneg q.out
      _ = ∑ _φ : A, classIntegral stdRatPoints S.sourceLevel δ :=
          classIntegral_sum univ (fun _ ↦ AddMonoidHom.id ℝ) a (fun _ ↦ δ_smooth) fun _ ↦ rfl
  -- As `S.sourceLevel` fixes `δ`, its integral is the sum of `b - f c` over the classes `c`.
  have integral_eq :
      classIntegral stdRatPoints S.sourceLevel δ = ∑ c : S.Classes, (b - f c : ℝ) := by
    rw [classIntegral_eq_classSum δ_fixed, classSum_sourceLevel_eq_sum]
    exact sum_congr rfl fun c _ ↦ congrArg (fun d : S.Classes ↦ b - (f d : ℝ)) c.out_eq
  have h_real : ((∑ c : S.Classes, f c : NNReal) : ℝ) ≤ card S.Classes * b := by
    simpa [integral_eq, Fintype.card_pos] using integral_nonneg
  rw [← ofNNReal_finsetSum]
  exact (le_ofReal_iff_toReal_le coe_ne_top (by positivity)).mpr h_real

variable (S) in
/-- The rows `𝔰.k₀` of the matrices of `y⁻¹` and `y'⁻¹` are congruent modulo `S.piN`: their
difference maps every integral vector into `Ô π̄`. -/
abbrev InverseRowsCongruent (y y' : stdLevel E 𝔰.κ) : Prop :=
  let Y : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := (y⁻¹ : Gf E 𝔰.κ)
  let Y' : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := (y'⁻¹ : Gf E 𝔰.κ)
  colLattice (Ô E) (replicateRow Unit (Y 𝔰.k₀) - replicateRow Unit (Y' 𝔰.k₀)) ≤
    .comap (.proj ()) (Ô E ∙ S.piN.1)

/-- Let `y`, `y'` be integral unitary matrices whose inverses have congruent rows `𝔰.k₀` modulo the
idele `S.piN` of the filling `S` (`InverseRowsCongruent`). Then `y` and `y'` lie in the same coset
of the subgroup of elements that the inclusion `S.inclHFin` of `Gf E κ` in the unitary group of the
large space maps into the subgroup `S.latticeStabilizer` of integral matrices in the lattice
basis. -/
lemma inv_mul_mem_of_inverseRowsCongruent {y y' : stdLevel E 𝔰.κ}
    (h_congr : S.InverseRowsCongruent y y') :
    y⁻¹ * y' ∈ (S.latticeStabilizer.comap S.inclHFin).subgroupOf (stdLevel E 𝔰.κ) := by
  -- It is enough that row `k₀` of `y⁻¹ y'` is congruent to that of `1`.
  refine S.inclHFin_mem_latticeStabilizer_iff.2 ⟨(y⁻¹ * y').2, fun _ j ↦ ?_⟩
  -- Apply the difference of the rows to the integral column `j` of `y'`.
  let Y : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := ((y⁻¹ : stdLevel E 𝔰.κ) : Gf E 𝔰.κ)
  let Y' : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := ((y'⁻¹ : stdLevel E 𝔰.κ) : Gf E 𝔰.κ)
  let M : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := (y' : Gf E 𝔰.κ)
  let row : Matrix Unit 𝔰.κ (𝔸f E) := replicateRow Unit (Y 𝔰.k₀) - replicateRow Unit (Y' 𝔰.k₀)
  have h_image : row *ᵥ Mᵀ j ∈ colLattice (Ô E) row :=
    ⟨Mᵀ j, y'.2.isIntMatrix.transpose j, rfl⟩
  have h_entry : ((Y - Y') * M) 𝔰.k₀ j ∈ Ô E ∙ S.piN.1 := h_congr h_image
  simpa [M, Y, Y', Matrix.sub_mul] using h_entry

end ClassesAndCosets

/-!
## Lattices of given corank

The lattice of a class is the kernel of a row modulo `piN` on a unimodular lattice. One averages
over the rows and counts the rows that vanish modulo `piN` on a given lattice. One then sums over
the sublattices of finite index of a primitive lattice, and finally over the primitive lattices.
-/

section CrudeLattices

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

section Forms

variable {S : Filling E 𝔰}

variable (S) in
/-- The lattices of rank `r` in `L₀` with discriminant at most `S.discriminantBound`. -/
abbrev BoundedDiscSublattice (r : ℕ) (L₀ : Submodule (Ô E) (𝔰.κ → 𝔸f E)) : Type :=
  {L : Submodule (Ô E) (𝔰.κ → 𝔸f E) //
    IsLatticeOfRank r L ∧ L ≤ L₀ ∧ discriminant r L ≤ S.discriminantBound}

/-- The unimodular lattice `u Ô ^ κ`: the vectors `v` with `u⁻¹ v` integral. -/
abbrev unimodularLattice (u : Gf E 𝔰.κ) : Submodule (Ô E) (𝔰.κ → 𝔸f E) :=
  preimageLattice (Ô E) u.1.inv

variable (S) in
/-- The linear form "row `k₀` of `y⁻¹ u⁻¹`" on `u Ô ^ κ`, called the form of `y`, vanishes on `L`
modulo `piN`. -/
def RowVanishesModPiN (u : Gf E 𝔰.κ) (y : stdLevel E 𝔰.κ) (L : Submodule (Ô E) (𝔰.κ → 𝔸f E)) :
    Prop :=
  ∀ v ∈ L,
    (((y⁻¹ : Gf E 𝔰.κ) : Matrix 𝔰.κ 𝔰.κ (𝔸f E)) *ᵥ u.1.inv *ᵥ v) 𝔰.k₀ ∈ Ô E ∙ S.piN.1

variable (S) in
/-- The term `(disc L) ^ (-k)`, for the discriminant in rank `r`, if the form of `y` on `u Ô ^ κ`
vanishes on `L` modulo `piN`, and `0` otherwise. -/
def discWeightIfRowVanishes (u : Gf E 𝔰.κ) (y : stdLevel E 𝔰.κ) (r : ℕ) :
    Submodule (Ô E) (𝔰.κ → 𝔸f E) → ℝ≥0∞ :=
  {L : Submodule (Ô E) (𝔰.κ → 𝔸f E) | S.RowVanishesModPiN u y L}.indicator
    fun L ↦ ENNReal.ofReal (discriminant r L ^ 𝔰.k)⁻¹

variable (S) in
/-- The cosets in `stdLevel E κ` of the subgroup of elements that `inclHFin` maps into
`latticeStabilizer`: those whose row `k₀` is congruent to that of `1` modulo `piN`. They
parametrise the positions of the form modulo `piN`. -/
abbrev LatticeStabilizerCoset : Type :=
  stdLevel E 𝔰.κ ⧸ (S.latticeStabilizer.comap S.inclHFin).subgroupOf (stdLevel E 𝔰.κ)

/-! ### Unimodular lattices -/

omit [HasPrimitiveRoot5040 E] in
/-- Let the chosen representative of the class `c` be `η u y` with `η` rational and `y` integral,
and let `L` lie in the lattice `Λ ∩ X₀` of `c`, which consists of the vectors `v` for which
`(η u y)⁻¹ v` is integral with entry `k₀` divisible by `π̄ = S.piN`. Then `η⁻¹ L` lies in `u Ô ^ κ`,
and the form of `y` vanishes on it modulo `π̄`. -/
lemma map_le_and_rowVanishesModPiN_of_out_eq {c : S.Classes} {η : U (stdSpace E 𝔰.κ).J}
    {u : Gf E 𝔰.κ} {y : stdLevel E 𝔰.κ} (hc : c.out = (stdSpace E 𝔰.κ).embFin η * u * y)
    {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (h_le : L ≤ S.classLatticeX₀ c) :
    L.map ((finAdeleMatrix (η⁻¹ : GL 𝔰.κ E).val).mulVecLin.restrictScalars (Ô E)) ≤
      unimodularLattice u ∧
    S.RowVanishesModPiN u y
      (L.map ((finAdeleMatrix (η⁻¹ : GL 𝔰.κ E).val).mulVecLin.restrictScalars (Ô E))) := by
  let Y : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := ((y⁻¹ : stdLevel E 𝔰.κ) : Gf E 𝔰.κ)
  let H : Matrix 𝔰.κ 𝔰.κ (𝔸f E) := finAdeleMatrix (η⁻¹ : GL 𝔰.κ E).val
  have hH : H = ((stdSpace E 𝔰.κ).embFin η⁻¹ : Gf E 𝔰.κ) := by simp [H, -map_inv]
  have h_coord : S.classCoordX₀ c = middleInclusionMatrix 𝔰 S.piN * (Y * (u.1.inv * H)) := by
    rw [classCoordX₀, hc, _root_.mul_inv_rev, _root_.mul_inv_rev, ← map_inv, hH]
    -- The coercion to matrices respects products, and turns `u⁻¹` into `u.1.inv`.
    rfl
  -- For `v ∈ L` the vector `y⁻¹ u⁻¹ η⁻¹ v` is integral, with entry `k₀` divisible by `piN`.
  have h_vector (v : 𝔰.κ → 𝔸f E) (hv : v ∈ L) :
      Y *ᵥ u.1.inv *ᵥ H *ᵥ v ∈ intVectors (Ô E) 𝔰.κ ∧
      (Y *ᵥ u.1.inv *ᵥ H *ᵥ v) 𝔰.k₀ ∈ Ô E ∙ S.piN.1 := by
    have h_int : IsIntMatrix (Ô E)
        (middleInclusionMatrix 𝔰 S.piN * replicateCol Unit (Y *ᵥ u.1.inv *ᵥ H *ᵥ v)) := fun i j ↦ by
      -- `classLatticeX₀` consists of the vectors that `classCoordX₀` makes integral.
      have h_entry : (S.classCoordX₀ c *ᵥ v) i ∈ Ô E := h_le hv i
      rwa [h_coord, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at h_entry
    obtain ⟨h_all, h_row⟩ := S.isIntMatrix_middleInclusionMatrix_mul_iff.1 h_int
    exact ⟨fun i ↦ h_all i (), h_row ()⟩
  constructor
  · rintro _ ⟨v, hv, rfl⟩
    exact (mulVec_mem_intVectors_iff (inv_mem y.2)).1 (h_vector v hv).left
  · rintro _ ⟨v, hv, rfl⟩
    exact (h_vector v hv).right

/-- Let `E` contain a primitive 5040th root of unity, let `S` be filling data over `E`, and let the
chosen representative of the class `c` be `η u y` with `η` rational and `y` integral. The sum of
`(disc L) ^ (-k)`, `k = #κ`, over the lattices `L` of rank `r` and discriminant at most
`S.discriminantBound` in `Λ ∩ X₀` is at most the same sum over those in `u Ô ^ κ` on which the form
"row `𝔰.k₀` of `y⁻¹ u⁻¹`" vanishes modulo `S.piN`. -/
lemma tsum_discriminant_inv_le_of_out_eq {c : S.Classes} {η : U (stdSpace E 𝔰.κ).J} {u : Gf E 𝔰.κ}
    {y : stdLevel E 𝔰.κ} (hc : c.out = (stdSpace E 𝔰.κ).embFin η * u * y) (r : ℕ) :
    ∑' L : S.BoundedDiscSublattice r (S.classLatticeX₀ c),
      ENNReal.ofReal (discriminant r L.val ^ 𝔰.k)⁻¹ ≤
      ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
        S.discWeightIfRowVanishes u y r L.val := by
  -- The rational isometry `η⁻¹` moves the lattices injectively and preserves the discriminant.
  let H : Matrix 𝔰.κ 𝔰.κ E := (η⁻¹ : GL 𝔰.κ E).val
  let P : (𝔰.κ → 𝔸f E) →ₗ[Ô E] 𝔰.κ → 𝔸f E := (finAdeleMatrix H).mulVecLin.restrictScalars (Ô E)
  have hH : Hᴴ * H = 1 := by simpa [H] using mem_U.1 η⁻¹.2
  have h_inv : finAdeleMatrix Hᴴ * finAdeleMatrix H = 1 := by
    simpa only [Matrix.map_mul, Matrix.map_one, map_zero, map_one] using congrArg finAdeleMatrix hH
  have hP : Function.Injective P := injective_restrictScalars_mulVecLin h_inv
  have h_map (L : S.BoundedDiscSublattice r (S.classLatticeX₀ c)) :
      (IsLatticeOfRank r (L.1.map P) ∧ L.1.map P ≤ unimodularLattice u ∧
        discriminant r (L.1.map P) ≤ S.discriminantBound) ∧
      S.RowVanishesModPiN u y (L.1.map P) ∧ discriminant r (L.1.map P) = discriminant r L.1 := by
    obtain ⟨L, hL, h_le, h_small⟩ := L
    obtain ⟨h_rank, h_disc⟩ := hL.map_of_unitary hH
    obtain ⟨h_map_le, h_kills⟩ := map_le_and_rowVanishesModPiN_of_out_eq hc h_le
    exact ⟨⟨h_rank, h_map_le, h_disc.trans_le h_small⟩, h_kills, h_disc⟩
  let move (L : S.BoundedDiscSublattice r (S.classLatticeX₀ c)) :
    S.BoundedDiscSublattice r (unimodularLattice u) :=
    ⟨L.1.map P, (h_map L).1⟩
  have h_move : Function.Injective move := fun L L' h ↦
    Subtype.ext (Submodule.map_injective_of_injective hP (congrArg Subtype.val h))
  calc _ = ∑' L : S.BoundedDiscSublattice r (S.classLatticeX₀ c),
         S.discWeightIfRowVanishes u y r (move L).1 := by
        refine tsum_congr fun L ↦ ?_
        obtain ⟨-, h_kills, h_disc⟩ := h_map L
        rw [discWeightIfRowVanishes, Set.indicator_of_mem h_kills, h_disc]
    _ ≤ _ := tsum_comp_le_tsum_of_injective h_move fun L ↦ S.discWeightIfRowVanishes u y r L.1

omit [HasPrimitiveRoot5040 E] in
/-- Let `u` be in `Gf E 𝔰.κ`, and let `φ` be a coset in `stdLevel E 𝔰.κ` of the preimage under
`inclHFin` of `latticeStabilizer`, with chosen element `φ.out`. Then the chosen representative of
the class of `u * φ.out` in the double cosets `S.Classes` equals `embFin η * u * y`. Here `η` is
some rational point of the unitary group `U` of the standard form on `𝔰.κ`, and `y` is some element
of `stdLevel E 𝔰.κ` lying in the coset `φ`. Of the standing hypotheses `S.IsAdmissible`, only one is
used: the level `sourceLevel` of `S`, which defines the double cosets `S.Classes`, is the preimage
of K(M). -/
lemma exists_mk_out_eq_embFin_mul [S.IsAdmissible] (u : Gf E 𝔰.κ) (φ : S.LatticeStabilizerCoset) :
    ∃ (η : U (stdSpace E 𝔰.κ).J) (y : stdLevel E 𝔰.κ),
      (y : S.LatticeStabilizerCoset) = φ ∧
      (⟦u * φ.out⟧ : S.Classes).out = (stdSpace E 𝔰.κ).embFin η * u * y := by
  obtain ⟨_, ⟨η, rfl⟩, g, hg, h_out⟩ : ∃ γ ∈ stdRatPoints (E := E), ∃ g ∈ S.sourceLevel,
      (⟦u * φ.out⟧ : S.Classes).out = γ * (u * φ.out : Gf E 𝔰.κ) * g :=
    (DoubleCoset.eq ..).1 (DoubleCoset.out_eq' ..).symm
  have hg_level : S.inclHFin g ∈ S.principalLevel := IsAdmissible.sourceLevel_eq.le hg
  have hg_stab : S.inclHFin g ∈ S.latticeStabilizer :=
    (S.principalLevel_eq_unitaryLevel.le hg_level).1
  refine ⟨η, φ.out * ⟨g, S.isLevel_sourceLevel.le hg⟩, ?_, h_out.trans (by simp [mul_assoc])⟩
  exact (QuotientGroup.mk_mul_of_mem φ.out hg_stab).trans φ.out_eq

/-! ### Forms and sublattices -/

variable (S) in
/-- The generalised index of `S.piN` is `N ^ f`, where `N = π π̄` and `f` is the number of
infinite places of `E`. -/
lemma genIndex_piN_eq_pow : genIndex S.piN.val = S.N ^ numInfPlaces E := by
  have h_sq : genIndex S.piN.1 ^ 2 = (S.N ^ numInfPlaces E) ^ 2 := by
    rw [← genIndex_natCast, ← S.piN_mul_star, map_mul, genIndex_star, sq]
  exact (pow_left_inj₀ (genIndex_pos _).le (by positivity) two_ne_zero).1 h_sq

omit [HasPrimitiveRoot5040 E] in
/-- A vector lies in `d Ô ^ ι` if and only if its multiple by `d⁻¹` is integral. -/
lemma mem_smul_intVectors_iff {ι : Type} {d : (𝔸f E)ˣ} {v : ι → 𝔸f E} :
    v ∈ d • intVectors (Ô E) ι ↔ d⁻¹ • v ∈ intVectors (Ô E) ι := by
  refine ⟨?_, fun hv ↦ ⟨d⁻¹ • v, hv, smul_inv_smul d v⟩⟩
  rintro ⟨w, hw : w ∈ intVectors (Ô E) ι, rfl⟩
  simpa [inv_smul_smul, ← Units.smul_def] using hw

omit [HasPrimitiveRoot5040 E] in
/-- Let `U` be invertible with `U` and `U⁻¹` integral, and let `m` be its first `r` columns
`firstCols e U`. Two forms `v`, `w` are congruent modulo `d` if their values on the other columns
of `U` are, and if their values on `m A`, divided by `d`, differ by a combination of the rows of
`A` with integral coefficients. -/
lemma sub_mem_smul_intVectors_of_values {π : Type} [Fintype π] [DecidableEq π] {r l : ℕ}
    {e : Fin r ⊕ Fin l ≃ π} {U : GL π (𝔸f E)} (hU : U ∈ intGL π (Ô E))
    {A : GL (Fin r) (𝔸f E)} {d : (𝔸f E)ˣ} {v w : π → 𝔸f E}
    (h_rows : d⁻¹ • v ᵥ* (firstCols e U * A.val) - d⁻¹ • w ᵥ* (firstCols e U * A.val) ∈
      colLattice (Ô E) A.valᵀ)
    (h_rest : (fun i : Fin l ↦ (v ᵥ* U.val) (e (.inr i)) - (w ᵥ* U.val) (e (.inr i))) ∈
      d • intVectors (Ô E) (Fin l)) :
    v - w ∈ d • intVectors (Ô E) π := by
  obtain ⟨s, hs_int, hs : A.valᵀ *ᵥ s =
    d⁻¹ • v ᵥ* (firstCols e U * A.val) - d⁻¹ • w ᵥ* (firstCols e U * A.val)⟩ := h_rows
  let z : π → 𝔸f E := d⁻¹ • (v - w)
  have h_first : z ᵥ* firstCols e U = s := by
    refine vecMul_injective_of_isUnit A.isUnit ?_
    show (z ᵥ* firstCols e U) ᵥ* A.val = s ᵥ* A.val
    rw [← mulVec_transpose A.val s, hs, vecMul_vecMul, smul_vecMul, sub_vecMul, smul_sub]
  have h_values : z ᵥ* U.val ∈ intVectors (Ô E) π := by
    intro p
    obtain ⟨i | i, rfl⟩ := e.surjective p
    · rw [show (z ᵥ* U.val) (e (.inl i)) = s i from congrFun h_first i]
      exact hs_int i
    · simpa only [z, smul_vecMul, sub_vecMul, Pi.smul_apply, Pi.sub_apply] using
        mem_smul_intVectors_iff.1 h_rest i
  refine mem_smul_intVectors_iff.2 ?_
  simpa only [mulVec_transpose, vecMul_vecMul, U.mul_inv, vecMul_one] using
    hU.isIntMatrix_inv.transpose.mulVec h_values

/-- **Few forms vanish on a sublattice.** Let the CM field `E` contain a primitive 5040th root of
unity. Let `m` be a basis of a primitive sublattice of rank `r` and corank `l` in `Ô ^ π`, and let
`L` be its sublattice with the basis `m A`. For `a` in a set `B` let `Y a` be integral linear forms
whose values on `L` are divisible by the integral idele `d` and which are pairwise incongruent
modulo `d`. Then `B` has at most `[det A] [d] ^ l` elements, where `[·]` is the generalised index
and `[det A]` is the index of `L` in the primitive sublattice. -/
lemma encard_le_of_vecMul_mem_smul {α π : Type} [Fintype π] {r l : ℕ} {B : Set α}
    (Y : α → π → 𝔸f E) {m : Matrix π (Fin r) (𝔸f E)} {A : GL (Fin r) (𝔸f E)} {d : (𝔸f E)ˣ}
    (hY : ∀ a ∈ B, Y a ∈ intVectors (Ô E) π) (hm : IsPrimitiveMatrix (Ô E) m)
    (h_rank : r + l = card π) (hA : IsIntMatrix (Ô E) A.val) (hd : d.val ∈ Ô E)
    (h_kills : ∀ a ∈ B, Y a ᵥ* (m * A.val) ∈ d • intVectors (Ô E) (Fin r))
    (h_incongruent : ∀ a ∈ B, ∀ b ∈ B, Y a - Y b ∈ d • intVectors (Ô E) π → a = b) :
    B.encard ≤ ENNReal.ofReal (genIndex A.val.det * genIndex d.val ^ l) := by
  classical
  -- Extend `m` to a basis `U` of `Ô ^ π`, and write the values of `Y a` on `m A` as `d W a`. The
  -- class of `W a` modulo the rows of `A` fixes the values on `m` modulo `d`, and the values on the
  -- other `l` basis vectors have `[d] ^ l` classes modulo `d`.
  let e : Fin r ⊕ Fin l ≃ π := equivOfCardEq (by simpa using h_rank)
  obtain ⟨U, hU, rfl⟩ : ∃ U ∈ intGL π (Ô E), m = firstCols e U :=
    (isValuationPair_Ô.exists_firstCols_iff e).2 hm
  let W (a : α) : Fin r → 𝔸f E := d⁻¹ • Y a ᵥ* (firstCols e U * A.val)
  let rest (a : α) (i : Fin l) : 𝔸f E := (Y a ᵥ* U.val) (e (.inr i))
  have h_rest_int (a : α) (ha : a ∈ B) : rest a ∈ intVectors (Ô E) (Fin l) := fun i ↦ by
    simpa only [mulVec_transpose] using hU.isIntMatrix.transpose.mulVec (hY a ha) (e (.inr i))
  have hW_int (a : α) (ha : a ∈ B) : W a ∈ intVectors (Ô E) (Fin r) :=
    mem_smul_intVectors_iff.1 (h_kills a ha)
  have hA_pos : 0 < genIndex A.val.det := genIndex_pos A.det
  have h_index : (submoduleIndex (colLattice (Ô E) A.valᵀ) (intVectors (Ô E) (Fin r)) : ℝ) =
      genIndex A.val.det := by
    rw [← det_transpose]
    exact submoduleIndex_colLattice_intVectors (M := transposeGL A) hA.transpose
  have h_unique (a : α) (ha : a ∈ B) (b : α) (hb : b ∈ B)
      (h_rows : W a - W b ∈ colLattice (Ô E) A.valᵀ)
      (h_rest : rest a - rest b ∈ d • intVectors (Ô E) (Fin l)) : a = b :=
    h_incongruent a ha b hb (sub_mem_smul_intVectors_of_values hU h_rows h_rest)
  -- Sort the forms by the class of `W a`, and those in one such class by the class of `rest a`.
  have h_class (C : Set α) (hC : C ⊆ B)
      (h_rows : ∀ a ∈ C, ∀ b ∈ C, W a - W b ∈ colLattice (Ô E) A.valᵀ) :
      C.encard ≤ ENNReal.ofReal (genIndex d.val ^ l) := by
    refine (encard_le_of_colouring (fun a (_ : Unit) ↦ rest a) (submoduleIndex_smul_ne_zero hd)
      (fun a ha _ ↦ h_rest_int a (hC ha)) (x := 1) fun D hD _ _ h_rest ↦ ?_).trans_eq ?_
    · have h_single : D.encard ≤ 1 := Set.encard_le_one_iff.2 fun a b ha hb ↦
        h_unique a (hC (hD ha)) b (hC (hD hb)) (h_rows a (hD ha) b (hD hb)) (h_rest a ha b hb ())
      exact_mod_cast h_single
    · rw [submoduleIndex_smul_intVectors hd, card_unit, pow_one, mul_one, Fintype.card_fin]
  have h_finite : submoduleIndex (colLattice (Ô E) A.valᵀ) (intVectors (Ô E) (Fin r)) ≠ 0 :=
    mod_cast h_index.trans_ne hA_pos.ne'
  refine (encard_le_of_colouring (fun a (_ : Unit) ↦ W a) h_finite (fun a ha _ ↦ hW_int a ha)
    fun C hC _ _ h_rows ↦ h_class C hC fun a ha b hb ↦ h_rows a ha b hb ()).trans_eq ?_
  rw [h_index, card_unit, pow_one, ofReal_mul hA_pos.le]

/-- Let `E` contain a primitive 5040th root of unity, and let `S` be filling data over `E` with
prime `N = π π̄` and `π̄ = S.piN`. The set `S.LatticeStabilizerCoset` is the quotient of `stdLevel`,
the group of integral unitary matrices on `κ`, by its subgroup of matrices whose row `𝔰.k₀` is
congruent to that of `1` modulo `π̄`. Let `y φ` be an element of each such coset `φ`,
let `V` have codimension `l`, and let `A` be invertible over the finite adeles, with integral
entries. Let `m = sublatticeBasis u.val.val_inv V` be the basis of the adelic points of `V` in
`u Ô ^ κ`. Then for at most `[det A] (N ^ f) ^ l` cosets `φ` the form "row `𝔰.k₀` of
`(y φ)⁻¹ u⁻¹`" vanishes modulo `π̄` on the lattice with basis `m A`. Here `[·]` is the generalised
index and `f` is the number of infinite places. -/
lemma encard_rowVanishesModPiN_le (u : Gf E 𝔰.κ) {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ)
    {V : Submodule E (𝔰.κ → E)} {l : ℕ}
    (h_rank : finrank E V + l = 𝔰.k) {A : GL (Fin (finrank E V)) (𝔸f E)}
    (hA : IsIntMatrix (Ô E) A.val) :
    {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ)
        (colLattice (Ô E) ((sublatticeBasis u.val.val_inv V).val * A.val))}.encard ≤
      ENNReal.ofReal (genIndex A.val.det * (S.N ^ numInfPlaces E) ^ l) := by
  -- Count the rows `k₀` of the `(y φ)⁻¹` modulo `piN`; congruent rows belong to one coset.
  let m : Matrix 𝔰.κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis u.1.val_inv V).1
  let B : Set S.LatticeStabilizerCoset :=
    {φ | S.RowVanishesModPiN u (y φ) (colLattice (Ô E) (m * A.1))}
  let row (φ : S.LatticeStabilizerCoset) : 𝔰.κ → 𝔸f E :=
    (((y φ)⁻¹ : stdLevel E 𝔰.κ) : Gf E 𝔰.κ).val.val 𝔰.k₀
  have h_kills (φ : S.LatticeStabilizerCoset) (hφ : φ ∈ B) : row φ ᵥ* (u.1.inv * m * A.1) ∈
      S.piN • intVectors (Ô E) (Fin (finrank E V)) := by
    have h_entry (i : Fin (finrank E V)) : ∃ a ∈ Ô E,
        S.piN * a = (row φ ᵥ* (u.1.inv * m * A.1)) i := by
      rw [Matrix.mul_assoc]
      obtain ⟨a, ha, h_value⟩ := mem_span_singleton_iff_exists_mul.1 (hφ _ (col_mem_colLattice i))
      exact ⟨a, ha, h_value.symm⟩
    choose a ha h_value using h_entry
    exact ⟨a, ha, funext h_value⟩
  have h_apart (φ : S.LatticeStabilizerCoset) (_ : φ ∈ B) (φ' : S.LatticeStabilizerCoset)
    (_ : φ' ∈ B)
      (h_congr : row φ - row φ' ∈ S.piN • intVectors (Ô E) 𝔰.κ) : φ = φ' := by
    obtain ⟨a, ha, h_value⟩ := h_congr
    rw [← hy φ, ← hy φ']
    refine QuotientGroup.eq.2 (inv_mul_mem_of_inverseRowsCongruent (colLattice_le fun i ↦ ?_))
    -- Entry `i` of the difference of the two rows is `π̄ a i`.
    exact mem_span_singleton_iff_exists_mul.2 ⟨a i, ha i, (congrFun h_value i).symm⟩
  rw [← S.genIndex_piN_eq_pow]
  exact encard_le_of_vecMul_mem_smul row (fun φ _ ↦ (y φ).2.isIntMatrix_inv 𝔰.k₀)
    (isPrimitiveMatrix_mul_sublatticeBasis u.1.val_inv V) h_rank hA S.piN_mem h_kills h_apart

/-- Let `E` contain a primitive 5040th root of unity, and let `S` be filling data over `E` with
prime `N = π π̄` and `π̄ = S.piN`. The set `S.LatticeStabilizerCoset` is the quotient of `stdLevel`,
the group of integral unitary matrices on `κ`, by its subgroup of matrices whose row `𝔰.k₀` is
congruent to that of `1` modulo `π̄`. Let `y φ` be an element of each such coset `φ`, and let
`L ⊂ u Ô ^ κ` be a lattice of rank `r` and corank `l`. There is a subspace `V` of dimension `r` such
that `L` has a finite index `i` in the lattice `saturatedLattice` of adelic points of `V` in
`u Ô ^ κ`, `disc L` is `i` times the discriminant of that lattice, and for at most `i (N ^ f) ^ l`
of the `φ` the form "row `𝔰.k₀` of `(y φ)⁻¹ u⁻¹`" takes values divisible by `π̄` on `L`
(`RowVanishesModPiN`). -/
lemma exists_saturatedLattice_encard_rowVanishesModPiN_le (u : Gf E 𝔰.κ)
    {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ) {r l : ℕ}
    (h_rank : r + l = 𝔰.k)
    {L : Submodule (Ô E) (𝔰.κ → 𝔸f E)} (hL : IsLatticeOfRank r L) (h_le : L ≤ unimodularLattice u) :
    ∃ V : Submodule E (𝔰.κ → E),
      finrank E V = r ∧
      L ≤ saturatedLattice u.val.val_inv V ∧
      submoduleIndex L (saturatedLattice u.val.val_inv V) ≠ 0 ∧
      discriminant r L = sublatticeDiscriminant u.val.val_inv V *
        submoduleIndex L (saturatedLattice u.val.val_inv V) ∧
      {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ) L}.encard ≤ ENNReal.ofReal
        (submoduleIndex L (saturatedLattice u.val.val_inv V) * (S.N ^ numInfPlaces E) ^ l) := by
  -- `L` has a basis `m A`, with `m` a basis of the saturated lattice; the index is `[det A]`.
  obtain ⟨V, A, rfl, hA, rfl, h_disc⟩ :
      ∃ (V : Submodule E (𝔰.κ → E)) (A : GL (Fin (finrank E V)) (𝔸f E)),
        finrank E V = r ∧ IsIntMatrix (Ô E) A.1 ∧
        colLattice (Ô E) ((sublatticeBasis u.1.val_inv V).1 * A.1) = L ∧
        discriminant r L = sublatticeDiscriminant u.1.val_inv V * genIndex A.1.det :=
    hL.exists_eq_colLattice_sublatticeBasis_mul u.1.val_inv h_le
  let m : Matrix 𝔰.κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis u.1.val_inv V).1
  have hm : IsPrimitiveMatrix (Ô E) (u.1.inv * m) :=
    isPrimitiveMatrix_mul_sublatticeBasis u.1.val_inv V
  have h_inv : HasLeftInv m := by
    obtain ⟨p, -, hp⟩ := hm.right
    exact ⟨p * u.1.inv, by rw [Matrix.mul_assoc, hp]⟩
  have h_index : submoduleIndex (colLattice (Ô E) (m * A.1)) (saturatedLattice u.1.val_inv V) =
      genIndex A.1.det := submoduleIndex_colLattice_mul h_inv hA
  refine ⟨V, rfl, colLattice_mul_le m hA, ?_, by rw [h_index, h_disc], ?_⟩
  · exact Nat.cast_ne_zero.1 (h_index.trans_ne (genIndex_pos A.det).ne')
  · rw [h_index]
    exact encard_rowVanishesModPiN_le u hy h_rank hA

/-- Let `d, i ≥ 1` be real numbers with `d i ≤ H`, and let `r ≤ k`. Then `i (d i) ^ (-k)` is at most
`H ^ (μ + 2) d ^ (-k-1) i ^ (-r-μ)` for every `μ`. -/
lemma mul_inv_pow_le_of_mul_le {d i H : ℝ} (hd : 1 ≤ d) (hi : 1 ≤ i) (hH : d * i ≤ H) {r k : ℕ}
    (hr : r ≤ k) (μ : ℕ) :
    i * ((d * i) ^ k)⁻¹ ≤ H ^ (μ + 2) * ((d ^ (k + 1))⁻¹ * i⁻¹ ^ (r + μ)) := by
  have hi_le : i ≤ H := (le_mul_of_one_le_left (by positivity) hd).trans hH
  have hH_pos : 0 < H := by linarith
  calc i * ((d * i) ^ k)⁻¹
    _ = i * (d * i) ^ (μ + 1) * (d ^ (k + μ + 1) * i ^ (k + μ + 1))⁻¹ := by
      field_simp
      ring
    _ ≤ H * H ^ (μ + 1) * (d ^ (k + 1) * i ^ (r + μ))⁻¹ := by
      have hd_pow : d ^ (k + 1) ≤ d ^ (k + μ + 1) := pow_le_pow_right₀ hd (by lia)
      have hi_pow : i ^ (r + μ) ≤ i ^ (k + μ + 1) := pow_le_pow_right₀ hi (by lia)
      gcongr
    _ = H ^ (μ + 2) * ((d ^ (k + 1))⁻¹ * i⁻¹ ^ (r + μ)) := by ring

/-- For a finite adelic unitary `u` and a subspace `V` of `E ^ κ`, the lattice of the adelic points
of `V` in `u Ô ^ κ` has discriminant at least `1`. -/
lemma one_le_sublatticeDiscriminant_unimodular (u : Gf E 𝔰.κ) (V : Submodule E (𝔰.κ → E)) :
    1 ≤ sublatticeDiscriminant u.val.val_inv V := by
  refine one_le_sublatticeDiscriminant u.1.val_inv V fun m hm ↦ ?_
  -- As `u⁻¹` is unitary, the Gram matrix of `m` is that of the integral matrix `u⁻¹ m`.
  have h_unitary : (u.1.inv)ᴴ * u.1.inv = 1 := by simpa using mem_U.1 u⁻¹.2
  have h_gram : (u.1.inv * m)ᴴ * (u.1.inv * m) = mᴴ * m := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ u.1.inv, h_unitary,
      Matrix.one_mul]
  rw [← h_gram]
  exact hm.conjTranspose.mul hm

/-- The weight of the subspace `V` of `E ^ κ`: it is `d ^ (-k-1)` if `V` has codimension `l`, with
`d` the discriminant of the lattice of the adelic points of `V` in `u Ô ^ κ`, and `0` otherwise. -/
abbrev subspaceDiscWeight (u : Gf E 𝔰.κ) (l : ℕ) (V : Submodule E (𝔰.κ → E)) : ℝ≥0∞ :=
  if finrank E V + l = 𝔰.k then ENNReal.ofReal (sublatticeDiscriminant u.1.val_inv V ^ (𝔰.k + 1))⁻¹
    else 0

omit [HasPrimitiveRoot5040 E] in
/-- Let `u` be in `Gf E 𝔰.κ`, let `y` assign an element `y φ` of `stdLevel E 𝔰.κ` to each coset `φ`
in `S.LatticeStabilizerCoset`, and let `L` be an `Ô`-submodule of `𝔸f E ^ 𝔰.κ`. The sum over these
cosets `φ` of the weights `S.discWeightIfRowVanishes u (y φ) r L` equals the number of cosets `φ`
for which the form of `y φ` vanishes on `L` modulo `piN`, times `(discriminant r L ^ 𝔰.k)⁻¹`. -/
lemma sum_discWeightIfRowVanishes_eq_encard_mul [Fintype S.LatticeStabilizerCoset] (u : Gf E 𝔰.κ)
    (y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ) (r : ℕ) (L : Submodule (Ô E) (𝔰.κ → 𝔸f E)) :
    ∑ φ : S.LatticeStabilizerCoset, S.discWeightIfRowVanishes u (y φ) r L =
      {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ) L}.encard *
        ENNReal.ofReal (discriminant r L ^ 𝔰.k)⁻¹ := by
  rw [← tsum_set_const,
    _root_.tsum_subtype _ fun _ : S.LatticeStabilizerCoset ↦
      ENNReal.ofReal (discriminant r L ^ 𝔰.k)⁻¹,
    tsum_fintype]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  by_cases h_kills : S.RowVanishesModPiN u (y φ) L <;> simp [discWeightIfRowVanishes, h_kills]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `S` be filling data over `E` with shape `𝔰`, and let `u` be in `Gf E 𝔰.κ`. The set
`S.LatticeStabilizerCoset` is the quotient of `stdLevel`, the group of integral unitary matrices on
`κ`, by its subgroup of matrices whose row `k₀` is congruent to that of `1` modulo `S.piN`. Let
`y φ` be an element of each such coset `φ`, and call row `k₀` of `(y φ)⁻¹ u⁻¹` the form of `φ`. Let
`k = #κ`, let `r + l = k`, and let `L` be a lattice of rank `r` in `u Ô ^ κ` with discriminant at
most `H`. Then `L` has a finite index `i` in the lattice of the adelic points in `u Ô ^ κ` of some
subspace `V`. Moreover, the sum of `(disc L) ^ (-k)` over the `φ` whose form vanishes on `L` modulo
`S.piN` is at most `(N ^ f) ^ l H ^ (μ + 2) * subspaceDiscWeight u l V * i ^ (-dim V - μ)`, for any
natural number `μ`. Here `subspaceDiscWeight u l V` is `d ^ (-k-1)` if `V` has codimension `l`, with
`d` the discriminant of that lattice of `V`, and `0` otherwise. `N` is the prime of `S`, `H` is
`discriminantBound` and `f` is the number of infinite places. -/
lemma exists_sum_discWeightIfRowVanishes_le [Fintype S.LatticeStabilizerCoset] (u : Gf E 𝔰.κ)
    {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ)
    {r l : ℕ} (h_rank : r + l = 𝔰.k) (μ : ℕ) (L : S.BoundedDiscSublattice r (unimodularLattice u)) :
    ∃ V : Submodule E (𝔰.κ → E),
      (L.val ≤ saturatedLattice u.val.val_inv V ∧
        submoduleIndex L.val (saturatedLattice u.val.val_inv V) ≠ 0) ∧
      ∑ φ : S.LatticeStabilizerCoset, S.discWeightIfRowVanishes u (y φ) r L.val ≤
        ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (μ + 2)) *
          (subspaceDiscWeight u l V *
            (submoduleIndex L.val (saturatedLattice u.val.val_inv V) : ℝ≥0∞)⁻¹ ^
              (finrank E V + μ)) := by
  obtain ⟨L, hL, h_le, h_small⟩ := L
  -- At most `i (N ^ f) ^ l` forms vanish on `L`, and each of them contributes `(d i) ^ (-k)`.
  obtain ⟨V, rfl, h_sat, h_index, h_disc, h_forms⟩ :=
    exists_saturatedLattice_encard_rowVanishesModPiN_le u hy h_rank hL h_le
  refine ⟨V, ⟨h_sat, h_index⟩, ?_⟩
  set d : ℝ := sublatticeDiscriminant u.1.val_inv V
  set i : ℕ := submoduleIndex L (saturatedLattice u.1.val_inv V)
  have hd : 1 ≤ d := one_le_sublatticeDiscriminant_unimodular u V
  have hi : (1 : ℝ) ≤ i := Nat.one_le_cast.2 h_index.pos
  have hi_pos : (0 : ℝ) < i := one_pos.trans_le hi
  have h_di : d * i ≤ S.discriminantBound := h_disc.ge.trans h_small
  have h_exponents : i * ((d * i) ^ 𝔰.k)⁻¹ ≤
      S.discriminantBound ^ (μ + 2) * ((d ^ (𝔰.k + 1))⁻¹ * (i : ℝ)⁻¹ ^ (finrank E V + μ)) :=
    mul_inv_pow_le_of_mul_le hd hi h_di (Nat.le.intro h_rank) μ
  have discriminantBound_nonneg : 0 ≤ S.discriminantBound :=
    (hL.discriminant_pos.trans_le h_small).le
  calc ∑ φ : S.LatticeStabilizerCoset, S.discWeightIfRowVanishes u (y φ) (finrank E V) L
    _ = {φ : S.LatticeStabilizerCoset | S.RowVanishesModPiN u (y φ) L}.encard *
          ENNReal.ofReal ((d * i) ^ 𝔰.k)⁻¹ := by
      rw [sum_discWeightIfRowVanishes_eq_encard_mul, h_disc]
    _ ≤ ENNReal.ofReal (i * (S.N ^ numInfPlaces E) ^ l) * ENNReal.ofReal ((d * i) ^ 𝔰.k)⁻¹ := by
      gcongr
    _ = ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * (i * ((d * i) ^ 𝔰.k)⁻¹)) := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm (i : ℝ), mul_assoc]
    _ ≤ ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (μ + 2) *
          ((d ^ (𝔰.k + 1))⁻¹ * (i : ℝ)⁻¹ ^ (finrank E V + μ))) := by
      grw [h_exponents, mul_assoc]
    _ = ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (μ + 2)) *
          (ENNReal.ofReal (d ^ (𝔰.k + 1))⁻¹ * ENNReal.ofReal (i : ℝ)⁻¹ ^ (finrank E V + μ)) := by
      rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (inv_pos.2 hi_pos).le,
        ← ENNReal.ofReal_mul (p := (d ^ (𝔰.k + 1))⁻¹) (by positivity)]
    _ = ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (μ + 2)) *
          (subspaceDiscWeight u l V * (i : ℝ≥0∞)⁻¹ ^ (finrank E V + μ)) := by
      rw [subspaceDiscWeight, ite_eq_left h_rank, ENNReal.ofReal_inv_of_pos hi_pos,
        ENNReal.ofReal_natCast]

/-- Let `u` be in the finite adelic unitary group `Gf E 𝔰.κ`, let `V` be a subspace of `E ^ 𝔰.κ`,
and let `Λ = saturatedLattice u.1.val_inv V` be the lattice of adelic points of `V` in `u Ô ^ 𝔰.κ`.
Here `𝔰.k = #𝔰.κ` is the size of the index set of the shape `𝔰`, and `𝔰.ϱ` is its number of
hyperbolic planes. The sum of `[Λ : M] ^ (-dim V - 2 𝔰.ϱ - 4)` over the sublattices `M` of finite
index in `Λ` is at most `2 ^ 𝔰.k`. The filling data `S : Filling E 𝔰` are used only for a bound on
the degree of `E` in terms of `𝔰.ϱ`. -/
lemma tsum_index_saturatedLattice_le (S : Filling E 𝔰) (u : Gf E 𝔰.κ) (V : Submodule E (𝔰.κ → E)) :
    ∑' M : {M : Submodule (Ô E) (𝔰.κ → 𝔸f E) // M ≤ saturatedLattice u.val.val_inv V ∧
        submoduleIndex M (saturatedLattice u.val.val_inv V) ≠ 0},
      (submoduleIndex M.val (saturatedLattice u.val.val_inv V) : ℝ≥0∞)⁻¹ ^
        (finrank E V + (2 * 𝔰.ϱ + 4)) ≤ 2 ^ 𝔰.k := by
  -- The sum is bounded by a power of the ideal zeta sum at `2 ϱ + 4`, which is at most `2`.
  have h_zeta_pow : idealZeta (Ô E) (2 * 𝔰.ϱ + 4) ^ (𝔰.ϱ + 1) ≤ ENNReal.ofReal (1 + 2⁻¹ ^ 0) := by
    simpa only [zero_add] using idealZeta_intAdeles_pow_le 0 S.mul_finrank_le_pow
  have h_zeta : idealZeta (Ô E) (2 * 𝔰.ϱ + 4) ≤ 2 := le_two_of_pow_le_ofReal h_zeta_pow
  have h_rank : finrank E V ≤ 𝔰.k := V.finrank_le.trans_eq (finrank_fintype_fun_eq_card E)
  calc _ ≤ idealZeta (Ô E) (2 * 𝔰.ϱ + 4) ^ finrank E V :=
      (isLatticeOfRank_saturatedLattice u.1.val_inv V).tsum_submoduleIndex_inv_pow_le _
    _ ≤ 2 ^ finrank E V := by gcongr
    _ ≤ 2 ^ 𝔰.k := pow_le_pow_right₀ one_le_two h_rank

/-! ### The sum over the forms and the lattices in a unimodular lattice -/

/-- Let `S` be filling data over the CM field `E` with shape `𝔰`, and let `u` be in the finite
adelic unitary group `Gf E 𝔰.κ`. The set `S.LatticeStabilizerCoset` is the quotient of `stdLevel`,
the group of integral unitary matrices on `κ`, by its subgroup of matrices whose row `k₀` is
congruent to that of `1` modulo `S.piN`. Let `y φ` be an element of each such coset `φ`, and call
row `k₀` of `(y φ)⁻¹ u⁻¹` the form of `φ`. Let `r + l = k = #κ`. Take the sum of `(disc L) ^ (-k)`
over the pairs of a coset `φ` and a lattice `L` of rank `r` in `u Ô ^ κ` with discriminant at most
`H` on which the form of `φ` vanishes modulo `S.piN`. This sum is at most `(N ^ f) ^ l H ^ (2 ϱ + 6)
(200 f k rd) ^ (f (k + 1) l) 2 ^ k`. Here `N` is the prime of `S`, `H` is `discriminantBound`, `ϱ`
is the number of hyperbolic planes of `𝔰`, `f` is the number of infinite places and `rd` is the root
discriminant of `E`. -/
lemma sum_tsum_discWeightIfRowVanishes_le [Fintype S.LatticeStabilizerCoset] (u : Gf E 𝔰.κ)
    {y : S.LatticeStabilizerCoset → stdLevel E 𝔰.κ}
    (hy : ∀ φ : S.LatticeStabilizerCoset, (y φ : S.LatticeStabilizerCoset) = φ)
    {r l : ℕ} (h_rank : r + l = 𝔰.k) :
    ∑ φ : S.LatticeStabilizerCoset, ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
        S.discWeightIfRowVanishes u (y φ) r L.val ≤
      ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2)) *
        (ENNReal.ofReal ((200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^
          (numInfPlaces E * (𝔰.k + 1) * l)) * 2 ^ 𝔰.k) := by
  -- Each `L` is a sublattice of finite index in the saturated lattice of some subspace `V`. Sort
  -- the `L` by `V`, and sum first over the sublattices and then over the subspaces.
  set C : ℝ≥0∞ :=
    ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2))
  let Sub (V : Submodule E (𝔰.κ → E)) : Type :=
    {M : Submodule (Ô E) (𝔰.κ → 𝔸f E) // M ≤ saturatedLattice u.1.val_inv V ∧
      submoduleIndex M (saturatedLattice u.1.val_inv V) ≠ 0}
  let w (V : Submodule E (𝔰.κ → E)) (M : Sub V) : ℝ≥0∞ :=
    (submoduleIndex M.1 (saturatedLattice u.1.val_inv V) : ℝ≥0∞)⁻¹ ^ (finrank E V + (2 * 𝔰.ϱ + 4))
  have h_span (L : S.BoundedDiscSublattice r (unimodularLattice u)) :
      ∃ (V : Submodule E (𝔰.κ → E)) (M : Sub V), M.1 = L.1 ∧
        ∑ φ : S.LatticeStabilizerCoset, S.discWeightIfRowVanishes u (y φ) r L.1 ≤ C *
          (subspaceDiscWeight u l V * w V M) := by
    obtain ⟨V, h_sub, h_term⟩ := exists_sum_discWeightIfRowVanishes_le u hy h_rank (2 * 𝔰.ϱ + 4) L
    exact ⟨V, ⟨L.1, h_sub⟩, rfl, h_term⟩
  choose span M hM h_term using h_span
  let sort (L : S.BoundedDiscSublattice r (unimodularLattice u)) : Σ V : Submodule E (𝔰.κ → E),
    Sub V :=
    ⟨span L, M L⟩
  have h_sort : Function.Injective sort := by
    intro L L' h
    have h_eq : (sort L).snd.val = (sort L').snd.val := by rw [h]
    exact Subtype.ext (by rwa [← hM L, ← hM L'])
  calc _ = ∑' L : S.BoundedDiscSublattice r (unimodularLattice u), ∑ φ : S.LatticeStabilizerCoset,
          S.discWeightIfRowVanishes u (y φ) r L.1 :=
      (Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable).symm
    _ ≤ ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
          C * (subspaceDiscWeight u l (span L) * w (span L) (M L)) := ENNReal.tsum_le_tsum h_term
    _ ≤ ∑' p : Σ V : Submodule E (𝔰.κ → E), Sub V, C * (subspaceDiscWeight u l p.1 * w p.1 p.2) :=
      tsum_comp_le_tsum_of_injective h_sort fun p ↦ C * (subspaceDiscWeight u l p.1 * w p.1 p.2)
    _ = C * ∑' V : Submodule E (𝔰.κ → E), subspaceDiscWeight u l V * ∑' M : Sub V, w V M := by
      simp only [ENNReal.tsum_sigma', ENNReal.tsum_mul_left]
    _ ≤ C * ((∑' V : Submodule E (𝔰.κ → E), subspaceDiscWeight u l V) * 2 ^ 𝔰.k) := by
      rw [← ENNReal.tsum_mul_right]
      gcongr with V
      exact S.tsum_index_saturatedLattice_le u V
    _ ≤ _ := by
      gcongr
      -- The weight vanishes off the subspaces of codimension `l`.
      have h_support : Function.support (subspaceDiscWeight u l) ⊆
          {V : Submodule E (𝔰.κ → E) | finrank E V + l = Fintype.card 𝔰.κ} :=
        fun V hV ↦ of_not_not fun h_codim ↦ hV (ite_eq_right h_codim)
      have h_weight (V : {V : Submodule E (𝔰.κ → E) // finrank E V + l = Fintype.card 𝔰.κ}) :
          subspaceDiscWeight u l V.val = ENNReal.ofReal
            (sublatticeDiscriminant u.1.val_inv V.val ^ (𝔰.k + 1))⁻¹ :=
        ite_eq_left V.property
      rw [← tsum_subtype_eq_of_support_subset h_support]
      exact (tsum_congr h_weight).trans_le (tsum_sublatticeDiscriminant_inv_le u l)

end Forms

/-! ### The constants and the sum over all classes -/

omit [HasPrimitiveRoot5040 E] in
/-- The number `S.tailScale = b ^ (k f / 4)` is nonnegative, as the size parameter `b` is. Here
`k = |κ|` and `f` is the number of infinite places of `E`. -/
lemma tailScale_nonneg (S : Filling E 𝔰) [S.IsAdmissible] : 0 ≤ S.tailScale := by
  have hb : 0 < S.b := by linarith [S.thousand_le_b]
  rw [tailScale]
  positivity

/-- For every natural number `ϱ`, with `n = ϱ + 1`, the number `1 + n ^ 3 (2 ϱ + 6) + 1` is at
most `10 ^ 5 n ^ 9`. This bounds an exponent of the size parameter in
`pow_mul_discriminantBound_pow_le`. -/
lemma add_mul_succ_pow_three_le (ϱ : ℕ) :
    1 + (ϱ + 1) ^ 3 * (2 * ϱ + 4 + 2) + 1 ≤ 10 ^ 5 * (ϱ + 1) ^ 9 := by
  have h_one : 1 ≤ (ϱ + 1) ^ 9 := Nat.one_le_pow _ _ ϱ.succ_pos
  have h_linear : 2 * ϱ + 4 + 2 ≤ 6 * (ϱ + 1) := by lia
  have h_cube : (ϱ + 1) ^ 3 ≤ (ϱ + 1) ^ 8 := by gcongr; lia
  calc 1 + (ϱ + 1) ^ 3 * (2 * ϱ + 4 + 2) + 1
    _ ≤ (ϱ + 1) ^ 9 + (ϱ + 1) ^ 8 * (6 * (ϱ + 1)) + (ϱ + 1) ^ 9 := by gcongr
    _ = 8 * (ϱ + 1) ^ 9 := by ring
    _ ≤ 10 ^ 5 * (ϱ + 1) ^ 9 := Nat.mul_le_mul_right _ (by norm_num)

section

omit [HasPrimitiveRoot5040 E]

/-- Let `S` be filling data that satisfy the standing hypotheses `IsAdmissible`. The product
`b ^ f H ^ (2 ϱ + 6) 2 ^ k` is at most `tailScale = b ^ (k f / 4)`. Here `b` is the size parameter
of `S`, `k = #κ`, `f` is the number of infinite places of `E`, and
`H = discriminantBound = b ^ (n ^ 3 f)` with `n = ϱ + 1`. -/
lemma pow_mul_discriminantBound_pow_le (S : Filling E 𝔰) [S.IsAdmissible] :
    S.b ^ numInfPlaces E * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) * 2 ^ 𝔰.k ≤ S.tailScale := by
  have hb : 2 ≤ S.b := by linarith [S.thousand_le_b]
  have discriminantBound_nonneg : 0 ≤ S.discriminantBound := pow_nonneg (zero_le_two.trans hb) _
  have h_two : (2 : ℝ) ^ 𝔰.k ≤ S.b ^ numInfPlaces E :=
    (by gcongr : (2 : ℝ) ^ 𝔰.k ≤ S.b ^ 𝔰.k).trans (pow_le_pow_right₀ S.one_le_b S.k_le_f)
  have h_exponent : 1 + 𝔰.n ^ 3 * (2 * 𝔰.ϱ + 4 + 2) + 1 ≤ 10 ^ 5 * 𝔰.n ^ 9 :=
    add_mul_succ_pow_three_le 𝔰.ϱ
  calc S.b ^ numInfPlaces E * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) * 2 ^ 𝔰.k
    _ ≤ S.b ^ numInfPlaces E * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) * S.b ^ numInfPlaces E := by
      gcongr
    _ = S.b ^ ((1 + 𝔰.n ^ 3 * (2 * 𝔰.ϱ + 4 + 2) + 1) * numInfPlaces E) := by
      rw [discriminantBound]
      ring
    _ ≤ S.tailScale := pow_le_tailScale (Nat.mul_le_mul_right _ h_exponent)

/-- Let `S` be filling data that satisfy the standing hypotheses `IsAdmissible`, among them
`N ≤ b ^ (60 (ϱ + 1))`. The product `N ^ f (200 f k rd) ^ (f (k + 1))` is at most
`tailScale = b ^ (k f / 4)`. Here `N` is the prime and `b` the size parameter of `S`, `k = #κ`, `f`
is the number of infinite places and `rd` the root discriminant of `E`. -/
lemma pow_mul_mul_rootDiscr_pow_le_tailScale (S : Filling E 𝔰) [S.IsAdmissible] :
    S.N ^ numInfPlaces E *
      (200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1)) ≤
      S.tailScale := by
  -- Compare the thousandth powers, which are bounded by powers of `b`.
  have hb : 0 < S.b := by linarith [S.thousand_le_b]
  have h_rd : 0 < rootDiscr E := rootDiscr_pos E
  have h_exponent : 60 * 𝔰.n * 1000 + (𝔰.k + 1) ≤ 250 * 𝔰.k := by
    have hk : 1000 * (2 * 𝔰.ϱ + 2) ≤ 𝔰.k := S.thousand_mul_le_k
    have hn : 𝔰.n = 𝔰.ϱ + 1 := rfl
    lia
  refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) S.tailScale_nonneg ?_
  set X : ℝ := 200 * (numInfPlaces E * 𝔰.k) * rootDiscr E
  have hX : 0 ≤ X := by positivity
  calc (S.N ^ numInfPlaces E * X ^ (numInfPlaces E * (𝔰.k + 1))) ^ 1000
    _ = (S.N ^ 1000 * (X ^ 1000) ^ (𝔰.k + 1)) ^ numInfPlaces E := by
      simp only [mul_pow, ← pow_mul]
      ring_nf
    _ ≤ ((S.b ^ (60 * 𝔰.n)) ^ 1000 * S.b ^ (𝔰.k + 1)) ^ numInfPlaces E := by
      gcongr
      exacts [IsAdmissible.N_le, S.mul_rootDiscr_pow_le]
    _ ≤ (S.b ^ (250 * 𝔰.k)) ^ numInfPlaces E := by
      rw [← pow_mul, ← pow_add]
      gcongr
      exact S.one_le_b
    _ = (S.b ^ (𝔰.k * numInfPlaces E)) ^ 250 := by ring
    _ = S.tailScale ^ 1000 := by rw [← tailScale_pow_four, ← pow_mul]

/-- Let `S` be filling data that satisfy the standing hypotheses `IsAdmissible`, among them
`N ≤ b ^ (60 (ϱ + 1))`. For every `l`, the constant `(N ^ f) ^ l H ^ (2 ϱ + 6) (200 f
k rd) ^ (f (k + 1) l) 2 ^ k` of `sum_tsum_discWeightIfRowVanishes_le` is at most
`tailScale ^ (l + 1) / b ^ f`. Here `N` is the prime and `b` the size parameter of `S`, `k = #κ`,
`f` is the number of infinite places and `rd` the root discriminant of `E`,
`H = discriminantBound = b ^ ((ϱ + 1) ^ 3 f)` and `tailScale = b ^ (k f / 4)`. -/
lemma mul_rootDiscr_pow_le_tailScale_pow_div (S : Filling E 𝔰) [S.IsAdmissible] (l : ℕ) :
    (S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) *
        ((200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1) * l) *
          2 ^ 𝔰.k) ≤
      S.tailScale ^ (l + 1) / S.b ^ numInfPlaces E := by
  have hb : 0 < S.b := by linarith [S.thousand_le_b]
  have h_rd : 0 < rootDiscr E := rootDiscr_pos E
  have discriminantBound_nonneg : 0 ≤ S.discriminantBound := pow_nonneg hb.le _
  have hτ : 0 ≤ S.tailScale := S.tailScale_nonneg
  rw [le_div_iff₀ (by positivity)]
  calc _ = S.b ^ numInfPlaces E * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) * 2 ^ 𝔰.k *
        (S.N ^ numInfPlaces E *
          (200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1))) ^ l := by
        rw [pow_mul _ _ l]
        ring
    _ ≤ S.tailScale * S.tailScale ^ l := by
      gcongr
      · exact S.pow_mul_discriminantBound_pow_le
      · exact S.pow_mul_mul_rootDiscr_pow_le_tailScale
    _ = S.tailScale ^ (l + 1) := by ring

end

/-- **Lattices of given corank.** Let `S` be filling data, with prime `N = π π̄` and size parameter
`b`, that satisfy the standing hypotheses `IsAdmissible`; those used are the form of the level,
`N ≤ b ^ (60 (ϱ + 1))`, the lower bounds `1000 ≤ b` and `5 ≤ N`, and a lower bound for an index. Let
`k₀ = 𝔰.k₀` be the distinguished index in `κ` given by the shape `𝔰`, and let `r + l = k = #κ`. For
a class `c` in the double coset space `S.Classes` of `U(X₀)`, with chosen representative `g`, the
lattice `classLatticeX₀ c` consists of the adelic vectors `v` such that `g⁻¹ v` is integral with
entry `k₀` divisible by `π̄`. Take the sum of `(disc L) ^ (-k)` over all `c` and all lattices `L` of
rank `r` in that lattice with `disc L ≤ discriminantBound = b ^ ((ϱ + 1) ^ 3 f)`. This sum is at
most `tailScale ^ (l + 1)` times the number of classes divided by `N ^ (k f)`. -/
theorem sum_discriminant_inv_le {S : Filling E 𝔰} [S.IsAdmissible] {r l : ℕ}
    (h_rank : r + l = 𝔰.k) :
    ∑ c : S.Classes, ∑' L : {L : Submodule (Ô E) (𝔰.κ → 𝔸f E) // IsLatticeOfRank r L ∧
        L ≤ S.classLatticeX₀ c ∧ discriminant r L ≤ S.discriminantBound},
      ENNReal.ofReal (discriminant r L.val ^ 𝔰.k)⁻¹ ≤
      .ofReal (card S.Classes / S.N ^ (𝔰.k * numInfPlaces E) * S.tailScale ^ (l + 1)) := by
  -- The mean over the classes is a mean over `u` of the mean over the lattice stabilizer cosets
  -- `φ`, of which there are at least `(N ^ k / b) ^ f`.
  have hb : 0 < S.b := by linarith [S.thousand_le_b]
  have hN : (0 : ℝ) < S.N := by linarith [S.five_le_N]
  have hτ : 0 ≤ S.tailScale := S.tailScale_nonneg
  have discriminantBound_nonneg : 0 ≤ S.discriminantBound := pow_nonneg hb.le _
  have h_rd : 0 < rootDiscr E := rootDiscr_pos E
  have h_card : (S.N ^ 𝔰.k / S.b) ^ numInfPlaces E ≤ (Nat.card S.LatticeStabilizerCoset : ℝ) :=
    IsAdmissible.le_relIndex
  have h_card_pos : (0 : ℝ) < Nat.card S.LatticeStabilizerCoset := h_card.trans_lt' (by positivity)
  have : Fintype S.LatticeStabilizerCoset :=
    Subgroup.fintypeOfIndexNeZero (Nat.cast_pos.1 h_card_pos).ne'
  rw [mul_comm_div]
  refine sum_classes_le_of_sum_translates_le (fun φ : S.LatticeStabilizerCoset ↦ φ.out.1) _
    (by positivity) fun u ↦ ?_
  have h_rep : ∀ φ : S.LatticeStabilizerCoset, ∃ (η : U (stdSpace E 𝔰.κ).J) (y : stdLevel E 𝔰.κ),
      (y : S.LatticeStabilizerCoset) = φ ∧
        (⟦u * φ.out⟧ : S.Classes).out = (stdSpace E 𝔰.κ).embFin η * u * y :=
    exists_mk_out_eq_embFin_mul u
  choose η y hy h_out using h_rep
  calc ∑ φ : S.LatticeStabilizerCoset, ∑' L :
         S.BoundedDiscSublattice r (S.classLatticeX₀ ⟦u * φ.out⟧),
        ENNReal.ofReal (discriminant r L.1 ^ 𝔰.k)⁻¹
    _ ≤ ∑ φ : S.LatticeStabilizerCoset, ∑' L : S.BoundedDiscSublattice r (unimodularLattice u),
          S.discWeightIfRowVanishes u (y φ) r L.1 :=
      Finset.sum_le_sum fun φ _ ↦ tsum_discriminant_inv_le_of_out_eq (h_out φ) r
    _ ≤ ENNReal.ofReal ((S.N ^ numInfPlaces E) ^ l * S.discriminantBound ^ (2 * 𝔰.ϱ + 4 + 2) *
          ((200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ (numInfPlaces E * (𝔰.k + 1) * l) *
            2 ^ 𝔰.k)) := by
      refine (sum_tsum_discWeightIfRowVanishes_le u hy h_rank).trans_eq ?_
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow two_pos.le,
        ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (S.tailScale ^ (l + 1) / S.b ^ numInfPlaces E) :=
      ENNReal.ofReal_le_ofReal (S.mul_rootDiscr_pow_le_tailScale_pow_div l)
    _ = ENNReal.ofReal ((S.N ^ 𝔰.k / S.b) ^ numInfPlaces E *
          (S.tailScale ^ (l + 1) / S.N ^ (𝔰.k * numInfPlaces E))) := by
      congr 1
      rw [div_pow, ← pow_mul]
      field_simp
    _ ≤ ENNReal.ofReal
          (card S.LatticeStabilizerCoset *
            (S.tailScale ^ (l + 1) / S.N ^ (𝔰.k * numInfPlaces E))) := by
      grw [h_card, Nat.card_eq_fintype_card]

end CrudeLattices

end New.Filling

end

end GrhPort3

-- New.Spanning.RemainingTerms.Count
section GrhPort4

/-!
# The sum over pairs of near terms

For a fixed class `c`, a pair of near terms over a block `(c, s, c')` is sorted by its label, a
component of `s` in the reduced image of the Bessel subgroup, and by its common lattice. Over a
given lattice and label there are few terms, and the sum over the lattices is bounded.

The main notions used in the statements:
* a class `c : S.Classes` is a double coset of the unitary group of the definite space `X₀` at the
  finite adeles, with representative `h_c`;
* a block is a triple `(c, s, c')`, with `s` in the finite group `S.ResidueGL`. A rational isometry
  `γ` is a term over it if `h_c⁻¹ γ h_c'` is integral with reduction `s`;
* `S.IsNearPairOverAgreeingBlock c c' q`: the two terms in `q` are near, are the chosen
  representatives of their double cosets, have a cell rank, and lie over one block `(c, s, c')`
  whose `s` agrees (`S.Agrees s`);
* `commonLink γ γ'`: the subspace of `X₀` that two terms have in common; its dimension is the rank
  of their common lattice `L₁₂ = S.pairLattice c c' γ γ'`, which has corank `l` if this dimension is
  `k - l`;
* `S.termLattice c c' γ`: the lattice `L_γ ⊆ Λ ∩ X₀` of a term, where `Λ` is the adelic lattice of
  the class `c` and `Λ ∩ X₀` is `S.classLatticeX₀ c`.

The main result is `New.Filling.sum_pairDiscriminant_inv_le`.
-/

namespace New.Filling

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- If every index `i` is related by `R` to some `y` of the same weight, and at most `x` indices are
related to each `y`, then the sum over the indices is at most `x` times the sum over the `y`. -/
lemma tsum_le_tsum_mul_of_encard_le {I Y : Type} {v : I → ℝ≥0∞} {w : Y → ℝ≥0∞} {x : ℝ≥0∞}
    (R : I → Y → Prop) (h_cover : ∀ i : I, ∃ y : Y, R i y ∧ v i = w y)
    (h_fibre : ∀ y : Y, {i : I | R i y}.encard ≤ x) : ∑' i : I, v i ≤ (∑' y : Y, w y) * x := by
  choose chosenY h_over h_weight using h_cover
  calc ∑' i, v i = ∑' y, ∑' i : chosenY ⁻¹' {y}, v i := (ENNReal.tsum_fiberwise v chosenY).symm
    _ ≤ ∑' y, w y * x := ENNReal.tsum_le_tsum fun y ↦ by
      have h_const (i : chosenY ⁻¹' {y}) : v i = w y := by
        rw [h_weight i, show chosenY i = y from i.2]
      have h_subset : chosenY ⁻¹' {y} ⊆ {i : I | R i y} :=
        fun i (hi : chosenY i = y) ↦ by simpa [hi] using h_over i
      rw [tsum_congr h_const, tsum_set_const, mul_comm]
      grw [h_subset, h_fibre]
    _ = (∑' y, w y) * x := ENNReal.tsum_mul_right

/-- For positive `n` and `l ≤ n ^ 3`, twice the exponent `2000 n ^ 6 (l + 1) f` in the
count of the terms over a lattice is at most `10 ^ 5 n ^ 9 f`. -/
lemma two_mul_count_exponent_le {n f l : ℕ} (hn : 0 < n) (hl : l ≤ n ^ 3) :
    2 * (2000 * n ^ 6 * (l + 1) * f) ≤ 10 ^ 5 * n ^ 9 * f := by
  have h_cube : 1 ≤ n ^ 3 := Nat.pow_pos hn
  have h_corank : n ^ 6 * (l + 1) * f ≤ n ^ 6 * (n ^ 3 + n ^ 3) * f := by gcongr
  nlinarith [Nat.zero_le (n ^ 9 * f)]

variable (S) in
/-- The terms `γ` and `γ'` from the class `c'` to the class `c` both have the label `t`
(`S.IsNearTermAt`), and their common lattice `S.pairLattice c c' γ γ'` is a lattice in `Λ ∩ X₀` that
lies in the lattices `S.termLattice` of both terms and whose rank is the dimension of
`commonLink γ γ'`, the subspace of `X₀` that the terms share. -/
structure IsLabelledPair (c c' : S.Classes) (t : S.reducedImage besselS) (γ γ' : S.G E) : Prop where
  /-- The first term is near and has the label `t`. -/
  isNearTermAt_left : S.IsNearTermAt c t (c', γ)
  /-- The second term is near and has the label `t`. -/
  isNearTermAt_right : S.IsNearTermAt c t (c', γ')
  /-- The common lattice lies in the lattice of the first term. -/
  le_termLattice_left : S.pairLattice c c' γ γ' ≤ S.termLattice c c' γ
  /-- The common lattice lies in the lattice of the second term. -/
  le_termLattice_right : S.pairLattice c c' γ γ' ≤ S.termLattice c c' γ'
  /-- The common lattice lies in `Λ ∩ X₀`. -/
  le_classLatticeX₀ : S.pairLattice c c' γ γ' ≤ S.classLatticeX₀ c
  /-- The rank of the common lattice is the dimension of the subspace that the terms share. -/
  isLatticeOfRank : IsLatticeOfRank (finrank E (commonLink γ γ')) (S.pairLattice c c' γ γ')

/-- Let `E` be a CM field with a primitive 5040th root of unity, `S` admissible filling data of
shape `𝔰` over `E`, and `c`, `c'` classes. A near pair consists of two rational isometries `γ`, `γ'`
that are near, chosen in their double cosets and of some cell rank, and lie over one block
`(c, s, c')`: both `h_c⁻¹ γ h_c'` and `h_c⁻¹ γ' h_c'` are integral with the same reduction `s`,
which agrees (`S.Agrees s`). Such a pair has a common label `t`, and the lattices `S.termLattice` of
both terms contain their common lattice `S.pairLattice c c' γ γ'`. This is a lattice in
`Λ ∩ X₀ = S.classLatticeX₀ c`. -/
lemma exists_isLabelledPair_of_isNearPairOverAgreeingBlock [S.IsAdmissible] {c c' : S.Classes}
    {γ γ' : S.G E} (h_pair : S.IsNearPairOverAgreeingBlock c c' (γ, γ')) :
    ∃ t : S.reducedImage besselS, S.IsLabelledPair c c' t γ γ' := by
  obtain ⟨⟨h_near, h_level⟩, ⟨h_near', h_level'⟩, s, hs, h_over, h_over'⟩ := h_pair
  -- The label is that of the block `(c, s, c')` over which both terms lie. The common lattice is
  -- cut out of the intersection of the lattices of the two terms, each of which lies in `Λ ∩ X₀`.
  have h_le_inf : S.pairLattice c c' γ γ' ≤ S.termLattice c c' γ ⊓ S.termLattice c c' γ' :=
    inf_le_right
  exact ⟨(Subgroup.groupEquivQuotientProdSubgroup s).2,
    { isNearTermAt_left := ⟨⟨h_near, _, h_level⟩, s, h_over, rfl⟩
      isNearTermAt_right := ⟨⟨h_near', _, h_level'⟩, s, h_over', rfl⟩
      le_termLattice_left := h_le_inf.trans inf_le_left
      le_termLattice_right := h_le_inf.trans inf_le_right
      le_classLatticeX₀ := (h_le_inf.trans inf_le_left).trans inf_le_left
      isLatticeOfRank := isLatticeOfRank_pairLattice hs h_over h_over' h_level h_level' }⟩

variable (S) in
/-- The lattices `L ⊆ Λ ∩ X₀` of rank `r` with discriminant at most `S.discriminantBound`. -/
abbrev ClassBoundedDiscLattice (c : S.Classes) (r : ℕ) : Type :=
  {L : Submodule (Ô E) (𝔰.κ → 𝔸f E) // IsLatticeOfRank r L ∧
    L ≤ S.classLatticeX₀ c ∧ discriminant r L ≤ S.discriminantBound}

variable (S) in
/-- The near pairs over a block `(c, s, c')` with agreeing `s`
(`S.IsNearPairOverAgreeingBlock c c'`) whose common lattice has corank `l` and discriminant at most
`S.discriminantBound`. -/
def boundedDiscNearPairs (l : ℕ) (c c' : S.Classes) : Set (S.G E × S.G E) :=
  {q : S.G E × S.G E | S.IsNearPairOverAgreeingBlock c c' q ∧
    finrank E (commonLink q.1 q.2) + l = 𝔰.k ∧
    S.pairDiscriminant c c' q.1 q.2 ≤ S.discriminantBound}

/-- Let `E` be a CM field with a primitive 5040th root of unity and `f` infinite places, `S`
admissible filling data of shape `𝔰` over `E` with size parameter `b = S.b`, and `c` a class, with
adelic lattice `Λ`. Let `n = 𝔰.n`, let `k = 𝔰.k` be the dimension of the definite space `X₀`, and
let `l ≤ n³`, `r + l = k`. A near pair over `(c, c')` is two near, chosen terms over one block
`(c, s, c')` with `s` agreeing; its common lattice `L₁₂ ⊆ Λ ∩ X₀` has rank the dimension of the
subspace of `X₀` that the terms share, and corank `l` if this rank is `r`. The sum of
`(disc L₁₂) ^ (-k)` over all classes `c'` and all such pairs with corank `l` and discriminant at
most `S.discriminantBound = b ^ (n³ f)` is at most the number of labels, times the sum of
`(disc L) ^ (-k)` over the lattices `L ⊆ Λ ∩ X₀` of rank `r` with the same bound on the
discriminant, times `S.tailScale = b ^ (k f / 4)`. -/
lemma sum_pairDiscriminant_inv_le_tsum [S.IsAdmissible] {c : S.Classes} {r l : ℕ}
    (hl_le : l ≤ 𝔰.n ^ 3) (h_rank : r + l = 𝔰.k) :
    ∑ c' : S.Classes, ∑' q : S.boundedDiscNearPairs l c c',
        ENNReal.ofReal (S.pairDiscriminant c c' q.val.fst q.val.snd ^ 𝔰.k)⁻¹ ≤
      Nat.card (S.reducedImage besselS) *
        (∑' L : S.ClassBoundedDiscLattice c r,
          ENNReal.ofReal (discriminant r (L : Submodule (Ô E) (𝔰.κ → 𝔸f E)) ^ 𝔰.k)⁻¹) *
        ENNReal.ofReal S.tailScale := by
  -- Send a pair to its label and common lattice. Both of its terms then lie in the set `terms` of
  -- this label and lattice, so each fibre has at most as many elements as the square of that set.
  let terms : S.reducedImage besselS × S.ClassBoundedDiscLattice c r → Set (S.Classes × S.G E) :=
    fun (t, L) ↦ {p | S.IsNearTermAt c t p ∧ L.val ≤ S.termLattice c p.1 p.2}
  let termPair : (Σ c' : S.Classes, S.boundedDiscNearPairs l c c') →
      (S.Classes × S.G E) × S.Classes × S.G E
    | ⟨c', (γ, γ'), _⟩ => ((c', γ), (c', γ'))
  have h_inj : Function.Injective termPair := by
    rintro ⟨c', ⟨γ, γ'⟩, h_mem⟩ ⟨c'', ⟨δ, δ'⟩, h_mem'⟩ h_eq
    obtain ⟨⟨rfl, rfl⟩, -, rfl⟩ : (c' = c'' ∧ γ = δ) ∧ c' = c'' ∧ γ' = δ' := by
      simpa only [termPair, Prod.mk.injEq] using h_eq
    rfl
  rw [← tsum_fintype (L := .unconditional _), ← ENNReal.tsum_sigma]
  refine (tsum_le_tsum_mul_of_encard_le (x := .ofReal S.tailScale)
    (w := fun (_, L) ↦ .ofReal (discriminant r L.val ^ 𝔰.k)⁻¹)
    (fun i y ↦ termPair i ∈ terms y ×ˢ terms y) ?_ ?_).trans_eq ?_
  · -- Both terms of a pair have the label of its block, and their lattices contain the common one.
    rintro ⟨c', ⟨γ, γ'⟩, h_pair, h_link, h_disc⟩
    obtain rfl : r = finrank E (commonLink γ γ') := Nat.add_right_cancel (h_rank.trans h_link.symm)
    obtain ⟨t, ht⟩ : ∃ t : S.reducedImage besselS, S.IsLabelledPair c c' t γ γ' :=
      exists_isLabelledPair_of_isNearPairOverAgreeingBlock h_pair
    let L : S.ClassBoundedDiscLattice c (finrank E (commonLink γ γ')) :=
      ⟨S.pairLattice c c' γ γ', ht.isLatticeOfRank, ht.le_classLatticeX₀, h_disc⟩
    have h_left : (c', γ) ∈ terms (t, L) := ⟨ht.isNearTermAt_left, ht.le_termLattice_left⟩
    have h_right : (c', γ') ∈ terms (t, L) := ⟨ht.isNearTermAt_right, ht.le_termLattice_right⟩
    exact ⟨(t, L), Set.mk_mem_prod h_left h_right, rfl⟩
  · -- The number of choices for both terms is at most the square of the count over a lattice.
    rintro ⟨t, L, hL, h_le, h_disc⟩
    let termsOverL : Set (S.Classes × S.G E) := terms (t, ⟨L, hL, h_le, h_disc⟩)
    let exponent : ℕ := 2000 * 𝔰.n ^ 6 * (l + 1) * numInfPlaces E
    have h_exponent : 2 * exponent ≤ 10 ^ 5 * 𝔰.n ^ 9 * numInfPlaces E :=
      two_mul_count_exponent_le 𝔰.ϱ.succ_pos hl_le
    have h_terms : termsOverL.encard ≤ ENNReal.ofReal (S.b ^ exponent) :=
      encard_setOf_isNearTermAt_and_le_termLattice_le t h_rank hL h_le h_disc
    calc ((termPair ⁻¹' (termsOverL ×ˢ termsOverL)).encard : ℝ≥0∞)
        ≤ (termsOverL ×ˢ termsOverL).encard := mod_cast Set.encard_le_encard_of_injOn
          (Set.mapsTo_preimage termPair (termsOverL ×ˢ termsOverL)) h_inj.injOn
      _ ≤ .ofReal (S.b ^ exponent) * .ofReal (S.b ^ exponent) := by
          grw [Set.encard_prod, ENat.toENNReal_mul, h_terms]
      _ = .ofReal (S.b ^ (2 * exponent)) := by
          rw [← ofReal_mul (pow_nonneg (zero_le_one.trans S.one_le_b) exponent), ← pow_add, two_mul]
      _ ≤ .ofReal S.tailScale := ofReal_le_ofReal (pow_le_tailScale h_exponent)
  · simp [ENNReal.tsum_prod', ENat.card_eq_coe_natCard]

/-- **Count.** Let `E` be a CM field with a primitive 5040th root of unity and `f` infinite places,
and let `S` be admissible filling data of shape `𝔰` over `E`, with size parameter `b = S.b` and
prime `N = S.N`. Let `n = 𝔰.n`, let `k = 𝔰.k` be the dimension of the definite space `X₀`, and let
`l ≤ n³`. For classes `c`, `c'` a near pair is two near, chosen terms over one block `(c, s, c')`
with `s` agreeing; its common lattice `L₁₂` is a lattice in `X₀` of rank the dimension of the
subspace that the terms share, and has corank `l` if this rank is `k - l`. The sum of
`(disc L₁₂) ^ (-k)` over all `c`, `c'` and all such pairs with corank `l` and discriminant at most
`S.discriminantBound = b ^ (n³ f)` is at most `tailScale ^ (l + 2) * pairCountScale`. Here
`tailScale = b ^ (k f / 4)`, and `pairCountScale` is the number of labels times the number of
classes, divided by `N ^ (k f)`. -/
theorem sum_pairDiscriminant_inv_le [S.IsAdmissible] {l : ℕ} (hl_le : l ≤ 𝔰.n ^ 3) :
    ∑ c : S.Classes, ∑ c' : S.Classes, ∑' q : S.boundedDiscNearPairs l c c',
        ENNReal.ofReal (S.pairDiscriminant c c' q.val.fst q.val.snd ^ 𝔰.k)⁻¹ ≤
      ENNReal.ofReal (S.tailScale ^ (l + 2) * S.pairCountScale) := by
  obtain h_corank_gt | h_corank_le := lt_or_ge 𝔰.k l
  · -- No lattice has corank above `k`, so the sum is empty.
    have h_empty (c c' : S.Classes) : IsEmpty (S.boundedDiscNearPairs l c c') := by
      refine ⟨fun ⟨q, h_pair, h_link, h_disc⟩ ↦ ?_⟩
      have h_le : l ≤ 𝔰.k := Nat.le_of_add_left_le h_link.le
      exact h_corank_gt.not_ge h_le
    simp only [tsum_empty, Finset.sum_const_zero, zero_le]
  obtain ⟨r, h_rank⟩ : ∃ r : ℕ, r + l = 𝔰.k := ⟨𝔰.k - l, Nat.sub_add_cancel h_corank_le⟩
  have h_tailScale_nonneg : 0 ≤ S.tailScale := Real.rpow_nonneg (zero_le_one.trans S.one_le_b) _
  let ratio : ℝ := card S.Classes / S.N ^ (𝔰.k * numInfPlaces E)
  calc _ ≤ ∑ c : S.Classes, Nat.card (S.reducedImage besselS) *
         (∑' L : S.ClassBoundedDiscLattice c r,
          ENNReal.ofReal (discriminant r L.val ^ 𝔰.k)⁻¹) * .ofReal S.tailScale :=
        Finset.sum_le_sum fun c _ ↦ sum_pairDiscriminant_inv_le_tsum hl_le h_rank
    _ ≤ Nat.card (S.reducedImage besselS) * .ofReal (ratio * S.tailScale ^ (l + 1)) *
          .ofReal S.tailScale := by
        grw [← Finset.sum_mul, ← Finset.mul_sum, sum_discriminant_inv_le h_rank]
    _ = .ofReal (S.tailScale ^ (l + 2) * S.pairCountScale) := by
        rw [← ofReal_natCast, ← ofReal_mul (by positivity), ← ofReal_mul (by positivity),
          pairCountScale]
        congr 1
        ring

end New.Filling

end GrhPort4

-- New.Spanning.RemainingTerms.Denominators
section GrhPort5

/-!
# Denominators: bases of `A⁺ / I_γ` and `γ A⁺ / I_γ`

Let `γ` be a rational point of the unitary group that has the cell rank `j`. This file gives bases
of `A⁺ / I_γ` and `γ A⁺ / I_γ`: the first `j` vectors of the frame with `z_N`, and their images
under `γ`. The basis of `γ A⁺ / I_γ` is proved from the cell rank alone; the basis of `A⁺ / I_γ` is
proved when `E` contains a primitive `5040`-th root of unity (`HasPrimitiveRoot5040 E`). Under the
same hypothesis the determinant `New.Filling.subframeMinor` of the products of the two lists is not
zero (`New.Filling.HasCellRank.subframeMinor_ne_zero`); so the two quotients pair perfectly.

Here `n = ϱ + 1` and `N = S.N` is the prime of the data `S`. The basis vectors `e_1, …, e_{n-1}`
span the isotropic space `A`, the basis vector `z_N` has the product `-N` with itself, and
`A⁺ = A + E z_N` is the span of the frame `e_• = (e_1, …, e_{n-1}, z_N)`, which the code indexes
from `0`. The rank of `A / I_γ` is `min j (n - 1)`.

* `New.Filling.HasCellRank.linearIndependent_mkQ_frameImage_one_and_sup_eq`,
  `New.Filling.HasCellRank.linearIndependent_mkQ_frameImage_coe_and_sup_eq`: the two bases modulo
  `I_γ`; `New.Filling.HasCellRank.linearIndependent_mkQ_frameImage_and_sup_eq` states both.

Notions from other files:
* `frameImage M` is the matrix whose columns are the frame `M e_•`, and `colSpan` is the span of the
  columns, so `A⁺ = colSpan (frameImage 1)`.
* `commonIsotropic γ` is the space `I_γ = A ∩ γ A`.
* `subframeIndices j` is the set of indices of the first `j` vectors of `e_•` and of `z_N`.
* `S.frameProducts γ` is the matrix of the hermitian products (Gram matrix `S.ratGram`) of `e_•`
  with `γ e_•`, and `δ_j` is its leading minor of order `j`.
* `S.HasCellRank j γ` says: for one `ζ` with `ζ ζ̄ = 1` and every index `l ≥ j`, the flags of `e_•`
  and `γ e_•` share a vector with leading coefficients `ζ` and `1` at `l`; `δ_j ≠ 0`; and `j = n`
  exactly when `𝗀 = S.termDisc γ = |δ_n|² - N² |δ_{n-1}|²` is nonzero.
-/

noncomputable section

open Matrix Fin Function

namespace New

/-- A combination of the columns of `F` whose coefficients vanish outside `s` is a combination of
the columns with indices in `s`. -/
lemma mulVec_eq_submatrix_mulVec_of_eq_zero_off {K m n : Type*} [Semiring K] [Fintype n]
    (F : Matrix m n K) {s : Finset n} {y : n → K} (hy : ∀ a : n, a ∉ s → y a = 0) :
    F *ᵥ y = F.submatrix id ((↑) : s → n) *ᵥ fun a : s ↦ y a := by
  funext i
  change ∑ a : n, F i a * y a = ∑ a : s, F i a * y a
  rw [s.sum_coe_sort fun a ↦ F i a * y a]
  exact (Finset.sum_subset s.subset_univ fun a _ ha ↦ by rw [hy a ha, mul_zero]).symm

/-- Let `I` lie in the column space of `F`. Suppose that no nonzero combination of the columns with
indices in `s` lies in `I`, and that any coefficients outside `s` occur in a combination of all
columns that lies in `I`. Then the columns with indices in `s` are a basis of the column space
modulo `I`. -/
lemma linearIndependent_mkQ_col_and_colSpan_sup_eq {K m n : Type*} [Field K] [Fintype n]
    [DecidableEq n] {F : Matrix m n K} {I : Submodule K (m → K)} {s : Finset n}
    (h_le : I ≤ colSpan F) (h_zero : ∀ y : n → K, (∀ a : n, a ∉ s → y a = 0) → F *ᵥ y ∈ I → y = 0)
    (h_free : ∀ y : n → K, ∃ y' : n → K, (∀ a : n, a ∉ s → y' a = y a) ∧ F *ᵥ y' ∈ I) :
    LinearIndependent K (fun a : s ↦ I.mkQ (F.col a)) ∧
    colSpan (F.submatrix id ((↑) : s → n)) ⊔ I = colSpan F := by
  refine ⟨Fintype.linearIndependent_iff.2 fun c hc a ↦ ?_, le_antisymm (sup_le ?_ h_le) ?_⟩
  · let y : n → K := fun a ↦ if ha : a ∈ s then c ⟨a, ha⟩ else 0
    have hy (a : n) (ha : a ∉ s) : y a = 0 := dite_eq_right ha
    have h_sum : F *ᵥ y = ∑ a : s, c a • F.col a := by
      rw [mulVec_eq_submatrix_mulVec_of_eq_zero_off F hy]
      funext i
      simp [mulVec, dotProduct, mul_comm, y]
    have h_mem : F *ᵥ y ∈ I := by
      rw [h_sum, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
      simpa only [map_smul] using hc
    simpa [y] using congrFun (h_zero y hy h_mem) a
  · rw [colSpan, colSpan, range_mulVecLin, range_mulVecLin]
    exact Submodule.span_mono (Set.range_subset_iff.2 fun a ↦ ⟨a, rfl⟩)
  · rintro _ ⟨y, rfl⟩
    obtain ⟨y', hy', h_mem⟩ := h_free y
    have h_split : F *ᵥ y = F.submatrix id (↑) *ᵥ (fun a : s ↦ (y - y') a) + F *ᵥ y' := by
      rw [← mulVec_eq_submatrix_mulVec_of_eq_zero_off F fun a ha ↦ by simp [hy' a ha], mulVec_sub,
        sub_add_cancel]
    rw [mulVecLin_apply, h_split]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) h_mem

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {j : Fin (𝔰.ϱ + 2)}
  {γ : S.G E}

/-- Let `γ` have the cell rank `j`: at every index `l ≥ j` (counted from `0`) the flags of the frame
`e_• = (e_1, …, e_ϱ, z_N)` and of `γ e_•` share a vector with leading coefficients `ζ` and `1` (one
`ζ` with `ζ ζ̄ = 1`), the leading minor of order `j` of the matrix `S.frameProducts γ` of their
products is nonzero, and `j = ϱ + 1` exactly when `S.termDisc γ ≠ 0`. Then a vector with
coefficients `x` in `e_•` (the columns of `frameImage 1`) and `y` in `γ e_•` is orthogonal to the
first `j` vectors of `e_•`; its products with `e_•` are the entries of `S.frameProducts γ *ᵥ y`. -/
lemma HasCellRank.frameProducts_mulVec_eq_zero_of_shared (hγ : S.HasCellRank j γ)
    {x y : Fin (𝔰.ϱ + 1) → E} (hxy : frameImage 1 *ᵥ x = frameImage γ *ᵥ y)
    (a : Fin (𝔰.ϱ + 1)) (ha : a.val < j.val) : (S.frameProducts γ *ᵥ y) a = 0 := by
  by_cases hj : 𝔰.ϱ < j.val
  · obtain rfl : y = 0 := frameImage_mulVec_eq_zero_iff.1 <| Submodule.disjoint_def.1
      (disjoint_colSpan_frameImage (hγ.lt_iff_termDisc_ne_zero.1 hj)) _ ⟨x, hxy⟩ ⟨y, rfl⟩
    simp
  · rw [frameProducts_mulVec_of_frameImage_eq hxy,
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (show a.val ≠ 𝔰.ϱ by lia))]

/-- Let `γ` have the cell rank `j`: at every index `l ≥ j` (counted from `0`) the flags of the frame
`e_• = (e_1, …, e_ϱ, z_N)` and of `γ e_•` share a vector with leading coefficients `ζ` and `1` (one
`ζ` with `ζ ζ̄ = 1`), the leading minor of order `j` of the matrix `S.frameProducts γ` is nonzero,
and `j = ϱ + 1` exactly when `S.termDisc γ ≠ 0`. The entries of `S.frameProducts γ` are the products
of `e_•` (rows) with `γ e_•` (columns) in the hermitian form with Gram matrix `S.ratGram`. Let `y`
vanish at every index `≥ j`, and let the combination of `γ e_•` with coefficients `y` be orthogonal
to the first `j` vectors of `e_•`. Then `y = 0`. -/
lemma HasCellRank.eq_zero_of_frameProducts_mulVec_eq_zero (hγ : S.HasCellRank j γ)
    {y : Fin (𝔰.ϱ + 1) → E} (h_above : ∀ a : Fin (𝔰.ϱ + 1), j.val ≤ a.val → y a = 0)
    (h_below : ∀ a : Fin (𝔰.ϱ + 1), a.val < j.val → (S.frameProducts γ *ᵥ y) a = 0) : y = 0 := by
  refine eq_zero_of_mulVec_eq_zero (M := paddedLeading j (S.frameProducts γ))
    (by simpa only [det_paddedLeading] using hγ.leadingMinor_ne_zero) (funext fun a ↦ ?_)
  by_cases ha : a.val < j.val
  · simpa [paddedLeading, mulVec, dotProduct, ha] using h_below a ha
  · simpa [paddedLeading, mulVec, dotProduct, ha] using h_above a (not_lt.1 ha)

/-! ### The subframe of the first `j` vectors and `z_N` -/

/-- Let `γ` have the cell rank `j`: at every index `l ≥ j` (counted from `0`) the flags of the frame
`e_• = (e_1, …, e_ϱ, z_N)` and of `γ e_•` share a vector with leading coefficients `ζ` and `1` (one
`ζ` with `ζ ζ̄ = 1`), the leading minor of order `j` of the matrix `S.frameProducts γ` of their
products is nonzero, and `j = ϱ + 1` exactly when `S.termDisc γ ≠ 0`. Then no nonzero combination of
the first `j` vectors of `γ e_•` (the columns of `frameImage γ`) and its last vector `γ z_N`, whose
indices form `subframeIndices j`, lies in `commonIsotropic γ = A ∩ γ A`, where
`A = ⟨e_1, …, e_ϱ⟩`. -/
lemma HasCellRank.eq_zero_of_mem_commonIsotropic (hγ : S.HasCellRank j γ)
    {x' : Fin (𝔰.ϱ + 1) → E} (h_off : ∀ a : Fin (𝔰.ϱ + 1), a ∉ subframeIndices j → x' a = 0)
    (h_mem : frameImage γ *ᵥ x' ∈ commonIsotropic γ) : x' = 0 := by
  obtain ⟨x, hxx'⟩ : ∃ x : Fin (𝔰.ϱ + 1) → E, frameImage 1 *ᵥ x = frameImage γ *ᵥ x' :=
    commonIsotropic_le_colSpan_frameImage_one γ h_mem
  obtain ⟨t, ht_top, ht⟩ : ∃ t : Fin (𝔰.ϱ + 1) → E,
      t 𝔰.top = 0 ∧ frameImage γ *ᵥ t = frameImage γ *ᵥ x' :=
    mem_isotropicSpan.1 (commonIsotropic_le_isotropicSpan_coe γ h_mem)
  obtain rfl : t = x' := by
    rwa [← sub_eq_zero, ← mulVec_sub, frameImage_mulVec_eq_zero_iff, sub_eq_zero] at ht
  refine hγ.eq_zero_of_frameProducts_mulVec_eq_zero (fun a ha ↦ ?_)
    (hγ.frameProducts_mulVec_eq_zero_of_shared hxx')
  obtain rfl | h_ne := eq_or_ne a 𝔰.top
  exacts [ht_top, h_off a (by simp [ha, h_ne])]

/-- Let `γ` have the cell rank `j`: at every index `l ≥ j` (counted from `0`) the flags of the frame
`e_• = (e_1, …, e_ϱ, z_N)` and of `γ e_•` share a vector with leading coefficients `ζ` and `1` (one
`ζ` with `ζ ζ̄ = 1`), the leading minor of order `j` of the matrix `S.frameProducts γ` of their
products is nonzero, and `j = ϱ + 1` exactly when `S.termDisc γ ≠ 0`. Here `S.termDisc γ` is
`|δ_{ϱ+1}|² - N² |δ_ϱ|²`, where `δ_i` is the leading minor of order `i` of `S.frameProducts γ` and
`N = S.N`. Put `A = ⟨e_1, …, e_ϱ⟩`, `A_{≤j} = ⟨e_1, …, e_j⟩` and
`I_γ = commonIsotropic γ = A ∩ γ A`. Let `M` be a square matrix of the size of `γ` such that, if
`S.termDisc γ` vanishes, `M A = M A_{≤j} + I_γ`; both `1` and `γ` are such. Then any coefficients
`x a` at the indices `j ≤ a < ϱ` (those outside `subframeIndices j`) occur in a combination of the
frame `M e_•` (the columns of `frameImage M`) that lies in `I_γ`. -/
lemma HasCellRank.exists_mem_commonIsotropic (hγ : S.HasCellRank j γ)
    {M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E}
    (h_sum : S.termDisc γ = 0 → flagSpan M j ⊔ commonIsotropic γ = isotropicSpan M)
    (x : Fin (𝔰.ϱ + 1) → E) :
    ∃ t : Fin (𝔰.ϱ + 1) → E,
      (∀ a : Fin (𝔰.ϱ + 1), a ∉ subframeIndices j → t a = x a) ∧
      frameImage M *ᵥ t ∈ commonIsotropic γ := by
  by_cases hj : 𝔰.ϱ < j.val
  · exact ⟨0, fun a ha ↦ absurd (by simp [a.is_le.trans_lt hj]) ha, by simp⟩
  -- Split the part of `x` in `M A` along `M A = M A_{≤j} + I_γ`.
  have h_disc : S.termDisc γ = 0 := by simpa [hγ.lt_iff_termDisc_ne_zero] using hj
  obtain ⟨w, hw, y, hy, h_split⟩ : ∃ w ∈ flagSpan M j, ∃ y ∈ commonIsotropic γ,
      w + y = frameImage M *ᵥ update x 𝔰.top 0 :=
    Submodule.mem_sup.1 ((h_sum h_disc).ge (mem_isotropicSpan.2 ⟨_, update_self .., rfl⟩))
  obtain ⟨x', h_above, rfl⟩ := mem_flagSpan.1 hw
  refine ⟨update x 𝔰.top 0 - x', fun a ha ↦ ?_, ?_⟩
  · obtain ⟨h_le, h_ne⟩ : j.val ≤ a.val ∧ a ≠ 𝔰.top := by simpa using ha
    simp [h_above a h_le, h_ne]
  · rwa [mulVec_sub, ← h_split, add_sub_cancel_left]

/-- Let `e_• = (e_1, …, e_ϱ, z_N)` be the frame, let `A = ⟨e_1, …, e_ϱ⟩`, write
`I_γ = commonIsotropic γ = A ∩ γ A`, and recall that `frameImage M` is the matrix with columns
`M e_•`. The combination of `e_•` with coefficients `x` lies in `I_γ` exactly when the combination
of `γ⁻¹ e_•` with the same coefficients lies in `I_{γ⁻¹}`, as `γ⁻¹` carries the one to the
other. -/
lemma frameImage_one_mulVec_mem_commonIsotropic_iff (x : Fin (𝔰.ϱ + 1) → E) :
    frameImage 1 *ᵥ x ∈ commonIsotropic γ ↔
      frameImage (γ⁻¹ : S.G E) *ᵥ x ∈ commonIsotropic γ⁻¹ := by
  have h_cancel : γ.val *ᵥ frameImage (γ⁻¹ : S.G E) *ᵥ x = frameImage 1 *ᵥ x := by
    rw [frameImage_mulVec, mulVec_mulVec]
    simp
  rw [mem_commonIsotropic_iff, mem_commonIsotropic_iff, mem_isotropicSpan_coe,
    mem_isotropicSpan_coe, inv_inv, h_cancel, ← frameImage_mulVec, and_comm]

/-- Let `γ` have the cell rank `j`: at every index `l ≥ j` (counted from `0`) the flags of the frame
`e_• = (e_1, …, e_ϱ, z_N)` and of `γ e_•` share a vector with leading coefficients `ζ` and `1` (one
`ζ` with `ζ ζ̄ = 1`), the leading minor of order `j` of the matrix `S.frameProducts γ` of their
products is nonzero, and `j = ϱ + 1` exactly when `S.termDisc γ ≠ 0`. Then the first `j` vectors of
`γ e_•` (the columns of `frameImage γ`) and its last vector `γ z_N`, whose indices form
`subframeIndices j`, are a basis of `γ A⁺ / I_γ`. Here `γ A⁺` is the span of `γ e_•` and
`I_γ = commonIsotropic γ = A ∩ γ A`, where `A = ⟨e_1, …, e_ϱ⟩`. -/
theorem HasCellRank.linearIndependent_mkQ_frameImage_coe_and_sup_eq (hγ : S.HasCellRank j γ) :
    LinearIndependent E
      (fun a : subframeIndices j ↦ (commonIsotropic γ).mkQ ((frameImage γ).col a)) ∧
    colSpan ((frameImage γ).submatrix id ((↑) : subframeIndices j → Fin (𝔰.ϱ + 1))) ⊔
      commonIsotropic γ = colSpan (frameImage γ) :=
  linearIndependent_mkQ_col_and_colSpan_sup_eq (commonIsotropic_le_colSpan_frameImage_coe γ)
    (fun _ ↦ hγ.eq_zero_of_mem_commonIsotropic)
    (hγ.exists_mem_commonIsotropic hγ.flagSpan_coe_sup_commonIsotropic)

/-- Let `γ` have the cell rank `j`: at every index `l ≥ j` (counted from `0`) the flags of the frame
`e_• = (e_1, …, e_ϱ, z_N)` and of `γ e_•` share a vector with leading coefficients `ζ` and `1` (one
`ζ` with `ζ ζ̄ = 1`), the leading minor of order `j` of the matrix `S.frameProducts γ` of their
products is nonzero, and `j = ϱ + 1` exactly when `S.termDisc γ ≠ 0`. If `E` contains a primitive
`5040`-th root of unity, the first `j` vectors of `e_•` (the columns of `frameImage 1`) and its last
vector `z_N`, whose indices form `subframeIndices j`, are a basis of `A⁺ / I_γ`. Here `A⁺` is the
span of `e_•`, `A = ⟨e_1, …, e_ϱ⟩` and `I_γ = commonIsotropic γ = A ∩ γ A`. -/
theorem HasCellRank.linearIndependent_mkQ_frameImage_one_and_sup_eq [HasPrimitiveRoot5040 E]
    (hγ : S.HasCellRank j γ) :
    LinearIndependent E
      (fun a : subframeIndices j ↦ (commonIsotropic γ).mkQ ((frameImage 1).col a)) ∧
    colSpan ((frameImage 1).submatrix id ((↑) : subframeIndices j → Fin (𝔰.ϱ + 1))) ⊔
      commonIsotropic γ = colSpan (frameImage 1) := by
  -- Independence is the case of `γ⁻¹` and its frame `γ⁻¹ e_•`, moved by `γ`.
  have h_zero (x : Fin (𝔰.ϱ + 1) → E) (h_off : ∀ a : Fin (𝔰.ϱ + 1), a ∉ subframeIndices j → x a = 0)
      (h_mem : frameImage 1 *ᵥ x ∈ commonIsotropic γ) : x = 0 :=
    hγ.inv.eq_zero_of_mem_commonIsotropic h_off
      ((frameImage_one_mulVec_mem_commonIsotropic_iff x).1 h_mem)
  exact linearIndependent_mkQ_col_and_colSpan_sup_eq (commonIsotropic_le_colSpan_frameImage_one γ)
    h_zero (hγ.exists_mem_commonIsotropic hγ.flagSpan_one_sup_commonIsotropic)

/-- Let `γ` have the cell rank `j`: at every index `l ≥ j` (counted from `0`) the flags of the frame
`e_• = (e_1, …, e_ϱ, z_N)` and of `γ e_•` share a vector with leading coefficients `ζ` and `1` (one
`ζ` with `ζ ζ̄ = 1`), the leading minor of order `j` of the matrix `S.frameProducts γ` of their
products is nonzero, and `j = ϱ + 1` exactly when `S.termDisc γ ≠ 0`. Let `E` contain a primitive
`5040`-th root of unity, let `A⁺` be the span of `e_•` (the columns of `frameImage 1`) and
`I_γ = commonIsotropic γ = A ∩ γ A`, where `A = ⟨e_1, …, e_ϱ⟩`. Then the subframe of the first `j`
vectors of `e_•` and `z_N` (indices `subframeIndices j`) is a basis of `A⁺ / I_γ`, and its image
under `γ` (columns of `frameImage γ`) is a basis of `γ A⁺ / I_γ`. -/
theorem HasCellRank.linearIndependent_mkQ_frameImage_and_sup_eq [HasPrimitiveRoot5040 E]
    (hγ : S.HasCellRank j γ) :
    (LinearIndependent E
        (fun a : subframeIndices j ↦ (commonIsotropic γ).mkQ ((frameImage 1).col a)) ∧
      colSpan ((frameImage 1).submatrix id ((↑) : subframeIndices j → Fin (𝔰.ϱ + 1))) ⊔
        commonIsotropic γ = colSpan (frameImage 1)) ∧
    (LinearIndependent E
        (fun a : subframeIndices j ↦ (commonIsotropic γ).mkQ ((frameImage γ).col a)) ∧
      colSpan ((frameImage γ).submatrix id ((↑) : subframeIndices j → Fin (𝔰.ϱ + 1))) ⊔
        commonIsotropic γ = colSpan (frameImage γ)) :=
  ⟨hγ.linearIndependent_mkQ_frameImage_one_and_sup_eq,
    hγ.linearIndependent_mkQ_frameImage_coe_and_sup_eq⟩

end Filling

end New

end
end GrhPort5

-- New.Spanning.RemainingTerms.Sum
section GrhPort6

/-!
# The remaining terms: a bound for their sum

Size, gain and count are combined: pairs of terms that do not lie in the same link class contribute
at most `b ^ (-k f) 𝒟_id`, and pairs in the same link class gain the norm of the places at which the
block meets.

* `New.Filling.sum_termSize_mul_le`: sets of near pairs, one for each two classes, with
  `τ ^ (l + 6) D η ^ (-k) ≤ B` contribute at most `τ B` in all. Here `l` is the corank of the common
  lattice, the gain `η` is such that `(d η)²` is at most the product of the two gauges for the
  discriminant `d` of that lattice, and `D` bounds the second moments of both cell ranks.
* `New.Filling.sum_termSize_mul_not_inSameLinkClass_le`: pairs with different links, or with equal
  links and `𝗀 = 0`, contribute at most `b ^ (-k f) 𝒟_id`.
* `New.Filling.sum_termSize_mul_inSameLinkClass_le`: pairs with equal links and `𝗀 ≠ 0` over blocks
  that meet at places of total norm at least `z` contribute at most `(b ^ (2 f) / z) ^ k 𝒟_main`.
* `New.Filling.secondMoment_remainingTerms_le`, `New.Filling.linkSecondMoment_le_of_le_meetNorm`:
  the resulting bounds for the second moment of the remaining terms.

Here `b = S.b` is the scale, `M = S.M` the congruence level, `k = 𝔰.k` and `n = 𝔰.n` are sizes of
the shape, `f` is the number of infinite places, `τ = S.tailScale = b ^ (k f / 4)` is the number
whose powers may be lost, `𝗀 = S.termDisc`, `𝒟_id = S.identitySecondMoment` and
`𝒟_main = S.mainSecondMoment`.

Notions from other files:
* `S.cellRank γ`: the cell rank of a rational element `γ`, the index of its cell.
* `S.termsOver c s c'`: the rational elements that are integral in the position given by the classes
  `c`, `c'` and have reduction `s`; the triple `(c, s, c')` is called a block.
* `S.IsNearPairOverAgreeingBlock c c' q`: both terms of `q` are near, are the chosen elements of
  their orbits, have a cell rank, and lie over one block `(c, s, c')` whose `s` agrees
  (`S.Agrees s`).
* `S.pairDiscriminant c c' γ γ'`: the discriminant of the common lattice `L₁₂` of two terms, a
  lattice in `commonLink γ γ'`; its corank is `k - finrank E (commonLink γ γ')`.
* `S.termSize c c' γ`: the bound `τ² (D_j / (n_p G ^ k)) ^ (1 / 2)` for the orbit of `γ`, with the
  second moment `D_j = S.cellRankSecondMoment j`, the gauge `G = S.levelGauge j c c' γ` and
  `n_p = S.pairCountScale`.

## Relation to the literature

The second moment of the Poincaré series expands over pairs of rational elements congruent mod `M`.
Discriminant gains, lattice counts and a weighted Schur test show that degenerate terms and pairs
with different links are negligible, and that the remaining terms shrink where frames meet mod `M`,
which isolates the main term. Discarding small cells and off-diagonal terms of Petersson-type and
relative trace formulas by congruences and counts is known in the literature. Related work:
Michel–Ramakrishnan–Yang, Bessel periods on U(2,1)×U(1,1), 2023; Kowalski–Saha–Tsimerman, Local
spectral equidistribution for Siegel modular forms, 2012; Blomer, Density theorems for GL(n), 2023.
-/

open ENNReal Fin Finset Module

namespace New.Filling

/-- A term `γ` over the classes `c`, `c'` determines the reduction `s` of its block `(c, s, c')`. -/
lemma eq_of_mem_termsOver {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    {c c' : S.Classes} {γ : S.G E} {s s' : S.ResidueGL}
    (h : γ ∈ S.termsOver c s c') (h' : γ ∈ S.termsOver c s' c') : s = s' := by
  obtain ⟨k : S.latticeStabilizer, rfl, hk : k.val = S.translateByClassReps c c' γ⟩ := h
  obtain ⟨k' : S.latticeStabilizer, rfl, hk' : k'.val = S.translateByClassReps c c' γ⟩ := h'
  rw [Subtype.ext (hk.trans hk'.symm)]

/-- The common lattice of a near pair (two near representative terms over one block whose `s`
agrees) has discriminant at least `1`. -/
lemma IsNearPairOverAgreeingBlock.one_le_pairDiscriminant {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} [HasPrimitiveRoot5040 E] {c c' : S.Classes} {q : S.G E × S.G E}
    (hq : S.IsNearPairOverAgreeingBlock c c' q) : 1 ≤ S.pairDiscriminant c c' q.1 q.2 := by
  obtain ⟨⟨-, h_cell⟩, ⟨-, h_cell'⟩, s, h_agrees, h_over, h_over'⟩ := hq
  exact Filling.one_le_pairDiscriminant h_agrees h_over h_over' h_cell h_cell'

/-- For a near pair `(γ, γ')`, the square of the discriminant of the common lattice is at most
`(2 / M) ^ (2 i f)` times the product of the two gauges, where `i` is the codimension in each link
(`New.link`) of the intersection of the links, `M = S.M` is the congruence level and `f` is the
number of infinite places. -/
lemma IsNearPairOverAgreeingBlock.pairDiscriminant_sq_le {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} [HasPrimitiveRoot5040 E]
    {c c' : S.Classes} {γ γ' : S.G E} (hq : S.IsNearPairOverAgreeingBlock c c' (γ, γ')) :
    S.pairDiscriminant c c' γ γ' ^ 2 ≤
      (2 / S.M) ^ (2 * S.linkCorank γ γ' * numInfPlaces E) *
        (S.levelGauge (S.cellRank γ) c c' γ * S.levelGauge (S.cellRank γ') c c' γ') := by
  obtain ⟨⟨-, h_cell⟩, ⟨-, h_cell'⟩, s, h_agrees, h_over, h_over'⟩ := hq
  simpa only [ite_self, Nat.cast_one, mul_one] using
    Filling.pairDiscriminant_sq_le h_agrees (one_le_meetNorm s) h_over h_over' h_cell h_cell'

/-- Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.IsAdmissible`.
Let `(γ, γ')` be a near pair over the classes `c`, `c'`. Its common lattice has corank at most `n³`
and discriminant at most `S.discriminantBound = b ^ (n³ f)`. -/
lemma IsNearPairOverAgreeingBlock.corank_le_and_pairDiscriminant_le {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    {c c' : S.Classes} {γ γ' : S.G E} (hq : S.IsNearPairOverAgreeingBlock c c' (γ, γ')) :
    𝔰.k - finrank E (commonLink γ γ') ≤ 𝔰.n ^ 3 ∧
    S.pairDiscriminant c c' γ γ' ≤ S.discriminantBound := by
  -- With `i` the corank of the links and `d` the discriminant, the gain and the bound for the
  -- gauges give `(M / 2) ^ (i f) * d ≤ b ^ (n³ f)`, where `d ≥ 1` and `M / 2 ≥ b ^ 18`.
  set j : Fin (𝔰.ϱ + 2) := S.cellRank γ
  set j' : Fin (𝔰.ϱ + 2) := S.cellRank γ'
  set i : ℕ := S.linkCorank γ γ'
  set d : ℝ := S.pairDiscriminant c c' γ γ'
  have h_one_le_d : 1 ≤ d := hq.one_le_pairDiscriminant
  have h_gain : d ^ 2 ≤ (2 / S.M) ^ (2 * i * numInfPlaces E) *
      (S.levelGauge j c c' γ * S.levelGauge j' c c' γ') := hq.pairDiscriminant_sq_le
  obtain ⟨⟨⟨h_near, -⟩, h_cell⟩, ⟨⟨h_near', -⟩, h_cell'⟩, s, -, h_over, h_over'⟩ := hq
  have h_corank : 𝔰.k ≤ finrank E (commonLink γ γ') + i + (j - 𝔰.ϱ) :=
    le_finrank_commonLink_add h_cell γ'
  have h_gauge_pos' : 0 < S.levelGauge j' c c' γ' := levelGauge_pos h_over' h_cell'
  have h_bound : 0 ≤ S.discriminantBound :=
    h_gauge_pos'.le.trans (h_near'.levelGauge_le h_over' h_cell')
  have hM : 2 ≤ S.M := two_le_M
  have hb₂ : 2 ≤ S.b := two_le_b
  have h_ratio : (2 / S.M : ℝ) ≤ (S.b ^ 18)⁻¹ := by
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc
      2 * S.b ^ 18 ≤ S.b ^ 19 := by grw [hb₂, ← pow_succ']
      _ ≤ (S.M : ℝ) := S.le_M
  have h_pow_mul_disc_le : S.b ^ (18 * i * numInfPlaces E) * d ≤ S.discriminantBound := by
    refine le_of_sq_le_sq ?_ h_bound
    calc
      _ = d ^ 2 * (S.b ^ 18) ^ (2 * i * numInfPlaces E) := by ring
      _ ≤ (S.b ^ 18)⁻¹ ^ (2 * i * numInfPlaces E) * (S.discriminantBound * S.discriminantBound) *
          (S.b ^ 18) ^ (2 * i * numInfPlaces E) := by
        grw [h_gain, h_near.levelGauge_le h_over h_cell,
          h_near'.levelGauge_le h_over' h_cell', h_ratio]
      _ = S.discriminantBound ^ 2 := by
        rw [inv_pow]
        field_simp
  refine ⟨?_,
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ S.one_le_b)).trans h_pow_mul_disc_le⟩
  have h_exp : 18 * i * numInfPlaces E ≤ 𝔰.n ^ 3 * numInfPlaces E :=
    (pow_le_pow_iff_right₀ (by linarith : 1 < S.b)).1
      ((le_mul_of_one_le_right (by positivity) h_one_le_d).trans h_pow_mul_disc_le)
  have h_codim : 18 * i ≤ 𝔰.n ^ 3 := Nat.le_of_mul_le_mul_right h_exp NeZero.one_le
  have h_rank_excess_le : j.val - 𝔰.ϱ ≤ 1 := by lia
  have h_cube : 𝔰.n ≤ 𝔰.n ^ 3 := Nat.le_self_pow three_ne_zero _
  have h_ϱ_large : 10 ^ 5 ≤ 𝔰.ϱ := S.ten_pow_five_le_varrho
  lia

/-- A near pair (two near representative terms over one block whose `s` agrees) lies in
`S.boundedDiscNearPairs l c c'`, the set of near pairs of corank `l` and bounded discriminant, for
`l` the corank of its common lattice. -/
lemma IsNearPairOverAgreeingBlock.mem_boundedDiscNearPairs {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} [HasPrimitiveRoot5040 E] [S.IsAdmissible] {c c' : S.Classes}
    {γ γ' : S.G E} (hq : S.IsNearPairOverAgreeingBlock c c' (γ, γ')) :
    (γ, γ') ∈ S.boundedDiscNearPairs (𝔰.k - finrank E (commonLink γ γ')) c c' :=
  have h_rank : finrank E (commonLink γ γ') ≤ 𝔰.k :=
    (Submodule.finrank_le _).trans (by simp)
  ⟨hq, Nat.add_sub_cancel' h_rank, hq.corank_le_and_pairDiscriminant_le.right⟩

/-- Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.IsAdmissible`.
Let `c`, `c'` be classes and `γ` a rational point of cell rank `j = S.cellRank γ` whose gauge
`G = S.levelGauge j c c' γ` is positive. If the constant `S.cellRankSecondMoment j` is at most `D`,
then the square of the size `S.termSize c c' γ` is at most `τ⁴ D / (n_p G ^ k)`. -/
lemma termSize_sq_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    [S.IsAdmissible] {c c' : S.Classes} {γ : S.G E} {D : ℝ}
    (h_gauge_pos : 0 < S.levelGauge (S.cellRank γ) c c' γ)
    (hD : S.cellRankSecondMoment (S.cellRank γ) ≤ D) :
    S.termSize c c' γ ^ 2 ≤
      S.tailScale ^ 4 * D / (S.pairCountScale * S.levelGauge (S.cellRank γ) c c' γ ^ 𝔰.k) := by
  have h_pairCountScale_pos : 0 < S.pairCountScale := pairCountScale_pos
  have h_moment_nonneg : 0 ≤ S.cellRankSecondMoment (S.cellRank γ) :=
    cellRankSecondMoment_nonneg _
  rw [termSize, orbitBound, ← levelGauge, mul_pow, Real.sq_sqrt (by positivity)]
  grw [hD]
  exact le_of_eq (by ring)

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.IsAdmissible`.
Let `(γ, γ')` be a near pair over the classes `c`, `c'` and `d` the discriminant of its common
lattice `S.pairLattice`. Let `η > 0`. If `(d η)²` is at most the product of the two gauges and the
constants `S.cellRankSecondMoment` of both cell ranks are at most `D`, then the product of the sizes
`S.termSize` is at most `τ⁴ D η ^ (-k) d ^ (-k) / n_p`. -/
lemma IsNearPairOverAgreeingBlock.termSize_mul_le {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} [HasPrimitiveRoot5040 E] [S.IsAdmissible] {c c' : S.Classes}
    {γ γ' : S.G E} (hq : S.IsNearPairOverAgreeingBlock c c' (γ, γ')) {η D : ℝ} (hη : 0 < η)
    (h_gain : (S.pairDiscriminant c c' γ γ' * η) ^ 2 ≤
      S.levelGauge (S.cellRank γ) c c' γ * S.levelGauge (S.cellRank γ') c c' γ')
    (hD : S.cellRankSecondMoment (S.cellRank γ) ≤ D)
    (hD' : S.cellRankSecondMoment (S.cellRank γ') ≤ D) :
    S.termSize c c' γ * S.termSize c c' γ' ≤
      S.tailScale ^ 4 * D / η ^ 𝔰.k / S.pairCountScale *
        (S.pairDiscriminant c c' γ γ' ^ 𝔰.k)⁻¹ := by
  set d : ℝ := S.pairDiscriminant c c' γ γ'
  set G : ℝ := S.levelGauge (S.cellRank γ) c c' γ
  set G' : ℝ := S.levelGauge (S.cellRank γ') c c' γ'
  have h_one_le_d : 1 ≤ d := hq.one_le_pairDiscriminant
  obtain ⟨⟨-, h_cell⟩, ⟨-, h_cell'⟩, s, -, h_over, h_over'⟩ := hq
  have hD₀ : 0 ≤ D := (cellRankSecondMoment_nonneg _).trans hD
  have h_pairCountScale_pos : 0 < S.pairCountScale := pairCountScale_pos
  have hG : 0 < G := levelGauge_pos h_over h_cell
  have hG' : 0 < G' := levelGauge_pos h_over' h_cell'
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ = S.termSize c c' γ ^ 2 * S.termSize c c' γ' ^ 2 := mul_pow ..
    _ ≤ S.tailScale ^ 4 * D / (S.pairCountScale * G ^ 𝔰.k) *
        (S.tailScale ^ 4 * D / (S.pairCountScale * G' ^ 𝔰.k)) := by
      grw [termSize_sq_le hG hD, termSize_sq_le hG' hD']
    _ = (S.tailScale ^ 4 * D / S.pairCountScale) ^ 2 / (G * G') ^ 𝔰.k := by ring
    _ ≤ (S.tailScale ^ 4 * D / S.pairCountScale) ^ 2 / ((d * η) ^ 2) ^ 𝔰.k := by gcongr
    _ = _ := by ring

/-- Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.IsAdmissible`.
Let `(γ, γ')` be a near pair over the classes `c`, `c'`, whose common lattice `S.pairLattice` has
corank `l = k - finrank E (commonLink γ γ')` and discriminant `d = S.pairDiscriminant c c' γ γ'`.
Let `η > 0`. Suppose that `(d η)²` is at most the product of the two gauges, `D` bounds the
constants `S.cellRankSecondMoment` of both cell ranks, and `τ ^ (l + 6) D η ^ (-k) ≤ B`. Then the
product of the sizes `S.termSize` is at most `B d ^ (-k) / (τ ^ (l + 2) n_p)`. -/
lemma IsNearPairOverAgreeingBlock.ofReal_termSize_mul_le {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} [HasPrimitiveRoot5040 E] [S.IsAdmissible] {c c' : S.Classes}
    {γ γ' : S.G E} (hq : S.IsNearPairOverAgreeingBlock c c' (γ, γ')) {η D B : ℝ} (hη : 0 < η)
    (h_gain : (S.pairDiscriminant c c' γ γ' * η) ^ 2 ≤
      S.levelGauge (S.cellRank γ) c c' γ * S.levelGauge (S.cellRank γ') c c' γ')
    (hD : S.cellRankSecondMoment (S.cellRank γ) ≤ D)
    (hD' : S.cellRankSecondMoment (S.cellRank γ') ≤ D)
    (h_budget : S.tailScale ^ (𝔰.k - finrank E (commonLink γ γ') + 6) * D / η ^ 𝔰.k ≤ B) :
    ENNReal.ofReal (S.termSize c c' γ * S.termSize c c' γ') ≤
      .ofReal (B / (S.tailScale ^ (𝔰.k - finrank E (commonLink γ γ') + 2) * S.pairCountScale)) *
        .ofReal (S.pairDiscriminant c c' γ γ' ^ 𝔰.k)⁻¹ := by
  set l : ℕ := 𝔰.k - finrank E (commonLink γ γ')
  have hτ : 0 < S.tailScale := zero_lt_one.trans_le one_le_tailScale
  have h_pairCountScale_pos : 0 < S.pairCountScale := pairCountScale_pos
  have h_one_le_disc : 1 ≤ S.pairDiscriminant c c' γ γ' := hq.one_le_pairDiscriminant
  have h_const : S.tailScale ^ 4 * D / η ^ 𝔰.k / S.pairCountScale ≤
      B / (S.tailScale ^ (l + 2) * S.pairCountScale) :=
    calc
      _ = S.tailScale ^ (l + 6) * D / η ^ 𝔰.k / (S.tailScale ^ (l + 2) * S.pairCountScale) := by
        field_simp
        ring
      _ ≤ _ := by gcongr
  grw [← ofReal_mul' (by positivity), hq.termSize_mul_le hη h_gain hD hD', h_const]

/-- The number `n³ + 1` of possible coranks is at most `τ = S.tailScale`. -/
lemma cube_add_one_le_tailScale {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    [S.IsAdmissible] : ((𝔰.n ^ 3 + 1 : ℕ) : ℝ) ≤ S.tailScale := by
  have hb : 2 ≤ S.b := two_le_b
  calc
    _ = (𝔰.n : ℝ) ^ 3 + 1 := by norm_cast
    _ ≤ S.b ^ 3 + S.b ^ 3 := by grw [S.succ_le_b, one_le_pow₀ (n := 3) S.one_le_b]
    _ ≤ S.b ^ 4 := by grw [← two_mul, hb, ← pow_succ']
    _ ≤ S.tailScale := pow_le_tailScale (le_mul_of_le_of_one_le (by lia) NeZero.one_le)

/-- Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.IsAdmissible`.
For all classes `c`, `c'` let `P c c'` be a set of near pairs over `c`, `c'`. Suppose that for each
pair, with a common lattice of corank `l` and discriminant `d`, there are `η > 0` and `D` such that
`(d η)²` is at most the product of the two gauges, `D` bounds the constants `S.cellRankSecondMoment`
of both cell ranks, and `τ ^ (l + 6) D η ^ (-k) ≤ B`, where `τ = S.tailScale`, `k = 𝔰.k` and
`B ≥ 0`. Then the products of the sizes `S.termSize` of the two terms add up to at most `τ B`. -/
lemma sum_termSize_mul_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    [HasPrimitiveRoot5040 E] [S.IsAdmissible] (P : S.Classes → S.Classes → Set (S.G E × S.G E))
    (h_nearPair : ∀ c c' : S.Classes, ∀ q ∈ P c c', S.IsNearPairOverAgreeingBlock c c' q)
    {B : ℝ} (hB : 0 ≤ B)
    (h_gain : ∀ (c c' : S.Classes) (γ γ' : S.G E), (γ, γ') ∈ P c c' → ∃ η D : ℝ, 0 < η ∧
      (S.pairDiscriminant c c' γ γ' * η) ^ 2 ≤
        S.levelGauge (S.cellRank γ) c c' γ * S.levelGauge (S.cellRank γ') c c' γ' ∧
      S.cellRankSecondMoment (S.cellRank γ) ≤ D ∧
      S.cellRankSecondMoment (S.cellRank γ') ≤ D ∧
      S.tailScale ^ (𝔰.k - finrank E (commonLink γ γ') + 6) * D / η ^ 𝔰.k ≤ B) :
    ∑ c : S.Classes, ∑ c' : S.Classes, ∑' q : P c c', ENNReal.ofReal
        (S.termSize c c' (q : S.G E × S.G E).1 * S.termSize c c' (q : S.G E × S.G E).2) ≤
      .ofReal (S.tailScale * B) := by
  -- Sort the pairs by the corank `l ≤ n³`. By the count each value of `l` contributes at most `B`.
  have hτ : 0 < S.tailScale := zero_lt_one.trans_le one_le_tailScale
  have h_pairCountScale_pos : 0 < S.pairCountScale := pairCountScale_pos
  let weight (l : ℕ) (c c' : S.Classes) (q : S.G E × S.G E) : ℝ≥0∞ :=
    .ofReal (B / (S.tailScale ^ (l + 2) * S.pairCountScale)) *
      .ofReal (S.pairDiscriminant c c' q.1 q.2 ^ 𝔰.k)⁻¹
  have h_pair (c c' : S.Classes) (q : S.G E × S.G E) (hq : q ∈ P c c') :
      ENNReal.ofReal (S.termSize c c' q.1 * S.termSize c c' q.2) ≤
        ∑ l ∈ range (𝔰.n ^ 3 + 1), (S.boundedDiscNearPairs l c c').indicator (weight l c c') q := by
    obtain ⟨η, D, hη, h_sq, hD, hD', h_budget⟩ := h_gain c c' q.1 q.2 hq
    have hq_near : S.IsNearPairOverAgreeingBlock c c' (q.1, q.2) := h_nearPair c c' q hq
    set l : ℕ := 𝔰.k - finrank E (commonLink q.1 q.2)
    have hl : l ≤ 𝔰.n ^ 3 := hq_near.corank_le_and_pairDiscriminant_le.left
    calc
      _ ≤ weight l c c' q := hq_near.ofReal_termSize_mul_le hη h_sq hD hD' h_budget
      _ = (S.boundedDiscNearPairs l c c').indicator (weight l c c') q :=
        (Set.indicator_of_mem hq_near.mem_boundedDiscNearPairs _).symm
      _ ≤ _ := single_le_sum (f := fun l ↦
        (S.boundedDiscNearPairs l c c').indicator (weight l c c') q)
        (fun _ _ ↦ zero_le) (mem_range_succ_iff.2 hl)
  have h_corank (l : ℕ) (hl : l ∈ range (𝔰.n ^ 3 + 1)) :
      ∑ c, ∑ c', ∑' q : S.boundedDiscNearPairs l c c', weight l c c' q ≤ .ofReal B := by
    simp only [weight, ENNReal.tsum_mul_left, ← mul_sum]
    calc
      _ ≤ ENNReal.ofReal (B / (S.tailScale ^ (l + 2) * S.pairCountScale)) *
          .ofReal (S.tailScale ^ (l + 2) * S.pairCountScale) := by
        grw [sum_pairDiscriminant_inv_le (mem_range_succ_iff.1 hl)]
      _ = .ofReal B := by rw [← ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
  calc
    _ ≤ ∑ c, ∑ c', ∑ l ∈ range (𝔰.n ^ 3 + 1),
        ∑' q : S.boundedDiscNearPairs l c c', weight l c c' q := by
      gcongr with c _ c' _
      -- Bound each pair by its weights, then extend the sum from `P c c'` to all pairs.
      simp only [_root_.tsum_subtype]
      rw [← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
      refine (ENNReal.tsum_le_tsum fun q : P c c' ↦ h_pair c c' q q.property).trans ?_
      exact tsum_comp_le_tsum_of_injective Subtype.val_injective fun q ↦
        ∑ l ∈ range (𝔰.n ^ 3 + 1), (S.boundedDiscNearPairs l c c').indicator (weight l c c') q
    _ = ∑ l ∈ range (𝔰.n ^ 3 + 1), ∑ c, ∑ c',
        ∑' q : S.boundedDiscNearPairs l c c', weight l c c' q := by
          simp only [sum_comm (t := range _)]
    _ ≤ ∑ _l ∈ range (𝔰.n ^ 3 + 1), .ofReal B := sum_le_sum h_corank
    _ = .ofReal ((𝔰.n ^ 3 + 1 : ℕ) * B) := by
      rw [Finset.sum_const, card_range, nsmul_eq_mul, ofReal_mul (Nat.cast_nonneg _),
        ofReal_natCast]
    _ ≤ .ofReal (S.tailScale * B) := by grw [S.cube_add_one_le_tailScale]

/-- Two terms lie in the same link class if `𝗀 = S.termDisc` vanishes for neither and their links
(`New.link`) are equal. -/
def InSameLinkClass {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    (γ γ' : S.G E) : Prop :=
  S.termDisc γ ≠ 0 ∧ S.termDisc γ' ≠ 0 ∧ link γ = link γ'

/-- Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.IsAdmissible`.
The second moment `S.cellRankSecondMoment j` of every cell rank `j` is at most `S.mainSecondMoment`,
the second moment of the top cell rank `ϱ + 1`. -/
lemma cellRankSecondMoment_le_mainSecondMoment {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} [S.IsAdmissible] (j : Fin (𝔰.ϱ + 2)) :
    S.cellRankSecondMoment j ≤ S.mainSecondMoment := by
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have hτ : 1 ≤ S.tailScale := one_le_tailScale
  unfold cellRankSecondMoment
  split_ifs
  · rfl
  · calc
      S.identitySecondMoment / S.tailScale ^ 16 ≤ S.identitySecondMoment :=
        div_le_self h_id (one_le_pow₀ hτ)
      _ ≤ S.tailScale ^ 44 * S.identitySecondMoment := le_mul_of_one_le_left h_id (one_le_pow₀ hτ)
      _ ≤ S.mainSecondMoment := tailScale_pow_mul_identitySecondMoment_le

/-- Let `E` be a CM field, and let `S` be data of the filling theorem over `E` that satisfy the
standing hypotheses `S.IsAdmissible`. For `i ≥ 1` and `l ≤ i + 1` we have `τ ^ (l + 6) 𝒟_main
(M / 2) ^ (-i f k) ≤ τ ^ (-10) 𝒟_id`. This serves pairs whose links intersect in codimension `i` and
whose common lattice has corank `l`. -/
lemma pow_mul_mainSecondMoment_div_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    [ok : S.IsAdmissible] {i l : ℕ} (hi : i ≠ 0) (hl : l ≤ i + 1) :
    S.tailScale ^ (l + 6) * S.mainSecondMoment / ((S.M / 2) ^ (i * numInfPlaces E)) ^ 𝔰.k ≤
      S.identitySecondMoment / S.tailScale ^ 10 := by
  -- Each unit of `i` gives the factor `x = τ (2 / M) ^ (k f) ≤ 1`; one such factor and the upper
  -- bound for `𝒟_main / 𝒟_id` give `τ ^ 7 x 𝒟_main ≤ τ ^ 8 (2 / b ^ 6) ^ (k f) 𝒟_id`.
  have hb : 2 ≤ S.b := two_le_b
  have hτ : 1 ≤ S.tailScale := one_le_tailScale
  have hM : 2 ≤ S.M := two_le_M
  have h_main : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  set m : ℕ := 𝔰.k * numInfPlaces E
  set x : ℝ := S.tailScale * (2 / S.M) ^ m with hx
  have h_ratio : 2 * S.b ≤ S.M :=
    calc
      2 * S.b ≤ S.b ^ 2 := by grw [hb, ← sq]
      _ ≤ S.b ^ 19 := pow_le_pow_right₀ S.one_le_b (by norm_num)
      _ ≤ (S.M : ℝ) := S.le_M
  have hx_le : x ≤ 1 :=
    calc x ≤ S.tailScale ^ 4 * (2 / S.M) ^ m := by grw [hx, ← le_self_pow₀ hτ four_ne_zero]
      _ = (2 * S.b / S.M) ^ m := by
        rw [tailScale_pow_four]
        ring
      _ ≤ 1 := pow_le_one₀ (by positivity) (div_le_one_of_le₀ h_ratio (by positivity))
  calc
    _ ≤ S.tailScale ^ (i + 1 + 6) * S.mainSecondMoment / ((S.M / 2) ^ (i * numInfPlaces E)) ^
      𝔰.k := by
      gcongr
    _ = S.tailScale ^ 7 * x ^ i * S.mainSecondMoment := by
      rw [hx, ← inv_div 2 (S.M : ℝ), inv_pow, inv_pow, div_inv_eq_mul]
      ring
    _ ≤ S.tailScale ^ 7 * x * ((S.M / S.b ^ 6) ^ m * S.identitySecondMoment) := by
      grw [pow_le_of_le_one (by positivity) hx_le hi, ok.mainSecondMoment_le]
    _ = (S.tailScale ^ 4) ^ 2 * (2 / S.b ^ 6) ^ m * S.identitySecondMoment := by
      simp only [hx, div_pow]
      field_simp
    _ ≤ (S.tailScale ^ 4) ^ 2 * (S.b / S.b ^ 6) ^ m * S.identitySecondMoment := by gcongr
    _ = S.identitySecondMoment / (S.tailScale ^ 4) ^ 3 := by
      rw [tailScale_pow_four, div_pow]
      field_simp
      ring
    _ ≤ S.identitySecondMoment / S.tailScale ^ 10 := by
      grw [← pow_mul, pow_le_pow_right₀ hτ (by norm_num : 10 ≤ 4 * 3)]

/-- **Remaining terms, pairs that do not lie in the same link class.** Let `E` be a CM field with a
primitive root of unity of order 5040, and let `S` be data of the filling theorem over `E` that
satisfy the standing hypotheses `S.IsAdmissible`. Sum over all classes `c`, `c'` and all near pairs
over them whose links (`New.link`) differ or for one of which `𝗀 = S.termDisc` vanishes. The
products of the sizes of the two terms add up to at most `b ^ (-k f) 𝒟_id`. -/
theorem sum_termSize_mul_not_inSameLinkClass_le {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} [HasPrimitiveRoot5040 E] [S.IsAdmissible] :
    ∑ c : S.Classes, ∑ c' : S.Classes,
      ∑' q : {q : S.G E × S.G E |
        S.IsNearPairOverAgreeingBlock c c' q ∧ ¬S.InSameLinkClass q.1 q.2},
        ENNReal.ofReal
          (S.termSize c c' (q : S.G E × S.G E).1 * S.termSize c c' (q : S.G E × S.G E).2) ≤
      .ofReal (S.identitySecondMoment / S.b ^ (𝔰.k * numInfPlaces E)) := by
  -- Apply `sum_termSize_mul_le` with `B = τ ^ (-10) 𝒟_id`, according to the corank of the links.
  have hM : 2 ≤ S.M := two_le_M
  have hτ : 1 ≤ S.tailScale := one_le_tailScale
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_const : S.tailScale * (S.identitySecondMoment / S.tailScale ^ 10) ≤
      S.identitySecondMoment / S.b ^ (𝔰.k * numInfPlaces E) :=
    calc
      _ = S.identitySecondMoment / S.tailScale ^ 9 := by field_simp
      _ ≤ S.identitySecondMoment / S.tailScale ^ 4 := by
        grw [pow_le_pow_right₀ hτ (by norm_num : 4 ≤ 9)]
      _ = _ := by rw [tailScale_pow_four]
  have hB : 0 ≤ S.identitySecondMoment / S.tailScale ^ 10 := by positivity
  refine (sum_termSize_mul_le (fun c c' ↦ {q : S.G E × S.G E | S.IsNearPairOverAgreeingBlock c c' q ∧ ¬S.InSameLinkClass q.1 q.2}) (fun c c' q hq ↦ hq.left) hB ?_).trans (ofReal_le_ofReal h_const)
  rintro c c' γ γ' ⟨hq, h_class : ¬S.InSameLinkClass γ γ'⟩
  set j : Fin (𝔰.ϱ + 2) := S.cellRank γ
  set j' : Fin (𝔰.ϱ + 2) := S.cellRank γ'
  set i : ℕ := S.linkCorank γ γ'
  have h_gain : S.pairDiscriminant c c' γ γ' ^ 2 ≤ (2 / S.M) ^ (2 * i * numInfPlaces E) *
      (S.levelGauge j c c' γ * S.levelGauge j' c c' γ') := hq.pairDiscriminant_sq_le
  obtain ⟨⟨-, h_cell : S.HasCellRank j γ⟩, ⟨-, h_cell' : S.HasCellRank j' γ'⟩, -⟩ := hq
  have h_corank : 𝔰.k ≤ finrank E (commonLink γ γ') + i + (j - 𝔰.ϱ) :=
    le_finrank_commonLink_add h_cell γ'
  rcases eq_or_ne i 0 with hi | hi
  · -- Equal links: `𝗀` vanishes for both terms, so both lie below the top cell rank, corank `0`.
    have h_link : link γ = link γ' := linkCorank_eq_zero_iff.1 hi
    have h_both : S.termDisc γ = 0 ↔ S.termDisc γ' = 0 :=
      termDisc_eq_zero_iff_of_link_eq h_cell h_cell' h_link
    have h_disc : S.termDisc γ = 0 :=
      by_contra fun h_ne ↦ h_class ⟨h_ne, mt h_both.2 h_ne, h_link⟩
    have h_low : ¬𝔰.ϱ < j := fun h_top ↦ h_cell.lt_iff_termDisc_ne_zero.1 h_top h_disc
    have h_low' : ¬𝔰.ϱ < j' := fun h_top ↦
      h_cell'.lt_iff_termDisc_ne_zero.1 h_top (h_both.1 h_disc)
    have h_full : 𝔰.k - finrank E (commonLink γ γ') = 0 := by lia
    have h_one : (S.pairDiscriminant c c' γ γ' * 1) ^ 2 ≤
        S.levelGauge j c c' γ * S.levelGauge j' c c' γ' := by simpa [hi] using h_gain
    have h_moment : S.cellRankSecondMoment j = S.identitySecondMoment / S.tailScale ^ 16 :=
      ite_eq_right h_low
    have h_moment' : S.cellRankSecondMoment j' = S.identitySecondMoment / S.tailScale ^ 16 :=
      ite_eq_right h_low'
    refine ⟨1, S.identitySecondMoment / S.tailScale ^ 16, one_pos, h_one, h_moment.le, h_moment'.le,
      le_of_eq ?_⟩
    rw [h_full, one_pow, zero_add]
    field_simp
  · -- Different links: the gain is `(M / 2) ^ (i f)`, and the corank is at most `i + 1`.
    have h_corank_le : 𝔰.k - finrank E (commonLink γ γ') ≤ i + 1 := by lia
    refine ⟨(S.M / 2) ^ (i * numInfPlaces E), S.mainSecondMoment, by positivity, ?_,
      cellRankSecondMoment_le_mainSecondMoment j, cellRankSecondMoment_le_mainSecondMoment j',
        pow_mul_mainSecondMoment_div_le hi h_corank_le⟩
    calc
      _ ≤ (2 / S.M) ^ (2 * i * numInfPlaces E) * (S.levelGauge j c c' γ * S.levelGauge j' c c' γ') *
          ((S.M / 2) ^ (i * numInfPlaces E)) ^ 2 := by grw [mul_pow, h_gain]
      _ = _ := by
        rw [← inv_div 2 (S.M : ℝ), inv_pow]
        field_simp
        ring

/-- **Remaining terms, pairs in the same link class.** Let `E` be a CM field with a primitive root
of unity of order 5040, and let `S` be data of the filling theorem over `E` that satisfy the
standing hypotheses `S.IsAdmissible`. Let `z ≠ 0`. Sum over all classes `c`, `c'` and all near pairs
over them with equal links (`New.link`), with `𝗀 = S.termDisc ≠ 0` for both terms, and whose
reduction `s` has `z ≤ S.meetNorm s`. The products of the sizes `S.termSize` of the two terms add up
to at most `(b ^ (2 f) / z) ^ k 𝒟_main`. -/
theorem sum_termSize_mul_inSameLinkClass_le {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} [HasPrimitiveRoot5040 E] [S.IsAdmissible] {z : ℕ} (hz : z ≠ 0) :
    ∑ c : S.Classes, ∑ c' : S.Classes,
      ∑' q : {q : S.G E × S.G E | S.IsNearPairOverAgreeingBlock c c' q ∧
        S.InSameLinkClass q.1 q.2 ∧ ∃ s : S.ResidueGL, z ≤ S.meetNorm s ∧ q.1 ∈ S.termsOver c s c'},
        ENNReal.ofReal
          (S.termSize c c' (q : S.G E × S.G E).1 * S.termSize c c' (q : S.G E × S.G E).2) ≤
      .ofReal ((S.b ^ (2 * numInfPlaces E) / z) ^ 𝔰.k * S.mainSecondMoment) := by
  have hτ : 1 ≤ S.tailScale := one_le_tailScale
  have h_main : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_const : S.tailScale * (S.tailScale ^ 7 * S.mainSecondMoment / z ^ 𝔰.k) =
      (S.b ^ (2 * numInfPlaces E) / z) ^ 𝔰.k * S.mainSecondMoment := by
    rw [div_pow, ← pow_mul, mul_assoc, mul_comm _ 𝔰.k, pow_mul', ← tailScale_pow_four]
    ring
  rw [← h_const]
  refine sum_termSize_mul_le (fun c c' ↦ {q : S.G E × S.G E | S.IsNearPairOverAgreeingBlock c c' q ∧ S.InSameLinkClass q.1 q.2 ∧ ∃ s : S.ResidueGL, z ≤ S.meetNorm s ∧ q.1 ∈ S.termsOver c s c'}) (fun c c' q hq ↦ hq.left) (by positivity) ?_
  rintro c c' γ γ' ⟨⟨⟨-, h_cell⟩, ⟨-, h_cell'⟩, s, h_agrees, h_over, h_over'⟩,
    ⟨h_disc, -, h_link⟩, s', h_meet, h_over_s'⟩
  obtain rfl : s' = s := eq_of_mem_termsOver h_over_s' h_over
  -- The links are equal and the cell rank is the top one: the gain is `z`, the corank `≤ 1`.
  have h_zero : S.linkCorank γ γ' = 0 := linkCorank_eq_zero_iff.2 h_link
  have h_top : 𝔰.ϱ < S.cellRank γ := h_cell.lt_iff_termDisc_ne_zero.2 h_disc
  have h_gain : (S.pairDiscriminant c c' γ γ' * z) ^ 2 ≤
      S.levelGauge (S.cellRank γ) c c' γ * S.levelGauge (S.cellRank γ') c c' γ' := by
    simpa [h_zero, h_top] using
      pairDiscriminant_sq_le h_agrees h_meet h_over h_over' h_cell h_cell'
  have h_corank : 𝔰.k - finrank E (commonLink γ γ') ≤ 1 := by
    have h_rank : 𝔰.k ≤ finrank E (commonLink γ γ') + S.linkCorank γ γ' +
        (S.cellRank γ - 𝔰.ϱ) := le_finrank_commonLink_add h_cell γ'
    lia
  have h_pow : S.tailScale ^ (𝔰.k - finrank E (commonLink γ γ') + 6) * S.mainSecondMoment /
      (z : ℝ) ^ 𝔰.k ≤ S.tailScale ^ 7 * S.mainSecondMoment / (z : ℝ) ^ 𝔰.k := by
    gcongr
    lia
  exact ⟨z, S.mainSecondMoment, by positivity, h_gain, cellRankSecondMoment_le_mainSecondMoment _,
    cellRankSecondMoment_le_mainSecondMoment _, h_pow⟩

/-- The pieces into which a block is split: one for each link, and one for `𝗀 = 0`. -/
abbrev Piece (E : Type) [Field E] (𝔰 : Shape) : Type :=
  Option (Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E))

open scoped Classical in
/-- The piece of a term `γ`: its link if `𝗀(γ) = S.termDisc γ ≠ 0`; the terms with `𝗀 = 0` form one
further piece. -/
noncomputable def piece {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    (γ : S.G E) : Piece E 𝔰 :=
  if S.termDisc γ = 0 then none else some (link γ)

/-- The piece of `γ` is the submodule `Λ` if and only if `𝗀(γ) = S.termDisc γ` is not zero and the
link of `γ` is `Λ`. -/
lemma piece_eq_some_iff {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    {γ : S.G E} {Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)} :
    S.piece γ = some Λ ↔ S.termDisc γ ≠ 0 ∧ link γ = Λ := by
  by_cases h_disc : S.termDisc γ = 0 <;> simp [piece, h_disc]

/-- The part `T ∩ S.piece ⁻¹' {κ}` of a stable set `T` in one piece `κ` is stable. A stable set is
one invariant on both sides under the rational points of the Bessel unipotent group. This holds
because `S.termDisc` and the link are invariant. -/
lemma IsStable.inter_piece {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    {T : Set (S.G E)} (hT : S.IsStable T) (κ : Piece E 𝔰) :
    S.IsStable (T ∩ S.piece ⁻¹' {κ}) := by
  classical
  intro u hu u' hu' γ
  have h_piece : S.piece (u⁻¹ * γ * u') = S.piece γ := by
    simp [piece, frameDisc_frameGram_inv_mul_mul_of_mem_besselU hu hu',
      link_inv_mul_mul_of_mem_besselU hu hu']
  simp [hT u hu u' hu' γ, h_piece]

/-- A near representative of `T` over a block `(c, s, c')` (a chosen near term, that has a cell
rank, where `s` agrees) belongs to `T`. -/
lemma mem_of_mem_nearRepresentativesOver {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} {c c' : S.Classes} {T : Set (S.G E)} {s : S.ResidueGL}
    {p : S.G E} (hp : p ∈ S.nearRepresentativesOver T c s c') : p ∈ T :=
  hp.left.left

/-- A near representative of `T` over the block `(c, s, c')` is a term over this block. -/
lemma mem_termsOver_of_mem_nearRepresentativesOver {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} {c c' : S.Classes} {T : Set (S.G E)}
    {s : S.ResidueGL} {p : S.G E} (hp : p ∈ S.nearRepresentativesOver T c s c') :
    p ∈ S.termsOver c s c' :=
  hp.left.right

/-- Two near representatives over the same block `(c, s, c')` form a near pair over an agreeing
block, that is, two near representatives over one block whose reduction `s` agrees. -/
lemma isNearPairOverAgreeingBlock_of_mem_nearRepresentativesOver {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} {c c' : S.Classes}
    {T T' : Set (S.G E)} {s : S.ResidueGL} {p p' : S.G E}
    (hp : p ∈ S.nearRepresentativesOver T c s c')
    (hp' : p' ∈ S.nearRepresentativesOver T' c s c') :
    S.IsNearPairOverAgreeingBlock c c' (p, p') := by
  obtain ⟨⟨-, h_over⟩, h_agrees, h_near⟩ := hp
  obtain ⟨⟨-, h_over'⟩, -, h_near'⟩ := hp'
  exact ⟨h_near, h_near', s, h_agrees, h_over, h_over'⟩

/-- Let `E` be a CM field with a primitive root of unity of order 5040, and let `S` be data of the
filling theorem over `E` that satisfy the standing hypotheses `S.IsAdmissible`. Let `T`, `T'` be
subsets of `Γ* = S.remainingTerms` that are stable, that is, invariant on both sides under the
rational points of the Bessel unipotent group. The product of the norms of the sums of the
amplitudes of their terms over `(c, s, c')` is at most the sum, over a near representative of `T`
and one of `T'`, of the square of the covolume `S.unipotentCovolume` times the product of the two
sizes.

A rational point `γ` lies over `(c, s, c')` if `h_c⁻¹ γ h_c'` (`h_c = S.classRep c`) is integral
with reduction `s`. Its amplitude is the integral over the archimedean points `y` of
`β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^*`, where `β_c = S.classCutoff c` and `W` is the cut Bessel
function, the Bessel function times a cutoff in the length `besselLength` at each infinite place. A
near representative of `T` over `(c, s, c')` is a `γ ∈ T` over `(c, s, c')` that is near (some
archimedean point `y` and `γ⁻¹ y` are both reduced and of bounded size, `S.boxedPoints`), is the
chosen element of its double coset under the groups `S.classUnipotent₀` and has a cell rank; there
are none unless `S.Agrees s`. The size `S.termSize c c' γ` is `τ² (D_j / (n_p G ^ k)) ^ (1 / 2)`,
where `j = S.cellRank γ` is the index of the cell of `γ`, `D_j = S.cellRankSecondMoment j`,
`G = S.levelGauge j c c' γ` is its gauge, `n_p = S.pairCountScale` and `τ = S.tailScale`. -/
lemma enorm_amplitudeSum_mul_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    [HasPrimitiveRoot5040 E] [S.IsAdmissible] {c c' : S.Classes} {T T' : Set (S.G E)}
    (hT : S.IsStable T) (hT' : S.IsStable T')
    (h_sub : T ⊆ S.remainingTerms) (h_sub' : T' ⊆ S.remainingTerms) {s : S.ResidueGL} :
    ‖S.amplitudeSum .cut T c s c'‖ₑ * ‖S.amplitudeSum .cut T' c s c'‖ₑ ≤
      ∑' q : S.nearRepresentativesOver T c s c' × S.nearRepresentativesOver T' c s c',
        .ofReal (S.unipotentCovolume ^ 2) *
        .ofReal (S.termSize c c' q.1 * S.termSize c c' q.2) := by
  grw [enorm_amplitudeSum_le_tsum_termSize hT h_sub,
    enorm_amplitudeSum_le_tsum_termSize hT' h_sub']
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_prod]
  refine ENNReal.tsum_le_tsum fun ⟨p, p'⟩ ↦ le_of_eq ?_
  have h_size : 0 ≤ S.termSize c c' p := by
    unfold termSize orbitBound
    positivity
  simp only [ofReal_mul S.unipotentCovolume_pos.le, ofReal_pow S.unipotentCovolume_pos.le,
    ofReal_mul h_size]
  ring

/-- Let `E` be a CM field with a primitive root of unity of order 5040, and let `S` be data of the
filling theorem over `E` that satisfy the standing hypotheses `S.IsAdmissible`. Let
`T ⊆ Γ* = S.remainingTerms` be stable (invariant on both sides under the rational points of the
Bessel unipotent group). The squared norm of the sum of the amplitudes of the terms of `T` over
`(c, s, c')` is at most the sum over submodules `Λ` of the same squared norms for the terms of `T`
with `𝗀 = S.termDisc ≠ 0` and link `Λ`, plus `S.unipotentCovolume ^ 2` times the sum of the products
of the sizes over the pairs of near representatives of `T` whose links differ or for one of which
`𝗀` vanishes.

The link `link γ` is the module of pairs (class of `t`, class of `γ⁻¹ t`) in `X^⊥/X`,
`X = ⟨e₁, …, e_ϱ⟩`, `t ⊥ X, γ X`. A rational point `γ` lies over `(c, s, c')` if `h_c⁻¹ γ h_c'`
(`h_c = S.classRep c`) is integral with reduction `s`. Its amplitude is the integral over the
archimedean points `y` of `β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^*`, where `β_c = S.classCutoff c` and
`W` is the cut Bessel function, the Bessel function times a cutoff in the length `besselLength` at
each infinite place. A near representative of `T` over `(c, s, c')` is a `γ ∈ T` over `(c, s, c')`
that is near (some archimedean point `y` and `γ⁻¹ y` are both reduced and of bounded size,
`S.boxedPoints`), is the chosen element of its double coset under the groups `S.classUnipotent₀` and
has a cell rank; there are none unless `S.Agrees s`. The size `S.termSize c c' γ` is
`τ² (D_j / (n_p G ^ k)) ^ (1 / 2)`, where `j = S.cellRank γ` is the index of the cell of `γ`,
`D_j = S.cellRankSecondMoment j`, `G = S.levelGauge j c c' γ` is its gauge, `n_p = S.pairCountScale`
and `τ = S.tailScale`. -/
lemma enorm_amplitudeSum_sq_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    [HasPrimitiveRoot5040 E] [S.IsAdmissible] {c c' : S.Classes} {T : Set (S.G E)}
    (hT : S.IsStable T) (h_sub : T ⊆ S.remainingTerms) (s : S.ResidueGL) :
    ‖S.amplitudeSum .cut T c s c'‖ₑ ^ 2 ≤
      ∑' Λ : Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E),
        ‖S.amplitudeSum .cut (T ∩ {γ : S.G E | S.termDisc γ ≠ 0} ∩ link ⁻¹' {Λ}) c s c'‖ₑ ^ 2 +
      .ofReal (S.unipotentCovolume ^ 2) *
        ∑' q : {q ∈ S.nearRepresentativesOver T c s c' ×ˢ S.nearRepresentativesOver T c s c' |
            ¬S.InSameLinkClass q.1 q.2},
          .ofReal
            (S.termSize c c' (q : S.G E × S.G E).1 * S.termSize c c' (q : S.G E × S.G E).2) := by
  -- Expand the square into pairs of pieces. The squares of the pieces with `𝗀 ≠ 0` stay; every
  -- other product is bounded by the sizes of pairs of near representatives that do not lie in the
  -- same link class.
  let part (κ : Piece E 𝔰) : ℝ≥0∞ := ‖S.amplitudeSum .cut (T ∩ S.piece ⁻¹' {κ}) c s c'‖ₑ
  let product (p : Piece E 𝔰 × Piece E 𝔰) : ℝ≥0∞ := part p.1 * part p.2
  let diagonal : Set (Piece E 𝔰 × Piece E 𝔰) := Set.range fun Λ ↦ (some Λ, some Λ)
  have h_diagonal : ∑' p : diagonal, product p =
      ∑' Λ, ‖S.amplitudeSum .cut (T ∩ {γ | S.termDisc γ ≠ 0} ∩ link ⁻¹' {Λ}) c s c'‖ₑ ^ 2 := by
    refine (tsum_range product fun Λ Λ' h ↦ by simpa using h).trans (tsum_congr fun Λ ↦ ?_)
    have h_set : T ∩ S.piece ⁻¹' {some Λ} = T ∩ {γ | S.termDisc γ ≠ 0} ∩ link ⁻¹' {Λ} :=
      Set.ext fun γ ↦ by simp [piece_eq_some_iff, and_assoc]
    simp only [product, part, h_set, sq]
  let nearRepsOfPiece (κ : Piece E 𝔰) : Set (S.G E) :=
    S.nearRepresentativesOver (T ∩ S.piece ⁻¹' {κ}) c s c'
  let apart : Set (S.G E × S.G E) :=
    {q ∈ S.nearRepresentativesOver T c s c' ×ˢ S.nearRepresentativesOver T c s c' |
      ¬S.InSameLinkClass q.1 q.2}
  have h_nearReps_subset {κ : Piece E 𝔰} :
      nearRepsOfPiece κ ⊆ S.nearRepresentativesOver T c s c' :=
    fun q ⟨⟨⟨hγ, _⟩, h_over⟩, h_rest⟩ ↦ ⟨⟨hγ, h_over⟩, h_rest⟩
  have h_piece {κ : Piece E 𝔰} {q : S.G E} (hq : q ∈ nearRepsOfPiece κ) : S.piece q = κ :=
    (mem_of_mem_nearRepresentativesOver hq).right
  have h_mem (p : ↥diagonalᶜ) (q : nearRepsOfPiece p.val.1) (q' : nearRepsOfPiece p.val.2) :
      (q.val, q'.val) ∈ apart := by
    refine ⟨⟨h_nearReps_subset q.prop, h_nearReps_subset q'.prop⟩,
      fun ⟨h_disc, h_disc', h_link⟩ ↦ p.prop ?_⟩
    exact ⟨link q.val, by simp [Prod.ext_iff, ← h_piece q.prop, ← h_piece q'.prop, piece,
      h_disc, h_disc', h_link]⟩
  have h_others : ∑' p : ↥diagonalᶜ, product p ≤
      .ofReal (S.unipotentCovolume ^ 2) * ∑' q : apart, .ofReal
        (S.termSize c c' (q : S.G E × S.G E).1 * S.termSize c c' (q : S.G E × S.G E).2) := by
    -- One sum over a pair of pieces and a near representative of each; the terms determine the
    -- pieces.
    let pair (x : Σ p : ↥diagonalᶜ, nearRepsOfPiece p.val.1 × nearRepsOfPiece p.val.2) : apart :=
      ⟨(x.2.1, x.2.2), h_mem x.1 x.2.1 x.2.2⟩
    have h_injective : pair.Injective := by
      rintro ⟨⟨⟨κ₁, κ₁'⟩, _⟩, ⟨q, hq₁⟩, q', hq₁'⟩ ⟨⟨⟨κ₂, κ₂'⟩, _⟩, ⟨_, hq₂⟩, _, hq₂'⟩ ⟨⟩
      obtain rfl : κ₁ = κ₂ := (h_piece hq₁).symm.trans (h_piece hq₂)
      obtain rfl : κ₁' = κ₂' := (h_piece hq₁').symm.trans (h_piece hq₂')
      rfl
    let size (q : S.G E × S.G E) : ℝ≥0∞ :=
      .ofReal (S.unipotentCovolume ^ 2) * .ofReal (S.termSize c c' q.1 * S.termSize c c' q.2)
    calc
      _ ≤ ∑' (p : ↥diagonalᶜ) (q : nearRepsOfPiece p.val.1 × nearRepsOfPiece p.val.2),
          size (q.1, q.2) :=
        ENNReal.tsum_le_tsum fun p ↦
          enorm_amplitudeSum_mul_le (hT.inter_piece p.val.1) (hT.inter_piece p.val.2)
            (Set.inter_subset_left.trans h_sub) (Set.inter_subset_left.trans h_sub)
      _ = ∑' x, size (pair x) := (ENNReal.tsum_sigma' fun x ↦ size (pair x)).symm
      _ ≤ ∑' q : apart, size q := tsum_comp_le_tsum_of_injective h_injective fun q ↦ size q
      _ = _ := ENNReal.tsum_mul_left
  calc
    _ ≤ (∑' κ, part κ) ^ 2 := by grw [enorm_amplitudeSum_le_tsum_fibre S.piece]
    _ = ∑' p : Piece E 𝔰 × Piece E 𝔰, product p := by
      simp_rw [product, sq, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_prod]
    _ = ∑' p : diagonal, product p + ∑' p : ↥diagonalᶜ, product p :=
      (ENNReal.summable.tsum_add_tsum_compl (s := diagonal) ENNReal.summable).symm
    _ ≤ _ := add_le_add h_diagonal.le h_others

/-- **Remaining terms, reduction to one link.** Let `E` be a CM field with a primitive root of unity
of order 5040, and let `S` be data of the filling theorem over `E` that satisfy the standing
hypotheses `S.IsAdmissible`. Let `Ω` be a set of reductions, `w ≥ 0` and `ν = S.unipotentCovolume`.
Suppose that the terms with `𝗀 = S.termDisc ≠ 0`, taken link by link, have sum of squared norms of
amplitude sums (`linkSecondMoment`) at most `w ν²` over `Ω`. Then the second moment over `Ω` of
`Γ* = S.remainingTerms`, for the cut Bessel function, is at most `w + b ^ (-k f) 𝒟_id`. -/
theorem secondMoment_remainingTerms_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    [HasPrimitiveRoot5040 E] [S.IsAdmissible] {w : ℝ} {Ω : Set S.ResidueGL} (hw : 0 ≤ w)
    (h_linkMoment : linkSecondMoment {γ : S.G E | S.termDisc γ ≠ 0} Ω ≤
      ENNReal.ofReal (w * S.unipotentCovolume ^ 2)) :
    secondMoment (S.amplitudeSum .cut S.remainingTerms) Ω ≤
      w + S.identitySecondMoment / S.b ^ (𝔰.k * numInfPlaces E) := by
  -- Bound each block by `enorm_amplitudeSum_sq_le`, and sum over the pairs that do not satisfy
  -- `InSameLinkClass` by `sum_termSize_mul_not_inSameLinkClass_le`.
  classical
  set T : Set (S.G E) := S.remainingTerms with hT
  have h_inter : T ∩ {γ | S.termDisc γ ≠ 0} = {γ | S.termDisc γ ≠ 0} :=
    Set.inter_eq_right.2 fun γ hγ ↦ .inl hγ
  rw [← h_inter] at h_linkMoment
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have hν : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  have hb_pos : 0 < S.b := b_pos
  let size (c c' : S.Classes) (q : S.G E × S.G E) : ℝ≥0∞ :=
    .ofReal (S.termSize c c' q.1 * S.termSize c c' q.2)
  let apartOver (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) : Set (S.G E × S.G E) :=
    {q ∈ S.nearRepresentativesOver T c s c' ×ˢ S.nearRepresentativesOver T c s c' |
      ¬S.InSameLinkClass q.1 q.2}
  let apart (c c' : S.Classes) : Set (S.G E × S.G E) :=
    {q | S.IsNearPairOverAgreeingBlock c c' q ∧ ¬S.InSameLinkClass q.1 q.2}
  have h_mem {c c' : S.Classes} {s : S.ResidueGL} : apartOver c s c' ⊆ apart c c' :=
    fun q ⟨⟨hq, hq'⟩, h_class⟩ ↦ ⟨isNearPairOverAgreeingBlock_of_mem_nearRepresentativesOver hq hq',
      h_class⟩
  -- A pair of terms determines its `s`.
  have h_blocks (c c' : S.Classes) :
      ∑' s : Ω, ∑' q : apartOver c s c', size c c' q ≤ ∑' q : apart c c', size c c' q := by
    let pair (x : Σ s : Ω, apartOver c s c') : apart c c' := ⟨x.2, h_mem x.2.prop⟩
    have h_injective : pair.Injective := by
      rintro ⟨⟨s, _⟩, q, ⟨hq, _⟩, _⟩ ⟨⟨s', _⟩, q', ⟨hq', _⟩, _⟩ ⟨⟩
      obtain rfl : s = s' := eq_of_mem_termsOver (mem_termsOver_of_mem_nearRepresentativesOver hq)
        (mem_termsOver_of_mem_nearRepresentativesOver hq')
      rfl
    exact (ENNReal.tsum_sigma' fun x ↦ size c c' (pair x)).symm.trans_le
      (tsum_comp_le_tsum_of_injective h_injective fun q ↦ size c c' q)
  have h_block (c c' : S.Classes) (s : Ω) : ‖S.amplitudeSum .cut T c s c'‖ₑ ^ 2 ≤
      ∑' Λ, ‖S.amplitudeSum .cut (T ∩ {γ | S.termDisc γ ≠ 0} ∩ link ⁻¹' {Λ}) c s c'‖ₑ ^ 2 +
        .ofReal (S.unipotentCovolume ^ 2) * ∑' q : apartOver c s c', size c c' q :=
    enorm_amplitudeSum_sq_le isStable_remainingTerms hT.subset s
  suffices ENNReal.ofReal (∑ c, ∑ c', ∑ s with s ∈ Ω, ‖S.amplitudeSum .cut T c s c'‖ ^ 2) ≤
      .ofReal ((w + S.identitySecondMoment / S.b ^ (𝔰.k * numInfPlaces E)) * S.unipotentCovolume ^
        2) by
    simp_rw [secondMoment, ← Finset.sum_div]
    rwa [div_le_iff₀ (by positivity), ← ofReal_le_ofReal_iff (by positivity)]
  calc
    _ = ∑ c, ∑ c', ∑' s : Ω, ‖S.amplitudeSum .cut T c s c'‖ₑ ^ 2 := by
      simp (disch := (intros; positivity)) [← sum_subtype_eq_sum_filter, ofReal_sum_of_nonneg]
    _ ≤ linkSecondMoment (T ∩ {γ | S.termDisc γ ≠ 0}) Ω + .ofReal (S.unipotentCovolume ^ 2) *
        ∑ c, ∑ c', ∑' s : Ω, ∑' q : apartOver c s c', size c c' q := by
      grw [h_block]
      simp [linkSecondMoment, sum_add_distrib, mul_sum]
    _ ≤ .ofReal (w * S.unipotentCovolume ^ 2) + .ofReal (S.unipotentCovolume ^ 2) *
        .ofReal (S.identitySecondMoment / S.b ^ (𝔰.k * numInfPlaces E)) := by
      grw [h_blocks, h_linkMoment]
      gcongr
      exact sum_termSize_mul_not_inSameLinkClass_le
    _ = _ := by
      rw [add_mul, ofReal_add (by positivity) (by positivity),
        mul_comm (S.identitySecondMoment / _), ofReal_mul (sq_nonneg S.unipotentCovolume)]

/-- **Remaining terms, one link at a time.** Let `E` be a CM field with a primitive root of unity of
order 5040, and let `S` be data of the filling theorem over `E` that satisfy the standing hypotheses
`S.IsAdmissible`. Let `Ω` be a set of reductions, that is, of elements of `S.ResidueGL`, the product
of the general linear groups over the residue fields at the chosen places above the level `M = S.M`.
A reduction `s` meets at a place above `M` if, modulo that place, the span of the frame and its
image under `s` share a nonzero vector; `S.meetNorm s` is the norm of the product of the places at
which `s` meets. Let `z ≠ 0` be a natural number with `z ≤ S.meetNorm s` for every `s ∈ Ω`.

Let `T` be the set of rational points `γ` of the unitary group with `S.termDisc γ ≠ 0`. For classes
`c`, `c'`, a reduction `s` and a submodule `Λ`, take the sum of the amplitudes of the `γ ∈ T` that
lie over `(c, s, c')` and have link `Λ`. The squared norms of these sums, added over all `c`, `c'`,
`s ∈ Ω` and `Λ`, give `linkSecondMoment T Ω`, and this is at most `(b ^ (2 f) / z) ^ k 𝒟_main ν²`.
Here `b = S.b` is the size parameter, `k = 𝔰.k` is the dimension of the definite space, `f` is the
number of infinite places of `E`, and `𝒟_main = S.mainSecondMoment` and the covolume
`ν = S.unipotentCovolume` are real constants attached to `S`. -/
theorem linkSecondMoment_le_of_le_meetNorm {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : Filling E 𝔰} [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    {Ω : Set S.ResidueGL} {z : ℕ} (hz : z ≠ 0)
    (h_meet : ∀ s ∈ Ω, z ≤ S.meetNorm s) :
    linkSecondMoment {γ : S.G E | S.termDisc γ ≠ 0} Ω ≤
      ENNReal.ofReal ((S.b ^ (2 * numInfPlaces E) / z) ^ 𝔰.k * S.mainSecondMoment *
        S.unipotentCovolume ^ 2) := by
  -- The square of the block of one link is bounded by pairs of near representatives in the same
  -- link class.
  let Link : Type := Submodule E (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E)
  let terms (Λ : Link) : Set (S.G E) := {γ : S.G E | S.termDisc γ ≠ 0} ∩ link ⁻¹' {Λ}
  have h_stable (Λ : Link) : S.IsStable (terms Λ) := by
    intro u hu u' hu' γ
    simp [terms, frameDisc_frameGram_inv_mul_mul_of_mem_besselU hu hu',
      link_inv_mul_mul_of_mem_besselU hu hu']
  have h_sub (Λ : Link) : terms Λ ⊆ S.remainingTerms := fun γ ⟨h_disc, _⟩ ↦ .inl h_disc
  let nearRepsInLink (c c' : S.Classes) (p : Ω × Link) : Set (S.G E) :=
    S.nearRepresentativesOver (terms p.2) c p.1 c'
  let sameLinkPairs (c c' : S.Classes) : Set (S.G E × S.G E) :=
    {q : S.G E × S.G E | S.IsNearPairOverAgreeingBlock c c' q ∧ S.InSameLinkClass q.1 q.2 ∧
      ∃ s : S.ResidueGL, z ≤ S.meetNorm s ∧ q.1 ∈ S.termsOver c s c'}
  let size (c c' : S.Classes) (q : S.G E × S.G E) : ℝ≥0∞ :=
    .ofReal (S.termSize c c' q.1 * S.termSize c c' q.2)
  have h_mem {c c' : S.Classes} (p : Ω × Link) (q q' : nearRepsInLink c c' p) :
      (q.val, q'.val) ∈ sameLinkPairs c c' := by
    obtain ⟨⟨s, hs⟩, Λ⟩ := p
    obtain ⟨γ, hγ⟩ := q
    obtain ⟨γ', hγ'⟩ := q'
    obtain ⟨h_disc : S.termDisc γ ≠ 0, h_link : link γ = Λ⟩ := mem_of_mem_nearRepresentativesOver hγ
    obtain ⟨h_disc' : S.termDisc γ' ≠ 0, h_link' : link γ' = Λ⟩ :=
      mem_of_mem_nearRepresentativesOver hγ'
    have h_pair : S.IsNearPairOverAgreeingBlock c c' (γ, γ') :=
      isNearPairOverAgreeingBlock_of_mem_nearRepresentativesOver hγ hγ'
    have h_class : S.InSameLinkClass γ γ' := ⟨h_disc, h_disc', h_link.trans h_link'.symm⟩
    exact ⟨h_pair, h_class, s, h_meet s hs, mem_termsOver_of_mem_nearRepresentativesOver hγ⟩
  have h_blocks (c c' : S.Classes) :
      ∑' (s : Ω) (Λ : Link), ‖S.amplitudeSum .cut (terms Λ) c s c'‖ₑ ^ 2 ≤
        .ofReal (S.unipotentCovolume ^ 2) * ∑' q : sameLinkPairs c c', size c c' q := by
    -- A pair of terms determines its `s` and its link.
    let pair (x : Σ p : Ω × Link, nearRepsInLink c c' p × nearRepsInLink c c' p) :
        sameLinkPairs c c' :=
      ⟨(x.2.1, x.2.2), h_mem x.1 x.2.1 x.2.2⟩
    have h_injective : pair.Injective := by
      rintro ⟨⟨⟨s, _⟩, Λ⟩, ⟨q, hq⟩, q', _⟩ ⟨⟨⟨s', _⟩, Λ'⟩, ⟨_, hq'⟩, _, _⟩ ⟨⟩
      obtain rfl : s = s' := eq_of_mem_termsOver (mem_termsOver_of_mem_nearRepresentativesOver hq)
        (mem_termsOver_of_mem_nearRepresentativesOver hq')
      obtain ⟨-, h_link : link q = Λ⟩ := mem_of_mem_nearRepresentativesOver hq
      obtain ⟨-, h_link' : link q = Λ'⟩ := mem_of_mem_nearRepresentativesOver hq'
      obtain rfl : Λ = Λ' := h_link.symm.trans h_link'
      rfl
    calc
      _ = ∑' p : Ω × Link, ‖S.amplitudeSum .cut (terms p.2) c p.1 c'‖ₑ ^ 2 :=
        ENNReal.tsum_prod.symm
      _ ≤ ∑' (p : Ω × Link) (q : nearRepsInLink c c' p × nearRepsInLink c c' p),
          .ofReal (S.unipotentCovolume ^ 2) * size c c' (q.1, q.2) :=
        ENNReal.tsum_le_tsum fun p ↦ (sq _).trans_le
          (enorm_amplitudeSum_mul_le (h_stable p.2) (h_stable p.2) (h_sub p.2) (h_sub p.2))
      _ = ∑' x, .ofReal (S.unipotentCovolume ^ 2) * size c c' (pair x) :=
        by
          -- Elaborate the reindexing without the expected type: matching the double sum
          -- against `tsum_sigma'` directly is a higher-order problem that exhausts the
          -- heartbeats.
          have h_reindex :=
            ENNReal.tsum_sigma' (fun x ↦ .ofReal (S.unipotentCovolume ^ 2) * size c c' (pair x))
          exact h_reindex.symm
      _ ≤ ∑' q : sameLinkPairs c c', .ofReal (S.unipotentCovolume ^ 2) * size c c' q :=
        tsum_comp_le_tsum_of_injective h_injective fun q ↦
          .ofReal (S.unipotentCovolume ^ 2) * size c c' q
      _ = _ := ENNReal.tsum_mul_left
  calc
    _ = ∑ c : S.Classes, ∑ c' : S.Classes,
        ∑' (s : Ω) (Λ : Link), ‖S.amplitudeSum .cut (terms Λ) c s c'‖ₑ ^ 2 := by
      simp only [linkSecondMoment, tsum_fintype (β := S.Classes), terms, Link]
    _ ≤ .ofReal (S.unipotentCovolume ^ 2) *
        ∑ c : S.Classes, ∑ c' : S.Classes, ∑' q : sameLinkPairs c c', size c c' q := by
      grw [h_blocks]
      simp only [mul_sum, le_refl]
    _ ≤ .ofReal (S.unipotentCovolume ^ 2) *
        .ofReal ((S.b ^ (2 * numInfPlaces E) / z) ^ 𝔰.k * S.mainSecondMoment) := by
      gcongr
      exact sum_termSize_mul_inSameLinkClass_le hz
    _ = _ := by rw [mul_comm _ (S.unipotentCovolume ^ 2), ofReal_mul (sq_nonneg _)]

end New.Filling

end GrhPort6

-- New.Spanning.Unfolding.SquareExpansion
section GrhPort7

/-!
# The expansion of the squares and the second moment near the Bessel subgroup

This file proves the expansion of the squares and the bound on the second moment near `R̄₀`, where
`R̄₀ = reducedImage besselS` is the reduction of the Bessel subgroup. These results concern the
operators `P_s = P* s P`, stated in terms of their blocks. The terms in the Bessel subgroup give the
operator `r_ψ(s)`, which is `New.Filling.besselTranslate`, and the terms off it give `P_s - r_ψ(s)`.
Along the way it treats the terms of cell rank `0` and the cosets `ζ R̄₀` by integral `ζ ∈ E` with
`ζ ζ̄ = 1`, called roots of unity (these are the roots of unity of `E`, by Kronecker's theorem), and
it computes the blocks of the Bessel subgroup.

## Main definitions and results

* `New.Filling.sqrt_secondMoment_compl_besselS_le`: the expansion of the squares.
* `New.Filling.secondMoment_compl_besselS_le`: `P_s` is close to `r_ψ(s)` near `R̄₀`.

Notions from other files:
* `termsOver c s c'`: the rational `γ` such that `h_c⁻¹ γ h_c'` (`translateByClassReps`) is integral
  with reduction `s`; such a `γ` lies over the block `(c, s, c')`.
* `amplitudeSum side T c s c'`: the sum of the amplitudes of the elements of `T` over that block.
* `secondMoment A Ω`: the sum of `‖A c s c'‖² / unipotentCovolume²` over all classes `c`, `c'` and
  `s ∈ Ω`.
* `reducedImage A`: the image in the finite group `ResidueGL` of the integral elements of `A`.
-/

namespace New

open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype

attribute [local instance low] Fintype.ofFinite

section Scalars

variable {R n : Type} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n] (J : Matrix n n R)

/-- A scalar `ζ` with `ζ ζ̄ = 1` as an isometry of the form `J`. -/
noncomputable def scalarIsometry (ζ : R) (hζ : ζ * star ζ = 1) : U J :=
  ⟨⟨ζ • 1, star ζ • 1, by simp [smul_smul, mul_comm, hζ], by simp [smul_smul, hζ]⟩,
    show (ζ • 1)ᴴ * J * (ζ • 1) = J by simp [smul_smul, hζ]⟩

lemma scalarIsometry_one (h : (1 : R) * star 1 = 1) : scalarIsometry J 1 h = 1 := by
  ext : 2
  simp [scalarIsometry]

/-- For `ζ ζ̄ = 1` and an isometry `g` of `J`, the matrix of `ζ⁻¹ g` is `ζ̄` times that of `g`. -/
lemma val_scalarIsometry_inv_mul {ζ : R} (hζ : ζ * star ζ = 1) (g : U J) :
    (((scalarIsometry J ζ hζ)⁻¹ * g : U J) : GL n R).val = star ζ • (g : GL n R).val := by
  simp [scalarIsometry]

end Scalars

/-- Let `ϱ > 0`, so that the first frame vector `e₁` is orthogonal to the frame. If `g` maps `e₁` to
a multiple of itself, then the leading minors of positive size of `frameGram g`, the matrix of the
products of the frame with its image under `g`, vanish. -/
lemma leadingMinor_frameGram_eq_zero {R : Type} [CommRing R] {𝔰 : Shape} (T : 𝔰.Form R)
    (hϱ : 0 < 𝔰.ϱ) {g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R}
    (hg : ∀ j : 𝔰.BesselIndex, j ≠ 𝔰.besselFrame 0 → g j (𝔰.besselFrame 0) = 0)
    {l : Fin (𝔰.ϱ + 2)} (hl : 0 < l.val) : leadingMinor (T.frameGram g) l = 0 := by
  have h_orth (b : Fin (𝔰.ϱ + 1)) : T.splitGram (𝔰.besselFrame b) (𝔰.besselFrame 0) = 0 := by
    rw [show 𝔰.besselFrame 0 = .inl ⟨0, hϱ⟩ from besselFrame_castSucc ⟨0, hϱ⟩]
    cases b using Fin.lastCases <;> simp [splitGram]
  have h_col (b : Fin (𝔰.ϱ + 1)) : T.frameGram g b 0 = 0 := by
    rw [Shape.Form.frameGram, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_eq_single (𝔰.besselFrame 0)
      fun j hj ↦ by rw [hg j hj, mul_zero], h_orth, zero_mul]
  exact det_eq_zero_of_column_eq_zero ⟨0, hl⟩ fun a ↦ h_col (Fin.castLE l.is_le a)

lemma sqrt_add_le_sqrt_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith [mul_nonneg x.sqrt_nonneg y.sqrt_nonneg]

/-- A real function `β` of positive type on a group, that is, with `β (a⁻¹ b) = ⟪u a, u b⟫` for
vectors `u a` of an inner product space, is largest at `1`. -/
lemma le_apply_one_of_inner_eq {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {β : G → ℝ} {u : G → V}
    (h_posType : ∀ a b : G, ⟪u a, u b⟫_ℂ = β (a⁻¹ * b)) (s : G) : β s ≤ β 1 := by
  have h_norm (a : G) : ‖u a‖ ^ 2 = β 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), h_posType, inv_mul_cancel, RCLike.re_to_complex, ofReal_re]
  calc β s = RCLike.re ⟪u 1, u s⟫_ℂ := by simp [h_posType]
    _ ≤ ‖u 1‖ * ‖u s‖ := re_inner_le_norm (u 1) (u s)
    _ ≤ β 1 := by linarith [two_mul_le_add_sq ‖u 1‖ ‖u s‖, h_norm 1, h_norm s]

open scoped Classical in
/-- The sum of `β` over the elements of a subgroup `H` with the property `p`, read in the whole
group. -/
lemma sum_subgroup_filter {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (p : G → Prop)
    (β : G → ℝ) : ∑ s : H with p s.val, β s.val = ∑ s : G with s ∈ H ∧ p s, β s := by
  rw [← filter_filter, sum_filter, sum_filter p, sum_subtype (p := (· ∈ H)) _ (by simp)]

/-- If row `j` of `M` vanishes before the index `b`, and `v` vanishes after `b` and is `1` at `b`,
then the entry `j` of `M v` is `M j b`. -/
lemma mulVec_apply_eq_of_eq_zero_of_lt {R m n : Type*} [Semiring R] [Fintype n] [LinearOrder n]
    {M : Matrix m n R} {v : n → R} {j : m} {b : n} (hM : ∀ a : n, a < b → M j a = 0)
    (hv : ∀ a : n, b < a → v a = 0) (hb : v b = 1) : (M *ᵥ v) j = M j b := by
  rw [mulVec_apply_eq_sum, Fintype.sum_eq_single b, hb, mul_one]
  intro a ha
  obtain h | h := ha.lt_or_gt <;> simp [hM, hv, h]

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- Suppose that for every index `a` the frame and its image under `γ` have a common vector that is
a combination of their vectors up to `a`, with coefficient `1` at `a` in both
(`PairOccursAt`). Then `γ` lies in the Bessel subgroup. -/
lemma mem_besselS_of_pairOccursAt {γ : S.G E}
    (h_pairs : ∀ a : Fin (𝔰.ϱ + 1), PairOccursAt γ 1 1 a) : γ ∈ besselS := by
  -- By induction on `b`, the vector `γ e_b` is `e_b` plus earlier frame vectors.
  have h_col (j : 𝔰.BesselIndex) (b : Fin (𝔰.ϱ + 1)) (hb : b.val ≤ BesselIndex.level j) :
      frameImage (γ : GL 𝔰.BesselIndex E).val j b = frameImage 1 j b := by
    induction b using WellFoundedLT.induction with | ind b ih
    obtain ⟨x, y, hxy, hx, hy, h_zero⟩ := h_pairs b
    -- In row `j` of the relation at index `b` only the two terms at `b` remain.
    have h_one (a : Fin (𝔰.ϱ + 1)) (ha : a < b) :
        frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) j a = 0 :=
      one_apply_ne fun hj : j = _ ↦ ha.not_ge (by rwa [hj, level_besselFrame] at hb)
    have h_γ (a : Fin (𝔰.ϱ + 1)) (ha : a < b) : frameImage (γ : GL _ E).val j a = 0 := by
      rw [ih a ha (le_trans ha.le hb), h_one a ha]
    rw [← mulVec_apply_eq_of_eq_zero_of_lt h_γ (fun a ha ↦ (h_zero a ha).2) hy,
      ← mulVec_apply_eq_of_eq_zero_of_lt h_one (fun a ha ↦ (h_zero a ha).1) hx, hxy]
  exact Filling.mem_besselS_iff_frameImage.2 h_col

/-- If the first frame vector satisfies `ζ e₁ = γ e₁` in the form of `PairOccursAt` at the
index `0`, then `ζ` is the diagonal entry of `γ` at `e₁`. -/
lemma PairOccursAt.apply_besselFrame_zero {γ : S.G E} {ζ : E}
    (h_pair : PairOccursAt γ ζ 1 0) :
    (γ : GL 𝔰.BesselIndex E).val (𝔰.besselFrame 0) (𝔰.besselFrame 0) = ζ := by
  obtain ⟨x, y, hxy, hx, hy, h_zero⟩ := h_pair
  simpa [mulVec_eq_sum, Fin.sum_univ_succ, hx, hy, h_zero, Matrix.one_apply] using
    congrFun hxy.symm (𝔰.besselFrame 0)

/-- Let `ζ ζ̄ = 1`. If the frame and its image under `γ` have common vectors with leading
coefficients `ζ` and `1` at every index, then `ζ⁻¹ γ` lies in the Bessel subgroup. -/
lemma scalarIsometry_inv_mul_mem_besselS {γ : S.G E} {ζ : E} (hζ : ζ * star ζ = 1)
    (h_pairs : ∀ a : Fin (𝔰.ϱ + 1), PairOccursAt γ ζ 1 a) :
    (scalarIsometry (S.ratMiddle E).splitGram ζ hζ)⁻¹ * γ ∈ (S.ratMiddle E).besselS := by
  refine mem_besselS_of_pairOccursAt fun a ↦ ?_
  obtain ⟨x, y, hxy, hx, hy, h_zero⟩ := h_pairs a
  refine ⟨star ζ • x, y, ?_, by simp [hx, mul_comm, hζ], hy, fun b hb ↦ by simp [h_zero b hb]⟩
  have h_smul : frameImage (star ζ • (γ : GL 𝔰.BesselIndex E).val) =
      star ζ • frameImage (γ : GL 𝔰.BesselIndex E).val := rfl
  rw [mulVec_smul, hxy, val_scalarIsometry_inv_mul, h_smul, smul_mulVec]

namespace Filling

/-! ### Terms of cell rank `0` and scalar cosets -/

/-- For `γ` in the Bessel subgroup and classes `c`, `c'` with representatives `h_c`, `h_c'`, the
finite adelic element `h_c⁻¹ γ h_c'` lies in the Bessel subgroup. -/
lemma translateByClassReps_mem_besselS {γ : S.G E} (hγ : γ ∈ besselS) (c c' : S.Classes) :
    S.translateByClassReps c c' γ ∈ besselS := by
  obtain ⟨u, hu, η, rfl⟩ := exists_besselU_mul_toBesselH hγ S.isUnit_natCast_N
  have h_rep (k : Gf E 𝔰.κ) : S.inclHFin k ∈ besselS :=
    mem_partialUnitriangularGroup_of_mem_floorGroup (inclHFin_mem_besselH k)
  -- The representatives `h_c`, `h_c'` are values of `inclHFin`.
  refine mul_mem (mul_mem (inv_mem (h_rep _)) ?_) (h_rep _)
  rw [map_mul, ratToFin_toBesselH]
  exact mul_mem (mem_partialUnitriangularGroup_of_mem_besselU (ratToFin_mem_besselU_iff.2 hu))
    (h_rep _)

/-- If `h_c⁻¹ γ h_c' = translateByClassReps c c' γ` is an element `k` of the stabilizer of the
lattice, then the diagonal entry of `γ` at the first frame vector `e₁` is integral, being the same
entry of `k`. -/
lemma apply_besselFrame_zero_mem_Ô {γ : S.G E} {c c' : S.Classes} {k : S.latticeStabilizer}
    (hk : (k : S.GFin) = S.translateByClassReps c c' γ) :
    ((γ : GL 𝔰.BesselIndex E).val (𝔰.besselFrame 0) (𝔰.besselFrame 0) : 𝔸f E) ∈ Ô E := by
  have h_first : 𝔰.besselFrame 0 = .inl ⟨0, pos_of_gt S.ten_pow_five_le_varrho⟩ :=
    besselFrame_castSucc ⟨0, _⟩
  have h_frame : frameImage ((k : S.GFin) : GL 𝔰.BesselIndex (𝔸f E)).val =
      S.classCoord c * finAdeleMatrix (frameImage (γ : GL 𝔰.BesselIndex E).val) := by
    rw [hk, frameImage_translateByClassReps]
  have h_entry : (k : S.GFin).val (𝔰.besselFrame 0) (𝔰.besselFrame 0) =
      ((γ : GL 𝔰.BesselIndex E).val (𝔰.besselFrame 0) (𝔰.besselFrame 0) : 𝔸f E) := by
    simpa [classCoord_eq_fromBlocks, Matrix.mul_apply, Matrix.one_apply, h_first]
      using congrFun₂ h_frame (𝔰.besselFrame 0) 0
  rw [← h_entry]
  exact k.property.isIntMatrix _ _

/-- If the matrix of an element `z` of the stabilizer of the lattice is the scalar `ζ`, an integral
adele, then its reduction at a chosen place `w` is the residue of `ζ` at `w`. -/
lemma val_reduction_of_eq_smul_one {z : S.latticeStabilizer} {ζ : Ô E}
    (hz : ((z : S.GFin) : GL 𝔰.BesselIndex (𝔸f E)).val = (ζ : 𝔸f E) • 1)
    (i : Fin 2) (w : S.chosenPlaces i) :
    (S.reduction z i w).val = New.reduceAt (w : FinPlace E) ζ • 1 := by
  ext a b
  change New.reduceAt (w : FinPlace E) ⟨((z : S.GFin) : GL 𝔰.BesselIndex (𝔸f E)).val a b, _⟩ = _
  by_cases hab : a = b <;> simp [hz, hab, ← ZeroMemClass.zero_def]

/-- The classes `c`, `c'` are double cosets of the unitary group of the middle space `X₀`, with
representatives `h_c`, `h_c'`; a rational `γ` lies over the block `(c, s, c')` (`termsOver`) if
`h_c⁻¹ γ h_c'` is integral with reduction `s`. Let such a `γ` have norm-one pairs occurring from
level `0`: for one `ζ` with `ζ ζ̄ = 1`, the frame and its image under `γ` have common vectors with
leading coefficients `ζ`, `1` at every index. Then there is an integral `ζ` with `ζ ζ̄ = 1` such
that `γ` lies in `ζ` times the Bessel subgroup and `s` in `ζ` times the reduction of the Bessel
subgroup (`InScalarCoset`). -/
lemma exists_scalar_mul_besselS {γ : S.G E} {c c' : S.Classes} {s : S.ResidueGL}
    (hγ : γ ∈ S.termsOver c s c') (h_pair : NormOnePairOccursFrom 0 γ) :
    ∃ (ζ : E) (hζ : ζ * star ζ = 1) (h_int : (ζ : 𝔸f E) ∈ Ô E),
      (∃ γ₀ ∈ besselS, γ = scalarIsometry (S.ratMiddle E).splitGram ζ hζ * γ₀) ∧
        S.InScalarCoset ⟨ζ, h_int⟩ s := by
  obtain ⟨k, rfl, hk⟩ :
    ∃ k : S.latticeStabilizer, S.reduction k = s ∧ (k : S.GFin) = S.translateByClassReps c c' γ :=
      hγ
  obtain ⟨ζ, hζ, h_flag⟩ : ∃ ζ : E, ζ * star ζ = 1 ∧
    ∀ a : Fin (𝔰.ϱ + 1), 0 ≤ a.val → PairOccursAt γ ζ 1 a := h_pair
  -- `ζ` is the coefficient of `γ e₁ = ζ e₁`, an entry of the integral matrix `k`.
  have h_int : (ζ : 𝔸f E) ∈ Ô E := by
    simpa only [(h_flag 0 bot_le).apply_besselFrame_zero] using apply_besselFrame_zero_mem_Ô hk
  let γ₀ : S.G E := (scalarIsometry (S.ratMiddle E).splitGram ζ hζ)⁻¹ * γ
  have hγ₀ : γ₀ ∈ besselS := scalarIsometry_inv_mul_mem_besselS hζ fun a ↦ h_flag a bot_le
  -- The scalar `ζ` as an element `z` of the stabilizer of the lattice; `k = z k₀`.
  have hζ_fin : (ζ : 𝔸f E) * star (ζ : 𝔸f E) = 1 := by
    simpa using congrArg (algebraMap E (𝔸f E)) hζ
  let z : S.latticeStabilizer := ⟨scalarIsometry _ (ζ : 𝔸f E) hζ_fin,
    mem_intGL.2 ⟨IsIntMatrix.smul h_int .one, IsIntMatrix.smul (star_mem_Ô h_int) .one⟩⟩
  let k₀ : S.latticeStabilizer := z⁻¹ * k
  have hk₀ : (k₀ : S.GFin) = S.translateByClassReps c c' γ₀ := by
    ext : 2
    have hk₀_val : ((k₀ : S.GFin) : GL 𝔰.BesselIndex (𝔸f E)).val =
        star (ζ : 𝔸f E) • ((k : S.GFin) : GL 𝔰.BesselIndex (𝔸f E)).val :=
      val_scalarIsometry_inv_mul _ hζ_fin (k : S.GFin)
    have hγ₀_val : (γ₀ : GL 𝔰.BesselIndex E).val = star ζ • (γ : GL 𝔰.BesselIndex E).val :=
      val_scalarIsometry_inv_mul _ hζ γ
    rw [hk₀_val, hk, coe_translateByClassReps, coe_translateByClassReps]
    simp [hγ₀_val, Matrix.map_smul' _ _ _ (map_mul (algebraMap E (𝔸f E)))]
  have hk₀_mem : (k₀ : S.GFin) ∈ besselS := by
    simpa [hk₀] using translateByClassReps_mem_besselS hγ₀ c c'
  refine ⟨ζ, hζ, h_int, ⟨γ₀, hγ₀, (mul_inv_cancel_left _ γ).symm⟩, S.reduction k₀,
    ⟨k₀, hk₀_mem, rfl⟩, fun i w ↦ ?_⟩
  calc (S.reduction k i w).val = (S.reduction z i w).val * (S.reduction k₀ i w).val := by
        rw [← Units.val_mul, ← Pi.mul_apply, ← Pi.mul_apply, ← map_mul, mul_inv_cancel_left]
    _ = New.reduceAt (w : FinPlace E) ⟨ζ, h_int⟩ • (S.reduction k₀ i w).val := by
      rw [val_reduction_of_eq_smul_one (z := z) (ζ := ⟨ζ, h_int⟩) rfl, smul_one_mul]

/-- An integral element of the Bessel subgroup fixes the first frame vector `e₁`. -/
lemma apply_besselFrame_zero_of_mem_besselS {k : S.latticeStabilizer} (hk : (k : S.GFin) ∈ besselS)
    (j : 𝔰.BesselIndex) : (k : S.GFin).val j (𝔰.besselFrame 0) =
      (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)) j (𝔰.besselFrame 0) :=
  mem_besselS_iff_frameImage.1 hk j 0 bot_le

/-- An element `t` of the reduction of the Bessel subgroup fixes the first frame vector modulo
every chosen place `w`: its column there is that of the identity matrix. -/
lemma apply_besselFrame_zero_of_mem_reducedImage {t : S.ResidueGL} (ht : t ∈ S.reducedImage besselS)
    (i : Fin 2) (w : S.chosenPlaces i) (j : 𝔰.BesselIndex) :
    (t i w).val j (𝔰.besselFrame 0) =
      (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField (w : FinPlace E))) j
        (𝔰.besselFrame 0) := by
  obtain ⟨k, hk, rfl⟩ := ht
  simpa using reduction_apply_congr 1 i w (apply_besselFrame_zero_of_mem_besselS hk j)

/-- Let `s` coincide, at the chosen places above `p_i`, with an element `t` of the reduction of the
Bessel subgroup. Then modulo each such place `w`, and modulo its conjugate (`isConj = true`), the
span of the frame and its image under `s` share a nonzero vector (`MeetsAt`), namely the first
frame vector. -/
lemma meetsAt_of_eq_of_mem_reducedImage {s t : S.ResidueGL} (ht : t ∈ S.reducedImage besselS)
    {i : Fin 2} (hs : s i = t i) (w : S.chosenPlaces i) (isConj : Bool) :
    S.MeetsAt s (⟨i, w⟩, isConj) := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : S.latticeStabilizer, (k : S.GFin) ∈ besselS ∧ S.reduction k = t := ht
  have h_action : S.actionAt s (⟨i, w⟩, isConj) = S.actionAt (S.reduction k) (⟨i, w⟩, isConj) := by
    simp only [actionAt, hs]
  refine ⟨Pi.single 0 1, Pi.single 0 1, by simp, funext fun j ↦ ?_⟩
  have h_col : (k : S.GFin).val j (𝔰.besselFrame 0) = if j = 𝔰.besselFrame 0 then 1 else 0 := by
    rw [apply_besselFrame_zero_of_mem_besselS hk j, Matrix.one_apply]
  rw [h_action, actionAt_reduction, mulVec_single_one, mulVec_single_one]
  obtain rfl | hj := eq_or_ne j (𝔰.besselFrame 0)
  · simp [h_col, ← Submonoid.one_def, Matrix.one_apply]
  · simp [hj, h_col, ← ZeroMemClass.zero_def]

/-- An element `s` of `ζ` times the reduction of the Bessel subgroup is not open (`IsOpenElement`):
at every chosen place the leading minor of size `1` of the products of the frame with its image
under `s` vanishes. -/
lemma InScalarCoset.not_isOpenElement {ζ : Ô E} {s : S.ResidueGL} (hs : S.InScalarCoset ζ s) :
    ¬S.IsOpenElement s := by
  rintro ⟨w, hw⟩
  obtain ⟨t, ht, h_eq⟩ : ∃ t ∈ S.reducedImage besselS, ∀ (i : Fin 2) (v : S.chosenPlaces i),
    (s i v).val = New.reduceAt (v : FinPlace E) ζ • (t i v).val := hs
  have hϱ : 0 < 𝔰.ϱ := pos_of_gt S.ten_pow_five_le_varrho
  have h_col (j : 𝔰.BesselIndex) (hj : j ≠ 𝔰.besselFrame 0) :
      (s 0 w).val j (𝔰.besselFrame 0) = 0 := by
    simp [h_eq, apply_besselFrame_zero_of_mem_reducedImage ht, hj]
  exact hw ⟨1, Nat.succ_lt_succ hϱ⟩ (leadingMinor_frameGram_eq_zero _ hϱ h_col one_pos)

lemma inScalarCoset_one {s : S.ResidueGL} (hs : s ∈ S.reducedImage besselS) : S.InScalarCoset 1 s :=
  ⟨s, hs, by simp⟩

/-- If `s` is not in the reduction of the Bessel subgroup, the terms in the Bessel subgroup
contribute `0` to every block `(c, s, c')`, as none of them lies over it. -/
lemma amplitudeSum_besselS_eq_zero {side : FullOrCut} {s : S.ResidueGL}
    (hs : s ∉ S.reducedImage besselS)
    (c c' : S.Classes) : S.amplitudeSum side (S.ratMiddle E).besselS c s c' = 0 := by
  have h_empty : IsEmpty ↥(((S.ratMiddle E).besselS : Set (S.G E)) ∩ S.termsOver c s c') := by
    refine ⟨?_⟩
    rintro ⟨γ, hγ, k, rfl, hk⟩
    have hk_mem : (k : S.GFin) ∈ besselS := by
      simpa [hk] using translateByClassReps_mem_besselS hγ c c'
    exact hs ⟨k, hk_mem, rfl⟩
  rw [amplitudeSum, tsum_empty]

/-- The complement of the Bessel subgroup is stable under multiplication by the unipotent group
`besselU` on both sides. -/
lemma isStable_compl_besselS [HasPrimitiveRoot5040 E] :
    S.IsStable ((S.ratMiddle E).besselS : Set (S.G E))ᶜ :=
  fun u hu u' hu' γ ↦ (S.isStable_besselS u hu u' hu' γ).not

/-- Let `E` contain a primitive `5040`-th root of unity and let the filling `S` be admissible
(`IsAdmissible`). An integral `ζ ∈ E` with `ζ ζ̄ = 1` that is `1` modulo every place of
`chosenPlaces i`, the finite places of norm `p_i = levelPrime i` chosen in `S`, is `1`. -/
lemma eq_one_of_reduceAt_scalar_eq_one [HasPrimitiveRoot5040 E] [S.IsAdmissible] {ζ : E}
    (hζ : ζ * star ζ = 1) (h_int : (ζ : 𝔸f E) ∈ Ô E) (i : Fin 2)
    (h_residue : ∀ w : S.chosenPlaces i, New.reduceAt (w : FinPlace E) ⟨ζ, h_int⟩ = 1) : ζ = 1 := by
  -- View `ζ` as an isometry `z` of the standard lattice of rank one and apply freeness to it.
  let z : U (stdSpace E Unit).J := scalarIsometry (stdSpace E Unit).J ζ hζ
  let x : Gf E Unit := 1⁻¹ * stdEmbFin z * 1
  have h_mem : x ∈ stdLevel E Unit := mem_stdLevel.2 fun _ _ ↦ by
    simpa [x, z, scalarIsometry] using h_int
  have h_red (w : S.chosenPlaces i) : stdLevel.reduceAt (w : FinPlace E) ⟨x, h_mem⟩ = 1 := by
    ext
    simpa [stdLevel.reduceAt, x, z, scalarIsometry] using h_residue w
  have hz : z = 1 := S.eq_one_of_reduceAt_eq_one (by simp; linarith [S.thousand_mul_le_k]) i h_mem
    h_red
  simpa [z, scalarIsometry] using congrArg (fun g : U (stdSpace E Unit).J ↦ g.val () ()) hz

/-- The product `k f` of the rank `k` of `X₀` and the number `f` of infinite places of `E` is at
least `40`. -/
lemma forty_le_k_mul_numInfPlaces (S : Filling E 𝔰) : 40 ≤ 𝔰.k * Core.numInfPlaces E :=
  le_mul_of_le_of_one_le (by linarith [S.thousand_mul_le_k]) NeZero.one_le

/-- The set `Ω` is disjoint from the cosets `ζ R̄₀` of the reduction `R̄₀` of the Bessel subgroup,
for all integral `ζ ≠ 1` in `E` with `ζ ζ̄ = 1`. -/
def AvoidsScalarCosets (S : Filling E 𝔰) (Ω : Set S.ResidueGL) : Prop :=
  ∀ (ζ : E) (h_int : (ζ : 𝔸f E) ∈ Ô E), ζ * star ζ = 1 → ζ ≠ 1 →
    ∀ s ∈ Ω, ¬S.InScalarCoset ⟨ζ, h_int⟩ s

/-- Let `Ω` avoid the cosets of the reduction of the Bessel subgroup by the roots of unity `ζ ≠ 1`.
Then no `γ` off the Bessel subgroup that lies over a block `(c, s, c')` with `s ∈ Ω` has a norm-one
pair occurring from level `0`: such a `γ` is `ζ` times an element of the Bessel subgroup, and
`ζ = 1`. -/
lemma AvoidsScalarCosets.not_normOnePairOccursFrom_zero {Ω : Set S.ResidueGL}
    (hΩ : S.AvoidsScalarCosets Ω)
    (γ : S.G E) (h_off : γ ∈ ((S.ratMiddle E).besselS : Set (S.G E))ᶜ) (c c' : S.Classes)
    (s : S.ResidueGL) (hs : s ∈ Ω) (hγ : γ ∈ S.termsOver c s c') : ¬NormOnePairOccursFrom 0 γ := by
  intro h_pair
  obtain ⟨ζ, hζ, h_int, ⟨γ₀, hγ₀, rfl⟩, h_coset⟩ := exists_scalar_mul_besselS hγ h_pair
  obtain rfl : ζ = 1 := by_contra fun h_ne ↦ hΩ ζ h_int hζ h_ne s hs h_coset
  exact h_off (by simpa [scalarIsometry_one] using hγ₀)

/-- An element `γ` of the Bessel subgroup has a norm-one pair occurring from level `0`: at every
index, the frame and its image under `γ` have a common vector with both leading coefficients `1`. -/
lemma normOnePairOccursFrom_zero_of_mem_besselS {γ : S.G E} (hγ : γ ∈ besselS) :
    NormOnePairOccursFrom 0 γ := by
  refine ⟨1, by simp, fun a _ ↦ ?_⟩
  -- The vector `γ e_a` is `e_a` plus earlier frame vectors.
  let F : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) E := frameImage (γ : GL 𝔰.BesselIndex E).val
  have h_col (i : 𝔰.BesselIndex) (hi : a.val ≤ BesselIndex.level i) : F i a = frameImage 1 i a :=
    mem_besselS_iff_frameImage.1 hγ i a hi
  let x (b : Fin (𝔰.ϱ + 1)) : E := F (𝔰.besselFrame b) a
  have hx (b : Fin (𝔰.ϱ + 1)) (hb : a ≤ b) : x b = if b = a then 1 else 0 := by
    simpa [x, Matrix.one_apply, besselFrame_injective.eq_iff] using
      h_col (𝔰.besselFrame b) (by rwa [level_besselFrame])
  -- It has no part in `X₀` or along the dual vectors.
  have h_off (i : 𝔰.BesselIndex) (hi : 𝔰.ϱ ≤ BesselIndex.level i) (h_ne : i ≠ 𝔰.z) :
      F i a = 0 := by
    refine (h_col i (a.is_le.trans hi)).trans (one_apply_ne fun h : i = 𝔰.besselFrame a ↦ ?_)
    rw [h, level_besselFrame] at hi
    exact h_ne (by rw [h, Fin.last_le_iff.1 hi, besselFrame_top])
  have h_common : frameImage 1 *ᵥ x = F *ᵥ Pi.single a 1 := by
    rw [frameImage_one_mulVec, mulVec_single_one]
    -- The rows at `e₁, …, e_ϱ`, in `X₀`, at the last frame vector and at the dual vectors.
    ext (b | (j | j) | b)
    · simp [x, Fin.init]
    · exact (h_off (.inr (.inl (.inl j))) le_rfl (by simp)).symm
    · simp [x]
    · exact (h_off (.inr (.inr b)) (show 𝔰.ϱ ≤ 2 * 𝔰.ϱ - b.val by lia) (by simp)).symm
  exact ⟨x, Pi.single a 1, h_common, by simp [hx], by simp, fun b hb ↦ by simp [hx b hb.le, hb.ne']⟩

/-! ### The blocks of the Bessel subgroup -/

/-- Let `u` lie in the unipotent group `besselU`. At each infinite place `v`, let the image
`ratToInf η v` of `η` be `embedH (k v)`: the unitary matrix `k v` in `U(κ)` acts on `X₀` and the
other basis vectors are fixed. Then, for either `side` (full or cut), left translation by the image
of `u η` multiplies the values of `besselFn` by the tensor product (`kroneckerPi`) of the matrices
`rep (k v)` of the local Bessel systems `besselSystem v`, divided by `unipotentChar` of the finite
adelic image `ratToFin u`. -/
lemma besselFn_mul_of_eq_embedH {side : FullOrCut} {u η : S.G E} (hu : u ∈ besselU)
    {k : NumberField.InfinitePlace E → U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)}
    (hk : ∀ v : NumberField.InfinitePlace E, S.ratToInf η v = RealPlace.embedH (k v))
    (y : NumberField.InfinitePlace E → 𝔰.G₁) :
    S.besselFn side (S.ratToInf (u * η) * y) = ((S.unipotentChar (S.ratToFin u))⁻¹ •
      kroneckerPi fun v : NumberField.InfinitePlace E ↦ ((S.besselSystem v).rep (k v)).val) *ᵥ
        S.besselFn side y := by
  rw [map_mul, mul_assoc, besselFn_ratToInf_mul hu, smul_mulVec]
  have h_map (v : NumberField.InfinitePlace E) (h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (z : 𝔰.G₁) :
      (S.besselSystem v).besselFn side (RealPlace.embedH h * z) =
        toEuclideanCLM (𝕜 := ℂ) ((S.besselSystem v).rep h).1 ((S.besselSystem v).besselFn side z) :=
    ((S.besselSystem v).isCutPair.isBesselFunction side).map_unitary_mul h z
  ext
  simp [besselFn, hk, h_map, kroneckerPi, mulVec, dotProduct, Fintype.prod_sum, prod_mul_distrib]

/-- For `side` either the full Bessel function or its cut, an element `γ` of the Bessel subgroup
`besselS` acts on the values of `besselFn side` by a unitary matrix. That is, there is a unitary `M`
indexed by `BesselCoord` with `besselFn side (ratToInf γ * y) = M *ᵥ besselFn side y` for all
`y`. -/
lemma exists_unitary_besselFn_mul {side : FullOrCut} {γ : S.G E} (hγ : γ ∈ besselS) :
    ∃ M ∈ unitaryGroup S.BesselCoord ℂ, ∀ y : NumberField.InfinitePlace E → 𝔰.G₁,
      S.besselFn side (S.ratToInf γ * y) = M *ᵥ S.besselFn side y := by
  obtain ⟨u, hu, η, hη, rfl⟩ := mem_besselS.1 hγ
  have h_comp (v : NumberField.InfinitePlace E) :
      ∃ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), S.ratToInf η v = RealPlace.embedH k :=
    exists_eq_toBesselH (hη.ratToInf_mem_agreeWithOneOn v) isUnit_one
  choose k hk using h_comp
  let M : Matrix S.BesselCoord S.BesselCoord ℂ := (S.unipotentChar (S.ratToFin u))⁻¹ •
    kroneckerPi fun v : NumberField.InfinitePlace E ↦ ((S.besselSystem v).rep (k v)).1
  refine ⟨M, ?_, besselFn_mul_of_eq_embedH hu hk⟩
  -- A scalar of modulus one times a tensor product of unitary matrices is unitary.
  have h_star : star (kroneckerPi fun v ↦ ((S.besselSystem v).rep (k v)).1) =
      kroneckerPi fun v ↦ star ((S.besselSystem v).rep (k v)).1 := by
    ext
    simp [kroneckerPi]
  have h_norm : ‖S.unipotentChar (S.ratToFin u)‖ = 1 := norm_selfDualChar
  rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, h_star, ← kroneckerPi_mul,
    Complex.star_def, mul_conj', norm_inv, h_norm]
  simp [kroneckerPi_one]

open scoped Classical in
/-- Let `E` contain a primitive `5040`-th root of unity and let the filling `S` be admissible
(`IsAdmissible`). The classes `c` index the double cosets of the unitary group of `X₀`, with
representatives `h_c`, and `termsOver c s c'` is the set of rational `γ` with `h_c⁻¹ γ h_c'`
integral of reduction `s`: these lie over the block `(c, s, c')`. Let `γ` in the Bessel subgroup
`besselS` lie over it and act on the values of the full Bessel function by the matrix `M`, whose
indices `BesselCoord` are the coordinates of those values. Then the sum of amplitudes
(`amplitudeSum`, for the full function) of the terms in the Bessel subgroup is
`unipotentCovolume • M` over this block and `0` over the blocks `(c, s, d)` with `d ≠ c'`; here
`unipotentCovolume` is the positive constant that stands for the covolume of the unipotent lattice
at a class. -/
lemma amplitudeSum_besselS_apply [HasPrimitiveRoot5040 E] [S.IsAdmissible] {γ : S.G E}
    {c c' : S.Classes} {s : S.ResidueGL} (hγ : γ ∈ besselS) (hγ_over : γ ∈ S.termsOver c s c')
    {M : Matrix S.BesselCoord S.BesselCoord ℂ}
    (hM : ∀ y : NumberField.InfinitePlace E → 𝔰.G₁,
      S.besselFn .full (S.ratToInf γ * y) = M *ᵥ S.besselFn .full y)
    (d : S.Classes) (i j : S.BesselCoord) :
    S.amplitudeSum .full (S.ratMiddle E).besselS c s d (i, j) =
      if c' = d then S.unipotentCovolume * M i j else 0 := by
  -- Translation by `γ` moves the block `(c', 1, d)` to `(c, s, d)` and acts by `M ⊗ 1`.
  let L := toEuclideanCLM (n := S.BesselCoord × S.BesselCoord) (𝕜 := ℂ) (kronecker M 1)
  have hL (x : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord)) (a b : S.BesselCoord) :
      L x (a, b) = ∑ k : S.BesselCoord, M a k * x (k, b) := by
    simp [L, mulVec, dotProduct, Matrix.one_apply, sum_prod_type]
  have h_kernel (δ : S.G E) (y : NumberField.InfinitePlace E → 𝔰.G₁) :
      S.besselKernel .full (γ * δ * 1⁻¹) (S.ratToInf γ * y) = L (S.besselKernel .full δ y) := by
    ext ⟨a, b⟩
    simp [hL, besselKernel, mul_assoc, hM, mulVec, dotProduct, sum_mul]
  have h_move : S.amplitudeSum .full (S.ratMiddle E).besselS c s d =
      L (S.amplitudeSum .full (S.ratMiddle E).besselS c' 1 d) := by
    simpa using amplitudeSum_mul_mul_inv isStable_besselS hγ hγ_over (one_mem _)
      (S.classUnipotent d).one_mem.2 (by simp [hγ, mul_mem_cancel_left]) L h_kernel 1
  rw [h_move, hL]
  split_ifs with h <;> simp [h, amplitudeSum_besselS_one_eq_ite, apply_ite, mul_comm]

/-- Let `E` contain a primitive `5040`-th root of unity and let the filling `S` be admissible
(`IsAdmissible`). For classes `c`, `d` and `s` in `ResidueGL`, a term lies over the block
`(c, s, d)` (`termsOver`) if `h_c⁻¹ γ h_d` is integral with reduction `s`. The sum of amplitudes
(`amplitudeSum`, for the full Bessel function) of the terms in the Bessel subgroup `besselS` over
`(d, s⁻¹, c)` is the adjoint of that over `(c, s, d)`, as a matrix indexed by the coordinates of the
Bessel function. -/
lemma amplitudeSum_besselS_inv [HasPrimitiveRoot5040 E] [S.IsAdmissible] (c d : S.Classes)
    (s : S.ResidueGL) (i j : S.BesselCoord) :
    S.amplitudeSum .full (S.ratMiddle E).besselS d s⁻¹ c (j, i) =
      star (S.amplitudeSum .full (S.ratMiddle E).besselS c s d (i, j)) := by
  by_cases h : ∃ γ ∈ (S.ratMiddle E).besselS, γ ∈ S.termsOver c s d
  · -- If `γ` acts by the unitary matrix `M`, then `γ⁻¹` acts by its adjoint.
    obtain ⟨γ, hγ, hγ_over⟩ := h
    obtain ⟨M, hM_unitary, hM⟩ := exists_unitary_besselFn_mul (side := .full) hγ
    have hM_inv (y : NumberField.InfinitePlace E → 𝔰.G₁) :
        S.besselFn .full (S.ratToInf γ⁻¹ * y) = star M *ᵥ S.besselFn .full y := by
      rw [← mul_inv_cancel_left (S.ratToInf γ) y, hM]
      simp [mem_unitaryGroup_iff'.1 hM_unitary]
    simp [amplitudeSum_besselS_apply hγ hγ_over hM,
      amplitudeSum_besselS_apply (inv_mem hγ) (termsOver.inv hγ_over) hM_inv]
  · have h_empty : IsEmpty ↥(((S.ratMiddle E).besselS : Set (S.G E)) ∩ S.termsOver c s d) :=
      ⟨fun γ ↦ h ⟨γ, γ.2⟩⟩
    have h_empty_inv : IsEmpty ↥(((S.ratMiddle E).besselS : Set (S.G E)) ∩ S.termsOver d s⁻¹ c) :=
      ⟨fun ⟨γ, hγ, hγ_over⟩ ↦ h ⟨γ⁻¹, inv_mem hγ, by simpa using termsOver.inv hγ_over⟩⟩
    simp [amplitudeSum, tsum_empty]

/-- Let `E` contain a primitive `5040`-th root of unity and let the filling `S` be admissible
(`IsAdmissible`). Let `δ` in the Bessel subgroup lie over `(d, t, d')` and act on the values of the
full Bessel function by `N`, and let `T` be a set of terms that is stable with `T δ = T`. Then the
sum of amplitudes of `T`, for the full function, over `(c, s t⁻¹, d)` is `A Nᴴ`, where `A` is that
over `(c, s, d')`. -/
lemma amplitudeSum_mul_inv_apply [HasPrimitiveRoot5040 E] [S.IsAdmissible] {T : Set (S.G E)}
    (hT : S.IsStable T) {δ : S.G E} {d d' : S.Classes} {t : S.ResidueGL} (hδ : δ ∈ besselS)
    (hδ_over : δ ∈ S.termsOver d t d') (hT_mul_inv : ∀ γ : S.G E, γ ∈ T ↔ γ * δ⁻¹ ∈ T)
    {N : Matrix S.BesselCoord S.BesselCoord ℂ}
    (hN : ∀ y : NumberField.InfinitePlace E → 𝔰.G₁,
      S.besselFn .full (S.ratToInf δ * y) = N *ᵥ S.besselFn .full y)
    (c : S.Classes) (s : S.ResidueGL) (i j : S.BesselCoord) :
    S.amplitudeSum .full T c (s * t⁻¹) d (i, j) =
      ∑ k : S.BesselCoord, star (N j k) * S.amplitudeSum .full T c s d' (i, k) := by
  -- Translation by `δ⁻¹` on the right acts on the kernel by `1 ⊗ conj N`.
  let L := toEuclideanCLM (n := S.BesselCoord × S.BesselCoord) (𝕜 := ℂ) (kronecker 1 (N.map star))
  have hL (x : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord)) (a b : S.BesselCoord) :
      L x (a, b) = ∑ k : S.BesselCoord, star (N b k) * x (a, k) := by
    simp [L, mulVec, dotProduct, Matrix.one_apply, sum_prod_type]
  have h_kernel (γ : S.G E) (y : NumberField.InfinitePlace E → 𝔰.G₁) :
      S.besselKernel .full (1 * γ * δ⁻¹) (S.ratToInf 1 * y) = L (S.besselKernel .full γ y) := by
    ext ⟨a, b⟩
    simp [hL, besselKernel, mul_assoc, hN, mulVec, dotProduct, mul_sum, mul_left_comm]
  have h_move : S.amplitudeSum .full T c (s * t⁻¹) d = L (S.amplitudeSum .full T c s d') := by
    simpa using amplitudeSum_mul_mul_inv hT (one_mem _) (S.classUnipotent c).one_mem.2 hδ hδ_over
      (by simpa using hT_mul_inv) L h_kernel s
  rw [h_move, hL]

/-! ### The expansion of the squares and the second moment near `R̄₀` -/

/-- Let `E` contain a primitive `5040`-th root of unity and let the filling `S` be admissible
(`IsAdmissible`). Let `Ω` avoid the cosets `ζ R̄₀` of the roots of unity `ζ ≠ 1`, and let `s ∈ Ω`.
Then over each block at `s` the terms off the Bessel subgroup `besselS` have the same sum of
amplitudes as the terms of `Γ* = remainingTerms`. These are the `γ` with `termDisc γ ≠ 0`, and those
with agreeing characters that move the span of the isotropic frame vectors `e₁, …, e_ϱ`. -/
lemma AvoidsScalarCosets.amplitudeSum_compl_besselS_eq [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    {side : FullOrCut} {Ω : Set S.ResidueGL} (hΩ : S.AvoidsScalarCosets Ω) {s : S.ResidueGL}
    (hs : s ∈ Ω) (c c' : S.Classes) :
    S.amplitudeSum side (S.ratMiddle E).besselSᶜ c s c' =
      S.amplitudeSum side S.remainingTerms c s c' := by
  -- The terms off `R₀` and `Γ*` whose characters do not agree (`CharsAgree` fails) form a stable
  -- set with sum `0`. One whose characters agree has a norm-one pair occurring from level `0`, so
  -- lies over no block at `s`.
  set offBessel : Set (S.G E) := ((S.ratMiddle E).besselS : Set (S.G E))ᶜ
  set agreeing : Set (S.G E) := {γ | S.CharsAgree γ}
  have h_sub : offBessel ∩ S.remainingTerms = S.remainingTerms :=
    Set.inter_eq_right.2 fun γ hγ h_mem ↦
      (normOnePairOccursFrom_zero_of_mem_besselS h_mem).notMem_remainingTerms hγ
  have h_stable : S.IsStable (offBessel ∩ S.remainingTermsᶜ ∩ agreeingᶜ) := fun u hu u' hu' γ ↦ by
    simp only [Set.mem_inter_iff, Set.mem_compl_iff S.remainingTerms, Set.mem_compl_iff agreeing]
    rw [isStable_compl_besselS u hu u' hu' γ, isStable_remainingTerms u hu u' hu' γ]
    simp only [offBessel, agreeing, Set.mem_ofPred_eq,
      charsAgree_mul_mul_iff_of_mem_besselU (inv_mem hu) hu']
  have h_disagree : S.amplitudeSum side (offBessel ∩ S.remainingTermsᶜ ∩ agreeingᶜ) c s c' = 0 :=
    amplitudeSum_eq_zero_of_not_charsAgree h_stable (fun γ hγ ↦ hγ.2) c s c'
  have h_empty : IsEmpty ↥(offBessel ∩ S.remainingTermsᶜ ∩ agreeing ∩ S.termsOver c s c') :=
    ⟨fun ⟨γ, ⟨⟨h_off, h_out⟩, h_agree⟩, h_over⟩ ↦
      hΩ.not_normOnePairOccursFrom_zero γ h_off c c' s hs h_over
      (CharsAgree.normOnePairOccursFrom_zero h_agree h_out)⟩
  have h_agree : S.amplitudeSum side (offBessel ∩ S.remainingTermsᶜ ∩ agreeing) c s c' = 0 :=
    tsum_empty
  rw [amplitudeSum_eq_inter_compl_add_inter offBessel S.remainingTerms, h_sub,
    amplitudeSum_eq_inter_compl_add_inter (offBessel ∩ S.remainingTermsᶜ) agreeing]
  simp [h_disagree, h_agree]

/-- Let `E` contain a primitive `5040`-th root of unity, let the filling `S` be admissible
(`IsAdmissible`), and let `Ω` avoid the cosets of the reduction of the Bessel subgroup by the roots
of unity `ζ ≠ 1`. For each block over `Ω` and each link, sum the amplitudes for the cut Bessel
function of the terms with that link and nonzero `termDisc`; let the squared norms of these sums
(`linkSecondMoment`) add up to at most `C unipotentCovolume²`, with `C ≥ 0` and the positive
constant `unipotentCovolume` that stands for the covolume of the unipotent lattice at a class. Then
the second moment over `Ω` of the terms off the Bessel subgroup, for the full Bessel function, has
square root at most `C^(1/2) + b⁻¹⁵ 𝒟_id^(1/2)`, where `b = S.b` and `𝒟_id = identitySecondMoment`
is the order of the reduction of the Bessel subgroup times the number `sourceDim` of pairs of a
class and a coordinate. -/
theorem sqrt_secondMoment_compl_besselS_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    {Ω : Set S.ResidueGL} (hΩ : S.AvoidsScalarCosets Ω) {C : ℝ} (hC : 0 ≤ C)
    (h_links : linkSecondMoment {γ : S.G E | S.termDisc γ ≠ 0} Ω ≤ .ofReal
      (C * S.unipotentCovolume ^ 2)) :
    √(secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω) ≤
      √C + (S.b ^ 15)⁻¹ * √S.identitySecondMoment := by
  classical
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  set remaining : Set (S.G E) := S.remainingTerms
  -- Over `Ω` the blocks of `P_s - r_ψ(s)` are those of `Γ*`.
  have h_blocks : secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω =
      secondMoment (S.amplitudeSum .full remaining) Ω :=
    sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦ sum_congr rfl fun s hs ↦ by
      rw [hΩ.amplitudeSum_compl_besselS_eq (mem_filter.1 hs).2]
  have h_sqrt : √((S.b ^ 40)⁻¹ * S.identitySecondMoment) = (S.b ^ 20)⁻¹ *
    √S.identitySecondMoment := by
    rw [Real.sqrt_mul' _ h_id_nonneg, Real.sqrt_inv, pow_mul _ 20 2, Real.sqrt_sq (by positivity)]
  -- The pairs of terms with the same link give `C`, the other pairs at most `b^(-kf) 𝒟_id`.
  have h_pairs : secondMoment (S.amplitudeSum .cut remaining) Ω ≤ C + (S.b ^ 40)⁻¹ *
    S.identitySecondMoment := by
    grw [secondMoment_remainingTerms_le hC h_links,
      ← pow_le_pow_right₀ S.one_le_b S.forty_le_k_mul_numInfPlaces, div_eq_inv_mul]
  have h_small : 2 * (S.b ^ 5)⁻¹ ≤ 1 := by
    grw [← hb]
    norm_num
  calc _ ≤ √(secondMoment (S.amplitudeSum .full remaining - S.amplitudeSum .cut remaining) Ω) +
        √(secondMoment (S.amplitudeSum .cut remaining) Ω) := by
        grw [h_blocks, ← sqrt_secondMoment_add_le, sub_add_cancel]
    -- Passing to the cut function costs `b⁻²⁰ 𝒟_id^(1/2)`.
    _ ≤ (S.b ^ 20)⁻¹ * √S.identitySecondMoment + (√C + (S.b ^ 20)⁻¹ * √S.identitySecondMoment) := by
      grw [secondMoment_sub_cut_le, h_pairs, sqrt_add_le_sqrt_add_sqrt hC (by positivity), h_sqrt]
    _ = √C + 2 * (S.b ^ 5)⁻¹ * ((S.b ^ 15)⁻¹ * √S.identitySecondMoment) := by ring
    _ ≤ √C + (S.b ^ 15)⁻¹ * √S.identitySecondMoment := by grw [h_small, one_mul]

/-- Let `E` contain a primitive `5040`-th root of unity and let the filling `S` be admissible
(`IsAdmissible`). Let `s` coincide, at the chosen places above `p_i = levelPrime i`, with an element
`t` of `reducedImage besselS`, the reduction of the Bessel subgroup. Then the product of the norms
`p_i` of these places and their conjugates is at most `meetNorm s`, the product of the norms of the
places at which `s` meets, as `s` meets at each of them. -/
lemma prod_levelPrime_le_meetNorm_of_eq [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    {s t : S.ResidueGL} (ht : t ∈ S.reducedImage besselS) {i : Fin 2} (hs : s i = t i) :
    ∏ _ : S.chosenPlaces i × Bool, S.levelPrime i ≤ S.meetNorm s := by
  classical
  let φ (p : S.chosenPlaces i × Bool) : (Σ j, S.chosenPlaces j) × Bool := (⟨i, p.1⟩, p.2)
  have hφ : φ.Injective := fun p p' h ↦ by simpa [φ, Prod.ext_iff] using h
  have h_meet : ∀ p ∈ univ.image φ, S.MeetsAt s p :=
    forall_mem_image.2 fun p _ ↦ meetsAt_of_eq_of_mem_reducedImage ht hs p.1 p.2
  exact (prod_image hφ.injOn).symm.trans_le (prod_le_meetNorm h_meet)

/-- The set of the `s` that coincide with an element of `R̄₀`, the reduction of the Bessel subgroup,
at the chosen places above `p_i` avoids the cosets `ζ R̄₀` with `ζ ≠ 1`: such an `s` fixes the first
frame vector there, so `ζ` is `1` modulo these places. -/
lemma avoidsScalarCosets_setOf_exists_apply_eq [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (i : Fin 2) : S.AvoidsScalarCosets
      {s : S.ResidueGL | ∃ t ∈ S.reducedImage besselS, s i = t i} := by
  rintro ζ h_int hζ h_ne s ⟨t, ht, hs⟩ ⟨t', ht', h_coset⟩
  refine h_ne (S.eq_one_of_reduceAt_scalar_eq_one hζ h_int i fun w ↦ ?_)
  have h_entry : (s i w).1 (𝔰.besselFrame 0) (𝔰.besselFrame 0) =
      New.reduceAt w.1 ⟨ζ, h_int⟩ * (t' i w).1 (𝔰.besselFrame 0) (𝔰.besselFrame 0) := by
    rw [h_coset i w, Matrix.smul_apply, smul_eq_mul]
  rw [hs, apply_besselFrame_zero_of_mem_reducedImage ht,
    apply_besselFrame_zero_of_mem_reducedImage ht', one_apply_eq, mul_one] at h_entry
  exact h_entry.symm

/-- Each level prime `levelPrime i` is at most `b` times the other, so `M / b ≤ p_i ^ 2`, with
`p_i = levelPrime i`, for the level `M = p₀ p₁`. -/
lemma M_div_b_le_levelPrime_sq (i : Fin 2) : S.M / S.b ≤ (S.levelPrime i : ℝ) ^ 2 := by
  have hb : 0 < S.b := one_pos.trans_le S.one_le_b
  have h_le (j : Fin 2) : (S.levelPrime j : ℝ) ≤ S.levelPrime i * S.b := by
    grw [S.levelPrime_le j, ← S.le_levelPrime i, ← pow_succ]
  rw [div_le_iff₀ hb, M, Nat.cast_mul, sq, mul_assoc]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · grw [h_le 1]
  · grw [mul_comm, h_le 0]

/-- The second moment near the Bessel subgroup. Let `E` contain a primitive `5040`-th root of unity
and let the filling `S` be admissible (`IsAdmissible`). Let `Ω` be the set of `s` that coincide with
an element of `R̄₀` at the chosen places above `p_i`. Then the second moment over `Ω` of the terms
off the Bessel subgroup, that is `∑ ‖P_s - r_ψ(s)‖²`, is at most `b⁻¹² 𝒟_id`. Here `P_s` and
`r_ψ(s)` are the operators whose blocks at `s` are the conjugates of the amplitude sums of all terms
and of the terms in the Bessel subgroup, divided by `unipotentCovolume`, `R̄₀` is the reduction of
the Bessel subgroup, `p_i = levelPrime i`, `b` is the parameter `S.b` of the filling and
`𝒟_id = identitySecondMoment = #R̄₀ D_X`, with `D_X = sourceDim` the number of pairs of a class and
a coordinate. -/
theorem secondMoment_compl_besselS_le [HasPrimitiveRoot5040 E] [hS : S.IsAdmissible] (i : Fin 2) :
    secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ)
      {s : S.ResidueGL | ∃ t ∈ S.reducedImage besselS, s i = t i} ≤ (S.b ^ 12)⁻¹ *
        S.identitySecondMoment := by
  classical
  have hb : 1000 ≤ S.b := S.thousand_le_b
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_main_nonneg : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  set Ω : Set S.ResidueGL := {s | ∃ t ∈ S.reducedImage besselS, s i = t i}
  set meetBound : ℕ := ∏ _ : S.chosenPlaces i × Bool, S.levelPrime i with h_meetBound_def
  have h_meetBound_ne : meetBound ≠ 0 :=
    prod_ne_zero_iff.2 fun _ _ ↦ (S.levelPrime_prime_and_ne i).1.ne_zero
  -- Every `s ∈ Ω` meets at the `f` chosen places above `p_i` and at their conjugates.
  have h_meet : ∀ s ∈ Ω, meetBound ≤ S.meetNorm s := fun s ⟨t, ht, hs⟩ ↦
    prod_levelPrime_le_meetNorm_of_eq ht hs
  -- With `m = k f`, `meetBound ≥ (M / b)^f` and `𝒟_main ≤ (M / b⁶)^m 𝒟_id`, the sums over links
  -- give at most `(b³ / M)^m (M / b⁶)^m 𝒟_id = b^(-3m) 𝒟_id ≤ b⁻³⁰ 𝒟_id`.
  have h_links : (S.b ^ (2 * Core.numInfPlaces E) / meetBound) ^ 𝔰.k * S.mainSecondMoment ≤
      (S.b ^ 30)⁻¹ * S.identitySecondMoment := by
    have hM : (0 : ℝ) < S.M := Nat.cast_pos.2 (two_pos.trans_le two_le_M)
    have h_meetBound_ge : (S.M / S.b) ^ Core.numInfPlaces E ≤ meetBound := by
      grw [h_meetBound_def, prod_const, card_univ, Fintype.card_prod, S.card_chosenPlaces,
          Fintype.card_bool,
        Nat.cast_pow, pow_mul', M_div_b_le_levelPrime_sq]
    have h_exp : 30 ≤ 3 * (𝔰.k * Core.numInfPlaces E) := by
      linarith [S.forty_le_k_mul_numInfPlaces]
    calc _ ≤ (S.b ^ (2 * Core.numInfPlaces E) / (S.M / S.b) ^ Core.numInfPlaces E) ^ 𝔰.k *
          ((S.M / S.b ^ 6) ^ (𝔰.k * Core.numInfPlaces E) * S.identitySecondMoment) := by
          grw [hS.mainSecondMoment_le, ← h_meetBound_ge]
      _ = (S.b ^ (3 * (𝔰.k * Core.numInfPlaces E)))⁻¹ * S.identitySecondMoment := by
        simp only [div_pow]
        field
      _ ≤ (S.b ^ 30)⁻¹ * S.identitySecondMoment := by grw [pow_le_pow_right₀ S.one_le_b h_exp]
  have h_sqrt : √(secondMoment (S.amplitudeSum .full (S.ratMiddle E).besselSᶜ) Ω) ≤
      2 * (S.b ^ 15)⁻¹ * √S.identitySecondMoment :=
    calc _ ≤ √((S.b ^ (2 * Core.numInfPlaces E) / meetBound) ^ 𝔰.k * S.mainSecondMoment) +
          (S.b ^ 15)⁻¹ * √S.identitySecondMoment :=
          sqrt_secondMoment_compl_besselS_le (avoidsScalarCosets_setOf_exists_apply_eq i)
            (by positivity)
            (linkSecondMoment_le_of_le_meetNorm h_meetBound_ne h_meet)
      _ ≤ √((S.b ^ 30)⁻¹ * S.identitySecondMoment) + (S.b ^ 15)⁻¹ * √S.identitySecondMoment := by
        grw [h_links]
      _ = 2 * (S.b ^ 15)⁻¹ * √S.identitySecondMoment := by
        rw [Real.sqrt_mul' _ h_id_nonneg, Real.sqrt_inv, pow_mul _ 15 2,
          Real.sqrt_sq (by positivity)]
        ring
  have h_small : (2 * (S.b ^ 15)⁻¹) ^ 2 ≤ (S.b ^ 12)⁻¹ := by
    have h_four : 4 ≤ S.b ^ 18 := le_trans (by linarith) (le_self_pow₀ S.one_le_b (by norm_num))
    field_simp
    linarith
  grw [(Real.sqrt_le_iff.1 h_sqrt).2, mul_pow, Real.sq_sqrt h_id_nonneg, h_small]

end Filling

end New

end GrhPort7
