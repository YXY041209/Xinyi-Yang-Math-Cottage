module

public import GrhPort.G622_9
public import GrhPort.G213_6
public import GrhPort.G351_7
public import GrhPort.G598_10
public import GrhPort.G418_11
public import GrhPort.G404_7
public import Lib.General.NumberTheory.PadicLimitsValuation
public import GrhPort.G389_6
public import GrhPort.G430_11
public import GrhPort.G608_9
public import GrhPort.G582_8
public import GrhPort.G617_4

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- Lib.Weil.Periods.ConstantTerm
section GrhPort0

/-!
# Constant terms of Weil functions along maps of positive degree

This file studies the theta kernel on `Hom(V, V')` for gradings `Y` of `V` and `Y'` of `V'`
(`New.Grading`), with strings of lengths `s` and `s'`. It computes how the Weil action moves
Heisenberg operators and zero terms. It defines the constant term `New.Grading.constTerm` of
`f ∈ 𝒮 (Hom (V, V'))` along the maps of positive degree. It proves the transformation laws of this
constant term and the Fourier expansion of `f 0` in constant terms. It defines the unfolded
function `New.Grading.unfoldStep` and, for `s' = s - 1`, proves its continuity and invariance
properties.

## Main definitions and results

* `New.Seesaw.pairWeil_homHeisenbergOp`: the Weil action of a pair `(g, g₀)` moves the Heisenberg
  operator of `w` to that of `g₀ w g⁻¹`, in rational coordinates.
* `New.Grading.constTerm`: the constant term of `f ∈ 𝒮 (Hom (V, V'))` along the maps of positive
  degree; `New.Grading.constTerm_eq_theta_zeroTerm` and `New.Grading.exists_splitting_constTerm`
  write it as a theta value in a mixed model.
* `New.Grading.constTerm_mul_of_mem_ratBessel`, `New.Grading.constTerm_mul_of_mem_unipotent` (both
  cases together: `New.Grading.constTerm_mul`), `New.Grading.constTerm_congr_rat`,
  `New.Grading.constTerm_eq_homBicharacter_mul`: its transformation laws.
* `New.Grading.hasSum_constTerm_out`, `New.Grading.exists_tsum_enorm_constTerm_le` (both together:
  `New.Grading.hasSum_constTerm`): Fourier expansion of `f 0` in constant terms, with a bound.
* `New.Grading.unfoldStep`: the unfolded function `𝒲'`. The laws of the constant term and the
  following properties are proved for `s' = s - 1`. `New.Grading.continuous_unfoldStep`: it is
  continuous if `W` is equivariant. `New.Grading.unfoldStep_rat_mul`: it is left invariant under the
  rational points of the Bessel subgroup of `Y'`. `New.Grading.isEquivariant_unfoldStep`: if `W` is
  equivariant and `Y'.genericConst = Y.genericConst`, each `γ ↦ 𝒲'(γ h)` is again equivariant
  (`New.Grading.IsEquivariant`).

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Grading.stringMap`, written `T`: the rational map `V → V'` that kills `X` and sends each
  string vector of `Y` to a multiple of the string vector of `Y'` with the same number (to `0` if
  there is none).
* `New.Grading.AgreesWithStringMap`: `w` agrees with `T` at the entries `(b, a)` where `a` has
  positive grade and `b` has grade below that of `a`.
* `New.Grading.ratBessel`: The rational points of U(V) that lie in the Bessel (Fourier–Jacobi)
  subgroup of the grading Y.

## Relation to the literature

See also `Lib.Weil.MixedModel.ZeroTerm`.
-/

noncomputable section

/-!
## The frame of Hom(V, V′) in rational coordinates

A space (`New.Space`) is a rational hermitian matrix with an adelic frame `x`. The space
`Hom(V, V')` (`New.Space.hom`) carries the frame built from the frames of `V` and `V'`.

* `New.Seesaw.x_inv_mulVec_matrixToVec`: the inverse frame of `Hom(V, V')`, applied to an adelic
  matrix `w` read as a vector, gives `New.Space.homAtPoint V V' w`, that is `x'⁻¹ w x`.
-/

/-- The inverse frame of `Hom(V, V')` applied to an adelic matrix `w`, read as a vector, is
`New.Space.homAtPoint V V' w`, that is x'⁻¹wx. -/
lemma New.Seesaw.x_inv_mulVec_matrixToVec {E ι ι' : Type} [Field E] [CMType E] [Fintype ι]
    [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε}
    {V' : Space E ι' ε'} (w : Matrix ι' ι (𝔸 E)) :
    (V.hom V').x⁻¹.val.mulVec (matrixToVec w) = V.homAtPoint V' w :=
  kronecker_mulVec_eq_matrixToVec ..

/-!
## Weil action on Heisenberg operators and the zero term

The basis of a hermitian space `U` carries integer weights `wt`. `D` is a splitting of `U`
(`New.Space.Splitting`: two dual isotropic frames `k`, `l` and a complement `V₀`) whose frame `k`
consists of the basis vectors of positive weight. `D.zeroTerm` is the zero term along `k`, the mean
over translations by the span of `k`.

`U.ratCoordMatrix g = x g x⁻¹` is `g` in rational coordinates, `x` the adelic frame of `U`.
-/

namespace New.Seesaw

open Matrix Kronecker Space Splitting Subtype WeilData

variable {E n n₀ : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n₀]
  [DecidableEq n₀] {t : n → ℤˣ} {t₀ : n₀ → ℤˣ} {m : Type*} {g : G E t} {g₀ : G E t₀}
  {u : unitary (𝔸 E)} {U : Space E n t} {V₀ : Space E n₀ t₀} {wt : n → ℤ}

/-- In rational coordinates the element of the unitary group of Hom(U, V₀) given by a pair (g, g₀)
is the Kronecker product of g₀ and the transpose of g⁻¹. -/
@[simp]
lemma ratCoordMatrix_onHom :
    (U.hom V₀).ratCoordMatrix (G.onHom (g, g₀)) =
      V₀.ratCoordMatrix g₀ ⊗ₖ (U.ratCoordMatrix g⁻¹)ᵀ := by
  simp [hom, ratCoordMatrix_eq, ← mul_kronecker_mul, Matrix.mul_assoc]

/-- The Weil action normalises the Heisenberg operators: `ω(g, g₀) ϱ(w) = ϱ(g₀ w g⁻¹) ω(g, g₀)`,
with `g` and `g₀` in rational coordinates. -/
lemma pairWeil_homHeisenbergOp [WeilData E]
    (a b : AutChar E) (w : Matrix n₀ n (𝔸 E)) (f : 𝒮 (U.hom V₀)) :
    pairWeil U V₀ a b (g, g₀) (homHeisenbergOp w f) =
      homHeisenbergOp (V₀.ratCoordMatrix g₀ * w * U.ratCoordMatrix g⁻¹)
        (pairWeil U V₀ a b (g, g₀) f) := by
  -- `↓` is needed: `G.onHom_mulVec` has to apply before its left side is simplified.
  simp [pairWeil, homHeisenbergOp, omega_rho, homAtPoint, ↓G.onHom_mulVec, Matrix.mul_assoc,
    ratCoordMatrix_eq]

lemma det_ratCoordMatrix (g : G E t) : (U.ratCoordMatrix g).det = g.det := by
  simpa [ratCoordMatrix_eq] using det_units_conj ..

/-- If, in rational coordinates, `g - 1` raises the weights `wt` by at least one, then `g` has
determinant one. -/
lemma det_eq_one_of_hasDegreeGe_one (h_deg : HasDegreeGe wt wt 1 (U.ratCoordMatrix g - 1)) :
    g.det = 1 := by
  -- The matrix of `g` is unitriangular for the order of the weights.
  rw [Subtype.ext_iff, ← det_ratCoordMatrix (U := U) g]
  exact det_eq_one_of_unitriangular (lev := -wt) (by simpa [HasDegreeGe, sub_eq_zero] using h_deg)

/-- For a grading `Y` of `U`, the element `Y.inclX g` that is `g` on the summand indexed by `n₀`
and the identity on the strings has the determinant of `g`. -/
lemma det_inclX {g : G E (1 : n₀ → ℤˣ)} {N : E} {s : ℕ} {U : Space E n t}
    (Y : Grading U N n₀ s) : (Y.inclX g).det = g.det := by
  rw [Subtype.ext_iff, ← det_ratCoordMatrix (U := U), Y.ratCoordMatrix_inclX]
  simp

/-- Let the frame `k` of the splitting `D` be the basis vectors of positive weight. A matrix `B`
whose rows of non-positive weight vanish is a combination of this frame: in standard coordinates,
`x⁻¹ B` is `D.kAdelic = x⁻¹ k` times the rows of `B` of positive weight. -/
lemma kAdelic_mul_submatrix (D : U.Splitting V₀ {i // 0 < wt i})
    (hD : D.k = inclMatrix E val) (B : Matrix n m (𝔸 E)) (h : HasDegreeGe wt 0 1 B) :
    D.kAdelic * B.submatrix val id = U.x⁻¹.val * B := by
  -- `B` is the inclusion of the indices of positive weight times its rows there.
  have hB : B = inclMatrix _ (val : {i // 0 < wt i} → n) * B.submatrix val id :=
    (eq_inclMatrix_mul_iff (.subtype _)).2 fun i hi j ↦
      h i j (Int.lt_add_one_of_le (by simpa using hi))
  rw [kAdelic, hD, map_inclMatrix]
  exact (Matrix.mul_assoc _ _ _).trans (congrArg _ hB.symm)

/-- Let the frame `k` of `D` be the basis vectors of positive weight. A vector `y` supported in
positive weights is a combination of this frame: `x⁻¹ y` is `D.kAdelic` times the entries of `y` of
positive weight. -/
lemma kAdelic_mulVec (D : U.Splitting V₀ {i // 0 < wt i}) (hD : D.k = inclMatrix E val)
    {y : n → 𝔸 E} (h : ∀ i : n, ¬0 < wt i → y i = 0) :
    D.kAdelic *ᵥ y ∘ val = ↑U.x⁻¹ *ᵥ y := by
  -- The case of `kAdelic_mul_submatrix` for the matrix with the single column `y`.
  funext i
  exact congrFun₂ (kAdelic_mul_submatrix D hD (replicateCol Unit y)
    fun i _ hi ↦ h i (Int.le_of_lt_add_one hi).not_gt) i ()

/-- Let the frame `k` of `D` be the basis vectors of positive weight. If `g`, in rational
coordinates, maps their span to itself, then it acts on `k` by its block of positive weights. -/
lemma actsOnFrame_submatrix_ratCoordMatrix (D : U.Splitting V₀ {i // 0 < wt i})
    (hD : D.k = inclMatrix E val)
    (h : ∀ i l : n, wt i < 1 → 0 < wt l → U.ratCoordMatrix g i l = 0) :
    D.ActsOnFrame g (submatrix (U.ratCoordMatrix g) val val) := by
  -- The columns of positive weight of `U.ratCoordMatrix g` vanish in the rows of weight `≤ 0`.
  let cols : Matrix n {i // 0 < wt i} (𝔸 E) := (U.ratCoordMatrix g).submatrix id val
  have h_cols : HasDegreeGe wt 0 1 cols := fun i l hi ↦ h i l (by simpa using hi) l.2
  change g.adeleMatrix * D.kAdelic = D.kAdelic * cols.submatrix val id
  refine Eq.trans ?_ (kAdelic_mul_submatrix D hD cols h_cols).symm
  simp [cols, ← mul_inclMatrix, ratCoordMatrix_eq, Matrix.mul_assoc, kAdelic, hD, map_inclMatrix]

/-- Let `D` be a Witt splitting of `U` over `V₀` whose frame `k` is the basis vectors of positive
weight. Its zero term `D.zeroTerm : 𝒮(U) → 𝒮(V₀)` sends `f` to `y ↦` the mean of the theta function
of `f` at `ιy + kb` over `b` in `𝔸^p` modulo `E^p`. Let `C` agree with `g` (in rational coordinates)
in the columns of positive weight and with the identity at the entries `(i, l)` with
`wt i ≤ min 0 (wt l)`, and let `det C = u` with `u` of norm one; so `g` preserves the span of `k`
and has determinant `u` there. If `g` induces `g₀` on `V₀` modulo that span, then
`D.zeroTerm (ω(g) f) = υ(u)⁻¹ ω(g₀) (D.zeroTerm f)`, with `υ` the splitting character on `U(1)`. -/
lemma zeroTerm_omega_of_inclMatrix [WeilData E] (D : U.Splitting V₀ {i // 0 < wt i})
    (hD : D.k = inclMatrix E val) {C : Matrix n n (𝔸 E)}
    (hC : HasDegreeGe 0 wt 0 (U.ratCoordMatrix g - C)) (h_uni : HasDegreeGe wt (0 ⊓ wt) 1 (C - 1))
    (hu : C.det = u.val)
    (h_rows : HasDegreeGe wt 0 1
      (U.ratCoordMatrix g * D.i.map toAdele - D.i.map toAdele * V₀.ratCoordMatrix g₀))
    (f : 𝒮 U) :
    D.zeroTerm (U.ω g f) = (upsilonU1.val u).val⁻¹ • V₀.ω g₀ (D.zeroTerm f) := by
  -- Apply `D.zeroTerm_omega`: `g` acts on the isotropic frame by the block `M` of positive weights
  -- of `U.ratCoordMatrix g`, of determinant `u`, and on `V₀` by `g₀` modulo the frame.
  let M : Matrix {i // 0 < wt i} {i // 0 < wt i} (𝔸 E) := (U.ratCoordMatrix g).submatrix val val
  have h_col (i l : n) (hl : 0 < wt l) : U.ratCoordMatrix g i l = C i l :=
    sub_eq_zero.1 (hC i l (by simpa))
  have h_one (i l : n) (hi : wt i ≤ 0) (hil : wt i ≤ wt l) : C i l = (1 : Matrix n n (𝔸 E)) i l :=
    sub_eq_zero.1 (h_uni i l (Int.lt_add_one_of_le (le_inf hi hil)))
  have h_zero (i l : n) (hi : wt i < 1) (hl : 0 < wt l) : C i l = 0 := by
    rw [h_one i l (by omega) (by omega), one_apply_ne (ne_of_apply_ne wt (by omega))]
  -- `C` is block triangular, with a unitriangular block in weights `≤ 0`.
  have h_low : (C.toSquareBlockProp fun i ↦ ¬0 < wt i).det = 1 :=
    det_eq_one_of_unitriangular (lev := fun i ↦ -wt i.1) fun a b hab ↦ by
      simp [toSquareBlockProp_def, h_one a b (not_lt.1 a.2) (neg_le_neg_iff.1 hab), Matrix.one_apply,
        Subtype.ext_iff]
  have h_det : M.det = u.1 :=
    calc
      _ = (C.toSquareBlockProp fun i ↦ 0 < wt i).det :=
        congrArg det (Matrix.ext fun i l ↦ h_col i l l.2)
      _ = C.det := by
        rw [twoBlockTriangular_det C (0 < wt ·) fun i hi l ↦ h_zero i l (by omega), h_low, mul_one]
      _ = u.1 := hu
  -- The defect `Δ` has nonzero rows only in positive weight, so `U.x⁻¹ * Δ` is `D.kAdelic` times a
  -- matrix and has no `V₀`-coordinate.
  have h_mid : D.iCoord * (g.adeleMatrix * D.iAdelic) = g₀.adeleMatrix := by
    let Δ : Matrix n n₀ (𝔸 E) :=
      U.ratCoordMatrix g * D.i.map toAdele - D.i.map toAdele * V₀.ratCoordMatrix g₀
    have hΔ : D.iCoord * (U.x⁻¹.val * Δ) = 0 := by
      obtain ⟨-, h_iCoord_k, -⟩ := D.coord_mul_frame_mul.1 (Δ.submatrix val id)
      rwa [← kAdelic_mul_submatrix D hD Δ h_rows]
    obtain ⟨-, h_iCoord, -⟩ := D.coord_mul_frame_mul.2.1 g₀.adeleMatrix
    -- Back in standard coordinates the defect is `g.adeleMatrix * D.iAdelic - D.iAdelic *
    -- g₀.adeleMatrix`.
    rw [← h_iCoord, ← sub_eq_zero]
    simpa [Δ, Space.ratMap, Matrix.mul_sub, Matrix.sub_mul, iAdelic, Matrix.mul_assoc,
      ratCoordMatrix_eq] using congrArg (· * V₀.x.val) hΔ
  have h_acts : D.ActsOnFrame g M :=
    actsOnFrame_submatrix_ratCoordMatrix D hD fun i l hi hl ↦
      (h_col i l hl).trans (h_zero i l hi hl)
  simpa using D.zeroTerm_omega g₀ h_mid h_acts (Unitary.toUnits u) h_det f

end New.Seesaw

/-!
## Constant terms along maps of positive degree and the unfolded function

The graded spaces are `V = X ⊕ J_s`, `V' = X' ⊕ J_s'` (`New.Grading`). From the splitting of the
constant term on, `s' = s - 1`. An entry `(b, a)` of a map `V → V'` has degree `d b - gradeOf a`,
for weights `d` on `V'`; the transformation laws ask that the weights `d` be odd under
`Y'.stringReversal`, which sends each index to its dual index for the Gram matrix, of opposite
grade.
-/

namespace New

open Matrix Seesaw QuotientAddGroup Subtype WeilData Function Space Splitting Circle Set Heisenberg
  MeasureTheory

variable {E ι ι' X X' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] {s s' : ℕ} {N : E}
  {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {V : Space E ι ε} {V' : Space E ι' ε'} (Y : Grading V N X s)
  (Y' : Grading V' N X' s') (d : ι' → ℤ) [WeilData E]
  (α : (n : Type) → [Fintype n] → AutChar E) (f : 𝒮 (V.hom V'))

omit [WeilData E] in
lemma Space.ratCoordMatrix_mem_ratMatrices {γ : G E ε} (hγ : γ ∈ V.Γ) :
    V.ratCoordMatrix γ ∈ ratMatrices E ι ι :=
  mem_ratMatrices.2 (mem_Gamma_iff_ratCoordMatrix.1 hγ)

omit [WeilData E] in
/-- If `γ` and `δ` are rational points of U(V) and U(V′) and `w` is a rational map `V → V'`, then
`δ w γ`, in rational coordinates, is again a rational map. -/
lemma Space.mul_mem_ratMatrices {γ : G E ε} {δ : G E ε'} {w : Matrix ι' ι (𝔸 E)}
    (hγ : γ ∈ V.Γ) (hδ : δ ∈ V'.Γ) (hw : w ∈ ratMatrices E ι' ι) :
    V'.ratCoordMatrix δ * (w * V.ratCoordMatrix γ) ∈ ratMatrices E ι' ι := by
  obtain ⟨γ₀, hγ₀⟩ := ratCoordMatrix_mem_ratMatrices hγ
  obtain ⟨δ₀, hδ₀⟩ := ratCoordMatrix_mem_ratMatrices hδ
  obtain ⟨w₀, rfl⟩ := hw
  exact ⟨δ₀ * (w₀ * γ₀), by simp [← hγ₀, ← hδ₀]⟩

/-- The rational points of the parabolic subgroup of U(V) of elements that, in rational
coordinates, do not lower the grading d of the basis. -/
def Space.ratParabolic (V : Space E ι' ε') : Subgroup (G E ε') :=
  V.Γ ⊓ (parabolic fun b ↦ -d b).comap V.ratCoordMatrix.toHomUnits

namespace Grading

/-- The constant term of `f` at `w` along the maps of positive degree for the grades of `Y` and the
weights `d` on `V'`. It is the mean, over adelic vectors `v` modulo rational ones, of the value of
the Heisenberg translate of `f` by `w` at the map that keeps the entries of `v` of positive degree
and is zero elsewhere. -/
def constTerm (w : Matrix ι' ι (𝔸 E)) : ℂ :=
  quotMean (ratVectors E (ι' × ι)) fun v : ι' × ι → 𝔸 E ↦
    homHeisenbergOp w f
      (V.homAtPoint V' (vecToMatrix fun r : ι' × ι ↦ if 0 < Y.mapDegree d r then v r else 0))

/-- The kernel of one unfolding step: the constant term at `T = Y.stringMap Y'`, for the weights
`Y'.gradeOf`, of the Weil translate of `f` by `(g, h)` twisted by the characters `α`. -/
abbrev constTermAtStringMap (g : G E ε) (h : G E ε') : ℂ :=
  Y.constTerm Y'.gradeOf (twistedPairWeil α (g, h) f) (Y.stringMap Y')

/-- The function `h ↦ ∫ W(r) * Y.constTermAtStringMap Y' α f r h dr` on U(V′)(𝔸) that one unfolding
step leaves; the integral is for `Y.besselMeasure`, the measure of the Bessel group of `Y` modulo
its rational points. -/
def unfoldStep (W : Y.besselGroup → ℂ) (h : G E ε') : ℂ :=
  ∫ r : Y.besselGroup, W r * Y.constTermAtStringMap Y' α f r h ∂Y.besselMeasure

variable {d α f Y} {W : Y.besselGroup → ℂ} {Y' : Grading V' N X' (s - 1)}

/-- The classes of rational maps `V → V'` modulo maps of degree `≥ 0` are countable. -/
instance : Countable (ratMatrices E ι' ι ⧸ Y.nonnegMaps d) := Quotient.countable

omit [WeilData E] in
/-- Row `i` of a graded Gram matrix vanishes outside the column of the dual index
`Y.stringReversal i`. -/
lemma gradedGram_apply_eq_zero (Y : Grading V N X s) (M : E) {i k : ι}
    (hik : Y.stringReversal i ≠ k) : gradedGram Y.indexEquiv M i k = 0 := by
  simpa [hik] using Y.map_gradedGram_mul_apply (M := M) (RingHom.id E) 1 i k

omit [WeilData E] in
/-- For weights `d` odd under the string reversal of `Y'`, the Gram matrix of `Hom (V, V')` pairs
only coordinates of opposite degrees. -/
lemma hom_J_eq_zero_of_mapDegree_ne_neg (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    (a b : ι' × ι) (hab : Y.mapDegree d a ≠ -Y.mapDegree d b) : (V.hom V').J a b = 0 := by
  -- The entry is a product of entries of two graded Gram matrices. Both are nonzero only at dual
  -- indices, and dual indices have opposite weights.
  have h_entry : (V.hom V').J a b =
      gradedGram Y'.indexEquiv N a.1 b.1 * gradedGram Y.indexEquiv N⁻¹ b.2 a.2 := by
    rw [← Y'.gram_eq, ← Y.J_inv_eq_gradedGram]
    rfl
  by_cases h_target : Y'.stringReversal a.1 = b.1
  · have h_weight : d b.1 = -d a.1 := by rw [← h_target, hd]
    have h_source : Y.stringReversal b.2 ≠ a.2 := fun h_dual ↦ by
      have h_grade : Y.gradeOf a.2 = -Y.gradeOf b.2 := by rw [← h_dual, gradeOf_stringReversal]
      exact hab (by lia)
    rw [h_entry, Y.gradedGram_apply_eq_zero N⁻¹ h_source, mul_zero]
  · rw [h_entry, Y'.gradedGram_apply_eq_zero N h_target, zero_mul]

/-- For weights `d` odd under the string reversal of `Y'`, the space `Hom (V, V')` has a splitting
whose isotropic frame `D.k` consists of the coordinate vectors of positive degree. -/
lemma exists_splitting_k_eq_inclMatrix (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (U : Space E (Fin m) s₀)
      (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r}), D.k = inclMatrix E val := by
  -- The coordinates of positive degree span an isotropic subspace.
  let pos : {r // 0 < Y.mapDegree d r} ↪ ι' × ι := .subtype _
  have h_isotropic : (inclMatrix E pos)ᴴ * (V.hom V').J * inclMatrix E pos = 0 := by
    ext a b
    have h_pair : (V.hom V').J a.1 b.1 = 0 :=
      Y.hom_J_eq_zero_of_mapDegree_ne_neg hd a.1 b.1 (a.2.trans' (neg_lt_zero.2 b.2)).ne'
    simp [pos, Matrix.mul_apply, inclMatrix, Matrix.one_apply, h_pair]
  exact (V.hom V').exists_splitting ⟨_, inclMatrix_transpose_mul_self pos⟩ h_isotropic

section Splitting

variable {n₀ : Type} [Fintype n₀] [DecidableEq n₀] {t₀ : n₀ → ℤˣ} {U : Space E n₀ t₀}

omit [WeilData E] in
/-- Let the weights `d` be odd under the string reversal of `Y'`, and let the frame `k` of the
splitting `D` of `Hom (V, V')` consist of the coordinate vectors of positive degree. Then
`J⁻¹ k k† J` is the projection to the coordinates of negative degree. -/
lemma J_inv_mul_k_mul_eq_diagonal (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r}) (hD : D.k = inclMatrix E val) :
    (V.hom V').J⁻¹ * (D.k * (D.kᴴ * (V.hom V').J)) =
      diagonal fun r : ι' × ι ↦ if Y.mapDegree d r < 0 then 1 else 0 := by
  -- Multiply by the Gram matrix `J`. The matrix `J * Q` keeps the columns of negative degree;
  -- its rows of positive degree are those of `J` and its other rows vanish.
  let pos : {r // 0 < Y.mapDegree d r} ↪ ι' × ι := .subtype _
  have h_pair (a b : ι' × ι) (hab : -Y.mapDegree d b ≠ Y.mapDegree d a) : (V.hom V').J a b = 0 :=
    Y.hom_J_eq_zero_of_mapDegree_ne_neg hd a b hab.symm
  set Q : Matrix (ι' × ι) (ι' × ι) E := diagonal (if Y.mapDegree d · < 0 then 1 else 0)
  have h_rows : (inclMatrix E pos)ᴴ * (V.hom V').J = ((V.hom V').J * Q).submatrix pos id := by
    ext a l
    by_cases hl : d l.1 < Y.gradeOf l.2
    · simp [Q, pos, inclMatrix, Matrix.mul_apply, Matrix.one_apply, diagonal_apply, hl]
    · have hl_nonneg : -Y.mapDegree d l ≤ 0 := by simpa using hl
      simp [Q, pos, inclMatrix, Matrix.mul_apply, Matrix.one_apply, diagonal_apply, hl,
        h_pair a.1 l (hl_nonneg.trans_lt a.2).ne]
  have h_zero : ∀ i ∉ range pos, ∀ l : ι' × ι, ((V.hom V').J * Q) i l = 0 := fun i hi l ↦ by
    have hi_nonpos : Y.mapDegree d i ≤ 0 := not_lt.1 fun h_pos ↦ hi ⟨⟨i, h_pos⟩, rfl⟩
    by_cases hl : d l.1 < Y.gradeOf l.2
    · have hl_neg : 0 < -Y.mapDegree d l := by simpa using hl
      simp [Q, h_pair i l (hi_nonpos.trans_lt hl_neg).ne']
    · simp [Q, hl]
  rw [inv_mul_eq_iff_eq_mul_of_invertible, show D.k = inclMatrix E pos from hD, h_rows,
    ← (eq_inclMatrix_mul_iff pos).2 h_zero]

omit [Fintype X] in
/-- Let the frame `k` of the splitting `D` of `Hom (V, V')`, with complement `U`, consist of the
coordinate vectors `(b, a)` of positive degree `Y.mapDegree d`. The constant term of `f` at `w` is
the theta value on `U` of the zero term of `homHeisenbergOp w f`, the Heisenberg translate of `f` by
`w` on `Hom (V, V')`. Here the zero term takes the mean of the theta function along `k b`, for `b`
adelic modulo rational, and gives a function on `U`. -/
lemma constTerm_eq_theta_zeroTerm (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r})
    (hD : D.k = inclMatrix E val) (f : 𝒮 (V.hom V')) (w : Matrix ι' ι (𝔸 E)) :
    Y.constTerm d f w = U.θ (D.zeroTerm (homHeisenbergOp w f)) := by
  -- Both sides are means of the same function: pull the mean defining `D.zeroTerm` back along the
  -- surjection `res` that restricts a vector to its coordinates of positive degree.
  let res : (ι' × ι → 𝔸 E) →+ ({r // 0 < Y.mapDegree d r} → 𝔸 E) :=
    .mk' (· ∘ val) fun _ _ ↦ rfl
  -- `D.kAdelic *ᵥ res y` is the point of the truncation of `y` to positive degrees.
  have h_point (y : ι' × ι → 𝔸 E) : D.kAdelic *ᵥ res y =
      V.homAtPoint V' (vecToMatrix fun r ↦ if 0 < Y.mapDegree d r then y r else 0) := by
    rw [← x_inv_mulVec_matrixToVec, ← kAdelic_mulVec D hD]
    · exact congrArg _ (funext fun r ↦ (ite_eq_left r.2).symm)
    · exact fun r hr ↦ ite_eq_right hr
  -- `U.θ` is evaluation at `0`, by definition.
  change _ = D.zeroTerm (homHeisenbergOp w f) 0
  rw [D.zeroTerm_apply, ← quotMean_comp (ratVectors E _) res (isContPeriodic_along_k ..)
    (fun _ hy ↦ mem_ratVectors.2 fun r ↦ mem_ratVectors.1 hy r)
    val_injective.surjective_comp_right (Pi.continuous_precomp _)]
  simp only [constTerm, h_point, mulVec_zero, zero_add]

end Splitting

/-- Let the weights `d` on the basis of `V'` be odd under the string reversal of `Y'`. Then
`Hom (V, V')` has a splitting `D` with complement space `U` and isotropic frame indexed by the
coordinates `(b, a)` with `0 < Y.mapDegree d (b, a)`, such that: (a) `D.k` consists of the
coordinate vectors of those coordinates of positive degree; (b) `J⁻¹ k kᴴ J` is the diagonal
projection onto the coordinates of negative degree, where `J` is the Gram matrix of `Hom (V, V')`;
(c) for every `f` and adelic `w`, the constant term `Y.constTerm d f w` equals the theta value on
`U` of the zero term along `D` of the Heisenberg translate `homHeisenbergOp w f`. -/
lemma exists_splitting_constTerm (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (U : Space E (Fin m) s₀)
        (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r}),
      -- (a)
      D.k = inclMatrix E val ∧
      -- (b)
      (V.hom V').J⁻¹ * (D.k * (D.kᴴ * (V.hom V').J)) =
        diagonal (fun r : ι' × ι ↦ if Y.mapDegree d r < 0 then 1 else 0) ∧
      -- (c)
      ∀ (f : 𝒮 (V.hom V')) (w : Matrix ι' ι (𝔸 E)),
        Y.constTerm d f w = U.θ (D.zeroTerm (homHeisenbergOp w f)) := by
  obtain ⟨m, s₀, U, D, hD⟩ := Y.exists_splitting_k_eq_inclMatrix hd
  exact ⟨m, s₀, U, D, hD, J_inv_mul_k_mul_eq_diagonal hd D hD, constTerm_eq_theta_zeroTerm D hD⟩

/-- For weights `d` odd under the string reversal of `Y'`, the constant term at a rational map
depends only on its class modulo maps of degree `≥ 0`. -/
lemma constTerm_congr_rat (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    (w w' : ratMatrices E ι' ι) (hw : (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) = w') :
    Y.constTerm d f w = Y.constTerm d f w' := by
  refine congrArg (quotMean _) (funext fun v ↦ ?_)
  set u : Matrix ι' ι (𝔸 E) := vecToMatrix fun r ↦ if 0 < Y.mapDegree d r then v r else 0 with hu
  -- At a rational point `z` the integrand is a phase times a term free of `z`: exchange the two
  -- translations, and use that `θ` is invariant under rational translations.
  have θ_rat (z : ratMatrices E ι' ι) (φ : 𝒮 (V.hom V')) :
      (V.hom V').θ (homHeisenbergOp z φ) = (V.hom V').θ φ := by
    obtain ⟨_, z, rfl⟩ := z
    rw [theta_eq_rawTheta]
    exact (isThetaFunctional_rawTheta _).1 _ ⟨matrixToVec z, vecAtPoint_hom ..⟩ φ
  have integrand (z : ratMatrices E ι' ι) :
      homHeisenbergOp z f (V.homAtPoint V' u) = V.homBicharacter V' u z ^ 2 * f
        (V.homAtPoint V' u) := by
    rw [← (V.hom V').theta_rho, rho_swap, map_smul, θ_rat, theta_rho, smul_eq_mul]
  -- As `u` has positive degree, the phase sees only the entries of `w`, `w'` of negative degree.
  have phase : V.homBicharacter V' u w = V.homBicharacter V' u w' := by
    have neg_eq : ∀ (b : ι') (a : ι), d b < Y.gradeOf a → w.1 b a = w'.1 b a := by
      simpa [eq_iff_sub_mem, nonnegMaps, HasDegreeGe, sub_eq_zero] using hw
    -- The string reversals negate the degree of each entry.
    have rev_eq (b : ι') (a : ι) (h : Y.gradeOf a < d b) :
        w.1 (Y'.stringReversal b) (Y.stringReversal a) =
          w'.1 (Y'.stringReversal b) (Y.stringReversal a) :=
      neg_eq _ _ (by simpa [hd, gradeOf_stringReversal] using h)
    simp +contextual [homBicharacter_eq, trace, Matrix.mul_apply, formAdjoint_apply Y Y', hu, vecToMatrix,
      rev_eq]
  rw [integrand, integrand, phase]

/-- For weights `d` odd under the string reversal of `Y'`, the constant term at the chosen
representative of the class of a rational map `w` is the constant term at `w`. -/
lemma constTerm_out (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) (w : ratMatrices E ι' ι) :
    Y.constTerm d f (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d).out = Y.constTerm d f w :=
  constTerm_congr_rat hd _ _ (out_eq' _)

omit [WeilData E] [Fintype X] [Fintype X'] in
/-- If `d ≤ Y'.gradeOf ⊔ 0`, agreement with `T = Y.stringMap Y'` at the entries `(b, a)` with `a`
of positive grade and `b` of lower grade (`New.Grading.AgreesWithStringMap`) depends only on the
class modulo maps of degree `≥ 0` (`New.Grading.nonnegMaps`). -/
lemma agreesWithStringMap_congr_rat (hd_le : d ≤ Y'.gradeOf ⊔ 0) {w w' : ratMatrices E ι' ι}
    (hw : (w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) = w') :
    Y.AgreesWithStringMap Y' w ↔ Y.AgreesWithStringMap Y' w' := by
  refine forall₄_congr fun b a ha hba ↦ ?_
  have h_neg : d b < Y.gradeOf a + 0 := (hd_le b).trans_lt (by simp [ha, hba])
  exact (sub_eq_zero.1 (eq_iff_sub_mem.1 hw b a h_neg)).congr_left

/-- For weights `d` odd under the string reversal of `Y'`: if `w - w'` has degree at least one,
the constant term at `w'` is `β(w, w')` times that at `w`, with `β` the Heisenberg bicharacter of
`Hom(V, V')` (`New.Space.homBicharacter`). -/
lemma constTerm_eq_homBicharacter_mul (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    (w w' : Matrix ι' ι (𝔸 E)) (h_deg : HasDegreeGe d Y.gradeOf 1 (w - w')) :
    Y.constTerm d f w' = V.homBicharacter V' w w' * Y.constTerm d f w := by
  obtain ⟨m, s₀, U, D, h_frame⟩ := Y.exists_splitting_k_eq_inclMatrix hd
  -- `w - w'` has positive degree, and translating by such a map does not change the zero term.
  have h_supp (r : ι' × ι) (hr : ¬0 < Y.mapDegree d r) : matrixToVec (w - w') r = 0 :=
    h_deg _ _ (Int.lt_add_one_of_le (by simpa using hr))
  have zero_eq :
      D.zeroTerm (homHeisenbergOp w' f) = D.zeroTerm
        (homHeisenbergOp (w - w') (homHeisenbergOp w' f)) := by
    rw [← D.zeroTerm_rho_kAdelic (matrixToVec (w - w') ∘ val), kAdelic_mulVec D h_frame h_supp,
      x_inv_mulVec_matrixToVec]
  simp [constTerm_eq_theta_zeroTerm D h_frame, zero_eq, sub_eq_add_neg, add_left, Rep.mul,
    self_eq_one]

/-! ### Fourier expansion -/

/-- The degree of the entry `(b, a)` of a map is `d b` minus the grade of `a`. Let the weights `d`
be odd under the string reversal of `Y'`, which fixes `X'` and exchanges string vectors `i` and
`s − 2 − i`, and let the frame `k` of the splitting `D` of `Hom (V, V')`, with complement `U`,
consist of the coordinate vectors of positive degree. Then some bijection `e` from rational vectors
`a` indexed by the frame to rational maps modulo maps of degree `≥ 0` makes, for every `f` in 𝒮(Hom
(V, V')), the constant term `Y.constTerm d f` at a representative of `e a` equal the theta value on
`U` of the slice of `f` at `a`. -/
lemma exists_equiv_constTerm_eq_theta_slice (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    {n₀ : Type} [Fintype n₀] [DecidableEq n₀] {t₀ : n₀ → ℤˣ} {U : Space E n₀ t₀}
    (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r}) (hD : D.k = inclMatrix E val) :
    ∃ e : ({r // 0 < Y.mapDegree d r} → E) ≃ (ratMatrices E ι' ι ⧸ Y.nonnegMaps d),
      ∀ (f : 𝒮 (V.hom V')) (a : {r // 0 < Y.mapDegree d r} → E),
        Y.constTerm d f (e a).out = U.θ (D.slice (toAdele ∘ a) f) := by
  -- The bijection sends `a` to the class of `D.l *ᵥ a`, with `D.l` the dual frame.
  set J : Matrix (ι' × ι) (ι' × ι) E := (V.hom V').J
  set P : Matrix (ι' × ι) (ι' × ι) E := J⁻¹ * (D.k * (D.kᴴ * J)) with hP
  have P_eq : P = diagonal fun r : ι' × ι ↦ if Y.mapDegree d r < 0 then 1 else 0 :=
    J_inv_mul_k_mul_eq_diagonal hd D hD
  let rat (x : ι' × ι → E) : ratMatrices E ι' ι := ⟨(vecToMatrix x).map toAdele, vecToMatrix x, rfl⟩
  let cls (x : ι' × ι → E) : ratMatrices E ι' ι ⧸ Y.nonnegMaps d := rat x
  -- Two maps have the same class iff their projections to negative degree agree.
  have proj_eq (x y : ι' × ι → E) :
      P *ᵥ x = P *ᵥ y ↔ ∀ (b : ι') (a : ι), d b < Y.gradeOf a → x (b, a) = y (b, a) := by
    simp +contextual [P_eq, funext_iff, mulVec_diagonal, ite_eq_iff', not_lt_of_ge]
  have cls_eq (x y : ι' × ι → E) : cls x = cls y ↔ P *ᵥ x = P *ᵥ y := by
    simp [proj_eq, cls, rat, nonnegMaps, eq_iff_sub_mem, HasDegreeGe, vecToMatrix, ← map_sub,
      sub_eq_zero]
  -- The frames `k` and `l` are dual, so `P l = J⁻¹ k` has a left inverse and `P l k† J = P`.
  have P_mul_l : P * D.l = J⁻¹ * D.k := by
    rw [hP, Matrix.mul_assoc, Matrix.mul_assoc, D.gram_kl, Matrix.mul_one]
  have left_inv (c : {r // 0 < Y.mapDegree d r} → E) :
      (D.lᴴ * J * J) *ᵥ P *ᵥ D.l *ᵥ c = c := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, P_mul_l, Matrix.mul_assoc,
      mul_inv_cancel_left_of_invertible, D.gram_lk, one_mulVec]
  have inj : Injective (cls ∘ D.l.mulVec) := fun a b hab ↦ by
    have h_proj : P *ᵥ D.l *ᵥ a = P *ᵥ D.l *ᵥ b := (cls_eq _ _).1 hab
    rw [← left_inv a, h_proj, left_inv b]
  have surj : Surjective (cls ∘ D.l.mulVec) := by
    rintro ⟨_, x, rfl⟩
    refine ⟨(D.kᴴ * J) *ᵥ matrixToVec x, (cls_eq _ (matrixToVec x)).2 ?_⟩
    rw [mulVec_mulVec, mulVec_mulVec, P_mul_l, Matrix.mul_assoc, hP]
  refine ⟨.ofBijective _ ⟨inj, surj⟩, fun f a ↦ ?_⟩
  have h_point : V.homAtPoint V' (rat (D.l *ᵥ a)) = D.lAdelic *ᵥ toAdele ∘ a := by
    rw [← x_inv_mulVec_matrixToVec, lAdelic, ← mulVec_mulVec]
    exact congrArg _ (funext (toAdele.map_mulVec D.l a))
  calc
    _ = Y.constTerm d f (rat (D.l *ᵥ a)) := constTerm_out hd (rat (D.l *ᵥ a))
    _ = U.θ (D.slice (toAdele ∘ a) f) := by
      rw [constTerm_eq_theta_zeroTerm D hD, homHeisenbergOp, h_point, slice,
        ContinuousLinearMap.comp_apply]

/-- For weights `d` odd under the string reversal of `Y'`, the value `f 0` is the sum of the
constant terms over the classes of rational maps modulo maps of degree `≥ 0`. -/
lemma hasSum_constTerm_out (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) :
    HasSum (fun x : ratMatrices E ι' ι ⧸ Y.nonnegMaps d ↦ Y.constTerm d f x.out) (f 0) := by
  -- The constant terms are the terms of the expansion of `θ` in the mixed model.
  obtain ⟨m, s₀, U, D, h_frame⟩ := Y.exists_splitting_k_eq_inclMatrix hd
  obtain ⟨e, term_eq⟩ := exists_equiv_constTerm_eq_theta_slice hd D h_frame
  simp only [← e.hasSum_iff, comp_def, term_eq]
  exact D.hasSum_theta_slice f

/-- For weights `d` odd under the string reversal of `Y'`, there is a constant `M` such that for
every `f` the norms of the constant terms, over the classes of rational maps modulo maps of degree
`≥ 0`, have sum at most `M * ‖f‖`. -/
lemma exists_tsum_enorm_constTerm_le (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) :
    ∃ M : NNReal, ∀ f : 𝒮 (V.hom V'),
      ∑' x : ratMatrices E ι' ι ⧸ Y.nonnegMaps d, ‖Y.constTerm d f x.out‖ₑ ≤ M * ‖f‖ₑ := by
  obtain ⟨m, s₀, U, D, h_frame⟩ := Y.exists_splitting_k_eq_inclMatrix hd
  obtain ⟨e, term_eq⟩ := exists_equiv_constTerm_eq_theta_slice hd D h_frame
  obtain ⟨M, hM⟩ := D.tsum_enorm_slice_le
  refine ⟨‖U.θ‖₊ * M, fun f ↦ ?_⟩
  -- `U.θ` is a bounded functional, and `hM` bounds the sum of the norms of the slices.
  calc
    _ = ∑' a : {r // 0 < Y.mapDegree d r} → E, ‖U.θ (D.slice (toAdele ∘ a) f)‖ₑ := by
      simp only [← e.tsum_eq, term_eq]
    _ ≤ ‖U.θ‖ₑ * (M * ‖f‖ₑ) := by grw [U.θ.le_opENorm, ENNReal.tsum_mul_left, hM]
    _ = (‖U.θ‖₊ * M : NNReal) * ‖f‖ₑ := by rw [ENNReal.coe_mul, mul_assoc, enorm_eq_nnnorm]

/-- Let `d` be weights on the indices of `V'` that change sign under the string reversal of `Y'`.
Take rational matrices modulo `Y.nonnegMaps d`, the ones whose entry `(b, a)` vanishes whenever
`d b` is less than the grade of `a`. (a) The constant terms `Y.constTerm d f` along maps of positive
degree, taken at representatives of these classes, sum to `f 0`; (b) there is a constant `M` such
that for every `f` the sum of their norms is at most `M * ‖f‖`. This corollary joins
`hasSum_constTerm_out` and `exists_tsum_enorm_constTerm_le`. -/
lemma hasSum_constTerm (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) :
    -- (a)
    HasSum (fun x : ratMatrices E ι' ι ⧸ Y.nonnegMaps d ↦ Y.constTerm d f x.out) (f 0) ∧
    -- (b)
    ∃ M : NNReal, ∀ f : 𝒮 (V.hom V'),
      ∑' x : ratMatrices E ι' ι ⧸ Y.nonnegMaps d, ‖Y.constTerm d f x.out‖ₑ ≤ M * ‖f‖ₑ :=
  ⟨hasSum_constTerm_out hd, exists_tsum_enorm_constTerm_le hd⟩

variable (Y) in
/-- The set `𝒞` of classes whose chosen representative agrees with `T = Y.stringMap Y'`
(`New.Grading.AgreesWithStringMap`). For `d ≤ Y'.gradeOf ⊔ 0` any representative may be used
(`agreesWithStringMap_congr_rat`). -/
def agreeingClasses (Y' : Grading V' N X' (s - 1)) (d : ι' → ℤ) :
    Set (ratMatrices E ι' ι ⧸ Y.nonnegMaps d) :=
  {w : ratMatrices E ι' ι ⧸ Y.nonnegMaps d | Y.AgreesWithStringMap Y' w.out}

/-- For weights `d ≤ Y'.gradeOf ⊔ 0` odd under the string reversal of `Y'`, take the classes of
rational maps modulo `Y.nonnegMaps d` (entry `(b, a)` zero when `d b < Y.gradeOf a`) that agree with
`T = Y.stringMap Y'`. The constant terms `Y.constTerm d f` at these classes add up to a Fourier
coefficient that does not depend on `d`: a mean over adelic maps `v : V' → V` modulo rational ones.
With `y` the map that keeps the entries `(a, b)` of `v` with `0 ⊔ Y'.gradeOf b < Y.gradeOf a`, the
function averaged is the value at `0` of the translate of `f` by the adjoint of `y`, divided by
`ψ (j tr (y T))`, where `ψ = stdAddChar E` and `j = WeilData.j`. -/
lemma tsum_constTerm_agreesWithStringMap (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    (hd_le : d ≤ Y'.gradeOf ⊔ 0) :
    ∑' x : Y.agreeingClasses Y' d,
        Y.constTerm d f (x : ratMatrices E ι' ι ⧸ Y.nonnegMaps d).out =
      quotMean (ratMatrices E ι ι') fun v : Matrix ι ι' (𝔸 E) ↦
        let y : Matrix ι ι' (𝔸 E) :=
          of fun (a : ι) (b : ι') ↦ if 0 ⊔ Y'.gradeOf b < Y.gradeOf a then v a b else 0
        homHeisenbergOp (V'.formAdjoint V y) f 0 /
          stdAddChar E (toAdele j * (y * Y.stringMap Y').trace) := by
  -- Expand the integrand as a sum of constant terms (`hasSum_constTerm_out`). The term at the
  -- class `x` varies by the character of index `ξ x`, so the mean keeps the classes with `ξ x = 0`
  -- (`tsum_coeff_eq_quotMean`). `r x` is the matrix over `E` of `x - Y.stringMap Y'`, and `ξ x`
  -- keeps, times `j`, the entries at which `Y.AgreesWithStringMap Y'` asks for equality.
  have sub_rat (x : ratMatrices E ι' ι) (b : ι') (a : ι) :
      ∃ c : E, toAdele c = x.1 b a - Y.stringMap Y' b a :=
    mem_ratMatrices.1 (sub_mem x.2 ⟨_, rfl⟩) b a
  choose r hr using sub_rat
  let ξ (x : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) : Matrix ι' ι E :=
    of fun b a ↦ j * if 0 ⊔ Y'.gradeOf b < Y.gradeOf a then r x.out b a else 0
  have ξ_eq_zero (x : ratMatrices E ι' ι ⧸ Y.nonnegMaps d) :
      ξ x = 0 ↔ x ∈ Y.agreeingClasses Y' d := by
    -- `toAdele` is injective and `j` is not zero.
    have r_eq_zero (b : ι') (a : ι) : r x.out b a = 0 ↔ x.out.1 b a = Y.stringMap Y' b a := by
      rw [← map_eq_zero (toAdele (E := E)), hr, sub_eq_zero]
    simp [ξ, ← ext_iff, agreeingClasses, j_ne_zero, r_eq_zero]
  rw [isDualFamily_ratMatrices.tsum_coeff_eq_quotMean ξ ξ_eq_zero
    (Y.hasSum_constTerm_out hd).summable]
  refine congrArg (quotMean _) (funext fun v ↦ Eq.symm ?_)
  dsimp only
  set y : Matrix ι ι' (𝔸 E) :=
    of fun a b ↦ if 0 ⊔ Y'.gradeOf b < Y.gradeOf a then v a b else 0 with hy
  -- By `hd` and `hd_le` the adjoint of `y` has positive degree.
  have y_deg : HasDegreeGe d Y.gradeOf 1 (V'.formAdjoint V y) := fun b a hba ↦ by
    -- The adjoint moves an entry of `y` to opposite grades on both sides.
    have h_drop : ¬0 ⊔ Y'.gradeOf (Y'.stringReversal b) < Y.gradeOf (Y.stringReversal a) := by
      have h_le : d (Y'.stringReversal b) ≤ Y'.gradeOf (Y'.stringReversal b) ⊔ 0 := hd_le _
      rw [hd, gradeOf_stringReversal] at h_le
      rw [gradeOf_stringReversal, gradeOf_stringReversal]
      omega
    rw [Y'.formAdjoint_apply Y, hy, Matrix.of_apply, ite_eq_right h_drop, star_zero, mul_zero, zero_mul]
  -- So translating by it changes the constant term only by the commutator of two translations.
  have swap (w : Matrix ι' ι (𝔸 E)) : Y.constTerm d (homHeisenbergOp (V'.formAdjoint V y) f) w =
      stdAddChar E (toAdele j * (y * w).trace) * Y.constTerm d f w := by
    have shift : Y.constTerm d (homHeisenbergOp w f) (V'.formAdjoint V y) = Y.constTerm d f w := by
      rw [Y.constTerm_eq_homBicharacter_mul hd 0 _ (by simpa [HasDegreeGe] using y_deg)]
      simp [constTerm, homBicharacter_eq]
    have commutator : V.homBicharacter V' w (V'.formAdjoint V y) ^ 2 =
        stdAddChar E (toAdele j * (y * w).trace) := by
      rw [homBicharacter_eq, formAdjoint_formAdjoint, sq, ← coe_mul, ← AddChar.map_add_eq_mul,
        ← add_mul, ← map_add, add_halves]
    rw [constTerm, rho_swap, commutator, ← shift]
    simp only [Space.smul_apply, quotMean_const_mul, constTerm]
  -- Expand the value at the origin of the translate of `f`, and compare term by term.
  rw [← (Y.hasSum_constTerm_out hd (f := homHeisenbergOp (V'.formAdjoint V y) f)).tsum_eq,
    ← tsum_div_const]
  refine tsum_congr fun x ↦ ?_
  have trace_eq : toAdele j * (y * x.out.1).trace - toAdele j * (y * Y.stringMap Y').trace =
      ((ξ x).map toAdele * v).trace := by
    rw [← mul_sub, ← trace_sub, ← Matrix.mul_sub, trace_mul_comm]
    simp [trace, Matrix.mul_apply, ξ, hy, hr, apply_ite, Finset.mul_sum, mul_assoc]
  rw [swap, mul_div_right_comm, ← coe_div, ← AddChar.map_sub_eq_div, trace_eq]

omit [Fintype X] in
/-- Let the frame of the splitting `D` of `Hom (V, V')` consist of the coordinate vectors of
positive degree. If translation by `(γ, δ)` does not change the zero term at the origin, then in the
translate of `f` by `(γ g, δ h)` the constant term at `w` is that of the translate by `(g, h)` at
`δ⁻¹ w γ`, all written in rational coordinates. -/
lemma constTerm_mul_of_zeroTerm_eq {n₀ : Type} [Fintype n₀] [DecidableEq n₀] {t₀ : n₀ → ℤˣ}
    {U : Space E n₀ t₀} (D : (V.hom V').Splitting U {r // 0 < Y.mapDegree d r})
    (hD : D.k = inclMatrix E val) {γ : G E ε} {δ : G E ε'}
    (h_zero : ∀ Ψ : 𝒮 (V.hom V'), D.zeroTerm (twistedPairWeil α (γ, δ) Ψ) 0 = D.zeroTerm Ψ 0)
    (g : G E ε) (h : G E ε') (w : Matrix ι' ι (𝔸 E)) :
    Y.constTerm d (twistedPairWeil α (γ * g, δ * h) f) w =
      Y.constTerm d (twistedPairWeil α (g, h) f)
        (V'.ratCoordMatrix δ⁻¹ * (w * V.ratCoordMatrix γ)) := by
  -- Both constant terms are zero terms at the origin, and `(γ, δ)` moves the Heisenberg operator of
  -- `w' = δ⁻¹ w γ` to that of `w`.
  set w' : Matrix ι' ι (𝔸 E) := V'.ratCoordMatrix δ⁻¹ * (w * V.ratCoordMatrix γ) with hw'
  set Ψ : 𝒮 (V.hom V') := twistedPairWeil α (g, h) f with hΨ
  have h_subst : V'.ratCoordMatrix δ * w' * V.ratCoordMatrix γ⁻¹ = w := by
    simp [hw', ← Matrix.mul_assoc, ← map_mul, w.mul_assoc]
  have h_move : homHeisenbergOp w (twistedPairWeil α (γ * g, δ * h) f) =
      twistedPairWeil α (γ, δ) (homHeisenbergOp w' Ψ) := by
    rw [pairWeil_homHeisenbergOp, h_subst, hΨ, rep_apply_apply, Prod.mk_mul_mk γ g δ h]
  rw [constTerm_eq_theta_zeroTerm D hD, constTerm_eq_theta_zeroTerm D hD, h_move]
  exact h_zero (homHeisenbergOp w' Ψ)

/-- Substitution law of the constant term for rational points. Let the weights `d` on `V'` be odd
under the string reversal of `Y'`, let `γ` be a rational point of the Bessel group of `Y` and `δ`
one of `V'.ratParabolic d`, that is, `δ` rational and, in rational coordinates, not lowering the
weights `d`. In the translate of `f` by `(γ g, δ h)` the constant term at `w` is that of the
translate by `(g, h)` at `δ⁻¹ w γ`, all written in rational coordinates. -/
lemma constTerm_mul_of_mem_ratBessel (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    {γ : G E ε} {δ : G E ε'} (hγ : γ ∈ Y.ratBessel) (hδ : δ ∈ V'.ratParabolic d)
    (g : G E ε) (h : G E ε') (w : Matrix ι' ι (𝔸 E)) :
    Y.constTerm d (twistedPairWeil α (γ * g, δ * h) f) w =
      Y.constTerm d (twistedPairWeil α (g, h) f)
        (V'.ratCoordMatrix δ⁻¹ * (w * V.ratCoordMatrix γ)) := by
  obtain ⟨m, s₀, U, D, h_frame⟩ := Y.exists_splitting_k_eq_inclMatrix hd
  refine constTerm_mul_of_zeroTerm_eq D h_frame (fun Ψ ↦ ?_) g h w
  -- The substitution has a rational matrix `c` that keeps the maps of positive degree, so it is a
  -- rational change of variable in the mean.
  obtain ⟨c, hc⟩ :=
    ratCoordMatrix_mem_ratMatrices (G.onHom_mem_Gamma _ _ (inv_mem hγ).1 (inv_mem hδ).1)
  have δ_tri : (V'.ratCoordMatrix δ⁻¹).BlockTriangular (-d ·) := (inv_mem hδ).2
  have h_block (i l : ι' × ι) (hi : Y.mapDegree d i < 1) (hl : 0 < Y.mapDegree d l) :
      (V.hom V').ratCoordMatrix (G.onHom (γ⁻¹, δ⁻¹)) i l = 0 := by
    obtain h_lt | h_lt : d i.1 < d l.1 ∨ Y.gradeOf l.2 < Y.gradeOf i.2 := by lia
    · simp [δ_tri (show -d l.1 < -d i.1 by lia)]
    · simp [Y.hasDegreeGe_zero_of_mem_besselGroup hγ.2 l.2 i.2 (by lia)]
  -- `cpos` is the block of `c` on the coordinates of positive degree.
  let cpos : Matrix {r // 0 < Y.mapDegree d r} {r // 0 < Y.mapDegree d r} (𝔸 E) :=
    (c.toSquareBlockProp (0 < Y.mapDegree d ·)).map toAdele
  have h_acts : D.ActsOnFrame (G.onHom (γ⁻¹, δ⁻¹)) cpos := by
    convert actsOnFrame_submatrix_ratCoordMatrix D h_frame h_block
    rw [← hc]
    rfl
  have h_mean : (quotMean (ratVectors E _) fun v ↦ Ψ (D.kAdelic *ᵥ (cpos *ᵥ v))) =
      quotMean (ratVectors E _) fun v ↦ Ψ (D.kAdelic *ᵥ v) := by
    simpa using quotMean_comp _ (toLin' cpos).toAddMonoidHom (D.isContPeriodic_along_k Ψ 0)
      (map_mulVec_mem_ratVectors _) (mulVec_surjective_iff_isUnit.2 h_acts.isUnit)
  simpa [D.zeroTerm_apply, ← h_acts, pairWeil_of_mem_Gamma _ _ _ _ hγ.1 hδ.1] using h_mean

omit [Fintype X] [WeilData E] in
/-- If `γ` is unipotent for the grading `Y` and `δ - 1` raises the weights `d` by at least one, then
the substitution `w ↦ δ w γ⁻¹` on `Hom (V, V')` is `1` plus a map that raises the degree by at least
one. -/
lemma hasDegreeGe_ratCoordMatrix_onHom_sub_one {γ : G E ε} {δ : G E ε'} (hγ : γ ∈ Y.unipotent)
    (hδ : HasDegreeGe d d 1 (V'.ratCoordMatrix δ - 1)) :
    HasDegreeGe (Y.mapDegree d) (Y.mapDegree d) 1
      ((V.hom V').ratCoordMatrix (G.onHom (γ, δ)) - 1) := by
  intro i l hil
  have δ_eq (h_le : d i.1 ≤ d l.1) :
      V'.ratCoordMatrix δ i.1 l.1 = (1 : Matrix ι' ι' (𝔸 E)) i.1 l.1 :=
    sub_eq_zero.1 (hδ i.1 l.1 (Int.lt_add_one_of_le h_le))
  have γ_eq (h_le : Y.gradeOf l.2 ≤ Y.gradeOf i.2) :
      V.ratCoordMatrix γ⁻¹ l.2 i.2 = (1 : Matrix ι ι (𝔸 E)) l.2 i.2 :=
    sub_eq_zero.1 (Y.mem_unipotent.1 (inv_mem hγ) l.2 i.2 (Int.lt_add_one_of_le h_le))
  suffices h_entry : V'.ratCoordMatrix δ i.1 l.1 * V.ratCoordMatrix γ⁻¹ l.2 i.2 =
      (1 : Matrix ι' ι' (𝔸 E)) i.1 l.1 * (1 : Matrix ι ι (𝔸 E)) l.2 i.2 by
    rw [ratCoordMatrix_onHom, ← one_kronecker_one, ← transpose_one (n := ι)]
    exact sub_eq_zero.2 h_entry
  -- Either both factors are entries of the identity, or one of them is off the diagonal and zero.
  obtain ⟨h_target, h_source⟩ | h_target | h_source :
      d i.1 ≤ d l.1 ∧ Y.gradeOf l.2 ≤ Y.gradeOf i.2 ∨ d i.1 < d l.1 ∨
        Y.gradeOf l.2 < Y.gradeOf i.2 := by
    lia
  · rw [δ_eq h_target, γ_eq h_source]
  · rw [δ_eq h_target.le, one_apply_ne (ne_of_apply_ne d h_target.ne), zero_mul, zero_mul]
  · rw [γ_eq h_source.le, one_apply_ne (ne_of_apply_ne Y.gradeOf h_source.ne), mul_zero, mul_zero]

/-- Substitution law of the constant term for unipotent points. Let the weights `d` on `V'` be odd
under the string reversal of `Y'`, let `γ` be unipotent for the grading `Y`, and let `δ - 1` raise
the weights `d` by at least one. In the translate of `f` by `(γ g, δ h)` the constant term at `w`
is that of the translate by `(g, h)` at `δ⁻¹ w γ`, all written in rational coordinates. -/
lemma constTerm_mul_of_mem_unipotent (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    {γ : G E ε} {δ : G E ε'} (hγ : γ ∈ Y.unipotent)
    (hδ : HasDegreeGe d d 1 (V'.ratCoordMatrix δ - 1))
    (g : G E ε) (h : G E ε') (w : Matrix ι' ι (𝔸 E)) :
    Y.constTerm d (twistedPairWeil α (γ * g, δ * h) f) w =
      Y.constTerm d (twistedPairWeil α (g, h) f)
        (V'.ratCoordMatrix δ⁻¹ * (w * V.ratCoordMatrix γ)) := by
  obtain ⟨m, s₀, U, D, h_frame⟩ := Y.exists_splitting_k_eq_inclMatrix hd
  refine constTerm_mul_of_zeroTerm_eq D h_frame (fun Ψ ↦ ?_) g h w
  -- The substitution `M` is `1` plus a map that raises the degree.
  set M : Matrix (ι' × ι) (ι' × ι) (𝔸 E) := (V.hom V').ratCoordMatrix (G.onHom (γ, δ))
  have M_unip : HasDegreeGe (Y.mapDegree d) (Y.mapDegree d) 1 (M - 1) :=
    hasDegreeGe_ratCoordMatrix_onHom_sub_one hγ hδ
  -- The image of `D.i` has no entries of negative degree, so `M` fixes it modulo positive degree.
  have i_deg : HasDegreeGe (Y.mapDegree d) 0 0 (D.i.map toAdele) := by
    have h_neg : diagonal (fun r ↦ if Y.mapDegree d r < 0 then (1 : E) else 0) * D.i = 0 := by
      rw [← J_inv_mul_k_mul_eq_diagonal hd D h_frame]
      simp [Matrix.mul_assoc]
    simpa [HasDegreeGe, ← ext_iff] using h_neg
  have M_fixes_i : HasDegreeGe (Y.mapDegree d) 0 1
      (M * D.i.map toAdele - D.i.map toAdele * U.ratCoordMatrix 1) := by
    simpa [Matrix.sub_mul] using M_unip.mul i_deg (add_zero 1).ge
  -- So `M` preserves the span of `D.k` and induces `1` on `U` (`zeroTerm_omega_of_inclMatrix`);
  -- all determinants, hence all character values, are `1`.
  have h_omega : D.zeroTerm ((V.hom V').ω (G.onHom (γ, δ)) Ψ) = D.zeroTerm Ψ := by
    simpa [det_eq_one_of_hasDegreeGe_one M_unip] using zeroTerm_omega_of_inclMatrix D h_frame
      (fun _ _ _ ↦ sub_self _) (fun a b hab ↦ M_unip a b (by simp at hab ⊢; omega))
      (det_ratCoordMatrix _) M_fixes_i Ψ
  simp [pairWeil_apply, det_eq_one_of_hasDegreeGe_one hδ,
    det_eq_one_of_hasDegreeGe_one (Y.mem_unipotent.1 hγ), h_omega]

/-- Substitution law of the constant term along weights `d` on `V'` that are odd under the string
reversal of `Y'`. Let `(γ, δ)` be of one of two kinds: rational (`γ` a rational point of the Bessel
group of `Y`, `δ` one of the parabolic subgroup of `d`) or unipotent (`γ` for the grading `Y`, `δ`
for the weights `d`). In the translate of `f` by `(γ g, δ h)` the constant term at `w` is that of
the translate by `(g, h)` at `δ⁻¹ w γ`, all written in rational coordinates. This corollary joins
`constTerm_mul_of_mem_ratBessel` and `constTerm_mul_of_mem_unipotent`. -/
lemma constTerm_mul (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b) {γ : G E ε} {δ : G E ε'}
    (h_rat_or_unip : (γ ∈ Y.ratBessel ∧ δ ∈ V'.ratParabolic d) ∨
      (γ ∈ Y.unipotent ∧ HasDegreeGe d d 1 (V'.ratCoordMatrix δ - 1)))
    (g : G E ε) (h : G E ε') (w : Matrix ι' ι (𝔸 E)) :
    Y.constTerm d (twistedPairWeil α (γ * g, δ * h) f) w =
      Y.constTerm d (twistedPairWeil α (g, h) f)
        (V'.ratCoordMatrix δ⁻¹ * (w * V.ratCoordMatrix γ)) := by
  obtain ⟨hγ, hδ⟩ | ⟨hγ, hδ⟩ := h_rat_or_unip
  · exact constTerm_mul_of_mem_ratBessel hd hγ hδ g h w
  · exact constTerm_mul_of_mem_unipotent hd hγ hδ g h w

/-- Let `W` be equivariant, let `d` be weights odd under the string reversal of `Y'`, and let `u` be
an element of the Bessel group of `Y` that raises grades by at least `2` and is such that `w u - w`
has positive degree. Then `W (u r)` times the constant term `Y.constTerm d` at `w` of the twisted
Weil translate of `f` by `(u r, h)` equals `β(T u, T) / β(w u, w)` times `W r` times the same
constant term for `(r, h)`. Here `T = Y.stringMap Y'` and `β = V.homBicharacter V'`. -/
lemma IsEquivariant.unipotent_mul_constTerm (hd : ∀ b : ι', d (Y'.stringReversal b) = -d b)
    (hW : Y.IsEquivariant W) {u : Y.besselGroup} {w : Matrix ι' ι (𝔸 E)}
    (hu_deg : HasDegreeGe Y.gradeOf Y.gradeOf 2 (V.ratCoordMatrix u - 1))
    (hw_deg : HasDegreeGe d Y.gradeOf 1 (w * (V.ratCoordMatrix u - 1)))
    (r : Y.besselGroup) (h : G E ε') :
    W (u * r) * Y.constTerm d (twistedPairWeil α (u.1 * r.1, h) f) w =
      V.homBicharacter V' (Y.stringMap Y' * V.ratCoordMatrix u) (Y.stringMap Y') /
        V.homBicharacter V' (w * V.ratCoordMatrix u) w *
          (W r * Y.constTerm d (twistedPairWeil α (r.1, h) f) w) := by
  -- For `W` the factor is `Y.unipotentChar u = β(T u, T)`, as `Y.shift = T† T`.
  have h_char : W (u * r) =
      V.homBicharacter V' (Y.stringMap Y' * V.ratCoordMatrix u) (Y.stringMap Y') * W r := by
    rw [hW.unipotent_mul u hu_deg, homBicharacter_eq, ← Matrix.mul_assoc,
      Y.formAdjoint_stringMap_mul_stringMap_eq_shift, unipotentChar]
  -- In the constant term, `u` replaces `w` by `w u`, and we return to `w` at the cost of a phase.
  have hu : u.1 ∈ Y.unipotent := Y.mem_unipotent.2 fun a b hab ↦ hu_deg a b (by omega)
  set f' : 𝒮 (V.hom V') := twistedPairWeil α (r.1, h) f
  have h_move : Y.constTerm d (twistedPairWeil α (u.1 * r.1, h) f) w =
      Y.constTerm d f' (w * V.ratCoordMatrix u) := by
    simpa using constTerm_mul_of_mem_unipotent hd (δ := 1) hu (by simp [HasDegreeGe]) r.1 h w
  have h_back : Y.constTerm d f' w =
      V.homBicharacter V' (w * V.ratCoordMatrix u) w * Y.constTerm d f' (w * V.ratCoordMatrix u) :=
    Y.constTerm_eq_homBicharacter_mul hd _ w (by simpa [Matrix.mul_sub] using hw_deg)
  simp [h_char, h_move, h_back, homBicharacter_eq, field]

/-! ### The unfolded function -/

/-- For `s' = s - 1` the constant term at the string map `T`, for the weights `Y'.gradeOf`, is left
invariant under the rational points of both Bessel subgroups. -/
lemma constTermAtStringMap_rat_mul (γ : Y.ratBessel) (δ : Y'.ratBessel) (g : G E ε) (h : G E ε') :
    Y.constTermAtStringMap Y' α f (γ * g) (δ * h) = Y.constTermAtStringMap Y' α f g h := by
  obtain ⟨γ, hγ_rat, hγ_bessel⟩ := γ
  obtain ⟨δ, hδ_rat, hδ_bessel⟩ := δ
  have δ_parab : δ ∈ V'.ratParabolic Y'.gradeOf :=
    ⟨hδ_rat, fun b ↦ by simpa using hasDegreeGe_zero_of_mem_besselGroup _ hδ_bessel b⟩
  -- Substitution moves `T` to the rational point `δ⁻¹ T γ`, which is `T` modulo degree `≥ 0`.
  let T : ratMatrices E ι' ι := ⟨Y.stringMap Y', _, rfl⟩
  let T' : ratMatrices E ι' ι := ⟨V'.ratCoordMatrix δ⁻¹ * (T.1 * V.ratCoordMatrix γ),
    mul_mem_ratMatrices hγ_rat (inv_mem hδ_rat) T.2⟩
  have same_class : (T' : ratMatrices E ι' ι ⧸ Y.nonnegMaps Y'.gradeOf) = T :=
    eq_iff_sub_mem.2 (Y.hasDegreeGe_zero_mul_stringMap_mul_sub hγ_bessel (inv_mem hδ_bessel))
  calc
    _ = Y.constTerm Y'.gradeOf (twistedPairWeil α (g, h) f) T' :=
      constTerm_mul_of_mem_ratBessel Y'.gradeOf_stringReversal ⟨hγ_rat, hγ_bessel⟩ δ_parab g h _
    _ = _ := Y.constTerm_congr_rat Y'.gradeOf_stringReversal T' T same_class

/-- Let `Y` grade `V` with a string of length `s`, and let `Y'` grade `V'` with a string of length
`s - 1`. Suppose `W` on the Bessel group of `Y` is equivariant: it is continuous, left invariant
under rational points, and transforms by the generic character `Y.unipotentChar` under elements
raising grades by at least `2`. Then `Y.unfoldStep Y' α f W` is continuous; this is the function
`h ↦ ∫ W r * Y.constTermAtStringMap Y' α f r h dr` on the unitary group of `V'`, integrated over the
Bessel group of `Y` modulo its rational points. -/
lemma continuous_unfoldStep (hW : Y.IsEquivariant W) : Continuous (Y.unfoldStep Y' α f W) := by
  -- `Y.unfoldStep Y' α f W h` is a fixed bounded functional, the strong integral of `F`, applied to
  -- `ω(1, h) f`.
  obtain ⟨m, s₀, U, D, h_frame⟩ := Y.exists_splitting_k_eq_inclMatrix Y'.gradeOf_stringReversal
  have const_eq (Ψ : 𝒮 (V.hom V')) (w : Matrix ι' ι (𝔸 E)) :
      Y.constTerm Y'.gradeOf Ψ w = U.θ (D.zeroTerm (homHeisenbergOp w Ψ)) :=
    constTerm_eq_theta_zeroTerm D h_frame Ψ w
  have W_cont : Continuous W := hW.continuous
  let F (r : Y.besselGroup) : 𝒮 (V.hom V') →L[ℂ] ℂ :=
    W r • U.θ ∘L D.zeroTerm ∘L homHeisenbergOp (Y.stringMap Y') ∘L twistedPairWeil α (r.1, 1)
  have F_cont (Ψ : 𝒮 (V.hom V')) : Continuous (F · Ψ) := by
    simp only [F, _root_.smul_apply, ContinuousLinearMap.comp_apply]
    fun_prop
  have F_int (Ψ : 𝒮 (V.hom V')) : Integrable (F · Ψ) Y.besselMeasure :=
    integrable_of_isCocompact Y.isCocompact_ratBessel (F_cont Ψ) fun γ hγ r ↦ by
      simp [F, ← const_eq, hW.rat_mul γ hγ.1, ← constTermAtStringMap_rat_mul ⟨_, hγ⟩ 1 r.1]
  have unfold_eq (h : G E ε') :
      strongIntegral Y.besselMeasure F (twistedPairWeil α (1, h) f) = Y.unfoldStep Y' α f W h := by
    simp [strongIntegral_apply _ _ F_int, F, unfoldStep, const_eq, rep_apply_apply]
  exact .congr (by fun_prop) unfold_eq

/-- One unfolding step leaves the function `Y.unfoldStep Y' α f W` on U(V′)(𝔸), which is
`h ↦ ∫ W(r) * Y.constTermAtStringMap Y' α f r h dr` over the Bessel group of `Y` modulo its rational
points. This function is left invariant under the rational points of the Bessel group of `Y'`. -/
lemma unfoldStep_rat_mul : Y'.ratBessel.FixesLeft (Y.unfoldStep Y' α f W) := fun γ hγ h ↦ by
  simp [unfoldStep, ← constTermAtStringMap_rat_mul 1 ⟨_, hγ⟩ _ h]

/-- Let `Y` grade `V` with a string of length `s`, and let `Y'` grade `V'` with a string of length
`s - 1`. Suppose `W` on the Bessel group of `Y` is equivariant, meaning continuous, left invariant
under rational points, and transforming by the generic character under elements raising grades by at
least `2`. Suppose also that the constants `Y'.genericConst` and `Y.genericConst` defining the
generic characters of the two gradings are equal. Then for each `h` in the unitary group of `V'`,
the function `γ ↦ Y.unfoldStep Y' α f W (γ * h)` on the Bessel group of `Y'` is equivariant for
`Y'`, where `Y.unfoldStep Y' α f W` is `h ↦ ∫ W r * Y.constTermAtStringMap Y' α f r h dr` over the
Bessel group of `Y` modulo its rational points. -/
lemma isEquivariant_unfoldStep (hW : Y.IsEquivariant W) (hc : Y'.genericConst = Y.genericConst)
    (h : G E ε') :
    Y'.IsEquivariant fun γ : Y'.besselGroup ↦ Y.unfoldStep Y' α f W (γ * h) := by
  have hd : ∀ b : ι', Y'.gradeOf (Y'.stringReversal b) = -Y'.gradeOf b :=
    Y'.gradeOf_stringReversal
  refine ⟨(continuous_unfoldStep hW).comp (by fun_prop), fun γ hγ r ↦ ?_, fun u u_deg r ↦ ?_⟩
  · simpa [mul_assoc] using unfoldStep_rat_mul γ.1 ⟨hγ, γ.2⟩ (r * h)
  -- Move `T` to `u T` at the cost of a phase; `u` acting on the target moves it back.
  have T_deg : HasDegreeGe Y'.gradeOf Y.gradeOf 1
      (V'.ratCoordMatrix u * Y.stringMap Y' - Y.stringMap Y') := by
    simpa [Matrix.sub_mul] using u_deg.mul Y.hasDegreeGe_neg_one_stringMap (e := 1) (by omega)
  have phase (g : G E ε) (h' : G E ε') :
      Y.constTermAtStringMap Y' α f g (u * h') = Y'.unipotentChar u * Y.constTermAtStringMap Y' α f
        g h' := by
    rw [constTermAtStringMap, constTerm_eq_homBicharacter_mul hd _ _ T_deg, ← one_mul g,
      constTerm_mul_of_mem_unipotent hd (δ := u) (one_mem _) fun a b hab ↦ u_deg a b (by omega)]
    -- The phase is `Y'.unipotentChar u`, since `T T† = Y'.shift` for equal constants.
    simp [unipotentChar, homBicharacter_eq, ← Y.stringMap_mul_formAdjoint_stringMap_eq_shift hc,
      ← Matrix.mul_assoc, ← map_mul, trace_mul_comm _ (Y.stringMap Y'), field]
  simp only [unfoldStep, Subgroup.coe_mul, mul_assoc, phase, mul_left_comm (W _),
    integral_const_mul]

end Grading

end New

end

end GrhPort0

-- New.UpperBound.Seesaw.EdgePairEvaluation
section GrhPort1

/-!
# Finite zero terms and the evaluation of pairs of edges in the tower of spaces `Y_k`

For a splitting `D` of a hermitian space `V`, the zero term `D.zeroTerm` along its isotropic frame
is split into a real and a finite part, `New.Seesaw.zeroTermFin D`. For spaces presented by
`New.Grading` as a definite part plus a string of basis vectors, the part of grade zero gives
splittings. On `V⁻ ⊕ V''` this leads to a splitting down to `Hom (X', X⁻ ⊕ X'')` and an evaluation
of finite data, and both are equivariant for `New.Seesaw.tripleWeil`. This evaluation is then
applied to the tower `New.Data.spaceY k`, `k ≤ m = 2 ϱ + 2`, two lifts at a time; here `m` and `ϱ`
are the natural numbers `New.Data.m` and `New.Data.ϱ`.

## Main definitions and results

Throughout, a *string* of a grading is the block of basis vectors outside the definite part, and
`DoubleLiftData` records two successive steps `Y → Y' → Y''` where the first step makes the string
one shorter and the second, unless the string is already empty, makes it shorter by one.

* `New.Seesaw.zeroTermFin`: the finite part of the zero term. It obeys the law of the zero term for
  finite points of the parabolic subgroup (`New.Seesaw.zeroTermFin_omega`) and is not zero at the
  vacuum (`New.Seesaw.zeroTermFin_vacElem_ne_zero`).
* `New.Seesaw.GradeZeroPart`, `New.Seesaw.GradeZeroPart.splitting`: the part of grade zero, and the
  splitting it gives.
* `New.Seesaw.DoubleLiftData`: the part of grade zero of `V⁻ ⊕ V''` is `X⁻ ⊕ X''` plus hyperbolic
  planes. `New.Seesaw.middleDoubleLift` (one plane) and `New.Seesaw.lastDoubleLift` (none) are the
  two instances.
* `New.Seesaw.DoubleLiftData.splitting`, `New.Seesaw.DoubleLiftData.finEval`: the splitting down to
  `Hom (X', X⁻ ⊕ X'')` and the evaluation of finite data.
  `New.Seesaw.DoubleLiftData.zeroTerm_splitting_tripleWeil` and
  `New.Seesaw.DoubleLiftData.finEval_arrowProduct_equivariant` show that both are equivariant.
* `New.Data.doubleLiftEvalY`: the evaluation of the pair `Y_{2i} → Y_{2i+1} → Y_{2i+2}`, by
  `New.Seesaw.middleDoubleLift` for `i < ϱ` and `New.Seesaw.lastDoubleLift` for `i = ϱ`.
* `New.Data.translatedPointDatumY`, `New.Data.evaluatedDatum`: the data `New.Data.pointDatumY` moved
  by finite adelic points of the unitary groups, and their evaluation.

Notions from other files:
* `New.Space E n s`: a hermitian space with a point, given by a matrix `J` over `E` and `x` in
  `GL_n(𝔸)` with `xᴴ J x` equal to `diag s` at the infinite places and `1` at the finite places.
  `𝒮 V` is its space of data, with the Weil operators `V.ω g` and the Heisenberg operators `V.ϱ y`.
* `New.Space.Splitting`: dual isotropic frames `l`, `k` with columns indexed by `p` and an isometry
  `i : V₀ → V` onto their orthogonal complement.
* `New.Space.Splitting.zeroTerm`: the bounded map `𝒮 V → 𝒮 V₀` that sends `f` to the function whose
  value at `y` is the mean of `f (i y + k b)` over `b` in `𝔸 ^ p` modulo `E ^ p`.
* `New.Space.finHeisenbergOp`: the Heisenberg operator of a finite adelic vector `x` on `𝒮 V`; it
  translates by `α x`, with `α` the finite idele of `New.WeilData`.
* `New.Data.spaceY`: the hermitian space `Y_k` with its adelic frame, chosen as in
  `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See `Lib.Weil.MixedModel.ZeroTerm` for
sources.
-/

noncomputable section

namespace New.Seesaw

/-!
## The finite part of the zero term and the support of its translates

* `New.Seesaw.zeroTermFin_mem_finitePart`, `New.Seesaw.exists_zeroTerm_rho_integrated_eq`:
  `zeroTermFin D` preserves the finite parts and computes `D.zeroTerm` on pure tensors.
* `New.Seesaw.exists_zeroTermFin_finHeisenbergOp_add`: its values on the finite translates of the
  vacuum.
* `New.Seesaw.mem_zeroTermLattice_iff_selfDualAddChar`,
  `New.Seesaw.exists_zeroTermFin_vacElem_eq_sum`: the lattice `New.Seesaw.zeroTermLattice D` is
  unimodular, and the value at the vacuum is a multiple of a sum of translates of the vacuum by
  vectors of this lattice.

`V.integrated v f` is the tensor of a real Fock vector `v` with `f`, `V.finHeisenbergOp x` the
Heisenberg operator of a finite adelic vector `x`, `V.finitePart` the span of the
`V.finHeisenbergOp x`-translates of the vacuum, and `New.stdLattice` the standard lattice `Ô ^ n`.
-/

section FiniteZeroTerm

open Matrix Prod Space Splitting stdLattice Fock

variable {E n n₀ p : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n₀]
  [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : Space E n s}
  {V₀ : Space E n₀ s₀} [WeilData E]

/-- The finite part of the zero term along the splitting `D` of `V` over `V₀`. It is the map
`f ↦ D.zeroTerm (v ⊗ f)`, where `⊗` is `V.integrated` and `v` is the Fock vacuum moved by the real
part of a chosen point `g` of the unitary group with `D.IsAdapted g 1` (the frame of `D` moved by
`g⁻¹` is orthonormal at the infinite places and integral at the finite places). -/
@[local simp]
noncomputable def zeroTermFin (D : V.Splitting V₀ p) : 𝒮 V →L[ℂ] 𝒮 V₀ :=
  D.zeroTerm ∘L
    V.integrated (realWeil (blockU (D.exists_isAdapted_and_frame_eq 1).choose.1) Fock.vacVector)

/-- With `g` the adapted point chosen in the definition, `zeroTermFin D` undoes the finite part
`g.2` of `g`, projects on the real vacuum (`V.projReal`), applies the Weil operator `V.ω g` and
takes the zero term. -/
lemma zeroTermFin_eq (D : V.Splitting V₀ p) {g : G E s}
    (hg : g = (D.exists_isAdapted_and_frame_eq 1).choose) (f : 𝒮 V) :
    zeroTermFin D f = D.zeroTerm (V.ω g (V.projReal (V.ω (1, g⁻¹.2) f))) := by
  simp [zeroTermFin, hg, omega_integrated, rep_apply_apply, mk_one_one]

/-- Let `D` be a splitting of `V` over `V₀`: dual isotropic frames `k`, `l` with columns indexed by
`p` and an isometry of `V₀` onto their orthogonal complement. The finite part
`zeroTermFin D : 𝒮 V → 𝒮 V₀` of the zero term along `k` does not vanish on `V.finitePart`, the span
of the finite Heisenberg translates of the vacuum. -/
lemma exists_zeroTermFin_ne_zero (D : V.Splitting V₀ p) :
    ∃ f ∈ V.finitePart, zeroTermFin D f ≠ 0 := by
  -- At `ω (1, g_f) vacElem` it is the zero term of `ω g vacElem`, a nonzero multiple of the vacuum.
  set g : G E s := (D.exists_isAdapted_and_frame_eq 1).choose with hg_def
  have hg : D.IsAdapted g 1 := (D.exists_isAdapted_and_frame_eq 1).choose_spec.1
  obtain ⟨c, hc_ne, hc⟩ : ∃ c ≠ (0 : ℂ), ∀ x : p → 𝔸 E,
      D.slice x (V.ω g V.vacElem) = (c * ‖vacuumFn x‖ ^ 2) • V₀.vacElem := by
    simpa using hg.slice_omega_vacElem
  refine ⟨V.ω (1, g.2) V.vacElem, omega_mem_finitePart _ vacElem_mem_finitePart, fun h_zero ↦ ?_⟩
  have h_value : zeroTermFin D (V.ω (1, g.2) V.vacElem) = c • V₀.vacElem := by
    rw [zeroTermFin_eq D hg_def, rep_apply_apply, ← slice_zero]
    simp [mk_one_one, hc, vacuumFn]
  have h_vac : V₀.vacElem = 0 := (smul_eq_zero.1 (h_value.symm.trans h_zero)).resolve_left hc_ne
  simpa [h_vac] using V₀.dataInner_vacElem_vacElem

/-- The law of the zero term on the parabolic subgroup holds for its finite part and finite points:
if `g k = k a` for the isotropic frame `k` of `D`, with `det a = d`, and `g` acts on `V₀` as `g₀`,
then `zeroTermFin D` carries `ω g` to `(chiAdelic d)⁻¹ • ω g₀`. Here
`chiAdelic d = υ(d) |d| ^ (-1 / 2)`, with `υ` the splitting character of `New.WeilData` and `|d|`
the idele norm. This is a corollary of `New.Space.Splitting.zeroTerm_omega`. -/
lemma zeroTermFin_omega (D : V.Splitting V₀ p) {g : Gf E n} {g₀ : G E s₀} {a : Matrix p p (𝔸 E)}
    (hi : D.iCoord * (G.adeleMatrix (s := s) (1, g) * D.iAdelic) = g₀.adeleMatrix)
    (hk : D.ActsOnFrame (1, g) a) {d : (𝔸 E)ˣ} (hd : a.det = d.val) (f : 𝒮 V) :
    zeroTermFin D (V.ω (1, g) f) = (chiAdelic d)⁻¹ • V₀.ω g₀ (zeroTermFin D f) := by
  simp [zeroTermFin, ← D.zeroTerm_omega g₀ hi hk d hd, omega_integrated]

unseal finitePart in
/-- Let `D` be a splitting of `V` over `V₀`, with isotropic frame `k` indexed by `p`. The finite
part `zeroTermFin D : 𝒮 V → 𝒮 V₀` of the zero term along `k` sends `V.finitePart`, the span of the
finite Heisenberg translates of the vacuum, into `V₀.finitePart`. -/
lemma zeroTermFin_mem_finitePart (D : V.Splitting V₀ p) {f : 𝒮 V} (hf : f ∈ V.finitePart) :
    zeroTermFin D f ∈ V₀.finitePart := by
  -- For the adapted point `g`, the mixed model of `ω g vacElem` is a multiple of `vacElem`. So the
  -- zero term of `ω g` of a finite translate of `vacElem` is a multiple of such a translate.
  set g : G E s := (D.exists_isAdapted_and_frame_eq 1).choose with hg_def
  have hg : D.IsAdapted g 1 := (D.exists_isAdapted_and_frame_eq 1).choose_spec.1
  obtain ⟨c, -, hc⟩ := hg.slice_omega_vacElem
  have h_translate (x : n → 𝔸f E) :
      D.zeroTerm (V.ω g (V.finHeisenbergOp x V.vacElem)) ∈ V₀.finitePart := by
    simp only [finHeisenbergOp, _root_.smul_apply, map_smul, omega_rho, mulVec_finVec, ← slice_zero,
      isMixedLaw_slice, hc]
    exact Submodule.smul_mem _ _ <| Submodule.smul_mem _ _ <| Submodule.smul_mem _ _ <|
      rho_finVec_mem_finitePart _ vacElem_mem_finitePart
  have h_le : V.finitePart ≤ V₀.finitePart.comap (D.zeroTerm ∘L V.ω g).toLinearMap := by
    simpa [finitePart, Submodule.span_le, Set.range_subset_iff] using h_translate
  rw [zeroTermFin_eq D hg_def, projReal_eq_self_of_mem_finitePart (omega_mem_finitePart _ hf)]
  exact h_le (omega_mem_finitePart _ hf)

/-- Let `D` be a splitting of `V` over `V₀`. The zero term along the isotropic frame of `D` carries
a translated pure tensor to a pure tensor: for an adelic vector `y` and a real Fock vector `v` of
`V` there is a real Fock vector `v₀` of `V₀`, independent of `f`, such that the zero term of
`ϱ(y) (v ⊗ f)` is `v₀ ⊗ zeroTermFin D (ϱ_f(α⁻¹ y_f) f)`, where `ϱ_f` is `V.finHeisenbergOp`, `⊗` is
`integrated` and `α⁻¹ y_f` is `finCoord y`. -/
lemma exists_zeroTerm_rho_integrated_eq (D : V.Splitting V₀ p) (y : n → 𝔸 E)
    (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E s))) :
    ∃ v₀ : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E s₀)), ∀ f : 𝒮 V,
      D.zeroTerm (V.ϱ y (V.integrated v f)) =
        V₀.integrated v₀ (zeroTermFin D (V.finHeisenbergOp (finCoord y) f)) := by
  -- Move `ϱ y` into the real datum `w` and the finite datum, and write `integrated w f` as `ω g`
  -- of another pure tensor. As `g` is adapted, there is a bounded map `L` of Fock spaces
  -- such that the zero term of `ω g (integrated v f)` is `integrated (L v)` of the zero term of
  -- `ω g (projReal f)`.
  set g : G E s := (D.exists_isAdapted_and_frame_eq 1).choose with hg_def
  have hg : D.IsAdapted g 1 := (D.exists_isAdapted_and_frame_eq 1).choose_spec.1
  obtain ⟨w, hw⟩ := V.exists_rho_integrated_eq y v
  obtain ⟨L, -, hL⟩ := hg.exists_map_vacVector_apply_zero_omega_eq D.isMixedLaw_slice
  refine ⟨L (realWeil (blockU g⁻¹.1) w), fun f ↦ ?_⟩
  have h_integrated_eq_omega (f : 𝒮 V) :
      V.integrated w f = V.ω g (V.integrated (realWeil (blockU g⁻¹.1) w) (V.ω (1, g⁻¹.2) f)) := by
    rw [← V.omega_integrated]
    simp [rep_apply_apply]
  rw [hw, h_integrated_eq_omega, zeroTermFin_eq D hg_def, ← slice_zero, hL]

/-- Let `D` be a splitting of `V` over `V₀`, with isotropic frame `k`, dual frame `l` and embedding
`i` of `V₀`. In `D.finFrameVector g t a w b` the frame is moved by `g` and `t`; with both equal to
`1` and `a = 0` it is the vector `z = i w + k b`. Then `zeroTermFin D`, the finite part of the zero
term along `k`, carries translation of `V` by `z` to translation of `V₀` by `w`. -/
lemma zeroTermFin_finHeisenbergOp_finFrameVector (D : V.Splitting V₀ p) (b : p → 𝔸f E)
    {z : n → 𝔸f E} {w : n₀ → 𝔸f E} (hz : z = D.finFrameVector 1 1 0 w b) (f : 𝒮 V) :
    zeroTermFin D (V.finHeisenbergOp z f) = V₀.finHeisenbergOp w (zeroTermFin D f) := by
  have h_char : semichar z = semichar w := by simp [semichar, hz, star_dot_finFrameVector]
  have h_real (v : Heisenberg.IsVacuum.Model (realHeisenberg (realSigns E s))) :
      V.integrated v (V.ϱ (finVec z) f) = V.ϱ (finVec z) (V.integrated v f) :=
    (V.rho_integrated v f fun _ ↦ rfl).symm
  -- The law of the mixed model, where `z` has coordinates `w`, `b` and `0` in the frame.
  have h_law (f' : 𝒮 V) : D.zeroTerm (V.ϱ (finVec z) f') = V₀.ϱ (finVec w) (D.zeroTerm f') := by
    simp [hz, ← slice_zero, frameAt, finFrameVector, ← RingHom.coe_snd, fromCols_map,
      mulVec_finVec, mulVec_add, ← Matrix.map_mul]
  simp [finHeisenbergOp, zeroTermFin, h_char, h_real, h_law]

/-- Let `D` be a splitting of `V`, `k = D.kAdelic.map snd` the finite part of its isotropic frame
and `k^⊥` the kernel of `kᴴ`. Let `M * M'ᴴ = 1` and let `f` be fixed by the finite Heisenberg
operators of all `M x` with `x` in the standard lattice `Ô ^ n`. If `zeroTermFin D`, the finite part
of the zero term along `k`, does not vanish at the translate of `f` by `y`, then
`y ∈ M' Ô ^ n + k^⊥`. -/
lemma exists_sub_orthogonal_of_zeroTermFin_ne_zero (D : V.Splitting V₀ p) (M M' : Matrix n n (𝔸f E))
    {f : 𝒮 V} {y : n → 𝔸f E} (h_ne : zeroTermFin D (V.finHeisenbergOp y f) ≠ 0) (hM : M * M'ᴴ = 1)
    (hf : ∀ x ∈ stdLattice E n, V.finHeisenbergOp (M *ᵥ x) f = f) :
    ∃ l ∈ stdLattice E n, (D.kAdelic.map snd)ᴴ *ᵥ (y - M' *ᵥ l) = 0 := by
  -- Rescale the isotropic frame `k` by `t` so that `M'ᴴ * k * t` is integral with an integral left
  -- inverse `L`. Then `v = (k * t)ᴴ *ᵥ y` is integral, and `l = Lᴴ *ᵥ v` works.
  set k : Matrix n p (𝔸f E) := D.kAdelic.map snd with hk
  have h_left : D.kCoord.map snd * M * (M'ᴴ * k) = 1 := by
    simp [hk, ← M.mul_assoc, hM, ← RingHom.coe_snd, Matrix.mul_assoc, ← Matrix.map_mul]
  obtain ⟨t, -, h_int, L, hL, h_inv⟩ : ∃ t : GL p (𝔸f E), t.val.BlockTriangular (0 : p → ℕ) ∧
      IsIntMatrix (Ô E) (M'ᴴ * k * t.val) ∧
        ∃ L : Matrix p n (𝔸f E), IsIntMatrix (Ô E) L ∧ L * (M'ᴴ * k * t.val) = 1 :=
    isValuationPair_Ô.exists_isPrimitiveMatrix_mul ⟨D.kCoord.map snd * M, h_left⟩
  set v : p → 𝔸f E := star t.val *ᵥ kᴴ *ᵥ y with hv
  have hv_mem : v ∈ stdLattice E p := by
    -- The lattice is its own dual: it suffices that `selfDualAddChar E (star x ⬝ᵥ v) = 1` for
    -- integral `x`.
    refine mem_stdLattice_iff_selfDualAddChar.2 fun x hx ↦ ?_
    -- The isotropic vector `z` is a period of `f` and of `zeroTermFin D`, so its commutator with
    -- `y` fixes the nonzero vector `zeroTermFin D (V.finHeisenbergOp y f)`.
    set z : n → 𝔸f E := k *ᵥ t.val *ᵥ x with hz
    have h_period : V.finHeisenbergOp z f = f := by
      simpa [hz, ← M.mul_assoc, hM] using hf _ (h_int.mulVec hx)
    have hz_frame : z = D.finFrameVector 1 1 0 0 (t.val *ᵥ x) := by
      simp [hz, hk, frameAt, finFrameVector, fromCols_map]
    have h_zeroTermFin_invariant (f' : 𝒮 V) :
        zeroTermFin D (V.finHeisenbergOp z f') = zeroTermFin D f' := by
      rw [zeroTermFin_finHeisenbergOp_finFrameVector D _ hz_frame]
      simp [finHeisenbergOp, semichar]
    have h_comm : V.finHeisenbergOp y f = selfDualAddChar E (star z ⬝ᵥ y) • V.finHeisenbergOp z
      (V.finHeisenbergOp y f) := by
      rw [← V.finHeisenbergOp_comm, h_period]
    have h_dot : star x ⬝ᵥ v = star z ⬝ᵥ y := by
      simp [hv, hz, star_mulVec, ← dotProduct_mulVec, star_eq_conjTranspose]
    have h_fixed : selfDualAddChar E (star x ⬝ᵥ v) • zeroTermFin D (V.finHeisenbergOp y f) =
        (1 : ℂ) • zeroTermFin D (V.finHeisenbergOp y f) := by
      rw [h_dot, one_smul]
      conv_rhs => rw [h_comm, map_smul, h_zeroTermFin_invariant]
    exact smul_left_injective ℂ h_ne h_fixed
  have h_solve : star t.val *ᵥ kᴴ *ᵥ M' *ᵥ Lᴴ *ᵥ v = v := by
    have h_adjoint : star t.val * (kᴴ * (M' * Lᴴ)) = 1 := by
      simpa [Matrix.mul_assoc, star_eq_conjTranspose] using congrArg conjTranspose h_inv
    simp only [mulVec_mulVec, h_adjoint, one_mulVec]
  refine ⟨Lᴴ *ᵥ v, hL.conjTranspose.mulVec hv_mem,
    mulVec_injective_of_isUnit t.isUnit.star ?_⟩
  simp only [mulVec_sub, ← hv, h_solve, sub_self, mulVec_zero]

/-- The finite part of the embedding of `V₀` in `V`, in the coordinates of the lattices. -/
noncomputable abbrev _root_.New.Space.Splitting.iFin (D : V.Splitting V₀ p) :
    Matrix n n₀ (𝔸f E) :=
  D.iAdelic.map snd

/-- The finite part of the isotropic frame, in the coordinates of the lattice. Its columns span the
isotropic subspace `I`. -/
noncomputable abbrev _root_.New.Space.Splitting.isotropicBasisFin (D : V.Splitting V₀ p) :
    Matrix n p (𝔸f E) :=
  D.kAdelic.map snd

/-- The lattice `L'` of `V₀ = I^⊥ / I`: the image of `L ∩ I^⊥`, where `L` is the standard lattice
of `V` and `I` is spanned by the columns of `k = D.isotropicBasisFin`. A vector of `I^⊥` is written
`i w + k b` with `i = D.iFin`, and `w` is its class. -/
noncomputable def zeroTermLattice (D : V.Splitting V₀ p) : AddSubgroup (n₀ → 𝔸f E) where
  carrier := {w : n₀ → 𝔸f E |
    ∃ b : p → 𝔸f E, D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b ∈ stdLattice E n}
  add_mem' := fun ⟨b, hb⟩ ⟨b', hb'⟩ ↦
    ⟨b + b', by simpa [mulVec_add, add_add_add_comm] using add_mem hb hb'⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨b, hb⟩ ↦ ⟨-b, by simpa [mulVec_neg, add_comm] using neg_mem hb⟩

section

omit [WeilData E]

/-- With `g = 1`, `t = 1` and no component `a` along the dual frame `l`, `D.finFrameVector` is
`D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b`, the finite vector `i w + k b`. -/
lemma finFrameVector_zero (D : V.Splitting V₀ p) (w : n₀ → 𝔸f E) (b : p → 𝔸f E) :
    D.finFrameVector 1 1 0 w b = D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b := by
  simp [finFrameVector, frameAt, fromCols_map, iFin, isotropicBasisFin, add_comm]

/-- For the vector `D.finFrameVector 1 1 a w b = l a + i w + k b`, the coordinates `a` along the
dual frame `l` and `w` along `V₀` are its products with the columns of `k = D.isotropicBasisFin` and
of `i = D.iFin`. -/
lemma conjTranspose_isotropicBasisFin_iFin_mulVec_finFrameVector (D : V.Splitting V₀ p)
    (a b : p → 𝔸f E) (w : n₀ → 𝔸f E) :
    D.isotropicBasisFinᴴ *ᵥ D.finFrameVector 1 1 a w b = a ∧
      D.iFinᴴ *ᵥ D.finFrameVector 1 1 a w b = w := by
  have h_coord : ((D.frameAt 1 1).map snd)ᴴ *ᵥ D.finFrameVector 1 1 a w b = b ⊕ᵥ a ⊕ᵥ w :=
    D.adjoint_mulVec_finFrameVector 1 1 a w b
  generalize D.finFrameVector 1 1 a w b = z at h_coord ⊢
  obtain ⟨⟨-, h_dual⟩, h_class⟩ :
      ((D.lAdelic.map snd)ᴴ *ᵥ z = b ∧ D.isotropicBasisFinᴴ *ᵥ z = a) ∧ D.iFinᴴ *ᵥ z = w := by
    simpa [frameAt, fromCols_map, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Sum.elim_eq_iff] using h_coord
  exact ⟨h_dual, h_class⟩

/-- A finite adelic vector orthogonal to the columns of the isotropic frame
`k = D.isotropicBasisFin` has the form `i w + k b`, where `i = D.iFin` is the embedding of `V₀`. -/
lemma exists_eq_iFin_add_isotropicBasisFin_of_mulVec_eq_zero (D : V.Splitting V₀ p)
    {z : n → 𝔸f E} (hz : D.isotropicBasisFinᴴ *ᵥ z = 0) :
    ∃ (w : n₀ → 𝔸f E) (b : p → 𝔸f E), z = D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b := by
  obtain ⟨a, w, b, rfl⟩ := D.exists_eq_finFrameVector 1 1 z
  obtain ⟨h_dual, -⟩ : D.isotropicBasisFinᴴ *ᵥ D.finFrameVector 1 1 a w b = a ∧
      D.iFinᴴ *ᵥ D.finFrameVector 1 1 a w b = w :=
        conjTranspose_isotropicBasisFin_iFin_mulVec_finFrameVector D a b w
  obtain rfl : a = 0 := h_dual.symm.trans hz
  exact ⟨w, b, finFrameVector_zero D w b⟩

end

/-- The finite zero term of the vacuum translated by `y` is `0` unless `y = i w + k b + l` with `l`
in the standard lattice, where `i = D.iFin` embeds `V₀` and `k = D.isotropicBasisFin` is the
isotropic frame. -/
lemma exists_eq_add_of_zeroTermFin_ne_zero (D : V.Splitting V₀ p) {y : n → 𝔸f E}
    (h_ne : zeroTermFin D (V.finHeisenbergOp y V.vacElem) ≠ 0) :
    ∃ l ∈ stdLattice E n, ∃ (w : n₀ → 𝔸f E) (b : p → 𝔸f E),
      y = D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l := by
  obtain ⟨l, hl, h_perp⟩ : ∃ l ∈ stdLattice E n, D.isotropicBasisFinᴴ *ᵥ (y - l) = 0 := by
    simpa using exists_sub_orthogonal_of_zeroTermFin_ne_zero D 1 1 h_ne (by simp)
      fun x hx ↦ by rw [one_mulVec, finHeisenbergOp_vacElem hx]
  obtain ⟨w, b, h_sub⟩ := exists_eq_iFin_add_isotropicBasisFin_of_mulVec_eq_zero D h_perp
  exact ⟨l, hl, w, b, by rw [← h_sub, sub_add_cancel]⟩

/-- The translates of the vacuum under the finite Heisenberg operators of `x` and of `x + l`, with
`l` in the standard lattice `Ô ^ n`, agree up to a root of unity. -/
lemma exists_finHeisenbergOp_add_vacElem (W : Space E n s) (x : n → 𝔸f E) {l : n → 𝔸f E}
    (hl : l ∈ stdLattice E n) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      W.finHeisenbergOp x W.vacElem = ζ • W.finHeisenbergOp (x + l) W.vacElem := by
  -- `selfDualAddChar E` is a multiplicative shift of `ψf E`, so its values have finite order.
  refine ⟨selfDualAddChar E (star traceOneAdele * star l ⬝ᵥ x), isOfFinOrder_ψf _, ?_⟩
  rw [← W.finHeisenbergOp_finHeisenbergOp, finHeisenbergOp_vacElem hl]

/-- For `y = i w + k b + l` with `l` in the standard lattice, `i = D.iFin` and
`k = D.isotropicBasisFin`, the finite zero term of the vacuum translated by `y` is a root of unity
times the translate by `w` of the finite zero term of the vacuum. -/
lemma exists_zeroTermFin_finHeisenbergOp_add (D : V.Splitting V₀ p) (w : n₀ → 𝔸f E)
    (b : p → 𝔸f E) {l : n → 𝔸f E} (hl : l ∈ stdLattice E n) :
    ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      zeroTermFin D (V.finHeisenbergOp (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l) V.vacElem) =
        ζ • V₀.finHeisenbergOp w (zeroTermFin D V.vacElem) := by
  obtain ⟨ζ, hζ, h_shift⟩ : ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      V.finHeisenbergOp (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l) V.vacElem =
        ζ • V.finHeisenbergOp (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l + -l) V.vacElem :=
    exists_finHeisenbergOp_add_vacElem V _ (neg_mem hl)
  refine ⟨ζ, hζ, ?_⟩
  rw [h_shift, add_neg_cancel_right, map_smul,
    zeroTermFin_finHeisenbergOp_finFrameVector D b (finFrameVector_zero D w b).symm]

/-- The finite part `zeroTermFin D` of the zero term along a splitting `D` does not vanish at the
vacuum `V.vacElem`. -/
lemma zeroTermFin_vacElem_ne_zero (D : V.Splitting V₀ p) : zeroTermFin D V.vacElem ≠ 0 := by
  -- Otherwise it would vanish on all finite translates of the vacuum, which span the finite part.
  intro h_zero
  have h_translate (y : n → 𝔸f E) : zeroTermFin D (V.finHeisenbergOp y V.vacElem) = 0 := by
    by_contra h_ne
    obtain ⟨l, hl, w, b, rfl⟩ := exists_eq_add_of_zeroTermFin_ne_zero D h_ne
    obtain ⟨ζ, -, hζ⟩ := exists_zeroTermFin_finHeisenbergOp_add D w b hl
    simp [-zeroTermFin, hζ, h_zero] at h_ne
  have h_le : V.finitePart ≤ LinearMap.ker (zeroTermFin D).toLinearMap := by
    simpa [finitePart, Submodule.span_le, Set.range_subset_iff] using h_translate
  obtain ⟨f, hf, hf_ne⟩ := exists_zeroTermFin_ne_zero D
  exact hf_ne (h_le hf)

/-- For a splitting `D` of `V` over `V₀`, the translations by vectors of the lattice
`zeroTermLattice D` of `V₀` fix the value of the finite zero term `zeroTermFin D` at the vacuum. -/
lemma finHeisenbergOp_zeroTermFin_vacElem (D : V.Splitting V₀ p) {x : n₀ → 𝔸f E}
    (hx : x ∈ zeroTermLattice D) :
    V₀.finHeisenbergOp x (zeroTermFin D V.vacElem) = zeroTermFin D V.vacElem := by
  obtain ⟨b, hb⟩ := hx
  rw [← zeroTermFin_finHeisenbergOp_finFrameVector D b (finFrameVector_zero D x b).symm,
    finHeisenbergOp_vacElem hb]

/-- Let `W` be a hermitian space over `E` with a point, `s` the signs of its form at the infinite
places, and let `g` be in `Gf E n`, the finite adelic unitary group. Thus `(1, g)` is the adelic
point with trivial infinite part and `W.ω (1, g)` is its Weil operator. Let `Λ = Ô ^ n` be the
standard lattice and let the `r a` be representatives of `g Λ` modulo `g Λ ∩ Λ`. Then this operator
sends the vacuum to a nonzero multiple of the sum of the finite Heisenberg translates of the vacuum
by the `r a`. -/
lemma exists_omega_vacElem_eq_sum (W : Space E n s) {g : Gf E n} {R : Type*} [Fintype R]
    {r : R → n → 𝔸f E}
    (hr_mem : ∀ a : R, r a ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g))
    (hr_rep : ∀ z ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g),
      ∃! a : R, z - r a ∈ stdLattice E n) :
    ∃ c ≠ (0 : ℂ), W.ω (1, g) W.vacElem = c • ∑ a : R, W.finHeisenbergOp (r a) W.vacElem := by
  -- Write `r a = g (x a)`. The `x a` represent `Λ` modulo `H = Λ ∩ g⁻¹ Λ`.
  let H : AddSubgroup (stdLattice E n) :=
    ((stdLattice E n).comap g.val.val.mulVecLin).addSubgroupOf (stdLattice E n)
  have h_preimage : ∀ a : R, ∃ x : stdLattice E n, g.val.val *ᵥ x.val = r a := fun a ↦
    let ⟨x, hx, h_eq⟩ := hr_mem a
    ⟨⟨x, hx⟩, h_eq⟩
  choose x hx using h_preimage
  have h_class (a : R) (z : stdLattice E n) :
      (x a : stdLattice E n ⧸ H) = z ↔ g.val.val *ᵥ z.val - r a ∈ stdLattice E n := by
    rw [QuotientAddGroup.eq, ← hx, ← mulVec_sub, sub_eq_neg_add]
    rfl
  have h_bij : Function.Bijective fun a : R ↦ (x a : stdLattice E n ⧸ H) := by
    refine (Function.bijective_iff_existsUnique _).2 fun q ↦ ?_
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only [h_class]
    exact hr_rep _ ⟨z, z.property, rfl⟩
  refine ⟨finMultiplier g / ‖finMultiplier g‖ ^ 2, by simp [finMultiplier_ne_zero], ?_⟩
  rw [omega_vacElem_sum, ← finsum_comp _ h_bij, finsum_eq_sum_of_fintype]
  simp only [W.finHeisenbergOp_mulVec_out_vacElem (x := x _) rfl, hx]

section

omit [WeilData E]

/-- Let `i = D.iFin` be the embedding of `V₀` and `k = D.isotropicBasisFin` the isotropic frame. For
`B = i g + k c` with `g` unitary, the adjoint of `B` sends `i w + k b` to `g⁻¹ w`. -/
lemma conjTranspose_mulVec_iFin_add_isotropicBasisFin {D : V.Splitting V₀ p} {g : Gf E n₀}
  {c : Matrix p n₀ (𝔸f E)}
    {B : Matrix n n₀ (𝔸f E)} (hB_def : B = D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin
      * c)
    (w : n₀ → 𝔸f E) (b : p → 𝔸f E) :
    Bᴴ *ᵥ (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b) = (↑g⁻¹ : Matrix n₀ n₀ (𝔸f E)) *ᵥ w := by
  obtain ⟨h_perp, h_class⟩ : D.isotropicBasisFinᴴ *ᵥ D.finFrameVector 1 1 0 w b = 0 ∧
      D.iFinᴴ *ᵥ D.finFrameVector 1 1 0 w b = w :=
        conjTranspose_isotropicBasisFin_iFin_mulVec_finFrameVector D 0 b w
  rw [← finFrameVector_zero, hB_def, U.inv_val_eq_conjTranspose]
  simp [add_mulVec, ← mulVec_mulVec, h_perp, h_class]

/-- Let `D` be a splitting of `V` over `V₀`, with finite parts `i = D.iFin` of the embedding of `V₀`
and `k = D.isotropicBasisFin` of the isotropic frame. If `g` is unitary and `B = i g + k c` has
entries in `Ô`, then `zeroTermLattice D` contains `g Ô ^ n₀`. -/
lemma map_stdLattice_le_zeroTermLattice {D : V.Splitting V₀ p} {g : Gf E n₀}
    {c : Matrix p n₀ (𝔸f E)} {B : Matrix n n₀ (𝔸f E)}
    (hB_def : B = D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c)
      (hB : IsIntMatrix (Ô E) B) :
    (stdLattice E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸f E) g) ≤ zeroTermLattice D := by
  -- For `x` integral, `B x` is a lattice vector of class `g x`.
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨c *ᵥ x, ?_⟩
  change D.iFin *ᵥ (g : Matrix n₀ n₀ (𝔸f E)) *ᵥ x + D.isotropicBasisFin *ᵥ c *ᵥ x ∈ stdLattice E n
  rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, ← hB_def]
  exact hB.mulVec hx

/-- Let `D` be a splitting of `V` over `V₀`, with finite parts `i = D.iFin` of the embedding of `V₀`
and `k = D.isotropicBasisFin` of the isotropic frame. The lattice `zeroTermLattice D` consists of
the `w` with `i w + k b ∈ Ô ^ n` for some `b`. If `g` is unitary and `B = i g + k c` has entries in
`Ô`, then this lattice is `g Ô ^ n₀`: a vector `w` lies in it if and only if `g⁻¹ w ∈ Ô ^ n₀`. -/
lemma mem_zeroTermLattice_iff {D : V.Splitting V₀ p} {g : Gf E n₀} {c : Matrix p n₀ (𝔸f E)}
    {B : Matrix n n₀ (𝔸f E)} (hB_def : B = D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin
      * c)
    (hB : IsIntMatrix (Ô E) B) {w : n₀ → 𝔸f E} :
    w ∈ zeroTermLattice D ↔ (↑g⁻¹ : Matrix n₀ n₀ (𝔸f E)) *ᵥ w ∈ stdLattice E n₀ := by
  constructor
  · -- The integral matrix `Bᴴ` sends a lattice vector of class `w` to `g⁻¹ w`.
    rintro ⟨b, hb⟩
    rw [← conjTranspose_mulVec_iFin_add_isotropicBasisFin hB_def w b]
    exact hB.conjTranspose.mulVec hb
  · exact fun hx ↦ map_stdLattice_le_zeroTermLattice hB_def hB ⟨_, hx, smul_inv_smul g w⟩

end

/-- Let `D` be a splitting of `V` over `V₀`, with finite parts `i = D.iFin` of the embedding of `V₀`
and `k = D.isotropicBasisFin` of the isotropic frame, whose columns are indexed by `p`. There are a
finite point `g` of the unitary group of `V₀` and a matrix `c` such that `i g + k c` has entries in
`Ô`. -/
lemma exists_isIntMatrix_iFin_mul_add_isotropicBasisFin_mul (D : V.Splitting V₀ p) :
    ∃ (g : Gf E n₀) (c : Matrix p n₀ (𝔸f E)),
      IsIntMatrix (Ô E) (D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c) := by
  -- Take `h` adapted to the splitting with `h⁻¹` a radical element times a Levi element. The lift
  -- is the finite part of `h⁻¹ i`, a block of the adapted frame.
  obtain ⟨c, b, a, g, h, h_adapted, h_one⟩ : ∃ (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E))
      (a : GL p (𝔸 E)) (g : G E s₀) (h : G E s),
      D.IsAdapted h 1 ∧ 1 = D.radicalElement c b * D.levi (a, g) * h :=
    D.exists_eq_radicalElement_mul_levi_mul_isAdapted 1
  have h_inv : D.radicalElement c b * D.levi (a, g) = h⁻¹ := eq_inv_of_mul_eq_one_left h_one.symm
  set c' : Matrix p n₀ (𝔸 E) := cᴴ * stdForm E s₀ * g.adeleMatrix with hc'
  have h_col : h⁻¹.adeleMatrix * D.iAdelic = D.iAdelic * g.adeleMatrix + D.kAdelic * c' := by
    rw [← h_inv, G.adeleMatrix_mul, Matrix.mul_assoc, levi_mul_iAdelic,
      ← Matrix.mul_assoc, radicalElement_mul_iAdelic, Matrix.add_mul, hc',
        Matrix.mul_assoc D.kAdelic]
  refine ⟨g.2, c'.map snd, fun i j ↦ ?_⟩
  have h_entry : (D.iFin * (g.2 : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c'.map snd) i j =
      ((h⁻¹.adeleMatrix * D.iAdelic) i j).2 := by
    rw [h_col]
    simp [Matrix.mul_apply, Prod.snd_sum]
  simpa [h_entry, frameAt, Matrix.mul_fromCols] using h_adapted.2 i (Sum.inr j)

/-- The lattice `L' = zeroTermLattice D` is the image of the standard lattice of `V₀` under a finite
point of the unitary group. -/
lemma exists_zeroTermLattice_eq_map (D : V.Splitting V₀ p) :
    ∃ g : Gf E n₀,
      zeroTermLattice D = (stdLattice E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸f E) g) := by
  obtain ⟨g, c, hB⟩ := exists_isIntMatrix_iFin_mul_add_isotropicBasisFin_mul D
  exact ⟨g, le_antisymm (fun w hw ↦ ⟨g⁻¹ • w, (mem_zeroTermLattice_iff rfl hB).1 hw,
    smul_inv_smul g w⟩) (map_stdLattice_le_zeroTermLattice rfl hB)⟩

/-- For a finite point `g` of the unitary group, the image `g Ô ^ n` of the standard lattice is its
own dual: it consists of the `w` with `selfDualAddChar E (x* w) = 1` for all `x` in it. Here
`selfDualAddChar E` is the character of the finite adeles for which `Ô` is self-dual. -/
lemma mem_map_stdLattice_iff_selfDualAddChar (g : Gf E n) {w : n → 𝔸f E} :
    w ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g) ↔
      ∀ x ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g),
        selfDualAddChar E (star x ⬝ᵥ w) = 1 := by
  -- The standard lattice is its own dual, and `g` keeps the pairing.
  obtain ⟨v, rfl⟩ : ∃ v : n → 𝔸f E, g • v = w := MulAction.surjective g w
  have h_dot (y : n → 𝔸f E) : star (g • y) ⬝ᵥ g • v = star y ⬝ᵥ v := by
    change star ((g : Matrix n n (𝔸f E)) *ᵥ y) ⬝ᵥ (g : Matrix n n (𝔸f E)) *ᵥ v = star y ⬝ᵥ v
    simp [star_mulVec, ← dotProduct_mulVec, ← U.inv_val_eq_conjTranspose]
  have h_mem : g • v ∈ (stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g) ↔
      v ∈ stdLattice E n :=
    AddSubgroup.mem_map_iff_mem (MulAction.injective g)
  rw [h_mem, mem_stdLattice_iff_selfDualAddChar]
  simp [h_dot]

/-- The lattice `L' = zeroTermLattice D` is unimodular: it consists of the `w` with
`selfDualAddChar E (x* w) = 1` for all `x` in `L'`. -/
lemma mem_zeroTermLattice_iff_selfDualAddChar (D : V.Splitting V₀ p) {w : n₀ → 𝔸f E} :
    w ∈ zeroTermLattice D ↔ ∀ x ∈ zeroTermLattice D, selfDualAddChar E (star x ⬝ᵥ w) = 1 := by
  obtain ⟨g, hg⟩ := exists_zeroTermLattice_eq_map D
  simpa only [hg] using mem_map_stdLattice_iff_selfDualAddChar g

/-- If `L' = zeroTermLattice D` contains the image of the standard lattice under a unitary element,
the two lattices are equal, because each is its own dual. -/
lemma zeroTermLattice_eq_map_of_le (D : V.Splitting V₀ p) {g : Gf E n₀}
    (h_le : (stdLattice E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸f E) g) ≤
      zeroTermLattice D) :
    zeroTermLattice D = (stdLattice E n₀).map (DistribSMul.toAddMonoidHom (n₀ → 𝔸f E) g) :=
  le_antisymm (fun _ hw ↦ (mem_map_stdLattice_iff_selfDualAddChar g).2 fun x hx ↦
    (mem_zeroTermLattice_iff_selfDualAddChar D).1 hw x (h_le hx)) h_le

/-- For `g` unitary and `Λ` the standard lattice, `g Λ ∩ Λ` has finite index in `g Λ`. -/
lemma relIndex_map_stdLattice_ne_zero (g : Gf E n) :
    (stdLattice E n).relIndex
      ((stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g)) ≠ 0 := by
  -- The index is the squared norm of the nonzero number `finMultiplier g`.
  intro h_zero
  have h_norm : ‖finMultiplier g‖ ^ 2 = (stdLattice E n).relIndex
      ((stdLattice E n).map (DistribSMul.toAddMonoidHom (n → 𝔸f E) g)) := by
    rw [norm_finMultiplier_sq, AddSubgroup.relIndex_comap]
    rfl
  simp [h_zero, finMultiplier_ne_zero] at h_norm

/-- For a splitting `D` of `V` over `V₀`, the quotient `L' / (L' ∩ L°)` is finite, where
`L' = zeroTermLattice D` and `L°` is the standard lattice of `V₀`. So finite families of
representatives as in `exists_zeroTermFin_vacElem_eq_sum` exist. This is a corollary of
`exists_zeroTermLattice_eq_map`. -/
lemma relIndex_zeroTermLattice_ne_zero (D : V.Splitting V₀ p) :
    (stdLattice E n₀).relIndex (zeroTermLattice D) ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_zeroTermLattice_eq_map D
  simpa [hg] using relIndex_map_stdLattice_ne_zero g

/-- Let `D` be a splitting of `V` over `V₀`, with embedding `i = D.iFin` and isotropic frame
`k = D.isotropicBasisFin`. Let `L' = zeroTermLattice D` be the lattice of the `w` with
`i w + k b ∈ Ô ^ n` for some `b`, and let the `r a` be representatives of `L'` modulo `L' ∩ Ô ^ n₀`.
Then `zeroTermFin D` sends the vacuum of `V` to a nonzero multiple of the sum of the finite
Heisenberg translates of the vacuum of `V₀` by the `r a`. -/
lemma exists_zeroTermFin_vacElem_eq_sum (D : V.Splitting V₀ p) {R : Type*} [Fintype R]
    {r : R → n₀ → 𝔸f E} (hr_mem : ∀ a : R, r a ∈ zeroTermLattice D)
    (hr_rep : ∀ z ∈ zeroTermLattice D, ∃! a : R, z - r a ∈ stdLattice E n₀) :
    ∃ c ≠ (0 : ℂ), zeroTermFin D V.vacElem = c • ∑ a : R, V₀.finHeisenbergOp (r a) V₀.vacElem := by
  obtain ⟨g, hg⟩ := exists_zeroTermLattice_eq_map D
  -- A vector fixed by the translations by `L' = g L°` is a multiple of `ω g` of the vacuum.
  obtain ⟨C, hC⟩ : ∃ C : ℂ, zeroTermFin D V.vacElem = C • V₀.ω (1, g) V₀.vacElem :=
    exists_eq_smul_omega_vacElem (zeroTermFin_mem_finitePart D vacElem_mem_finitePart) fun x hx ↦
      finHeisenbergOp_zeroTermFin_vacElem D (hg.ge ⟨x, hx, rfl⟩)
  have hC_ne : C ≠ 0 := fun hC_zero ↦ zeroTermFin_vacElem_ne_zero D (by rw [hC, hC_zero, zero_smul])
  rw [hg] at hr_mem hr_rep
  obtain ⟨c, hc_ne, hc⟩ := exists_omega_vacElem_eq_sum V₀ hr_mem hr_rep
  exact ⟨C * c, mul_ne_zero hC_ne hc_ne, by rw [hC, hc, mul_smul]⟩

/-- Let `D : V.Splitting V₀ p` be a splitting: `i = D.iFin` embeds `V₀` in `V` and the columns of
`k = D.isotropicBasisFin`, indexed by `p`, are an isotropic frame orthogonal to it. Let
`B = i g + k c` be integral with `g` unitary. Then `zeroTermFin D` sends the vacuum translated by
`y` to `0` or to a root of unity times the translate by `y₀ = g Bᴴ y` of its value at the vacuum. -/
lemma exists_zeroTermFin_finHeisenbergOp_eq_smul {D : V.Splitting V₀ p} {g : Gf E n₀}
    {c : Matrix p n₀ (𝔸f E)} {B : Matrix n n₀ (𝔸f E)}
    (hB_def : B = D.iFin * (g : Matrix n₀ n₀ (𝔸f E)) + D.isotropicBasisFin * c)
    (hB : IsIntMatrix (Ô E) B) (y : n → 𝔸f E) :
    ∃ ζ : ℂ, (ζ = 0 ∨ IsOfFinOrder ζ) ∧
      zeroTermFin D (V.finHeisenbergOp y V.vacElem) =
        ζ • V₀.finHeisenbergOp ((g : Matrix n₀ n₀ (𝔸f E)) *ᵥ Bᴴ *ᵥ y)
          (zeroTermFin D V.vacElem) := by
  by_cases h_zero : zeroTermFin D (V.finHeisenbergOp y V.vacElem) = 0
  · exact ⟨0, Or.inl rfl, by rw [h_zero, zero_smul]⟩
  obtain ⟨l, hl, w, b, rfl⟩ := exists_eq_add_of_zeroTermFin_ne_zero D h_zero
  obtain ⟨ζ, hζ, h_class⟩ : ∃ ζ : ℂ, IsOfFinOrder ζ ∧
      zeroTermFin D (V.finHeisenbergOp (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l) V.vacElem) =
        ζ • V₀.finHeisenbergOp w (zeroTermFin D V.vacElem) :=
    exists_zeroTermFin_finHeisenbergOp_add D w b hl
  -- The class `w` differs from `g Bᴴ y` by `x = g Bᴴ l`, an element of `zeroTermLattice D`.
  let x : n₀ → 𝔸f E := g.val.val *ᵥ Bᴴ *ᵥ l
  have hx : x ∈ zeroTermLattice D := by
    have h_int : Bᴴ *ᵥ l ∈ stdLattice E n₀ := hB.conjTranspose.mulVec hl
    simpa [x, mem_zeroTermLattice_iff hB_def hB] using h_int
  have h_sum : g.val.val *ᵥ Bᴴ *ᵥ (D.iFin *ᵥ w + D.isotropicBasisFin *ᵥ b + l) = w + x := by
    rw [mulVec_add, conjTranspose_mulVec_iFin_add_isotropicBasisFin hB_def, mulVec_add]
    simp [x]
  refine ⟨ζ * selfDualAddChar E (star traceOneAdele * star x ⬝ᵥ w),
    Or.inr (hζ.mul (isOfFinOrder_ψf _)), ?_⟩
  rw [h_class, h_sum, mul_smul, ← V₀.finHeisenbergOp_finHeisenbergOp,
    finHeisenbergOp_zeroTermFin_vacElem D hx]

end FiniteZeroTerm

/-!
## Grade zero parts and equivariant splittings of the seesaw

Three hermitian spaces `V, V', V''` are each presented (`New.Grading`) as a definite part `X`, `X'`,
`X₀` plus a string of basis vectors. They are graded by `New.Grading.gradeOf`, which is zero on the
definite part. The three unitary groups act on data on `Hom (V', V⁻ ⊕ V'')` by
`New.Seesaw.tripleWeil`. For a splitting `D` of a space (`New.Space.Splitting`), `D.zeroTerm` is the
constant term along its isotropic frame, and `New.Seesaw.zeroTermFin D` is its finite part.
-/

section EdgePair

open Matrix Kronecker Space Fintype Function Exchange Grading Splitting

variable {E ι ι' ι'' X X' X'' X₀ q : Type} [Field E] [CMType E] [WeilData E] [Fintype ι]
  [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι''] [DecidableEq ι''] [Fintype X]
  [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] [Fintype X₀]
  [DecidableEq X₀] [Fintype q] [DecidableEq q] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ} {ε'' : ι'' → ℤˣ}
  {s s' s'' : ℕ} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} {N p : E}
  (Y : Grading V N X s) (Y' : Grading V' N X' s') (Y'' : Grading V'' N X₀ s'')

variable (V V'') in
/-- For integer weights (grades) on the basis of `V`, with `V.J` pairing only opposite weights: a
rational isometry from `V''` onto the span of the basis vectors of weight zero. -/
structure GradeZeroPart (wt : ι → ℤ) where
  /-- An injection that labels the indices of grade zero by the basis indices of `V''`. -/
  index : ι'' ↪ ι
  /-- The image of the injection is the set of indices of grade zero. -/
  mem_range_index (incl : ι) : incl ∈ Set.range index ↔ wt incl = 0
  /-- The matrix of the inclusion of `V''` in `V`. -/
  incl : Matrix ι ι'' E
  /-- The inclusion has no component along basis vectors of nonzero grade. -/
  incl_eq_zero (a : ι) (b : ι'') : wt a ≠ 0 → incl a b = 0
  /-- The inclusion pulls the Gram matrix of `V` back to that of `V''`. -/
  gram_incl : inclᴴ * V.J * incl = V''.J
  /-- The Gram matrix of `V` pairs two basis vectors only if their grades add up to zero. -/
  grade_add_eq_zero (a b : ι) : V.J a b ≠ 0 → wt a + wt b = 0

omit [WeilData E] in
/-- In rational coordinates, a pair of unitary points acts on `V ⊕ V'` by a block diagonal
matrix. -/
lemma ratCoordMatrix_sum (g : G E ε × G E ε') :
    (V.sum V').ratCoordMatrix (.sum g) =
      fromBlocks (V.ratCoordMatrix g.1) 0 0 (V'.ratCoordMatrix g.2) := by
  simp [ratCoordMatrix_eq, sum, blockGL, fromBlocks_multiply]

variable {w : ι → ℤ} (X'' q)

section

omit [WeilData E]

/-- The Gram matrix of `V` vanishes at two indices whose weights are not opposite. -/
lemma GradeZeroPart.J_eq_zero_of_add_ne_zero (Z : GradeZeroPart V V'' w) {a b : ι}
    (hab : w a + w b ≠ 0) : V.J a b = 0 :=
  by_contra fun h_ne ↦ hab (Z.grade_add_eq_zero a b h_ne)

/-- The Gram matrix pairs weight `a` only with weight `-a`, so it intertwines the projections to the
positive and to the negative weights. -/
lemma GradeZeroPart.proj_pos_mul_J (Z : GradeZeroPart V V'' w) :
    (diagonal fun i : ι ↦ if 0 < w i then 1 else 0) * V.J =
      V.J * diagonal fun i : ι ↦ if w i < 0 then 1 else 0 := by
  ext a b
  by_cases hab : w a + w b = 0
  · simp [show 0 < w a ↔ w b < 0 by omega]
  · simp [Z.J_eq_zero_of_add_ne_zero hab]

/-- The inverse of the Gram matrix of `V` vanishes at two indices of positive weight. -/
lemma GradeZeroPart.inv_J_apply_eq_zero_of_pos (Z : GradeZeroPart V V'' w) {a b : ι} (ha : 0 < w a)
    (hb : 0 < w b) : V.J⁻¹ a b = 0 := by
  set P : Matrix ι ι E := diagonal fun i : ι ↦ if 0 < w i then 1 else 0 with hP
  set Q : Matrix ι ι E := diagonal fun i : ι ↦ if w i < 0 then 1 else 0 with hQ
  have h_conj : V.J⁻¹ * P = Q * V.J⁻¹ := calc
    V.J⁻¹ * P = V.J⁻¹ * (P * V.J * V.J⁻¹) := by simp [Matrix.mul_assoc]
    _ = Q * V.J⁻¹ := by simp [show P * V.J = V.J * Q from Z.proj_pos_mul_J, Matrix.mul_assoc]
  simpa [hP, hQ, hb, ha.not_gt] using congr_fun₂ h_conj a b

/-- There are as many basis indices of positive weight as of negative weight. -/
lemma GradeZeroPart.card_pos_eq_card_neg (Z : GradeZeroPart V V'' w) :
    Fintype.card {i : ι // 0 < w i} = Fintype.card {i : ι // w i < 0} := by
  -- The two projections are conjugate by `V.J`, so they have the same trace.
  set P : Matrix ι ι E := diagonal fun i : ι ↦ if 0 < w i then 1 else 0 with hP
  set Q : Matrix ι ι E := diagonal fun i : ι ↦ if w i < 0 then 1 else 0 with hQ
  have h_trace : trace P = trace Q := calc
    trace P = trace (P * V.J * V.J⁻¹) := by simp [Matrix.mul_assoc]
    _ = trace Q := by simp [show P * V.J = V.J * Q from Z.proj_pos_mul_J, trace_mul_comm _ V.J⁻¹]
  simpa [hP, hQ, card_subtype] using h_trace

end

/-- The splitting of `V` over its weight-zero part `V''` whose isotropic frame `k` consists of the
basis vectors of positive weight; `inclMatrix E u` has the basis vectors `e_{u j}` as columns. -/
def GradeZeroPart.splitting (Z : GradeZeroPart V V'' w) :
    V.Splitting V'' {i : ι // 0 < w i} where
  k := inclMatrix E (Subtype.val : {i : ι // 0 < w i} → ι)
  l := V.J⁻¹ * inclMatrix E (Subtype.val : {i // 0 < w i} → ι)
  i := Z.incl
  gram_kk := by
    simp [inclMatrix, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
    grind [→ Z.grade_add_eq_zero]
  gram_ll := by
    simpa [Matrix.mul_assoc, V.isHermitian_J.inv.eq, ← ext_iff, inclMatrix, Matrix.mul_apply,
      Matrix.one_apply] using fun a ha b hb ↦ Z.inv_J_apply_eq_zero_of_pos ha hb
  gram_lk := by
    simp [Matrix.mul_assoc, V.isHermitian_J.inv.eq, inclMatrix, ← Matrix.ext_iff, Matrix.mul_apply,
      Matrix.one_apply]
  gram_ii := Z.gram_incl
  gram_ik := by
    simp [inclMatrix, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
    grind +splitImp [→ Z.grade_add_eq_zero, Z.incl_eq_zero, star_zero, Finset.sum_eq_zero]
  gram_il := by
    simp [Matrix.mul_assoc, inclMatrix, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
    grind [Z.incl_eq_zero]
  card_eq := by
    -- Count the indices by the sign of their weight.
    have h_total : Fintype.card ι = Fintype.card {i : ι // w i = 0} +
        (Fintype.card {i : ι // w i < 0} + Fintype.card {i : ι // 0 < w i}) := by
      simp [SignType.univ_eq, sign_eq_one_iff, sign_eq_neg_one_iff, card_subtype,
        ← card_congr (.sigmaFiberEquiv (SignType.sign ∘ w))]
    have h_zero : Fintype.card {i : ι // w i = 0} = Fintype.card ι'' := by
      simp [card_subtype, ← Z.mem_range_index, ← card_range Z.index]
    have h_pos_neg : Fintype.card {i : ι // 0 < w i} = Fintype.card {i : ι // w i < 0} :=
      Z.card_pos_eq_card_neg
    omega

/-- If `V''` is the weight-zero part of `V`, all weights are even and `Y'` has a string of even
length, then `Hom(X', V'')` is the weight-zero part of `Hom(V', V)`. -/
def GradeZeroPart.hom (Z : GradeZeroPart V V'' w) (hs' : Even s') (hw : ∀ i : ι, Even (w i)) :
    GradeZeroPart (V'.hom V) ((stdSpace E X').hom V'') fun r : ι × ι' ↦ w r.1 - Y'.gradeOf r.2 where
  index := Z.index.prodMap (.trans .inl Y'.indexEquiv.toEmbedding)
  mem_range_index := by
    -- On the string of `V'` the weights are odd, as `s'` is even, so they differ from those of `V`.
    simp [reindex_equiv Y'.indexEquiv]
    grind [GradeZeroPart]
  incl := Z.incl ⊗ₖ inclMatrix E (Y'.indexEquiv ∘ Sum.inl)
  incl_eq_zero := by
    simp [reindex_equiv Y'.indexEquiv, inclMatrix, Matrix.one_apply]
    grind [Z.incl_eq_zero]
  gram_incl := by
    simp [hom_J, Z.gram_incl, Y'.J_inv_eq_gradedGram, inclMatrix, conjTranspose_kronecker, eq_comm,
      ← mul_kronecker_mul, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply, gradedGram]
  grade_add_eq_zero := by
    simp [hom_J, Y'.J_inv_eq_gradedGram, gradedGram, reindex_equiv Y'.indexEquiv]
    grind [GradeZeroPart]

/-! ### Pairs of consecutive edges -/

/-- The adelic map (T*, T') from V' to V⁻ ⊕ V'', where T* is the adjoint of
`T = Y.stringMap Y' : V → V'` and `T' = Y'.stringMap Y'' : V' → V''`. -/
def stackedStringMap : Matrix (ι ⊕ ι'') ι' (𝔸 E) :=
  fromRows (V.formAdjoint V' (Y.stringMap Y')) (Y'.stringMap Y'')

/-- The finite part of `New.Seesaw.stackedStringMap`, in the frame coordinates of Hom(V', V⁻ ⊕ V''),
multiplied by α⁻¹. -/
def stackedStringMapFin : (ι ⊕ ι'') × ι' → 𝔸f E :=
  finCoord (V'.homAtPoint (flipSum V V'') (stackedStringMap Y Y' Y''))

omit [WeilData E] in
/-- The map `Y.stringMap Y'` kills `X` and has image in the string, so the groups of `X`, `X'` fix
it. -/
lemma inclX_mul_stringMap_mul_inclX_inv (g : G E (1 : X → ℤˣ)) (g' : G E (1 : X' → ℤˣ)) :
    V'.ratCoordMatrix (Y'.inclX g') * Y.stringMap Y' * V.ratCoordMatrix (Y.inclX g)⁻¹ =
      Y.stringMap Y' := by
  simp [← map_inv, stringMap, reindex_equiv Y.indexEquiv, reindex_equiv Y'.indexEquiv,
    ratCoordMatrix_inclX, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]

/-- The strings of `Y`, `Y'`, `Y''` have lengths `s`, `s - 1` and `s - 1 - 1` (truncated
subtraction) with `s` odd, and `Y` and `Y'` have the same constant `genericConst`. -/
structure HasConsecutiveStrings (Y : Grading V N X s) (Y' : Grading V' N X' s')
    (Y'' : Grading V'' N X₀ s'') : Prop where
  /-- The string of `Y` has odd length. -/
  odd_length : Odd s
  /-- The string of `Y'` is one shorter than that of `Y`. -/
  length_middle : s' = s - 1
  /-- The string of `Y''` is one shorter than that of `Y'`, or both are empty. -/
  length_last : s'' = s' - 1
  /-- The gradings `Y` and `Y'` have the same constant for the generic character. -/
  c_eq : Y'.genericConst = Y.genericConst

/-- Data for two consecutive lifts Y → Y' → Y'' with consecutive strings
(`New.Seesaw.HasConsecutiveStrings`) and `card ι + card ι''` even. It identifies the grade-zero part
of V⁻ ⊕ V'' with X⁻ ⊕ X'' plus q hyperbolic planes, compatibly with U(X) × U(X₀) and with
`stackedStringMap`. -/
structure DoubleLiftData extends HasConsecutiveStrings Y Y' Y'' where
  /-- The part of grade zero of `V⁻ ⊕ V''` is the sum of hyperbolic planes indexed by `q` and of
  `I_X⁻ ⊕ I_{X''}`. -/
  zeroPart : GradeZeroPart (flipSum V V'')
    (hyperbolicSum q (flipSum (stdSpace E X) (stdSpace E X''))) (Y.gradeOf ⊕ᵥ Y''.gradeOf)
  /-- The dimensions of `V` and `V''` have even sum. -/
  even_card_add : Even (card ι + card ι'')
  /-- A homomorphism from the adelic unitary group of `I_{X₀}` to that of `I_{X''}`. -/
  embX : G (n := X₀) E 1 →* G (n := X'') E 1
  /-- The homomorphism preserves determinants. -/
  det_embX (k : G E (1 : X₀ → ℤˣ)) : (embX k).det = k.det
  /-- The inclusion of the part of grade zero intertwines `(g, k)`, acting on `V⁻ ⊕ V''` through `X`
  and `X₀`, with the element that is `1` on the planes, `g` on `X` and the image of `k` under the
  homomorphism on `X''`. -/
  intertwines (g : G E (1 : X → ℤˣ)) (k : G E (1 : X₀ → ℤˣ)) :
    fromBlocks (V.ratCoordMatrix (Y.inclX g)) 0 0 (V''.ratCoordMatrix (Y''.inclX k)) *
        zeroPart.incl.map toAdele = zeroPart.incl.map toAdele *
      (G.sum (s := hyperbolicSigns q) (1, G.sum (g.neg, embX k))).adeleMatrix
  /-- An injection of `q` into the basis indices of `V'` of grade one. -/
  gradeOne : q ↪ {l // Y'.gradeOf l = 1}
  /-- In the rows of grade zero, column `gradeOne k` of `stackedStringMap Y Y' Y''` is
  `Y'.genericConst` times the included second basis vector of the `k`-th plane. The columns outside
  the image of `gradeOne` vanish. -/
  stackedStringMap_apply (a : (q ⊕ q) ⊕ X ⊕ X'') (l : ι') :
    stackedStringMap Y Y' Y'' (zeroPart.index a) l = ∑ k : q, if l = gradeOne k then
      toAdele (zeroPart.incl (zeroPart.index a) (Sum.inl (Sum.inr k)) * Y'.genericConst) else 0

variable {X'' q Y Y' Y''}

namespace DoubleLiftData

/-! ### The finite evaluation and its equivariance -/

omit [Fintype X'] in
/-- The string of the middle grading `Y'` has even length, as `s' = s - 1` with `s` odd. -/
lemma even_length_middle (D : DoubleLiftData X'' q Y Y' Y'') : Even s' := by
  simpa only [D.length_middle] using D.odd_length.tsub_odd odd_one

omit [Fintype X'] in
/-- All grades on `V⁻ ⊕ V''` are even: the string of `Y` has odd length, and that of `Y''` has odd
length or is empty. -/
lemma even_gradeOf (D : DoubleLiftData X'' q Y Y' Y'') (i : ι ⊕ ι'') :
    Even ((Y.gradeOf ⊕ᵥ Y''.gradeOf) i) := by
  obtain ⟨h_odd, h_middle, h_last⟩ : Odd s ∧ s' = s - 1 ∧ s'' = s' - 1 :=
    ⟨D.odd_length, D.length_middle, D.length_last⟩
  revert i
  simp [reindex_equiv Y.indexEquiv, reindex_equiv Y''.indexEquiv]
  grind

/-- For a pair `D` of consecutive lifts, `Hom(X', Z)` is the part of grade zero of
`Hom(V', V⁻ ⊕ V'')`, where `Z` is the part of grade zero of `V⁻ ⊕ V''`. -/
def homZeroPart (D : DoubleLiftData X'' q Y Y' Y'') :
    GradeZeroPart (V'.hom (flipSum V V''))
      ((stdSpace E X').hom (hyperbolicSum q (flipSum (stdSpace E X) (stdSpace E X''))))
      fun r : (ι ⊕ ι'') × ι' ↦ (Y.gradeOf ⊕ᵥ Y''.gradeOf) r.1 - Y'.gradeOf r.2 :=
  D.zeroPart.hom Y' D.even_length_middle D.even_gradeOf

/-- The splitting of Hom(V', V⁻ ⊕ V'') that removes first the maps of nonzero degree, then the
maps into the hyperbolic planes, leaving Hom(X', X⁻ ⊕ X''). -/
def splitting (D : DoubleLiftData X'' q Y Y' Y'') : (V'.hom (flipSum V V'')).Splitting
    ((stdSpace E X').hom (flipSum (stdSpace E X) (stdSpace E X'')))
    ({i : (ι ⊕ ι'') × ι' // 0 < (Y.gradeOf ⊕ᵥ Y''.gradeOf) i.1 - Y'.gradeOf i.2} ⊕ q × X') :=
  D.homZeroPart.splitting.comp ((removePlanes q _).homTarget (stdSpace E X'))

open scoped TensorProduct in
/-- The linear map on joined finite data for `Hom(V, V')` and `Hom(V', V'')`. It translates by (T*,
T'), takes the finite constant term along `New.Seesaw.DoubleLiftData.splitting`, and splits the
result by a left inverse of `arrowTensor` into data for `Hom(X, X')` and `Hom(X', X'')`. -/
def finEval (D : DoubleLiftData X'' q Y Y' Y'') : 𝒮 (V'.hom (flipSum V V'')) →ₗ[ℂ]
    ((stdSpace E X).hom (stdSpace E X')).finitePart ⊗[ℂ]
      ((stdSpace E X').hom (stdSpace E X'')).finitePart :=
  arrowTensor.leftInverse ∘ₗ
    (zeroTermFin D.splitting ∘L finHeisenbergOp _ (stackedStringMapFin Y Y' Y'')).toLinearMap

/-- `arrowTensor` applied to `D.finEval (arrowProduct Φ.val Ψ.val)` equals `zeroTermFin D.splitting`
of `arrowProduct Φ.val Ψ.val` after the finite Heisenberg operator of `stackedStringMapFin Y Y' Y''`
on `Hom(V', V⁻ ⊕ V'')` is applied to it. -/
lemma arrowTensor_finEval (D : DoubleLiftData X'' q Y Y' Y'') (Φ : (V.hom V').finitePart)
    (Ψ : (V'.hom V'').finitePart) :
    arrowTensor (D.finEval (arrowProduct Φ.val Ψ.val)) = zeroTermFin D.splitting
      ((V'.hom (flipSum V V'')).finHeisenbergOp (stackedStringMapFin Y Y' Y'')
        (arrowProduct Φ.val Ψ.val)) :=
  -- `arrowTensor.leftInverse` inverts `arrowTensor` on its range, the finite part `finitePart`,
  -- which `finHeisenbergOp` and `zeroTermFin` preserve.
  LeftInverse.rightInvOn_range leftInverse_arrowTensor <| range_arrowTensor.ge <|
    zeroTermFin_mem_finitePart D.splitting <|
      finHeisenbergOp_mem_finitePart _ (range_arrowTensor.le ⟨Φ ⊗ₜ Ψ, rfl⟩)

open Finset in
/-- Let `Z` identify `V''` with the part of weight zero of `V` for even weights `w`: `Z.incl` is the
inclusion, and `ε`, `ε''` are the signs of the two forms at the infinite places. Let `Y'` present
`V'` as the definite space on `X'` plus a string of `s'` further basis vectors, `s'` even, with
`Y'.inclX` the embedding of `U(X')` in `U(V')`. Suppose that, in rational coordinates
(`ratCoordMatrix`), `g` is the identity away from weight zero and acts as `g₀` on `V''`. Then
`Z.hom Y' hs' hw` identifies `Hom (X', V'')` with the part of weight zero of `Hom (V', V)`, and the
zero term along the resulting splitting carries the Weil operator of `(Y'.inclX h, g)` to that of
`(h, g₀)`, times `υ(det g ^ (s' / 2) * (det h)⁻¹ ^ r)⁻¹`. Here `r` is the number of indices of
positive weight and `υ` is the splitting character on the norm-one ideles (`upsilonU1`). -/
lemma _root_.New.Seesaw.GradeZeroPart.zeroTerm_hom_omega (Z : GradeZeroPart V V'' w) (hs' : Even s')
    (hw : ∀ i : ι, Even (w i)) {g : G E ε} {g₀ : G E ε''}
    (h_id : ∀ i l : ι, w i ≠ 0 ∨ w l ≠ 0 → V.ratCoordMatrix g i l = if i = l then 1 else 0)
    (h_comm : V.ratCoordMatrix g * Z.incl.map toAdele = Z.incl.map toAdele * V''.ratCoordMatrix g₀)
    (h : G E (1 : X' → ℤˣ)) (f : 𝒮 (V'.hom V)) :
    (Z.hom Y' hs' hw).splitting.zeroTerm (ω (V'.hom V) (G.onHom (Y'.inclX h, g)) f) =
      (WeilData.upsilonU1.val (g.det ^ (s' / 2) * h.det⁻¹ ^ #{i : ι | 0 < w i}) : ℂ)⁻¹ •
        ω ((stdSpace E X').hom V'') (G.onHom (h, g₀)) ((Z.hom Y' hs' hw).splitting.zeroTerm f) := by
  -- On the columns of positive weight, `G.onHom (Y'.inclX h, g)` agrees with a product `C` of two
  -- block diagonal matrices: `g` acts where the weight of `Y'` is negative, `h⁻¹` where `0 < w`.
  -- The scalar of `zeroTerm_omega_of_inclMatrix` is then the inverse of `upsilonU1` at `det C`.
  let C : Matrix (ι × ι') (ι × ι') (𝔸 E) :=
    blockDiagonal (fun l ↦ if Y'.gradeOf l < 0 then V.ratCoordMatrix g else 1) *
      (blockDiagonal fun i ↦ if 0 < w i then (V'.ratCoordMatrix (Y'.inclX h⁻¹))ᵀ
        else 1).submatrix .swap .swap
  refine zeroTerm_omega_of_inclMatrix (Z.hom Y' hs' hw).splitting rfl (C := C) ?_ ?_ ?_ ?_ f
  -- Split the indices of `V'` along `Y'.indexEquiv` and compare the entries by `h_id`. The second
  -- goal says that `C - 1` vanishes where the row weight is at most `0` and at most the column's.
  iterate 2
    · simp [C, ↓reindex_equiv Y'.indexEquiv, ↓@Sum.forall X', ← map_inv, sum_prod_type, HasDegreeGe,
        blockDiagonal_apply, Matrix.ite_apply, ratCoordMatrix_inclX, Matrix.mul_apply,
        Matrix.one_apply, sub_eq_zero]
      grind
  · -- The weight of `Y'` is negative at `j = s' / 2` indices.
    obtain ⟨j, rfl⟩ := hs'
    simp (disch := omega) [C, det_blockDiagonal _, ↓reindex_equiv Y'.indexEquiv, ↓prod_sum_type,
      ↓Fin.prod_univ_add, prod_ite, ite_eq_right, ← two_mul, apply_ite Matrix.det,
      det_ratCoordMatrix, ← Equiv.coe_prodComm, -inv_pow, det_inclX]
  · -- On the rows of weight `≤ 0` the embedding of the zero part intertwines, by `h_comm`.
    simp [← Matrix.ext_iff, Matrix.mul_apply] at h_comm
    simp [HasDegreeGe, GradeZeroPart.splitting, GradeZeroPart.hom, ↓reindex_equiv Y'.indexEquiv,
      ← map_inv, ← sum_mul, sum_prod_type, ← mul_right_comm _ (toAdele _), apply_ite toAdele,
      ← mul_assoc, h_comm, ratCoordMatrix_inclX, inclMatrix, Matrix.mul_apply, Matrix.one_apply]

open Finset in
/-- Let `Y`, `Y'`, `Y''` present hermitian spaces `V`, `V'`, `V''` as definite spaces on `X`, `X'`,
`X₀` plus strings of `s` (odd), `s' = s - 1` and `s'' = s - 1 - 1` further basis vectors. The data
`D` of this pair of steps identify the part of weight zero of `V⁻ ⊕ V''` with `X⁻ ⊕ X''` plus
hyperbolic planes indexed by `q`, and map `U(X₀)` to `U(X'')` by `D.embX`. For characters `a`, `b`
of `[U(1)]`, the operator `tripleWeil a b (g, g', k)` on `Hom (V', V⁻ ⊕ V'')` is the Weil operator
of `(g', g ⊕ k)` times three scalar characters: that of `(g, g')` made from `a`, that of `(g', k)`
made from `b`, and one made from the splitting character `υ` and the ranks of `V'` and `V`.

The zero term along `D.splitting`, down to `Hom (X', X⁻ ⊕ X'')`, carries this operator at
`(g, g', k)`, embedded by `inclX`, to the same operator of the definite spaces at
`(g, g', D.embX k)`, with no further scalar. -/
lemma zeroTerm_splitting_tripleWeil (D : DoubleLiftData X'' q Y Y' Y'') (a b : AutChar E)
    (g : G E (1 : X → ℤˣ)) (g' : G E (1 : X' → ℤˣ)) (k : G E (1 : X₀ → ℤˣ))
    (f : 𝒮 (V'.hom (flipSum V V''))) :
    D.splitting.zeroTerm (tripleWeil a b (Y.inclX g, Y'.inclX g', Y''.inclX k) f) =
      tripleWeil a b (g, g', D.embX k) (D.splitting.zeroTerm f) := by
  -- The constant term is taken in two stages: to the part of weight zero
  -- (`GradeZeroPart.zeroTerm_hom_omega`), then off the hyperbolic planes
  -- (`homTarget_zeroTerm_pairWeil`). Each stage gives a power of `upsilonU1`; the ranks make the
  -- exponents on both sides agree. For example, let the ranks of `V'`, `X`, `X'`, `X''` be even and
  -- those of `V`, `V''` odd, and let `χ`, `χ''` be the base changes of `a`, `b`. The splitting
  -- characters (source, target) are `(χ⁻¹, χ⁻¹ υ)` for `V' → V⁻` and `(χ'', χ'' υ⁻¹)` for
  -- `V' → V''`, but `(χ⁻¹, χ⁻¹)` for `X' → X⁻` and `(χ'', χ'')` for `X' → X''`; in the product of
  -- the characters of the targets `υ` cancels.
  let r := G.sum (g.neg, D.embX k)
  let P := removePlanes q (flipSum (stdSpace E X) (stdSpace E X''))
  let r' := G.sum (s := hyperbolicSigns q) (1, r)
  obtain ⟨h_k, h_i⟩ : r'.adeleMatrix * P.kAdelic = P.kAdelic ∧
      r'.adeleMatrix * P.iAdelic = P.iAdelic * r.adeleMatrix := by
    constructor <;> simp [P, r', kAdelic, iAdelic, Space.ratMap, removePlanes, hyperbolicSum, sum,
      blockGL, -coe_units_inv, fromRows_map, fromBlocks_mul_fromRows, fromBlocks_multiply]
  have h_planes : ∀ f, (P.homTarget (stdSpace E X')).zeroTerm (ω _ (.onHom (g', r')) f) =
      ((WeilData.upsilonU1.1 g'.det).1 : ℂ) ^ card q •
        ω _ (.onHom (g', r)) ((P.homTarget (stdSpace E X')).zeroTerm f) := by
    simpa [pairWeil, inv_smul_eq_iff₀, r'] using P.homTarget_zeroTerm_pairWeil (stdSpace E X')
      1 1 r' r 1 (by simp [ActsOnFrame, h_k]) (by simp [h_i]) g'
  have h_det : (G.sum ((Y.inclX g).neg, Y''.inclX k)).det = (Y.inclX g).det * (Y''.inclX k).det :=
    Subtype.ext (by simp)
  simp only [splitting, homZeroPart, tripleWeil, _root_.smul_apply, map_smul, zeroTerm_comp]
  rw [GradeZeroPart.zeroTerm_hom_omega, h_det, map_smul, h_planes]
  · -- Only the scalars remain: the exponents of `upsilonU1` at the three determinants match by the
    -- rank formulas, as `s'` and `card ι + card ι''` are even.
    have h_rank : card (ι ⊕ ι'') = card ((q ⊕ q) ⊕ X ⊕ X'') +
        2 * card {i // 0 < (Y.gradeOf ⊕ᵥ Y''.gradeOf) i} := D.zeroPart.splitting.card_eq
    have h_rank' : card (X' ⊕ Fin s') = card ι' := card_congr Y'.indexEquiv
    obtain ⟨h_odd, h_middle, h_last, -⟩ := D.toHasConsecutiveStrings
    have h_par : Even (card ι + card ι'') := D.even_card_add
    simp [smul_smul, D.det_embX, rankTwist, Odd, Even, Fintype.card_subtype,
      det_inclX] at h_rank h_rank' h_odd h_par ⊢
    congr 1
    norm_cast
    refine congrArg _ (Additive.ofMul.injective ?_)
    simp
    match_scalars <;> omega
  · -- The group element is the identity away from weight zero.
    simp [reindex_equiv Y.indexEquiv, reindex_equiv Y''.indexEquiv, ratCoordMatrix_sum,
      ratCoordMatrix_inclX, Matrix.one_apply]
  · -- It is intertwined with `r'` by the embedding, which is `D.intertwines`.
    simp [hyperbolicSum, r', r, D.intertwines, ratCoordMatrix_sum]

/-- Let `Y`, `Y'`, `Y''` present `V`, `V'`, `V''` as definite spaces on `X`, `X'`, `X₀` plus strings
of lengths `s` (odd), `s - 1` and `s - 1 - 1`, and let the data `D` identify the part of weight zero
of `V⁻ ⊕ V''` with `X⁻ ⊕ X''` plus hyperbolic planes indexed by `q`; `D.embX` maps `U(X₀)` to
`U(X'')`. Finite data are elements of `finitePart`, the span of the finite translates of the vacuum.
`arrowProduct` joins such data `Φ` on `Hom (V, V')` and `Φ'` on `Hom (V', V'')`, and `D.finEval`
sends the result to a tensor of finite data on `Hom (X, X')` and `Hom (X', X'')`.

This evaluation is equivariant: if `Φ`, `Φ'` are moved by finite points `g, g', k` of the unitary
groups of `X, X', X₀`, embedded by `inclXFin`, then the tensor moves by `(g, g')` and `(g', k')`,
where `D.embX (1, k) = (1, k')`. -/
lemma finEval_arrowProduct_equivariant (D : DoubleLiftData X'' q Y Y' Y'') (a b : AutChar E)
    {g : Gf E X} {g' : Gf E X'} {k : Gf E X₀} {k' : Gf E X''} (hk' : D.embX (1, k) = (1, k'))
    (Φ : (V.hom V').finitePart) (Φ' : (V'.hom V'').finitePart) :
    D.finEval (arrowProduct (liftWeilFin a (Y.inclXFin g, Y'.inclXFin g') Φ).val
        (liftWeilFin b (Y'.inclXFin g', Y''.inclXFin k) Φ').val) =
      TensorProduct.map (liftWeilFin a (g, g')) (liftWeilFin b (g', k'))
        (D.finEval (arrowProduct Φ.val Φ'.val)) := by
  -- Apply `arrowTensor` to the right side and move `tripleWeil` inside the constant term
  -- (`zeroTerm_splitting_tripleWeil`). There it passes `integrated` and the translation by
  -- `stackedStringMapFin`, because the elements `inclX` fix `Y.stringMap Y'` and `Y'.stringMap Y''`
  -- (`inclX_mul_stringMap_mul_inclX_inv`).
  let W := tripleWeil (V := V) (V' := V') (V'' := V'') a b
    (Y.inclX (1, g), Y'.inclX (1, g'), Y''.inclX (1, k))
  -- These elements have trivial real part, so they do not move a Fock vector `v`.
  have h_comm (v f) : W ((V'.hom (flipSum V V'')).integrated v f) =
      (V'.hom (flipSum V V'')).integrated v (W f) := by
    simp [W, tripleWeil, omega_integrated, inclX_inr, G.onHom_eq, G.sum, G.neg, ← Pi.one_def,
      MulEquiv.prodCongr, Prod.mk_one_one]
  -- Hence the finite constant term, too, carries `W` to the operator of the definite spaces.
  have h_equivariant (f : 𝒮 (V'.hom (flipSum V V''))) :
      tripleWeil a b ((1, g), (1, g'), 1, k') (zeroTermFin D.splitting f) =
        zeroTermFin D.splitting (W f) := by
    simp [zeroTermFin, ← h_comm, W, D.zeroTerm_splitting_tripleWeil, hk']
  -- The adelic point of `stackedStringMapFin` is the pair of the finite parts of `Y.stringMap Y'`
  -- and `Y'.stringMap Y''`.
  have h_point : finVec (stackedStringMapFin Y Y' Y'') = V'.homAtPoint (flipSum V V'')
      (fromRows (V.formAdjoint V' (((0, 1) : 𝔸 E) • Y.stringMap Y'))
        (((0, 1) : 𝔸 E) • Y'.stringMap Y'')) := by
    ext <;> simp [finVec, stackedStringMapFin, homAtPoint, matrixToVec, stackedStringMap,
      formAdjoint, Prod.fst_sum, Prod.snd_sum, Matrix.mul_apply]
  rw [← leftInverse_arrowTensor (TensorProduct.map _ _ _), arrowTensor_map_liftWeilFin,
    arrowTensor_finEval, h_equivariant]
  -- Split the translation over the two factors (`homHeisenbergOp_arrowProduct`,
  -- `arrowProduct_twistedPairWeil`) and commute on each (`pairWeil_homHeisenbergOp`).
  simp [W, finEval, finHeisenbergOp, h_point, homHeisenbergOp_arrowProduct, ← inclX_inr,
    ← arrowProduct_twistedPairWeil, pairWeil_homHeisenbergOp, inclX_mul_stringMap_mul_inclX_inv]

end DoubleLiftData

variable (Y Y' Y'')

/-! ### The two kinds of pairs -/

/-- The pair data for strings of lengths s (odd, s ≠ 1), s − 1 and s − 2, with
`Y'.genericConst = Y.genericConst` and `card ι + card ι''` even: one hyperbolic plane, spanned by
the middle vectors z of Y and z' of Y'', is removed. -/
def middleDoubleLift (h_string : HasConsecutiveStrings Y Y' Y'') (h_card : Even (card ι + card ι''))
    (hs : s ≠ 1) : DoubleLiftData X₀ Unit Y Y' Y'' :=
  have h_odd : Odd s := h_string.odd_length
  have h_middle : s' = s - 1 := h_string.length_middle
  have h_last : s'' = s' - 1 := h_string.length_last
  have h_const : Y'.genericConst = Y.genericConst := h_string.c_eq
  -- `z` and `z'` are the middle string vectors of `V` and `V''`; `j` lists `X` and `X₀`.
  let z (_ : Unit) : ι ⊕ ι'' := Sum.inl (Y.indexEquiv (Sum.inr ⟨s / 2, by grind⟩))
  let z' (_ : Unit) : ι ⊕ ι'' := Sum.inr (Y''.indexEquiv (Sum.inr ⟨s'' / 2, by grind⟩))
  let j := Sum.map (Y.indexEquiv ∘ Sum.inl) (Y''.indexEquiv ∘ Sum.inl)
  { zeroPart :=
      { index := ⟨z ⊕ᵥ z' ⊕ᵥ j, by simp [j, z, z', Injective]⟩
        mem_range_index := by
          simp [j, z, z', ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Fin.ext_iff,
            ← Embedding.toFun_eq_coe, sub_eq_zero]
          grind
        -- The hyperbolic plane has the basis `(z - z') / (2 N)`, `z + z'`.
        incl := fromCols (fromCols ((2 * N)⁻¹ • (inclMatrix E z - inclMatrix E z'))
          (inclMatrix E z + inclMatrix E z')) (inclMatrix E j)
        incl_eq_zero := by
          simp [j, z, z', ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, inclMatrix,
            Matrix.one_apply, sub_eq_zero]
          grind
        -- `z` has norm `N` in `V⁻` and `z'` has norm `-N`.
        gram_incl := by
          simp [j, z, z', Y.gram_eq, Y''.gram_eq, inclMatrix,
            conjTranspose_fromCols_eq_fromRows_conjTranspose, flipSpace, gradedGram, hyperbolicSum,
            ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
          grind [Y.N_ne_zero_and_star_eq]
        grade_add_eq_zero := by
          simp [↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Y.gram_eq, Y''.gram_eq,
            flipSpace, gradedGram]
          grind }
    toHasConsecutiveStrings := h_string
    even_card_add := h_card
    embX := MonoidHom.id (G E (1 : X₀ → ℤˣ))
    det_embX := by simp
    intertwines := by
      simp [j, z, z', ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv,
        ratCoordMatrix_inclX, inclMatrix, fromCols_map, ← Matrix.ext_iff, Matrix.mul_apply,
        Matrix.one_apply]
    gradeOne := ⟨fun _ ↦ ⟨Y'.indexEquiv (Sum.inr ⟨s'' / 2, by grind⟩), by grind [gradeOf]⟩,
      by simp [Injective]⟩
    stackedStringMap_apply := by
      simp [j, z, z', ↓reindex_equiv Y'.indexEquiv, ↓Y.formAdjoint_apply Y', apply_ite star,
        stackedStringMap, stringMap, ← Embedding.toFun_eq_coe, inclMatrix, Matrix.one_apply,
        gradedGram, stringReversal]
      grind [Y.N_ne_zero_and_star_eq] }

/-- The pair data for s = 1 (so Y' and Y'' have no string), N = pp̄,
`Y'.genericConst = Y.genericConst` and `card ι + card ι''` even: no plane is removed, and z/p, z the
string vector of Y, is adjoined to X₀ as last basis vector of X''. -/
def lastDoubleLift (h_string : HasConsecutiveStrings Y Y' Y'') (h_card : Even (card ι + card ι''))
    (hp : p * star p = N) (hs : s = 1) : DoubleLiftData (X₀ ⊕ Unit) Empty Y Y' Y'' :=
  have h_middle : s' = s - 1 := h_string.length_middle
  have h_last : s'' = s' - 1 := h_string.length_last
  -- All indices have weight zero here: those of `X`, those of `X₀` and the string vector of `V`.
  let j := isEmptyElim ⊕ᵥ (Sum.inl ∘ Y.indexEquiv ∘ Sum.inl ⊕ᵥ (Sum.inr ∘
    Y''.indexEquiv ∘ Sum.inl ⊕ᵥ fun _ : Unit ↦ Sum.inl (Y.indexEquiv (Sum.inr ⟨0, hs.ge⟩))))
  { zeroPart :=
      { index := ⟨j, by simp [j, Injective]⟩
        mem_range_index := by
          simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv,
            ← Embedding.toFun_eq_coe, sub_eq_zero]
          grind
        incl :=
          of fun a b ↦ if a = j b then if b = Sum.inr (Sum.inr (Sum.inr ())) then p⁻¹ else 1 else 0
        incl_eq_zero := by
          simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, sub_eq_zero]
          grind
        -- The string vector has norm `N = p * star p` in `V⁻`; divided by `p` it has norm `1`.
        gram_incl := by
          simp [j, Y.gram_eq, Y''.gram_eq, apply_ite star, flipSpace, gradedGram, hyperbolicSum,
            ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
          grind [Y.N_ne_zero_and_star_eq]
        grade_add_eq_zero := by
          simp [↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Y.gram_eq, Y''.gram_eq,
            flipSpace, gradedGram]
          grind }
    toHasConsecutiveStrings := h_string
    even_card_add := h_card
    -- `k` acts on `X₀` and fixes the last basis vector.
    embX := MonoidHom.comp (G.blockEmb (e := Equiv.refl (X₀ ⊕ Unit)) Sum.elim_one_one.symm)
      (MonoidHom.inl (G E (1 : X₀ → ℤˣ)) (G E (1 : Unit → ℤˣ)))
    det_embX := by simp [G.blockEmb, Subtype.ext_iff]
    intertwines := by
      simp [j, ↓reindex_equiv Y.indexEquiv, ↓reindex_equiv Y''.indexEquiv, Finset.univ_eq_empty,
        ratCoordMatrix_inclX, G.blockEmb, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply]
    gradeOne := .ofIsEmpty
    stackedStringMap_apply := by
      simp [j, ↓reindex_equiv Y'.indexEquiv, ↓Y.formAdjoint_apply Y', Finset.univ_eq_empty,
        stackedStringMap, stringMap, ← Embedding.toFun_eq_coe, gradedGram, stringReversal]
      grind }

end EdgePair

end New.Seesaw

/-! ## Gradings of the Y_k and evaluation of consecutive pairs of edges -/

namespace New.Data

open Seesaw WeilData NeZero

variable {P : Parameters} {D : Data P}

/-- The grading of `Y_k` as `X_k` plus a string of length `2 ϱ + 1 - k`, indexed by
`D.indexEquivY k`. As `D.m = 2 ϱ + 2`, the hypothesis says `k < D.m` and the length is
`D.m - 1 - k`. The constant of the generic character, `-(j * (D.M * P.deltaE D.towerExp))⁻¹` with
`j` the purely imaginary element of `New.WeilData`, does not depend on `k`. -/
def gradingY (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1 := by omega) :
    Grading (D.spaceY k) D.N (D.X k) (2 * D.ϱ + 1 - k) where
  indexEquiv := D.indexEquivY k (by grind)
  gram_eq := D.spaceY_gram_eq k (by grind)
  N_ne_zero_and_star_eq := by simp [ne]
  -- `genericConst` is nonzero as `P.deltaE D.towerExp` generates the different, and fixed by
  -- conjugation as `j` and `P.deltaE D.towerExp` are both purely imaginary
  genericConst := ⟨-(j * (D.M * P.deltaE D.towerExp) : D.E)⁻¹, by
               simp [ne, ne_zero_of_differentIdeal_eq_span P.differentIdeal_eq_span_deltaE,
                 ← coe_star_ringOfIntegers, P.star_deltaE, j_ne_zero]⟩

/-- For `M = D.m`, the grading of `Y_M` (whose Gram matrix is `1`) as `D.InitIndex M`, a set of
`n_M - 1` indices in grade 0, plus a string of length 0. -/
def lastGrading {M : ℕ} (e : D.m = M) : Grading (D.spaceY M) D.N (D.InitIndex M) 0 :=
  e ▸ { indexEquiv := (Equiv.sumEmpty (D.InitIndex D.m) (Fin 0)).trans D.lastIndexEquiv.symm
        gram_eq := D.isStd_spaceY_last.std_induction
          (funext₂ (by simp [gradedGram, Matrix.one_apply]))
        N_ne_zero_and_star_eq := by simp [ne]
        genericConst := ⟨1, by simp⟩ }

/-- The finite evaluation `New.Seesaw.DoubleLiftData.finEval` of the double lift
Y_{2i} → Y_{2i+1} → Y_{2i+2}: for the middle double lift if i < ϱ, the last double lift if i = ϱ,
and 0 beyond. -/
def doubleLiftEvalY (i : ℕ) := by
  refine if _ : i < D.ϱ then
    (middleDoubleLift (D.gradingY (2 * i)) (D.gradingY (2 * i + 1)) (D.gradingY (2 * i + 2))
      ⟨?_, ?_, ?_, ?_⟩ ?_ ?_).finEval
  else if _ : D.ϱ = i then
    -- the last pair, which ends in the space with the trivial grading
    (lastDoubleLift (D.gradingY (2 * i)) (D.gradingY (2 * i + 1)) (D.lastGrading ?_)
      ⟨?_, ?_, ?_, ?_⟩ ?_ congr($D.piN_mul_star) ?_).finEval
  else 0
  -- what is left: lengths of the strings, parity of the ranks, that the constants `genericConst`
  -- agree, and that the last double lift ends at `D.m`
  all_goals try simp [gradingY]
  all_goals grind

/-- The natural number `M ^ (f n²)`, with `M = p₀ p₁`, `f` the number of infinite places of `E` and
`n = n_m` the rank `D.n D.m`. -/
abbrev residueMatrixCount : ℕ := D.M ^ (D.f * D.n D.m ^ 2)

/-- For finite adelic points `y k` of the unitary groups, the datum `New.Data.pointDatumY ϑ k` on
Hom(Y_k, Y_{k+1}) moved by `(y k, y (k + 1))` under the finite Weil representation
`New.Seesaw.liftWeilFin` with the character `D.chainChar ϑ (k + 1)` of lift `k + 1`. -/
def translatedPointDatumY (ϑ : D.TameChar) (y : ∀ _ : ℕ, _) (k : ℕ) :=
  liftWeilFin (D.chainChar ϑ (k + 1)) (y k, y (k + 1)) (pointDatumY ϑ k)

/-- The finite evaluation `New.Data.doubleLiftEvalY` of pair i on the data of lifts 2i+1 and 2i+2,
moved by (y_{2i}, y_{2i+1}) and (y_{2i+1}, y_{2i+2}) as in `New.Data.translatedPointDatumY`. -/
def evaluatedDatum (ϑ : D.TameChar) y (i : ℕ) :=
  D.doubleLiftEvalY i
    (arrowProduct (translatedPointDatumY ϑ y (2 * i)).1 (translatedPointDatumY ϑ y (2 * i + 1)).1)

end New.Data

end

end GrhPort1

-- Lib.CM.FormalGroup.PrimeNotation
section GrhPort2

/-!
# Notation at a prime, and elements of prime-power norm at split primes

For primes `p` and `d ≡ 7 mod 8`, the file defines the numbers and sets of exponents attached to `p`
and the imaginary quadratic field `K = ℚ(√-d)`, and computes them when `p` is split, inert or
ramified. For a prime `p` that splits in `K`, it then finds an element whose norm is a power of `p`
and whose conjugate is a unit at the `p`-adic place.

The statements use the following notions, for primes `p` and `d`; from `piPrime_mem_quadInt` on,
`d ≡ 7 mod 8` is assumed, and `quadInt d` is the ring of integers of `K` inside `ℂ`.

* `chiK d p`: the Legendre symbol `(p / d)`; for `d ≡ 7 mod 8` it is `1`, `-1`, `0` when `p` is
  split, inert, ramified in `K`.
* `primeNorm d p`, also written `q_p`: `p ^ 2` if `(p / d) = -1`, and `p` otherwise.
* `ιₚ : ℂ →+* ℂ_[p]`: the embedding given by an instance `PadicPlace p`; the valuation `v` of
  `ℂ_[p]` with `v(p) = 1` is expressed by `‖x‖ = p ^ (-v(x))`.

## Main definitions and results

* `New.piPrime`, `New.piPrimeValuation`: the number `π_p`, which is `√-d` for `p = d` and `p`
  otherwise, and its valuation `v(π_p)`, which is `1 / 2` for `p = d` and `1` otherwise.
* `New.varpiValuation`, `New.gammaPrime`: the numbers `ρ_p = v(π_p) / (q_p - 1)` and
  `γ_p = 1 / (p - 1) - ρ_p`.
* `New.partnerExponents`, `New.positivePartnerExponents`: the sets `I_p°` and `I_p`. The set `I_p°`
  consists of the odd numbers if `p` is inert, of all numbers if `p = d`, and is empty if `p`
  splits; `I_p` consists of its positive elements.
* `New.hasSum_gammaPrime`: `γ_p = v(π_p) ∑_{e ∈ I_p} p⁻ᵉ`.
* `New.piPrime_mul_conj`, `New.norm_piPrime`, `New.norm_piPrime_eq_rpow_pow`: the norm of `π_p` at a
  non-split prime, its valuation, and the relation `v(π_p) = (q_p - 1) ρ_p`.
* `New.exists_mul_conj_eq_pow`: for a prime `p` that splits in `K` there is an `α` in the ring of
  integers with `α ᾱ` a positive power of `p` and `ᾱ` a `p`-adic unit; the proof takes a generator
  of a power of the prime of `K` induced by the `p`-adic place.

## Relation to the literature

Known result: decomposition of primes in `ℚ(√-d)` and elements of prime-power norm at split primes.
The existence of `α` follows from the finiteness of the class group. The numbers `ρ_p`, `γ_p` and
the sets of exponents are notation, and the sum for `γ_p` is a geometric series.
-/

section PrimeNotation

open ComplexConjugate

namespace New
/-- The number `π_p`, as a complex number: `√-d = I * √d` if `p = d`, and `p` otherwise. -/
noncomputable def piPrime (d p : ℕ) : ℂ := if p = d then .I * √d else p

lemma exists_primeNorm_eq_pow (d p : ℕ) [Fact d.Prime] [Fact p.Prime] :
    ∃ e : ℕ, e ≠ 0 ∧ primeNorm d p = p ^ e := by
  by_cases h : chiK d p = -1
  · exact ⟨2, two_ne_zero, by simp [primeNorm, h]⟩
  · exact ⟨1, one_ne_zero, by simp [primeNorm, h]⟩

lemma one_lt_primeNorm (d p : ℕ) [Fact d.Prime] [Fact p.Prime] : 1 < primeNorm d p := by
  grind [exists_primeNorm_eq_pow d p, Nat.one_lt_pow, (Fact.out : p.Prime).one_lt]

/-- For primes `d` and `p`, the prime `p` is coprime to `q_p - 1`, where `q_p = primeNorm d p`. -/
lemma coprime_primeNorm_sub_one (d p : ℕ) [Fact d.Prime] [Fact p.Prime] :
    p.Coprime (primeNorm d p - 1) := by
  obtain ⟨e, he, h_eq⟩ := exists_primeNorm_eq_pow d p
  have h_dvd : p ∣ primeNorm d p := by simp [h_eq, dvd_pow_self p he]
  exact ((Nat.coprime_self_sub_right (one_lt_primeNorm d p).le).2 (by simp)).coprime_dvd_left h_dvd

instance (d p : ℕ) [Fact d.Prime] [Fact p.Prime] : NeZero (primeNorm d p - 1) :=
  ⟨Nat.sub_ne_zero_of_lt (one_lt_primeNorm d p)⟩

/-! ### The numbers `v(π_p)`, `ρ_p` and `γ_p` -/

/-- The valuation `v(π_p)` of the number `π_p = piPrime d p`, with `v(p) = 1`: it is `1 / 2` if
`p = d`, and `1` otherwise (see `New.norm_piPrime`). -/
noncomputable def piPrimeValuation (d p : ℕ) : ℝ := if p = d then 1 / 2 else 1

lemma piPrimeValuation_self (d : ℕ) : piPrimeValuation d d = 1 / 2 := ite_eq_left rfl

lemma piPrimeValuation_of_ne {d p : ℕ} (hd : p ≠ d) : piPrimeValuation d p = 1 := ite_eq_right hd

lemma piPrimeValuation_pos (d p : ℕ) : 0 < piPrimeValuation d p := by
  unfold piPrimeValuation
  positivity

lemma piPrimeValuation_le_one (d p : ℕ) : piPrimeValuation d p ≤ 1 := by
  unfold piPrimeValuation
  split_ifs <;> norm_num

lemma half_le_piPrimeValuation (d p : ℕ) : 1 / 2 ≤ piPrimeValuation d p := by
  grind [piPrimeValuation]

lemma chiK_self (d : ℕ) [Fact d.Prime] : chiK d d = 0 := by
  simpa using chiK_cases d d

lemma ne_of_chiK_ne_zero {d p : ℕ} [Fact d.Prime] (hp : chiK d p ≠ 0) : p ≠ d :=
  fun h ↦ hp (by rw [h, chiK_self])

/-- The number `ρ_p = v(π_p) / (q_p - 1)`, where `v(π_p) = piPrimeValuation d p` and
`q_p = primeNorm d p`. For primes `p` and `d ≡ 7 mod 8` it is `1 / (p - 1)`, `1 / (p² - 1)`,
`1 / (2 p - 2)` when `p` is split, inert, ramified in `ℚ(√-d)`. -/
noncomputable def varpiValuation (d p : ℕ) [Fact d.Prime] : ℝ :=
  piPrimeValuation d p / (primeNorm d p - 1)

lemma varpiValuation_of_split {d p : ℕ} [Fact d.Prime] (h_split : chiK d p = 1) :
    varpiValuation d p = 1 / (p - 1) := by
  have hd : p ≠ d := ne_of_chiK_ne_zero (by simp [h_split])
  simp [varpiValuation, primeNorm, h_split, piPrimeValuation_of_ne hd]

lemma varpiValuation_of_inert {d p : ℕ} [Fact d.Prime] (h_inert : chiK d p = -1) :
    varpiValuation d p = 1 / (p ^ 2 - 1) := by
  have hd : p ≠ d := ne_of_chiK_ne_zero (by simp [h_inert])
  simp [varpiValuation, primeNorm, h_inert, piPrimeValuation_of_ne hd]

lemma varpiValuation_self (d : ℕ) [Fact d.Prime] : varpiValuation d d = 1 / (2 * d - 2) := by
  grind [varpiValuation, piPrimeValuation_self d, chiK_self d]

lemma varpiValuation_nonneg (d p : ℕ) [Fact p.Prime] [Fact d.Prime] : 0 ≤ varpiValuation d p :=
  div_nonneg (piPrimeValuation_pos d p).le (sub_nonneg.2 (mod_cast (one_lt_primeNorm d p).le))

/-- For primes `d` and `p`, the number `ρ_p = varpiValuation d p` is at most `1 / (p - 1)`. -/
lemma varpiValuation_le_one_div_sub_one (d p : ℕ) [Fact d.Prime] [Fact p.Prime] :
    varpiValuation d p ≤ 1 / ((p : ℝ) - 1) := by
  have h_le : p ≤ primeNorm d p := by grind [Nat.le_self_pow]
  exact div_le_div₀ zero_le_one (piPrimeValuation_le_one d p)
    (sub_pos.2 (mod_cast (Fact.out : p.Prime).one_lt)) (sub_le_sub_right (mod_cast h_le) 1)

/-- The number `γ_p = 1 / (p - 1) - ρ_p`, where `ρ_p = varpiValuation d p`. For primes `p` and
`d ≡ 7 mod 8` it is `0`, `p / (p² - 1)`, `1 / (2 p - 2)` when `p` is split, inert, ramified in
`ℚ(√-d)`. -/
noncomputable def gammaPrime (d p : ℕ) [Fact d.Prime] : ℝ := 1 / (p - 1) - varpiValuation d p

lemma gammaPrime_of_split {d p : ℕ} [Fact d.Prime] (h_split : chiK d p = 1) :
    gammaPrime d p = 0 := by
  rw [gammaPrime, varpiValuation_of_split h_split, sub_self]

/-- If the prime `p` is inert, that is, `chiK d p = (p / d) = -1`, then `γ_p = p / (p² - 1)`. -/
lemma gammaPrime_of_inert {d p : ℕ} [Fact d.Prime] [Fact p.Prime] (h_inert : chiK d p = -1) :
    gammaPrime d p = p / (p ^ 2 - 1) := by
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have h_sq : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  grind [gammaPrime, varpiValuation_of_inert h_inert]

lemma gammaPrime_self (d : ℕ) [Fact d.Prime] : gammaPrime d d = 1 / (2 * d - 2) := by
  have hd : (1 : ℝ) < d := mod_cast (Fact.out : d.Prime).one_lt
  grind [gammaPrime, varpiValuation_self d]

lemma gammaPrime_nonneg (d p : ℕ) [Fact d.Prime] [Fact p.Prime] : 0 ≤ gammaPrime d p :=
  sub_nonneg.2 (varpiValuation_le_one_div_sub_one d p)

lemma gammaPrime_le_one_div (d p : ℕ) [Fact d.Prime] [Fact p.Prime] :
    gammaPrime d p ≤ 1 / ((p : ℝ) - 1) :=
  sub_le_self _ (varpiValuation_nonneg d p)

lemma gammaPrime_le_one (d p : ℕ) [Fact d.Prime] [Fact p.Prime] : gammaPrime d p ≤ 1 := by
  have hp : (2 : ℝ) ≤ p := mod_cast (Fact.out : p.Prime).two_le
  exact (gammaPrime_le_one_div d p).trans (div_le_one_of_le₀ (by linarith) (by linarith))

/-! ### The sets `I_p°` and `I_p` of exponents -/

/-- The set `I_p°` of exponents at a prime `p`: the odd numbers if the Legendre symbol `chiK d p` is
`-1`, all numbers if `p = d`, and none otherwise; for `d ≡ 7 mod 8` these cases are `p` inert,
ramified, split in `ℚ(√-d)`. The partners of an infinite place `τ` are the places `-p ^ e τ`
(`New.Parameters.partner`) with `e` in this set. -/
def partnerExponents (d p : ℕ) [Fact d.Prime] : Set ℕ := {e : ℕ | p = d ∨ chiK d p = -1 ∧ Odd e}

/-- The set `I_p` of the positive elements of `I_p° = partnerExponents d p`: the odd numbers if
`chiK d p = -1`, all positive numbers if `p = d`, and none otherwise. -/
def positivePartnerExponents (d p : ℕ) [Fact d.Prime] : Set ℕ :=
  {e : ℕ | 0 < e ∧ e ∈ partnerExponents d p}

lemma mem_partnerExponents {d p e : ℕ} [Fact d.Prime] :
    e ∈ partnerExponents d p ↔ p = d ∨ chiK d p = -1 ∧ Odd e := Iff.rfl

lemma mem_positivePartnerExponents {d p e : ℕ} [Fact d.Prime] :
    e ∈ positivePartnerExponents d p ↔ 0 < e ∧ e ∈ partnerExponents d p := Iff.rfl

noncomputable instance (d p : ℕ) [Fact d.Prime] : DecidablePred (· ∈ partnerExponents d p) :=
  fun _ ↦ decidable_of_iff _ mem_partnerExponents.symm

noncomputable instance (d p : ℕ) [Fact d.Prime] :
    DecidablePred (· ∈ positivePartnerExponents d p) :=
  fun _ ↦ decidable_of_iff _ mem_positivePartnerExponents.symm

lemma chiK_ne_one_of_mem_partnerExponents {d p e : ℕ} [Fact d.Prime]
    (he : e ∈ partnerExponents d p) : chiK d p ≠ 1 := by
  obtain rfl | ⟨h_inert, -⟩ := he <;> simp [↓chiK_self, *]

lemma one_mem_positivePartnerExponents {d p : ℕ} [Fact d.Prime] [Fact p.Prime]
    (hp : chiK d p ≠ 1) : 1 ∈ positivePartnerExponents d p := by
  obtain ⟨hd, -⟩ | ⟨-, h_split | h_inert⟩ := chiK_cases d p <;>
    simp_all [mem_positivePartnerExponents, mem_partnerExponents]

lemma partnerExponents_of_inert {d p : ℕ} [Fact d.Prime] (h_inert : chiK d p = -1) :
    partnerExponents d p = {e : ℕ | Odd e} := by
  simp [partnerExponents, h_inert, ne_of_chiK_ne_zero (d := d) (p := p) (by simp [h_inert])]

lemma positivePartnerExponents_of_split {d p : ℕ} [Fact d.Prime] (h_split : chiK d p = 1) :
    positivePartnerExponents d p = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, he⟩ ↦ chiK_ne_one_of_mem_partnerExponents he h_split

/-- For primes `d` and `p`, the number `(1 - χ_K(p) ^ e) / 2` is `v(π_p)` if `e ∈ I_p`, and `0`
otherwise. Here `χ_K(p) = chiK d p` is the Legendre symbol `(p / d)`,
`v(π_p) = piPrimeValuation d p` and `I_p = positivePartnerExponents d p`. -/
lemma one_sub_chiK_pow_div_two (d p e : ℕ) [Fact d.Prime] [Fact p.Prime] :
    ((1 - chiK d p ^ e) / 2 : ℝ) =
      if e ∈ positivePartnerExponents d p then piPrimeValuation d p else 0 := by
  simp only [mem_positivePartnerExponents, mem_partnerExponents, piPrimeValuation]
  obtain ⟨hd, h_zero⟩ | ⟨hd, h_split | h_inert⟩ := chiK_cases d p
  · rw [h_zero]
    cases e <;> simp [hd]
  · simp [hd, h_split]
  · obtain he | he := e.even_or_odd
    · simp [hd, h_inert, he.neg_one_pow, Nat.not_odd_iff_even.2 he]
    · simp [hd, h_inert, he.neg_one_pow, he, he.pos]

/-- For primes `d` and `p`, the number `γ_p = gammaPrime d p` (defined as
`1 / (p - 1) - varpiValuation d p`) equals the sum of `v(π_p) p⁻ᵉ` over
`e ∈ I_p = positivePartnerExponents d p`. Here `v(π_p) = piPrimeValuation d p` is `1/2` if `p = d`
and `1` otherwise. `I_p` consists of the positive odd numbers if `chiK d p = -1`, of all positive
numbers if `p = d`, and is empty otherwise (for `d ≡ 7 mod 8`: `p` inert, ramified, split in
`ℚ(√-d)`). -/
lemma hasSum_gammaPrime (d p : ℕ) [Fact d.Prime] [Fact p.Prime] :
    HasSum
      (fun e : ℕ ↦ if e ∈ positivePartnerExponents d p then piPrimeValuation d p / p ^ e else 0)
      (gammaPrime d p) := by
  -- With `χ = chiK d p`, the `e`-th term is `(p⁻¹ ^ e - (χ / p) ^ e) / 2`: half the difference
  -- of two geometric series.
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have h_inv : |(p : ℝ)⁻¹| < 1 := by simp [inv_lt_one_of_one_lt₀ hp]
  have h_quot : |(chiK d p / p : ℝ)| < 1 := by
    obtain ⟨-, hχ⟩ | ⟨-, hχ | hχ⟩ := chiK_cases d p <;>
      simp [hχ, neg_div, inv_lt_one_of_one_lt₀ hp]
  have h_term (e : ℕ) :
      (if e ∈ positivePartnerExponents d p then piPrimeValuation d p / p ^ e else 0) =
        ((p : ℝ)⁻¹ ^ e - (chiK d p / p) ^ e) / 2 := by
    rw [← zero_div ((p : ℝ) ^ e), ← ite_div, ← one_sub_chiK_pow_div_two, div_pow, inv_pow]
    ring
  have h_value : gammaPrime d p = ((1 - (p : ℝ)⁻¹)⁻¹ - (1 - chiK d p / p : ℝ)⁻¹) / 2 := by
    have h_sq : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    obtain ⟨rfl, h_zero⟩ | ⟨-, h_split | h_inert⟩ := chiK_cases d p
    · rw [gammaPrime_self, h_zero]
      grind
    · simp [gammaPrime_of_split h_split, h_split]
    · rw [gammaPrime_of_inert h_inert, h_inert]
      grind
  simp only [h_term, h_value]
  exact ((hasSum_geometric_of_abs_lt_one h_inv).sub
    (hasSum_geometric_of_abs_lt_one h_quot)).div_const 2

/-- For primes `d` and `p` and a real number `c`, the sum of `c p⁻ᵉ` over
`e ∈ I_p = positivePartnerExponents d p` is `c γ_p / v(π_p)`, where `γ_p = gammaPrime d p` and
`v(π_p) = piPrimeValuation d p`. -/
lemma hasSum_div_pow_positivePartnerExponents (d p : ℕ) [Fact d.Prime] [Fact p.Prime] (c : ℝ) :
    HasSum (fun e : ℕ ↦ if e ∈ positivePartnerExponents d p then (c / p ^ e : ℝ) else 0)
      (c * gammaPrime d p / piPrimeValuation d p) := by
  exact (((hasSum_gammaPrime d p).mul_left c).div_const (piPrimeValuation d p)).congr_fun
    (by grind [piPrimeValuation_pos d p])

/-! ### The norm and the valuation of `π_p` -/

lemma piPrime_mem_quadInt (d : ℕ) {p : ℕ} [PrimeSevenModEight d] : piPrime d p ∈ quadInt d := by
  unfold piPrime
  split_ifs
  exacts [I_mul_sqrt_mem_quadInt d, natCast_mem _ p]

lemma piPrime_ne_zero (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] :
    piPrime d p ≠ 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  unfold piPrime
  split_ifs <;> simp_all

/-- For primes `p` and `d ≡ 7 mod 8` such that `p` does not split in `K = ℚ(√-d)`, that is,
with Legendre symbol `chiK d p = (p / d) ≠ 1`, the number `π_p = piPrime d p` (which is `√-d` if
`p = d` and `p` otherwise) has the norm `q_p = primeNorm d p`, which is `p ^ 2` if `p` is inert
and `p` if it ramifies. -/
lemma piPrime_mul_conj (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]
    (hp : chiK d p ≠ 1) : piPrime d p * conj (piPrime d p) = primeNorm d p := by
  obtain ⟨rfl, h_zero⟩ | ⟨hd, h_one | h_neg_one⟩ := chiK_cases d p
  · simp [piPrime, primeNorm, ↓h_zero, Complex.ext_iff, Real.mul_self_sqrt p.cast_nonneg]
  · exact absurd h_one hp
  · simp [piPrime, primeNorm, hd, h_neg_one, sq]

/-- Under the embedding `ιₚ : ℂ →+* ℂ_[p]` given by a `PadicPlace p`, the number `π_p` (`√-d` if
`p = d`, else `p`) has valuation `piPrimeValuation d p`, which is `1 / 2` for `p = d` and `1`
otherwise. -/
lemma norm_piPrime (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ (piPrime d p)‖ = p ^ (-piPrimeValuation d p) := by
  obtain rfl | hd := eq_or_ne p d
  · have h_norm_sq : ‖ιₚ (piPrime p p)‖ ^ 2 = ((p : ℝ) ^ (-piPrimeValuation p p)) ^ 2 :=
      calc
        _ = ‖-(p : ℂ_[p])‖ := by rw [piPrime, ite_eq_left rfl, ← norm_pow, map_I_mul_sqrt_sq]
        _ = (p : ℝ) ^ (-1 : ℝ) := by rw [norm_neg, norm_p_eq_inv, Real.rpow_neg_one]
        _ = _ := by norm_num [← Real.rpow_mul_natCast p.cast_nonneg, piPrimeValuation_self]
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h_norm_sq
  · rw [piPrime, ite_eq_right hd, map_natCast, norm_p_eq_inv, piPrimeValuation_of_ne hd,
      Real.rpow_neg_one]

lemma norm_piPrime_lt_one (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p] :
    ‖ιₚ (piPrime d p)‖ < 1 := by
  rw [norm_piPrime]
  exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast (Fact.out : p.Prime).one_lt)
    (neg_lt_zero.2 (piPrimeValuation_pos d p))

/-- With `v` the valuation given by the `p`-adic embedding `ιₚ`, so that `‖ιₚ x‖ = p ^ (-v(x))`,
one has `v(π_p) = (q_p - 1) ρ_p`. Here `π_p = piPrime d p` is `√-d` if `p = d` and `p` otherwise,
`q_p = primeNorm d p` is `p ^ 2` if `p` is inert in `ℚ(√-d)` and `p` otherwise, and
`ρ_p = varpiValuation d p`, for a prime `d ≡ 7 mod 8`. -/
lemma norm_piPrime_eq_rpow_pow (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]
    [PadicPlace p] :
    ‖ιₚ (piPrime d p)‖ = ((p : ℝ) ^ (-varpiValuation d p)) ^ (primeNorm d p - 1) := by
  have hq : (1 : ℝ) < primeNorm d p := mod_cast one_lt_primeNorm d p
  have h_exponent :
      -varpiValuation d p * ((primeNorm d p - 1 : ℕ) : ℝ) = -piPrimeValuation d p := by
    rw [Nat.cast_pred (zero_lt_one.trans (one_lt_primeNorm d p)), varpiValuation, neg_mul,
      div_mul_cancel₀ _ (sub_pos.2 hq).ne']
  rw [norm_piPrime, ← Real.rpow_mul_natCast p.cast_nonneg, h_exponent]

/-- The image `ιₚ π_p` of the number `π_p` in the ring of integers of `ℂ_p`, for the `p`-adic
place that is given by the instance `PadicPlace p`. -/
noncomputable def piPrimeInt (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]
    [PadicPlace p] : valRingCp p := ⟨ιₚ (piPrime d p), (norm_piPrime_lt_one d).le⟩

lemma coe_piPrimeInt (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p] :
    (piPrimeInt d : ℂ_[p]) = ιₚ (piPrime d p) := rfl

lemma norm_piPrimeInt (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p] :
    ‖((piPrimeInt d : valRingCp p) : ℂ_[p])‖ = p ^ (-piPrimeValuation d p) :=
  norm_piPrime d

/-- In `valRingCp p`, the ring of integers of `ℂ_p`, the image `piPrimeInt d` of the number `π_p`
(`√-d` if `p = d`, and `p` otherwise; the prime `p` is implicit in the notation) divides `p`. -/
lemma piPrimeInt_dvd_natCast (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]
    [PadicPlace p] : piPrimeInt d ∣ (p : valRingCp p) := by
  obtain rfl | hd := eq_or_ne p d
  · have h_sq : ιₚ (piPrime p p) ^ 2 = -p := by rw [piPrime, ite_eq_left rfl, map_I_mul_sqrt_sq]
    exact ⟨-piPrimeInt p, Subtype.ext (by simp [coe_piPrimeInt, ← sq, h_sq])⟩
  · exact ⟨1, Subtype.ext (by simp [coe_piPrimeInt, piPrime, hd])⟩

end New

end PrimeNotation

/-! ## An element of prime-power norm at a split prime -/

section SplitGenerator

open NumberField ComplexConjugate

namespace New
/-- Let `d ≡ 7 mod 8` and `p` be primes with Legendre symbol `chiK d p = (p / d) = 1`, and let `w`
be a prime of `K = QuadField d = ℚ(√-d)` that contains `p`. Then `w` differs from its complex
conjugate `star w`. Here `FinPlace` is the type of nonzero prime ideals of the ring of integers. -/
lemma QuadField.star_ne_of_chiK_eq_one {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]
    (hp : chiK d p = 1) (w : FinPlace (QuadField d))
    (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal) : star w ≠ w := by
  intro h_star
  -- The residue field has `p` elements, so `betaK d = (1 + √-d) / 2` is congruent to an integer
  -- `n`. If `w` is its own conjugate, `star (betaK d)` is congruent to `n` too; their difference
  -- `sqrtNegDInt d = √-d` is then in `w`, so `p ∣ d`.
  have h_card : Nat.card (𝓞 (QuadField d) ⧸ w.asIdeal) = p :=
    by
      have hq := (q_eq_iff_chiK_ne_neg_one w hw).2 (by simp [hp])
      simpa only [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply] using hq
  have : Nontrivial (𝓞 (QuadField d) ⧸ w.asIdeal) :=
    Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
  obtain ⟨n, hn⟩ :
      ∃ n : ℤ, n • (1 : 𝓞 (QuadField d) ⧸ w.asIdeal) = Ideal.Quotient.mk w.asIdeal (betaK d) :=
    mem_zmultiples_of_prime_card h_card one_ne_zero
  have h_mem : betaK d - n ∈ w.asIdeal := Ideal.Quotient.eq.1 (by rw [← hn, map_intCast, zsmul_one])
  have h_star_mem : star (betaK d - n) ∈ w.asIdeal := mem_star_place.1 (by rwa [h_star])
  have h_sqrt : sqrtNegDInt d ∈ w.asIdeal := by
    have h_sub : betaK d - n - star (betaK d - n) = sqrtNegDInt d := by simp [star_betaK]; ring
    simpa only [h_sub] using w.asIdeal.sub_mem h_mem h_star_mem
  have h_dvd : p ∣ d := (w.natCast_mem_iff_dvd hw).1
    (by simpa only [sqrtNegDInt_sq, neg_mem_iff] using w.asIdeal.pow_mem_of_mem h_sqrt 2 two_pos)
  exact ne_of_chiK_ne_zero (by simp [hp]) ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 h_dvd)

/-- Let `d ≡ 7 mod 8` and `p` be primes with Legendre symbol `chiK d p = (p / d) = 1`, and let
`ιₚ : ℂ →+* ℂ_[p]` be the embedding given by a `p`-adic place. Then there are an exponent `h` and
a number `α` such that `h ≠ 0`, `α` lies in `quadInt d` (the ring of integers of `K = ℚ(√-d)`
inside `ℂ`), `α` has norm `p ^ h`, and `ιₚ (conj α)` is a unit: take a generator of the `h`-th
power of the prime of `K` that `ιₚ` induces. -/
lemma exists_mul_conj_eq_pow {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p]
    (hp : chiK d p = 1) : ∃ (h : ℕ) (α : ℂ),
    h ≠ 0 ∧
    α ∈ quadInt d ∧
    α * conj α = p ^ h ∧
    ‖ιₚ (conj α)‖ = 1 := by
  let σ : QuadField d →+* ℂ_[p] := ιₚ.domRestrict (QuadField d)
  let w : FinPlace (QuadField d) := placeOfEmb σ
  have hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal := natCast_mem_placeOfEmb σ
  obtain ⟨h, h_ne, a, ha⟩ : ∃ h ≠ 0, ∃ a : 𝓞 (QuadField d), w.asIdeal ^ h = .span {a} :=
    exists_ideal_pow_eq_span_singleton w.asIdeal
  have hq : w.asIdeal.absNorm = p := (QuadField.q_eq_iff_chiK_ne_neg_one w hw).2 (by simp [hp])
  have h_norm : a * star a = p ^ h := by
    rw [← QuadField.absNorm_span_eq_mul_star, ← ha, map_pow, hq, Nat.cast_pow]
  -- If `ā` were in `w`, the conjugate prime would contain `w ^ h` and so be equal to `w`.
  have h_notMem : star a ∉ w.asIdeal := fun h_mem ↦ by
    have h_le : w.asIdeal ^ h ≤ (star w).asIdeal := by simpa [ha] using mem_star_place.2 h_mem
    exact QuadField.star_ne_of_chiK_eq_one hp w hw (IsDedekindDomain.HeightOneSpectrum.ext
      (w.isMaximal.eq_of_le (star w).isPrime.ne_top ((star w).isPrime.le_of_pow_le h_le)).symm)
  have h_unit : ‖σ (star a : 𝓞 (QuadField d))‖ = 1 :=
    (norm_ringOfIntegers_le σ _).eq_of_not_lt (mt (mem_placeOfEmb σ _).2 h_notMem)
  refine ⟨h, (a : QuadField d), h_ne, ⟨a, rfl⟩, ?_, by simpa [σ] using h_unit⟩
  simpa using congr_arg (fun x : 𝓞 (QuadField d) ↦ ((x : QuadField d) : ℂ)) h_norm

end New

end SplitGenerator

end GrhPort2

-- New.UpperBound.Size.ShortColumns
section GrhPort3

/-!
# Prime-by-prime divisibility measures; short forms span the ramified source forms

This file defines numbers that measure, prime by prime, how divisible the chain of theta lifts on
source forms must be, and shows that short algebraic forms span. `New.AlgForm` is the space of
algebraic forms of weight (κ, e) on the definite unitary group of `New.stdSpace`, with right
translation `New.algFormRep`. The source forms `New.Data.SourceForm` form its subspace fixed by
`New.Data.levelX` 0. `New.Data.piNPlaces` is the set of the f primes dividing π, where ππ̄ = N and f
is the number of infinite places of E. Short forms span at a free level.

## Main definitions and results

* `New.Data.localPrimeSum`: the exponent asked at p for a height y at an infinite place σ.
* `New.Data.localPrimeSumTotal`, `New.Data.gain`: the sum of these exponents over all infinite
  places, and the total exponent asked of the m lifts.
* `New.IsShort`: the values of a form are p-adically integral, and their conjugates under Aut(ℂ)
  have squared norm at most B.
* `New.span_isShort_eq_top`: at a free level K ≤ `New.stdLevel` the short forms span, for an
  explicit B.
* `New.Data.scalingGenerator`: for w ∣ π a scaling z_w at w (`New.Data.IsScalingAt`) of order N − 1
  modulo w.
* `New.Data.ramifiedSourceForms`: the source forms whose translates by the powers of each z_w have
  mean 0; `New.Data.ramifiedSourceForms_eq_range`: they are the image of ∏_{w∣π} (1 − z_w).
* `New.Data.span_isShort_ramifiedSourceForms_eq_top`: the short ramified source forms span the
  ramified source forms.

Notions from other files:
* `New.Parameters`: The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a
  prime `d` with `d ≡ q₀/2 - 1 mod q₀`.
* `New.weylGauge`: The gauge of ξ at g: the largest p-adic absolute value of a coordinate of
  g⁻¹·ι(ξ), with g⁻¹ acting in weight (κ, e).
* `New.weylNormSq`: The squared norm ξ* G ξ for the integer Gram matrix G = `New.weylGram`.
* `New.Data.chosenLevel`: The principal congruence subgroup of level `New.Data.piM`, whose prime
  divisors are the chosen places.

## Role in the proof

The exponents are used in `New.UpperBound.Divisibility.LocalDivisibility`, the short forms in
`New.Reduction.ShortAndEnough` and `New.Determinant.AuxiliaryForms.SpanningForms`.
-/

noncomputable section

/-!
## Prime-by-prime measures of the divisibility asked of the lifted map

The infinite places of E form the group (ℤ/q₁)^×, where q₁ = `New.Data.q₁` is a multiple of q₀. The
a-places (`New.Data.aPlaces`) are the places whose class is 1 modulo q₀; the b-places
(`New.Data.bPlaces`) are a set of places of class −1 modulo q₀, part of the data. The numbers m (of
lifts), k, x, x₁, b and the long order a = xb (`New.Data.a`) are those of `New.Data`.

* `New.Data.IsSmallNonsplit`, `New.Data.IsPlusMinusOneModLifts`, `New.Data.IsExceptional`: the
  classes of primes in the local proof; `New.Data.ceilLogLifts`: the base-p logarithm of m, rounded
  up.
-/

namespace New.Data

variable {P : Parameters} (D : Data P) (p : ℕ)

/-- The prime sum s_p(y, σ) = v(π_p) ∑_{e ∈ I_p} (y/p^e − w(u(−p^e) σ))⁺. Here v(π_p) is
`New.piPrimeValuation` (1/2 if p = d, and 1 otherwise), I_p is `New.positivePartnerExponents` (the
odd numbers if p is inert, all e ≥ 1 if p = d, none if p splits), and w is `New.Data.weight` (b on
the set `New.Data.bPlaces`, a/x₁ elsewhere). The infinite places form the group (ℤ/q₁)^×, with
q₁ = `New.Data.q₁`; u(ν) = `New.Data.placeOfInt` ν is the place given by the class of ν if ν is
prime to q₁, and the identity place otherwise. -/
def localPrimeSum (y : ℝ) (σ : D.Φ) : ℝ := piPrimeValuation P.d p *
  ∑' e : ℕ, if e ∈ positivePartnerExponents P.d p then
    (y / p ^ e - D.weight (D.placeOfInt (-p ^ e) * σ))⁺ else 0

/-- The total F(p) = ∑_σ s_p(w(σ), σ) of the prime sums s_p = `New.Data.localPrimeSum` p over the
infinite places σ, with w = `New.Data.weight`. -/
def localPrimeSumTotal : ℝ := ∑ σ : D.Φ, D.localPrimeSum p (D.weight σ) σ

/-- The divisibility asked of the chain of m lifts at p: gain(p) = m(∑_τ s_p(a, τ) + k F(p)). The
sum runs over the a-places τ (`New.Data.aPlaces`, the infinite places of class 1 modulo q₀), s_p is
`New.Data.localPrimeSum` p and F(p) is `New.Data.localPrimeSumTotal` p. -/
def gain : ℝ := D.m * (∑ τ ∈ D.aPlaces, D.localPrimeSum p D.a τ + D.k * D.localPrimeSumTotal p)

/-- The natural number p satisfies p < x₁ and χ_K(p) ≠ 1; for prime p, this says that p is below
x₁ and inert or ramified in the quadratic field of the character χ_K = `New.chiK`. -/
abbrev IsSmallNonsplit : Prop := p < D.x₁ ∧ chiK P.d p ≠ 1

/-- The number m of lifts divides p − 1 (truncated at 0) or p + 1; for a prime p, this says
p ≡ ±1 modulo m. -/
def IsPlusMinusOneModLifts : Prop := D.m ∣ p - 1 ∨ D.m ∣ p + 1

open scoped Classical in
/-- The unit of the allowed losses at a non-split p < x₁: f a (log b)²/p, times m if p ≡ ±1 modulo
m. -/
def loss : ℝ := D.f * D.logB ^ 2 * (D.a / p * (if D.IsPlusMinusOneModLifts p then D.m else 1))

/-- The least natural number 𝔯 with m ≤ p^𝔯 (for p > 1). -/
def ceilLogLifts : ℕ := p.clog D.m

/-- The natural number ν_p = 𝔯f(n_m + 𝔯), with 𝔯 = `New.Data.ceilLogLifts` p and f the number of
infinite places of E. Here n_j = k + j(t + 1) (`New.Data.n`) is the rank of the space X_j of stage
j, and m is the number of lifts. -/
def transferExponent : ℕ := D.ceilLogLifts p * D.f * (D.n D.m + D.ceilLogLifts p)

/-- The natural number j_p = ⌈2mfa/p⌉, with f the number of infinite places of E. -/
def collisionExponent : ℕ := ⌈(D.m * (2 * D.f * D.a / p) : ℝ)⌉₊

/-- The order o₀ in (ℤ/q₀)^× of the class of the infinite place named by −p
(`New.Data.placeOfInt`). The places form the group (ℤ/q₁)^×, where q₁ = q₀ · `New.towerDeg` s and
s = `D.towerExp`, and `New.Parameters.placeClass` reduces modulo the divisor q₀ of q₁. For p prime
to q₀, o₀ is the order of −p in (ℤ/q₀)^×. -/
def o₀ : ℕ := orderOf (P.placeClass ⟨towerDeg D.towerExp, rfl⟩ (D.placeOfInt (-p)))

/-- p is exceptional if χ_K(p) = −1, p is not ±1 modulo the number m of lifts, and the order
o₀ = `New.Data.o₀` p is odd and at most 𝔯 = `New.Data.ceilLogLifts` p. Then, for e = o₀, the
infinite place named by −p^e is an a-place. -/
def IsExceptional : Prop :=
  chiK P.d p = -1 ∧ ¬D.IsPlusMinusOneModLifts p ∧ Odd (D.o₀ p) ∧ D.o₀ p ≤ D.ceilLogLifts p

/-- A collision outside ev: e lies in I_p = `New.positivePartnerExponents`, and both τ and its
product with the place named by −p^e are a-places not in ev. -/
def IsCollision (ev : Finset D.Φ) (τ : D.Φ) (e : ℕ) : Prop :=
  e ∈ positivePartnerExponents P.d p ∧ τ ∈ D.aPlaces \ ev ∧
    D.placeOfInt (-p ^ e) * τ ∈ D.aPlaces \ ev

open scoped Classical in
/-- The sum of a/p^e over all pairs (τ, e) that are collisions outside ev
(`New.Data.IsCollision`). -/
def collisionSum (ev : Finset D.Φ) : ℝ :=
  ∑ τ : D.Φ, ∑' e : ℕ, if D.IsCollision p ev τ e then (D.a / p ^ e : ℝ) else 0

end New.Data

/-!
## Short forms and the ramified source forms

* `New.Data.finrank_ker_ramifyingOp_le`: the kernel of ∏_{w∈s} (1 − z_w) has dimension at most
  #s/(N − 1) times the dimension of the source forms.
* `New.Data.isShort_ramifyingOp`: ∏_{w∈s} (1 − z_w) keeps integrality and at most multiplies the
  squared-norm bound by 4^#s.
-/

namespace New

open NumberField Matrix Finset Fintype Submodule Space Rows Norms.L2Operator MvPolynomial

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-! ### Short forms -/

/-- A form φ is B-short if each value φ(g) is integral for Weyl's lattice at g at every p-adic
embedding, and all conjugates of φ(g) under Aut(ℂ) have squared norm at most B. -/
def IsShort (B : ℝ) (φ : AlgForm n κ e) : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], GaugeLe 1 1 φ) ∧
  ∀ (σ : ℂ ≃+* ℂ) (g : Gf E n), weylNormSq (σ ∘ φ.val g) ≤ B

/-- Let G_f = `Gf E n` be the unitary group of the form ∑ xᵢx̄ᵢ over the finite adeles of the CM
field E, and φ an algebraic form on G_f of weight (κ, e): at the infinite place τ the Young diagram
has κ τ h columns of height h, and e τ is the power of the determinant. Let φ be B-short, and let
k ∈ G_f have integral entries (`New.stdLevel`). Then φ minus its right translate by k is
4B-short. -/
lemma IsShort.sub_translate {B : ℝ} {k : Gf E n} {φ : AlgForm n κ e} (hφ : IsShort B φ)
    (hk : k ∈ stdLevel E n) :
    IsShort (4 * B) (φ - algFormRep κ e k φ) := by
  obtain ⟨h_int, h_norm⟩ := hφ
  refine ⟨fun p _ _ ↦ ?_, fun σ g ↦ ?_⟩
  · -- The integral forms are a module, and the gauge is unchanged under g ↦ g * k.
    have translate_int : GaugeLe 1 1 (algFormRep κ e k φ) :=
      fun g ↦ by simpa [weylGauge_mul_of_mem_integralAbove, stdLevel_le_localLevel hk] using h_int p
                   (g * k)
    have h_sub : φ - algFormRep κ e k φ ∈ integralFormsAt (p := p) ⊤ 1 :=
      sub_mem (Submodule.mem_inf.2 ⟨mem_top, h_int p⟩)
        (Submodule.mem_inf.2 ⟨mem_top, translate_int⟩)
    exact (Submodule.mem_inf.1 h_sub).2
  · -- Parallelogram law: `‖a - b‖² = 2 ‖a‖² + 2 ‖b‖² - ‖a + b‖² ≤ 4 B`.
    have parallelogram :
        weylNormSq (σ ∘ (φ.val g - φ.val (g * k))) + weylNormSq (σ ∘ (φ.val g + φ.val (g * k))) =
          2 * weylNormSq (σ ∘ φ.val g) + 2 * weylNormSq (σ ∘ φ.val (g * k)) := by
      simp [weylNormSq, mulVec_sub, mulVec_add]
      ring
    change weylNormSq (σ ∘ (φ.val g - φ.val (g * k))) ≤ 4 * B
    linarith [h_norm σ g, h_norm σ (g * k), weylNormSq_nonneg (σ ∘ (φ.val g + φ.val (g * k)))]

/-- Let y be an array over ℂ_p with entries of absolute value at most 1. The evaluation vector
`New.weylEval` at y has norm at most 1: its coordinates are the values at y of the products of
minors `New.nablaBasis`, which are polynomials with integer coefficients. -/
lemma norm_weylEval_le_one_of_integral {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ_[p]}
    (hy : ∀ x : (Σ _ : InfinitePlace E, n) × ℕ, ‖y x‖ ≤ 1) :
    ‖weylEval (fun _ : InfinitePlace E ↦ n) κ y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  rw [weylEval, ← map_nablaBasis (Int.castRingHom ℂ_[p]), eval_map]
  change eval₂ (Int.castRingHom ℂ_[p]) y (nablaBasis ℤ (fun _ ↦ n) κ i) ∈
    NormedField.valuation.integer
  exact eval₂_mem (by simp) hy

/-- The product of the actions of `G` in weight (κ, e) and of `Z` in weight (κ, 0) is the product
of the powers `(det G_τ) ^ e_τ` times the Schur matrix of `G Z`. The Schur matrix `schur κ z` is the
map that a family `z` of matrices induces on the Weyl module of the diagram with `κ τ h` columns
of height `h` at `τ`. -/
lemma weylRep_mul_weylRep_zero {R : Type} [CommRing R] (G Z : InfinitePlace E → GL n R) :
    weylRep κ e G * weylRep κ 0 Z =
      (∏ τ : InfinitePlace E, (G τ).det ^ e τ) •
        schur κ (fun τ : InfinitePlace E ↦ (G τ).val * (Z τ).val) := by
  simp [weylRep]

/-- Let g lie in G_f = `Gf E n`, the unitary group of rank n over the finite adeles of the CM field
E. A family h of invertible matrices h_τ, indexed by the infinite places τ, acts in weight (κ, e)
(`New.weylRep`) by ∏_τ det(h_τ)^(e_τ) times its action on the Weyl module whose Young diagram at τ
has κ τ h columns of height h.

Let Y₀ and Y_τ be invertible matrices over E such that g⁻¹Y₀ and each g^(−e_τ)Y_τ are integral
(entries in Ô), and let the entries of y be integral elements of ℂ_p. Act on the evaluation vector
at y by Y₀ in weight (κ, 0), multiply by ∏_τ det Y_τ, and act by g⁻¹ in weight (κ, e): the result
has coordinates of absolute value at most 1. Here E goes to ℂ_p by `New.weightEmbedding` at τ, for
the chosen embedding ιₚ of ℂ, and its finite adeles by the extension `New.adeleExtension` of that
map. -/
lemma norm_weylRep_mulVec_det_smul_weylEval_le_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {g : Gf E n} {Y₀ : GL n E} {Y : InfinitePlace E → GL n E}
    (hY₀ : IsIntMatrix (Ô E) (g⁻¹.val.val * Y₀.val.map (algebraMap E (𝔸f E))))
    (hY : ∀ τ : InfinitePlace E,
      IsIntMatrix (Ô E) ((g ^ e τ)⁻¹.val.val * (Y τ).val.map (algebraMap E (𝔸f E))))
    {y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ_[p]}
    (hy : ∀ x : ((_ : InfinitePlace E) × n) × ℕ, ‖y x‖ ≤ 1) :
    ‖weylRep κ e
        (fun τ : InfinitePlace E ↦
          GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) g⁻¹.val) *ᵥ
      ((∏ τ : InfinitePlace E, ((Y τ).map (weightEmbedding ιₚ τ)).det) •
          weylRep κ 0 fun τ : InfinitePlace E ↦ Y₀.map (weightEmbedding ιₚ τ)) *ᵥ
        weylEval (fun _ : InfinitePlace E ↦ n) κ y‖ ≤ 1 := by
  -- The vector is a product of determinants of integral matrices times the Schur matrix of
  -- integral matrices applied to the values at `y` of polynomials with integer coefficients.
  set gInv : InfinitePlace E → GL n ℂ_[p] :=
    fun τ ↦ GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) g⁻¹.val
  set Y₀p : InfinitePlace E → GL n ℂ_[p] := fun τ ↦ Y₀.map (weightEmbedding ιₚ τ)
  let d (τ : InfinitePlace E) : ℂ_[p]ˣ :=
    ((Y τ).map (weightEmbedding ιₚ τ)).det * (gInv τ).det ^ e τ
  have h_det (τ : InfinitePlace E) : ‖(d τ).val‖ ≤ 1 := by
    have gInv_pow : gInv τ ^ e τ =
        GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (g ^ e τ)⁻¹.val := by
      rw [← map_zpow, ← SubgroupClass.coe_zpow, _root_.inv_zpow]
    have det_gInv_pow : ((gInv τ).det ^ e τ).val =
        adeleExtension (weightEmbedding ιₚ τ) (g ^ e τ)⁻¹.val.val.det := by
      rw [← map_zpow, gInv_pow, RingHom.map_det]
      rfl
    have det_Y : ((Y τ).map (weightEmbedding ιₚ τ)).det.val =
        adeleExtension (weightEmbedding ιₚ τ) ((Y τ).val.map (algebraMap E (𝔸f E))).det := by
      simp [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [Units.val_mul, det_gInv_pow, det_Y, ← map_mul, mul_comm, ← det_mul]
    exact norm_adeleExtension_le_one _ (hY τ).det_mem
  have h_entry (τ : InfinitePlace E) (i j : n) : ‖((gInv τ).val * (Y₀p τ).val) i j‖ ≤ 1 := by
    -- Without `map_inv` the inverse of `g` stays inside the image under the embedding.
    simpa [gInv, Y₀p, Matrix.mul_apply, -map_inv] using
      norm_adeleExtension_le_one (weightEmbedding ιₚ τ) (hY₀ i j)
  have h_prod : ∏ τ, ‖(d τ).val‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun τ _ ↦ norm_nonneg _) fun τ _ ↦ h_det τ
  have h_schur : ‖schur κ (fun τ ↦ (gInv τ).val * (Y₀p τ).val) *ᵥ weylEval _ κ y‖ ≤ 1 :=
    (norm_schur_mulVec_le .refl h_entry _).trans (norm_weylEval_le_one_of_integral hy)
  -- Acting with `g⁻¹` after `Y₀` gives the determinants `d τ` times the Schur matrix of `g⁻¹ Y₀`.
  calc
    _ = ‖(∏ τ, (d τ).val) •
          (schur κ (fun τ ↦ (gInv τ).val * (Y₀p τ).val) *ᵥ weylEval _ κ y)‖ := by
      rw [mulVec_mulVec, Matrix.mul_smul, weylRep_mul_weylRep_zero, smul_smul, ← prod_mul_distrib,
        smul_mulVec, Units.smul_def, Units.coe_prod]
    _ = (∏ τ, ‖(d τ).val‖) *
          ‖schur κ (fun τ ↦ (gInv τ).val * (Y₀p τ).val) *ᵥ weylEval _ κ y‖ := by
      rw [norm_smul, norm_prod]
    _ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg _) h_prod).trans h_schur

/-- Consider the Weyl module whose Young diagram at the infinite place τ of E has κ τ h columns of
height h. A family Y₀ of invertible matrices indexed by the infinite places acts on it by
`New.weylRep` κ 0 Y₀.

Let R be at least the rank n, let the complex matrices of the families Y₀ and Y have entries of
absolute value at most R, and let y have entries of absolute value at most 1. Let M be at least n·f
plus the number of boxes of κ in columns of height below n (`New.boxes`), where f is the number of
infinite places, and let R^(6M) ≤ B. Then ∏_τ det Y_τ times the image under Y₀ of the evaluation
vector at y has squared norm at most B. -/
lemma weylNormSq_det_smul_weylRep_mulVec_weylEval_le [Nonempty n] {R B : ℝ} {M : ℕ}
    (hn_le : Fintype.card n ≤ R)
    (hM : Fintype.card n * Fintype.card (InfinitePlace E) + boxes κ (Fintype.card n) ≤ M)
    (hB : R ^ (6 * M) ≤ B) {Y₀ Y : InfinitePlace E → GL n ℂ}
    (hY₀ : ∀ (τ : InfinitePlace E) (i j : n), ‖(Y₀ τ).val i j‖ ≤ R)
    (hY : ∀ (τ : InfinitePlace E) (i j : n), ‖(Y τ).val i j‖ ≤ R)
    {y : ((_ : InfinitePlace E) × n) × ℕ → ℂ}
    (hy : ∀ x : ((_ : InfinitePlace E) × n) × ℕ, ‖y x‖ ≤ 1) :
    weylNormSq (((∏ τ : InfinitePlace E, (Y τ).det) • weylRep κ 0 Y₀) *ᵥ
      weylEval (fun _ : InfinitePlace E ↦ n) κ y) ≤ B := by
  -- The evaluation vector at `y` is `schur κ` of the square frame of `y` applied to a unit vector,
  -- so the action of `Y₀` gives `schur κ z` of that unit vector.
  have one_le : 1 ≤ R := (Nat.one_le_cast.2 Fintype.card_pos).trans hn_le
  let z (τ : InfinitePlace E) : Matrix n n ℂ :=
    (Y₀ τ).val * GL.squarePart (GL.rowEquivFin fun _ : InfinitePlace E ↦ n) y τ
  let u : WeylIndex n κ → ℂ := weylEval _ κ (permArray fun τ a ↦ GL.rowEquivFin (fun _ ↦ n) τ a)
  have h_ev : weylRep κ 0 Y₀ *ᵥ weylEval (fun _ : InfinitePlace E ↦ n) κ y = schur κ z *ᵥ u := by
    simp [weylRep, z, u, ← GL.schur_squarePart_mulVec (GL.rowEquivFin _) y]
  -- `schur κ z` multiplies the squared norm by at most `∏ ρ τ i ^ λ(τ, i)`, where `∑ i, ρ τ i` is
  -- at most the sum of the squared entries of `z τ`, each at most `(n R)²`.
  obtain ⟨ρ, hρ, schur_le⟩ := weylNormSq_schur_le (κ := κ) .refl z
  have ρ_le (τ : InfinitePlace E) (i : Fin (card n)) : ρ τ i ≤ R ^ 6 :=
    calc (ρ τ i : ℝ) ≤ ∑ a, ∑ b, ‖z τ a b‖ ^ 2 :=
        (NNReal.coe_mono (single_le_sum_of_canonicallyOrdered (by simp))).trans (hρ τ)
      _ ≤ ∑ _ : n, ∑ _ : n, (∑ _ : n, R * 1) ^ 2 := by
        gcongr
        exact norm_sum_le_of_le _ fun k _ ↦ norm_mul_le_of_le (hY₀ τ _ k) (hy _)
      _ = card n ^ 4 * R ^ 2 := by simp [field]
      _ ≤ R ^ 6 := by grw [hn_le, ← pow_add]
  -- `|det Y| ≤ ‖Y‖ ^ n ≤ (n² R) ^ n ≤ (R ^ 3) ^ n`.
  have det_le (τ : InfinitePlace E) : ‖(Y τ).val.det‖ ^ 2 ≤ (R ^ 6) ^ card n := by
    grw [norm_det_le_norm_pow, l2_opNorm_le_of_apply (hY τ), ← sq, hn_le]
    exact le_of_eq (by ring)
  have h_dets : ‖∏ τ, (Y τ).val.det‖ ^ 2 ≤ (R ^ 6) ^ (card n * card (InfinitePlace E)) := by
    simpa [← pow_mul, ← prod_pow, mul_assoc] using
      prod_le_prod₀ (s := univ) (by simp) fun τ _ ↦ det_le τ
  -- The exponents λ(τ, i) add up to the number of boxes.
  have h_schur : weylNormSq (schur κ z *ᵥ u) ≤ (R ^ 6) ^ boxes κ (card n) := by
    grw [schur_le, GL.weylNormSq_weylEval_permArray]
    rw [← FitsRanks.refl.sum_diagramWeight_eq_boxes, ← prod_pow_eq_pow_sum, prod_prod_type, mul_one]
    simp only [NNReal.coe_prod, NNReal.coe_pow, prod_range]
    gcongr
    exact ρ_le _ _
  rw [smul_mulVec, h_ev, Units.smul_def, weylNormSq_smul, Units.coe_prod]
  calc
    _ ≤ (R ^ 6) ^ (card n * card (InfinitePlace E)) * (R ^ 6) ^ boxes κ (card n) :=
      mul_le_mul h_dets h_schur (weylNormSq_nonneg _) (by positivity)
    _ ≤ R ^ (6 * M) := by grw [← pow_add, ← pow_mul, hM]
    _ ≤ B := hB

/-- Let K be a level of the finite adelic unitary group G_f that is free: Γ ∩ gKg⁻¹ is trivial for
every g, where Γ is the group of rational points. Let x be in G_f and let v be a coordinate vector
of weight (κ, e). Suppose that for every prime p and every embedding ι of ℂ in ℂ_p the coordinates
of x⁻¹·ι(v) have absolute value at most 1 (`New.weylGauge`), and that every conjugate of v under
Aut(ℂ) has squared norm at most B (`New.weylNormSq`). Then the delta form at x made from v is
B-short (`New.IsShort`): its values are integral at every p-adic embedding and their conjugates have
squared norm at most B. The delta form is supported on ΓxK, and its value at y is the sum of γ⁻¹·v
over the rational γ with x⁻¹γy ∈ K. -/
lemma isShort_deltaForm {K : Subgroup (Gf E n)} [IsLevel K]
    (free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥) {B : ℝ} {x : Gf E n}
    {v : WeylIndex n κ → ℂ}
    (h_int : ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], weylGauge (p := p) κ e x v ≤ 1)
    (h_norm : ∀ σ : ℂ ≃+* ℂ, weylNormSq (σ ∘ v) ≤ B) :
    IsShort B (deltaForm stdEmbFin ((stdSpace E n).weightRep κ e) (1 : K →* ℂ) x v).val := by
  set φ : AlgForm n κ e :=
    (deltaForm stdEmbFin ((stdSpace E n).weightRep κ e) (1 : K →* ℂ) x v).val
  have h_order (k : K) : IsOfFinOrder ((1 : K →* ℂ) k) := by simp
  refine ⟨fun p _ _ g ↦ ?_, fun σ g ↦ ?_⟩
  · calc weylGauge κ e (g * 1) (φ.val g) = weylGauge κ e g (φ.val g) := by rw [mul_one]
      _ ≤ weylGauge κ e x v := weylGauge_deltaForm_le h_order
      _ ≤ 1 := h_int p
  · -- At a free level the stabiliser of the coset `x K` is trivial.
    have h_card : Nat.card (classAut stdEmbFin.range K x) = 1 := Subgroup.card_eq_one.2 (free x)
    calc weylNormSq (σ ∘ φ.val g)
        ≤ (Nat.card (classAut stdEmbFin.range K x) : ℝ) ^ 2 * weylNormSq (σ ∘ v) :=
          weylNormSq_deltaForm_le h_order σ x v g
      _ = weylNormSq (σ ∘ v) := by rw [h_card, Nat.cast_one, one_pow, one_mul]
      _ ≤ B := h_norm σ

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- The algebra homomorphism of a representation maps `(1 - g) * x` to `(1 - ρ g) * ρ x`. -/
private lemma asAlgebraHom_one_sub_mul {G V : Type*} [CommGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (g : G) (x : MonoidAlgebra ℂ G) :
    ρ.asAlgebraHom ((1 - .of ℂ G g) * x) = (1 - ρ g) * ρ.asAlgebraHom x := by
  rw [map_mul, map_sub, map_one, Representation.asAlgebraHom_of]

/-- Consider algebraic forms on the finite adelic unitary group G_f of rank n over E, of weight (κ,
e): at the infinite place τ the Young diagram has κ τ h columns of height h, and e τ is the power of
the determinant. Let K be a level that is free: Γ ∩ gKg⁻¹ is trivial for every g, where Γ is the
group of rational points. Let N ≠ 0 be a natural number in the different of E, f the number of
infinite places, and M at least n·f plus the number of boxes of κ in columns of height below n. If
B ≥ C^(6M), where C = 6N(fn)² is `New.Space.shortBasisConst` E n N, the forms fixed by K are spanned
by the B-short ones. -/
lemma span_isShort_eq_top {K : Subgroup (Gf E n)} [IsLevel K] [Nonempty n]
    (free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥)
    {N M : ℕ} [NeZero N] (hN_diff : ↑N ∈ differentIdeal ℤ (𝓞 E))
    (hM : Fintype.card n * Fintype.card (InfinitePlace E) + boxes κ (Fintype.card n) ≤ M) {B : ℝ}
    (hB : (shortBasisConst E n N : ℝ) ^ (6 * M) ≤ B) :
    span ℂ {φ : levelSpace (algFormRep κ e) K | IsShort B φ.val} = ⊤ := by
  -- At a free level a form is a sum of delta forms, one for each class `c`. So it suffices to
  -- find, for each `c`, a spanning set of vectors that are integral at `c` and short.
  refine top_unique fun φ _ ↦ ?_
  rw [← (freeLevelEquiv _ _ 1 free Quot.out_eq).left_inv φ]
  refine sum_mem fun c _ ↦ ?_
  -- `Y g` is a short basis of the lattice of `g`: `g⁻¹ * Y g` is integral, the entries are small.
  choose Y hY_int hY_le using exists_short_basis_stdSpace (E := E) (n := n) hN_diff
  -- The vectors are `A *ᵥ weylEval n κ y`, all entries of `y` roots of unity. `A` is the action of
  -- `Y c` (through the embeddings `weightEmbedding`) in weight `κ`, times the determinants of short
  -- bases for the powers `c ^ e τ`, which absorb the determinant part of the weight; `A f` is its
  -- image under `f`.
  let A {R : Type} [NormedField R] (f : ℂ →+* R) :
      Matrix (WeylIndexFamily (fun _ ↦ n) κ) (WeylIndexFamily (fun _ ↦ n) κ) R :=
    (∏ τ, ((Y (c.out ^ e τ)).map (weightEmbedding f τ)).det) •
      weylRep κ 0 fun τ ↦ (Y c.out).map (weightEmbedding f τ)
  have map_A {R : Type} [NormedField R] (f : ℂ →+* R) (y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ) :
      f ∘ (A (.id _) *ᵥ weylEval _ κ y) = A f *ᵥ weylEval _ κ (f ∘ y) := by
    simp [funext_iff, A, Units.smul_def, f.map_det, weylRep_map, weylEval, mulVec_apply_eq_sum,
      map_eval]
  -- Integral: `c⁻¹` moves the vector to `weylRep κ 0 (c⁻¹ * Y c)` applied to integer polynomials in
  -- `y`, times the determinants of the integral matrices `(c ^ e τ)⁻¹ * Y (c ^ e τ)`.
  have ev_int (p : ℕ) [Fact p.Prime] [PadicPlace p] (y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ)
      (hy : ∀ x, ‖(ιₚ (y x) : ℂ_[p])‖ ≤ 1) :
      weylGauge κ e c.out (A (.id _) *ᵥ weylEval _ κ y) ≤ 1 := by
    rw [weylGauge, map_A]
    exact norm_weylRep_mulVec_det_smul_weylEval_le_one (hY_int _) (fun τ ↦ hY_int _) hy
  -- Short, as all entries of all conjugates of `Y` are at most the constant of the short bases.
  have h_card : Fintype.card n ≤ shortBasisConst E n N := by
    refine Nat.le_of_dvd (Nat.pos_of_neZero _) ?_
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left _ _) two_ne_zero) _
  have ev_le (σ : ℂ →+* ℂ) (y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ) (hy : ∀ x, ‖σ (y x)‖ ≤ 1) :
      weylNormSq (σ ∘ (A (.id _) *ᵥ weylEval _ κ y)) ≤ B := by
    rw [map_A]
    exact weylNormSq_det_smul_weylRep_mulVec_weylEval_le (Nat.cast_le.2 h_card) hM hB
      (fun τ ↦ hY_le _ (weightEmbedding σ τ)) (fun τ ↦ hY_le _ (weightEmbedding σ τ)) hy
  -- The evaluation vectors span (`GL.ext_weylEval`), and their images under `A` are short.
  have h_zero : (mkQ (span ℂ {φ : levelSpace (algFormRep κ e) K | IsShort B φ.val}) ∘ₗ
      deltaForm stdEmbFin ((stdSpace E n).weightRep κ e) (1 : K →* ℂ) c.out) ∘ₗ
      (A (.id _)).mulVecLin = 0 := by
    -- For each `k > 0` some complex number has order `k`.
    have infinite : {z : ℂ | 0 < orderOf z}.Infinite := (Set.Ioi_infinite 0).preimage
      fun k hk ↦ ⟨_, (Complex.isPrimitiveRoot_exp k hk.ne').eq_orderOf.symm⟩
    refine GL.ext_weylEval 0 (fun y hy _ ↦ ?_) infinite
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, mkQ_apply, Quotient.mk_eq_zero]
    -- The entries of y are roots of unity, hence of absolute value 1 in every normed field.
    have norm_le {R : Type} [NormedField R] (f : ℂ →+* R) (x : (Σ _ : InfinitePlace E, n) × ℕ) :
        ‖f (y x)‖ ≤ 1 := (f.isOfFinOrder (by simpa using hy x)).norm_eq_one.le
    exact subset_span <| isShort_deltaForm free (fun p _ _ ↦ ev_int p y (norm_le _))
      fun σ ↦ ev_le σ y (norm_le _)
  -- As `A` is invertible, every delta form at `c` lies in the span of the short forms.
  have h_unit : IsUnit (A (.id ℂ)) := ((Group.isUnit _).map _).smul _
  have h_surj : Function.Surjective (A (.id ℂ)).mulVecLin :=
    mulVec_surjective_iff_isUnit.2 h_unit
  rw [← LinearMap.zero_comp (A (.id _)).mulVecLin, LinearMap.cancel_right h_surj] at h_zero
  exact (Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h_zero _)

/-- The representation of the norm-one finite adeles, acting by translation by scalar matrices,
on algebraic forms of weight (κ, e) on which J acts through χ. -/
def algFormCentralRep {J : Subgroup (Gf E n)} {χ : J →* ℂ} :
    Representation ℂ (unitary (𝔸f E)) (levelSpace (algFormRep κ e) J χ) :=
  Representation.subrepresentation ((algFormRep κ e).comp (scalarFin n))
    (levelSpace (algFormRep κ e) J χ) fun _ _ hφ ↦ map_mem_levelSpace_of_commute hφ fun k ↦
      (Seesaw.commute_scalarFin k.1).symm.map (algFormRep κ e)

/-- For `φ` in the level space of `algFormRep κ e` for `J` and `χ`, the form underlying
`algFormCentralRep z φ` is `φ` right-translated by the scalar matrix `scalarFin n z` under
`algFormRep κ e`. -/
lemma coe_algFormCentralRep_apply {J : Subgroup (Gf E n)} {χ : J →* ℂ} (z : unitary (𝔸f E))
    (φ : levelSpace (algFormRep κ e) J χ) :
    (algFormCentralRep z φ).val = algFormRep κ e (scalarFin n z) φ.val :=
  rfl

/-- Let `T` be an endomorphism of a complex vector space with `T ^ r = 1`, where `r ≠ 0`. The
vectors `T ^ i φ`, `0 ≤ i < r`, have sum `0` if and only if `φ = ψ - T ψ` for some vector `ψ`. -/
lemma sum_pow_apply_eq_zero_iff_exists_eq_sub {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} {r : ℕ} (hr : (r : ℂ) ≠ 0) (hT : T ^ r = 1) (φ : V) :
    ∑ i ∈ range r, (T ^ i) φ = 0 ↔ ∃ ψ : V, φ = ψ - T ψ := by
  rw [← LinearMap.sum_apply]
  constructor
  · intro h_sum
    -- The operator `r - ∑ T ^ i` is the scalar `r` on `φ`, and `1 - T` divides it.
    obtain ⟨S, hS⟩ : ∃ S : Module.End ℂ V, ∑ i ∈ range r, (1 - T ^ i) = (1 - T) * S :=
      dvd_sum fun i _ ↦ one_sub_dvd_one_sub_pow T i
    have h_scalar : (r : ℂ) • φ = S φ - T (S φ) :=
      calc
        (r : ℂ) • φ = (∑ i ∈ range r, (1 - T ^ i)) φ := by simp [h_sum, Nat.cast_smul_eq_nsmul]
        _ = S φ - T (S φ) := by simp [hS]
    refine ⟨(r : ℂ)⁻¹ • S φ, ?_⟩
    rw [map_smul, ← smul_sub, ← h_scalar, inv_smul_smul₀ hr]
  · rintro ⟨ψ, rfl⟩
    calc
      (∑ i ∈ range r, T ^ i) (ψ - T ψ) = ((∑ i ∈ range r, T ^ i) * (1 - T)) ψ := by simp
      _ = 0 := by rw [geom_sum_mul_neg, hT, sub_self, LinearMap.zero_apply]

/-- Let `π` be a complex representation of a commutative group and `z w` a finite family of
elements with `π (z w) ^ r = 1`, where `r ≠ 0`. The vectors whose translates by `z w ^ i`,
`0 ≤ i < r`, have sum `0` for each `w` are the image of the product of the operators `1 - z w`. -/
lemma iInf_ker_sum_pow_eq_range {G V ι : Type*} [CommGroup G] [AddCommGroup V] [Module ℂ V]
    [Fintype ι] (π : Representation ℂ G V) (z : ι → G) {r : ℕ} (hr : (r : ℂ) ≠ 0)
    (hz : ∀ w : ι, π (z w) ^ r = 1) :
    ⨅ w : ι, LinearMap.ker (∑ i ∈ range r, π (z w) ^ i) =
      (π.asAlgebraHom (∏ w : ι, (1 - .of ℂ G (z w)))).range := by
  classical
  -- Compute in the commutative group algebra, with `σ w = ∑ i < r, z w ^ i`.
  let ρ : MonoidAlgebra ℂ G →ₐ[ℂ] Module.End ℂ V := π.asAlgebraHom
  let y (w : ι) : MonoidAlgebra ℂ G := .of ℂ G (z w)
  let σ (w : ι) : MonoidAlgebra ℂ G := ∑ i ∈ range r, y w ^ i
  have h_mem (φ : V) :
      φ ∈ ⨅ w : ι, LinearMap.ker (∑ i ∈ range r, π (z w) ^ i) ↔ ∀ w, ρ (σ w) φ = 0 := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ρ, σ, y, map_sum, map_pow,
      Representation.asAlgebraHom_of]
  change _ = (ρ (∏ w, (1 - y w))).range
  refine le_antisymm (fun φ hφ ↦ ?_) ?_
  · -- On a vector killed by `σ w` the element `r - σ w` is the scalar `r`; `1 - z w` divides it.
    have h_scalar (s : Finset ι) : ρ (∏ w ∈ s, (↑r - σ w)) φ = (r : ℂ) ^ #s • φ := by
      induction s using cons_induction with
      | empty => simp
      | cons w s hw ih =>
        have h_factor : ρ (↑r - σ w) φ = (r : ℂ) • φ := by
          simp [(h_mem φ).1 hφ w, Nat.cast_smul_eq_nsmul]
        simp only [prod_cons, map_mul, Module.End.mul_apply, ih, map_smul, h_factor, card_cons,
          pow_succ, mul_smul]
    have h_dvd (w : ι) : 1 - y w ∣ ↑r - σ w := by
      have h_sum : ↑r - σ w = ∑ i ∈ range r, (1 - y w ^ i) := by simp [σ]
      rw [h_sum]
      exact dvd_sum fun i _ ↦ one_sub_dvd_one_sub_pow (y w) i
    obtain ⟨q, hq⟩ : ∏ w, (1 - y w) ∣ ∏ w, (↑r - σ w) :=
      prod_dvd_prod_of_dvd _ _ fun w _ ↦ h_dvd w
    rw [← smul_mem_iff _ (pow_ne_zero _ hr), ← h_scalar univ, hq, map_mul]
    exact ⟨ρ q φ, (Module.End.mul_apply _ _ φ).symm⟩
  · -- `σ w * (1 - z w) = 1 - z w ^ r` acts as `0`.
    rintro _ ⟨ψ, rfl⟩
    refine (h_mem _).2 fun w ↦ ?_
    have h_zero : ρ (σ w * (1 - y w)) = 0 := by
      rw [geom_sum_mul_neg, map_sub, map_one, map_pow, Representation.asAlgebraHom_of, hz,
        sub_self]
    rw [← Module.End.mul_apply, ← map_mul, prod_eq_mul_prod_compl w, ← mul_assoc, map_mul, h_zero,
      zero_mul, LinearMap.zero_apply]

/-- For levels `K' ≤ K` such that `classAut stdRatPoints K g` and `classAut stdRatPoints K' g` are
trivial for every `g`, the dimension of `levelSpace (algFormRep κ e) K'` is `[K : K']` times the
dimension of `levelSpace (algFormRep κ e) K`. -/
lemma relIndex_mul_finrank_levelSpace {K K' : Subgroup (Gf E n)} [IsLevel K] [IsLevel K']
    (h_le : K' ≤ K) (K_free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥)
    (K'_free : ∀ g : Gf E n, classAut stdRatPoints K' g = ⊥) :
    (K'.relIndex K : ℝ) * Module.finrank ℂ (levelSpace (algFormRep κ e) K) =
      Module.finrank ℂ (levelSpace (algFormRep κ e) K') := by
  -- At a free level the dimension is the number of classes times the dimension of the weight,
  -- and the number of classes is multiplied by the index (`classSum_one_of_le`).
  simp only [finrank_levelSpace_smoothFormRep K_free, finrank_levelSpace_smoothFormRep K'_free,
    Nat.cast_mul, mul_assoc, card_classes_eq_classSum K_free, card_classes_eq_classSum K'_free,
    classSum_one_of_le h_le]

/-- If a set `S` spans a vector space and an endomorphism `f` with image `W` maps `S` into `T`,
then the elements of `W` that lie in `T` span `W`. -/
lemma span_setOf_mem_eq_top_of_eq_range {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : Module.End ℂ V} {W : Submodule ℂ V} (hW : W = f.range) {S T : Set V}
    (hS : span ℂ S = ⊤) (h_maps : Set.MapsTo f S T) :
    span ℂ {φ : W | φ.val ∈ T} = ⊤ := by
  subst hW
  have h_image : span ℂ (f.rangeRestrict '' S) = ⊤ := by
    rw [span_image, hS, Submodule.map_top, LinearMap.range_rangeRestrict]
  refine eq_top_mono (span_mono ?_) h_image
  rintro _ ⟨φ, hφ, rfl⟩
  exact h_maps hφ

namespace Data

open Representation Module Valued Subgroup

/-! ### The levels and the scaling generators at the primes dividing `D.piN` -/

/-- Neither a place `w` above the prime `D.N` nor its conjugate is a chosen place
(`New.Data.IsChosen`), as the chosen places lie above the smaller primes `D.levelPrime i`. -/
lemma not_isChosen_of_N_mem {P : Parameters} (D : Data P) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) :
    ¬D.IsChosen w ∧ ¬D.IsChosen (star w) := by
  -- A chosen place has norm a prime `D.levelPrime i < D.N`; `w` and `star w` have norm `D.N`.
  have h_norm : w.q = D.N := P.q_eq_of_modEq_one D.N_modEq_one hw
  have h_not_chosen (u : FinPlace D.E) (hu : u.q = D.N) (h_chosen : D.IsChosen u) : False := by
    obtain ⟨i, -, h_above⟩ := D.isChosen_iff.1 h_chosen
    have h_lt : D.levelPrime i < D.N := Nat.cast_lt.1 (D.levelPrime_mem_Ioo i).2
    have h_eq : D.levelPrime i = D.N := by rw [← D.q_eq_levelPrime h_above, hu]
    exact h_lt.ne h_eq
  exact ⟨h_not_chosen w h_norm, h_not_chosen (star w) (by rw [q_star, h_norm])⟩

/-- Let `D` be admissible data, with CM field `E = D.E` and integer `π = D.piN` of `E` with `π π̄`
prime. The chain of theta lifts passes through hermitian spaces `X_j` of rank `D.n j`, with basis
indexed by `D.X j` and last index `Sum.inr ()`. An element `k` of the finite adelic unitary group
`Gf D.E (D.X j)` of `X_j` lies in the level `D.levelX j` if and only if it lies in `D.chosenLevel`
and, at every prime `w` dividing `π`, the last row of `k_w - 1` vanishes modulo `w`. Here
`k_w = k.atPlace w` is the component of `k` at `w`, and `v` is the valuation of the completion
`E_w`, which gives a uniformizer the value `exp (-1)`. -/
lemma mem_levelX {P : Parameters} (D : Data P) {j : ℕ} {k : Gf D.E (D.X j)} :
    k ∈ D.levelX j ↔
      k ∈ D.chosenLevel ∧
      ∀ w ∈ D.piNPlaces, ∀ b : D.X j,
        v (((k.atPlace w).val - 1) (Sum.inr ()) b) ≤ WithZero.exp (-1) := by
  rw [levelX, Subgroup.mem_inf]
  refine and_congr_right fun hk ↦ ?_
  have h_int : k ∈ stdLevel D.E (D.X j) := levelOf_le_stdLevel hk
  -- Besides integrality, membership says that each entry of the last row of `k - 1` lies in `(π)`.
  have h_cong : k.val ∈ congruenceGL (Ô D.E ∙ algebraMap (𝓞 D.E) (𝔸f D.E) D.piN) Sum.inr ↔
      ∀ b : D.X j, (k.val.val - 1) (Sum.inr ()) b ∈ Ô D.E ∙ algebraMap (𝓞 D.E) (𝔸f D.E) D.piN :=
    ⟨fun h b ↦ h.2 () b, fun h ↦ ⟨h_int, fun _ ↦ h⟩⟩
  have h_entry (b : D.X j) :
      (k.val.val - 1) (Sum.inr ()) b ∈ Ô D.E ∙ algebraMap (𝓞 D.E) (𝔸f D.E) D.piN ↔
        ∀ w ∈ D.piNPlaces, v (((k.atPlace w).val - 1) (Sum.inr ()) b) ≤ WithZero.exp (-1) := by
    rw [sub_one_mem_span_iff_atPlace h_int]
    simp +contextual only [D.mem_piNPlaces, D.intValuation_piN]
  rw [Subgroup.mem_subgroupOf, h_cong, forall_congr' h_entry]
  tauto

/-- Let `S` be a set of places above `N`, and take the finite adelic unitary group of the space
`X_j` of stage `j`. An integral element (`stdLevel`) with component `1` off `S` and its conjugates
lies in the principal congruence subgroup `D.chosenLevel`. -/
lemma inf_supportedOn_le_chosenLevel {P : Parameters} (D : Data P) {j : ℕ}
    {S : Set (FinPlace D.E)} (hS : ∀ w ∈ S, ↑D.N ∈ w.asIdeal) :
    stdLevel D.E (D.X j) ⊓ Gf.supportedOn (D.X j) S ≤ D.chosenLevel :=
  (inf_supportedOn_le_principalLevel fun w hw ↦ D.not_isChosen_of_N_mem (hS w hw)).trans
    (D.principalLevel_le_chosenLevel dvd_rfl)

/-- The scalings at a prime `w` dividing `π = D.piN`: the integral ideles of norm one that are `1`
off `w` and its conjugate. -/
def IsScalingAt {P : Parameters} (D : Data P) (w : D.piNPlaces) (z : unitary (𝔸f D.E)) : Prop :=
  z.val ∈ Ô D.E ∧ ∀ u : FinPlace D.E, u ≠ w.val → star u ≠ w.val → z.val u = 1

/-- Let `D` be admissible data, with CM field `E = D.E`, prime `N = D.N` and integer `π = D.piN` of
`E` with `π π̄ = N`. Let `w` be a prime of `E` dividing `π`; its residue field has `N` elements.
There is a scaling `z` at `w` whose component `z_w` generates the units of the residue field:
`z_w ^ i` is congruent to `1` modulo `w` if and only if `N - 1` divides `i`. -/
lemma exists_isScalingAt_valuation_pow_iff {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    ∃ z : unitary (𝔸f D.E),
      D.IsScalingAt w z ∧ ∀ i : ℕ, v (z.val w ^ i - 1) < 1 ↔ D.N - 1 ∣ i := by
  -- Let `x` be a local unit at `w` that generates the cyclic group of units of the residue field,
  -- which has `D.N - 1` elements; take the idele of `x` divided by its conjugate.
  obtain ⟨x, hx⟩ : ∃ x : (LocInt w.val).unitGroup,
      orderOf ((LocInt w.val).unitGroupToResidueFieldUnits x) = Nat.card (ResField w.val)ˣ :=
    (LocInt w.val).surjective_unitGroupToResidueFieldUnits.exists.1
      IsCyclic.exists_ofOrder_eq_natCard
  have h_split : star w.val ≠ w :=
    (ne_of_mem_of_not_mem w.property (D.isSplitLevel_piNPlaces.star_notMem w w.property)).symm
  have h_order (i : ℕ) : v (((x : (LocField w.val)ˣ) : LocField w.val) ^ i - 1) < 1 ↔
      D.N - 1 ∣ i := by
    rw [← D.isSplitLevel_piNPlaces.q_eq w w.property, ← card_ResField, ← Nat.card_units, ← hx,
      orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun h ↦ Units.ext (residue_eq_iff_valuation_sub_lt_one.2 h),
      fun h ↦ residue_eq_iff_valuation_sub_lt_one.1 (Units.ext_iff.1 h)⟩
  have h_idele {y : (LocField w.val)ˣ} (hy : v y.val = 1) (u : FinPlace D.E) :
      v ((locIdele w.val y).val u) = 1 :=
    mem_idelesUnitOff.1 (locIdele_mem_idelesUnitOff (S := ∅) hy) u (Set.notMem_empty u)
  refine ⟨divStar (locIdele w x), ⟨?_, fun u hu hu_star ↦ ?_⟩, fun i ↦ ?_⟩
  · simp [coe_divStar, ← map_inv, mem_Ô, h_idele, (v.mem_unitGroup_iff _ _).1 x.property]
  · simp [coe_divStar, ← map_inv, hu, hu_star]
  · -- As `w` splits, the component at `w` is `x`.
    simpa [coe_divStar, ← map_inv, h_split, ← WithZero.exp_add] using h_order i

/-- A chosen scaling `z_w` at a prime `w` dividing `π`: it is integral, it is `1` off `w` and its
conjugate, and its component at `w` has order `N - 1` modulo `w`, so it reduces to a generator of
the units of the residue field. -/
def scalingGenerator {P : Parameters} (D : Data P) (w : D.piNPlaces) : unitary (𝔸f D.E) :=
  (D.exists_isScalingAt_valuation_pow_iff w).choose

lemma isScalingAt_scalingGenerator {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.IsScalingAt w (D.scalingGenerator w) :=
  (D.exists_isScalingAt_valuation_pow_iff w).choose_spec.1

/-- The `i`-th power of the component at `w` of the chosen scaling `z_w = D.scalingGenerator w` is
congruent to `1` modulo `w` if and only if `N - 1` divides `i`. -/
lemma valuation_scalingGenerator_pow_sub_one_lt_one_iff {P : Parameters} (D : Data P)
    (w : D.piNPlaces) (i : ℕ) :
    v ((D.scalingGenerator w).val w ^ i - 1) < 1 ↔ D.N - 1 ∣ i :=
  (D.exists_isScalingAt_valuation_pow_iff w).choose_spec.2 i

/-- The scalar matrix of a scaling `z` at `w` (integral, and `1` off `w` and its conjugate) lies in
the maximal compact subgroup at `w`. -/
lemma scalarFin_mem_maxCompactAt_of_isScalingAt {P : Parameters} (D : Data P) (w : D.piNPlaces)
    (ι : Type) [Fintype ι] [DecidableEq ι] {z : unitary (𝔸f D.E)} (hz : D.IsScalingAt w z) :
    scalarFin ι z ∈ maxCompactAt ι w := by
  obtain ⟨h_int, h_supp⟩ := hz
  refine ⟨mem_stdLevel.2 fun i j ↦ ?_, Gf.mem_supportedOn.2 fun u hu hu_star ↦ Units.ext ?_⟩
  · simp [scalarFin, diagonal_apply, ite_mem, h_int]
  · rw [scalarFin_atPlace, h_supp u hu hu_star]
    exact diagonal_one

/-- The scalar matrix of the chosen scaling `z_w = D.scalingGenerator w` lies in the maximal compact
subgroup at `w`. -/
lemma scalarFin_scalingGenerator_mem_maxCompactAt {P : Parameters} (D : Data P) (w : D.piNPlaces)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    scalarFin ι (D.scalingGenerator w) ∈ maxCompactAt ι w :=
  D.scalarFin_mem_maxCompactAt_of_isScalingAt w ι (D.isScalingAt_scalingGenerator w)

/-- The scalar matrix, of size `D.X j`, of the chosen scaling `z_w = D.scalingGenerator w` lies in
the principal congruence subgroup `D.chosenLevel`. -/
lemma scalarFin_scalingGenerator_mem_chosenLevel {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) :
    scalarFin (D.X j) (D.scalingGenerator w) ∈ D.chosenLevel :=
  D.inf_supportedOn_le_chosenLevel (by simp [D.isSplitLevel_piNPlaces.natCast_level_mem])
    (D.scalarFin_scalingGenerator_mem_maxCompactAt w _)

/-- Let `D` be admissible data (`New.Data`), with CM field `E = D.E`, prime `N = D.N` and integer
`π = D.piN` of `E` with `π π̄ = N`, and let `w` be a prime dividing `π`. The chosen scaling
`z_w = D.scalingGenerator w` is an integral finite idele with `z_w z̄_w = 1` that is `1` off `w` and
its conjugate and has order `N - 1` modulo `w`; `scalarFin (D.X j) z_w` is its scalar matrix with
rows indexed by `D.X j`. The `i`-th power of this matrix lies in the level `D.levelX j` if and only
if `N - 1` divides `i`. -/
lemma scalarFin_scalingGenerator_pow_mem_levelX_iff {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) (i : ℕ) :
    scalarFin (D.X j) (D.scalingGenerator w) ^ i ∈ D.levelX j ↔ D.N - 1 ∣ i := by
  rw [← D.valuation_scalingGenerator_pow_sub_one_lt_one_iff w i, mem_levelX,
    and_iff_right (pow_mem (D.scalarFin_scalingGenerator_mem_chosenLevel w) i)]
  have h_lt (x : WithZero (Multiplicative ℤ)) : x < 1 ↔ x ≤ .exp (-1) := by
    simp [← WithZero.lt_mul_exp_iff_le, ← WithZero.exp_add]
  -- At a place `u` the matrix `z_w ^ i - 1` is the scalar `(z_w u) ^ i - 1`.
  have h_entry (u : FinPlace D.E) :
      ((scalarFin (D.X j) (D.scalingGenerator w) ^ i).atPlace u).val - 1 =
        Matrix.diagonal fun _ ↦ (D.scalingGenerator w).val u ^ i - 1 := by
    simp [← map_pow, scalarFin_atPlace, ← diagonal_one, diagonal_sub]
  simp only [h_entry, h_lt]
  -- The congruence at `w` is the condition on the right; at the other `u ∣ π` the scaling is `1`.
  refine ⟨fun h_cong ↦ ?_, fun h_cong u hu b ↦ ?_⟩
  · simpa only [diagonal_apply_eq] using h_cong w w.property (.inr ())
  obtain rfl | hne := eq_or_ne u w
  · cases b <;> simp [h_cong]
  · have h_star : star u ≠ w := fun h_eq ↦
      D.isSplitLevel_piNPlaces.star_notMem u hu (by simpa only [h_eq] using w.property)
    simp [(D.isScalingAt_scalingGenerator w).2 u hne h_star]

/-! ### Ramified source forms -/

/-- The representation of the norm-one finite adeles U(1)(𝔸_f) on source forms, by right translation
by scalar matrices. -/
def centralRep {P : Parameters} (D : Data P) : Representation ℂ (unitary (𝔸f D.E)) D.SourceForm :=
  algFormCentralRep

/-- On the underlying forms, `z` acts by right translation by its scalar matrix. -/
lemma coe_centralRep_apply {P : Parameters} (D : Data P) (z : unitary (𝔸f D.E)) (φ : D.SourceForm) :
    (D.centralRep z φ).val = algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) φ.val :=
  rfl

/-- Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, prime `N = D.N` and
integer `π = D.piN` of `E` with `π π̄ = N`, and let `w` be a prime dividing `π`. The finite adelic
unitary group of `X_j` acts by right translation (`algFormRep`) on the algebraic forms whose weight
at each infinite place `τ` has `D.columnCount τ h` columns of height `h` and last entry
`D.lastEntry j τ`; `levelSpace` is the subspace fixed by the level `D.levelX j`. On it a finite
idele `z` with `z z̄ = 1` acts by translation by its scalar matrix (`algFormCentralRep`). For
`z = D.scalingGenerator w`, which is `1` off `w` and its conjugate and has order `N - 1` modulo `w`,
the `(N - 1)`-th power of this operator is the identity. -/
lemma algFormCentralRep_scalingGenerator_pow {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) :
    (algFormCentralRep (D.scalingGenerator w) :
      End ℂ (levelSpace (algFormRep D.columnCount (D.lastEntry j)) (D.levelX j))) ^ (D.N - 1) =
        1 := by
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  have h_mem : scalarFin (D.X j) (D.scalingGenerator w) ^ (D.N - 1) ∈ D.levelX j :=
    (D.scalarFin_scalingGenerator_pow_mem_levelX_iff w (D.N - 1)).2 dvd_rfl
  rw [← map_pow] at h_mem ⊢
  rw [coe_algFormCentralRep_apply]
  simpa using mem_levelSpace.1 φ.property ⟨_, h_mem⟩

lemma centralRep_scalingGenerator_pow_eq_one {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.centralRep (D.scalingGenerator w) ^ (D.N - 1) = 1 :=
  D.algFormCentralRep_scalingGenerator_pow w

/-- The ramified source forms: those for which, at each `w ∣ π`, the translates by the powers
`z_w ^ i`, `0 ≤ i < N - 1`, of the chosen scaling `z_w = D.scalingGenerator w` have sum `0`. -/
def ramifiedSourceForms {P : Parameters} (D : Data P) : Submodule ℂ D.SourceForm :=
  ⨅ w : D.piNPlaces, LinearMap.ker (∑ i ∈ range (D.N - 1), D.centralRep (D.scalingGenerator w) ^ i)

lemma cast_N_sub_one_ne_zero {P : Parameters} (D : Data P) : (↑(D.N - 1) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.sub_ne_zero_of_lt D.N_prime.one_lt)

/-- The product over `w ∈ s` of the operators `1 - z_w` on source forms, where
`z_w = D.scalingGenerator w` acts through `D.centralRep`. -/
def ramifyingOp {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) :
    Module.End ℂ D.SourceForm :=
  D.centralRep.asAlgebraHom (∏ w ∈ s, (1 - .of ℂ _ (D.scalingGenerator w)))

/-- For admissible data `D`, let `π = D.piN` be the integer of `E` with `π π̄ = N`, the prime `D.N`.
For each prime `w` dividing `π` the chosen scaling `z_w = D.scalingGenerator w` acts on source forms
by right translation by its scalar matrix. The ramified source forms, those whose translates by
`z_w ^ i`, `0 ≤ i < N - 1`, have sum `0` for each `w`, are the image of `D.ramifyingOp univ`, the
product of the operators `1 - z_w` over all `w` dividing `π`. -/
lemma ramifiedSourceForms_eq_range {P : Parameters} (D : Data P) :
    D.ramifiedSourceForms = (D.ramifyingOp univ).range :=
  iInf_ker_sum_pow_eq_range D.centralRep D.scalingGenerator D.cast_N_sub_one_ne_zero
    D.centralRep_scalingGenerator_pow_eq_one

/-- Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, prime `N = D.N` and
integer `π = D.piN` of `E` with `π π̄ = N`, and let `w` be a prime dividing `π`. The finite adelic
unitary group of `X_j` acts by right translation (`algFormRep`) on the algebraic forms whose weight
at each infinite place `τ` has `D.columnCount τ h` columns of height `h` and last entry
`D.lastEntry j τ`. Let `φ` lie in the subspace (`levelSpace`) fixed by the level `D.levelX j`. The
finite idele `z_w = D.scalingGenerator w` is `1` off `w` and its conjugate, has order `N - 1` modulo
`w`, and acts through its scalar matrix (`scalarFin`). The translates of `φ` by `z_w ^ i`,
`0 ≤ i < N - 1`, have sum `0` if and only if `φ = ψ - z_w ψ` for a form `ψ` of the same weight and
level. -/
theorem sum_scalingGenerator_pow_eq_zero_iff_exists_eq_sub {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) (φ : levelSpace (algFormRep D.columnCount (D.lastEntry j)) (D.levelX j)) :
    ∑ i ∈ range (D.N - 1), algFormRep D.columnCount (D.lastEntry j)
        (scalarFin (D.X j) (D.scalingGenerator w) ^ i) φ.val = 0 ↔
      ∃ ψ : levelSpace (algFormRep D.columnCount (D.lastEntry j)) (D.levelX j),
        φ.val = ψ.val - algFormRep D.columnCount (D.lastEntry j)
          (scalarFin (D.X j) (D.scalingGenerator w)) ψ.val := by
  -- The operator `T` of `z_w` on the forms of this level has `T ^ (N - 1) = 1`.
  let T : End ℂ (levelSpace (algFormRep D.columnCount (D.lastEntry j)) (D.levelX j)) :=
    algFormCentralRep (D.scalingGenerator w)
  have h_iff : ∑ i ∈ range (D.N - 1), (T ^ i) φ = 0 ↔
      ∃ ψ : levelSpace (algFormRep D.columnCount (D.lastEntry j)) (D.levelX j), φ = ψ - T ψ :=
    sum_pow_apply_eq_zero_iff_exists_eq_sub D.cast_N_sub_one_ne_zero
      (D.algFormCentralRep_scalingGenerator_pow w) φ
  simpa only [T, Subtype.ext_iff, Submodule.coe_sum, Submodule.coe_sub, Submodule.coe_zero,
    ← map_pow, coe_algFormCentralRep_apply] using h_iff

/-- For admissible data `D`, let `π = D.piN` be the integer of `E` with `π π̄ = N`, the prime `D.N`.
The source forms `D.SourceForm` are the algebraic forms on the unitary group of `X_0`, of the weight
of `X_0`, fixed by the level `D.levelX 0`. For a prime `u` dividing `π` the chosen scaling
`z_u = D.scalingGenerator u` acts on them by right translation by its scalar matrix. Let `φ` be a
ramified source form: for each `u` its translates by `z_u ^ i`, `0 ≤ i < N - 1`, have sum `0`. Then
for each prime `w` dividing `π` there is a source form `ψ` with `φ = ψ - z_w ψ`. -/
lemma exists_eq_sub_scalingGenerator {P : Parameters} (D : Data P) (w : D.piNPlaces)
    {φ : D.SourceForm} (hφ : φ ∈ D.ramifiedSourceForms) :
    ∃ ψ : D.SourceForm,
      φ.val = ψ.val - algFormRep D.columnCount (D.lastEntry 0)
        (scalarFin (D.X 0) (D.scalingGenerator w)) ψ.val := by
  have h_sum : (∑ i ∈ range (D.N - 1), D.centralRep (D.scalingGenerator w) ^ i) φ = 0 :=
    (Submodule.mem_iInf _).1 hφ w
  refine (D.sum_scalingGenerator_pow_eq_zero_iff_exists_eq_sub w φ).1 ?_
  simpa only [Subtype.ext_iff, LinearMap.sum_apply, Submodule.coe_sum, Submodule.coe_zero,
    ← map_pow, coe_centralRep_apply] using h_sum

/-- At each infinite place `τ`, the sum over heights `h` below the rank of `X_0` of
`h * D.columnCount τ h` is at most `a = D.a`. Here `D.columnCount τ h` counts the columns of height
`h` in the Young diagram of the weight of `D`. So that diagram has at most `a` boxes in those
columns. -/
lemma sum_height_mul_columnCount_le {P : Parameters} (D : Data P) (τ : D.Φ) :
    ∑ h ∈ range (Fintype.card (D.X 0)), h * D.columnCount τ h ≤ D.a := by
  -- The rank is `k`, and below height `k` only columns of height `1` occur, at most `a` of them.
  have h_zero (h : ℕ) (h_lt : h ∈ range D.k) (h_ne : h ≠ 1) : h * D.columnCount τ h = 0 := by
    grind [columnCount]
  rw [card_X, n, zero_mul, add_zero, sum_eq_ite 1 h_zero]
  grind [columnCount]

/-- If a level `K` contains the scalar matrix of the chosen scaling `z_w = D.scalingGenerator w`,
then the index in `K` of its intersection with the level `D.levelX 0` is at least `N - 1`. -/
lemma N_sub_one_le_relIndex_levelX {P : Parameters} (D : Data P) (w : D.piNPlaces)
    {K : Subgroup (Gf D.E (D.X 0))} [hK : IsLevel K]
    (h_mem : scalarFin (D.X 0) (D.scalingGenerator w) ∈ K) :
    D.N - 1 ≤ (D.levelX 0).relIndex K := by
  -- Some power `z_w ^ i` with `0 < i ≤ index` lies in `levelX 0`, and then `N - 1 ∣ i`.
  obtain ⟨i, hi_pos, hi_le, hi_mem, -⟩ := exists_pow_mem_of_relIndex_ne_zero
    (hK.isCompact.relIndex_ne_zero D.isLevel_levelX.isOpen) h_mem
  exact (Nat.le_of_dvd hi_pos
    ((D.scalarFin_scalingGenerator_pow_mem_levelX_iff w i).1 hi_mem)).trans hi_le

/-- For admissible data `D`, a source form `φ` fixed by the norm-one finite idele `z` under
`D.centralRep` is fixed by right translation by the group generated by `D.levelX 0` and the scalar
matrix `scalarFin (D.X 0) z`. -/
lemma coe_mem_levelSpace_sup_zpowers {P : Parameters} (D : Data P) {z : unitary (𝔸f D.E)}
    {φ : D.SourceForm} (hφ : D.centralRep z φ = φ) :
    φ.val ∈ levelSpace (algFormRep D.columnCount (D.lastEntry 0))
      (D.levelX 0 ⊔ zpowers (scalarFin (D.X 0) z)) := by
  let F : Gf D.E (D.X 0) → WeylIndex (D.X 0) D.columnCount → ℂ := φ.val
  have h_level : D.levelX 0 ≤ rightStabilizer F := fun k hk g ↦ by
    simpa using levelSpace_smoothFormRep_apply φ.property 1 g ⟨k, hk⟩
  have h_fixed : algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) φ.val = φ.val := by
    rw [← coe_centralRep_apply, hφ]
  have h_scalar : scalarFin (D.X 0) z ∈ rightStabilizer F := fun g ↦ by
    have h_apply :
        (algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) φ.val).val g = F g := by
      rw [h_fixed]
    simpa using h_apply
  refine mem_levelSpace.2 fun k ↦ ?_
  ext g a
  have h_eq : F (g * k) = F g := sup_le h_level (zpowers_le.2 h_scalar) k.property g
  simpa using congrFun h_eq a

/-- For admissible data `D`, let `w` be a prime of `E` dividing `π = D.piN`, where `π π̄ = N` is the
prime `D.N`. The chosen scaling `z_w = D.scalingGenerator w` acts on the space `D.SourceForm` of
source forms through `D.centralRep`, by right translation by its scalar matrix. The source forms
fixed by `z_w` form a subspace of dimension at most `1 / (N - 1)` times the dimension of all source
forms. -/
lemma finrank_ker_one_sub_scalingGenerator_le {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker ≤
      (D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm := by
  classical
  -- The kernel is fixed by the level `K` generated by `levelX 0` and the scalar matrix of
  -- `z_w = D.scalingGenerator w`. Both levels are free, so the dimensions differ by the factor
  -- `[K : levelX 0]`, which is at least `N - 1`.
  let K : Subgroup (Gf D.E (D.X 0)) :=
    D.levelX 0 ⊔ zpowers (scalarFin (D.X 0) (D.scalingGenerator w))
  have hK : K ≤ D.chosenLevel :=
    sup_le inf_le_left (zpowers_le.2 (D.scalarFin_scalingGenerator_mem_chosenLevel w))
  have K_level : IsLevel K :=
    ⟨hK.trans levelOf_le_stdLevel, isOpen_mono le_sup_left D.isLevel_levelX.isOpen⟩
  have index_ge : D.N - 1 ≤ (D.levelX 0).relIndex K :=
    D.N_sub_one_le_relIndex_levelX w (zpowers_le.1 le_sup_right)
  have h_ker : finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker ≤
      finrank ℂ (levelSpace (algFormRep D.columnCount (D.lastEntry 0)) K) := by
    rw [← finrank_map_subtype_eq]
    refine finrank_mono (map_le_iff_le_comap.2 fun φ hφ ↦ ?_)
    have h_fixed : D.centralRep (D.scalingGenerator w) φ = φ :=
      (sub_eq_zero.1 (LinearMap.mem_ker.1 hφ)).symm
    exact D.coe_mem_levelSpace_sup_zpowers h_fixed
  have h_rank : Fintype.card (D.X 0) ≤ 2 * D.n D.m := by
    rw [card_X]
    exact (D.n_mono D.m.zero_le).trans (Nat.le_mul_of_pos_left _ two_pos)
  have K_free : ∀ g : Gf D.E (D.X 0), classAut stdRatPoints K g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel hK h_rank
  have h_dim : ((D.levelX 0).relIndex K : ℝ) *
      finrank ℂ (levelSpace (algFormRep D.columnCount (D.lastEntry 0)) K) =
        finrank ℂ D.SourceForm :=
    relIndex_mul_finrank_levelSpace le_sup_left K_free D.classAut_levelX_zero_eq_bot
  have N_pos : (0 : ℝ) < D.N - 1 := sub_pos.2 (Nat.one_lt_cast.2 D.N_prime.one_lt)
  have cast_index_ge : (D.N - 1 : ℝ) ≤ (D.levelX 0).relIndex K :=
    (Nat.cast_pred D.N_prime.pos).symm.trans_le (Nat.cast_le.2 index_ge)
  refine (le_inv_mul_iff₀ N_pos).2 ?_
  calc (D.N - 1 : ℝ) * finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker
      ≤ (D.levelX 0).relIndex K *
          finrank ℂ (levelSpace (algFormRep D.columnCount (D.lastEntry 0)) K) :=
        mul_le_mul cast_index_ge (Nat.cast_le.2 h_ker) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = finrank ℂ D.SourceForm := h_dim

/-- The kernel of a product of two endomorphisms of a finite-dimensional space has dimension at most
the sum of the dimensions of the two kernels. -/
lemma _root_.New.finrank_ker_mul_le {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (f g : End ℂ V) : finrank ℂ (f * g).ker ≤ finrank ℂ f.ker + finrank ℂ g.ker := by
  have h_rank : Module.rank ℂ (f.ker.comap g) ≤ Module.rank ℂ f.ker + Module.rank ℂ g.ker := by
    simpa only [Cardinal.lift_id] using g.lift_rank_comap_le f.ker
  simp only [← finrank_eq_rank] at h_rank
  rw [End.mul_eq_comp, LinearMap.ker_comp]
  exact_mod_cast h_rank

lemma ramifyingOp_empty {P : Parameters} (D : Data P) : D.ramifyingOp ∅ = 1 := by
  simp [ramifyingOp]

/-- Adding a prime `w ∉ s` to `s` multiplies `D.ramifyingOp s` on the left by `1 - z_w`, where
`z_w = D.scalingGenerator w` acts on source forms through `D.centralRep`. -/
lemma ramifyingOp_cons {P : Parameters} (D : Data P) (w : D.piNPlaces) {s : Finset D.piNPlaces}
    (hw : w ∉ s) :
    D.ramifyingOp (cons w s hw) = (1 - D.centralRep (D.scalingGenerator w)) * D.ramifyingOp s := by
  unfold ramifyingOp
  rw [Finset.prod_cons, asAlgebraHom_one_sub_mul]

/-- For admissible data `D`, let `s` be a finite set of primes of `E` dividing `π = D.piN`, where
`π π̄ = N` is the prime `D.N`. For `w ∈ s` the chosen scaling `z_w = D.scalingGenerator w` acts on
the space `D.SourceForm` of source forms by right translation by its scalar matrix. The kernel of
`D.ramifyingOp s`, the product of the operators `1 - z_w` over `w ∈ s`, has dimension at most
`#s / (N - 1)` times the dimension of all source forms. -/
lemma finrank_ker_ramifyingOp_le {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) :
    finrank ℂ (D.ramifyingOp s).ker ≤ #s * ((D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm) := by
  induction s using cons_induction with
  | empty => simp [ramifyingOp_empty, End.one_eq_id]
  | cons w s hw ih =>
    have h_ker : finrank ℂ (D.ramifyingOp (cons w s hw)).ker ≤
        finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker +
          finrank ℂ (D.ramifyingOp s).ker := by
      rw [D.ramifyingOp_cons w hw]
      exact finrank_ker_mul_le _ _
    calc (finrank ℂ (D.ramifyingOp (cons w s hw)).ker : ℝ)
        ≤ finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker +
            finrank ℂ (D.ramifyingOp s).ker := by exact_mod_cast h_ker
      _ ≤ (D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm +
            #s * ((D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm) :=
          add_le_add (D.finrank_ker_one_sub_scalingGenerator_le w) ih
      _ = #(cons w s hw) * ((D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm) := by
          rw [card_cons, Nat.cast_succ, add_one_mul, add_comm]

/-- The ramified source forms have dimension at least `1 - f / (N - 1)` times the dimension of all
source forms, where `f` is the number of infinite places of `E`. -/
lemma le_finrank_ramifiedSourceForms {P : Parameters} (D : Data P) :
    (1 - D.f / (D.N - 1 : ℝ)) * finrank ℂ D.SourceForm ≤ finrank ℂ D.ramifiedSourceForms := by
  have h_rank : (finrank ℂ D.ramifiedSourceForms + finrank ℂ (D.ramifyingOp univ).ker : ℝ) =
      finrank ℂ D.SourceForm := by
    rw [ramifiedSourceForms_eq_range, ← Nat.cast_add, LinearMap.finrank_range_add_finrank_ker]
  have h_ker : finrank ℂ (D.ramifyingOp univ).ker ≤
      D.f / (D.N - 1 : ℝ) * finrank ℂ D.SourceForm := by
    simpa [card_piNPlaces, div_eq_mul_inv, mul_assoc] using D.finrank_ker_ramifyingOp_le univ
  linarith

/-- The proportion `f / (N - 1)` is at most `b⁻⁸`, because `f ≤ b` and `b⁹ + 1 ≤ N`. -/
lemma f_div_N_sub_one_le {P : Parameters} (D : Data P) : D.f / (D.N - 1 : ℝ) ≤ (D.b ^ 8)⁻¹ := by
  have hb : 0 < D.b := HasLogBound.pos D
  have hf : D.f ≤ D.b := D.le_of_hasLogBound
  have hN : D.b ^ 9 ≤ D.N - 1 := le_sub_iff_add_le.2 D.le_of_hasLogBound
  calc D.f / (D.N - 1 : ℝ) ≤ D.b / D.b ^ 9 := by gcongr
    _ = (D.b ^ 8)⁻¹ := by field

/-- If the source form `φ` is `B`-short, then `D.ramifyingOp s φ`, its image under the product of
the operators `1 - z_w` over `w ∈ s`, with `z_w = D.scalingGenerator w` acting by its scalar matrix,
is `4 ^ #s * B`-short. -/
lemma isShort_ramifyingOp {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) {B : ℝ}
    {φ : D.SourceForm} (hφ : IsShort B φ.val) :
    IsShort (4 ^ #s * B) (D.ramifyingOp s φ).val := by
  induction s using cons_induction with
  | empty => simpa [ramifyingOp_empty] using hφ
  | cons w s hw ih =>
    rw [card_cons, pow_succ', mul_assoc]
    simpa [ramifyingOp_cons, coe_centralRep_apply] using
      ih.sub_translate (mem_of_le_of_mem inf_le_left
        (D.scalarFin_scalingGenerator_mem_maxCompactAt w (D.X 0)))

/-- The logarithm of the quantity bounded in `span_isShort_eq_top` below is at most
`D.errorUnit`. The comparison of the exponents is the linear problem solved by the default
argument of `le_of_hasLogBound`; it is run here with the `max`es of the instance exponents
unfolded, the conditions that `linarith` decides resolved directly, and the remaining ones
split. -/
private lemma log_shortBasisConst_pow_le_errorUnit {P : Parameters} (D : Data P) :
    Real.log (4 ^ D.f * (6 * (D.q₁ * P.d) * (D.f * D.k) ^ 2 : ℝ) ^
      (6 * (D.k * D.f + D.f * D.a))) ≤ D.errorUnit :=
  D.le_of_hasLogBound (h_exp := by
      have hx_1 := D.scale_1'
      have hx_2 := D.mul_log_logB_le_logX
      have hx_3 := D.scale_3'
      have hx_4 := D.scale_4'
      have hx_5 := D.log_logX₁_le_log_logB
      have hx_6 := D.constantBound_le_log_logB
      have hx_7 := D.log_logB_le_logB
      have hx_8 := D.log_logB_pos
      have hx_9 := D.log_logB_ge
      have hx_10 := D.logX_pos
      have hx_11 := D.logX₁_pos
      have hx_12 := D.logB_pos
      have hx_13 := D.log_logX₁_pos
      have hx_14 := (D.constantBound_bounds).1
      have hx_15 := (D.constantBound_bounds).2.1
      have hx_16 := (D.constantBound_bounds).2.2.1
      have hx_17 := (D.constantBound_bounds).2.2.2
      have hx_18 := le_abs_self (chowlaSelbergConst P.d)
      have hx_19 := neg_abs_le (chowlaSelbergConst P.d)
      have hx_20 := abs_nonneg (chowlaSelbergConst P.d)
      have hx_21 : (0 : ℝ) ≤ P.q₀ := Nat.cast_nonneg P.q₀
      have hx_22 : (0 : ℝ) ≤ P.d := Nat.cast_nonneg P.d
      have hx_23 : (0 : ℝ) ≤ D.q₁ := Nat.cast_nonneg D.q₁
      (try simp only [_root_.max_def]) <;> (try simp) <;>
      (try simp (disch := linarith) only [_root_.ite_eq_right]) <;>
      (try split_ifs) <;> (try linarith))

/-- For admissible data `D` (`New.Data`), let `f = D.f` be the number of infinite places of the
field `D.E`, let `x` and `b` be the scales of `D` and `a = x b`, so that
`D.errorUnit = f a (log b)³`. The source forms are spanned by those that are `B`-short for
`B = exp D.errorUnit / 4 ^ f`: their values are `p`-adically integral for every `p`, and all
conjugates of the values have squared norm at most `B`. -/
lemma span_isShort_eq_top {P : Parameters} (D : Data P) :
    span ℂ {φ : D.SourceForm | IsShort (D.errorUnit.exp / 4 ^ D.f) φ.val} = ⊤ := by
  have h_boxes : boxes D.columnCount (Fintype.card (D.X 0)) ≤ D.f * D.a := by
    simpa using sum_le_card_nsmul univ _ D.a fun τ _ ↦ D.sum_height_mul_columnCount_le τ
  -- The base in `h_bound` is `shortBasisConst` for the rank `D.k` of `X_0` and the natural number
  -- `D.q₁ * P.d`, which lies in the different of `E`; `D.errorUnit` bounds its logarithm.
  have h_const : (shortBasisConst D.E (D.X 0) (D.q₁ * P.d) : ℝ) =
      6 * (D.q₁ * P.d) * (D.f * D.k) ^ 2 := by
    simp [n]
  have h_bound : 4 ^ D.f * (6 * (D.q₁ * P.d) * (D.f * D.k) ^ 2 : ℝ) ^
      (6 * (D.k * D.f + D.f * D.a)) ≤ D.errorUnit.exp :=
    Real.le_exp_of_log_le (log_shortBasisConst_pow_le_errorUnit D)
  have h_rank : Fintype.card (D.X 0) = D.k := by rw [card_X, n, zero_mul, add_zero]
  refine New.span_isShort_eq_top D.classAut_levelX_zero_eq_bot P.conductor_mem_differentIdeal
    (Nat.add_le_add_left h_boxes _) ?_
  rw [le_div_iff₀' (by positivity), h_const, h_rank]
  exact h_bound

/-- The ramified source forms `D.ramifiedSourceForms` are spanned by those that are `B`-short for
`B = exp D.errorUnit`: their values are `p`-adically integral for every `p`, and all conjugates of
the values have squared norm at most `B`. -/
lemma span_isShort_ramifiedSourceForms_eq_top {P : Parameters} (D : Data P) :
    span ℂ {φ : D.ramifiedSourceForms | IsShort D.errorUnit.exp (φ : D.SourceForm).val} = ⊤ := by
  -- The `Z`-short source forms span, and `∏ (1 - z_w)` makes them `4 ^ f Z`-short.
  let Z : ℝ := D.errorUnit.exp / 4 ^ D.f
  have h_maps : Set.MapsTo (D.ramifyingOp univ) {φ : D.SourceForm | IsShort Z φ.val}
      {φ : D.SourceForm | IsShort D.errorUnit.exp φ.val} := by
    intro φ hφ
    simpa [Z, card_piNPlaces, mul_div_cancel₀] using D.isShort_ramifyingOp univ hφ
  exact span_setOf_mem_eq_top_of_eq_range D.ramifiedSourceForms_eq_range D.span_isShort_eq_top
    h_maps

end Data

end New

end

end GrhPort3

-- New.Spanning.Unfolding.FillingAdmissible
section GrhPort4

/-!
# Filling data for admissible data: fit to Y₀, Bessel bounds, standing hypotheses

For admissible data `D`, the file shows that the filling data `New.Data.filling` fit the space `Y₀`.
It also shows that they satisfy the standing hypotheses `New.Filling.IsAdmissible`, so that the
general filling theorem applies.

## Main definitions and results

* `New.Data.filling_fits`: the filling data `New.Data.filling` fit the space `Y₀`
  (`New.Filling.Fits`).
* `New.Data.sourceFormCoords`: source forms in coordinates, indexed by pairs (class, Bessel
  coordinate).
* `New.Data.goodProjTranslate`: the map from forms of level `M` on `Y₀` to the image of the good
  idempotent `New.Data.e₀`. It is a translation followed by this idempotent, scaled by the order of
  the finite group `𝖦`.
* `New.Data.card_besselSystem_le_pow`, `New.Data.card_besselCoord_le_pow`: the Bessel system at one
  place has at most `b ^ (2 k)` coordinates, and their tensor product at most `b ^ (2 k f)`.
* `New.Data.log_filling_besselDegree_mem_Icc`: two-sided bounds for the logarithm of the degree of
  the Bessel systems.
* `New.Data.card_mul_card_classes_mul_prod_le`, `New.Data.card_sq_mul_mass_mul_prod_le`: two
  products built from group orders, class number, masses, dimensions and degrees are at most
  `(1 + b⁻⁹)` times `New.Filling.mainSecondMoment`. `New.Data.card_mul_prod_frameMass_le` states
  both.

Notions from other files:
* `New.Data.spaceY`: for an index `j`, the hermitian space `Y_j` with its adelic frame, hence its
  lattice `𝖬_j`, chosen as in `New.Data.exists_space_isStd_of_le_and_gram_eq_of_lt`. Only `j = 0`
  occurs in this file.
* `New.Data.chosenGL`: The finite group 𝖦 = ∏ GL_r(𝔽_w), over the chosen places w above p₀ and p₁.
* `New.Data.targetParameter`: The entry i (from 0) of the target parameter at v: k/2 − 1 − i for
  i < k − 1, and Δ/2 − w_{i+2−k}(v) otherwise, where Δ/2 = `D.halfGap` and
  w_j(v) = `D.liftWeight j v`.
* `New.Filling.besselDegree`: The product over infinite places of the degrees of the Bessel systems.
* `New.Data.logLevelTarget`: a number `λ`, built from the mean of the `log (D.weight v)`, from
  `log (M rootDisc / 2π)` and from `log b`, with `λ ≤ log N ≤ λ + √(log b)`.
-/

noncomputable section

/-! ## Fit to Y₀, source forms in coordinates and the projection to target forms -/

namespace New.Data

open Matrix Shape Unitary Units

variable {P : Parameters} (D : Data P)

/-- The filling data of D fit the hermitian space Y₀ = `D.spaceY 0` in the sense of
`New.Filling.Fits`. -/
lemma filling_fits :
    D.filling.Fits (D.spaceY 0) D.paramW D.columnCount (D.gradingY 0)
      (scalarFin D.shape.κ (D.latticeScale 0))⁻¹ := by
  -- The finite frame of `Y₀` is `gradedLatticeBasis` times an integral `γ` that is `≡ 1` at the
  -- chosen places, by the choice of `D.spaceY`.
  obtain ⟨γ, hγ_red, (hγ : (D.spaceY 0).xFin.1 =
      gradedLatticeBasis D.shape.besselIndexEquiv D.ideleA D.piNIdele (D.latticeScale 0) *
        γ.1.1)⟩ :=
    D.exists_spaceY_xFin_eq 0 D.nat_le_of_hasLogBound
  -- `gradedLatticeBasis` scales only the string by `u = D.latticeScale 0`. So it is the lattice
  -- basis of the filling data scaled by `u` on the whole space and then by `u⁻¹` on `X₀`.
  have h_lat :
      gradedLatticeBasis D.shape.besselIndexEquiv D.ideleA D.piNIdele (D.latticeScale 0) =
        (Unitary.toUnits (D.latticeScale 0) •
            (toBesselH D.shape (D.N : 𝔸f D.E) (scalarFin D.shape.κ (D.latticeScale 0))⁻¹).1 *
          D.filling.latticeBasis).1 := by
    let u : 𝔸f D.E := (D.latticeScale 0).1
    -- `u⁻¹ = star u` multiplies only the `X₀` rows of the lattice basis.
    have h_prod :
        (toBesselH D.shape (D.N : 𝔸f D.E) (scalarFin D.shape.κ (D.latticeScale 0))⁻¹).1.1 *
            D.filling.latticeBasis.1 =
          fromBlocks 1 0 0 (fromBlocks
            (fromBlocks (star u • Filling.scaleAt (star D.piNIdele⁻¹.1) D.shape.k₀) 0
              (of fun (_ : Unit) (j : D.shape.κ) ↦
                if j = D.shape.k₀ then (D.piNIdele * star D.piNIdele)⁻¹.1 else 0) 1)
            0 0 1) := by
      have h_embed (a : Gf D.E D.shape.κ) : (toBesselH D.shape (D.N : 𝔸f D.E) a).1.1 =
          fromBlocks 1 0 0 (fromBlocks (fromBlocks a.1.1 0 0 1) 0 0 1) := rfl
      rw [h_embed, ← map_inv]
      simp [u, filling, besselLatticeBasis, fromBlocks_multiply, scalarFin,
        ← Unitary.star_eq_inv, smul_eq_diagonal_mul]
    have h_unit (c : 𝔸f D.E) : u * (star u * c) = c := by simp [u, ← mul_assoc]
    rw [Units.val_mul, Units.val_smul, smul_mul_assoc, h_prod]
    -- Compare the entries: equal indices give the scalars, by `h_unit`. Otherwise both are 0, as
    -- the string indices `a`, `ϱ`, `2 ϱ - b` for `a, b < ϱ` are different.
    simp [u, h_unit, ← ext_iff, besselIndexEquiv, gradedLatticeBasis, diagonal_apply, smul_def,
      fromBlocks_smul, Matrix.one_apply, Fin.ext_iff, Fin.val_rev]
    and_intros <;> grind
  rw [h_lat] at hγ
  exact
    { isDiscreteSeriesBessel := D.isDiscreteSeriesBessel_filling_besselSystem
      index_eq := rfl
      isIdempotentKernel := D.isCuspKernel_typeKernel_paramW.1
      exists_point_eq := ⟨γ, fun i w ↦ hγ_red ⟨i, w⟩, toUnits (D.latticeScale 0), ext hγ⟩
      central a := (Seesaw.commute_scalarFin a).inv_left }

/-- A finite adelic point of U(X₀) preserves the lattice of Y₀ if and only if it is integral and
its last row is that of 1 modulo π. In the coordinates of the filling data this is
`New.Filling.inclHFin_mem_latticeStabilizer_iff`. -/
lemma inclXFin_zero_mem_stdLevel_iff {a : Gf D.E (D.X 0)} :
    (D.gradingY 0).inclXFin a ∈ stdLevel D.E (D.Y 0) ↔
      a.val ∈ congruenceGL (Ô D.E ∙ D.piNIdele.val) Sum.inr :=
  -- Both sides say that `D.filling.inclHFin a` lies in `D.filling.latticeStabilizer`.
  (D.filling_fits.inclXFin_mem_stdLevel_iff a).trans D.filling.inclHFin_mem_latticeStabilizer_iff

/-- The finite adelic points of U(X₀) that lie in the principal level of Y₀ at the chosen places
form the level `New.Data.levelX` of X₀. In the coordinates of the filling data this is
`New.Data.levelX_zero_eq_comap`. -/
lemma comap_inclXFin_zero_chosenLevel :
    (D.chosenLevel (n := D.Y 0)).comap (D.gradingY 0).inclXFin = D.levelX 0 := by
  ext a
  rw [levelX_zero_eq_comap]
  -- `D.chosenLevel` is the standard principal level of the filling data.
  exact D.filling_fits.inclXFin_mem_stdPrincipalLevel_iff a

/-- The isomorphism that applies the central translation by `D.latticeScale 0` to a source form on
X₀ and takes its values at the class representatives, in the coordinates of the Bessel systems. -/
def sourceFormCoords :
    ↥D.SourceForm ≃ₗ[ℂ] EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord) :=
  LinearEquiv.ofBijective (D.centralRep (D.latticeScale 0))
    (D.centralRep.apply_bijective (D.latticeScale 0)) ≪≫ₗ D.filling_fits.sourceFormCoords

/-- For s in 𝖦, the linear map from forms of parameter ς and level M on Y₀ to the image of the good
idempotent e₀. It is the translation by s, followed by |𝖦| times the action of e₀. -/
abbrev goodProjTranslate (s : D.chosenGL) :
    ↥(D.principalForms (D.spaceY 0)) →ₗ[ℂ]
      LinearMap.range ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀) :=
  (Nat.card D.chosenGL : ℂ) •
    ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ D.principalRep (D.spaceY 0) s

end New.Data

/-!
## Bessel systems: number of coordinates, target parameter and degree

`New.Data.targetParameter v i` is numbered from 0, and `f` is the number of infinite places.
-/

section DegreeBounds

open Nat Finset Real

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- At each infinite place `v`, the Bessel system of `D` has at most `(k + a) ^ k` coordinates, `k`
the rank of `X₀`. Their number is the dimension of the representation of `U(X₀)` at `v`, which is
that of a symmetric power of degree at most `a = D.a` of a space of dimension `k`. -/
lemma card_besselSystem_le_add_pow (v : D.Φ) :
    Fintype.card (D.filling.besselSystem v).Index ≤ (D.k + D.a) ^ D.k := by
  -- The coordinates correspond to a basis of the Schur module of weight `D.columnCount v` (`A`,
  -- `A'` are inverse matrices); this weight has no columns of height `2, …, k - 1`, so the basis is
  -- in bijection `e` with the monomials of degree `D.columnCount v 1` in the variables `D.X 0`.
  obtain ⟨A, A', hAA', hA'A, -⟩ := (D.filling_fits.isDiscreteSeriesBessel
    v).exists_conj_rep_eq_schur
  have h_degree : D.columnCount v 1 ≤ D.a := by by_cases hv : v ∈ D.aPlaces <;>
                                                  simp [columnCount, hv]
  have one_lt_k : 1 < D.k := D.nat_le_of_hasLogBound
  have h_row (i : ℕ) (_ : 0 < i) (hi_lt : i < Fintype.card (D.X 0)) :
      D.columnCount v i = if i = 1 then D.columnCount v 1 else 0 := by
    rw [D.card_X₀] at hi_lt
    by_cases hi_one : i = 1 <;> simp [columnCount, hi_one, hi_lt.ne, hi_lt.not_gt]
  obtain ⟨(e : WeylIndexFamily (fun _ ↦ D.X 0) (fun _ ↦ D.columnCount v) ≃ Monomials (D.X 0)
    (D.columnCount v 1)), -⟩ :=
    exists_equiv_schur_one_row_eq_symPowMatrix (.refl (D.X 0)) (one_lt_k.trans_eq D.card_X₀.symm)
      h_row
  -- There are `choose (k + a' - 1) a'` monomials of degree `a' ≤ a` in `k` variables.
  calc Fintype.card (D.filling.besselSystem v).Index
    _ = #((univ : Finset (D.X 0)).finsuppAntidiag (D.columnCount v 1)) := by
      rw [A'.square_of_invertible A hA'A hAA', ← card_eq_of_equiv_fintype e.symm]
    _ = (D.k + D.columnCount v 1 - 1).choose (D.columnCount v 1) := by
      rw [card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, D.card_X₀]
    _ ≤ (D.k + D.columnCount v 1).choose D.k := by grw [sub_le, choose_symm_add]
    _ ≤ (D.k + D.a) ^ D.k := by grw [choose_le_pow, h_degree]

/-- At each infinite place `v`, the number of coordinates of the Bessel system of `D`, that is the
dimension of the representation of `U(X₀)` at `v`, is at most `b ^ (2 k)`, `k` the rank of `X₀`. -/
lemma card_besselSystem_le_pow (v : D.Φ) :
    (Fintype.card (D.filling.besselSystem v).Index : ℝ) ≤ D.b ^ (2 * D.k) := by
  calc (Fintype.card (D.filling.besselSystem v).Index : ℝ)
    _ ≤ (D.k + D.a : ℝ) ^ D.k := mod_cast D.card_besselSystem_le_add_pow v
    _ ≤ (D.b ^ 2) ^ D.k := pow_le_pow_left₀ (by positivity) D.le_of_hasLogBound _
    _ = D.b ^ (2 * D.k) := (pow_mul _ _ _).symm

/-- The tensor product of the Bessel systems of `D` over the `f` infinite places has at most
`b ^ (2 k f)` coordinates, `k` the rank of `X₀`. -/
lemma card_besselCoord_le_pow :
    (Fintype.card D.filling.BesselCoord : ℝ) ≤ D.b ^ (2 * D.k * D.f) := by
  rw [Fintype.card_pi, Nat.cast_prod]
  calc
    _ ≤ ∏ _v : D.Φ, D.b ^ (2 * D.k) := by
      gcongr with v
      exact D.card_besselSystem_le_pow v
    _ = D.b ^ (2 * D.k * D.f) := by rw [prod_const, Finset.card_univ, ← pow_mul]

/-- For admissible data `D`, let `d` be the number of coordinates of the tensor product of the
Bessel systems, `k` the rank of `X₀`, `f` the number of infinite places and `b = D.b` the weight at
the `b`-places. Then `d ((k - 1)!)^f ≤ (b^{5/4})^{k f}`, where `b^{5/4}` is written `(√√b)^5`. -/
lemma card_besselCoord_mul_factorial_le :
    (Fintype.card D.filling.BesselCoord * (D.k - 1)! ^ D.f : ℝ) ≤ ((√√D.b ^ 5) ^ D.k) ^ D.f := by
  -- Multiply `card_besselSystem_le_add_pow` over the `f` places, with `(k - 1)! ≤ k ^ k` and
  -- `(k + a) * k ≤ √√b ^ 5`.
  have h_coords : Fintype.card D.filling.BesselCoord ≤ ((D.k + D.a) ^ D.k) ^ D.f := by
    simpa [Fintype.card_pi] using prod_le_pow_card univ _ _ fun v _ ↦
      D.card_besselSystem_le_add_pow v
  have h_factorial : (D.k - 1)! ≤ D.k ^ D.k := by grw [sub_le, factorial_le_pow]
  have h_size : (D.k + D.a : ℝ) * D.k ≤ √√D.b ^ 5 := D.le_of_hasLogBound
  calc
    _ ≤ ((D.k + D.a : ℝ) ^ D.k) ^ D.f * ((D.k : ℝ) ^ D.k) ^ D.f := by
      exact_mod_cast Nat.mul_le_mul h_coords (Nat.pow_le_pow_left h_factorial D.f)
    _ = (((D.k + D.a : ℝ) * D.k) ^ D.k) ^ D.f := by simp [mul_pow]
    _ ≤ ((√√D.b ^ 5) ^ D.k) ^ D.f := by gcongr

/-- For `i < l` and an infinite place `v`, the difference
`D.targetParameter v i - D.targetParameter v l` of entries of the target parameter lies between `1`
and the lift weight `D.liftWeight (l + 2 - D.k) v`. Here `k = D.k` is the rank of the source, and
`l + 2 - D.k` is truncated subtraction of natural numbers. -/
lemma targetParameter_sub_mem_Icc (v : D.Φ) {i l : ℕ} (hil : i < l) :
    (D.targetParameter v i - D.targetParameter v l : ℝ) ∈ Set.Icc 1
      ↑(D.liftWeight (l + 2 - D.k) v) := by
  -- `1 ≤`: the integers `D.targetParameter v i` strictly decrease. `≤ w`: unfold `targetParameter`;
  -- the entries numbered below `k - 1` are small, the others are `D.halfGap - w`.
  have h_anti : D.targetParameter v l < D.targetParameter v i := D.targetParameter_strictAnti v hil
  rw [Set.mem_Icc]
  norm_cast
  grind [targetParameter_eq]

/-- The degree `D.filling.besselDegree` of the Bessel systems of `D` is the exponential of the sum,
over the infinite places `v` and over `k - 1 ≤ l < r`, of `∑_{i<l} log (ς_i - ς_l) - log l!`. Here
`ς = D.targetParameter v` is the sequence of `r = D.r` entries from which the Harish-Chandra
parameters at `v` are read off, and `k = D.k`. -/
lemma filling_besselDegree_eq_exp_sum :
    D.filling.besselDegree = exp (∑ v : D.Φ, ∑ l ∈ Ico (D.k - 1) D.r,
      (∑ i ∈ range l, log (D.targetParameter v i - D.targetParameter v l) - Real.log l !)) := by
  push_cast [Filling.besselDegree, (D.filling_fits.isDiscreteSeriesBessel _).deg_eq, ↓card_rowIndex,
    exp_sum,
    exp_sub, weylDimensionPoly, ↓paramW_lt_iff, paramW]
  congr! with v
  -- Index the pairs by their numbers under `basisNumber`.
  suffices h_ranges : ∏ l ∈ range D.r, (∏ i ∈ range (min D.r l),
        (2 * (D.targetParameter v i : ℝ) - 2 * D.targetParameter v l) / 2) / l ! =
      ∏ l ∈ Ico (D.k - 1) D.r,
        (∏ i ∈ range l, exp (log (D.targetParameter v i - D.targetParameter v l : ℝ))) /
          exp (log (l ! : ℝ)) by
    simpa [prod_comm, prod_filter, reindex_equiv D.basisNumber.symm, prod_fin_eq_prod_range,
      ← mem_range, ← prod_div_distrib] using h_ranges
  apply prod_congr_of_eq_on_inter
  · -- `l < k - 1`: the differences are `l - i`, with product `l!`.
    intro l hl hl'
    field_simp
    norm_cast
    have h_diff (i : ℕ) (hi : i ∈ range l) :
        D.targetParameter v i - D.targetParameter v l = (l - 1 - i : ℕ) + 1 := by
          grind [targetParameter_eq]
    simp [min_eq_right (mem_range.1 hl).le, prod_congr rfl h_diff,
      prod_range_reflect (fun i : ℕ ↦ (i : ℤ) + 1), ← prod_range_add_one_eq_factorial]
  · exact fun l hl hl' ↦ absurd (mem_range.2 (mem_Ico.1 hl).2) hl' -- the left range is larger
  · -- `k - 1 ≤ l < r`: the numbers under `log` are positive by `targetParameter_sub_mem_Icc`.
    intro l hl _
    rw [min_eq_right (mem_range.1 hl).le, exp_log (mod_cast l.factorial_pos)]
    refine congrArg (· / (l ! : ℝ)) (prod_congr rfl fun i hi ↦ ?_)
    rw [exp_log (one_pos.trans_le (D.targetParameter_sub_mem_Icc v (mem_range.1 hi)).1)]
    ring

/-- The logarithm of the degree of the Bessel systems of `D`, plus `f` times the sum of `log l!`
over `k − 1 ≤ l < r`, lies between `∑_v m (k − 1) log W_v` and `∑_v m r (log W_v + 1/x)`. Here `v`
runs over the `f` infinite places, `k` is the rank of `X₀`, `r` is the number of entries of the
target parameter, `m = r - k + 1`, `x` is the parameter `D.x` of the data and `W_v` is
`D.weight v`. -/
lemma log_filling_besselDegree_mem_Icc :
    Real.log D.filling.besselDegree + D.f * ∑ l ∈ Ico (D.k - 1) D.r, Real.log l ! ∈ Set.Icc
      (∑ v : D.Φ, D.m * ((D.k - 1) * Real.log (D.weight v)))
      (∑ v : D.Φ, D.m * (D.r * (Real.log (D.weight v) + D.x⁻¹))) := by
  -- After inserting the formula for the degree the factorials cancel; it remains to bound, for each
  -- `l`, the sum of `log (ς_i - ς_l)` over `i < l`.
  have deg_eq : D.filling.besselDegree = exp (∑ v, ∑ l ∈ Ico (D.k - 1) D.r,
      (∑ i ∈ range l, log (D.targetParameter v i - D.targetParameter v l) - Real.log l !)) :=
    D.filling_besselDegree_eq_exp_sum
  have h_low (v : D.Φ) (l : ℕ) (hl : l ∈ Ico (D.k - 1) D.r) : (D.k - 1) * Real.log (D.weight v) ≤
      ∑ i ∈ range l, log (D.targetParameter v i - D.targetParameter v l) := by
    -- Keep only the terms `i < k - 1`; each of these differences is at least `weight v`.
    have h_diff (i : ℕ) (hi : i ∈ range (D.k - 1)) :
        (D.weight v : ℝ) ≤ D.targetParameter v i - D.targetParameter v l :=
      (D.weight_le_liftWeight_sub 0 v).trans (by norm_cast; grind [targetParameter_eq])
    calc
      _ ≤ ∑ i ∈ range (D.k - 1), log (D.targetParameter v i - D.targetParameter v l) := by
        simpa using sum_le_sum fun i hi ↦ log_le_log (HasLogBound.pos D) (h_diff i hi)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (mem_Ico.1 hl).1) fun i hi _ ↦
        log_nonneg (D.targetParameter_sub_mem_Icc v (mem_range.1 hi)).1
  have h_up (v : D.Φ) (l : ℕ) (hl : l ∈ Ico (D.k - 1) D.r) :
      ∑ i ∈ range l, log (D.targetParameter v i - D.targetParameter v l) ≤
        D.r * (Real.log (D.weight v) + D.x⁻¹) := by
    -- Each of the `l < r` differences is at most `liftWeight (l + 2 - k) v` by
    -- `targetParameter_sub_mem_Icc`.
    calc
      _ ≤ ∑ i ∈ range l, Real.log (D.liftWeight (l + 2 - D.k) v) := sum_le_sum fun i hi ↦ by
        obtain ⟨h_one_le, h_le_w⟩ := D.targetParameter_sub_mem_Icc v (mem_range.1 hi)
        exact log_le_log (one_pos.trans_le h_one_le) h_le_w
      _ = l * Real.log (D.liftWeight (l + 2 - D.k) v) := by simp
      _ ≤ D.r * (Real.log (D.weight v) + D.x⁻¹) := by
        grw [(mem_Ico.1 hl).2, D.log_liftWeight_le (by grind)]
  -- Sum both bounds over `v` and over the `m` values of `l`.
  have h_card : D.r - (D.k - 1) = D.m := by grind
  constructor
  · simpa [deg_eq, h_card] using sum_le_sum (s := univ) fun (v : D.Φ) _ ↦ sum_le_sum (h_low v)
  · simpa [deg_eq, h_card] using sum_le_sum (s := univ) fun (v : D.Φ) _ ↦ sum_le_sum (h_up v)

end New.Data

end DegreeBounds

/-!
## Number of classes, mean values and the standing hypotheses

The ratio of the main second moment to the second moment of the Bessel group is computed exactly
(`New.Data.mainSecondMoment_div_identitySecondMoment_eq`). The sizes of the degree, of the ratio of
the masses and of `N` then give the range of this ratio
(`New.Data.mainSecondMoment_div_identitySecondMoment_mem_Icc`).
-/

namespace New.Data

open Finset Real Filling Subgroup MulAction Fintype Shape NeZero NumberField

variable {P : Parameters} (D : Data P)

/-- The finite points of `U(X₀)` that `New.Filling.inclHFin` sends into the integral group
`New.Filling.latticeStabilizer` have index `(N^k - 1)^f` in the group `New.stdLevel` of integral
points, `N` being the prime level, `k` the rank of `X₀` and `f` the number of infinite places. -/
lemma relIndex_latticeStabilizer :
    (D.filling.latticeStabilizer.comap D.filling.inclHFin).relIndex (stdLevel D.E D.shape.κ) =
      (D.N ^ D.k - 1 : ℝ) ^ D.f := by
  -- An integral x lies in this preimage iff its row `k₀` is the unit vector modulo every place
  -- of `D.piNPlaces`; each such stabiliser has index N ^ k - 1, and there are f places.
  -- `H w` fixes the unit vector under the inverse transpose: row `k₀` is the unit vector.
  let H (w : D.piNPlaces) : Subgroup (GL (D.X 0) (ResField w.1)) :=
    (stabilizer _ (Pi.single D.shape.k₀ 1 : D.X 0 → ResField w.1)).comap invTransposeGL.toMonoidHom
  have h_level :
      D.filling.latticeStabilizer.comap D.filling.inclHFin = levelOf Subtype.val (pi ⊤ H) := by
    ext x
    rw [Subgroup.mem_comap, mem_levelOf, D.filling.inclHFin_mem_latticeStabilizer_iff]
    -- Both sides say that `x` is integral, with a condition on its row `k₀`.
    change (x.1 ∈ intGL D.shape.κ (Ô D.E) ∧ ∀ (_ : Unit) (j : D.shape.κ),
      (x.1.1 - 1) D.shape.k₀ j ∈ Ô D.E ∙ D.piNIdele.val) ↔ _
    refine exists_prop.symm.trans (exists_congr fun hx : x.1 ∈ intGL D.shape.κ (Ô D.E) ↦ ?_)
    -- π divides an integral adele iff it reduces to zero at every place of `D.piNPlaces`, and `H w`
    -- says that the entries `r j` of row `k₀` of `x - 1` reduce to zero at `w`.
    let r (j : D.shape.κ) : Ô D.E :=
      ⟨x.1.1 D.shape.k₀ j, hx.isIntMatrix D.shape.k₀ j⟩ - if j = D.shape.k₀ then 1 else 0
    have h_mem (j : D.shape.κ) : (x.1.1 - 1) D.shape.k₀ j ∈ Ô D.E ∙ D.piNIdele.val ↔
        algebraMap (RingOfIntegers D.E) (Ô D.E) D.piN ∣ r j := by
      by_cases hj : j = D.shape.k₀ <;>
        simp [hj, Ne.symm, r, Submodule.mem_span_singleton, dvd_def, Subtype.ext_iff,
          Subring.smul_def, piNIdele, mul_comm, eq_comm]
    have h_fix (w : D.piNPlaces) : stdLevel.reduceFamily Subtype.val ⟨x, hx⟩ w ∈ H w ↔
        ∀ j : D.shape.κ, reduceAt w.1 (r j) = 0 := by
      -- The inverse transpose fixes the unit vector iff row `k₀` of the reduction is that vector.
      have h_mem_H (M : GL (D.X 0) (ResField w.1)) : M ∈ H w ↔
          (transposeGL M)⁻¹ ∈ stabilizer _ (Pi.single D.shape.k₀ 1 : D.X 0 → ResField w.1) := .rfl
      rw [h_mem_H]
      have h_entry (j : D.shape.κ) : (stdLevel.reduceFamily Subtype.val ⟨x, hx⟩ w).1 D.shape.k₀ j =
          reduceAt w.1 ⟨x.1.1 D.shape.k₀ j, hx.isIntMatrix D.shape.k₀ j⟩ := rfl
      simp [r, h_entry, funext_iff, Units.smul_def, -reduceAt_eq_zero, sub_eq_zero]
    simp only [Subgroup.mem_pi, h_mem, dvd_iff_reduceAt_eq_zero D.intValuation_piN, h_fix,
      forall_const, ← mem_piNPlaces]
    exact ⟨fun h w _ j ↦ h j w.1 w.2, fun h j w hw ↦ h ⟨w, hw⟩ trivial j⟩
  -- The index of a preimage under reduction is the product of the indices of the stabilisers.
  rw [h_level, relIndex_levelOf (h := ⟨by simp, by simp [D.isSplitLevel_piNPlaces.star_notMem]⟩)]
  simp [Seesaw.index_pi_univ, H, index_comap, index_stabilizer_GL_vector, card_ResField,
    D.isSplitLevel_piNPlaces.q_eq, ↓card_X₀, Fin.pos', card_piNPlaces]

/-- The number of classes of level `New.Data.levelX 0` on `U(X₀)` is `|H̄| (N^k - 1)^f` times
the mass `New.mass` in rank `k`, where `H̄` is the image (`New.Filling.reducedImage`) under
reduction of the integral points of `H = besselH`, the copy of `U(X₀)` in the unitary group, `N` is
the prime level and `f` is the number of infinite places. -/
lemma card_classes_eq_card_mul_pow_mul_mass :
    (Fintype.card D.filling.Classes : ℝ) =
      Nat.card (D.filling.reducedImage besselH) * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k := by
  -- The classes have trivial automorphism groups, so their number is the index of `D.levelX 0`
  -- in `stdLevel` times the mass; the index splits along
  -- `D.levelX 0 ≤ (preimage of latticeStabilizer) ≤ stdLevel`.
  have h_card : (card D.filling.Classes : ℝ) =
      (D.levelX 0).relIndex (stdLevel D.E D.shape.κ) * mass D.E D.k := by
    erw [card_eq_nat_card, card_classes_eq_classSum D.classAut_levelX_zero_eq_bot,
      classSum_one_of_le IsLevel.le, classSum_stdRatPoints_eq_mass, card_X₀]
  -- `D.levelX 0` is the preimage of the principal congruence subgroup.
  have relIndex_levelX_eq_card_image :
      (D.levelX 0).relIndex (D.filling.latticeStabilizer.comap D.filling.inclHFin) =
        Nat.card (D.filling.reducedImage besselH) := by
    rw [levelX_zero_eq_comap]
    exact D.filling.relIndex_comap_principalLevel
  rw [h_card, ← relIndex_mul_relIndex _ _ _
    (D.levelX_zero_eq_comap.trans_le (comap_mono (map_subtype_le _)))
    fun x hx ↦ (D.filling.inclHFin_mem_latticeStabilizer_iff.1 hx).1, relIndex_levelX_eq_card_image]
  simp [D.relIndex_latticeStabilizer]

/-- With `fr_v` the frame mass, and `d_v`, `deg_v` the dimension and the degree of the Bessel system
at `v`, the product of the `fr_v d_v ^ 2 / deg_v` is `(∏ fr_v) d ^ 2 / deg`, where `d` and `deg` are
the dimension and the degree of the tensor product of the Bessel systems. -/
lemma prod_frameMass_mul_div_eq :
    ∏ v : D.Φ, D.frameMass v * Fintype.card (D.filling.besselSystem v).Index ^ 2 /
        (D.filling.besselSystem v).deg =
      (∏ v : D.Φ, D.frameMass v) * Fintype.card D.filling.BesselCoord ^ 2 /
        D.filling.besselDegree := by
  rw [prod_div_distrib, prod_mul_distrib, prod_pow, Fintype.card_pi, Nat.cast_prod, besselDegree]

/-- At an infinite place `v`, let `fr_v` be the frame mass, `sph_k` the mass of the unit sphere in
the rank `k` of `X₀`, `d_v` and `deg_v` the number of coordinates and the degree of the Bessel
system, and `c_v = fr_v N ^ k d_v ^ 2 / (sph_k deg_v)`, with `N` the prime level. The product of
the `sph_k c_v` over the `f` infinite places is `N ^ (k f) (∏ fr_v) d ^ 2 / deg`, where
`d = ∏ d_v` and `deg = ∏ deg_v`: the masses `sph_k` cancel. -/
lemma prod_unitSphereMass_mul_div_eq :
    ∏ v : D.Φ, D.unitSphereMass D.k v * (D.frameMass v * D.N ^ D.k *
        Fintype.card (D.filling.besselSystem v).Index ^ 2 /
          (D.unitSphereMass D.k v * (D.filling.besselSystem v).deg)) =
      (D.N ^ D.k) ^ D.f * ((∏ v : D.Φ, D.frameMass v) * Fintype.card D.filling.BesselCoord ^ 2 /
        D.filling.besselDegree) := by
  have h_const : ((D.N : ℝ) ^ D.k) ^ D.f = ∏ _v : D.Φ, (D.N : ℝ) ^ D.k := by simp
  rw [← D.prod_frameMass_mul_div_eq, h_const, ← prod_mul_distrib]
  congr! 1 with v
  field_simp [(D.unitSphereMass_pos D.k v).ne']

/-- The main second moment of the filling data is
`(|H̄| (N ^ k - 1) ^ f mass_k d) ^ 2 / (deg mass_r)`, where `H̄` is the reduced image of `besselH`,
`mass_l` is `New.mass` in rank `l`, and `d`, `deg` are the dimension and the degree of the tensor
product of the Bessel systems. -/
lemma filling_mainSecondMoment_eq :
    D.filling.mainSecondMoment =
      (Nat.card (D.filling.reducedImage besselH) * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k *
        Fintype.card D.filling.BesselCoord) ^ 2 / (D.filling.besselDegree * mass D.E D.r) := by
  rw [mainSecondMoment, sourceDim, Nat.cast_mul, card_classes_eq_card_mul_pow_mul_mass, Shape.r,
    D.card_rowIndex]

/-- Since the prime level `N` is at least `2`, the number `N ^ k - 1` is positive. -/
lemma pow_sub_one_pos : (0 : ℝ) < D.N ^ D.k - 1 :=
  sub_pos.mpr (one_lt_pow₀ (mod_cast D.N_prime.one_lt) D.k_pos.ne')

/-- For the filling data of admissible data `D`, let `H̄` be the reduced image of `besselH`, `d_v`
and `deg_v` the dimension and the degree of the Bessel system at `v`, `fr_v` the frame mass, `sph_k`
the mass of the sphere in rank `k`, `mass_l` the mass `New.mass` in rank `l` and
`c_v = fr_v N ^ k d_v ^ 2 / (sph_k deg_v)`. Then `|H̄| ^ 2 mass_k ∏ sph_k c_v` is at most
`(1 + b⁻⁹)` times the main second moment `(n_X ∏ d_v) ^ 2 / (mass_r ∏ deg_v)`. Here `n_X` is the
number of classes, `k`, `r` are the ranks of `X₀`, `Y₀`, and `b = D.b` is the weight at the
`b`-places. -/
theorem card_sq_mul_mass_mul_prod_le :
    Nat.card (D.filling.reducedImage besselH) ^ 2 * mass D.E D.k *
        ∏ v : D.Φ, D.unitSphereMass D.k v * (D.frameMass v * D.N ^ D.k *
          Fintype.card (D.filling.besselSystem v).Index ^ 2 /
            (D.unitSphereMass D.k v * (D.filling.besselSystem v).deg)) ≤
      (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment := by
  -- The left side is the left side of `prod_frameMass_mul_le` times the number `multiplier`.
  let multiplier : ℝ := D.filling.mainSecondMoment / ((D.N ^ D.k) ^ D.f * mass D.E D.k)
  have N_pos : (0 : ℝ) < D.N := mod_cast D.N_prime.pos
  have deg_pos : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have mass_k_pos : 0 < mass D.E D.k := mass_pos D.E D.k
  have mass_r_pos : 0 < mass D.E D.r := mass_pos D.E D.r
  have pred_pos : (0 : ℝ) < D.N ^ D.k - 1 := D.pow_sub_one_pos
  have multiplier_nonneg : 0 ≤ multiplier := by
    simp only [multiplier, filling_mainSecondMoment_eq]
    positivity
  rw [D.prod_unitSphereMass_mul_div_eq]
  calc
    _ = (∏ v : D.Φ, D.frameMass v) * mass D.E D.r * (D.N ^ D.k / (D.N ^ D.k - 1)) ^ (2 * D.f) *
        multiplier := by
      simp only [multiplier, filling_mainSecondMoment_eq, div_pow, mul_comm 2 D.f, pow_mul]
      field_simp
    _ ≤ (1 + D.b⁻¹ ^ 9) * ((D.N ^ D.k) ^ D.f * mass D.E D.k) * multiplier :=
      mul_le_mul_of_nonneg_right D.prod_frameMass_mul_le multiplier_nonneg
    _ = (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment := by
      simp only [multiplier]
      field_simp

/-- For the filling data of admissible data `D`, let `H̄` be the reduced image of `besselH`, `n_X`
the number of classes, `d_v` and `deg_v` the dimension and the degree of the Bessel system at `v`
and `fr_v` the frame mass. Then `|H̄| n_X ∏ fr_v d_v ^ 2 / deg_v` is at most `(1 + b⁻⁹)` times the
main second moment `(n_X ∏ d_v) ^ 2 / (mass_r ∏ deg_v)`. Here `mass_r` is the mass `New.mass` in the
rank `r` of `Y₀`, and `b = D.b` is the weight at the `b`-places. -/
theorem card_mul_card_classes_mul_prod_le :
    Nat.card (D.filling.reducedImage besselH) * Fintype.card D.filling.Classes *
        ∏ v : D.Φ, D.frameMass v * Fintype.card (D.filling.besselSystem v).Index ^ 2 /
          (D.filling.besselSystem v).deg ≤
      (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment := by
  -- With `n_X = |H̄| (N ^ k - 1) ^ f mass_k` the left side is at most the left side of
  -- `card_sq_mul_mass_mul_prod_le`, which has `N ^ k` in place of `N ^ k - 1`.
  let H : ℝ := Nat.card (D.filling.reducedImage besselH)
  let Q : ℝ := (∏ v : D.Φ, D.frameMass v) * Fintype.card D.filling.BesselCoord ^ 2 /
    D.filling.besselDegree
  have frame_pos : 0 < ∏ v : D.Φ, D.frameMass v := prod_pos fun v _ ↦ D.frameMass_pos v
  have deg_pos : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have mass_k_pos : 0 < mass D.E D.k := mass_pos D.E D.k
  have pred_pos : (0 : ℝ) < D.N ^ D.k - 1 := D.pow_sub_one_pos
  rw [D.prod_frameMass_mul_div_eq, card_classes_eq_card_mul_pow_mul_mass]
  calc
    _ = H ^ 2 * mass D.E D.k * ((D.N ^ D.k - 1) ^ D.f * Q) := by ring
    _ ≤ H ^ 2 * mass D.E D.k * ((D.N ^ D.k) ^ D.f * Q) := by
      gcongr
      linarith
    _ ≤ (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment := by
      rw [← D.prod_unitSphereMass_mul_div_eq]
      exact D.card_sq_mul_mass_mul_prod_le

/-- **Mean values.** For the filling data of admissible data `D`, let `H̄` be the reduced image of
`besselH`, `n_X` the number of classes, `d_v` and `deg_v` the dimension and the degree of the Bessel
system at `v`, `fr_v` the frame mass, `sph_k` the mass of the unit sphere in rank `k`, `mass_l` the
mass `New.mass` in rank `l` and `c_v = fr_v N ^ k d_v ^ 2 / (sph_k deg_v)`. The numbers
`|H̄| n_X ∏ fr_v d_v ^ 2 / deg_v` and `|H̄| ^ 2 mass_k ∏ sph_k c_v`, which bound mean values, are at
most `(1 + b⁻⁹)` times the main second moment `(n_X ∏ d_v) ^ 2 / (mass_r ∏ deg_v)`. Here `N` is the
prime level, `k`, `r` are the ranks of `X₀`, `Y₀`, and `b = D.b` is the weight at the `b`-places. -/
theorem card_mul_prod_frameMass_le :
    Nat.card (D.filling.reducedImage besselH) * Fintype.card D.filling.Classes *
        ∏ v : D.Φ, D.frameMass v * Fintype.card (D.filling.besselSystem v).Index ^ 2 /
          (D.filling.besselSystem v).deg ≤
      (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment ∧
    Nat.card (D.filling.reducedImage besselH) ^ 2 * mass D.E D.k *
        ∏ v : D.Φ, D.unitSphereMass D.k v * (D.frameMass v * D.N ^ D.k *
          Fintype.card (D.filling.besselSystem v).Index ^ 2 /
            (D.unitSphereMass D.k v * (D.filling.besselSystem v).deg)) ≤
      (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment :=
  ⟨D.card_mul_card_classes_mul_prod_le, D.card_sq_mul_mass_mul_prod_le⟩

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- For the filling data of admissible data `D`, the scaled Siegel constant `|S̄| |Ū| n_X c_S` is at
most `(1 + b⁻⁹)` times the main second moment `(n_X d)² / (deg mass_r)` times
`deg c^f / vol^n (cov Λ / d)²`. Here `S̄` is the reduced image of the Bessel subgroup `besselS`,
`|Ū| = unipotentOrder`, `n_X` is the number of classes, `c_S = siegelConst`, `b = D.b` is the weight
at the `b`-places, `d` and `deg` are the number of coordinates and the degree of the tensor product
of the Bessel systems, and `mass_r` is the mass in the rank `r` of `Y₀`. Further
`c = openCellConst`, `f` is the number of infinite places, `vol` the volume of the integral finite
adeles, `n` the number of frame vectors, `cov = unipotentCovolume` and `Λ = frameScaleProd`. -/
lemma scaledSiegelConst_le : D.filling.scaledSiegelConst ≤
    (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment * D.filling.besselDegree * D.shape.openCellConst ^
      D.f /
      volÔ D.E ^ D.shape.n * (D.filling.unipotentCovolume * D.filling.frameScaleProd /
        Fintype.card D.filling.BesselCoord) ^ 2 := by
  -- The scaled Siegel constant is the left side of `card_mul_card_classes_mul_prod_le` times
  -- `scale`.
  let scale : ℝ := D.filling.besselDegree * D.shape.openCellConst ^ D.f / volÔ D.E ^ D.shape.n *
    (D.filling.unipotentCovolume * D.filling.frameScaleProd / Fintype.card D.filling.BesselCoord) ^
      2
  have deg_pos : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have cell_pos : 0 < D.shape.openCellConst := D.shape.openCellConst_pos
  have vol_pos : (0 : ℝ) < volÔ D.E := by
    rw [volÔ_eq]
    positivity [rootDiscr_pos D.E]
  have N_pos : (0 : ℝ) < D.N := mod_cast D.N_prime.pos
  have h_rank : ∑ a ∈ range D.ϱ, (a + (D.k + 1) + a) = D.ϱ * (D.ϱ + D.k) := by
    induction D.ϱ with
    | zero => simp
    | succ n ih => grind [sum_range_succ]
  have h_covolume : D.filling.unipotentCovolume * D.filling.frameScaleProd =
      D.filling.unipotentOrder / (D.N ^ D.k) ^ D.f / volÔ D.E ^ (D.ϱ * (D.ϱ + D.k)) *
        √√|NumberField.discr D.E| ^ D.ϱ := by
    have h_order : ((D.filling.M : ℝ) ^ (2 * (D.ϱ * (D.ϱ + D.k)) + D.ϱ)) ^ D.f =
        D.filling.unipotentOrder := by
      rw [← pow_mul, unipotentOrder, Shape.k, card_X₀, Nat.cast_pow]
      ring_nf
    -- The factor `frameScaleProd` cancels from the definition of the covolume.
    rw [Filling.unipotentCovolume, div_mul_cancel₀ _ D.filling.frameScaleProd_pos.ne', Shape.k,
      card_X₀, h_rank, div_pow]
    erw [h_order]
    rfl
  have h_siegel : D.filling.siegelConst = (∏ v : D.Φ, D.frameMass v) *
      (D.shape.openCellConst ^ D.f * (√√|NumberField.discr D.E| ^ D.ϱ) ^ 2) /
        (((D.N ^ D.k) ^ D.f) ^ 2 * volÔ D.E ^ (D.ϱ + 1 + 2 * (D.ϱ * (D.ϱ + D.k)))) := by
    rw [D.prod_frameMass_mul_openCellConst_eq, mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
  calc
    _ = Nat.card (D.filling.reducedImage besselH) * Fintype.card D.filling.Classes *
        (∏ v : D.Φ, D.frameMass v * Fintype.card (D.filling.besselSystem v).Index ^ 2 /
          (D.filling.besselSystem v).deg) * scale := by
      -- Insert the constants; the powers of N, of the volume and of the discriminant cancel.
      rw [prod_frameMass_mul_div_eq, scaledSiegelConst, card_reducedImage_besselS, h_siegel]
      simp only [scale, h_covolume, Shape.n]
      push_cast
      field_simp
      ring
    _ ≤ (1 + D.b⁻¹ ^ 9) * D.filling.mainSecondMoment * scale :=
      mul_le_mul_of_nonneg_right D.card_mul_card_classes_mul_prod_le (by positivity)
    _ = _ := by ring

/-- Reduction at the chosen places maps the integral group `New.Filling.latticeStabilizer` of the
filling data onto the finite group `New.Filling.ResidueGL`. -/
lemma filling_reduction_surjective : Function.Surjective D.filling.reduction := by
  intro x
  -- A preimage is the lift of the residues of `x`, written in the lattice basis of the filling.
  let lift : stdLevel D.E D.shape.BesselIndex := liftResidue (w := D.chosenPlace) (Sigma.uncurry x)
  obtain ⟨h_mem, h_reduction⟩ := (D.filling_fits.reduction_finiteEquiv_iff lift.1 x).mpr
    ⟨lift.2, reduceFamily_liftResidue (w := D.chosenPlace) (Sigma.uncurry x)⟩
  exact ⟨⟨D.filling_fits.finiteEquiv lift.1, h_mem⟩, h_reduction⟩

/-- The main second moment of the filling data, divided by their identity second moment, is
`d (N ^ k - 1) ^ f mass_k / (deg mass_r |Ū|)`. Here `d` and `deg` are the number of coordinates and
the degree of the tensor product of the Bessel systems, `mass_l` is the mass in rank `l`, and `|Ū|`
is the order `unipotentOrder` of the reduced unipotent group; `N` is the prime level, `k` and `r`
are the ranks of `X₀` and `Y₀`, and `f` is the number of infinite places. -/
lemma mainSecondMoment_div_identitySecondMoment_eq :
    D.filling.mainSecondMoment / D.filling.identitySecondMoment =
      Fintype.card D.filling.BesselCoord * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k /
        (D.filling.besselDegree * mass D.E D.r * D.filling.unipotentOrder) := by
  have h_rank : D.shape.r = D.r := D.card_rowIndex
  have card_image_ne_zero : (Nat.card (D.filling.reducedImage besselH) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h_dim : (D.filling.sourceDim : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2.ne'
  calc
    _ = D.filling.sourceDim / (Nat.card (D.filling.reducedImage besselS) *
        (D.filling.besselDegree * mass D.E D.r)) := by
      rw [mainSecondMoment, identitySecondMoment, h_rank]
      field_simp
    _ = _ := by
      rw [sourceDim, card_reducedImage_besselS, Nat.cast_mul, Nat.cast_mul,
        card_classes_eq_card_mul_pow_mul_mass]
      field_simp

/-- Up to a factor `b ^ (± k f / 4)`, the ratio of the main second moment to the identity second
moment is `(M b ^ (-15 / 2)) ^ (k f) d ((k - 1)!) ^ f`. Here `b` is the weight at the `b`-places of
the admissible data `D`, `M = p₀ p₁` is the principal level, `d` is the number of coordinates of the
tensor product of the Bessel systems, `k` is the rank of `X₀` and `f` is the number of infinite
places. The statement is for the logarithms, with `D.logB = log b`. -/
lemma abs_log_mainSecondMoment_div_identitySecondMoment_sub_le :
    |log (D.filling.mainSecondMoment / D.filling.identitySecondMoment) -
        (D.f * D.k * (log D.M - 15 / 2 * D.logB) +
          log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f))| ≤
      D.f * D.k * D.logB / 4 := by
  -- Insert the sizes of the degree, of the ratio of the masses and of `N` into the formula for the
  -- ratio. All factorials cancel except `(k - 1)!`.
  have k_le_r : D.k ≤ D.r := D.k_le_r
  have k_pos : 0 < D.k := D.k_pos
  have two_le_N : 2 ≤ D.N := D.N_prime.two_le
  have pred_pos : (0 : ℝ) < D.N ^ D.k - 1 := D.pow_sub_one_pos
  have M_pos : 0 < D.M := pos D.M
  have deg_pos : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have rd_pos : 0 < rootDiscr D.E := rootDiscr_pos D.E
  have dim_pos : 0 < Fintype.card D.filling.BesselCoord := card_pos
  have mass_k_pos : 0 < mass D.E D.k := mass_pos D.E D.k
  have mass_r_pos : 0 < mass D.E D.r := mass_pos D.E D.r
  have h_order : (D.filling.unipotentOrder : ℝ) =
      D.M ^ (D.f * (D.ϱ * (2 * D.k + 2 * D.ϱ + 1))) := by
    rw [unipotentOrder, Shape.k, card_X₀, Nat.cast_pow]
    rfl
  -- The range of `N`, and `N ^ k - 1` against `N ^ k`.
  have log_N : (D.f * D.k) • log D.N ∈
      Set.Icc ((D.f * D.k) • D.logLevelTarget) ((D.f * D.k) • (D.logLevelTarget + √D.logB)) :=
    (nsmul_right_mono _).mapsTo_Icc D.log_N_mem_Icc_logLevelTarget
  have log_pred_le : D.f • log (D.N ^ D.k - 1) ≤ D.f • log (D.N ^ D.k) :=
    nsmul_le_nsmul_right (log_le_log pred_pos (sub_one_lt _).le) _
  have log_ratio : D.f • log (D.N ^ D.k / (D.N ^ D.k - 1)) ≤ D.f • (2 / D.N : ℝ) :=
    nsmul_le_nsmul_right D.log_pow_div_pow_sub_one_le _
  have mul_mean_log_weight_eq :
      D.k * D.m * (D.f * ((∑ v : D.Φ, log (D.weight v)) / D.f)) =
      D.k * D.m * ∑ v : D.Φ, log (D.weight v) := by rw [mul_div_cancel₀ _ (ne _)]
  -- The degree and the ratio of the masses, with their factorials.
  have log_deg : log D.filling.besselDegree + D.f * ∑ l ∈ Ico (D.k - 1) D.r, log l.factorial ∈
      Set.Icc (∑ v : D.Φ, D.m * ((D.k - 1) * log (D.weight v)))
        (∑ v : D.Φ, D.m * (D.r * (log (D.weight v) + D.x⁻¹))) :=
    D.log_filling_besselDegree_mem_Icc
  have mass_ratio : |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| ≤
        log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := D.abs_sum_log_mass_ratio_sub_le
  have first_factorial : D.f * ∑ i ∈ Ico (D.k - 1) D.k, log i.factorial =
      D.f * ∑ i ∈ {D.k - 1}, log i.factorial := by rw [D.k.Ico_pred_singleton k_pos]
  -- The remaining terms are small against `f k log b`.
  have rest_small :
      |D.f * (D.m - 1) * (D.ϱ * log (D.M * D.rootDisc / 2 / π) + log (√D.rootDisc / 2 / π)) -
      D.m * ∑ v : D.Φ, log (D.weight v)| ≤ D.f * D.k * D.logB / 4 - (log (1 + D.b⁻¹ ^ 9) +
        D.m * (D.m * ∑ v : D.Φ, log (D.weight v) + D.f * D.r * D.x⁻¹) + D.f * D.k * √D.logB) :=
    le_sub_iff_add_le.mpr D.le_of_hasLogBound
  rw [mainSecondMoment_div_identitySecondMoment_eq, h_order]
  simp only [eq_tsub_of_add_eq D.r_add_one] at *
  -- Expand the logarithms and the sums: `sum_range_sub` telescopes the mass terms, and
  -- `sum_range_id` evaluates the sums of the indices. What is left is linear in the logarithms, in
  -- the sums of `log i!` and in `log b`.
  simp (disch := intros; first | positivity | omega) only [log_div, log_mul, log_pow, log_sqrt,
    sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_range_id, ← Nat.choose_two_right,
    card_univ, logLevelTarget, abs_le, ↓sum_Ico_eq_sub, Set.mem_Icc, sum_sub_distrib, ← mul_sum,
    sum_singleton, ← sum_mul, ← Nat.cast_sum _ (·), ↓sum_range_sub (log <| mass D.E ·)] at *
  push_cast (disch := apply D.nat_le_of_hasLogBound) [Nat.cast_choose_two, ← add_assoc,
    m_eq_two_mul_varrho_add_two] at *
  constructor <;> linarith

/-- For admissible data `D`, the ratio of the main second moment to the identity second moment lies
between `b ^ (11 k f)` and `(M / b ^ 6) ^ (k f)`. Here `b = D.b` is the weight at the `b`-places,
`M = p₀ p₁` is the principal level, `k` the rank of `X₀` and `f` the number of infinite places. -/
theorem mainSecondMoment_div_identitySecondMoment_mem_Icc :
    D.filling.mainSecondMoment / D.filling.identitySecondMoment ∈
      Set.Icc (D.b ^ (11 * (D.k * D.f))) ((D.M / D.b ^ 6) ^ (D.k * D.f)) := by
  -- The factor `d ((k - 1)!) ^ f` lies between `1` and `b ^ (5 k f / 4)`, and `b ^ 19 ≤ M`.
  have M_pos : (0 : ℝ) < D.M := Nat.cast_pos.2 (pos D.M)
  have ratio_pos : 0 < D.filling.mainSecondMoment / D.filling.identitySecondMoment := by
    have order_pos : 0 < D.filling.unipotentOrder := by simp [← card_reducedImage_besselU]
    rw [mainSecondMoment_div_identitySecondMoment_eq]
    positivity [D.filling.besselDegree_pos, mass_pos D.E D.k, mass_pos D.E D.r, D.pow_sub_one_pos]
  have log_factor_nonneg :
      0 ≤ log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f) :=
    mod_cast log_natCast_nonneg (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f)
  have log_factor_le : log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f) ≤
      D.f * D.k * (5 / 4 * D.logB) := by
    refine (log_le_log (by positivity) D.card_besselCoord_mul_factorial_le).trans_eq ?_
    rw [log_pow, log_pow, log_pow, log_sqrt (sqrt_nonneg _), log_sqrt (exp_nonneg _), log_exp]
    linarith
  have level_ge : (D.f * D.k : ℝ) * (19 * D.logB) ≤ D.f * D.k * log D.M := by
    gcongr
    simpa using log_le_log (by positivity) (D.le_of_hasLogBound : D.b ^ 19 ≤ D.M)
  have one_le_logB : 1 ≤ D.logB := D.le_of_hasLogBound
  have f_k_logB_nonneg : (0 : ℝ) ≤ D.f * D.k * D.logB := by positivity
  obtain ⟨h_lower, h_upper⟩ := abs_le.1 D.abs_log_mainSecondMoment_div_identitySecondMoment_sub_le
  constructor
  · rw [← log_le_log_iff (by positivity) ratio_pos, log_pow, log_exp]
    push_cast
    linarith
  · rw [← log_le_log_iff ratio_pos (by positivity), log_pow, log_div M_pos.ne' (by positivity),
      log_pow, log_exp]
    push_cast
    linarith

/-- The prime level `N` is at most `b ^ (60 n)`, where `n` is `D.shape.n`. -/
lemma N_le_pow : (D.N : ℝ) ≤ D.b ^ (60 * D.shape.n) := by
  have h_log : log D.N ≤ 30 * (2 * D.ϱ + 2) * D.logB := by
    simpa [D.m_eq_two_mul_varrho_add_two] using D.log_N_mem_Icc.2
  rw [← log_le_log_iff (Nat.cast_pos.2 D.N_prime.pos) (by positivity), log_pow, log_exp]
  push_cast
  linarith

/-- Replacing `N ^ k` by `N ^ k - 1` loses at most the factor `b`, as both `b` and `N ^ k` are at
least `2`. -/
lemma pow_div_le_pow_sub_one : (D.N : ℝ) ^ D.k / D.b ≤ D.N ^ D.k - 1 := by
  have two_le_b : 2 ≤ D.b := D.le_of_hasLogBound
  have two_le_pow : (2 : ℝ) ≤ D.N ^ D.k :=
    mod_cast D.N_prime.two_le.trans (Nat.le_self_pow D.k_pos.ne' _)
  calc (D.N : ℝ) ^ D.k / D.b ≤ D.N ^ D.k / 2 := by gcongr
    _ ≤ D.N ^ D.k - 1 := by linarith

/-- The filling data of `D` satisfy the standing hypotheses `New.Filling.IsAdmissible`: the level
is the preimage of the principal level, reduction is onto, and the size inequalities hold. -/
instance : D.filling.IsAdmissible := by
  have h_energy : 0 < D.filling.identitySecondMoment :=
    mul_pos (Nat.cast_pos.2 Nat.card_pos)
      (Nat.cast_pos.2 D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2)
  have h_rank : D.shape.k = D.k := D.card_X₀
  have h_b : D.filling.b = D.b := rfl
  have h_varpi (v : InfinitePlace D.E) : ‖Φ v D.filling.deltaE.val‖ = v
    (P.deltaE D.towerExp).val := by
    rw [← InfinitePlace.apply, mk_Φ]
    rfl
  have h_kappa (v : InfinitePlace D.E) :
      |D.filling.realM v| = D.M * v (P.deltaE D.towerExp).val / (2 * π) := by
    rw [abs_realM_eq, ← h_varpi v]
    rfl
  exact
    { sourceLevel_eq := D.levelX_zero_eq_comap
      reduction_surjective := D.filling_reduction_surjective
      norm_deltaE_le := fun v ↦ by
                  rw [h_varpi v, h_b]
                  exact (D.apply_deltaE_mem_Icc v).2
      one_le_abs_realM := fun v ↦ D.le_of_hasLogBound.trans_eq (h_kappa v).symm
      abs_realM_le := fun v ↦ by
        rw [h_kappa v, h_b]
        exact D.le_of_hasLogBound
      N_le := D.N_le_pow
      mul_identitySecondMoment_le := by
                    rw [h_rank]
                    exact (le_div_iff₀ h_energy).1
                      D.mainSecondMoment_div_identitySecondMoment_mem_Icc.1
      mainSecondMoment_le := by
              rw [h_rank]
              exact (div_le_iff₀ h_energy).1 D.mainSecondMoment_div_identitySecondMoment_mem_Icc.2
      card_besselCoord_le := by
        rw [h_rank]
        exact D.card_besselCoord_le_pow
      le_relIndex := by
        rw [D.relIndex_latticeStabilizer, h_rank]
        exact pow_le_pow_left₀ (by positivity) D.pow_div_le_pow_sub_one _
      scaledSiegelConst_le := D.scaledSiegelConst_le }

end New.Data

end

end GrhPort4

-- New.UpperBound.Objects.PoincareMap
section GrhPort5

/-!
# The Poincaré map

The Poincaré map `𝒫 = D.poincareAt g t : 𝒜(X₀) → 𝒜(Y₀)` sends a source form `φ` to the form that
represents the Bessel period of `φ` in the Petersson inner product.

Notions from other files:
* `V.Form e`: the automorphic forms of archimedean type `e` on the adelic unitary group
  `G E s = GInf E s × Gf E n` of `V`; `V.quotMeasure` integrates over the quotient by the rational
  points, and `HasLevel z J` says that `z` is right invariant under `J ⊆ Gf E n`.
* `D.SourceForm` is the space `𝒜(X₀)` of algebraic forms on the definite unitary group of `X₀`,
  with values in a Weyl module and of level `D.levelX 0`. `D.principalForms (D.spaceY 0)` is the
  space `𝒜(Y₀)` of forms on the group `G₀` of `Y₀` whose archimedean type is the discrete series of
  doubled parameter `D.paramW` and whose level is `J_M = D.chosenLevel`, the group of integral
  finite adelic points that reduce to `1` at every prime divisor of `D.piM`.
* `Y.besselGroup` is the adelic Bessel subgroup `R(𝔸)` of a grading `Y`, and `Y.besselMeasure`
  integrates over `[R] = R(F) \ R(𝔸)`. For `Y = D.gradingY 0` the group is written `R₀`.
* `Y.sourceFn t φ` is the function `𝒲_φ (u h) = ψ_U (u) · t (ρ (h_∞⁻¹) φ (h_f))` on `R(𝔸)`. Here
  `u` is unipotent, `h` lies in the unitary group of `X`, `ψ_U` is the generic character,
  `ρ = conjWeylRep` is the action on the values of `φ`, and `t` is a linear form on these values.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

open MeasureTheory ComplexConjugate
noncomputable section
namespace New

section Riesz
variable {M F : Type*} [AddCommGroup M] [Module ℂ M] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- On an inner product space `F` of finite dimension, every conjugate linear form is `y ↦ ⟨y, z⟩`
for a unique vector `z` (Riesz). -/
lemma bijective_flip_innerₛₗ : Function.Bijective (innerₛₗ ℂ (E := F)).flip := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  refine ⟨fun z z' h_eq ↦ ext_inner_left ℂ (LinearMap.congr_fun h_eq), fun l ↦ ?_⟩
  -- Apply the Riesz theorem to the linear form `conj ∘ l`.
  let z : F := (InnerProductSpace.toDual ℂ F).symm
    ((starRingEnd ℂ).toSemilinearMap ∘ₛₗ l).toContinuousLinearMap
  have hz (y : F) : inner ℂ z y = conj (l y) := InnerProductSpace.toDual_symm_apply
  refine ⟨z, LinearMap.ext fun y ↦ ?_⟩
  rw [LinearMap.flip_apply, innerₛₗ_apply_apply, ← inner_conj_symm, hz, Complex.conj_conj]

/-- The linear map that sends `x` to the vector representing the conjugate linear form `B x`. -/
def rieszMap (B : M →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ) : M →ₗ[ℂ] F :=
  (LinearEquiv.ofBijective (innerₛₗ ℂ).flip bijective_flip_innerₛₗ).symm.toLinearMap ∘ₗ B

/-- The inner product of `y` with `rieszMap B x` is `B x y`. -/
lemma inner_rieszMap (B : M →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ) (x : M) (y : F) :
    inner ℂ y (rieszMap B x) = B x y := by
  have h_flip : (innerₛₗ ℂ).flip (rieszMap B x) = B x :=
    (LinearEquiv.ofBijective (innerₛₗ ℂ).flip bijective_flip_innerₛₗ).apply_symm_apply (B x)
  rw [← h_flip, LinearMap.flip_apply, innerₛₗ_apply_apply]

end Riesz

namespace Space
variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {e : GInf E s → ℂ}

lemma Form.add_apply (y z : V.Form e) (x : G E s) : (y + z) x = y x + z x := rfl

lemma Form.smul_apply (c : ℂ) (y : V.Form e) (x : G E s) : (c • y) x = c * y x := rfl

/-- The sum of the right translates of a form `z` under the chosen representatives of
`K / (J ∩ K)`, for subgroups `J` and `K` of the finite adelic group. -/
def Form.levelTrace (J K : Subgroup (Gf E n)) [Fintype (K ⧸ J.subgroupOf K)] (z : V.Form e) :
    V.Form e :=
  ∑ q : K ⧸ J.subgroupOf K, V.formRep e q.out z

/-- The value of `z.levelTrace J K` at `x` is the sum, over the cosets `q` in `K ⧸ J.subgroupOf K`,
of `z (x * (1, q.out))`. This is the value of `z` at `x` translated on the right by the chosen
representative of `q`. -/
lemma Form.levelTrace_apply (J K : Subgroup (Gf E n)) [Fintype (K ⧸ J.subgroupOf K)]
    (z : V.Form e) (x : G E s) :
    z.levelTrace J K x = ∑ q : K ⧸ J.subgroupOf K, z (x * (1, (q.out : Gf E n))) := by
  exact (congrFun (Submodule.coe_sum ..) x).trans (Finset.sum_apply ..)

/-- If a form `z` is right invariant under `J`, then the sum of its translates under
representatives of `K / (J ∩ K)` is right invariant under `K`. -/
lemma Form.hasLevel_levelTrace {J : Subgroup (Gf E n)} (K : Subgroup (Gf E n))
    [Fintype (K ⧸ J.subgroupOf K)] {z : V.Form e} (hz : HasLevel z J) :
    HasLevel (z.levelTrace J K) K := by
  intro k hk x
  rw [levelTrace_apply, levelTrace_apply]
  -- Left multiplication by `k` permutes the cosets.
  refine Fintype.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : K)) _ _ fun q ↦ ?_
  obtain ⟨⟨j, hj_mem⟩, hj⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf K) (⟨k, hk⟩ * q.out)
  have h_out : (((⟨k, hk⟩ : K) • q).out : Gf E n) = k * q.out * j := by
    rw [← MulAction.Quotient.mk_smul_out, smul_eq_mul, hj, Subgroup.coe_mul, Subgroup.coe_mul]
  rw [MulAction.toPerm_apply, h_out, ← hz j hj_mem (x * (1, k) * (1, (q.out : Gf E n)))]
  simp only [mul_assoc, Prod.mk_mul_mk, mul_one]

/-- Let `y` be a form of level `K` and `z` any form. The integral against `y` of the sum of the
translates of `z` under representatives of `K / (J ∩ K)` is `[K : J ∩ K]` times the integral of
`z · y`, both over the quotient of `G` by its rational points. -/
lemma Form.integral_levelTrace_mul {J : Subgroup (Gf E n)} (K : Subgroup (Gf E n))
    [Fintype (K ⧸ J.subgroupOf K)] {e' : GInf E s → ℂ} (z : V.Form e) {y : V.Form e'}
    (hy : HasLevel y K) :
    ∫ x : G E s, z.levelTrace J K x * y x ∂V.quotMeasure =
      J.relIndex K * ∫ x : G E s, z x * y x ∂V.quotMeasure := by
  have h_aut : V.IsAutomorphic fun x ↦ z x * y x :=
    z.2.toIsAutomorphic.map₂ y.2.toIsAutomorphic (fun a b ↦ a * b) (by fun_prop)
  -- The integral is invariant under right translation, which fixes `y`.
  have h_term (k : K) : ∫ x, z (x * (1, (k : Gf E n))) * y x ∂V.quotMeasure =
      ∫ x, z x * y x ∂V.quotMeasure := by
    rw [← (integral_comp_mul_right (1, (k : Gf E n)) h_aut.rat_mul h_aut.continuous).1]
    simp only [hy k k.2]
  have h_int (k : K) : Integrable (fun x ↦ z (x * (1, (k : Gf E n))) * y x) V.quotMeasure :=
    (z.2.comp_mul_right k).memLp.integrable_mul y.2.memLp
  simp only [levelTrace_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun q _ ↦ h_int q.out]
  simp [h_term, Subgroup.relIndex, Subgroup.index]

end Space

namespace Grading
variable {E ι X : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} {Y : Grading V N X s}

/-- Let `W` be an equivariant function on `R(𝔸)`: it is continuous and left invariant under `R(F)`,
and `W (u r) = ψ_U (u) W (r)` for `u` in the subgroup `U^{≥2}(𝔸)` of elements for which `u - 1`
raises the grading by at least `2`. Let `y` be an automorphic function on the unitary group `G E ε`
of `V`, and let `x` be a point of `G E ε`. Then `r ↦ W r * y (r * x)` is integrable over
`[R] = R(F) \ R(𝔸)`, because it is continuous on a compact quotient. -/
lemma IsEquivariant.integrable_mul {W : Y.besselGroup → ℂ} (hW : Y.IsEquivariant W)
    {y : G E ε → ℂ} (hy : V.IsAutomorphic y) (x : G E ε) :
    Integrable (fun r : Y.besselGroup ↦ W r * y (r.1 * x)) Y.besselMeasure := by
  refine integrable_of_isCocompact Y.isCocompact_ratBessel
    (hW.continuous.mul (hy.continuous.comp (by fun_prop))) fun γ hγ r ↦ ?_
  have h_rat : γ.1 ∈ V.Γ := (Subgroup.mem_subgroupOf.1 hγ).1
  rw [hW.rat_mul γ h_rat, Subgroup.coe_mul, mul_assoc, hy.rat_mul γ h_rat]

end Grading

namespace Data
variable {P : Parameters} (D : Data P) (g : GInf D.E (D.signsY 0))
  (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)

/-- For a source form `φ` on `X₀`, the function `𝒲_φ = sourceFn t φ` on the Bessel group `R₀(𝔸)`
of `D.gradingY 0` is continuous, left invariant under the rational points, and transforms by the
generic character under the unipotent part. -/
lemma isEquivariant_sourceFn (φ : D.SourceForm) :
    (D.gradingY 0).IsEquivariant ((D.gradingY 0).sourceFn t φ.1) :=
  (D.gradingY 0).isEquivariant_sourceFn (odd_two_mul_add_one D.ϱ) t φ.1

/-- The Bessel period `∫_{[R₀]} 𝒲_φ (r) conj (y (r g)) dr`, linear in the source form `φ` and
conjugate linear in the form `y` on `Y₀`. Here `g` is an archimedean point of `G₀`, and `𝒲_φ` is
formed with the linear form `t`. -/
def besselPeriod : D.SourceForm →ₗ[ℂ] D.principalForms (D.spaceY 0) →ₗ⋆[ℂ] ℂ :=
  have h_int (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) : Integrable
      (fun r : (D.gradingY 0).besselGroup ↦
        (D.gradingY 0).sourceFn t φ.1 r * conj (y.1 (r.1 * (g, 1))))
      (D.gradingY 0).besselMeasure :=
    (D.isEquivariant_sourceFn t φ).integrable_mul y.1.2.toIsAutomorphic.conj (g, 1)
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) ↦
      ∫ r : (D.gradingY 0).besselGroup, (D.gradingY 0).sourceFn t φ.1 r * conj (y.1 (r.1 * (g, 1)))
        ∂(D.gradingY 0).besselMeasure)
    (fun φ ψ y ↦ by
      simp [Grading.sourceFn_add, add_mul, integral_add (h_int φ y) (h_int ψ y)])
    (fun c φ y ↦ by simp [Grading.sourceFn_smul, mul_assoc, integral_const_mul])
    (fun φ y y' ↦ by
      simp [Space.Form.add_apply, mul_add, integral_add (h_int φ y) (h_int φ y')])
    (fun c φ y ↦ by
      simp [Space.Form.smul_apply, mul_left_comm _ (conj c), integral_const_mul])

/-- Let `g` be an archimedean point of the unitary group `G₀` of `Y₀`, let `φ` be a source form and
`t` a linear form on the Weyl module of its values. Let `y` be a form on `G₀` of discrete series
type `D.paramW` and principal level `D.chosenLevel`. Then `D.besselPeriod g t φ y = ∫_{[R₀]} 𝒲_φ (r)
conj (y (r g)) dr`. -/
lemma besselPeriod_apply (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) :
    D.besselPeriod g t φ y =
      ∫ r : (D.gradingY 0).besselGroup,
        (D.gradingY 0).sourceFn t φ.1 r * conj (y.1 (r.1 * (g, 1)))
        ∂(D.gradingY 0).besselMeasure :=
  rfl

/-- The Poincaré map `𝒫 : 𝒜(X₀) → 𝒜(Y₀)` for an archimedean point `g` of `G₀` and a linear form
`t`: the form `𝒫 φ` represents the Bessel period of `φ`. The measure on `[R₀]` is `besselMeasure`;
another Haar measure on `R₀(𝔸)` would multiply `𝒫` by a positive constant, which can be absorbed
in `t` by `poincareAt_smul`. -/
def poincareAt (g : GInf D.E (D.signsY 0)) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
    D.SourceForm →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
  rieszMap (D.besselPeriod g t)

/-- The defining property of the Poincaré map `𝒫 = D.poincareAt g t`. Let `g` be an archimedean
point of the unitary group `G₀` of `Y₀`, let `φ` be a source form and `t` a linear form on the Weyl
module `ρ = conjWeylRep` of its values. Let `y` be a form on `G₀` of level `D.chosenLevel` whose
archimedean type is the discrete series of doubled parameter `D.paramW`. Then the Petersson product
`⟨y, 𝒫 φ⟩` is the Bessel period `∫_{[R₀]} 𝒲_φ (r) conj (y (r g)) dr`. -/
theorem inner_poincareAt (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) :
    inner ℂ y (D.poincareAt g t φ) =
      ∫ r : (D.gradingY 0).besselGroup,
        (D.gradingY 0).sourceFn t φ.1 r * conj (y.1 (r.1 * (g, 1)))
        ∂(D.gradingY 0).besselMeasure := by
  rw [poincareAt, inner_rieszMap, besselPeriod_apply]

/-- Scaling the linear form `t` scales the Poincaré map `𝒫 = D.poincareAt g t` by the same factor,
so that a change of the Haar measure can be absorbed in `t`. -/
theorem poincareAt_smul (c : ℂ) : D.poincareAt g (c • t) = c • D.poincareAt g t := by
  refine LinearMap.ext fun φ ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [LinearMap.smul_apply, inner_smul_right, inner_poincareAt, inner_poincareAt,
    ← integral_const_mul]
  simp only [Grading.sourceFn_smul_left, mul_assoc]

/-- Let `z` be a form on `G₀`, right invariant under `J`, whose archimedean type is conjugate to
that of the values of `𝒫 = D.poincareAt g t`. Then `[J_M : J ∩ J_M] ∫_{[G₀]} z · 𝒫 φ` is the sum
over representatives `γ` of `J_M / (J ∩ J_M)` of `∫_{[R₀]} 𝒲_φ (r) z (r g γ) dr`. -/
theorem integral_mul_poincareAt (g : GInf D.E (D.signsY 0))
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    {J : Subgroup (Gf D.E (D.Y 0))}
    [Fintype (D.chosenLevel ⧸ J.subgroupOf D.chosenLevel)]
    (z : (D.spaceY 0).Form (star (typeKernel (D.paramY 0) (D.signsY 0))))
    (hz_level : HasLevel z J) :
    J.relIndex D.chosenLevel *
        ∫ x : New.G D.E (D.signsY 0), z x * (D.poincareAt g t φ).1 x ∂(D.spaceY 0).quotMeasure =
      ∑ q : D.chosenLevel ⧸ J.subgroupOf D.chosenLevel,
        ∫ r : (D.gradingY 0).besselGroup,
          (D.gradingY 0).sourceFn t φ.1 r * z (r.1 * (g, q.out.1))
          ∂(D.gradingY 0).besselMeasure := by
  -- The conjugate `y` of the sum of the translates of `z` lies in `𝒜(Y₀)`.
  have h_trace : HasLevel (z.levelTrace J D.chosenLevel) D.chosenLevel :=
    Space.Form.hasLevel_levelTrace D.chosenLevel hz_level
  let y : D.principalForms (D.spaceY 0) :=
    ⟨conjForm (star_star _).symm (z.levelTrace J D.chosenLevel),
      Space.mem_levelSpace_formRep_iff.2 fun k hk x ↦ congrArg star (h_trace k hk x)⟩
  have hy (x : New.G D.E (D.signsY 0)) : conj (y.1 x) = z.levelTrace J D.chosenLevel x :=
    Complex.conj_conj _
  have h_level : HasLevel (D.poincareAt g t φ).1 D.chosenLevel :=
    Space.mem_levelSpace_formRep_iff.1 (D.poincareAt g t φ).2
  calc J.relIndex D.chosenLevel * ∫ x, z x * (D.poincareAt g t φ).1 x ∂(D.spaceY 0).quotMeasure
    _ = ∫ x, z.levelTrace J D.chosenLevel x * (D.poincareAt g t φ).1 x ∂(D.spaceY 0).quotMeasure :=
        (z.integral_levelTrace_mul D.chosenLevel h_level).symm
    _ = ∫ x, conj (y.1 x) * (D.poincareAt g t φ).1 x ∂(D.spaceY 0).quotMeasure := by
        simp only [hy]
    -- The inner product on `𝒜(Y₀)` is `⟨y, y'⟩ = ∫ conj y · y'` by definition.
    _ = inner ℂ y (D.poincareAt g t φ) := rfl
    _ = ∫ r, ∑ q : D.chosenLevel ⧸ J.subgroupOf D.chosenLevel,
          (D.gradingY 0).sourceFn t φ.1 r * z (r.1 * (g, q.out.1))
          ∂(D.gradingY 0).besselMeasure := by
        simp only [inner_poincareAt, hy, Space.Form.levelTrace_apply, Finset.mul_sum, mul_assoc,
          Prod.mk_mul_mk, mul_one, one_mul]
    _ = ∑ q : D.chosenLevel ⧸ J.subgroupOf D.chosenLevel,
          ∫ r, (D.gradingY 0).sourceFn t φ.1 r * z (r.1 * (g, q.out.1))
            ∂(D.gradingY 0).besselMeasure :=
        integral_finsetSum _ fun q _ ↦
          (D.isEquivariant_sourceFn t φ).integrable_mul z.2.toIsAutomorphic (g, q.out.1)

end Data

end New

end

end GrhPort5

-- New.Spanning.Unfolding.SeriesPeriod
section GrhPort6

/-!
# The Poincaré map as a Poincaré series of the Bessel function

There are a real point `g₀` and a linear form `t` for which the form `D.poincareAt g₀ t φ`, which
represents the Bessel period of `φ`, is the Poincaré series of the Bessel function; the map
`D.poincare` is defined by such a choice. Pair the series with a form `y` of the conjugate type.
Unfolding gives a sum over the classes `c` of integrals over `U_c \ G(F_∞)`. Insert the integral
formula of the Bessel function, an integral over `R(F_∞)`, and move the quotient by `U_c` to that
variable; the conjugate kernel reproduces `y`, and the sum
`∑_c ∫_{U_c \ R(F_∞)} 𝒲 (s, h_c) y (s g₀, h_c) ds` remains. The period is a multiple of the same
sum, because `[R] / J'` is the disjoint union of the `U_c \ R(F_∞)`.

Notions from other files:
* `S.Fits V l kw Y η`: the space `V` with the grading `Y` and the central element `η` fits the
  filling data `S`; it identifies the adelic group of `V` with that of `S`.
* `h.poincareSeries φ`: the series `g ↦ ∑_a φ_a ∑_{γ ∈ G(F)} h.cutBessel a (γ g)`, where `a` runs
  over the pairs `(c, i)` of a class and a coordinate, and `h.cutBessel (c, i)` is `β_c` times the
  `i`-th coordinate of the Bessel function on `G(F_∞) × h_c J` and zero elsewhere.
* `Y.besselGroup`, `Y.unipotent`, `Y.inclX`: the group `R(𝔸)`, its unipotent radical and the
  inclusion of `H(𝔸)`, the unitary group of the form on the part `𝔰.κ` of the basis;
  `Y.ratBessel` is `R(F)`, `Y.besselReal` is `R(F_∞)`, `Y.besselFin` is `R(𝔸_fin)`, and
  `Y.besselMeasure` computes integrals over `[R] = R(F) \ R(𝔸)`.
* `J = S.stdPrincipalLevel` is the principal level, and `J' = R(𝔸_fin) ∩ J`.
* `h_c = h.classPoint c`, `U_c = S.classUnipotent c`, `β_c = S.classCutoff c`: the image in
  `R(𝔸_fin)` of `c.out * η⁻¹`, with `c.out` the representative of the class `c`; the group of
  rational unipotents `u` with `h_c⁻¹ u h_c ∈ J`; and a weight at the infinite places whose
  translates under `U_c` add up to one. An integral over a quotient by `U_c` is written as an
  integral against `β_c`.
* `h.besselChar`: the character of `R(𝔸)` given by the entries at the simple roots. The hypothesis
  `hj_genericConst` is `ȷ Y.genericConst = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`, `M = S.M`,
  `ϖ = S.deltaE` and `Y.genericConst` the constant of `ψ_U = Y.unipotentChar`; it makes
  `h.besselChar` equal to `ψ_U` on `U(𝔸)`.
* `Y.sourceFn t φ`: the function `𝒲 (u a) = ψ_U (u) t (ǎ_∞⁻¹ φ (a_fin))` on `R(𝔸)`, where `ǎ_∞`
  is the action `conjWeylRep` of the real component `a_∞` of `a`.

## Relation to the literature

Unfolding a Poincaré series against an automorphic form is standard.
-/

noncomputable section

section Fits

open Matrix Fintype Subgroup AddChar Function Fin

namespace New.Filling.Fits

variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}
  {ε : 𝔰.BesselIndex → ℤˣ} {l : NumberField.InfinitePlace E → HCParam ε}
  {kw : NumberField.InfinitePlace E → ℕ → ℕ} {V : Space E 𝔰.BesselIndex ε}
  {Y : Grading V S.N 𝔰.κ (2 * 𝔰.ϱ + 1)} {η : Gf E 𝔰.κ} [DiscreteSeries.UnitarySignFrame 𝔰 ε]

/-! ### Rational points and the character of `R(𝔸)` -/

/-- If `V` fits `S` (`h`) and `u` is a rational point lying in the Bessel unipotent group `besselU`,
then its image `h.ratEquiv u` lies in the unipotent group `Y.unipotent` of `Y`. -/
lemma ratEquiv_mem_unipotent (h : S.Fits V l kw Y η) {u : S.G E} (hu : u ∈ besselU) :
    (h.ratEquiv u : New.G E ε) ∈ Y.unipotent := by
  rw [h.mem_unipotent_iff_mem_besselU, h.adelicEquiv_ratEquiv]
  exact hu.map_mem_agreeWithOneOn toAdele

/-- If `V` fits `S` (`h`) and `σ` is a rational point of the unitary group of `S` whose image
`h.ratEquiv σ` lies in the Bessel group `Y.besselGroup`, then `σ` lies in the Bessel subgroup
`besselS`. -/
lemma mem_besselS_of_ratEquiv_mem_besselGroup (h : S.Fits V l kw Y η) {σ : S.G E}
    (hσ : (h.ratEquiv σ : New.G E ε) ∈ Y.besselGroup) : σ ∈ besselS := by
  rw [h.mem_besselGroup_iff_mem_besselS, h.adelicEquiv_ratEquiv] at hσ
  -- The equations that define `besselS` descend from the adeles to `E`.
  intro a b hab
  have h_entry : toAdele ((σ : GL 𝔰.BesselIndex E) a b) =
      (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸 E)) a b := hσ a b hab
  exact toAdele.injective (by simpa [Matrix.one_apply] using h_entry)

/-- The character `h.besselChar` is multiplicative on the Bessel group `R(𝔸)`. -/
lemma besselChar_mul (h : S.Fits V l kw Y η) {r r' : New.G E ε}
    (hr : r ∈ Y.besselGroup) (hr' : r' ∈ Y.besselGroup) :
    h.besselChar (r * r') = h.besselChar r * h.besselChar r' := by
  rw [h.mem_besselGroup_iff_mem_besselS] at hr hr'
  simp only [besselChar, map_mul h.adelicEquiv, simpleRootSum_mul hr hr', mul_add, map_add_eq_mul,
    Circle.coe_mul]

/-- The identification `h.adelicEquiv` of the adelic groups of `V` and `S` carries the inclusion
`Y.inclX` of `H(𝔸)` to the standard inclusion `toBesselH`. -/
lemma adelicEquiv_inclX (h : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    h.adelicEquiv (Y.inclX a) =
      toBesselH 𝔰 (S.N : 𝔸 E) ⟨(G.toUnitary a).1, by simpa using (G.toUnitary a).2⟩ := by
  -- Both sides act on the block of `a` and fix the other basis vectors; compare the entries.
  have h_mat : (h.adelicEquiv (Y.inclX a)).val.val =
      gradedBlocks Y.indexEquiv Y.indexEquiv a.adeleMatrix 1 := Y.ratCoordMatrix_inclX a
  have h_block (i j : 𝔰.κ) : a.adeleMatrix i j = (G.toUnitary a).1.1 i j := rfl
  refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
  rw [h_mat]
  -- What is left after `simp` compares positions in the string.
  obtain i | (i | i) | i := i <;> obtain j | (j | j) | j := j <;>
    simp [h.index_eq, Shape.besselIndexEquiv, toBesselH, Matrix.one_apply, Fin.ext_iff, h_block] <;>
    lia

/-- The character `h.besselChar` of `R(𝔸)` is trivial on the image under `Y.inclX` of the adelic
unitary group `H(𝔸)` of the standard definite space on `κ`: `h.besselChar (Y.inclX a) = 1`. -/
lemma besselChar_inclX (h : S.Fits V l kw Y η) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    h.besselChar (Y.inclX a) = 1 := by
  rw [besselChar, h.adelicEquiv_inclX, simpleRootSum_eq_zero_of_mem_besselH (toBesselH_mem _),
    mul_zero, map_zero_eq_one, Circle.coe_one]

/-- For `r` in the Bessel group `Y.besselGroup` and any adelic point `a` of the unitary group of the
standard definite space, `h.besselChar` takes the same value at `r * (Y.inclX a)⁻¹` as at `r`. -/
lemma besselChar_mul_inv_inclX (h : S.Fits V l kw Y η) {r : New.G E ε}
    (hr : r ∈ Y.besselGroup) (a : New.G E (1 : 𝔰.κ → ℤˣ)) :
    h.besselChar (r * (Y.inclX a)⁻¹) = h.besselChar r := by
  rw [← map_inv, h.besselChar_mul hr (Y.inclX_mem_besselGroup _), besselChar_inclX, mul_one]

/-- Suppose the space `V` with the grading `Y` fits the filling data `S`; in particular `Y` labels
the basis of `V` in the standard way. Then the shift `𝔢 = Y.shift` of the grading is `c C`, where
`c = Y.genericConst` and `C` is `besselCharMatrix` at the middle block `S.ratMiddle` of the form of
`S`. -/
lemma shift_eq_smul_besselCharMatrix (h : S.Fits V l kw Y η) :
    Y.shift = toAdele (Y.genericConst : E) • besselCharMatrix (S.ratMiddle (𝔸 E)) := by
  rcases 𝔰 with ⟨_ | ϱ⟩
  · -- For `ϱ = 0` the string has one vector, and both matrices vanish.
    simp [Grading.shift, besselCharMatrix, ← ext_iff, h.index_eq, Shape.besselIndexEquiv]
  · -- Compare the entries block by block. What remains says for which positions in the string an
    -- entry is nonzero, which is linear arithmetic.
    simp [Grading.shift, besselCharMatrix, ← ext_iff, h.index_eq, Shape.besselIndexEquiv, splitGram,
      middleGram, besselFrame, forall_fin_succ', ← castSucc_succ, Finset.sum_add_distrib,
      Nat.Prime.ne_zero, Matrix.one_apply]
    -- Without the context, `grind` is much faster.
    clear * -
    grind (splits := 20) [map_natCast]

/-- Suppose `V` with the grading `Y` fits the filling data `S`, and let `h.besselChar r` be the
standard additive character of `E` at `-(M ϖ)⁻¹ σ`. Here `M = S.M`, `ϖ = S.deltaE`, and `σ` is the
sum `simpleRootSum` of the entries of `r` at the simple roots, read in the adelic group of `S`. Let
`c = Y.genericConst` be the constant of the generic character `ψ_U = Y.unipotentChar`, and assume
`ȷ c = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`. Then `h.besselChar u = ψ_U u` for every `u` in
`Y.unipotent`, the unipotent radical of the Bessel group. -/
lemma besselChar_eq_unipotentChar [WeilData E] (h : S.Fits V l kw Y η)
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹) {u : New.G E ε}
    (hu : u ∈ Y.unipotent) :
    h.besselChar u = Y.unipotentChar u := by
  -- With `σ` the sum of the entries at the simple roots, the trace is `c * (σ - star σ)`, and
  -- the standard character at `x` depends only on `(x + star x) / 2`. Take `x = j * c * σ` and use
  -- `star j = -j`, `star c = c`.
  let σ : 𝔸 E := simpleRootSum (h.adelicEquiv u)
  have h_trace : (Y.shift * V.ratCoordMatrix u).trace = toAdele (Y.genericConst : E) *
    (σ - star σ) := by
    have h_mat : V.ratCoordMatrix u = (h.adelicEquiv u).val.val := rfl
    rw [h.shift_eq_smul_besselCharMatrix, smul_mul_assoc, trace_smul, h_mat,
      trace_besselCharMatrix_mul, simpleRootSum_inv _ (h.mem_besselGroup_iff_mem_besselS.mp
        (Y.unipotent_le_besselGroup hu)), star_neg, ← sub_eq_add_neg, smul_eq_mul]
  have h_half : toAdele (WeilData.j / 2 : E) * (toAdele (Y.genericConst : E) * (σ - star σ)) =
    toAdele 2⁻¹ *
      (toAdele (WeilData.j * Y.genericConst : E) * σ + star
        (toAdele (WeilData.j * Y.genericConst : E) * σ)) := by
    simp [Y.genericConst.2, div_eq_inv_mul, sub_eq_add_neg, mul_add, mul_assoc]
  rw [besselChar, Grading.unipotentChar, h_trace, h_half, stdAddChar_inv_two_mul_add_star,
    hj_genericConst]

/-- Let `ȷ c = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`, `c = Y.genericConst`, `M = S.M` and
`ϖ = S.deltaE`, so that `h.besselChar` extends the generic character `ψ_U`. Then `sourceFn t φ` at
`r ∈ R(𝔸)` is `h.besselChar r` times the coefficient `algFormCoeff 1 t φ` at the `H`-part
`Y.leviPart r` of `r`. -/
lemma sourceFn_eq_besselChar_mul [WeilData E] (h : S.Fits V l kw Y η)
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹)
    (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ) (φ : AlgForm (E := E) 𝔰.κ kw 0) (r : Y.besselGroup) :
    Y.sourceFn t φ r = h.besselChar r * algFormCoeff 1 t φ (Y.leviPart r) := by
  rw [Grading.sourceFn,
    ← h.besselChar_eq_unipotentChar hj_genericConst (Y.mul_inv_inclX_leviPart_mem r),
    h.besselChar_mul_inv_inclX r.2]

open MeasureTheory Measure ComplexConjugate

/-! ### The points `h_c` and the groups `U_c` -/

/-- The point `h_c` is the image under `H → R` of the representative of `c` times `η⁻¹`. -/
lemma classPoint_eq_inclXFin (h : S.Fits V l kw Y η) (c : S.Classes) :
    h.classPoint c = Y.inclXFin (c.out * η⁻¹) := by
  rw [classPoint, MulEquiv.symm_apply_eq, finiteEquiv_inclXFin, ← (h.central c.out).inv_left.eq,
    map_mul, map_inv]

/-- The point `h.classPoint c` that represents the class `c` lies in `Y.besselFin`, the finite
points `g` such that `(1, g)` lies in the Bessel group `Y.besselGroup`. -/
lemma classPoint_mem_besselFin (h : S.Fits V l kw Y η) (c : S.Classes) :
    h.classPoint c ∈ Y.besselFin := by
  rw [classPoint_eq_inclXFin]
  exact Y.snd_mem_besselFin (Y.inclX_mem_besselGroup (1, c.out * η⁻¹))

/-- A finite point `t` lies in the coset `h.classPoint c * S.stdPrincipalLevel` if and only if
`S.inclHFin η * h.finiteEquiv t`, in the lattice basis of `S`, lies in
`S.classRep c * S.principalLevel`. -/
lemma inv_classPoint_mul_mem_iff (h : S.Fits V l kw Y η) (c : S.Classes) (t : Gf E 𝔰.BesselIndex) :
    (h.classPoint c)⁻¹ * t ∈ S.stdPrincipalLevel ↔
      (S.classRep c)⁻¹ * (S.inclHFin η * h.finiteEquiv t) ∈ S.principalLevel := by
  simp [h.mem_stdPrincipalLevel_iff, classPoint, mul_assoc]

/-- For `u` in `S.classUnipotent c`, its image `h.ratEquiv u` in the discrete subgroup of `V` lies
in the Bessel group `Y.besselGroup`. -/
lemma ratEquiv_classUnipotent_mem_besselGroup (h : S.Fits V l kw Y η) {c : S.Classes}
    (u : S.classUnipotent c) : (h.ratEquiv u : New.G E ε) ∈ Y.besselGroup :=
  Y.unipotent_le_besselGroup (h.ratEquiv_mem_unipotent (mem_inf.mp u.2).1)

/-- The point `(s, h_c)` of `R(𝔸)`, for a class `c` and a real point `s` of `R`. -/
def classSection (h : S.Fits V l kw Y η) (c : S.Classes) (s : Y.besselReal) : Y.besselGroup :=
  Y.besselProdEquiv (s, ⟨h.classPoint c, h.classPoint_mem_besselFin c⟩)

/-- The homomorphism `u ↦ u_∞` from `U_c = S.classUnipotent c` to `R(F_∞)`. -/
def classUnipotentToReal (h : S.Fits V l kw Y η) (c : S.Classes) :
    S.classUnipotent c →* Y.besselReal where
  toFun u := ⟨(h.ratEquiv u : New.G E ε).1, Y.fst_mem_besselReal
    ⟨h.ratEquiv u, Y.unipotent_le_besselGroup (h.ratEquiv_mem_unipotent (mem_inf.mp u.2).1)⟩⟩
  map_one' := by simp
  map_mul' := by simp

/-- Suppose `V` fits the admissible filling data `S`, and let `c` be a class. Then
`∑_{u ∈ U_c} β_c (u_∞ x) = 1` for every `x ∈ G(F_∞)`. -/
lemma tsum_classCutoff_realHomeomorph [WeilData E]
    (h : S.Fits V l kw Y η) [S.IsAdmissible] (c : S.Classes) (x : GInf E ε) :
    ∑' u : S.classUnipotent c,
      S.classCutoff c (h.realHomeomorph (h.classUnipotentToReal c u * x)) = 1 := by
  have h_inf (u : S.classUnipotent c) :
      h.realHomeomorph (h.classUnipotentToReal c u * x) = S.ratToInf u * h.realHomeomorph x := by
    rw [ratToInf, MonoidHom.comp_apply, ← h.adelicEquiv_ratEquiv]
    exact h.realHomeomorph_mul (h.ratEquiv u) (x, 1)
  simp only [h_inf, tsum_classCutoff_eq_one]

/-- An element `u` of `U_c` moves `(x, h_c)` to `(u_∞ x, h_c)` up to a right factor in the principal
level, namely `h_c⁻¹ u_fin h_c`. -/
lemma exists_ratEquiv_mul_classPoint (h : S.Fits V l kw Y η) {c : S.Classes}
    (u : S.classUnipotent c) :
    ∃ k : Y.besselFin, (k : Gf E 𝔰.BesselIndex) ∈ S.stdPrincipalLevel ∧ ∀ x : GInf E ε,
      (h.ratEquiv u : New.G E ε) * (x, h.classPoint c) =
        (h.classUnipotentToReal c u * x, h.classPoint c) * (1, (k : Gf E 𝔰.BesselIndex)) := by
  obtain ⟨-, hu_level⟩ := mem_inf.mp u.2
  have hu : (h.ratEquiv u : New.G E ε).2 ∈ Y.besselFin :=
    Y.snd_mem_besselFin (h.ratEquiv_classUnipotent_mem_besselGroup u)
  have hc : h.classPoint c ∈ Y.besselFin := h.classPoint_mem_besselFin c
  refine ⟨⟨(h.classPoint c)⁻¹ * ((h.ratEquiv u : New.G E ε).2 * h.classPoint c),
    mul_mem (inv_mem hc) (mul_mem hu hc)⟩, ?_, fun x ↦ by simp [classUnipotentToReal, Prod.mul_def]⟩
  rw [inv_classPoint_mul_mem_iff, map_mul, finiteEquiv_eq_conj_adelicToFin, adelicEquiv_ratEquiv]
  simpa [classPoint, ratToFin, mul_assoc] using hu_level

/-! ### The Bessel function as an integral over `R(F_∞)` -/

/-- Suppose `V` fits `S` and `ȷ Y.genericConst = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`, `M = S.M` and
`ϖ = S.deltaE`, so that `h.besselChar` extends `ψ_U`. Let `ψ` be an algebraic form on `H`, let `t`
be any linear form on its space of values, and let `𝒲` be `sourceFn t` of the translate of `ψ` by
`η`. Let `s = u a` be a real point of `R = U ⋊ H`, so that `a_∞ = (Y.leviPart (s, 1)).1` is the real
component of its `H`-part, and let `h.classSection c s = (s, h_c)`. Then
`𝒲 (s, h_c) = ψ_U (u) t (ǎ_∞⁻¹ ψ (c.out))`, where `ǎ_∞` is the action of `a_∞` by `conjWeylRep` and
`ψ_U (u)` is written `h.besselChar (s, 1)`. -/
lemma sourceFn_classSection [WeilData E] (h : S.Fits V l kw Y η)
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹)
    (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ) (ψ : AlgForm (E := E) 𝔰.κ kw 0) (c : S.Classes)
    (s : Y.besselReal) :
    Y.sourceFn t (algFormRep kw 0 η ψ) (h.classSection c s) =
      h.besselChar (s.1, 1) *
        t (conjWeylRep kw 0 (Y.leviPart ⟨(s.1, 1), s.2⟩).1⁻¹ (ψ.val c.out)) := by
  have h_split : h.classSection c s =
      ⟨(s.1, 1), s.2⟩ * ⟨Y.inclX (1, c.out * η⁻¹), Y.inclX_mem_besselGroup _⟩ := Subtype.ext <| by
    simp [classSection, Grading.besselProdEquiv, classPoint_eq_inclXFin, Y.inclX_inr]
  have h_levi : (Y.leviPart ⟨(s.1, 1), s.2⟩).2 = 1 := Y.leviPart_snd_eq_one rfl
  rw [h_split, Y.sourceFn_mul_inclX, h.sourceFn_eq_besselChar_mul hj_genericConst,
    algFormCoeff_apply, h_levi]
  simp

/-- **The integral formula of the Bessel function, paired with the value of a form on `H`.** Suppose
`V` fits `S` and `ȷ Y.genericConst = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`, `M = S.M` and `ϖ = S.deltaE`.
Then there are a real point `g₀` and a linear form `t` with the following property for every form
`ψ` on `H`, class `c` and real point `x` of the group of `V`. The value of `ψ` at the representative
`c.out`, taken to the coordinates of the Bessel function by the linear isomorphism
`h.weylBesselEquiv`, paired with the full, uncut Bessel function `S.besselFn .full` at the image of
`x` in the real group of `S`, is `∫_{R(F_∞)} conj e (g₀⁻¹ s⁻¹ x) 𝒲 (s, h_c) ds`. Here
`e = typeKernel l ε` is the kernel of the type, `(s, h_c) = h.classSection c s` with `h_c` the
finite point of `c`, and `𝒲 = sourceFn t` of the translate of `ψ` by `η`. -/
theorem exists_dotProduct_besselFn_eq_integral [WeilData E] (h : S.Fits V l kw Y η)
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹) :
    ∃ (g₀ : GInf E ε) (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ),
      ∀ (ψ : AlgForm (E := E) 𝔰.κ kw 0) (c : S.Classes) (x : GInf E ε),
        h.weylBesselEquiv (ψ.val c.out) ⬝ᵥ S.besselFn .full (h.realHomeomorph x) =
          ∫ s : Y.besselReal, conj (typeKernel l ε (g₀⁻¹ * s.1⁻¹ * x)) *
            Y.sourceFn t (algFormRep kw 0 η ψ) (h.classSection c s) ∂haar := by
  -- Invert the variable, as `R(F_∞)` is unimodular, and compare the integrands.
  obtain ⟨g₀, t, h_formula⟩ := h.exists_besselFn_eq_integral
  have := Y.isMulRightInvariant_haar_besselReal_besselFin.1
  have : SecondCountableTopology Y.besselReal := inferInstance
  refine ⟨g₀, t, fun ψ c x ↦ ?_⟩
  rw [h_formula, ← integral_inv_eq_self]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  let s' : Y.besselGroup := ⟨(s.1, 1), s.2⟩
  have h_inv : (⟨((s⁻¹).1, 1), (s⁻¹).2⟩ : Y.besselGroup) = s'⁻¹ := Subtype.ext (by simp [s'])
  have h_char : (h.besselChar ((s⁻¹).1, 1))⁻¹ = h.besselChar (s.1, 1) :=
    inv_eq_of_mul_eq_one_left <| by
      simp [s', ← h.besselChar_mul s'.2 (r' := ((s⁻¹).1, 1)) (s⁻¹).2, ← h.besselChar_inclX 1]
  simp only [h.sourceFn_classSection hj_genericConst, h_char, h_inv, map_inv]
  rfl

/-- **Moving the quotient by `U_c` from `G(F_∞)` to `R(F_∞)`.** Suppose `V` fits the admissible
filling data `S`, and let `G(F_∞) = GInf E ε` and `R(F_∞) = Y.besselReal`. Let `y` be a form of type
`e` (`V.IsForm e y`), for an integrable continuous `e`, and of level `S.stdPrincipalLevel`. Let `W`
on `R(F_∞)` be measurable, left invariant under `U_c` and integrable over `U_c \ R(F_∞)`. Then
`∫_{U_c \ G(F_∞)} (∫_{R(F_∞)} e (g₀⁻¹ s⁻¹ x) W (s) ds) y (x, h_c) dx` equals
`∫_{U_c \ R(F_∞)} W (s) y (s g₀, h_c) ds`. -/
lemma integral_classCutoff_integral_mul [WeilData E]
    (h : S.Fits V l kw Y η) [S.IsAdmissible] (c : S.Classes)
    {e : GInf E ε → ℂ} (he_cont : Continuous e) (he : Integrable e) (g₀ : GInf E ε)
    {y : New.G E ε → ℂ} (hy : V.IsForm e y)
    (hy_level : HasLevel y S.stdPrincipalLevel.toSubgroup)
    {W : Y.besselReal → ℂ} (hW : Measurable W)
    (hW_inv : ∀ (u : S.classUnipotent c) (s : Y.besselReal),
      W (h.classUnipotentToReal c u * s) = W s)
    (hW_int : Integrable
      (fun s : Y.besselReal ↦ (S.classCutoff c (h.realHomeomorph s)).toReal • W s) haar) :
    ∫ x : GInf E ε, (S.classCutoff c (h.realHomeomorph x)).toReal •
        (∫ s : Y.besselReal, e (g₀⁻¹ * s.1⁻¹ * x) * W s ∂haar) * y (x, h.classPoint c) =
      ∫ s : Y.besselReal, (S.classCutoff c (h.realHomeomorph s)).toReal •
        (W s * y (s * g₀, h.classPoint c)) ∂haar := by
  let F (p : Y.besselReal × GInf E ε) : ℂ :=
    W p.1 * (e (g₀⁻¹ * p.1.1⁻¹ * p.2) * y (p.2, h.classPoint c))
  have hy_cont : Continuous y := hy.continuous
  have hF_inv (u : S.classUnipotent c) (s : Y.besselReal) (x : GInf E ε) :
      F (h.classUnipotentToReal c u * s, h.classUnipotentToReal c u * x) = F (s, x) := by
    obtain ⟨k, hk, h_eq⟩ := h.exists_ratEquiv_mul_classPoint u
    have hy_inv : y (h.classUnipotentToReal c u * x, h.classPoint c) = y (x, h.classPoint c) := by
      rw [← hy_level k hk, ← h_eq, hy.rat_mul _ (h.ratEquiv u).2]
    simp [F, hW_inv, hy_inv, mul_assoc]
  -- All converges: `y` is bounded, `e` is integrable, and `W` is integrable over `U_c \ R(F_∞)`.
  have hF_int : Integrable (fun p ↦
      (S.classCutoff c (h.realHomeomorph p.1)).toReal • F p) (haar.prod volume) := by
    obtain ⟨C, hC⟩ := hy.bounded
    have hy_meas : AEStronglyMeasurable
        (fun p : Y.besselReal × GInf E ε ↦ y (p.2, h.classPoint c)) (haar.prod volume) := by
      fun_prop
    simpa only [F, smul_mul_assoc, mul_assoc] using
      (integrable_mul_comp_inv_mul hW_int he g₀⁻¹).mul_bdd hy_meas (.of_forall fun p ↦ hC _)
  -- The kernel `e` reproduces `y`.
  have h_fix (s : Y.besselReal) : ∫ x : GInf E ε, F (s, x) = W s * y (s * g₀, h.classPoint c) := by
    rw [← congrFun (hy.realConv_eq he) (s * g₀, h.classPoint c), realConv, ← integral_const_mul,
      ← integral_mul_left_eq_self _ (s * g₀ : GInf E ε)]
    simp [F, mul_assoc]
  have h_cutoff_meas : Measurable (fun x : GInf E ε ↦ S.classCutoff c (h.realHomeomorph x)) := by
    fun_prop
  have hF_meas : Measurable (fun p : Y.besselReal × GInf E ε ↦
      W p.1 * (e (g₀⁻¹ * p.1.1⁻¹ * p.2) * y (p.2, h.classPoint c))) := by
    fun_prop
  -- Elaborate the swap with every implicit pinned and no expected type.
  have h_swap := integral_cutoff_swap (G := GInf E ε) (Λ := S.classUnipotent c)
      (R := Y.besselReal) (β := fun x ↦ S.classCutoff c (h.realHomeomorph x)) (F := F)
      volume haar (h.classUnipotentToReal c) h_cutoff_meas
      (h.tsum_classCutoff_realHomeomorph c) hF_meas hF_inv hF_int
  calc _ = ∫ x, (S.classCutoff c (h.realHomeomorph x)).toReal • ∫ s, F (s, x) ∂haar := by
        simp only [F, smul_mul_assoc, ← integral_mul_const, mul_assoc, mul_left_comm (W _)]
    _ = ∫ s, (S.classCutoff c (h.realHomeomorph s.1)).toReal • (∫ x, F (s, x)) ∂haar := h_swap
    _ = _ := by simp only [h_fix]

/-! ### The period, class by class -/

/-- The finite part of a point of the unipotent group of `Y`, in the lattice basis of `S`, lies in
the Bessel unipotent group `besselU`. -/
lemma adelicToFin_adelicEquiv_mem_besselU (h : S.Fits V l kw Y η) {u : New.G E ε}
    (hu : u ∈ Y.unipotent) : S.adelicToFin (h.adelicEquiv u) ∈ besselU :=
  toLatticeBasis_mem_besselU.mpr ((h.mem_unipotent_iff_mem_besselU.mp hu).map_mem_agreeWithOneOn _)

/-- Suppose `V` fits `S` (`h`). Let `k` be a point of `Y.besselFin` that lies in the principal level
`S.stdPrincipalLevel`. Then `(1, k) = u * Y.inclX (1, a)` for some `a` in the level `S.sourceLevel`
and some `u` in the unipotent subgroup `Y.unipotent` of the grading with `h.besselChar u = 1`. -/
lemma exists_eq_unipotent_mul_inclX (h : S.Fits V l kw Y η) [S.IsAdmissible]
    {k : Gf E 𝔰.BesselIndex} (hk : k ∈ Y.besselFin) (hk_level : k ∈ S.stdPrincipalLevel) :
    ∃ u ∈ Y.unipotent, ∃ a ∈ S.sourceLevel,
      h.besselChar u = 1 ∧ ((1, k) : New.G E ε) = u * Y.inclX (1, a) := by
  -- Take the finite parts of the two factors of `(1, k)` in `R = U ⋊ H`.
  let a : Gf E 𝔰.κ := (Y.leviPart ⟨(1, k), hk⟩).2
  let u : New.G E ε := (1, k * (Y.inclXFin a)⁻¹)
  have hu : u ∈ Y.unipotent := by
    have h_snd : (Y.inclX (Y.leviPart ⟨(1, k), hk⟩)).2 = Y.inclXFin a :=
      (congrArg Prod.snd (Y.inclX_mk_one_snd _)).symm
    simpa [h_snd] using Y.mk_one_snd_mem_unipotent (Y.mul_inv_inclX_leviPart_mem ⟨(1, k), hk⟩)
  have hu_conj : h.finiteEquiv u.2 ∈ besselU := by
    rw [finiteEquiv_eq_conj_adelicToFin]
    -- The group `besselS`, which contains the image of `η⁻¹`, normalizes `besselU`.
    simpa using (besselS_le_normalizer_besselU (mem_partialUnitriangularGroup_of_mem_floorGroup
      (inclHFin_mem_besselH η⁻¹)) _).1 (h.adelicToFin_adelicEquiv_mem_besselU hu)
  have hk' : h.finiteEquiv u.2 * S.inclHFin a ∈ S.principalLevel := by
    simpa [u, finiteEquiv_inclXFin] using h.mem_stdPrincipalLevel_iff.mp hk_level
  -- The factor in `H` of an element of the level lies in the level, and then so does `u`.
  have ha : S.inclHFin a ∈ S.principalLevel := by
    rw [principalLevel_eq_unitaryLevel] at hk' ⊢
    exact mem_unitaryLevel_of_besselU_mul hu_conj (inclHFin_mem_besselH a) hk'
  have h_char : S.unipotentChar (S.adelicToFin (h.adelicEquiv u)) = S.unipotentChar 1 :=
    unipotentChar_eq_of_mem_principalLevel (one_mem _)
      (h.adelicToFin_adelicEquiv_mem_besselU hu) η <| by
      rw [← finiteEquiv_eq_conj_adelicToFin]
      simpa using mul_mem hk' (inv_mem ha)
  refine ⟨u, hu, a, IsAdmissible.sourceLevel_eq.ge ha, ?_, by simp [u, Y.inclX_inr]⟩
  -- The real part of `u` is trivial, so the adelic character at `u` is the finite character.
  have h_real : S.adelicToInf (h.adelicEquiv u) = 1 := by
    simpa [u] using (h.realHomeomorph_mul u 1).symm
  have h_quot : h.besselChar u / S.unipotentChar (S.adelicToFin (h.adelicEquiv u)) = 1 := by
    rw [besselChar, ← S.prod_wave_simpleRootSum_adelicToInf, h_real]
    simp [simpleRootSum_eq_zero_of_mem_besselH (one_mem _), wave]
  rwa [h_char, unipotentChar_one, div_one] at h_quot

/-- Suppose `V` fits `S` (`h`), `S` is admissible and `ȷ c = -(M ϖ)⁻¹`, with `ȷ = WeilData.j`,
`c = Y.genericConst`, `M = S.M`, `ϖ = S.deltaE`. Let `t` be a linear functional and `ψ` an algebraic
form fixed by `S.sourceLevel`. Let `𝒲 = Y.sourceFn t (algFormRep kw 0 η ψ)`, built from the
translate of `ψ` by `η`. Then `𝒲 (r * Y.besselProdEquiv (1, k)) = 𝒲 (r)` for `r` in `Y.besselGroup`
and `k` in `Y.besselFin` lying in the principal level `S.stdPrincipalLevel`. -/
lemma sourceFn_mul_of_mem_stdPrincipalLevel [WeilData E] (h : S.Fits V l kw Y η) [S.IsAdmissible]
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹)
    (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ)
    (ψ : levelSpace (algFormRep kw 0) S.sourceLevel) (r : Y.besselGroup) {k : Y.besselFin}
    (hk : (k : Gf E 𝔰.BesselIndex) ∈ S.stdPrincipalLevel) :
    Y.sourceFn t (algFormRep kw 0 η ψ.1) (r * Y.besselProdEquiv (1, k)) =
      Y.sourceFn t (algFormRep kw 0 η ψ.1) r := by
  obtain ⟨u, hu, a, ha, h_char, h_eq⟩ := h.exists_eq_unipotent_mul_inclX k.2 hk
  let u' : Y.besselGroup := ⟨u, Y.unipotent_le_besselGroup hu⟩
  have h_split : Y.besselProdEquiv (1, k) = u' * ⟨_, Y.inclX_mem_besselGroup (1, a)⟩ :=
    Subtype.ext h_eq
  have h_fix : algFormRep kw 0 a (algFormRep kw 0 η ψ.1) = algFormRep kw 0 η ψ.1 := by
    have h_level : algFormRep kw 0 a ψ.1 = ψ.1 := by simpa using ψ.2 ⟨a, ha⟩
    rw [← Module.End.mul_apply, ← map_mul, ← (h.central a).eq, map_mul, Module.End.mul_apply,
      h_level]
  rw [h_split, ← mul_assoc, Y.sourceFn_mul_inclX, h_fix,
    h.sourceFn_eq_besselChar_mul hj_genericConst, h.sourceFn_eq_besselChar_mul hj_genericConst,
    map_mul, (Y.leviPart_eq_one_iff (r := u')).mpr hu, mul_one,
    Subgroup.coe_mul, h.besselChar_mul r.2 u'.2, h_char, mul_one]

/-- Suppose `V` fits `S` (`h`) and `S` is admissible. Every point `r` of the Bessel group
`Y.besselGroup` can be moved by a rational point `γ` of `Y.ratBessel` so that the finite part of
`γ * r` lies in `h_c J` for some `c` in `S.Classes`. -/
lemma exists_ratBessel_mul_mem_coset (h : S.Fits V l kw Y η) [S.IsAdmissible] (r : Y.besselGroup) :
    ∃ γ ∈ Y.ratBessel, ∃ c : S.Classes,
      (h.classPoint c)⁻¹ * (γ * r : New.G E ε).snd ∈ S.stdPrincipalLevel := by
  -- Write `r = n a` and `a_fin η = δ c k` with `δ` rational, `c` a class and `k` in the level of
  -- the source forms, and approximate `n` by a rational unipotent `u`. Then `γ = δ⁻¹ u⁻¹` serves.
  let a : New.G E (1 : 𝔰.κ → ℤˣ) := Y.leviPart r
  let n : New.G E ε := r * (Y.inclX a)⁻¹
  obtain ⟨c, δ, k, h_dec⟩ : ∃ (c : S.Classes) (δ : U (stdSpace E 𝔰.κ).J) (k : S.sourceLevel),
      a.2 * η = stdEmbFin δ * c.out * k :=
    exists_eq_map_mul_rep_mul stdEmbFin S.sourceLevel (fun c ↦ c.out_eq) _
  let err (u : S.G E) := (S.inclHFin (a.2 * η))⁻¹ *
    ((S.adelicToFin (h.adelicEquiv n))⁻¹ * S.ratToFin u) * S.inclHFin (a.2 * η)
  obtain ⟨u, hu, h_approx⟩ : ∃ u ∈ besselU, err u ∈ S.principalLevel := exists_besselU_approx
    (h.adelicToFin_adelicEquiv_mem_besselU (Y.mul_inv_inclX_leviPart_mem r)) _
  let δ' : New.G E (1 : 𝔰.κ → ℤˣ) := (stdSpace E 𝔰.κ).ratEmbed δ⁻¹
  have hδ'_fin : δ'.2 = (stdEmbFin δ)⁻¹ := map_inv stdEmbFin δ
  have hu_rat : (h.ratEquiv u⁻¹ : New.G E ε) ∈ Y.ratBessel := mem_inf.mpr
    ⟨(h.ratEquiv u⁻¹).2, Y.unipotent_le_besselGroup (h.ratEquiv_mem_unipotent (inv_mem hu))⟩
  refine ⟨Y.inclX δ' * h.ratEquiv u⁻¹, mul_mem (Y.inclX_mem_ratBessel ⟨δ⁻¹, rfl⟩) hu_rat, c, ?_⟩
  -- Seen from the class `c`, the moved point is `k` divided by the error of the approximation.
  have h_eq : (S.classRep c)⁻¹ * (S.inclHFin η *
      h.finiteEquiv (Y.inclX δ' * h.ratEquiv u⁻¹ * (n * Y.inclX a)).2) =
      S.inclHFin k * (err u)⁻¹ := by
    simp only [finiteEquiv_eq_conj_adelicToFin, map_mul h.adelicEquiv, map_mul S.adelicToFin,
      adelicEquiv_ratEquiv]
    simp [err, adelicToFin_adelicEquiv_inclX, hδ'_fin, eq_mul_inv_of_mul_eq h_dec, ratToFin,
      mul_assoc]
  rw [inv_classPoint_mul_mem_iff, ← inv_mul_cancel_right r.1 (Y.inclX a), h_eq]
  exact mul_mem (IsAdmissible.sourceLevel_eq.le k.2) (inv_mem h_approx)

/-- Let `c`, `d` be classes, `J = S.stdPrincipalLevel` the principal level, and
`U_c = S.classUnipotent c`. Suppose the finite part of `g` lies in `h.classPoint d * J`, `γ` is in
`Y.ratBessel`, and the finite part of `γ g` lies in `h.classPoint c * J`. Then `c = d` and
`γ = h.ratEquiv u` for some `u` in `U_c`. -/
lemma eq_and_exists_classUnipotent_of_mem_coset (h : S.Fits V l kw Y η) [S.IsAdmissible]
    {c d : S.Classes} {g γ : New.G E ε} (hg : (h.classPoint d)⁻¹ * g.2 ∈ S.stdPrincipalLevel)
    (hγ : γ ∈ Y.ratBessel) (hγg : (h.classPoint c)⁻¹ * (γ * g).2 ∈ S.stdPrincipalLevel) :
    c = d ∧ ∃ u : S.classUnipotent c, (h.ratEquiv u : New.G E ε) = γ := by
  obtain ⟨hγ_rat, hγ_bessel⟩ : γ ∈ V.Γ ∧ γ ∈ Y.besselGroup := mem_inf.mp hγ
  obtain ⟨σ, rfl⟩ : ∃ σ : S.G E, (h.ratEquiv σ : New.G E ε) = γ :=
    ⟨h.ratEquiv.symm ⟨γ, hγ_rat⟩, by simp⟩
  have h_mem_level : S.translateByClassReps c d σ ∈ S.principalLevel := by
    rw [inv_classPoint_mul_mem_iff] at hg hγg
    simpa [translateByClassReps, ratToFin, mul_assoc,
      h.finiteEquiv_eq_conj_adelicToFin (h.ratEquiv σ),
      adelicEquiv_ratEquiv] using mul_mem hγg (inv_mem hg)
  obtain ⟨hcd, hσ⟩ := eq_and_mem_classUnipotent_of_besselS
    (h.mem_besselS_of_ratEquiv_mem_besselGroup hγ_bessel) h_mem_level
  exact ⟨hcd, ⟨σ, hσ⟩, rfl⟩

variable [WeilData E]

open scoped Classical in
/-- The weight on `R(𝔸)` that is `β_c (r_∞)` if `r_fin` lies in `h_c J` and zero otherwise, where
`β_c` is the cutoff of the class `c`. -/
def classWeight (h : S.Fits V l kw Y η) (c : S.Classes) (r : Y.besselGroup) : ENNReal :=
  if (h.classPoint c)⁻¹ * (r : New.G E ε).2 ∈ S.stdPrincipalLevel then
    S.classCutoff c (h.realHomeomorph (r : New.G E ε).1)
  else
    0

/-- For each class `c`, the weight `h.classWeight c` on the Bessel group `Y.besselGroup` is a
measurable function. -/
@[fun_prop]
lemma measurable_classWeight (h : S.Fits V l kw Y η) [S.IsAdmissible] (c : S.Classes) :
    Measurable (h.classWeight c) :=
  .indicator (by fun_prop) S.stdPrincipalLevel.isOpen'.preimage_of_continuous.measurableSet

/-- Suppose `V` fits `S` (`h`). The sum over classes `c` of `h.classWeight c r` is a cutoff for the
action of `R(F) = Y.ratBessel` on `R(𝔸) = Y.besselGroup`: it is measurable and sums to 1 over each
`R(F)`-orbit. -/
lemma isCutoff_sum_classWeight (h : S.Fits V l kw Y η) [S.IsAdmissible] :
    IsCutoff (count : Measure (Y.ratBessel.subgroupOf Y.besselGroup))
      fun r : Y.besselGroup ↦ ∑ c : S.Classes, h.classWeight c r := by
  refine ⟨by fun_prop, fun r ↦ ?_⟩
  rw [lintegral_count]
  -- Move `r` into `G(F_∞) × h_d J`.
  wlog hr : ∃ d : S.Classes, (h.classPoint d)⁻¹ * (r : New.G E ε).2 ∈ S.stdPrincipalLevel
    generalizing r with h_moved
  · obtain ⟨γ, hγ, hγr⟩ := h.exists_ratBessel_mul_mem_coset r
    let γ' : Y.ratBessel.subgroupOf Y.besselGroup := ⟨⟨γ, (mem_inf.mp hγ).2⟩, hγ⟩
    rw [← (Equiv.mulRight γ').tsum_eq]
    simpa only [Equiv.coe_mulRight, mul_smul] using h_moved (γ' • r) hγr
  obtain ⟨d, hd⟩ := hr
  -- Only the class `d` and the elements of `U_d` contribute, and they give `∑_u β_d (u r_∞) = 1`.
  let ι (u : S.classUnipotent d) : Y.ratBessel.subgroupOf Y.besselGroup :=
    have hu := h.ratEquiv_classUnipotent_mem_besselGroup u
    ⟨⟨h.ratEquiv u, hu⟩, (h.ratEquiv u).2, hu⟩
  have hι : Injective ι := fun u u' h_eq ↦ Subtype.ext <| h.ratEquiv.injective <|
    Subtype.ext (congrArg (fun γ ↦ (γ.1 : New.G E ε)) h_eq)
  have h_ne (γ) (c : S.Classes) (hc : h.classWeight c (γ • r) ≠ 0) : c = d ∧ γ ∈ Set.range ι := by
    obtain ⟨rfl, u, hu⟩ := h.eq_and_exists_classUnipotent_of_mem_coset hd γ.2
      (by_contra fun h_not ↦ hc (ite_eq_right h_not))
    exact ⟨rfl, u, Subtype.ext (Subtype.ext hu)⟩
  have h_term (u : S.classUnipotent d) : h.classWeight d (ι u • r) =
      S.classCutoff d (h.realHomeomorph (h.classUnipotentToReal d u * (r : New.G E ε).1)) := by
    obtain ⟨k, hk, h_eq⟩ := h.exists_ratEquiv_mul_classPoint u
    have h_fin : (h.ratEquiv u : New.G E ε).2 * h.classPoint d = h.classPoint d * k :=
      congrArg Prod.snd (h_eq 1)
    have h_mem : (h.classPoint d)⁻¹ * ((h.ratEquiv u : New.G E ε).2 * (r : New.G E ε).2) ∈
        S.stdPrincipalLevel := by
      simpa [eq_mul_inv_of_mul_eq h_fin, mul_assoc] using mul_mem hk hd
    exact ite_eq_left h_mem
  calc ∑' γ : Y.ratBessel.subgroupOf Y.besselGroup, ∑ c, h.classWeight c (γ • r)
      = ∑' γ : Y.ratBessel.subgroupOf Y.besselGroup, h.classWeight d (γ • r) :=
        tsum_congr fun γ ↦ sum_eq_single d fun c hc ↦
          by_contra fun h_nonzero ↦ hc (h_ne γ c h_nonzero).1
    _ = ∑' u : S.classUnipotent d, h.classWeight d (ι u • r) :=
        (hι.tsum_eq fun γ hγ ↦ (h_ne γ d hγ).2).symm
    _ = 1 := by simp only [h_term, tsum_classCutoff_realHomeomorph]

/-- **The quotient `[R] / J'` is the disjoint union of the `U_c \ R(F_∞)`.** Suppose `V` fits the
admissible filling data `S`.

There is a constant `volJ' ≠ 0` such that, with `J' = R(𝔸_fin) ∩ J` and `R(𝔸_fin) = Y.besselFin`,
the following holds for every measurable function `F` on `R(𝔸)` that is left invariant under `R(F)`,
right invariant under `J'` and integrable over `[R]`. Each function `s ↦ F (s, h_c)` is integrable
over `U_c \ R(F_∞)`, and `∫_{[R]} F = volJ' ∑_c ∫_{U_c \ R(F_∞)} F (s, h_c) ds`. -/
theorem exists_integral_besselMeasure_eq_sum (h : S.Fits V l kw Y η) [S.IsAdmissible] :
    ∃ volJ' : ℝ, volJ' ≠ 0 ∧ ∀ {F : Y.besselGroup → ℂ}, Measurable F →
      (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft F →
      (∀ (r : Y.besselGroup) (k : Y.besselFin), (k : Gf E 𝔰.BesselIndex) ∈ S.stdPrincipalLevel →
        F (r * Y.besselProdEquiv (1, k)) = F r) →
      Integrable F Y.besselMeasure →
        (∀ c : S.Classes, Integrable (fun s : Y.besselReal ↦
          (S.classCutoff c (h.realHomeomorph s)).toReal • F (h.classSection c s)) haar) ∧
        ∫ r : Y.besselGroup, F r ∂Y.besselMeasure =
          volJ' * ∑ c : S.Classes, ∫ s : Y.besselReal,
            (S.classCutoff c (h.realHomeomorph s)).toReal • F (h.classSection c s) ∂haar := by
  -- Compute the integral over `[R]` with the cutoff `∑_c classWeight c`. The term of `c` lives on
  -- `R(F_∞) × h_c J'`, where `F` depends only on the real point.
  have : IsLevel S.stdPrincipalLevel.toSubgroup := ⟨levelOf_le_stdLevel, S.stdPrincipalLevel.isOpen⟩
  obtain ⟨volJ', h_vol, h_coset⟩ :=
    Y.exists_integral_eq_mul_integral_besselReal S.stdPrincipalLevel.toSubgroup
  refine ⟨volJ', h_vol, fun {F} hF hF_rat hF_level hF_int ↦ ?_⟩
  let Φ (c : S.Classes) (s : Y.besselReal) : ℂ :=
    (S.classCutoff c (h.realHomeomorph s)).toReal • F (h.classSection c s)
  have h_cut : IsCutoff (count : Measure (Y.ratBessel.subgroupOf Y.besselGroup))
      fun r : Y.besselGroup ↦ ∑ c : S.Classes, h.classWeight c r := h.isCutoff_sum_classWeight
  have h_inv (γ : Y.ratBessel.subgroupOf Y.besselGroup) (r : Y.besselGroup) : F (γ • r) = F r :=
    hF_rat γ γ.2 r
  have h_fin : ∀ᵐ r : Y.besselGroup ∂haar, ∑ c, h.classWeight c r < ⊤ := h_cut.ae_cutoff_lt_top
  have h_int (c : S.Classes) : Integrable (fun r ↦ (h.classWeight c r).toReal • F r) haar := by
    have h_sum : Integrable (fun r ↦ (∑ c, h.classWeight c r).toReal • F r) haar :=
      (h_cut.integrable_orbitMeasure_iff h_inv hF).mp hF_int
    refine h_sum.mono (by fun_prop) (h_fin.mono fun r hr ↦ ?_)
    simp only [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    gcongr
    exacts [hr.ne, Finset.single_le_sum (f := fun c ↦ h.classWeight c r) (by simp) (by simp)]
  have h_prod (c : S.Classes) (s : Y.besselReal) (k : Y.besselFin) :
      (h.classWeight c (h.classSection c s * Y.besselProdEquiv (1, k))).toReal •
          F (h.classSection c s * Y.besselProdEquiv (1, k)) =
        Φ c s * (S.stdPrincipalLevel.toSubgroup : Set (Gf E 𝔰.BesselIndex)).indicator 1 k.1 := by
    by_cases hk : k.1 ∈ S.stdPrincipalLevel
    · rw [hF_level _ k hk]
      simp [Φ, classWeight, classSection, Grading.besselProdEquiv, hk]
    · simp [classWeight, classSection, Grading.besselProdEquiv, hk]
  have h_class (c : S.Classes) : Integrable (Φ c) haar ∧
      ∫ r, (h.classWeight c r).toReal • F r ∂haar = volJ' * ∫ s, Φ c s ∂haar :=
    h_coset ⟨h.classPoint c, h.classPoint_mem_besselFin c⟩ (fun s k ↦ by
      simpa only [classSection, ← map_mul, Prod.mk_mul_mk, mul_one] using h_prod c s k) (h_int c)
  refine ⟨fun c ↦ (h_class c).1, ?_⟩
  calc ∫ r, F r ∂Y.besselMeasure
      = ∫ r, (∑ c, h.classWeight c r).toReal • F r ∂haar := h_cut.integral_orbitMeasure h_inv
    _ = ∫ r, ∑ c, (h.classWeight c r).toReal • F r ∂haar := by
        refine integral_congr_ae (h_fin.mono fun r hr ↦ ?_)
        simp only [ENNReal.toReal_sum fun c hc ↦ (ENNReal.sum_lt_top.mp hr c hc).ne,
          Finset.sum_smul]
    _ = ∑ c, ∫ r, (h.classWeight c r).toReal • F r ∂haar :=
        integral_finsetSum _ fun c _ ↦ h_int c
    _ = _ := by simp only [fun c ↦ (h_class c).2, Finset.mul_sum, Φ]

/-! ### The series represents the period -/

omit [WeilData E] in
/-- The coordinate `(c, i)` of a source form `ψ` is the `i`-th coordinate of its value at the
representative of the class `c`. -/
lemma sourceFormCoords_apply (h : S.Fits V l kw Y η)
    (ψ : levelSpace (algFormRep kw 0) S.sourceLevel) (c : S.Classes) (i : S.BesselCoord) :
    h.sourceFormCoords ψ (c, i) =
      h.weylBesselEquiv ((ψ : AlgForm (E := E) 𝔰.κ kw 0).val c.out) i :=
  rfl

/-- **The Poincaré series represents a Bessel period.** Suppose `V` with the grading `Y` fits the
admissible filling data `S`: the type, the indexing and the lattice of `V` agree with those of `S`,
up to the central element `η` of `H(𝔸_fin)`. Let `ȷ Y.genericConst = -(M ϖ)⁻¹`, with
`ȷ = WeilData.j`, `M = S.M` and `ϖ = S.deltaE`, so that the character of the filling data is `ψ_U`.
There are a real point `g₀` and a linear form `t` with `∫_{[G]} y · 𝒫 ψ = ∫_{[R]} 𝒲 (r) y (r g₀) dr`
for every source form `ψ` and every form `y` of the conjugate type and principal level. Here `𝒫 ψ`
is the series over `G(F)` of the Bessel function, with coefficients the values
`h.sourceFormCoords ψ` of `ψ` at the class representatives, and `𝒲` is `sourceFn t` of the translate
of `ψ` by `η`. -/
theorem exists_integral_poincareSeries_eq_period (h : S.Fits V l kw Y η) [S.IsAdmissible]
    (hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹) :
    ∃ (g₀ : GInf E ε) (t : (WeylIndex 𝔰.κ kw → ℂ) →ₗ[ℂ] ℂ),
      ∀ (ψ : levelSpace (algFormRep kw 0) S.sourceLevel) {y : New.G E ε → ℂ},
        V.IsForm (star (typeKernel l ε)) y → HasLevel y S.stdPrincipalLevel.toSubgroup →
        ∫ x : New.G E ε, (y * h.poincareSeries (h.sourceFormCoords ψ)) x ∂V.Γ.quotMeasure =
          ∫ r : Y.besselGroup, Y.sourceFn t (algFormRep kw 0 η ψ.1) r *
            y (r.1 * (g₀, 1)) ∂Y.besselMeasure := by
  -- Both sides are multiples of `∑_c ∫_{U_c \ R(F_∞)} 𝒲 (s, h_c) y (s g₀, h_c) ds`; the ratio of
  -- the two factors goes into the linear form.
  obtain ⟨g₀, t, h_bessel⟩ := h.exists_dotProduct_besselFn_eq_integral hj_genericConst
  obtain ⟨volJ', h_vol, h_classes⟩ := h.exists_integral_besselMeasure_eq_sum
  let volJ : ℝ := volume.real S.stdPrincipalLevel.carrier
  refine ⟨g₀, (volJ / volJ' : ℂ) • t, fun ψ y hy hy_level ↦ ?_⟩
  let W : Y.besselGroup → ℂ := Y.sourceFn t (algFormRep kw 0 η ψ.1)
  have hW : Y.IsEquivariant W := Y.isEquivariant_sourceFn (odd_two_mul_add_one _) _ _
  have hW_cont : Continuous W := hW.continuous
  have hy_cont : Continuous y := hy.continuous
  have hW_rat : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft W :=
    fun γ hγ ↦ hW.rat_mul γ (mem_subgroupOf.mp hγ).1
  have hW_level (r) (k : Y.besselFin) (hk : k.1 ∈ S.stdPrincipalLevel) :
      W (r * Y.besselProdEquiv (1, k)) = W r :=
    h.sourceFn_mul_of_mem_stdPrincipalLevel hj_genericConst t ψ r hk
  -- The function `𝒲` is integrable over each `U_c \ R(F_∞)`, since `[R]` is compact.
  obtain ⟨hW_int, -⟩ := h_classes hW_cont.measurable hW_rat hW_level
    (integrable_of_isCocompact Y.isCocompact_ratBessel hW_cont hW_rat)
  have hW_inv (c : S.Classes) (u : S.classUnipotent c) (s : Y.besselReal) :
      W (h.classSection c (h.classUnipotentToReal c u * s)) = W (h.classSection c s) := by
    obtain ⟨k, hk, h_eq⟩ := h.exists_ratEquiv_mul_classPoint u
    let γ : Y.besselGroup := ⟨h.ratEquiv u, h.ratEquiv_classUnipotent_mem_besselGroup u⟩
    have h_move : γ * h.classSection c s = h.classSection c (h.classUnipotentToReal c u * s) *
        Y.besselProdEquiv (1, k) := Subtype.ext (h_eq s)
    rw [← hW_level _ k hk, ← h_move, hW.rat_mul γ (h.ratEquiv u).2]
  -- The period integrates a function `F` on `[R]` that is right invariant under `J'`.
  let F (r : Y.besselGroup) : ℂ := W r * y (r.1 * (g₀, 1))
  have hF_rat : (Y.ratBessel.subgroupOf Y.besselGroup).FixesLeft F := fun γ hγ r ↦ by
    simp [F, hW_rat γ hγ r, mul_assoc, hy.rat_mul _ (mem_subgroupOf.mp hγ).1]
  have hF_level (r) (k : Y.besselFin) (hk : k.1 ∈ S.stdPrincipalLevel) :
      F (r * Y.besselProdEquiv (1, k)) = F r := by
    simp only [F, hW_level r k hk, ← hy_level k hk (r.1 * (g₀, 1))]
    simp [Grading.besselProdEquiv, mul_assoc]
  obtain ⟨-, h_period⟩ :=
    h_classes (by fun_prop) hF_rat hF_level (hW.integrable_mul hy.toIsAutomorphic (g₀, 1))
  calc _ = (volJ : ℂ) * ∑ c, ∫ x, (S.classCutoff c (h.realHomeomorph x)).toReal •
          (∫ s : Y.besselReal, conj (typeKernel l ε (g₀⁻¹ * s.1⁻¹ * x)) *
            W (h.classSection c s) ∂haar) * y (x, h.classPoint c) := by
        simpa only [W, ← h_bessel, dotProduct, sourceFormCoords_apply, Pi.mul_apply] using
          integral_mul_poincareSeries_eq_sum_classes (X := h) (h.sourceFormCoords ψ) hy hy_level
    _ = (volJ : ℂ) * ∑ c, ∫ s : Y.besselReal, (S.classCutoff c (h.realHomeomorph s)).toReal •
          (W (h.classSection c s) * y (s * g₀, h.classPoint c)) ∂haar := by
        congr 2 with c
        exact h.integral_classCutoff_integral_mul c h.isIdempotentKernel.continuous.star
          ((starL' ℝ).integrable_comp_iff.2 h.isIdempotentKernel.integrable) g₀ hy hy_level
          (by unfold classSection; fun_prop) (hW_inv c) (hW_int c)
    _ = (volJ / volJ' : ℂ) * ∫ r : Y.besselGroup, F r ∂Y.besselMeasure := by
        simp [h_period, ← mul_assoc, h_vol, F, classSection, Grading.besselProdEquiv]
    _ = _ := by simp only [F, W, Grading.sourceFn_smul_left, mul_assoc, integral_const_mul]

end New.Filling.Fits

end Fits

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- Let `D` be admissible data for the parameters `P`. They give the CM field `D.E`, the hermitian
spaces `X₀` and `Y₀`, the source forms and the filling data `D.filling` with their Bessel function.
For a real point `g` of the unitary group of `Y₀` and a linear form `t` on the space of values of
the source forms, `D.poincareAt g t φ` is the form on `Y₀` of the chosen type and level whose
Petersson product with every such form is the Bessel period of the source form `φ` (Riesz
representation). There are `g` and `t` such that, for every `φ`, it is the Poincaré series of the
Bessel function with the coefficients `D.sourceFormCoords φ`: the values at the class
representatives of the translate of `φ` by the central element `D.latticeScale 0`, in the
coordinates of the Bessel function. -/
theorem exists_poincareAt_eq_poincareMap_comp :
    ∃ (g : GInf D.E (D.signsY 0)) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ),
      D.poincareAt g t = D.filling_fits.poincareMap ∘ₗ D.sourceFormCoords.toLinearMap := by
  -- Both forms have the same inner product, the Bessel period, with every form `y`.
  have hj_genericConst : WeilData.j * (D.gradingY 0).genericConst =
      -(D.filling.M * D.filling.deltaE : D.E)⁻¹ := by
    have hj_ne_zero : (WeilData.j : D.E) ≠ 0 := WeilData.j_ne_zero
    simp [gradingY, filling, M, field]
  obtain ⟨g, t, h_period⟩ :=
    D.filling_fits.exists_integral_poincareSeries_eq_period hj_genericConst
  refine ⟨g, t, LinearMap.ext fun φ ↦ ext_inner_left ℂ fun y ↦ ?_⟩
  -- `D.sourceFormCoords φ` are the coordinates of the translate `ψ` of `φ` by the central element
  -- `D.latticeScale 0`; translating back by its inverse gives `φ`.
  let ψ : D.SourceForm := D.centralRep (D.latticeScale 0) φ
  have h_back : algFormRep D.columnCount 0 (scalarFin (D.X 0) (D.latticeScale 0))⁻¹ ψ.1 = φ.1 :=
    (algFormRep D.columnCount 0).inv_self_apply _ φ.1
  let f : New.G D.E (D.signsY 0) → ℂ := y.1
  have hf_form : (D.spaceY 0).IsForm (typeKernel D.paramW (D.signsY 0)) f := y.1.2
  have hf_level : HasLevel (star f) D.filling.stdPrincipalLevel.toSubgroup := by
    intro k hk x
    have h_fix : f (x * (1, k)) = f x :=
      (congrFun (congrArg Subtype.val (y.2 ⟨k, hk⟩)) x).trans (by simp [f])
    exact congrArg star h_fix
  calc inner ℂ y (D.poincareAt g t φ)
      = ∫ r : (D.gradingY 0).besselGroup, (D.gradingY 0).sourceFn t φ.1 r *
          star f (r.1 * (g, 1)) ∂(D.gradingY 0).besselMeasure := D.inner_poincareAt g t φ y
    _ = ∫ x : New.G D.E (D.signsY 0), (star f *
          D.filling_fits.poincareSeries (D.sourceFormCoords φ)) x
          ∂(D.spaceY 0).Γ.quotMeasure := by
        rw [← h_back]
        exact (h_period ψ hf_form.conj hf_level).symm
    _ = inner ℂ y (D.filling_fits.poincareMap (D.sourceFormCoords φ)) := by
        rw [← D.filling_fits.coe_poincareMap]
        rfl

/-- A chosen real point `g` at which, for a suitable linear form `t`, the form `D.poincareAt g t φ`
that represents the Bessel period of every source form `φ` is the Poincaré series of the Bessel
function. -/
def besselPoint : GInf D.E (D.signsY 0) := D.exists_poincareAt_eq_poincareMap_comp.choose

/-- A chosen linear form for which, at the point `D.besselPoint`, the Bessel period is represented
by the Poincaré series. -/
def besselForm : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ :=
  D.exists_poincareAt_eq_poincareMap_comp.choose_spec.choose

/-- The Poincaré map at the chosen point `besselPoint` and linear form `besselForm`: it sends a
source form to the form on `Y₀` that represents its Bessel period, which for this choice is the
Poincaré series of the Bessel function. -/
def poincare : D.SourceForm →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
  D.poincareAt D.besselPoint D.besselForm

/-- The Poincaré map sends a source form `φ` to the Poincaré series of the Bessel function with the
coefficients `D.sourceFormCoords φ`, the values at the class representatives of the central
translate of `φ` by `D.latticeScale 0`. -/
theorem poincare_eq_poincareMap_comp :
    D.poincare = D.filling_fits.poincareMap ∘ₗ D.sourceFormCoords.toLinearMap :=
  D.exists_poincareAt_eq_poincareMap_comp.choose_spec.choose_spec

end New.Data

end

end GrhPort6
