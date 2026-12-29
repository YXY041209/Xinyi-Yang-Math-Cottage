module

public import GrhPort.G622_9
public import GrhPort.G704_11
public import GrhPort.G441_8
public import GrhPort.G482_10
public import GrhPort.G666_9
public import GrhPort.G404_7
public import GrhPort.G389_6
public import GrhPort.G675_8
public import GrhPort.G550_3
public import GrhPort.G631_7

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Determinant.AuxiliaryForms.PathData
section GrhPort0

/-!
# Moduli, spaces, moves, path data and periods on the two grids

This file sets up the two grids of hermitian spaces attached to admissible data `D` and an `m`-fold
twist `ϑ`. A node is a triple `(z, a, b)`: the space `Y^a_b` for `z = false` and `Ỹ^b_a` for
`z = true`. The element `ϖ = π_M = New.Data.piM`, of norm `M`, generates the product of the chosen
places, and Q is the product of the places of `ϑ`. This file defines the moduli of the grids, the
spaces, characters, levels and moves at the nodes and edges, then functions on tuples of matrices
and the periods formed with them.

## Main definitions and results

* `New.Data.gridModulus`: the modulus `𝔪 = 𝔟 Q` with `𝔟 = ϖ ^ D.natB`. For the twist `1` it is `𝔟`
  (`New.Data.gridModulus_one_ideal`).
* `New.Data.liftMove`, `New.Data.transposedMove`: the theta lift `(a, b) → (a + 1, b)` and the
  transposed lift `(a, b + 1) → (a, b)` with a single matrix as finite datum.
* `New.Data.IsPathDatum`: functions of a matrix per edge of a path that are equivariant at the inner
  nodes and under the level `𝔟` at `Ỹ^m_0`, vanish unless the vertical edges (those whose character
  carries the twist) carry split injective matrices, and take sums of few roots of unity as values.
* `New.Data.gridPeriod`, `New.Data.IsProportional`: the period of path data, and the relation
  `Ψ ∝ Ξ`.

Notions from other files:
* `New.Modulus`: a nonzero ideal of O_E prime to its complex conjugate.
* `New.Data.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `New.Data.GridIndex`, `New.Data.gridSigns`, `New.Data.gridParam`: the index set of a basis, the
  signs of the hermitian form and twice the parameter of the type at a node with an offset o; the
  grids have o = 0.
* `New.Exchange.IsEdgeFamily`: a family of characters over two pairs of conjugate cuspidal types
  which, with a polynomial, form an edge for the real Weil representation.
-/

noncomputable section

namespace New.Data

/-!
## The moduli and levels of the grids

* `New.Data.triangleModulus`: the modulus of the transposed lifts between the nodes `(0, b)`, whose
  datum is the indicator of an inclusion matrix: `𝔪₀ = ϖ Q` in grid `Y` and `𝔟 = ϖ ^ D.natB` in
  grid `Ỹ`. It divides the grid modulus (`New.Data.gridModulus_ideal_le_triangleModulus_ideal`).
-/

section GridModuli

open Ideal Quotient

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist)

/-- `D.natB` is nonzero. -/
instance instNeZeroNatB : NeZero D.natB := .of_pos D.nat_le_of_hasLogBound

/-- The element `ϖ ^ D.natB` of the ring of integers of `E`, with `ϖ = D.piM` the generator of
the product of the chosen places. -/
abbrev gridLevelGen : NumberField.RingOfIntegers D.E := D.piM ^ D.natB

/-- The modulus `ϖ^{natB} Q` of the twist `ϑ`: the product of the chosen places to the power
`D.natB`, times the product of the places of `ϑ`. -/
abbrev gridModulus : Modulus D.E := D.twistModulus ϑ D.natB

lemma gridModulus_one_ideal : (D.gridModulus 1).ideal = span {D.gridLevelGen} := by
  -- the trivial twist has no places, so its modulus is the untwisted one
  rw [show (D.gridModulus 1).ideal = (D.untwistedModulus D.natB).ideal by rfl',
    D.ideal_untwistedModulus_eq_span]

/-- The twist whose places divide `New.Data.triangleModulus`: `ϑ` in the grid `false`, the trivial
twist in the grid `true`. -/
abbrev triangleTwist (ϑ : D.MFoldTwist) : Bool → D.MFoldTwist
  | false => ϑ
  | true => 1

variable (D) in
/-- The exponent of the chosen places in `New.Data.triangleModulus`: `1` in the grid `false`,
`D.natB` in the grid `true`. -/
abbrev triangleExponent : Bool → ℕ
  | false => 1
  | true => D.natB

/-- The exponent `D.triangleExponent z` is nonzero in both grids. -/
instance instNeZeroTriangleExponent (z : Bool) : NeZero (D.triangleExponent z) := by
  cases z <;> infer_instance

/-- The modulus at the nodes `(0, b)` of grid `z` (the triangle of that grid), used for the
transposed lifts `New.Data.pointTransposedLift` between them: `𝔪₀ = ϖ Q`, with `Q` the product of
the places of `ϑ`, if `z` is false, and `𝔟 = ϖ ^ D.natB` if `z` is true. Here `ϖ = D.piM`. -/
abbrev triangleModulus (z : Bool) (ϑ : D.MFoldTwist) : Modulus D.E :=
  D.twistModulus (triangleTwist ϑ z) (D.triangleExponent z)

lemma triangleModulus_false : triangleModulus false ϑ = D.twistModulus ϑ 1 := rfl

lemma triangleModulus_true : triangleModulus true ϑ = D.gridModulus 1 := rfl

/-- Let `ϑ` be an `m`-fold twist, `Q` the product of its places, `ϖ = D.piM` the generator of the
product of the chosen places, and `b = D.natB ≥ 1`. The triangle modulus of grid `z`, which is
`ϖ Q` for `z = false` (grid `Y`) and `ϖ ^ b` for `z = true` (grid `Ỹ`), divides the grid modulus
`ϖ ^ b Q`; this is stated as an inclusion of ideals. -/
lemma gridModulus_ideal_le_triangleModulus_ideal (ϑ : D.MFoldTwist) (z : Bool) :
    (gridModulus ϑ).ideal ≤ (triangleModulus z ϑ).ideal := by
  let M : Ideal (NumberField.RingOfIntegers D.E) :=
    ∏ i : (k : Fin 2) × D.ChosenPlace k, (D.chosenPlace i).asIdeal
  let Q : Ideal (NumberField.RingOfIntegers D.E) := ∏ w : ϑ.Q, w.val.asIdeal
  cases z with
  | false =>
    change M ^ D.natB * Q ≤ M ^ 1 * Q
    exact mul_mono_left (pow_le_pow_right NeZero.one_le)
  | true =>
    -- the trivial twist has no places, so its factor is the empty product `1`
    change M ^ D.natB * Q ≤ M ^ D.natB * 1
    rw [mul_one]
    exact Ideal.mul_le_left

/-- Reduction from the residue ring of `New.Data.gridModulus` = ϖ^b Q to that of
`New.Data.triangleModulus`, which is ϖQ for z false and ϖ^b for z true, with b = `D.natB`. -/
abbrev reduceToTriangle (z : Bool) :
    NumberField.RingOfIntegers D.E ⧸ (gridModulus ϑ).ideal →+*
      NumberField.RingOfIntegers D.E ⧸ (triangleModulus z ϑ).ideal :=
  factor (gridModulus_ideal_le_triangleModulus_ideal ϑ z)

lemma piM_dvd_gridLevelGen : D.piM ∣ D.gridLevelGen := by simp [NeZero.ne]

end GridModuli

/-!
## Spaces, characters, levels and moves of the two grids

The node `(false, a, b)` is `Y^a_b`, the node `(true, a, b)` is `Ỹ^b_a`, and `Y^0_j` is the space
`Y_j`. Throughout, `ϖ` generates the product of the chosen places, `𝔟 = ϖ ^ D.natB`, and Q is the
product of the places of the twist ϑ.
-/

section GridDefs

open Matrix Fintype Exchange Space

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist) {z : Bool} {i j a b : ℕ} (c : Bool)
  (l : ℕ) (n : Type) [Fintype n]

/-! ### Spaces, types, characters and levels -/

/-- The hermitian spaces at the nodes `(z, i, j)` with offset `o`: the triangles are `i = 0` and the
grids `o = 0`. For `o = 0` they are `Y_j` along the first column of grid `Y` and `Y₀` plus a line
at the corner of grid `Ỹ`. At `i = j = 0` offset `o` multiplies the space by `(-1) ^ o`. All other
spaces are orthogonal sums of lines with the signs `gridSigns`. -/
def gridSpace : ∀ (o : ℕ) (z : Bool) (i j : ℕ), Space D.E (D.GridIndex z i j) (D.gridSigns z o i j)
  | 0, true, 0, 0 =>
    ((D.spaceY 0).sum (signedSpace D.E 1)).reindex (Equiv.refl (D.Y 0 ⊕ Unit))
      D.gridSigns_true_zero.symm
  | 0, false, 0, j => D.spaceY j
  | o + 1, z, 0, 0 => (gridSpace o z 0 0).neg
  | o, z, i, j => signedSpace D.E (D.gridSigns z o i j)

/-- The pair of kernels of the types at a node: at `false` that of the parameter `gridParam` and at
`true` that of its negative. -/
def gridKernel (z : Bool) (i j : ℕ) : Bool → GInf D.E (D.gridSigns z 0 i j) → ℂ :=
  kernelPair (D.gridParam z 0 i j) (D.gridSigns z 0 i j)

/-- The forms of the kernel `gridKernel` at `true` at a node, that is of the parameter `-gridParam`:
conjugate forms in grid `Y`, and forms in grid `Ỹ`, whose `gridParam` carries the opposite sign. -/
abbrev GridForm (z : Bool) (a b : ℕ) : Type := (D.gridSpace 0 z a b).Form (D.gridKernel z a b true)

/-- The character of U(1)(𝔸) of an edge of index `l` at an end of index type `n`. Write
`μ = D.untwistedLiftChar (l + 1)`, so that `D.liftChar ξ (l + 1) = μ ξ` for a tame character `ξ`,
and `υ = WeilData.upsilonU1` for the splitting character restricted to the norm-one ideles. For a
vertical edge (`c = true`) the character is `μ ϑ ^ (l + 1) υ ^ ⌊card n / 2⌋`. For a horizontal edge
(`c = false`) it is `μ υ ^ ⌈card n / 2⌉`, without twist. -/
def gridChar : AutChar D.E :=
  D.liftChar (bif c then ϑ.pow (l + 1) else TameChar.one) (l + 1) *
    WeilData.upsilonU1 ^ ((card n + (!c).toNat) / 2)

lemma gridChar_true :
    gridChar ϑ true l n =
      D.liftChar (ϑ.pow (l + 1)) (l + 1) * WeilData.upsilonU1 ^ (card n / 2) :=
  rfl

lemma gridChar_false :
    gridChar ϑ false l n =
      D.liftChar .one (l + 1) * WeilData.upsilonU1 ^ ((card n + 1) / 2) :=
  rfl

/-- The tame part of `gridChar`: that of `liftChar` with the twist `ϑ ^ (l + 1)` if `c`, and with
the trivial twist otherwise. -/
abbrev gridTamePart : ∀ w : New.FinPlace D.E, MulChar (ResField w) ℂ :=
  D.liftTamePart (bif c then ϑ.pow (l + 1) else .one) (l + 1)

/-- The order of the general linear group of the node `(0, n)` modulo `triangleModulus z ϑ`. -/
abbrev triangleGLCard (z : Bool) (ϑ : D.MFoldTwist) (n : ℕ) : ℕ :=
  card (GL (D.GridIndex z 0 n) (D.triangleModulus z ϑ).ResidueRing)

/-- The nodes of the two grids: `(false, i, j)` is the space `Y^i_j` of grid `Y`, and
`(true, i, j)` is the space `Ỹ^j_i` of grid `Ỹ`. -/
abbrev GridNode : Type := Bool × ℕ × ℕ

/-- The index set of a node. -/
abbrev NodeIndex (p : GridNode) : Type := D.GridIndex p.1 p.2.1 p.2.2

/-- The level at node p, a subgroup of GL over the residue ring of 𝔪 = 𝔟Q: trivial at the nodes
(false, 0, b), that is at Y_b = Y^{0}_{b}, and the kernel of reduction modulo 𝔟 elsewhere. -/
def nodeLevel (p : GridNode) :
    Subgroup (GL (NodeIndex (P := P) (D := D) p)
      (NumberField.RingOfIntegers D.E ⧸ (gridModulus ϑ).ideal)) :=
  if !p.1 ∧ p.2.1 = 0 then
    ⊥
  else
    (GeneralLinearGroup.map (n := D.NodeIndex p) (reduceToTriangle ϑ true)).ker

/-- The index of the level `New.Data.nodeLevel` at node (a, b) of grid z in the general linear
group, as a complex number. -/
abbrev levelIndex (z : Bool) (a b : ℕ) : ℂ := ((nodeLevel ϑ (z, a, b)).index : ℂ)

/-- The forms of level `𝔟`, the principal level of `New.Data.gridLevelGen`, at the node
`(true, 0, i)`, the space `Ỹ^i_0`. For `i = m` these are the forms at the start of every path. -/
abbrev gridLevelForms (i : ℕ) :
    Submodule ℂ (Form (E := D.E) (gridSpace 0 true 0 i) (gridKernel true 0 i true)) :=
  levelSpace ((D.gridSpace 0 true 0 i).formRep (D.gridKernel true 0 i true))
    (principalLevel (D.GridIndex true 0 i) D.gridLevelGen)

/-! ### Edges and identifications of spaces -/

/-- At a node with i, j ≤ m the two types with kernels `New.Data.gridKernel` are cuspidal and
complex conjugates of each other. -/
lemma isConjKernelPair_gridKernel (h_le : i ≤ D.m ∧ j ≤ D.m) :
    IsConjKernelPair (D.gridKernel z i j) := by
  refine isConjKernelPair_kernelPair (d := false) fun τ ↦ (D.hasGap_gridParam τ z 0 i j).mono ?_
  -- the parameter has gap `D.gap`, and the rank is at most `2 * D.n D.m`
  grw [gapThreshold, D.card_gridIndex_le h_le.1 h_le.2]
  simpa using D.nat_le_of_hasLogBound

/-- The character `New.Data.gridChar` has weight `D.gridWeight c l n`, which is the exponent of `υ`
in it (`⌊card n / 2⌋` or `⌈card n / 2⌉`) minus `D.liftWeight (l + 1)`. Its tame part
`New.Data.gridTamePart` is the family of residue characters `ω ^ (l + 1)`, `ω = D.chiMLocal`, times
the tame part of `ϑ ^ (l + 1)` if `c` is true. -/
instance gridChar_hasWeight :
    (gridChar ϑ c l n).HasWeight (D.gridWeight c l n) (gridTamePart ϑ c l) :=
  D.hasWeight_liftChar.mul_upsilonU1_pow _

/-- The step from the node `(i, j)` to `(i + 1, j)` of grid `z`, for `i + 1, j ≤ m` and a family
`ϑ x` of `m`-fold twists, is an edge family (`IsEdgeFamily`). The real Schwartz datum is the Fock
vector of `gridHarmonic`, a harmonic polynomial that is a highest weight vector for the lowest
`K`-types of both parameters. -/
lemma isEdgeFamily_grid_succ_left {z : Bool} {i j : ℕ} {I : Type} (ϑ : I → D.MFoldTwist)
    (hi : i + 1 ≤ D.m) (hj : j ≤ D.m) :
    IsEdgeFamily (fun x : I ↦ gridChar (ϑ x) z i) (D.gridKernel z i j)
      (D.gridKernel z (i + 1) j) true (D.gridHarmonic 0 true z i z i j (i + 1) j) :=
  isEdgeFamily_of_paramsCorrespond (fun x : I ↦ gridChar (ϑ x) z i) true
    (fun x : I ↦ gridChar_hasWeight (ϑ x) z i (D.GridIndex z i j))
    (fun x : I ↦ gridChar_hasWeight (ϑ x) z i (D.GridIndex z (i + 1) j))
    (D.paramsCorrespond_grid_succ_left z i j hi hj)

/-- The step from the node `(i, j)` to `(i, j + 1)` of grid `z`, for `i, j + 1 ≤ m` and a family
`ϑ x` of `m`-fold twists, is an edge family (`IsEdgeFamily`). -/
lemma isEdgeFamily_grid_succ_right {z : Bool} {i j : ℕ} {I : Type} (ϑ : I → D.MFoldTwist)
    (hi : i ≤ D.m) (hj : j + 1 ≤ D.m) :
    IsEdgeFamily (fun x : I ↦ gridChar (ϑ x) (!z) j) (D.gridKernel z i j)
      (D.gridKernel z i (j + 1)) false (D.gridHarmonic 0 false (!z) j z i j i (j + 1)) :=
  isEdgeFamily_of_paramsCorrespond (fun x : I ↦ gridChar (ϑ x) (!z) j) false
    (fun x : I ↦ gridChar_hasWeight (ϑ x) (!z) j (D.GridIndex z i j))
    (fun x : I ↦ gridChar_hasWeight (ϑ x) (!z) j (D.GridIndex z i (j + 1)))
    (D.paramsCorrespond_grid_succ_right z 0 i j hi hj (.inl rfl))

/-- For j ≤ m, the space Ỹ^{j}_{j} equals the orthogonal sum of Y^{j}_{j} and the standard line of
sign (−1)^j, with the basis relabelled by the bijection `New.Data.gridDiagEquiv`. -/
lemma gridSpace_diag (hj : j ≤ D.m) :
    D.gridSpace 0 true j j =
      ((D.gridSpace 0 false j j).sum (signedSpace D.E fun _ : Unit ↦ (-1) ^ j)).reindex
        (D.gridDiagEquiv j) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm hj) := by
  cases j
  · rfl
  · -- a sum of two diagonal forms is the diagonal form of the combined signs
    refine signedSpace_eq_reindex _ (Units.ext ((fromBlocks_diagonal ..).trans ?_))
    exact congrArg diagonal (funext fun x ↦ by rcases x with _ | _ <;> rfl)

/-- The hermitian space `Ỹ^{j+1}_j` is the node `(j, j + 1)` of the grid `true`, and `Y^{j+1}_j` is
the node `(j + 1, j)` of the grid `false`; the first argument `0` of `gridSpace` is the offset,
which is `0` on the grids. There is a bijection `τ` of their basis indices that keeps the signs
`gridSigns` of the hermitian forms and such that `Ỹ^{j+1}_j` is `Y^{j+1}_j` with its basis
relabelled along `τ⁻¹`. -/
lemma gridSpace_subdiag (j : ℕ) :
    ∃ (τ : D.GridIndex true j (j + 1) ≃ D.GridIndex false (j + 1) j)
        (h_signs : D.gridSigns false 0 (j + 1) j ∘ τ.symm.symm = D.gridSigns true 0 j (j + 1)),
      D.gridSpace 0 true j (j + 1) = (D.gridSpace 0 false (j + 1) j).reindex τ.symm h_signs := by
  -- equal ranks and equal numbers of signs `-1` give a bijection that keeps signs
  have h_card : card (D.GridIndex true j (j + 1)) = card (D.GridIndex false (j + 1) j) := by
    obtain ⟨k, hk⟩ := D.t_odd
    simp only [card_gridIndex, hk, Bool.toNat_true, Bool.toNat_false]
    lia
  have h_neg :
      negCount (D.gridSigns true 0 j (j + 1)) = negCount (D.gridSigns false 0 (j + 1) j) := by
    grind [negCount_gridSigns]
  obtain ⟨τ, hτ⟩ := exists_equiv_comp_eq_of_negCount_eq (a := D.gridSigns true 0 j (j + 1))
    (b := D.gridSigns false 0 (j + 1) j) h_card h_neg
  -- both spaces are the diagonal forms `signedSpace` of their signs
  refine ⟨τ, hτ, ?_⟩
  cases j <;> exact signedSpace_eq_reindex _ rfl

/-! ### Transposed lifts and lifts -/

/-- The transposed lift, from forms at `(0, b + 1)` to forms at `(0, b)` of grid z, with the datum
`New.Exchange.pointDatum` (the indicator of the inclusion matrix), times the cardinality
`triangleGLCard z ϑ b`. -/
def pointTransposedLift (z : Bool) (b : ℕ) : D.GridForm z 0 (b + 1) →ₗ[ℂ] D.GridForm z 0 b :=
  (triangleGLCard z ϑ b : ℂ) •
    modTransposedLift (D.gridSpace 0 z 0 b) (D.gridSpace 0 z 0 (b + 1)) (gridChar ϑ (!z) b)
      (D.gridHarmonic 0 false (!z) b z 0 b 0 (b + 1))
      (pointDatum (triangleModulus z ϑ).ResidueRing)
      (D.gridKernel z 0 (b + 1) true) (D.gridKernel z 0 b true)

/-- The composite of the transposed lifts `New.Data.pointTransposedLift` of grid z from the node
`(0, m)` to `(0, b)`: the identity for `b = m`, and zero by convention for `b > m`. It takes
conjugate forms from `Y_m` to `Y_b` in grid `Y`, and forms from `Ỹ^m_0` to `Ỹ^b_0` in grid `Ỹ`. -/
def transposedChain (z : Bool) (b : ℕ) : D.GridForm z 0 D.m →ₗ[ℂ] D.GridForm z 0 b :=
  if b < D.m then
    pointTransposedLift ϑ z b ∘ₗ transposedChain z (b + 1)
  else if h : D.m = b then by
    subst h
    exact LinearMap.id
  else
    0

lemma transposedChain_of_lt (hb : b < D.m) :
    transposedChain ϑ z b = pointTransposedLift ϑ z b ∘ₗ transposedChain ϑ z (b + 1) := by
  rw [transposedChain, ite_eq_left hb]

lemma transposedChain_self : transposedChain ϑ z D.m = LinearMap.id := by
  rw [transposedChain, ite_eq_right (lt_irrefl _), dite_eq_left rfl]

variable {ϑ}

/-- The transposed theta lift (`New.Exchange.modTransposedLift`) from forms at `(a, b + 1)` to forms
at `(a, b)` in grid `z`, for the characters `gridChar ϑ (!z) b`. Its Schwartz datum is the indicator
of the matrix `y` modulo `𝔪` at the finite places, and at the infinite places it is given by the
joint harmonic polynomial `gridHarmonic` of the two nodes. -/
def transposedMove
    (y : Matrix (D.GridIndex z a (b + 1)) (D.GridIndex z a b) (gridModulus ϑ).ResidueRing) :
    D.GridForm z a (b + 1) →ₗ[ℂ] D.GridForm z a b :=
  modTransposedLift (D.gridSpace 0 z a b) (D.gridSpace 0 z a (b + 1)) (gridChar ϑ (!z) b)
    (D.gridHarmonic 0 false (!z) b z a b a (b + 1))
    (Pi.single y 1) (D.gridKernel z a (b + 1) true) (D.gridKernel z a b true)

/-- The theta lift (`New.Exchange.modLift`) from forms at `(a, b)` to forms at `(a + 1, b)` in grid
`z`, for the characters `gridChar ϑ z a`. Its Schwartz datum is the indicator of the matrix `y`
modulo `𝔪` at the finite places, and at the infinite places it is given by the joint harmonic
polynomial `gridHarmonic` of the two nodes. -/
def liftMove
    (y : Matrix (D.GridIndex z (a + 1) b) (D.GridIndex z a b) (gridModulus ϑ).ResidueRing) :
    D.GridForm z a b →ₗ[ℂ] D.GridForm z (a + 1) b :=
  modLift (D.gridSpace 0 z a b) (D.gridSpace 0 z (a + 1) b) (gridChar ϑ z a)
    (D.gridHarmonic 0 true z a z a b (a + 1) b)
    (Pi.single y 1) (D.gridKernel z a b true) (D.gridKernel z (a + 1) b true)

/-- Let `k` lie in `stdLevel D.E n'`, the stabiliser of the standard lattice in the finite adelic
unitary group of index type `n'`. The pair `(1, k)` is the point of the adelic unitary group of
signs `s` with real part `1` and finite part `k`, and `G.det` is its determinant. The character
`gridChar ϑ c l n` of U(1)(𝔸) at this determinant is `∏_{w ∣ 𝔪} ψ_w(det k mod w)`. Here
`𝔪 = gridModulus ϑ` is the product of the chosen places to the power `D.natB` times the product of
the places of the twist `ϑ`. The family `ψ = gridTamePart ϑ c l` of characters of the residue
fields is `ω ^ (l + 1)`, times the tame part of `ϑ ^ (l + 1)` if `c` is true, where
`ω = D.chiMLocal` is a fixed family that is trivial outside the chosen places. The index type `n`
of the character is unrelated to `n'` and does not affect the value. -/
lemma gridChar_det {ϑ : D.MFoldTwist} (c : Bool) (l : ℕ) (n : Type) [Fintype n]
    {n' : Type} [Fintype n'] [DecidableEq n'] (s : n' → ℤˣ) (k : stdLevel D.E n') :
    (gridChar ϑ c l n).val (G.det (s := s) (1, k.val)) =
      (gridModulus ϑ).charOfTamePart (gridTamePart ϑ c l)
        ((gridModulus ϑ).reductionGL k).val.det := by
  refine (gridChar_hasWeight ϑ c l n).apply_det_eq_charOfTamePart (fun w hw ↦ ?_) _
  -- outside the modulus `w` is neither a chosen place nor in `ϑ.Q`, so the tame part is trivial
  obtain ⟨hw_chosen, hw_twist⟩ : ¬D.IsChosen w ∧ w ∉ ϑ.Q := by
    simpa [places_twistModulus] using hw
  have h_one : TameChar.one.tamePart w = (1 : MulChar (ResField w) ℂ) := rfl
  cases c <;> simp [liftTamePart, TameChar.pow, hw_chosen, h_one, ϑ.tamePart_eq_one w hw_twist]

/-- Let `𝔪 = 𝔟 Q` be the grid modulus of the twist `ϑ`, with `𝔟 = ϖ ^ D.natB` the grid modulus of
the trivial twist, and let `n` be the basis index set of the node `(z, a, b)`. The number
`levelIndex ϑ z a b` is the index in `GL_n(O_E / 𝔪)` of the level `nodeLevel` of the node. In the
grid `Ỹ` (`z = true`), and in the grid `Y` for `a ≠ 0`, this level is the kernel of reduction modulo
`𝔟`, and the index is the order of `GL_n(O_E / 𝔟)`. -/
lemma levelIndex_eq_card_GL_untwisted {ϑ : D.MFoldTwist} {z : Bool} {a b : ℕ}
    (h_node : z = true ∨ a ≠ 0) :
    levelIndex ϑ z a b = card (GL (D.GridIndex z a b) (D.gridModulus 1).ResidueRing) := by
  -- away from the `Y_b` the level is the kernel of reduction modulo `𝔟`, which is onto,
  -- so the index is the order of the target
  have h_onto :
      (GeneralLinearGroup.map (n := D.NodeIndex (z, a, b)) (reduceToTriangle ϑ true)).range = ⊤ :=
    MonoidHom.range_eq_top.2 fun y ↦ by
      obtain ⟨k, rfl⟩ := Rows.reductionGL_surjective y
      exact ⟨(gridModulus ϑ).reductionGL k, Units.ext Modulus.factor_reductionGL⟩
  have h_level : nodeLevel ϑ (z, a, b) =
      (GeneralLinearGroup.map (n := D.NodeIndex (z, a, b)) (reduceToTriangle ϑ true)).ker := by
    rcases h_node with rfl | ha
    · simp [nodeLevel]
    · simp [nodeLevel, ha]
  rw [levelIndex, h_level, Subgroup.index_ker, h_onto, Subgroup.card_top, Nat.card_eq_fintype_card]

end GridDefs

end New.Data

/-!
## Path data and periods on the two grids

Tuples of matrices modulo `𝔪` on the edges of a path, path data, the maps on forms along a path,
and periods with the relation `Ψ ∝ Ξ`. The groups of integral points act through their quotients,
the invertible matrices modulo `𝔪`.
-/

namespace New

open Fintype Finset Function

/-- `z` is a sum of at most `N` roots of unity. -/
def IsSumOfRootsOfUnity (N : ℕ) (z : ℂ) : Prop :=
  ∃ s : Multiset ℂ, s.card ≤ N ∧ (∀ c ∈ s, IsOfFinOrder c) ∧ s.sum = z

namespace IsSumOfRootsOfUnity

variable {N N' : ℕ} {z u : ℂ}

lemma zero : IsSumOfRootsOfUnity N 0 := ⟨0, by simp, by simp, rfl⟩

lemma of_isOfFinOrder (hu : IsOfFinOrder u) : IsSumOfRootsOfUnity 1 u :=
  ⟨{u}, by simp, by simpa using hu, by simp⟩

lemma mono (hz : IsSumOfRootsOfUnity N z) (hN : N ≤ N') : IsSumOfRootsOfUnity N' z :=
  hz.imp fun _ hs ↦ ⟨hs.1.trans hN, hs.2⟩

lemma mul_left (hz : IsSumOfRootsOfUnity N z) (hu : IsOfFinOrder u) :
    IsSumOfRootsOfUnity N (u * z) := by
  obtain ⟨s, h_card, h_root, rfl⟩ := hz
  refine ⟨s.map (u * ·), by simpa using h_card, ?_, by
    rw [Multiset.sum_map_mul_left, Multiset.map_id']⟩
  simpa using fun d hd ↦ hu.mul (h_root d hd)

/-- A sum over a finite type `X` of numbers that are sums of at most `N` roots of unity is a sum of
at most `card X * N` roots of unity. -/
lemma sum {X : Type*} [Fintype X] {f : X → ℂ} (hf : ∀ x : X, IsSumOfRootsOfUnity N (f x)) :
    IsSumOfRootsOfUnity (card X * N) (∑ x : X, f x) := by
  have h_exists : ∀ x : X,
      ∃ s : Multiset ℂ, s.card ≤ N ∧ (∀ c ∈ s, IsOfFinOrder c) ∧ s.sum = f x := hf
  choose s h_card h_root h_sum using h_exists
  refine ⟨∑ x : X, s x, ?_, fun c hc ↦ ?_, by simp [Multiset.sum_sum, h_sum]⟩
  · simpa [Multiset.card_sum] using sum_le_card_nsmul univ _ N fun x _ ↦ h_card x
  · obtain ⟨x, -, hx⟩ := Multiset.mem_sum.1 hc
    exact h_root x c hx

open Pointwise in
/-- Let `z` be a sum of at most `N` roots of unity. If a set contains `0` and all multiples of `a`
by roots of unity, then `z * a` is a sum of `N` of its elements. -/
lemma mul_mem_nsmul (hz : IsSumOfRootsOfUnity N z) {a : ℂ} {A : Set ℂ} (h_zero : 0 ∈ A)
    (ha : ∀ c : ℂ, IsOfFinOrder c → c * a ∈ A) : z * a ∈ N • A := by
  obtain ⟨s, h_card, h_root, rfl⟩ := hz
  have h_mem (t : Multiset ℂ) (ht : ∀ c ∈ t, IsOfFinOrder c) : t.sum * a ∈ t.card • A := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons c t ih =>
      obtain ⟨hc, ht'⟩ := Multiset.forall_mem_cons.1 ht
      rw [Multiset.sum_cons, add_mul, Multiset.card_cons, succ_nsmul']
      exact Set.add_mem_add (ha c hc) (ih ht')
  exact Set.nsmul_subset_nsmul_right h_zero h_card (h_mem s h_root)

end IsSumOfRootsOfUnity

namespace Data

open Exchange Space

variable {P : Parameters} {D : Data P} (ϑ : D.MFoldTwist)

/-- A matrix modulo `𝔪` for each pair of nodes, where `𝔪` is `New.Data.gridModulus` of the twist
`ϑ`. -/
abbrev EdgeTuple : Type :=
  ∀ e : GridNode × GridNode, Matrix (D.NodeIndex e.2) (D.NodeIndex e.1) (gridModulus ϑ).ResidueRing

/-- An invertible matrix modulo `𝔪` for each node. -/
abbrev NodeFamily : Type := ∀ p : GridNode, GL (D.NodeIndex p) (gridModulus ϑ).ResidueRing

/-- The vertical edges, whose character carries the twist: from `p` to `q` the first index changes
if `p` is in the grid of the `Ỹ`, and stays if it is in that of the `Y`. -/
abbrev IsVerticalEdge (p q : GridNode) : Prop := p.1 ↔ p.2.1 ≠ q.2.1

/-- The character modulo `𝔪` of an edge `e = ((z, a, b), (z', a', b'))`: the character of the tame
part `New.Data.gridTamePart`, with the twist if the edge is vertical, at the index that changes
along the edge (`b` if `a = a'`, else `a`). -/
def edgeChar (e : GridNode × GridNode) : MulChar (gridModulus ϑ).ResidueRing ℂ :=
  (gridModulus ϑ).charOfTamePart
    (gridTamePart ϑ (IsVerticalEdge e.1 e.2) (if e.1.2.1 = e.2.2.1 then e.1.2.2 else e.1.2.1))

open scoped Classical in
/-- The tuples of matrices, one for each edge in `w`, extended by zero to the other pairs. -/
def tuplesOn (w : Finset (GridNode × GridNode)) : Finset (EdgeTuple ϑ) :=
  univ.image (updateFinset (0 : EdgeTuple ϑ) w)

/-- A bound for the number of matrices of an edge between nodes with indices at most `D.m`: the
order of the residue ring of `𝔪` to the power `(2 * D.n D.m) ^ 2`, where `2 * D.n D.m` bounds the
ranks of such nodes. -/
abbrev edgeMatrixCountBound : ℕ := card (D.gridModulus ϑ).ResidueRing ^ (2 * D.n D.m) ^ 2

/-- A bound for the number of column vectors modulo `𝔪` of a space of the grids at indices at most
`D.m`. -/
abbrev vectorCountBound : ℕ := card (D.gridModulus ϑ).ResidueRing ^ (2 * D.n D.m)

variable {ϑ}

variable {w : Finset (GridNode × GridNode)} {S : EdgeTuple ϑ}

/-- The families that must fix a path datum. At the ends `Y^0_m` and `Ỹ^m_0` the element lies in the
level of the node (which is trivial modulo `𝔪` at `Y^0_m`), at `Ỹ^a_a` it is `g ⊕ 1` for the element
`g` at `Y^a_a`, and elsewhere it is free. -/
def IsAdmissibleFamily (g : NodeFamily ϑ) : Prop :=
  (∀ z : Bool, g (z, 0, D.m) ∈ nodeLevel ϑ (z, 0, D.m)) ∧
    ∀ a : ℕ, g (true, a, a) = blockInlGL (D.gridDiagEquiv a) (g (false, a, a))

/-- The action of a family `g` of invertible matrices at the nodes on tuples: the matrix at the edge
from `p` to `q` becomes `(g q)⁻¹ * S (p, q) * g p`. -/
def tupleAction (g : NodeFamily ϑ) (S : EdgeTuple ϑ) : EdgeTuple ϑ :=
  fun e : GridNode × GridNode ↦ ((g e.2)⁻¹).val * S e * (g e.1).val

/-- The factor in the action on functions of the matrices of the edges `w`: the product over the
edges from `p` to `q` of the characters `New.Data.edgeChar` at `det (g q) / det (g p)`. -/
def edgeCharProd (g : NodeFamily ϑ) (w : Finset (GridNode × GridNode)) : ℂ :=
  ∏ e ∈ w, (edgeChar ϑ e).toUnitHom ((g e.2).det / (g e.1).det)

/-- A function `Ψ` of tuples of matrices is a path datum for a set `w` of edges if it depends on the
matrices at `w` only, is fixed by the action of admissible families twisted by the characters of the
edges (`New.Data.edgeCharProd`), vanishes unless the vertical edges carry matrices with left
inverses, and has as values sums of at most `N` roots of unity. -/
structure IsPathDatum (N : ℕ) (w : Finset (GridNode × GridNode)) (Ψ : EdgeTuple ϑ → ℂ) : Prop where
  /-- `Ψ` is a function of the matrices of the edges in `w`. -/
  dependsOn : DependsOn Ψ w
  /-- (i) Admissible families fix `Ψ`, up to the factor `New.Data.edgeCharProd`. -/
  invariant (g : NodeFamily ϑ) (hg : IsAdmissibleFamily g) (S : EdgeTuple ϑ) :
    edgeCharProd g w * Ψ (tupleAction g S) = Ψ S
  /-- (ii) `Ψ` vanishes unless the matrices of the vertical edges are split injective. -/
  hasLeftInv (S : EdgeTuple ϑ) (hS : Ψ S ≠ 0) :
    ∀ e ∈ w, IsVerticalEdge e.1 e.2 → HasLeftInv (S e)
  /-- (iii) The values of `Ψ` are sums of at most `N` roots of unity. -/
  isSumOfRootsOfUnity (S : EdgeTuple ϑ) : IsSumOfRootsOfUnity N (Ψ S)

lemma IsPathDatum.mono {N N' : ℕ} {Ψ : EdgeTuple ϑ → ℂ} (hΨ : IsPathDatum N w Ψ) (hN : N ≤ N') :
    IsPathDatum N' w Ψ :=
  { hΨ with isSumOfRootsOfUnity S := (hΨ.isSumOfRootsOfUnity S).mono hN }

/-- The factor `New.Data.edgeCharProd` of the edge characters is multiplicative in the family of
invertible matrices. -/
lemma edgeCharProd_mul (g g' : NodeFamily ϑ) (w : Finset (GridNode × GridNode)) :
    edgeCharProd (g * g') w = edgeCharProd g w * edgeCharProd g' w := by
  simp [edgeCharProd, prod_mul_distrib, field]

lemma isOfFinOrder_edgeCharProd (g : NodeFamily ϑ) (w : Finset (GridNode × GridNode)) :
    IsOfFinOrder (edgeCharProd g w) :=
  (CommMonoid.torsion ℂ).prod_mem fun e _ ↦
    show IsOfFinOrder (((edgeChar ϑ e).toUnitHom ((g e.2).det / (g e.1).det) : ℂˣ) : ℂ) from
      (edgeChar ϑ e).isOfFinOrder (Units.isUnit _).isOfFinOrder

/-- The action `New.Data.tupleAction` on tuples is a right action. -/
lemma tupleAction_mul (g g' : NodeFamily ϑ) (S : EdgeTuple ϑ) :
    tupleAction (g * g') S = tupleAction g' (tupleAction g S) := by
  funext e
  simp [tupleAction, Matrix.mul_assoc]

lemma tupleAction_one (S : EdgeTuple ϑ) : tupleAction 1 S = S := by
  funext e
  simp [tupleAction]

lemma mem_tuplesOn : S ∈ tuplesOn ϑ w ↔ ∀ e : GridNode × GridNode, e ∉ w → S e = 0 := by
  simp only [tuplesOn, mem_image, mem_univ, true_and]
  refine ⟨?_, fun hS ↦ ⟨fun e ↦ S e, funext fun e ↦ ?_⟩⟩
  · rintro ⟨x, rfl⟩ e he
    simp [updateFinset, he]
  · by_cases he : e ∈ w <;> simp [updateFinset, he, hS e]

lemma tuplesOn_empty : tuplesOn ϑ ∅ = {0} := by
  ext S
  simp [mem_tuplesOn, funext_iff]

/-- Let `edges` be a finite set of pairs of nodes and `e` a pair not in it; `tuplesOn ϑ edges` is
the set of tuples of matrices modulo `𝔪 = gridModulus ϑ` that vanish outside `edges`. A sum over
the tuples on `insert e edges` is a sum over the tuples on `edges` and over the matrix at `e`. -/
lemma sum_tuplesOn_insert {edges : Finset (GridNode × GridNode)} {e : GridNode × GridNode}
    {M : Type*} [AddCommMonoid M] (he : e ∉ edges) (F : EdgeTuple ϑ → M) :
    ∑ S ∈ tuplesOn ϑ (insert e edges), F S =
      ∑ S ∈ tuplesOn ϑ edges,
        ∑ y : Matrix (D.NodeIndex e.2) (D.NodeIndex e.1) (gridModulus ϑ).ResidueRing,
          F (update S e y) := by
  rw [← sum_product']
  -- split off the matrix at `e`; the inverse map puts it back
  refine sum_nbij' (fun S ↦ (update S e 0, S e)) (fun p ↦ update p.1 e p.2)
    (fun S hS ↦ ?_) (fun p hp ↦ ?_) (fun S _ ↦ by simp) (fun p hp ↦ ?_) fun S _ ↦ by simp
  · refine mem_product.2 ⟨mem_tuplesOn.2 fun e' he' ↦ ?_, mem_univ _⟩
    show update S e 0 e' = 0
    grind [mem_tuplesOn]
  · refine mem_tuplesOn.2 fun e' he' ↦ ?_
    show update p.1 e p.2 e' = 0
    grind [mem_tuplesOn]
  · have h_zero : p.1 e = 0 := mem_tuplesOn.1 (mem_product.1 hp).1 e he
    simp [← h_zero]

/-- A sum over the tuples supported on `w` does not change when each tuple is moved by a family of
invertible matrices at the nodes. -/
lemma sum_tuplesOn_tupleAction {M : Type*} [AddCommMonoid M] (g : NodeFamily ϑ)
    (F : EdgeTuple ϑ → M) :
    ∑ S ∈ tuplesOn ϑ w, F (tupleAction g S) = ∑ S ∈ tuplesOn ϑ w, F S := by
  have h_mem (g : NodeFamily ϑ) (S : EdgeTuple ϑ) (hS : S ∈ tuplesOn ϑ w) :
      tupleAction g S ∈ tuplesOn ϑ w :=
    mem_tuplesOn.2 fun e he ↦ by simp [tupleAction, mem_tuplesOn.1 hS e he]
  exact sum_nbij' (tupleAction g) (tupleAction g⁻¹) (h_mem g) (h_mem g⁻¹)
    (fun S _ ↦ by simp [← tupleAction_mul, tupleAction_one])
    (fun S _ ↦ by simp [← tupleAction_mul, tupleAction_one]) fun _ _ ↦ rfl

/-- For a path datum `Ψ` for the edges `w` and an admissible family `g`, the sum over
`S ∈ tuplesOn ϑ w` of `Ψ S * f (tupleAction g S)` equals `edgeCharProd g w` times the sum of
`Ψ S * f S`. -/
lemma IsPathDatum.sum_tupleAction {N : ℕ} {Ψ : EdgeTuple ϑ → ℂ} (hΨ : IsPathDatum N w Ψ)
    {g : NodeFamily ϑ} (hg : IsAdmissibleFamily g) (f : EdgeTuple ϑ → ℂ) :
    ∑ S ∈ tuplesOn ϑ w, Ψ S * f (tupleAction g S) =
      edgeCharProd g w * ∑ S ∈ tuplesOn ϑ w, Ψ S * f S := by
  simp_rw [← sum_tuplesOn_tupleAction g fun S ↦ Ψ S * f S, mul_sum, ← mul_assoc, hΨ.invariant g hg]

/-- For nodes `p` and `q` whose indices `p.2` and `q.2` are at most `(D.m, D.m)`, the number of
matrices from `NodeIndex q` to `NodeIndex p` (rows indexed by `p`, columns by `q`) over the residue
ring of `𝔪 = gridModulus ϑ` is at most `edgeMatrixCountBound ϑ`, the order of that residue ring to
the power `(2 * D.n D.m) ^ 2`. -/
lemma card_matrix_le_edgeMatrixCountBound {p q : GridNode} (hp : p.2 ≤ (D.m, D.m))
    (hq : q.2 ≤ (D.m, D.m)) :
    card (Matrix (D.NodeIndex p) (D.NodeIndex q) (gridModulus ϑ).ResidueRing) ≤
      edgeMatrixCountBound ϑ := by
  have hp_card : card (D.NodeIndex p) ≤ 2 * D.n D.m := D.card_gridIndex_le hp.1 hp.2
  have hq_card : card (D.NodeIndex q) ≤ 2 * D.n D.m := D.card_gridIndex_le hq.1 hq.2
  rw [card_congr Matrix.of.symm, card_fun, card_fun, ← pow_mul, edgeMatrixCountBound, sq]
  exact Nat.pow_le_pow_right Fintype.card_pos (Nat.mul_le_mul hq_card hp_card)

/-- If the ends of the edges in `w` have indices at most `D.m`, there are at most
`edgeMatrixCountBound ϑ ^ #w` tuples supported on `w`. -/
lemma card_tuplesOn_le
    (hw : ∀ p q : GridNode, (p, q) ∈ w → p.2 ≤ (D.m, D.m) ∧ q.2 ≤ (D.m, D.m)) :
    #(tuplesOn ϑ w) ≤ edgeMatrixCountBound ϑ ^ #w := by
  classical
  refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_pi, ← card_coe w, ← card_univ]
  refine prod_le_pow_card _ _ _ ?_
  rintro ⟨⟨p, q⟩, hpq⟩ -
  obtain ⟨hp, hq⟩ := hw p q hpq
  exact card_matrix_le_edgeMatrixCountBound hq hp

/-- The edge from `(a, b)` to `(a, b + 1)` in the grid `z`: the vertical edge `Y^a_b → Y^a_(b+1)`
or the horizontal edge `Ỹ^b_a → Ỹ^(b+1)_a`. -/
abbrev columnEdge (z : Bool) (a b : ℕ) : GridNode × GridNode := ((z, a, b), z, a, b + 1)

/-- The edge from `(a, b)` to `(a + 1, b)` in the grid `z`: the horizontal edge `Y^a_b → Y^(a+1)_b`
or the vertical edge `Ỹ^b_a → Ỹ^b_(a+1)`. -/
abbrev rowEdge (z : Bool) (a b : ℕ) : GridNode × GridNode := ((z, a, b), z, a + 1, b)

end Data

open Data Exchange Space

variable {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist} {S S' : EdgeTuple ϑ}
  {z : Bool} {a₀ b₀ a b a' b' m : ℕ}

namespace GridPath

/-- The edges in the grid `z` of a monotone path from the node `(a₀, b₀)` to `(a, b)`: a step `down`
from `(a, b + 1)` to `(a, b)` gives `columnEdge z a b`, and a step `right` from `(a, b)` to
`(a + 1, b)` gives `rowEdge z a b`. -/
def edges (z : Bool) : ∀ {a b : ℕ}, GridPath a₀ b₀ a b → Finset (GridNode × GridNode)
  | _, _, nil => ∅
  | a, b, down p => insert (columnEdge z a b) (p.edges z)
  | _, b, right (a := a) p => insert (rowEdge z a b) (p.edges z)

/-- The composite of the maps by the matrices of `S` along a path in the grid `z`: a transposed lift
when the second index drops, a lift when the first index grows. It moves conjugate forms in the grid
of the `Y` and forms in the grid of the `Ỹ`. -/
def formMap (S : EdgeTuple ϑ) (z : Bool) :
    ∀ {a b : ℕ}, GridPath a₀ b₀ a b → D.GridForm z a₀ b₀ →ₗ[ℂ] D.GridForm z a b
  | _, _, nil => .id
  | a, b, down p => transposedMove (S (columnEdge z a b)) ∘ₗ p.formMap S z
  | _, b, right (a := a) p => liftMove (S (rowEdge z a b)) ∘ₗ p.formMap S z

lemma edges_append (p : GridPath a₀ b₀ a b) (q : GridPath a b a' b') :
    (p.append q).edges z = p.edges z ∪ q.edges z := by
  induction q with
  | nil => simp [append, edges]
  | down q ih | right q ih => simp [append, edges, ih]

/-- The map on forms along a concatenation of two paths is the composite of the two maps. -/
lemma formMap_append (p : GridPath a₀ b₀ a b) (q : GridPath a b a' b') :
    (p.append q).formMap S z = q.formMap S z ∘ₗ p.formMap S z := by
  induction q with
  | nil => simp [append, formMap]
  | down q ih | right q ih => simp [append, formMap, ih, LinearMap.comp_assoc]

/-- The map on forms along a path depends only on the matrices at the edges of the path. -/
lemma formMap_congr (p : GridPath a₀ b₀ a b) (h_edges : ∀ e ∈ p.edges z, S e = S' e) :
    p.formMap S z = p.formMap S' z := by
  induction p with
  | nil => rfl
  | down p ih | right p ih =>
    simp only [edges, Finset.forall_mem_insert] at h_edges
    obtain ⟨h_last, h_old⟩ := h_edges
    rw [formMap, formMap, h_last, ih h_old]

/-- Both ends of an edge `(u, v)` of a path from `(a₀, b₀)` to `(a, b)` lie in the grid `z` of the
path and in the rectangle spanned by its ends: the pairs of indices satisfy
`(a₀, b) ≤ u.2 ≤ v.2 ≤ (a, b₀)` in the componentwise order. -/
lemma eq_and_le_of_mem_edges {p : GridPath a₀ b₀ a b} {u v : GridNode} (he : (u, v) ∈ p.edges z) :
    u.1 = z ∧
      v.1 = z ∧
      (a₀, b) ≤ u.2 ∧
      u.2 ≤ v.2 ∧
      v.2 ≤ (a, b₀) := by
  -- The edge is the last step, bounded by `GridPath.le_and_le`, or an edge of the shorter path.
  induction p with
  | nil => simp [edges] at he
  | @down a b p ih =>
    obtain ⟨ha, hb⟩ : a₀ ≤ a ∧ b + 1 ≤ b₀ := p.le_and_le
    rcases mem_insert.1 he with h_last | h_old
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_last
      simp [ha, hb]
    · obtain ⟨hu, hv, h_lower, h_step, h_upper⟩ := ih h_old
      exact ⟨hu, hv, le_trans (by simp) h_lower, h_step, h_upper⟩
  | @right a b p ih =>
    obtain ⟨ha, hb⟩ : a₀ ≤ a ∧ b ≤ b₀ := p.le_and_le
    rcases mem_insert.1 he with h_last | h_old
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_last
      simp [ha, hb]
    · obtain ⟨hu, hv, h_lower, h_step, h_upper⟩ := ih h_old
      exact ⟨hu, hv, h_lower, h_step, h_upper.trans (by simp)⟩

/-- A path from `(a₀, b₀)` to `(a, b)` has at most `(a - a₀) + (b₀ - b)` edges, stated without
subtraction. -/
lemma card_edges_le (p : GridPath a₀ b₀ a b) : #(p.edges z) + a₀ + b ≤ a + b₀ := by
  induction p with
  | nil => simp [edges]
  | @down a b p ih =>
    have h_card : #((down p).edges z) ≤ #(p.edges z) + 1 := card_insert_le ..
    omega
  | @right a b p ih =>
    have h_card : #((right p).edges z) ≤ #(p.edges z) + 1 := card_insert_le ..
    omega

end GridPath

/-- The edges of a path `Γ` through the two grids: those of its halves `Γ.half z`, each a path in
the grid `z` from the node `(0, m)` to the diagonal node `(Γ.diagonalIndex, Γ.diagonalIndex)`. -/
def TwoGridPath.edges (Γ : TwoGridPath m) : Finset (GridNode × GridNode) :=
  (Γ.half false).edges false ∪ (Γ.half true).edges true

namespace Data

/-- A path `Γ` through the two grids `Y` and `Ỹ` has at most `2 * D.m` edges. So there are at most
`edgeMatrixCountBound ϑ ^ (2 * D.m)` tuples `tuplesOn ϑ Γ.edges`, which carry a matrix on each edge
of `Γ` and are zero elsewhere. -/
lemma card_tuplesOn_edges_le (Γ : TwoGridPath D.m) :
    #(tuplesOn ϑ Γ.edges) ≤ edgeMatrixCountBound ϑ ^ (2 * D.m) := by
  have h_card : #Γ.edges ≤ 2 * D.m := by
    have h_half (z : Bool) : #((Γ.half z).edges z) + 0 + Γ.diagonalIndex ≤ Γ.diagonalIndex + D.m :=
      (Γ.half z).card_edges_le
    have h_union : #Γ.edges ≤ #((Γ.half false).edges false) + #((Γ.half true).edges true) :=
      card_union_le _ _
    grind [TwoGridPath.diagonalIndex_le]
  have h_ends (p q : GridNode) (hpq : (p, q) ∈ Γ.edges) :
      p.2 ≤ (D.m, D.m) ∧ q.2 ≤ (D.m, D.m) := by
    obtain ⟨z, hz⟩ : ∃ z : Bool, (p, q) ∈ (Γ.half z).edges z := by
      simpa [TwoGridPath.edges] using hpq
    obtain ⟨-, -, -, hp_le, hq_le⟩ := GridPath.eq_and_le_of_mem_edges hz
    have hq : q.2 ≤ (D.m, D.m) := hq_le.trans ⟨Γ.diagonalIndex_le, le_rfl⟩
    exact ⟨hp_le.trans hq, hq⟩
  exact (card_tuplesOn_le h_ends).trans
    (Nat.pow_le_pow_right (pow_pos Fintype.card_pos _) h_card)

/-- The period of a conjugate form on `Y^j_j` and a form on `Ỹ^j_j` along `U(Y^j_j) → U(Ỹ^j_j)`. The
second form is translated by a real point `g` of `U(Ỹ^j_j)` and, on the added line, by the `j`-th
power of `New.Modulus.flipScalar`, the finite idele `ū / u` with `u` a fixed multiple of the chosen
idele generating `𝔪 = gridModulus ϑ`. -/
@[simp] def diagonalPeriodForm (ϑ : D.MFoldTwist) {j : ℕ} (h : j ≤ D.m)
    (g : GInf D.E (D.gridSigns true 0 j j)) :
    D.GridForm false j j →ₗ[ℂ] D.GridForm true j j →ₗ[ℂ] ℂ :=
  periodPairing (isConjKernelPair_gridKernel ⟨h, h⟩)
    { weightFn := 1
      comparisonMap := ⟨fun x ↦ .reindex (D.gridDiagEquiv j)
        (D.sumElim_gridSigns_comp_gridDiagEquiv_symm h)
        (.sum (x, 1, (gridModulus ϑ).flipScalar ^ j)), by fun_prop⟩
      isModerate := ⟨1, 0, by simp⟩
      -- the space at Ỹ^j_j is the sum with a line (gridSpace_diag), and the line contributes a
      -- constant factor to the height of the orthogonal sum
      height_le := ⟨_, fun _ ↦ gridSpace_diag h ▸ (height_reindex ..).trans_le (height_sum_le ..)⟩ }
    g

variable (D) in
/-- A twist, a conjugate form on `Y_m` and a form on `Ỹ^m_0`, of any levels. -/
abbrev PeriodTriple : Type := D.MFoldTwist × D.GridForm false 0 D.m × D.GridForm true 0 D.m

/-- The period `I(Ψ; g)` on the path `Γ`, as a function of a triple `x = (ϑ, y', φ)` of a twist, a
conjugate form on `Y_m` and a form on `Ỹ^m_0`: the sum over the tuples `S` on `Γ` of `Ψ_ϑ(S)` times
the pairing of the images of `y'` and `φ` along the two halves of `Γ`, which end at the diagonal
nodes `(l, l)`, `l = Γ.diagonalIndex`. Here `g` is a real point of `U(Ỹ^l_l)`. -/
def gridPeriod (Γ : TwoGridPath D.m) (Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ)
    (g : GInf D.E (D.gridSigns true 0 Γ.diagonalIndex Γ.diagonalIndex)) (x : D.PeriodTriple) : ℂ :=
  ∑ S ∈ tuplesOn x.1 Γ.edges, Ψ x.1 S * diagonalPeriodForm x.1 Γ.diagonalIndex_le g
    ((Γ.half false).formMap S false x.2.1)
    ((Γ.half true).formMap S true x.2.2)

/-- The relation `Ψ ∝ Ξ`: at each real point `g` the period `New.Data.gridPeriod` of `Ψ` is a
multiple of `Ξ` by a number that depends neither on the twist nor on the forms. -/
def IsProportional (Γ : TwoGridPath D.m) (Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ)
    (Ξ : D.PeriodTriple → ℂ) : Prop :=
  ∀ g : GInf D.E (D.gridSigns true 0 Γ.diagonalIndex Γ.diagonalIndex), ∃ β : ℂ,
    ∀ x : D.PeriodTriple, gridPeriod Γ Ψ g x = β * Ξ x

end Data

end New

end

end GrhPort0

-- New.Determinant.Chain.TriangleLifts
section GrhPort1

/-!
# Theta lifts as a triangle of arrows: spaces, lifts, descents and the first lift

This file arranges the theta lifts between the hermitian spaces `D.gridSpace i z 0 n` in a triangle
of positions `(i, n)`. The flag `z` selects one of two chains of spaces; see
`New.Determinant.Chain.ChainNorms`. The lift and the transposed lift of forms along an edge
(`New.Exchange.IsEdgeFamily`) with a finite datum modulo a modulus are `New.Exchange.modLift` and
`New.Exchange.modTransposedLift`, and this file writes them as integrals and treats the opposite
space. It defines the spaces and lifts of the triangle, and it proves, for `i < m`, the injectivity
and the norm of the first lift of row `i` on the subspace of fixed level. It also defines the left
and reversed pairs, the descents `New.Data.triangleTransposedLift` from `(i, n + 1)` to `(i + 1, n)`
along a left pair, and the ascents `New.Data.triangleReversedLift` from `(i + 1, n)` to `(i, n + 1)`
along the reversed pair.

## Main definitions and results

* `New.Data.TriangleForm`, `New.Data.triangleLift`, `New.Data.triangleNegEquiv`,
  `New.Data.triangleBase`, `New.Data.triangleEmbedding`: the forms at `(i, n)`, the lift to
  `(i, n + 1)`, the copies at `(i, 0)` of the forms at `(0, 0)`, the subspace of fixed level, and
  its embedding at `(i, 0)`.
* `New.Data.triangleFirstLift`, `New.Data.exists_hasSum_inner_triangleFirstLift`: the first lift of
  a row, read on forms at `(0, 0)`; for `i < m`, its injectivity and norm on the subspace of fixed
  level, by Rallis' formula `New.SiegelWeil.rallis_inner_product_cosetTerm`.

Notions from other files:
* `New.Data.gridSpace`: The hermitian space at the node (i, j) of grid z with offset o, for the
  signs `New.Data.gridSigns`.
* `New.Data.chosenLevel`: The level J_M consists of the elements of K₀ = `New.stdLevel` that are 1
  modulo the chosen places `New.Data.chosenPlace`.
* `New.Data.triangleModulus`, `New.Data.triangleGLCard`: the modulus 𝔪 of the triangle, and the
  order of the general linear group of a node modulo 𝔪. A lift times this order is the lift for the
  measure that gives the principal level of 𝔪 the volume 1.

## Relation to the literature

See `New.Determinant.Chain.ChainNorms` for related work.
-/

noncomputable section

section TriangleArrows

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

namespace New

open Rows Exchange WeilData Space Modulus SiegelWeil ComplexInnerProductSpace

variable {E N N' : Type} [Field E] [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N']
  [DecidableEq N'] {s : N → ℤˣ} {s' : N' → ℤˣ} (S : Space E N s) (T : Space E N' s') {I : Type*}

/-! ### The opposite space; lifts and transposed lifts as integrals -/

/-- An integral over the automorphic quotient of the opposite space `S.neg` is the integral over
that of `S`, after pull-back along the identification `G.neg` of the two unitary groups. -/
lemma integral_neg_quotMeasure (F : G E (-s) → ℂ) :
    ∫ g : G E (-s), F g ∂S.neg.quotMeasure = ∫ g : G E s, F (G.neg g) ∂S.quotMeasure :=
  (isForm_neg_iff_and_integral_neg S S.neg (neg_mem_neg_Gamma_iff S)).right F

/-- The linear isometry from forms of parameter `l` on `S` to forms of parameter `l` on the opposite
space `S.neg`, by the identification `G.neg` of the two unitary groups. -/
def formNegEquiv (l : NumberField.InfinitePlace E → N → ℤ) :
    S.Form (typeKernel l s) ≃ₗᵢ[ℂ] S.neg.Form (typeKernel l (-s)) :=
  -- the inverse map is the pull-back of functions along `G.neg`
  LinearIsometryEquiv.symm <| LinearEquiv.isometryOfInner
    -- a function is a form on `S.neg` if and only if its pull-back is a form on `S`
    (LinearEquiv.ofEq _ _ (Submodule.ext fun F ↦ by
        exact ((isForm_neg_iff_and_integral_neg S S.neg (neg_mem_neg_Gamma_iff S)).left l F).symm)
          ≪≫ₗ
      LinearEquiv.ofSubmodule' (LinearEquiv.funCongrLeft ℂ ℂ G.neg.toEquiv) _)
    -- the integrals defining the two inner products agree under the pull-back
    fun F F' : S.neg.Form (typeKernel l (-s)) ↦
      (integral_neg_quotMeasure S fun g : G E (-s) ↦ conj (F.val g) * F'.val g).symm

lemma formNegEquiv_apply_neg (l : NumberField.InfinitePlace E → N → ℤ)
    (y : S.Form (typeKernel l s)) (g : G E s) :
    (formNegEquiv S l y).val (G.neg g) = y.val g := by
  have h_symm (F : S.neg.Form (typeKernel l (-s))) :
      ((formNegEquiv S l).symm F).val g = F.val (G.neg g) := rfl
  rw [← h_symm, LinearIsometryEquiv.symm_apply_apply]

/-- The isometry `formNegEquiv` commutes with right translation by the finite adelic group. -/
lemma formNegEquiv_formRep (l : NumberField.InfinitePlace E → N → ℤ) (k : Gf E N)
    (y : S.Form (typeKernel l s)) :
    formNegEquiv S l (S.formRep (typeKernel l s) k y) =
      S.neg.formRep (typeKernel l (-s)) k (formNegEquiv S l y) :=
  rfl

/-- The transposed lift `modTransposedLift S T α Φ Ψ e' e y` is linear in `Ψ`: it is the sum over
matrices `x` of `Ψ x` times the transposed lift for the indicator function `Pi.single x 1` of
`x`. -/
lemma Exchange.modTransposedLift_eq_sum (α : ∀ (M : Type) [Fintype M], AutChar E) {𝔪 : Modulus E}
    (Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ) (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ)
    (e' : GInf E s' → ℂ) (e : GInf E s → ℂ) (y : T.Form e') :
    modTransposedLift S T α Φ Ψ e' e y =
      ∑ x : Matrix N' N 𝔪.ResidueRing, Ψ x • modTransposedLift S T α Φ (Pi.single x 1) e' e y := by
  rw [modTransposedLift, modDatum_eq_sum]
  simp

/-- The theta lift of a function `y`, with finite datum `Ψ` modulo `𝔪` and polynomial `Φ` at
infinity, is the integral of `y` against the theta kernel `modKernel`. -/
lemma Exchange.lift_modDatum_apply (α β : AutChar E) {𝔪 : Modulus E}
    (Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ) (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ)
    (y : G E s → ℂ) (h : G E s') :
    Space.lift (pairThetaKer S T α β)
        (modDatum S T 𝔪 Ψ (Fock.polyVector (realSigns E (homSigns s s')) Φ)) y h =
      ∫ g : G E s, modKernel S T α β 𝔪 Ψ Φ g h * y g ∂S.quotMeasure :=
  rfl

/-- Let `Φ` make an edge (`IsEdgeFamily`) with types `k` on `S`, `k'` on `T` and flag `d`. The
transposed lift to `S` of a form `x` on `T` of the conjugate type `k' !d` is the integral of `x`
over the quotient of `T` against the theta kernel `modKernel`. -/
lemma Exchange.IsEdgeFamily.modTransposedLift_apply {α : I → ∀ (M : Type) [Fintype M], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ} (h_edge : IsEdgeFamily α k k' d Φ)
    (j : I) {𝔪 : Modulus E} (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ) (x : T.Form (k' !d)) (g : G E s) :
    (modTransposedLift S T (α j) Φ Ψ (k' !d) (k !d) x).val g =
      ∫ h : G E s', modKernel S T (α j N) (α j N') 𝔪 Ψ Φ g h * x.val h ∂T.quotMeasure :=
  congrFun ((h_edge.isArrow_swap S T Ψ j).coe_formLift x) g

/-- Let the polynomial `Φ` make an edge (`IsEdgeFamily`) for the characters `α j`, `j : I`, and the
pairs `k`, `k'` of conjugate cuspidal types: its Fock vector matches the types `k d` and `k' d` in
the real Weil representation. Fix `j`, a function `Ψ` on matrices modulo `𝔪`, a finite adelic point
`u` of the group of `T` and a form `x` on `T` of type `k' !d`. The transposed lift to `S` of the
right translate (`formRep`) of `x` by `u⁻¹` is the integral of `x` over the automorphic quotient of
`T` against the right translate by `u` of `modKernel`, the theta kernel with characters `α j N`,
`α j N'` of the Schwartz function that is `Φ` at infinity, `Ψ` at `𝔪` and the vacuum elsewhere. -/
lemma Exchange.IsEdgeFamily.modTransposedLift_formRep_inv_apply
    {α : I → ∀ (M : Type) [Fintype M], AutChar E}
    {k : Bool → GInf E s → ℂ} {k' : Bool → GInf E s' → ℂ} {d : Bool}
    {Φ : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ} (h_edge : IsEdgeFamily α k k' d Φ)
    (j : I) {𝔪 : Modulus E} (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ) (u : Gf E N') (x : T.Form (k' !d))
    (g : G E s) :
    (modTransposedLift S T (α j) Φ Ψ (k' !d) (k !d) (T.formRep (k' !d) u⁻¹ x)).val g =
      ∫ h : G E s', modKernel S T (α j N) (α j N') 𝔪 Ψ Φ g (h * (1, u)) * x.val h
        ∂T.quotMeasure := by
  rw [(h_edge.isArrow_swap S T Ψ j).coe_formLift,
    show (T.formRep (k' !d) u⁻¹ x).val = fun h ↦ x.val (h * (1, u)⁻¹) from
      funext fun h ↦ by simp [formRep_apply],
    ← ThetaKernel.lift_omega_left _ x.prop.toIsAutomorphic (1, u)]
  simp [Space.lift, modKernel, pairTheta, rep_apply_apply]

/-- The pair of central elements `𝔪.flipScalar` of the unitary groups of `S` and `T` acts on a datum
`φ`, in the Weil representation `pairWeil`, by the value of the character `pairChar`. -/
lemma pairWeil_flipScalar (α β : AutChar E) (𝔪 : Modulus E) (φ : 𝒮 (S.hom T)) :
    pairWeil S T α β ((1, 𝔪.flipScalar N), 1, 𝔪.flipScalar N') φ =
      pairChar (s := s) (s' := s') α β ((1, 𝔪.flipScalar N), 1, 𝔪.flipScalar N') • φ := by
  rw [pairWeil_apply, Modulus.flipScalar, Modulus.flipScalar, G.onHom_scalarFin]
  simp [Prod.mk_one_one]

/-- The character `(α M)⁻¹ υⁿ` on a space with index type `M` of cardinality `n`, where
`υ = upsilonU1` is the splitting character of the Weil data, restricted to the norm-one ideles. The
conjugate of a theta kernel with characters `α` is a multiple of a kernel from the opposite space
with these characters (`New.exists_conj_modKernel_eq_mul_modKernel_neg`). -/
abbrev oppositeChar (α : ∀ (M : Type) [Fintype M], AutChar E) (M : Type) [Fintype M] : AutChar E :=
  (α M)⁻¹ * upsilonU1 ^ card M

/-- Let `Φ` make an edge from `S` to `T` with characters `a j`, `j : I`, and flag `false`, and `Φ'`
an edge from the opposite space `S.neg` to `T` with the characters `oppositeChar (a j)` and flag
`true`. The pair on `S` and `S.neg` is `kernelPair l`, the discrete series kernels `typeKernel` of
the parameters `l` (at `false`) and `-l` (at `true`); the pair on `T` is `k'`. For every function
`Ψ` on matrices modulo `𝔪` there is a `Ψ'` such that the transposed theta lift `modTransposedLift`
from `T` to `S.neg` with `Φ'`, `Ψ'` is the adjoint of the theta lift `modLift` from `S` to `T` with
`Φ`, `Ψ`, once forms on `S` and on `S.neg` are identified by `formNegEquiv`. -/
theorem Exchange.IsEdgeFamily.exists_inner_modLift_eq_inner_modTransposedLift
    {l : NumberField.InfinitePlace E → N → ℤ} {a : I → ∀ (M : Type) [Fintype M], AutChar E}
    {k' : Bool → GInf E s' → ℂ} {Φ Φ' : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ}
    (h_edge : IsEdgeFamily a (kernelPair l s) k' false Φ)
    (h_neg_edge : IsEdgeFamily (fun j : I ↦ oppositeChar (a j)) (kernelPair l (-s)) k' true Φ')
    (j : I) {𝔪 : Modulus E} (Ψ : Matrix N' N 𝔪.ResidueRing → ℂ) :
    ∃ Ψ' : Matrix N' N 𝔪.ResidueRing → ℂ, ∀ (y : S.Form (typeKernel l s)) (x : T.Form (k' false)),
      ⟪x, modLift S T (a j) Φ Ψ (typeKernel l s) (k' false) y⟫ =
        ⟪modTransposedLift S.neg T (oppositeChar (a j)) Φ' Ψ' (k' false) (typeKernel l (-s)) x,
          formNegEquiv S l y⟫ := by
  -- Negating `S` conjugates the theta kernel up to a factor `c`, at the price of replacing `Ψ` by
  -- `Ψ₀` and `Φ` by its conjugate; that polynomial is traded for `Φ'` and a factor `κ`.
  let b : ∀ (M : Type) [Fintype M], AutChar E := oppositeChar (a j)
  obtain ⟨c, -, h_neg⟩ := exists_conj_modKernel_eq_mul_modKernel_neg S T
  obtain ⟨κ, hκ⟩ := h_neg_edge.petersson_lift_eq_mul_inner_modTransposedLift (Φ.map conj)
  let Ψ₀ (x : Matrix N' N 𝔪.ResidueRing) : ℂ := conj (Ψ (𝔪.normNegOne⁻¹ • x))
  refine ⟨c • conj κ • Ψ₀, fun y x ↦ ?_⟩
  let y' : S.neg.Form (typeKernel l (-s)) := formNegEquiv S l y
  -- `L` is the lift of the conjugate of `y'` from `S.neg`, with `Ψ₀` and the conjugate of `Φ`
  let L : G E s' → ℂ := Space.lift (pairThetaKer S.neg T (b N) (b N'))
    (modDatum S.neg T 𝔪 Ψ₀ (Fock.polyVector (realSigns E (homSigns (-s) s')) (Φ.map conj)))
    (star y'.val)
  have h_conj (g : G E s') :
      conj ((modLift S T (a j) Φ Ψ (typeKernel l s) (k' false) y).val g) = c * L g := by
    have h_kernel : (modLift S T (a j) Φ Ψ (typeKernel l s) (k' false) y).val g =
        ∫ g' : G E s, modKernel S T (a j N) (a j N') 𝔪 Ψ Φ g' g * y.val g' ∂S.quotMeasure :=
      congrFun ((h_edge.isArrow_lift S T Ψ j).coe_formLift y) g
    rw [h_kernel]
    simp [L, b, Ψ₀, y', lift_modDatum_apply, integral_neg_quotMeasure, formNegEquiv_apply_neg,
      ← integral_conj, h_neg, mul_assoc, integral_const_mul]
  have h_trade : T.petersson x.val (star L) =
      κ * ⟪modTransposedLift S.neg T b Φ' Ψ₀ (k' false) (typeKernel l (-s)) x, y'⟫ :=
    hκ j S.neg T 𝔪 Ψ₀ y' x
  calc ⟪x, modLift S T (a j) Φ Ψ (typeKernel l s) (k' false) y⟫
      = conj c * T.petersson x.val (star L) := by
        rw [← inner_conj_symm, ← conj_petersson, ← map_mul]
        simp [inner_eq_petersson, petersson, h_conj, mul_assoc, integral_const_mul]
    _ = ⟪(c * conj κ) • modTransposedLift S.neg T b Φ' Ψ₀ (k' false) (typeKernel l (-s)) x,
      y'⟫ := by
        rw [h_trade, inner_smul_left, map_mul, conj_conj, mul_assoc]
    _ = _ := by simp [b, y', modTransposedLift, modDatum, Pi.smul_comp, smul_smul]

namespace Data

section Nodes

variable {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i n : ℕ)

/-! ### The spaces and lifts of the triangle -/

/-- The space of forms on the hermitian space `D.gridSpace i z 0 n` at position `(i, n)` of the
triangle. Their type at infinity is `typeKernel`, the product over the infinite places of the
discrete series kernels, for `D.gridParam z i 0 n`, which is twice the discrete series parameter. -/
abbrev TriangleForm : Type :=
  (D.gridSpace i z 0 n).Form (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n))

/-- The action of the finite adelic unitary group by right translation on the forms at position
`(i, n)` of the triangle. -/
abbrev triangleRep : Representation ℂ (Gf D.E (D.GridIndex z 0 n)) (D.TriangleForm z i n) :=
  formRep (D.gridSpace i z 0 n) (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n))

/-- The theta lift from the forms at position `(i, n)` of the triangle to those at `(i, n + 1)`,
for the twist `ϑ`. It adds the block `n + i + 1`. Its character `gridChar ϑ (!z) (n + i)` is the
character `liftChar` of index `n + i + 1`, twisted by `ϑ ^ (n + i + 1)` if `z` is false, times a
power of `upsilonU1`. Its polynomial at infinity `gridHarmonic` is the joint harmonic for the
weights of this character and the parameters of the two nodes, not negated (flag `false`). Its
finite datum is the point datum `New.Exchange.pointDatum` modulo `New.Data.triangleModulus`. -/
def triangleLift : D.TriangleForm z i n →ₗ[ℂ] D.TriangleForm z i (n + 1) :=
  modLift (D.gridSpace i z 0 n) (D.gridSpace i z 0 (n + 1)) (D.gridChar ϑ (!z) (n + i))
    (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1))
    (pointDatum (triangleModulus z ϑ).ResidueRing)
    (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n))
    (typeKernel (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1)))

/-- For each `i`, the linear isometric isomorphism from forms at `(0, 0)` to forms at `(i, 0)`,
composed of `i` passages `New.formNegEquiv` to the opposite hermitian space. -/
def triangleNegEquiv : ∀ i : ℕ, D.TriangleForm z 0 0 ≃ₗᵢ[ℂ] D.TriangleForm z i 0
  | 0 => LinearIsometryEquiv.refl ℂ (D.TriangleForm z 0 0)
  -- each row is the opposite space of the row before it
  | i + 1 => (triangleNegEquiv i).trans (formNegEquiv (D.gridSpace i z 0 0) (D.gridParam z i 0 0))

/-- The isometry to row `i + 1` is the one to row `i` followed by passage to the opposite space. -/
lemma triangleNegEquiv_succ_apply (y : D.TriangleForm z 0 0) :
    D.triangleNegEquiv z (i + 1) y =
      formNegEquiv (D.gridSpace i z 0 0) (D.gridParam z i 0 0) (D.triangleNegEquiv z i y) :=
  rfl

/-- The level at the base corner of the triangle: the level `D.chosenLevel` on Y₀ if `z` is false;
if `z` is true, the principal level of `D.gridLevelGen`, the power `ϖ ^ D.natB` of the generator `ϖ`
of the product of the chosen places. -/
abbrev triangleBaseLevel : ∀ z : Bool, Subgroup (Gf D.E (D.GridIndex z 0 0))
  | false => D.chosenLevel
  | true => principalLevel (D.GridIndex true 0 0) D.gridLevelGen

/-- The space of forms at the base corner of the triangle that are fixed by the level
`New.Data.triangleBaseLevel`. -/
def triangleBase : Submodule ℂ (D.TriangleForm z 0 0) :=
  levelSpace (D.triangleRep z 0 0) (D.triangleBaseLevel z)

lemma mem_triangleBase_iff (v : D.TriangleForm z 0 0) :
    v ∈ D.triangleBase z ↔ ∀ u ∈ D.triangleBaseLevel z, D.triangleRep z 0 0 u v = v := by
  change (∀ u : D.triangleBaseLevel z, D.triangleRep z 0 0 u.val v = (1 : ℂ) • v) ↔ _
  simp

/-- The isometric embedding of `New.Data.triangleBase` in the forms at `(i, 0)`, through
`New.Data.triangleNegEquiv`. -/
abbrev triangleEmbedding : D.triangleBase z →ₗᵢ[ℂ] D.TriangleForm z i 0 :=
  (D.triangleNegEquiv z i).toLinearIsometry.comp (D.triangleBase z).subtypeₗᵢ

/-- The isometries `New.Data.triangleNegEquiv` commute with right translation by the finite adelic
group. -/
theorem triangleNegEquiv_triangleRep (k : Gf D.E (D.GridIndex z 0 0)) (y : D.TriangleForm z 0 0)
    (i : ℕ) :
    D.triangleNegEquiv z i (D.triangleRep z 0 0 k y) = D.triangleRep z i 0 k
      (D.triangleNegEquiv z i y) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [triangleNegEquiv_succ_apply, triangleNegEquiv_succ_apply, ih]
    exact formNegEquiv_formRep (D.gridSpace i z 0 0) (D.gridParam z i 0 0) k
      (D.triangleNegEquiv z i y)

/-! ### The first lift -/

lemma triangleBaseLevel_le_stdLevel : D.triangleBaseLevel z ≤ stdLevel D.E (D.GridIndex z 0 0) := by
  cases z
  · exact levelOf_le_stdLevel
  · exact principalLevel_le_stdLevel

/-- For a form `y` of `New.Data.triangleBase`, its image `D.triangleNegEquiv z i y` in row `i` is
fixed by `D.triangleRep z i 0 u` for every `u` in `New.Data.triangleBaseLevel`. -/
lemma triangleRep_triangleNegEquiv_of_mem_triangleBaseLevel (y : D.triangleBase z)
    {u : Gf D.E (D.GridIndex z 0 0)} (hu : u ∈ D.triangleBaseLevel z) :
    D.triangleRep z i 0 u (D.triangleNegEquiv z i y) = D.triangleNegEquiv z i y := by
  rw [← triangleNegEquiv_triangleRep, (D.mem_triangleBase_iff z y).mp y.prop u hu]

/-- The principal level of the modulus of the triangle is contained in the base level. -/
lemma levelOfSubgroup_bot_le_triangleBaseLevel :
    (triangleModulus z ϑ).levelOfSubgroup ⊥ ≤ D.triangleBaseLevel z := by
  rintro _ ⟨u, hu_one : (triangleModulus z ϑ).reductionGL u = 1, rfl⟩
  cases z
  · exact D.levelY_le_chosenLevel ϑ 0 ⟨u, (LevelPlaces.ker_reductionGL_eq _).le hu_one, rfl⟩
  · exact (mem_principalLevel_iff gridModulus_one_ideal _).mpr hu_one

/-- The copy in row `i` of a form of `New.Data.triangleBase` is fixed by the principal level of the
modulus `New.Data.triangleModulus z ϑ`. -/
lemma hasLevel_triangleNegEquiv (y : D.triangleBase z) :
    HasLevel (D.triangleNegEquiv z i y).val ((triangleModulus z ϑ).levelOfSubgroup ⊥) :=
  fun _ hu ↦ congrFun <| congrArg Subtype.val <|
    D.triangleRep_triangleNegEquiv_of_mem_triangleBaseLevel z i y
    (D.levelOfSubgroup_bot_le_triangleBaseLevel z ϑ hu)

end Nodes

/-- Let `i < D.m`, the number of lifts of the data `D`, and let `triangleLift z ϑ i 0` be the theta
lift, for the twist `ϑ`, from forms at the node `(i, 0)` of the triangle `z` to forms at `(i, 1)`.
For an integral point `u` (`stdLevel`) of the finite adelic unitary group at `(i, 0)` there is a
finite adelic point `g` at `(i, 1)` such that the lift intertwines the right translations
`triangleRep` by `u` and `g` up to a scalar `c` of absolute value `1`. -/
lemma exists_triangleRep_triangleLift_eq_smul {P : Parameters} (D : Data P) (z : Bool)
    (ϑ : D.MFoldTwist) (i : ℕ) (hi : i < D.m) (u : stdLevel D.E (D.GridIndex z 0 0)) :
    ∃ (g : Gf D.E (D.GridIndex z 0 (0 + 1))) (c : ℂ), ‖c‖ = 1 ∧ ∀ f : D.TriangleForm z i 0,
      D.triangleRep z i (0 + 1) g (D.triangleLift z ϑ i 0 f) =
        c • D.triangleLift z ϑ i 0 (D.triangleRep z i 0 u.val f) := by
  -- Choose `g` integral with reduction `u ⊕ 1`. The pair `(u, g)` fixes the inclusion matrix `x₀`,
  -- the support of `pointDatum`, so it acts on the datum through the character `pairChar`.
  let 𝔪 : Modulus D.E := triangleModulus z ϑ
  let B : Type := Fin (D.t - z.toNat)
  obtain ⟨g, hg⟩ : ∃ g : stdLevel D.E (D.GridIndex z 0 0 ⊕ B),
      𝔪.reductionGL g = blockGL (𝔪.reductionGL u, (1 : GL B 𝔪.ResidueRing)) :=
    reductionGL_surjective _
  let x₀ : Matrix (D.GridIndex z 0 0 ⊕ B) (D.GridIndex z 0 0) 𝔪.ResidueRing := inclMatrix _ .inl
  have h_fix : x₀ = (𝔪.reductionGL g)⁻¹.val * x₀ * (𝔪.reductionGL u).val := by
    rw [hg, ← map_inv]
    simp [x₀, inclMatrix_inl, fromBlocks_mul_fromRows]
  -- the data of the lift form an edge, because the parameters at its two ends correspond
  have h_edge := isEdgeFamily_of_paramsCorrespond (fun ϑ : D.MFoldTwist ↦ D.gridChar ϑ (!z) (0 + i))
    false (fun ϑ ↦ gridChar_hasWeight ϑ (!z) (0 + i) _)
    (fun ϑ ↦ gridChar_hasWeight ϑ (!z) (0 + i) _)
    (D.paramsCorrespond_grid_succ_right z i 0 0 D.m.zero_le (by omega) (.inr rfl))
  exact ⟨g.val, pairChar _ _ _, Circle.norm_coe _, (h_edge.isArrow_lift _ _ (pointDatum _)
    ϑ).formRep_formLift_of_eq_smul (pairWeil_modDatum_single u g h_fix)⟩

/-- Let `F` be the finite datum of the theta lift from the hermitian space `gridSpace` at the node
`(i, 0)` of the triangle `z` to that at `(i, 1)`: the indicator function `pointDatum` of the
inclusion matrix modulo `𝔪 = triangleModulus z ϑ`, and the vacuum off `𝔪` (`vacuumDatum`). For the
character `gridChar` of the lift on the target, `F` is sharp for the principal level
`J = 𝔪.levelOfSubgroup ⊥`: at the places of `𝔪` its matrix coefficient is `⟨F, F⟩` times the
indicator function of `J`. Its mass `⟨F, F⟩ / [K₀ : J]`, with `K₀ = stdLevel` the integral points,
is the inverse of the number of matrices of this size modulo `𝔪`, divided by `triangleGLCard z ϑ 0`,
the order of the general linear group of the source modulo `𝔪`. -/
lemma isSharp_pointDatum {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ) :
    IsSharp (D.gridChar ϑ (!z) (0 + i) (D.GridIndex z 0 (0 + 1)))
      (triangleModulus z ϑ).places.conjClosure
      (vacuumDatum (D.gridSpace i z 0 0) (D.gridSpace i z 0 (0 + 1)) (triangleModulus z ϑ)
        (pointDatum (triangleModulus z ϑ).ResidueRing)).val
      ((triangleModulus z ϑ).levelOfSubgroup ⊥)
      (1 / card (D.GridIndex z 0 (0 + 1) × D.GridIndex z 0 0 → (triangleModulus z ϑ).ResidueRing) /
        triangleGLCard z ϑ 0) := by
  let 𝔪 : Modulus D.E := triangleModulus z ϑ
  let M : Type := Matrix (D.GridIndex z 0 0 ⊕ Fin (D.t - z.toNat)) (D.GridIndex z 0 0) 𝔪.ResidueRing
  let x₀ : M := inclMatrix _ .inl
  let F : M → ℂ := Pi.single x₀ 1
  -- on the support of the datum, the transpose of the inclusion is a left inverse
  have h_left_inv (x : M) (hx : F x ≠ 0) : x₀ᵀ * x = 1 := by
    obtain rfl : x = x₀ := by simpa [F, Pi.single_apply] using hx
    exact inclMatrix_transpose_mul_self .inl
  have h_norm : star F ⬝ᵥ F = 1 := by simp [F]
  rw [← h_norm]
  refine isSharp_vacuumDatum_of_mul_eq_one (D.gridSpace i z 0 (0 + 1)) _
    (.inr nonempty_modulus_places) x₀ᵀ
    h_left_inv (fun w hw ↦ ?_) (h_norm.trans_ne one_ne_zero)
  -- the character has trivial tame part off the modulus
  cases z <;> exact (descentPair ..).tame_eq_one w fun hw' ↦ hw (places_levelModulus.ge hw')

/-- The first lift of row `i`, read on forms at the base corner: the copy of `y` at `(i, 0)`
(`New.Data.triangleNegEquiv`) is lifted to `(i, 1)`. -/
abbrev triangleFirstLift {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ)
    (y : D.TriangleForm z 0 0) : D.TriangleForm z i (0 + 1) :=
  D.triangleLift z ϑ i 0 (D.triangleNegEquiv z i y)

/-- The cosets, in the finite adelic group at the base corner, of the points that are integral off
the places of `New.Data.triangleModulus z ϑ` and their conjugates. -/
abbrev TriangleCoset {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) : Type :=
  Gf D.E (D.GridIndex z 0 0) ⧸
    localLevel (D.GridIndex z 0 0) (triangleModulus z ϑ).places.conjClosureᶜ

/-- The term at the coset `γ` of the series for the inner product of two first lifts of row `i`.
It is `New.SiegelWeil.cosetTerm M b`, the number `⟪x, g y⟫` times `vacuumCoeff M b g` at the
representative `g` of `γ`, for the rank `M` and the character `b` of the target of the lift, divided
by the number of maps from `GridIndex z 0 1 × GridIndex z 0 0` to the residue ring of the
modulus. -/
abbrev triangleRallisTerm {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i : ℕ)
    (x y : D.TriangleForm z 0 0) (γ : D.TriangleCoset z ϑ) : ℂ :=
  cosetTerm (card (D.GridIndex z 0 1)) (D.gridChar ϑ (!z) i (D.GridIndex z 0 1))
      (triangleModulus z ϑ).places.conjClosureᶜ x y γ /
    card (D.GridIndex z 0 1 × D.GridIndex z 0 0 → (triangleModulus z ϑ).ResidueRing)

/-- For either grid `z`, the index set `D.GridIndex z 0 1` of the node `(0, 1)` has more than twice
as many elements as the index set of the node `(0, 0)`, so Rallis' formula applies to the first lift
of each row. -/
lemma two_mul_card_gridIndex_zero_lt {P : Parameters} (D : Data P) (z : Bool) :
    2 * card (D.GridIndex z 0 0) < card (D.GridIndex z 0 1) := by
  rw [card_gridIndex, card_gridIndex]
  grind [Bool.toNat_le]

/-- Let `i < D.m`, the number of lifts of the data `D`. Let `a = triangleFirstLift z ϑ i` copy a
form from the corner `(0, 0)` of the triangle `z` to `(i, 0)` and lift it to `(i, 1)`, and let `y`
lie in `triangleBase`, the forms at the corner fixed by `triangleBaseLevel`. A form `v` at the
corner with `⟪v, x⟫ = ⟪a y, a x⟫` for all `x` lies in `triangleBase`. -/
lemma mem_triangleBase_of_inner_eq_inner_triangleFirstLift {P : Parameters} (D : Data P) (z : Bool)
    (ϑ : D.MFoldTwist) (i : ℕ) (hi : i < D.m) (y : D.triangleBase z) {v : D.TriangleForm z 0 0}
    (hv : ∀ x : D.TriangleForm z 0 0, ⟪v, x⟫ = ⟪D.triangleFirstLift z ϑ i y,
      D.triangleFirstLift z ϑ i x⟫) :
    v ∈ D.triangleBase z := by
  -- Test `u v = v` against all translates `u x`, and move `u` across the lift.
  refine (D.mem_triangleBase_iff z v).mpr fun u hu ↦ ?_
  obtain ⟨g, c, hc, h_law⟩ :=
    D.exists_triangleRep_triangleLift_eq_smul z ϑ i hi ⟨u, D.triangleBaseLevel_le_stdLevel z hu⟩
  let a : D.TriangleForm z 0 0 → D.TriangleForm z i (0 + 1) := D.triangleFirstLift z ϑ i
  let π : Representation ℂ (Gf D.E (D.GridIndex z 0 0)) (D.TriangleForm z 0 0) :=
    D.triangleRep z 0 0
  have h_move (x : D.TriangleForm z 0 0) : D.triangleRep z i (0 + 1) g (a x) = c • a (π u x) := by
    rw [h_law, ← triangleNegEquiv_triangleRep]
  have h_fixed : π u y = y := (D.mem_triangleBase_iff z y).mp y.prop u hu
  -- `π u` is surjective, so it is enough to test against the translates `π u x`
  refine ext_inner_right ℂ ((π.apply_bijective u).surjective.forall.mpr fun x ↦ ?_)
  calc ⟪π u v, π u x⟫ = ⟪a y, a x⟫ := by rw [inner_formRep, hv]
    _ = ⟪c • a (π u y), c • a (π u x)⟫ := by rw [← h_move, ← h_move, inner_formRep]
    _ = ⟪a y, a (π u x)⟫ := by
      simp [h_fixed, mul_comm _ (conj c), ← mul_assoc, conj_mul', hc]
    _ = ⟪v, π u x⟫ := (hv _).symm

/-- For `i < D.m`, the first lift of row `i` is injective on `New.Data.triangleBase`. -/
lemma eq_zero_of_triangleFirstLift_eq_zero {P : Parameters} (D : Data P) (z : Bool)
    (ϑ : D.MFoldTwist) (i : ℕ) (hi : i < D.m) (y : D.triangleBase z)
    (hy : D.triangleFirstLift z ϑ i y = 0) : y = 0 := by
  -- The point datum `pointDatum` is sharp for a level that fixes the copy of `y`.
  obtain ⟨C, -, h_rallis⟩ :=
    rallis_inner_product_cosetTerm (S := D.gridSpace i z 0 0) (T := D.gridSpace i z 0 (0 + 1))
      (D.paramsCorrespond_grid_succ_right z i 0 0 D.m.zero_le (by omega)
        (.inr rfl)).isEdge_jointHarmonic
      (D.two_mul_card_gridIndex_zero_lt z)
  have h_copy : D.triangleNegEquiv z i y = 0 :=
    (h_rallis _ _ (D.isSharp_pointDatum z ϑ i) _ (D.hasLevel_triangleNegEquiv z ϑ i y)).1 hy
  simpa using h_copy

/-- The inner product formula for `a = triangleFirstLift z ϑ i`, which copies a form from the corner
`(0, 0)` of the triangle `z` to `(i, 0)` and lifts it to `(i, 1)`. Here `i < D.m`, the number of
lifts of the data `D`. There is a constant `C` such that for every twist `ϑ`, every form `y` at the
corner fixed by the base level (`triangleBase`) and every form `x` at the corner, the series of the
terms `C * triangleRallisTerm` converges to `triangleGLCard z ϑ 0 * ⟪a x, a y⟫`; the first factor is
the order of the general linear group of the corner modulo `𝔪 = triangleModulus z ϑ`. -/
lemma exists_hasSum_triangleRallisTerm {P : Parameters} (D : Data P) (z : Bool) (i : ℕ)
    (hi : i < D.m) :
    ∃ C : ℂ, ∀ (ϑ : D.MFoldTwist) (y : D.triangleBase z) (x : D.TriangleForm z 0 0),
      HasSum (fun γ : D.TriangleCoset z ϑ ↦ C * D.triangleRallisTerm z ϑ i x y γ)
        (triangleGLCard z ϑ 0 * ⟪D.triangleFirstLift z ϑ i x, D.triangleFirstLift z ϑ i y⟫) := by
  -- Apply Rallis' inner product formula to the first edge of row `i` with the point datum
  -- `pointDatum`, which is sharp for a level that fixes the copy of `y`.
  obtain ⟨C, -, h_rallis⟩ :=
    rallis_inner_product_cosetTerm (S := D.gridSpace i z 0 0) (T := D.gridSpace i z 0 (0 + 1))
      (D.paramsCorrespond_grid_succ_right z i 0 0 D.m.zero_le (by omega)
        (.inr rfl)).isEdge_jointHarmonic
      (D.two_mul_card_gridIndex_zero_lt z)
  refine ⟨C, fun ϑ y x ↦ ?_⟩
  let term (γ : D.TriangleCoset z ϑ) : ℂ :=
    cosetTerm (card (D.GridIndex z 0 (0 + 1))) (D.gridChar ϑ (!z) (0 + i) (D.GridIndex z 0 (0 + 1)))
      (triangleModulus z ϑ).places.conjClosureᶜ (D.triangleNegEquiv z i x)
        (D.triangleNegEquiv z i y) γ
  have h_sum : HasSum
      (fun γ : D.TriangleCoset z ϑ ↦ C * (1 / card (D.GridIndex z 0 (0 + 1) × D.GridIndex z 0 0 →
        (triangleModulus z ϑ).ResidueRing) / triangleGLCard z ϑ 0) * term γ)
      ⟪D.triangleFirstLift z ϑ i x, D.triangleFirstLift z ϑ i y⟫ :=
    (h_rallis _ _ (D.isSharp_pointDatum z ϑ i) _ (D.hasLevel_triangleNegEquiv z ϑ i y)).2 _
  -- multiply by `triangleGLCard z ϑ 0`, which cancels against the mass of the datum
  refine (h_sum.mul_left (triangleGLCard z ϑ 0 : ℂ)).congr_fun fun γ ↦ ?_
  simp [term, cosetTerm, ← triangleNegEquiv_triangleRep, field, -Bool.cond_eq_ite]

/-- Injectivity and inner product formula for `a = triangleFirstLift z ϑ i`, which copies a form
from the corner `(0, 0)` of the triangle `z` to `(i, 0)` and lifts it to `(i, 1)`. Here `i < D.m`,
the number of lifts of the data `D`. There is a constant `C` such that for every twist `ϑ` and every
form `y` at the corner fixed by `triangleBaseLevel` (`triangleBase`) two statements hold. (a) If `v`
satisfies `⟪v, x⟫ = ⟪a y, a x⟫` for all `x`, then `v` lies in `triangleBase`, and `v = 0` implies
`y = 0`. (b) For every form `x` at the corner, the series of the terms `C * triangleRallisTerm`,
multiples of `⟪x, g y⟫`, over the cosets `TriangleCoset` of the finite points `g` modulo those
integral off `𝔪 = triangleModulus z ϑ` and its conjugate, converges to
`triangleGLCard z ϑ 0 * ⟪a x, a y⟫`; the first factor is the order of the general linear group of
the corner modulo `𝔪`. -/
theorem exists_hasSum_inner_triangleFirstLift {P : Parameters} (D : Data P) (z : Bool) (i : ℕ)
    (hi : i < D.m) :
    ∃ C : ℂ, ∀ (ϑ : D.MFoldTwist) (y : D.triangleBase z),
      (∀ v : D.TriangleForm z 0 0,
        (∀ x : D.TriangleForm z 0 0, ⟪v, x⟫ = ⟪D.triangleFirstLift z ϑ i y,
          D.triangleFirstLift z ϑ i x⟫) →
          v ∈ D.triangleBase z ∧ (v = 0 → y = 0)) ∧
      ∀ x : D.TriangleForm z 0 0,
        HasSum (fun γ : D.TriangleCoset z ϑ ↦ C * D.triangleRallisTerm z ϑ i x y γ)
          (triangleGLCard z ϑ 0 * ⟪D.triangleFirstLift z ϑ i x, D.triangleFirstLift z ϑ i y⟫) := by
  obtain ⟨C, h_sum⟩ := D.exists_hasSum_triangleRallisTerm z i hi
  refine ⟨C, fun ϑ y ↦ ⟨fun v hv ↦ ⟨?_, fun hv_zero ↦ ?_⟩, h_sum ϑ y⟩⟩
  · exact D.mem_triangleBase_of_inner_eq_inner_triangleFirstLift z ϑ i hi y hv
  · -- if `v = 0` then the lift of `y` has norm zero
    apply D.eq_zero_of_triangleFirstLift_eq_zero z ϑ i hi y
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← hv, hv_zero, inner_zero_left]

-- The index type of the node `(i, n + 1)` unfolds to a sum type, and `kernelPair l s false` to
-- `typeKernel l s`; rewriting below has to see through both.
attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

omit [CMType E] [WeilData E] [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] in
/-- Every polynomial `P` is the signed transpose `flipPoly s t` of the polynomial obtained from some
`Q` by conjugating the coefficients. -/
lemma exists_flipPoly_map_conj_eq (s : N → ℤˣ) (t : N' → ℤˣ)
    (P : MvPolynomial (NumberField.InfinitePlace E × N × N') ℂ) :
    ∃ Q : MvPolynomial (NumberField.InfinitePlace E × N' × N) ℂ,
      flipPoly s t (MvPolynomial.map conj Q) = P := by
  -- The same map with the two sign vectors exchanged undoes it, because the signs square to `1`.
  refine ⟨flipPoly t s (P.map conj), ?_⟩
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    have h_var : flipPoly s t (.map conj (flipPoly t s (.map conj (.X v)))) = .X v := by
      -- `zsmul_eq_mul` is excluded so that the two signs meet in one scalar
      simp [flipPoly, Int.cast_smul_eq_zsmul, pairSign, -zsmul_eq_mul, smul_smul, ← Units.val_mul,
        mul_comm (t _)]
    simp only [map_mul, hp, h_var]

/-! ### Left and reversed pairs, descents and ascents -/

variable {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (i n : ℕ)

/-- The kernels at infinity of the node `(i, n)` of the triangle: that of the parameter `gridParam`
for `b = false`, and that of its negative for `b = true`. -/
abbrev triangleKernel (b : Bool) : GInf D.E (D.gridSigns z i 0 n) → ℂ :=
  kernelPair (D.gridParam z i 0 n) (D.gridSigns z i 0 n) b

/-- The character of the left pairs that add the block `i + 1`, on a space with index type `M`: the
inverse of the character `gridChar ϑ (!z) (0 + i)` of the first lift `triangleLift z ϑ i 0` of row
`i`, times `upsilonU1` (the splitting character on the norm-one ideles) to the rank of the space. -/
abbrev leftPairChar (M : Type) [Fintype M] : AutChar D.E :=
  (D.gridChar ϑ (!z) (0 + i) M)⁻¹ * upsilonU1 ^ card M

/-- Polynomial data at infinity for an edge from a node in column `n` to a node in column `n'`. -/
abbrev EdgePoly (n' : ℕ) : Type :=
  MvPolynomial (NumberField.InfinitePlace D.E × D.GridIndex z 0 n' × D.GridIndex z 0 n) ℂ

/-- Finite data for an edge from a node in column `n` to a node in column `n'`. -/
abbrev EdgeDatum (n' : ℕ) : Type :=
  Matrix (D.GridIndex z 0 n') (D.GridIndex z 0 n) (triangleModulus z ϑ).ResidueRing → ℂ

/-- The polynomial `Φ` makes an edge (`IsEdgeFamily`) along the left pair, from the node
`(i + 1, n)` to the node `(i, n + 1)`, with the characters `leftPairChar` of row `i`. -/
abbrev IsLeftPair (Φ : D.EdgePoly z n (n + 1)) : Prop :=
  IsEdgeFamily (fun ϑ : D.MFoldTwist ↦ D.leftPairChar z ϑ i) (D.triangleKernel z (i + 1) n)
    (D.triangleKernel z i (n + 1)) true Φ

/-- The polynomial `Φ` makes an edge along the reversed pair, from the node `(i, n + 1)` to the
node `(i + 1, n)`, each space with its character in `IsLeftPair`. -/
abbrev IsReversedPair (Φ : D.EdgePoly z (n + 1) n) : Prop :=
  IsEdgeFamily (fun ϑ : D.MFoldTwist ↦ D.leftPairChar z ϑ i) (D.triangleKernel z i (n + 1))
    (D.triangleKernel z (i + 1) n) true Φ

/-- The transposed lift along the left pair, from forms at the node `(i, n + 1)` to forms at the
node `(i + 1, n)`, with polynomial `Φ` and finite datum `Ψ`. -/
abbrev triangleTransposedLift (Φ : D.EdgePoly z n (n + 1)) (Ψ : D.EdgeDatum z ϑ n (n + 1)) :
    D.TriangleForm z i (n + 1) →ₗ[ℂ] D.TriangleForm z (i + 1) n :=
  modTransposedLift (D.gridSpace (i + 1) z 0 n) (D.gridSpace i z 0 (n + 1)) (D.leftPairChar z ϑ i) Φ
    Ψ
    (typeKernel (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1)))
    (typeKernel (D.gridParam z (i + 1) 0 n) (D.gridSigns z (i + 1) 0 n))

/-- The transposed lift along the reversed pair, from forms at the node `(i + 1, n)` to forms at the
node `(i, n + 1)`, with polynomial `Φ` and finite datum `Ψ`. -/
abbrev triangleReversedLift (Φ : D.EdgePoly z (n + 1) n) (Ψ : D.EdgeDatum z ϑ (n + 1) n) :
    D.TriangleForm z (i + 1) n →ₗ[ℂ] D.TriangleForm z i (n + 1) :=
  modTransposedLift (D.gridSpace i z 0 (n + 1)) (D.gridSpace (i + 1) z 0 n) (D.leftPairChar z ϑ i) Φ
    Ψ
    (typeKernel (D.gridParam z (i + 1) 0 n) (D.gridSigns z (i + 1) 0 n))
    (typeKernel (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1)))

/-- The theta lift from the node `(i, n)` to the node `(i, n + 1)` with an arbitrary finite datum
`Ψ`; `triangleLift` is the case of the point datum `pointDatum`. -/
abbrev triangleDatumLift (Ψ : D.EdgeDatum z ϑ n (n + 1)) :
    D.TriangleForm z i n →ₗ[ℂ] D.TriangleForm z i (n + 1) :=
  modLift (D.gridSpace i z 0 n) (D.gridSpace i z 0 (n + 1)) (gridChar ϑ (!z) (n + i))
    (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1)) Ψ
    (typeKernel (D.gridParam z i 0 n) (D.gridSigns z i 0 n))
    (typeKernel (D.gridParam z i 0 (n + 1)) (D.gridSigns z i 0 (n + 1)))

lemma triangleLift_eq_triangleDatumLift :
    D.triangleLift z ϑ i n = D.triangleDatumLift z ϑ i n
      (pointDatum (triangleModulus z ϑ).ResidueRing) :=
  rfl

variable {i n}

/-- The transposed lift `triangleTransposedLift` with finite datum `Ψ` equals the sum, over matrices
`η` modulo `triangleModulus z ϑ`, of `Ψ η` times the lift with the datum `Pi.single η 1`. -/
lemma triangleTransposedLift_eq_sum (Φ : D.EdgePoly z n (n + 1)) (Ψ : D.EdgeDatum z ϑ n (n + 1))
    (y : D.TriangleForm z i (n + 1)) :
    D.triangleTransposedLift z ϑ i n Φ Ψ y =
      ∑ η : Matrix (D.GridIndex z 0 (n + 1)) (D.GridIndex z 0 n) (triangleModulus z ϑ).ResidueRing,
        Ψ η • D.triangleTransposedLift z ϑ i n Φ (Pi.single η 1) y := by
  apply modTransposedLift_eq_sum

/-- The reversed lift `triangleReversedLift` with finite datum `Ψ` equals the sum, over matrices `η`
modulo `triangleModulus z ϑ`, of `Ψ η` times the lift with the datum `Pi.single η 1`. -/
lemma triangleReversedLift_eq_sum (Φ : D.EdgePoly z (n + 1) n) (Ψ : D.EdgeDatum z ϑ (n + 1) n)
    (y : D.TriangleForm z (i + 1) n) :
    D.triangleReversedLift z ϑ i n Φ Ψ y =
      ∑ η : Matrix (D.GridIndex z 0 n) (D.GridIndex z 0 (n + 1)) (triangleModulus z ϑ).ResidueRing,
        Ψ η • D.triangleReversedLift z ϑ i n Φ (Pi.single η 1) y := by
  apply modTransposedLift_eq_sum

/-- The Fourier transform of the complex conjugate of a finite datum, a datum for the edge read
backwards. -/
abbrev fourierDatum {n' : ℕ} (Ψ : D.EdgeDatum z ϑ n n') : D.EdgeDatum z ϑ n' n :=
  matrixFourier (triangleModulus z ϑ).primAddChar (star Ψ)

/-- For `i + n < D.m`, the kernels, characters and polynomial of the lift from the node `(i, n)` to
the node `(i, n + 1)` form an edge (`IsEdgeFamily`). -/
lemma isEdgeFamily_triangleKernel (h_lt : i + n < D.m) :
    IsEdgeFamily (fun ϑ : D.MFoldTwist ↦ D.gridChar ϑ (!z) (n + i)) (D.triangleKernel z i n)
      (D.triangleKernel z i (n + 1)) false (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1)) :=
  isEdgeFamily_of_paramsCorrespond _ false (fun ϑ ↦ gridChar_hasWeight ϑ (!z) (n + i) _)
    (fun ϑ ↦ gridChar_hasWeight ϑ (!z) (n + i) _)
    (D.paramsCorrespond_grid_succ_right z i 0 n D.m.zero_le (by omega) (.inr rfl))

lemma exists_isLeftPair (h_lt : i + n < D.m) :
    ∃ Φ : D.EdgePoly z n (n + 1), D.IsLeftPair z i n Φ := by
  refine ⟨_, isEdgeFamily_of_paramsCorrespond _ true (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) ?_⟩
  rw [zero_add]
  exact (D.paramsCorrespond_leftPair z h_lt).1

lemma exists_isReversedPair (h_lt : i + n < D.m) :
    ∃ Φ : D.EdgePoly z (n + 1) n, D.IsReversedPair z i n Φ := by
  refine ⟨_, isEdgeFamily_of_paramsCorrespond _ true (fun _ ↦ inferInstance)
    (fun _ ↦ inferInstance) ?_⟩
  rw [zero_add]
  exact (D.paramsCorrespond_leftPair z h_lt).2

end Data

end New

end TriangleArrows

end

end GrhPort1

-- New.UpperBound.Objects.RowChain
section GrhPort2

/-!
# The chain of theta lifts ι_μ along the spaces Y_j: level, character and 𝖦-equivariance

This file defines the theta lifts `New.Data.liftY` from forms on Y_j to forms on Y_{j+1} and their
composite, the chain ι_μ = `New.Data.lowerChain`, for a tame character ϑ with modulus Q. It
determines the level and character of the image on Y_m and shows that the chain commutes with
𝖦 = ∏ GL_r(𝔽_w). The basis of Y_j is indexed by `New.BlockIndex`, a block 0 of size r followed by
j blocks of size t; `New.blockNumber` is the number of the block.

## Main definitions and results

* `New.Data.lowerChain`, `New.Data.lowerChainAtLevel`: the chain; it lands in the level
  `New.Data.lastLevel`, cut out by `New.Data.lastResidueLevel`, with the character
  `New.Data.lastLevelChar`.
* `New.Data.algFormRep_lowerChain`: how block triangular elements act on the image;
  `New.Data.lowerChain_principalRep`: the chain commutes with 𝖦 = ∏ GL_r(𝔽_w) (`New.Data.chosenGL`).

Notions from other files:
* `New.Data.TameChar`: a character of U(1)(𝔸) of weight 0 with tame part supported on a finite set Q
  of places of norm prime to MN, Q disjoint from its conjugate.
* `New.algFormRep`: right translation by the finite adelic unitary group on algebraic forms of a
  given weight; the weight λ° on Y_m has column numbers `New.Data.columnsY` and determinant exponent
  `New.Data.lastEntry` m.
* `New.Data.spaceY`: the hermitian space Y_j with its lattice 𝖬_j.
* `New.Data.levelPlaces`: the chosen places above p₀, p₁ and the places of the modulus Q of ϑ.
* `New.Data.pointDatumY`: the finite datum on Hom(Y_j, Y_{j+1}), the indicator of the inclusion
  modulo the level places and the vacuum elsewhere.
-/

noncomputable section

section RowChain

open New Space LevelPlaces Matrix Fin Units

/-- The number, from 0 to j, of the block containing an index: 0 on R and l on the l-th copy of
T. -/
def New.blockNumber {R T : Type} : ∀ j : ℕ, BlockIndex R T j → Fin (j + 1)
  | 0 => 0
  | j + 1 => castSucc ∘ blockNumber j ⊕ᵥ fun _ ↦ last (j + 1)

/-- An index has block number 0 if and only if it lies in the image of the first block R. -/
lemma New.blockNumber_eq_zero_iff {R T : Type} (j : ℕ) :
    ∀ i : BlockIndex R T j, blockNumber j i = 0 ↔ i ∈ Set.range (BlockIndex.firstBlock j) := by
  induction j with
  | zero => tauto
  | succ j ih =>
    -- `BlockIndex.firstBlock (j + 1)` is `Sum.inl` after `BlockIndex.firstBlock j`.
    change ∀ i : BlockIndex R T (j + 1),
      blockNumber (j + 1) i = 0 ↔ ∃ r : R, Sum.inl (BlockIndex.firstBlock j r) = i
    simpa!

namespace New.Data

variable {P : Parameters} {D : Data P}

instance (j : ℕ) : Nonempty (D.Y j) := .map (BlockIndex.firstBlock j) inferInstance

/-- The forms on U(Y_j) of the type given by the parameter `New.Data.paramY` and the signs of Y_j,
with the Petersson product. -/
abbrev FormY (j : ℕ) : Type := (D.spaceY j).Form (typeKernel (D.paramY j) (D.signsY j))

variable (D) in
/-- The joint harmonic of lift j + 1: the product over the infinite places of the chosen joint
harmonics for the parameters and signs of Y_j and Y_{j+1}. The splitting character on a space of
rank n has weight ⌊n/2⌋ − w_{j+1}(τ) at τ. -/
abbrev harmonicY (j : ℕ) : MvPolynomial (NumberField.InfinitePlace D.E × D.Y (j + 1) × D.Y j) ℂ :=
  jointHarmonic (D.gridWeight true j (D.Y j)) (D.gridWeight true j (D.Y (j + 1)))
    (D.paramY j) (D.paramY (j + 1)) (D.signsY j) (D.signsY (j + 1))

/-- The datum φ ⊗ Υ on Hom(Y_j, Y_{j+1}) of lift j + 1: the joint harmonic at infinity and the
finite datum `New.Data.pointDatumY`. -/
abbrev datumY (ϑ : D.TameChar) (j : ℕ) : 𝒮 ((D.spaceY j).hom (D.spaceY (j + 1))) :=
  (hom (D.spaceY j) (D.spaceY (j + 1))).integrated
    (Fock.polyVector _ (D.harmonicY j)) (pointDatumY ϑ j).val

/-- For j < m the doubled parameters `New.Data.paramY` of Y_j and Y_(j+1), with their signs,
correspond (`New.ParamsCorrespond`) for the weights `New.Data.gridWeight` of the characters of lift
j + 1. -/
lemma paramsCorrespond_paramY {j : ℕ} (hj : j < D.m) :
    ParamsCorrespond (D.gridWeight true j (D.Y j)) (D.gridWeight true j (D.Y (j + 1)))
      (D.paramY j) (D.paramY (j + 1)) (D.signsY j) (D.signsY (j + 1)) :=
  -- The node `(0, j)` of the grid is the space `Y_j`, and lift `j + 1` is a step of the grid.
  D.paramsCorrespond_grid_succ_right false 0 0 j D.m.zero_le hj (.inl rfl)

/-- For j < m the datum `New.Data.datumY` ϑ j of lift j + 1 is an arrow (`New.IsArrow`: a kernel
whose lifts take forms of the source type to forms of the target type) both ways: (a) from forms on
Y_j to forms on Y_(j+1), and (b) for the swapped Weil representation, from forms of the conjugate
type on Y_(j+1) to forms of the conjugate type on Y_j. -/
lemma isArrow_datumY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) :
    -- (a)
    IsArrow (thetaKernelY ϑ j) (typeKernel (D.paramY j) (D.signsY j))
      (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j) ∧
    -- (b)
    IsArrow (thetaKernelY ϑ j).swap (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))
      (star (typeKernel (D.paramY j) (D.signsY j))) (datumY ϑ j) :=
  -- The parameters of `Y_j` and `Y_(j+1)` correspond, so the joint harmonic is an edge; an edge
  -- tensored with a finite datum is an arrow both ways.
  (paramsCorrespond_paramY hj).isEdge_jointHarmonic.isArrow _ _ (pointDatumY ϑ j).prop

/-- For j < m the datum `New.Data.datumY` ϑ j of lift j + 1 is an arrow from forms on Y_j to forms
on Y_(j+1). -/
lemma isArrow_thetaKernelY_datumY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) :
    IsArrow (thetaKernelY ϑ j) (typeKernel (D.paramY j) (D.signsY j))
      (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j) :=
  (isArrow_datumY ϑ hj).left

/-- For j < m the datum `New.Data.datumY` ϑ j of lift j + 1 is an arrow for the swapped Weil
representation, from forms of the conjugate type on Y_(j+1) to forms of the conjugate type on
Y_j. -/
lemma isArrow_swap_thetaKernelY_datumY (ϑ : D.TameChar) {j : ℕ} (hj : j < D.m) :
    IsArrow (thetaKernelY ϑ j).swap (star (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))))
      (star (typeKernel (D.paramY j) (D.signsY j))) (datumY ϑ j) :=
  (isArrow_datumY ϑ hj).right

/-- Lift j + 1, from forms on Y_j to forms on Y_{j+1}: the theta lift with datum `New.Data.datumY`,
multiplied by the index in K₀ of the level `New.Data.levelY`. -/
def liftY (ϑ : D.TameChar) (j : ℕ) : D.FormY j →ₗ[ℂ] D.FormY (j + 1) :=
  (stdLevelIndex (levelY ϑ j) : ℂ) •
    formLift (thetaKernelY ϑ j) (typeKernel (D.paramY j) (D.signsY j))
      (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j)

/-- The group of reductions that cuts out the level on Y_m: the families in ∏_w GL(Y_m mod w), w
over the level places, that are 1 at the chosen places above p₀, p₁ (the left summand) and block
upper triangular at the places of Q (the right summand). -/
def lastResidueLevel (ϑ : D.TameChar) :
    Subgroup
      (∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
        GL (D.Y D.m) (ResField ((D.levelPlaces ϑ).placeAt x))) :=
  Subgroup.pi Set.univ fun
    | Sum.inl _ => ⊥
    | Sum.inr _ => parabolic (blockNumber D.m)

/-- A family lies in `New.Data.lastResidueLevel` if and only if it is 1 at the chosen places above
p₀, p₁ and block upper triangular at the places of Q. -/
lemma mem_lastResidueLevel (ϑ : D.TameChar) {g : LevelReductionsY ϑ D.m} :
    g ∈ lastResidueLevel ϑ ↔
      (∀ x : (D.levelPlaces ϑ).ChosenIndex, g (Sum.inl x) = 1) ∧
      ∀ x : (D.levelPlaces ϑ).TwistIndex, g (Sum.inr x) ∈ parabolic (blockNumber D.m) := by
  simp only [lastResidueLevel, Subgroup.mem_pi, Set.mem_univ, forall_const, Sum.forall,
    Subgroup.mem_bot]

/-- A family in `New.Data.lastResidueLevel` is 1 at the chosen places above p₀, p₁. -/
lemma eq_one_of_mem_lastResidueLevel (ϑ : D.TameChar) {g : LevelReductionsY ϑ D.m}
    (hg : g ∈ lastResidueLevel ϑ) (x : (D.levelPlaces ϑ).ChosenIndex) :
    g (Sum.inl x) = 1 :=
  ((mem_lastResidueLevel ϑ).mp hg).left x

/-- For a tame character ϑ, the component of a family in `New.Data.lastResidueLevel` at any level
place (a chosen place above p₀, p₁ or a place of the modulus Q of ϑ) is block upper triangular for
the blocks `New.blockNumber` of Y_m. -/
lemma mem_parabolic_of_mem_lastResidueLevel (ϑ : D.TameChar) {g : LevelReductionsY ϑ D.m}
    (hg : g ∈ lastResidueLevel ϑ)
    (x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex) :
    g x ∈ parabolic (blockNumber D.m) := by
  obtain ⟨h_one, h_tri⟩ := (mem_lastResidueLevel ϑ).mp hg
  cases x with
  | inl x =>
    rw [h_one x]
    exact one_mem _
  | inr x => exact h_tri x

/-- The level J_m on the last space Y_m of the chain: the elements of K₀ = `New.stdLevel` that are 1
modulo the chosen places above p₀, p₁ and block upper triangular modulo each place of Q. -/
abbrev lastLevel (ϑ : D.TameChar) : Subgroup (Gf D.E (D.Y D.m)) :=
  levelOf (D.levelPlaces ϑ).placeAt (lastResidueLevel ϑ)

/-- The composite of the first j theta lifts along Y₀, …, Y_j for the twist ϑ, from forms of
principal level at the chosen places on Y₀ to forms on Y_j. -/
def lowerChainUpTo (ϑ : D.TameChar) (j : ℕ) : D.principalForms (D.spaceY 0) →ₗ[ℂ] D.FormY j :=
  compUpTo (liftY ϑ) j ∘ₗ (D.principalForms (D.spaceY 0)).subtype

/-- The map ι_μ for the twist ϑ: the composite of the m lifts from forms of principal level at the
chosen places on Y₀ to forms on Y_m, read as algebraic forms of weight λ°. The subscript μ stands
for the characters μ_j⁰ϑ^j = `D.chainChar ϑ j` (1 ≤ j ≤ m) of the lifts. -/
def lowerChain (ϑ : D.TameChar) :
    D.principalForms (D.spaceY 0) →ₗ[ℂ] AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
  (toAlgForm (D.spaceY D.m) D.isHCParam_paramY).toLinearMap ∘ₗ lowerChainUpTo ϑ D.m

/-- The determinants of the diagonal blocks of the upper left corner of a matrix on `j + 2` blocks
are those of its first `j + 1` diagonal blocks. -/
lemma det_toSquareBlock_toBlocks₁₁ (j : ℕ) {R : Type*} [CommRing R]
    (M : Matrix (D.Y (j + 1)) (D.Y (j + 1)) R) (l : Fin (j + 1)) :
    (M.toBlocks₁₁.toSquareBlock (blockNumber j) l).det =
      (M.toSquareBlock (blockNumber (j + 1)) l.castSucc).det := by
  let σ : {a : D.Y j // blockNumber j a = l} ≃ {a // blockNumber (j + 1) a = l.castSucc} :=
    .trans (.ofInjective _ (Sum.inl_injective.comp Subtype.val_injective))
      (.subtypeEquivRight (by simp! [eq_comm]))
  exact det_submatrix_equiv_self σ (M.toSquareBlock (blockNumber (j + 1)) l.castSucc)

/-- The determinant of a block upper triangular matrix on `j + 2` blocks is that of its upper left
corner times that of its last diagonal block. -/
lemma det_eq_det_toBlocks₁₁_mul (j : ℕ) {R : Type*} [CommRing R]
    {M : Matrix (D.Y (j + 1)) (D.Y (j + 1)) R} (hM : M.BlockTriangular (blockNumber (j + 1))) :
    M.det = M.toBlocks₁₁.det * (M.toSquareBlock (blockNumber (j + 1)) (last (j + 1))).det := by
  have h_corner : M.toBlocks₁₁.BlockTriangular (blockNumber j) :=
    fun a b hab ↦ hM (castSucc_lt_castSucc_iff.2 hab)
  simp [hM.det_fintype, prod_univ_castSucc, h_corner.det_fintype, det_toSquareBlock_toBlocks₁₁]

/-- Fix a tame character `ϑ` and assume that the datum of lift `j + 1` for `ϑ` is an arrow. Let `k`,
`k'` be integral finite points of `U(Y_(j+1))`, `U(Y_j)` with reductions `g`, `g'` at the level
places such that `g ι = ι g'` at each of them, for `ι` the matrix of the inclusion `Y_j → Y_(j+1)`.
Then the translate by `k` of the lift `liftY ϑ j z` of a form `z` is the lift of the translate of
`z` by `k'`, times the product over the level places of `ψ (det g) / ψ (det g')`, where
`ψ = chainTamePart ϑ j` is the tame part of the character of the lift. -/
lemma formRep_liftY (ϑ : D.TameChar) (j : ℕ)
    (h_arr : IsArrow (thetaKernelY ϑ j) (typeKernel (D.paramY j) (D.signsY j))
      (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) (datumY ϑ j))
    {k : stdLevel D.E (D.Y (j + 1))} {k' : stdLevel D.E (D.Y j)}
    {g : LevelReductionsY ϑ (j + 1)} {g' : LevelReductionsY ϑ j}
    (hk : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (hk' : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k' = g')
    (h_incl : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g x).val.submatrix id (D.inclY j) =
        inclMatrix (ResField ((D.levelPlaces ϑ).placeAt x)) (D.inclY j) * (g' x).val)
    (z : D.FormY j) :
    (D.spaceY (j + 1)).formRep (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) k.val
        (liftY ϑ j z) =
      (∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
          chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g x).val.det /
            chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g' x).val.det) •
        liftY ϑ j ((D.spaceY j).formRep (typeKernel (D.paramY j) (D.signsY j)) k'.val z) := by
  set c : ℂ := ∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
    chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g x).val.det /
      chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g' x).val.det
  -- Translation by `k` moves through the lift to `k'` on the form and `(k', k)` on the datum.
  have h_datum : (thetaKernelY ϑ j).ω ((1, k'.val), 1, k.val) (datumY ϑ j) = c • datumY ϑ j := by
    rw [datumY, pairWeil_integrated_fin, thetaKernelY_omega_pointDatumY_eq_smul ϑ j hk' hk h_incl,
      map_smul]
  simp only [liftY, LinearMap.smul_apply, map_smul, h_arr.formRep_formLift k'.val k.val, h_datum]
  exact smul_comm _ _ _

/-- Fix a tame character `ϑ` and `j ≤ m`. Let `k` be an element of K₀ (`stdLevel`, the stabiliser of
the standard lattice) on `Y_j` (`D.spaceY j`) whose reductions `g` at the level places are block
upper triangular and have block 0 equal to `s` (in `chosenGL`) at the chosen places. Then the
translate by `k` of `lowerChainUpTo ϑ j y`, the composite of the first `j` lifts applied to `y`, is
that composite applied to `c • (s · y)`, where `s · y` is the action `principalRep`. Here `c` is the
product over the level places and `l < j` of the tame character `chainTamePart ϑ l` of lift `l + 1`
at the determinant of the diagonal block `l + 1` of `g`. -/
lemma formRep_lowerChainUpTo_eq_lowerChainUpTo_smul (ϑ : D.TameChar) {j : ℕ} (hj : j ≤ D.m)
    (s : D.chosenGL)
    (y : D.principalForms (D.spaceY 0)) (k : stdLevel D.E (D.Y j)) (g : LevelReductionsY ϑ j)
    (hk : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (h_tri : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g x).val.BlockTriangular (blockNumber j))
    (h_first : ∀ x : (D.levelPlaces ϑ).ChosenIndex,
      (g (Sum.inl x)).val.submatrix (BlockIndex.firstBlock j) (BlockIndex.firstBlock j) =
        (s x).val) :
    (D.spaceY j).formRep (typeKernel (D.paramY j) (D.signsY j)) k.val (lowerChainUpTo ϑ j y) =
      lowerChainUpTo ϑ j
        ((∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, ∏ l : Fin j,
            chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
              ((g x).val.toSquareBlock (blockNumber j) l.succ).det) •
          D.principalRep (D.spaceY 0) s y) := by
  -- Induction on `j`: the last lift turns the action of `k` into that of a lift of the upper left
  -- block of `g`, up to the character value on the last diagonal block.
  induction j with
  | zero =>
    -- On `Y₀` the element `k` reduces to `s`, so it acts as the chosen lift of `s` does.
    have h_red : stdLevel.reduceFamily D.chosenPlace k = s := by
      subst hk
      exact funext fun x ↦ Units.ext (h_first x)
    rw [Finset.prod_eq_one fun x _ ↦ prod_univ_zero _, one_smul]
    exact (apply_liftResidue_eq (W := D.FormY 0) y k h_red).symm
  | succ j ih =>
    -- The upper left block `A x` of `g x` has the same diagonal blocks as `g x`, except the last.
    let ι : Type := (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex
    let A (x : ι) : Matrix (D.Y j) (D.Y j) (ResField ((D.levelPlaces ϑ).placeAt x)) :=
      (g x).val.toBlocks₁₁
    have hA_tri (x : ι) : (A x).BlockTriangular (blockNumber j) :=
      fun a b hab ↦ h_tri x (castSucc_lt_castSucc_iff.2 hab)
    have h_det (x : ι) : (g x).val.det =
        (A x).det * ((g x).val.toSquareBlock (blockNumber (j + 1)) (last (j + 1))).det :=
      det_eq_det_toBlocks₁₁_mul j (h_tri x)
    have hA_det (x : ι) : (A x).det ≠ 0 :=
      left_ne_zero_of_mul ((h_det x).symm.trans_ne (g x).det_ne_zero)
    let g' : LevelReductionsY ϑ j := fun x ↦ GeneralLinearGroup.mkOfDetNeZero (A x) (hA_det x)
    -- The lower left block of `g x` vanishes.
    have h_incl (x : ι) : (g x).val.submatrix id (D.inclY j) =
        inclMatrix (ResField ((D.levelPlaces ϑ).placeAt x)) (D.inclY j) * (g' x).val := by
      refine (eq_inclMatrix_mul_iff (D.inclY j)).2 ?_
      rintro (a | b) ha c
      · exact absurd ⟨a, rfl⟩ ha
      · exact h_tri x (castSucc_lt_last (blockNumber j c))
    let c_last : ℂ := ∏ x : ι, chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g x).val.det /
      chainTamePart ϑ j ((D.levelPlaces ϑ).placeAt x) (g' x).val.det
    let c_init : ℂ := ∏ x : ι, ∏ l : Fin j,
      chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
        ((g' x).val.toSquareBlock (blockNumber j) l.succ).det
    -- By `h_det` the new factor is `chainTamePart ϑ j` at the determinant of the last block.
    have h_scalar : c_last * c_init = ∏ x : ι, ∏ l : Fin (j + 1),
        chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
          ((g x).val.toSquareBlock (blockNumber (j + 1)) l.succ).det := by
      rw [mul_comm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      simp [g', A, prod_univ_castSucc, det_toSquareBlock_toBlocks₁₁, h_det, hA_det,
        MulChar.apply_eq_zero_iff]
    calc (D.spaceY (j + 1)).formRep (typeKernel (D.paramY (j + 1)) (D.signsY (j + 1))) k.val
          (liftY ϑ j (lowerChainUpTo ϑ j y))
      _ = c_last • liftY ϑ j ((D.spaceY j).formRep (typeKernel (D.paramY j) (D.signsY j))
            (liftResidue g').val (lowerChainUpTo ϑ j y)) :=
        formRep_liftY ϑ j (isArrow_thetaKernelY_datumY ϑ hj) hk (reduceFamily_liftResidue g') h_incl
          (lowerChainUpTo ϑ j y)
      _ = c_last • liftY ϑ j (lowerChainUpTo ϑ j (c_init • D.principalRep (D.spaceY 0) s y)) := by
        rw [ih (Nat.le_of_succ_le hj) _ g' (reduceFamily_liftResidue g') hA_tri h_first]
      _ = liftY ϑ j (lowerChainUpTo ϑ j ((c_last * c_init) • D.principalRep (D.spaceY 0) s y)) := by
        rw [map_smul, map_smul, map_smul, map_smul, smul_smul]
      _ = lowerChainUpTo ϑ (j + 1)
            ((∏ x : ι, ∏ l : Fin (j + 1), chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
                ((g x).val.toSquareBlock (blockNumber (j + 1)) l.succ).det) •
              D.principalRep (D.spaceY 0) s y) := by
        rw [h_scalar]
        rfl

/-- The law of the chain ι_μ = `lowerChain ϑ` of the m lifts with characters μ_j⁰ϑ^j, for a tame
character ϑ with modulus Q. Let k ∈ K₀ on Y_m have reductions g = (g_w) at the level places w that
are block upper triangular at every w and have block 0 equal to s ∈ 𝖦 at the chosen places. Then
k·ι_μ(y) = c · ι_μ(s·y), where c is the product over all w and all l < m of the tame character
`chainTamePart ϑ l` of lift l + 1 at w, evaluated on the determinant of the diagonal block l + 1 of
g_w. -/
lemma algFormRep_lowerChain (ϑ : D.TameChar) (s : D.chosenGL) (y : D.principalForms (D.spaceY 0))
    (k : stdLevel D.E (D.Y D.m)) (g : LevelReductionsY ϑ D.m)
    (hk : stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt k = g)
    (h_tri : ∀ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      (g x).val.BlockTriangular (blockNumber D.m))
    (h_first : ∀ x : (D.levelPlaces ϑ).ChosenIndex,
      (g (Sum.inl x)).val.submatrix (BlockIndex.firstBlock D.m) (BlockIndex.firstBlock D.m) =
        (s x).val) :
    algFormRep D.columnsY (D.lastEntry D.m) k.val (lowerChain ϑ y) =
      (∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, ∏ l : Fin D.m,
          chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
            ((g x).val.toSquareBlock (blockNumber D.m) l.succ).det) •
        lowerChain ϑ (D.principalRep (D.spaceY 0) s y) := by
  -- Pass from algebraic forms back to forms on `Y_m`; `toAlgForm` commutes with translation.
  let toAlg : D.FormY D.m ≃ₗ[ℂ] AlgForm (D.Y D.m) D.columnsY (D.lastEntry D.m) :=
    (D.spaceY D.m).toAlgForm D.isHCParam_paramY
  rw [← map_smul]
  calc algFormRep D.columnsY (D.lastEntry D.m) k.val (toAlg (lowerChainUpTo ϑ D.m y))
    _ = toAlg ((D.spaceY D.m).formRep (typeKernel (D.paramY D.m) (D.signsY D.m)) k.val
          (lowerChainUpTo ϑ D.m y)) :=
      (toAlgForm_formRep D.isHCParam_paramY k.val (lowerChainUpTo ϑ D.m y)).symm
    _ = toAlg (lowerChainUpTo ϑ D.m
          ((∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, ∏ l : Fin D.m,
              chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
                ((g x).val.toSquareBlock (blockNumber D.m) l.succ).det) •
            D.principalRep (D.spaceY 0) s y)) :=
      congrArg toAlg (formRep_lowerChainUpTo_eq_lowerChainUpTo_smul ϑ le_rfl s y k g hk h_tri
        h_first)

/-- The character of the level on Y_m: k ↦ ∏_w ∏_{l<m} ψ_{l,w}(det k_w^{(l+1)}), where w runs over
all level places (the chosen ones above p₀, p₁ and those of Q), k_w^{(l+1)} is the diagonal block
l + 1 of the component k_w (`New.blockHom`) and ψ_l = `New.Data.chainTamePart` ϑ l is the tame
character of lift l + 1. The chain of compositions reads from the right: component at w, block,
determinant, character. -/
def lastLevelChar (ϑ : D.TameChar) : lastResidueLevel ϑ →* ℂ :=
  ∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, ∏ l : Fin D.m,
    (chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)).toMonoidHom.comp
      (detMonoidHom.comp
        ((coeHom _).comp
          ((blockHom (blockNumber D.m) l.succ).comp
            ((Pi.evalMonoidHom _ x).restrict fun _ hg ↦
              mem_parabolic_of_mem_lastResidueLevel ϑ hg x))))

/-- Let ϑ be a tame character with modulus Q and y a form on Y₀ of principal level at the chosen
places. The level `lastLevel ϑ` consists of the k ∈ K₀ on Y_m that reduce to 1 at the chosen places
and are block upper triangular modulo the places of Q. Such a k multiplies the algebraic form
ι_μ(y) = `lowerChain ϑ y` by the value of `lastLevelChar ϑ` at the reductions (k_w) of k: the
product, over these places w and over l < m, of the tame character `chainTamePart ϑ l` of lift l + 1
at w, evaluated on the determinant of the diagonal block l + 1 of k_w. -/
lemma lowerChain_mem_levelSpace (ϑ : D.TameChar) (y : D.principalForms (D.spaceY 0)) :
    lowerChain ϑ y ∈ levelSpace (algFormRep D.columnsY (D.lastEntry D.m))
      (lastLevel ϑ)
      ((lastLevelChar ϑ).comp (levelOf.reduction (D.levelPlaces ϑ).placeAt
        (lastResidueLevel ϑ))) := by
  refine mem_levelSpace.2 fun k ↦ ?_
  -- The reduction `g` of `k` is block triangular, and trivial at the chosen places.
  obtain ⟨hk, hg_mem⟩ := mem_levelOf.1 k.prop
  set g : LevelReductionsY ϑ D.m :=
    stdLevel.reduceFamily (D.levelPlaces ϑ).placeAt ⟨k.val, hk⟩
  have h_tri (x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex) :
      (g x).val.BlockTriangular (blockNumber D.m) :=
    mem_parabolic_of_mem_lastResidueLevel ϑ hg_mem x
  have h_first (x : (D.levelPlaces ϑ).ChosenIndex) :
      (g (Sum.inl x)).val.submatrix (BlockIndex.firstBlock D.m) (BlockIndex.firstBlock D.m) =
        ((1 : D.chosenGL) x).val := by
    rw [eq_one_of_mem_lastResidueLevel ϑ hg_mem x]
    exact submatrix_one_embedding _
  -- Take `s = 1` in the law of the chain; its scalar is the value of `lastLevelChar` at `g`.
  have h_scalar : lastLevelChar ϑ ⟨g, hg_mem⟩ =
      ∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex, ∏ l : Fin D.m,
        chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
          ((g x).val.toSquareBlock (blockNumber D.m) l.succ).det := by
    simp only [lastLevelChar, MonoidHom.finsetProd_apply]
    rfl
  refine (algFormRep_lowerChain ϑ 1 y ⟨k.val, hk⟩ g rfl h_tri h_first).trans ?_
  rw [← h_scalar, map_one, Module.End.one_apply]
  rfl

/-- The map ι_μ with its target restricted to the space of algebraic forms on Y_m with level J_m
(`New.Data.lastLevel`) and the character `New.Data.lastLevelChar`. -/
def lowerChainAtLevel (ϑ : D.TameChar) :
    D.principalForms (D.spaceY 0) →ₗ[ℂ]
      LevelForm (D.levelPlaces ϑ) (lastResidueLevel ϑ) (lastLevelChar ϑ) D.columnsY
        (D.lastEntry D.m) :=
  (lowerChain ϑ).codRestrict _ (lowerChain_mem_levelSpace ϑ)

/-- For s in 𝖦, a chosen element of K₀ on Y_m reducing to diag(s, 1) at the chosen places above p₀,
p₁ and to 1 at Q. -/
def firstBlockLift (ϑ : D.TameChar) (s : D.chosenGL) :
    stdLevel D.E (BlockIndex D.RowIndex (Fin D.t) D.m) :=
  liftResidue (firstBlockHom (D.levelPlaces ϑ) (BlockIndex.firstBlock (T := Fin D.t) D.m) s)

/-- For a tame character ϑ with modulus Q, the chain ι_μ = `lowerChain ϑ` of the m lifts with
characters μ_j⁰ϑ^j commutes with the group 𝖦 = `D.chosenGL`: for s in 𝖦 and a form y of principal
level on Y₀, ι_μ(s·y) is the right translate of ι_μ(y) by `firstBlockLift ϑ s`, an element of K₀ on
Y_m that reduces to diag(s, 1) at the chosen places and to 1 at Q. -/
lemma lowerChain_principalRep (ϑ : D.TameChar) (s : D.chosenGL)
    (y : D.principalForms (D.spaceY 0)) :
    lowerChain ϑ (D.principalRep (D.spaceY 0) s y) =
      algFormRep D.columnsY (D.lastEntry D.m) (firstBlockLift ϑ s) (lowerChain ϑ y) := by
  -- Apply `algFormRep_lowerChain` to `g = diag (s, 1)`, whose diagonal blocks after the first are
  -- `1`.
  let g : LevelReductionsY ϑ D.m :=
    firstBlockHom (D.levelPlaces ϑ) (BlockIndex.firstBlock (T := Fin D.t) D.m) s
  have h_row (x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex) (a b : D.Y D.m)
      (ha : blockNumber D.m a ≠ 0) : g x a b = if a = b then 1 else 0 := by
    cases x with
    | inl x => exact extendGL_apply_of_notMem_range _ (s x) (by rwa [← blockNumber_eq_zero_iff]) b
    | inr x => rfl
  have h_first (x : (D.levelPlaces ϑ).ChosenIndex) :
      (g (Sum.inl x)).val.submatrix (BlockIndex.firstBlock D.m) (BlockIndex.firstBlock D.m) =
        (s x).val :=
    submatrix_extendGL _ (s x)
  have h_tri (x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex) :
      (g x).val.BlockTriangular (blockNumber D.m) := by
    -- An entry below the diagonal blocks lies off the diagonal, in a row outside block 0.
    intro a b hab
    rw [h_row x a b (Fin.ne_zero_of_lt hab), ite_eq_right fun h_eq : a = b ↦ hab.ne (by rw [h_eq])]
  have h_block (x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex)
      (l : Fin D.m) : (g x).val.toSquareBlock (blockNumber D.m) l.succ = 1 := by
    simp +contextual [← ext_iff, Matrix.one_apply, toSquareBlock_def, h_row]
  -- So all the character values in the law of the chain are 1.
  have h_scalar : ∏ x : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex,
      ∏ l : Fin D.m, chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x)
        ((g x).val.toSquareBlock (blockNumber D.m) l.succ).det = 1 := by
    simp [h_block]
  refine Eq.symm ((algFormRep_lowerChain ϑ s y (firstBlockLift ϑ s) g (reduceFamily_liftResidue g)
    h_tri h_first).trans ?_)
  rw [h_scalar, one_smul]

end New.Data

end RowChain

end

end GrhPort2

-- New.Determinant.Chain.TriangleNorms
section GrhPort3

/-!
# Orders of block triangular groups and Gram forms of chains in triangles

The group `New.parabolic (New.blockNumber j)` consists of the invertible block upper triangular
matrices whose diagonal blocks are one copy of `N` and `j` copies of `T`. Its order is
`#GL N R * (#GL T R) ^ j` times a power of `#R` whose exponent does not depend on the commutative
ring `R`.

An abstract triangle of spaces `F i n` has arrows `a t i n : F i n → F i (n + 1)` along row `i` and
`d t i n : F i (n + 1) → F (i + 1) n` down to the next row. The map `j i` embeds `V` in `F i 0`. The
arrows depend on a parameter `t : I`. An abstract relation `M c f` between functions `c : I → ℂ` and
`f : I → ℝ`, unital and multiplicative, is read "`c` has modulus `f`". For nonzero weights, weighted
chains along a row are injective on `V`. If the constants of the squares have prescribed moduli
`L r k`, the squares obey an adjoint law and the Gram forms of the first arrows are given, then the
Gram form of a full chain and the modulus of its constant are computed by induction. In the
application `F i n` is attached to the interval `[i + 1, i + n]`, the arrow `a` adds the greatest
element, and `d` stands for the adjoint of the map that adds the least element.

## Main definitions and results

* `New.exists_card_parabolic_blockNumber_eq`: the order of the group of block triangular matrices
  `New.parabolic (New.blockNumber j)`.
* `New.Exchange.IsTriangle`, `New.Exchange.weightedChain`: the conditions of a triangle; the
  weighted chain of a row.
* `New.Exchange.HasSquareModuli`: the moduli of the constants of the squares and the adjoint law.
* `New.Exchange.IsTriangle.eq_zero_of_weightedChain_eq_zero`: for nonzero weights, chains are
  injective on `V`.
* `New.Exchange.IsTriangle.exists_inner_weightedChain_eq`: for nonzero weights and under
  `HasSquareModuli`, the Gram form of a full chain is that of the product of the Gram operators
  `S t k` of the arrows `a t k 0`, times a ratio of weights and a constant of modulus `∏ L r k`.

Notions from other files:
* `New.BlockIndex N T j`, `New.blockNumber j`: the disjoint union of `N` and `j` copies of `T`, and
  the number of the block of an index (`0` on `N`, and `l` on the `l`-th copy of `T`).
* `New.compUpTo L j`: for linear maps `L i : M i → M (i + 1)`, the composite
  `L (j - 1) ∘ ⋯ ∘ L 0 : M 0 → M j`.
-/

/-! ## Order of a group of block triangular matrices -/

namespace New

open Matrix Fintype

variable {N T : Type}

/-- A matrix indexed by `BlockIndex N T (j + 1) = BlockIndex N T j ⊕ T`, the union of `N` and
`j + 1` copies of `T`, is block upper triangular for the numbering `blockNumber` of the blocks
exactly when its upper left corner is block upper triangular and its lower left corner vanishes. -/
lemma blockTriangular_fromBlocks_blockNumber_succ_iff {R : Type*} [Zero R] {j : ℕ}
    {A : Matrix (BlockIndex N T j) (BlockIndex N T j) R} {B : Matrix (BlockIndex N T j) T R}
    {C : Matrix T (BlockIndex N T j) R} {D : Matrix T T R} :
    (fromBlocks A B C D).BlockTriangular (blockNumber (R := N) (T := T) (j + 1)) ↔
      A.BlockTriangular (blockNumber (R := N) (T := T) j) ∧ C = 0 := by
  refine ⟨fun h ↦ ⟨fun a b hlt ↦ h (i := .inl a) (j := .inl b) (by simpa [blockNumber] using hlt),
    Matrix.ext fun a b ↦ h (i := .inr a) (j := .inl b) (by simp [blockNumber])⟩, ?_⟩
  rintro ⟨hA, rfl⟩ (a | a) (b | b) hlt
  · exact hA (by simpa [blockNumber] using hlt)
  · simp [blockNumber, ← Fin.top_eq_last] at hlt
  · simp
  · simp [blockNumber] at hlt

variable (N T) [Fintype N] [Fintype T] [DecidableEq T] [DecidableEq N]

/-- An invertible block upper triangular matrix with blocks `N` and `j + 1` copies of `T` is a
triple: such a matrix with `j` copies of `T`, an arbitrary upper right block and an invertible last
diagonal block. Hence the orders multiply. -/
lemma card_parabolic_blockNumber_succ (R : Type*) [CommRing R] (j : ℕ) :
    Nat.card (parabolic (R := R) (blockNumber (R := N) (T := T) (j + 1))) =
      Nat.card (parabolic (R := R) (blockNumber (R := N) (T := T) j)) *
        (Nat.card (Matrix (BlockIndex N T j) T R) * Nat.card (GL T R)) := by
  let P (k : ℕ) : Subgroup (GL (BlockIndex N T k) R) := parabolic (blockNumber k)
  let mat (u : P (j + 1)) : Matrix (BlockIndex N T j ⊕ T) (BlockIndex N T j ⊕ T) R :=
    (u : GL (BlockIndex N T (j + 1)) R).val
  have h_corners (u : P (j + 1)) :
      (mat u).toBlocks₁₁.BlockTriangular (blockNumber j) ∧ (mat u).toBlocks₂₁ = 0 := by
    rw [← blockTriangular_fromBlocks_blockNumber_succ_iff, fromBlocks_toBlocks]
    exact u.property
  have h_blocks (u : P (j + 1)) :
      fromBlocks (mat u).toBlocks₁₁ (mat u).toBlocks₁₂ 0 (mat u).toBlocks₂₂ = mat u := by
    rw [← (h_corners u).right, fromBlocks_toBlocks]
  have h_unit (u : P (j + 1)) : IsUnit (mat u).toBlocks₁₁ ∧ IsUnit (mat u).toBlocks₂₂ := by
    rw [← isUnit_fromBlocks_zero₂₁, h_blocks]
    exact Units.isUnit _
  let e : P (j + 1) ≃ P j × Matrix (BlockIndex N T j) T R × GL T R :=
    { toFun u :=
        (⟨(h_unit u).left.unit, (h_corners u).left⟩, (mat u).toBlocks₁₂, (h_unit u).right.unit)
      invFun := fun (x, y, z) ↦
        ⟨(isUnit_fromBlocks_zero₂₁ (B := y).mpr ⟨x.val.isUnit, z.isUnit⟩).unit,
          blockTriangular_fromBlocks_blockNumber_succ_iff.mpr ⟨x.property, rfl⟩⟩
      left_inv u := Subtype.ext (Units.ext (h_blocks u))
      right_inv := fun (x, y, z) ↦
        Prod.ext (Subtype.ext (Units.ext rfl)) (Prod.ext rfl (Units.ext rfl)) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod]

/-- The group `parabolic (blockNumber j)` of invertible block upper triangular matrices with one
diagonal block indexed by `N` and `j` diagonal blocks indexed by `T` has order
`#GL N R * (#GL T R) ^ j * #R ^ k`, with `k` independent of the commutative ring `R`. -/
lemma exists_card_parabolic_blockNumber_eq.{u} (j : ℕ) :
    ∃ k : ℕ, ∀ (R : Type u) [CommRing R],
      Nat.card (parabolic (R := R) (blockNumber (R := N) (T := T) j)) =
        Nat.card (GL N R) * Nat.card (GL T R) ^ j * Nat.card R ^ k := by
  induction j with
  | zero =>
    refine ⟨0, fun R _ ↦ ?_⟩
    have h_top : parabolic (R := R) (blockNumber (R := N) (T := T) 0) = (⊤ : Subgroup (GL N R)) :=
      eq_top_iff.mpr fun g _ a b hlt ↦ by simp [blockNumber] at hlt
    rw [h_top, pow_zero, pow_zero, mul_one, mul_one]
    exact Subgroup.card_top
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + card (BlockIndex N T j) * card T, fun R _ ↦ ?_⟩
    have h_matrix : Nat.card (Matrix (BlockIndex N T j) T R) =
        Nat.card R ^ (card (BlockIndex N T j) * card T) := by
      simp [Matrix, Nat.card_fun, ← pow_mul, mul_comm]
    rw [card_parabolic_blockNumber_succ, hk, h_matrix]
    ring

end New

/-! ## Triangles of arrows: injectivity and Gram forms of chains -/

section TriangleNorms

open ComplexInnerProductSpace Finset Module ComplexConjugate

namespace New.Exchange

variable {I V : Type}
  {F : ℕ → ℕ → Type} [∀ i n : ℕ, NormedAddCommGroup (F i n)]
  [∀ i n : ℕ, InnerProductSpace ℂ (F i n)]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (m : ℕ) (w : I → ℕ → ℕ) (M : (I → ℂ) → (I → ℝ) → Prop) (L : ℕ → ℕ → I → ℝ)
  (a : I → ∀ i n : ℕ, F i n →ₗ[ℂ] F i (n + 1))
  (d : I → ∀ i n : ℕ, F i (n + 1) →ₗ[ℂ] F (i + 1) n) (j : ∀ i : ℕ, V →ₗᵢ[ℂ] F i 0)

/-- The square at `(i, n)` commutes up to `β`: on `F i (n + 1)`, `w t n` times `a ∘ d` equals
`w t (n + 2) / conj (β t)` times `d ∘ a`. Where `β t = 0` the second scalar is `0`. -/
def SquareCommutes (i n : ℕ) (β : I → ℂ) : Prop :=
  ∀ (t : I) (y : F i (n + 1)),
    (w t n : ℂ) • a t (i + 1) n (d t i n y) =
      (w t (n + 2) / conj (β t) : ℂ) • d t i (n + 1) (a t i (n + 1) y)

/-- The adjoint law of the square at `(i, n)` with constant `κ`: every `z` in `F i (n + 2)` has an
adjoint vector `x` for `a`, and `⟪d x, y⟫ = κ t * ⟪d z, a y⟫` for all `y`. -/
def SquareAdjoint (i n : ℕ) (κ : I → ℂ) : Prop :=
  ∀ (t : I) (z : F i (n + 1 + 1)), ∃ x : F i (n + 1),
    (∀ y : F i (n + 1), ⟪a t i (n + 1) y, z⟫ = ⟪y, x⟫) ∧
    ∀ y : F (i + 1) n, ⟪d t i n x, y⟫ = κ t * ⟪d t i (n + 1) z, a t (i + 1) n y⟫

/-- A triangle of size `m` of inner product spaces `F i n` with arrows
`a t i n : F i n → F i (n + 1)` and `d t i n : F i (n + 1) → F (i + 1) n`, weights `w t n` and
isometries `j i : V → F i 0`. The squares commute up to scalars. On the copies of `V`, `a` is
adjoint to `d`, and `d ∘ a` maps each copy injectively to the next. -/
structure IsTriangle : Prop where
  /-- Each square, for `i + n + 2 ≤ m`, commutes up to a scalar function. -/
  square_commutes (i n : ℕ) (h : i + (n + 1) < m) : ∃ β : I → ℂ, SquareCommutes w a d i n β
  /-- On the copies of `V`, the first arrow `a` of row `i` is adjoint to `d`. -/
  first_adjoint (i : ℕ) (hi : i < m) (t : I) (y : V) (z : F i (0 + 1)) :
    ⟪z, a t i 0 (j i y)⟫ = ⟪d t i 0 z, j (i + 1) y⟫
  /-- `d ∘ a` maps the copy of `V` in row `i` to the copy of `V` in row `i + 1`. -/
  comp_mem_range (i : ℕ) (hi : i < m) (t : I) (y : V) :
    d t i 0 (a t i 0 (j i y)) ∈ Set.range (j (i + 1))
  /-- `d ∘ a` has trivial kernel on the copy of `V` in row `i`. -/
  eq_zero_of_first (i : ℕ) (hi : i < m) (t : I) (y : V) (hy : d t i 0 (a t i 0 (j i y)) = 0) : y = 0

/-- The moduli of the constants of the squares of a triangle of size `m`, and the adjoint law. -/
structure HasSquareModuli : Prop where
  /-- The constant `1` has modulus `1`. -/
  modulus_one : M 1 1
  /-- Moduli multiply. -/
  modulus_mul {c c' : I → ℂ} {f f' : I → ℝ} (hc : M c f) (hc' : M c' f') : M (c * c') (f * f')
  /-- The square at `(i, n)`, for `i + n + 2 ≤ m`, commutes up to a scalar function of modulus
  `L (i + 1) (i + 1 + n + 1)`. -/
  exists_modulus_commutes (i n : ℕ) (h : i + (n + 1) < m) :
    ∃ β : I → ℂ, M β (L (i + 1) (i + 1 + n + 1)) ∧ SquareCommutes w a d i n β
  /-- Each square, for `i + n + 2 ≤ m`, obeys the adjoint law with a constant of modulus `1`. -/
  square_adjoint (i n : ℕ) (h : i + (n + 1) < m) : ∃ κ : I → ℂ, M κ 1 ∧ SquareAdjoint a d i n κ

/-- The composite `F i 0 → F i n` of the first `n` arrows `a t i k` (`k < n`) of row `i`, each
multiplied by its weight `w t k`. -/
noncomputable abbrev weightedChain (t : I) (i : ℕ) : ∀ n : ℕ, F i 0 →ₗ[ℂ] F i n :=
  compUpTo fun k : ℕ ↦ (w t k : ℂ) • a t i k

lemma weightedChain_zero_apply (t : I) (i : ℕ) (y : F i 0) : weightedChain w a t i 0 y = y :=
  rfl

lemma weightedChain_succ_apply (t : I) (i n : ℕ) (y : F i 0) :
    weightedChain w a t i (n + 1) y = (w t n : ℂ) • a t i n (weightedChain w a t i n y) :=
  rfl

/-- `d` moves past the `n`-chain (the weighted composite of the first `n` arrows `a` of a row) up to
`β`: the `n`-chain of row `i + 1` after `d ∘ a` is `w t (n + 1) / (w t 1 * w t 0 * conj (β t))`
times `d` after the `(n + 1)`-chain of row `i`. Where `β t = 0` this scalar is `0`. -/
def ChainCommutes (i n : ℕ) (β : I → ℂ) : Prop :=
  ∀ (t : I) (y : F i 0),
    weightedChain w a t (i + 1) n (d t i 0 (a t i 0 y)) =
      (w t (n + 1) / (w t 1 * w t 0 * conj (β t)) : ℂ) • d t i n (weightedChain w a t i (n + 1) y)

/-- The arrow `a t i n` that follows the `n`-chain is adjoint to `d` on chains, up to `κ`:
`⟪z, a X⟫ = κ * ⟪d z, Y⟫` for all `z` and all `y` in `V`. Here `X` is the `n`-chain of row `i` at
`j i y`, and `Y` is the `n`-chain of row `i + 1` at `j (i + 1) y`. -/
def ChainAdjoint (i n : ℕ) (κ : I → ℂ) : Prop :=
  ∀ (t : I) (y : V) (z : F i (n + 1)),
    ⟪z, a t i n (weightedChain w a t i n (j i y))⟫ =
      κ t * ⟪d t i n z, weightedChain w a t (i + 1) n (j (i + 1) y)⟫

variable {m w M L a d j}

/-- Take weights `w t n`, arrows `a t i n : F i n → F i (n + 1)` along row `i` and maps
`d t i n : F i (n + 1) → F (i + 1) n` down a row, all depending on a parameter `t`. Let `X i n` be
the `n`-chain of row `i`, the weighted composite of its first `n` arrows. Suppose that for each `t`
`X (i + 1) n ∘ d ∘ a = (w (n + 1) / (w 1 * w 0 * conj β)) • d ∘ X i (n + 1)` on `F i 0`
(`ChainCommutes`) and `w n • a ∘ d = (w (n + 2) / conj β') • d ∘ a` on `F i (n + 1)`
(`SquareCommutes`). Then the first law holds with `n + 1` for `n` and `β * β'` for `β`. -/
lemma ChainCommutes.succ {i n : ℕ} {β β' : I → ℂ} (h_chain : ChainCommutes w a d i n β)
    (h_square : SquareCommutes w a d i n β') :
    ChainCommutes w a d i (n + 1) (β * β') := by
  intro t y
  set Y : F i (n + 1) := weightedChain w a t i (n + 1) y with hY
  set c : ℂ := w t (n + 1) / (w t 1 * w t 0 * conj (β t))
  calc
    weightedChain w a t (i + 1) (n + 1) (d t i 0 (a t i 0 y)) =
        c • (w t n : ℂ) • a t (i + 1) n (d t i n Y) := by
      rw [weightedChain_succ_apply, h_chain, map_smul, smul_comm]
    _ = c • (w t (n + 2) / conj (β' t) : ℂ) • d t i (n + 1) (a t i (n + 1) Y) := by rw [h_square]
    _ = (w t (n + 2) / (w t 1 * w t 0 * conj ((β * β') t)) : ℂ) •
        d t i (n + 1) (weightedChain w a t i (n + 1 + 1) y) := by
      rw [weightedChain_succ_apply, ← hY, map_smul, smul_smul, smul_smul, Pi.mul_apply, map_mul]
      congr 1
      ring

/-- Let `X i n` be the weighted composite of the first `n` arrows `a` of row `i`, applied to
`j i y`. Suppose `⟪z, a (X i n)⟫ = κ * ⟪d z, X (i + 1) n⟫` for all `y` and `z` (`ChainAdjoint`) and
that every `z` in `F i (n + 2)` has a vector `x` with `⟪a v, z⟫ = ⟪v, x⟫` and
`⟪d x, v'⟫ = κ' * ⟪d z, a v'⟫` for all `v`, `v'` (`SquareAdjoint`). Then the first law holds with
`n + 1` for `n` and `κ * κ'` for `κ`. -/
lemma ChainAdjoint.succ {i n : ℕ} {κ κ' : I → ℂ} (h_chain : ChainAdjoint w a d j i n κ)
    (h_square : SquareAdjoint a d i n κ') :
    ChainAdjoint w a d j i (n + 1) (κ * κ') := by
  -- Move the last arrow to the other side of the inner product: `x` is its adjoint vector at `z`.
  intro t y z
  obtain ⟨x, adjoint_a, adjoint_d⟩ : ∃ x : F i (n + 1),
      (∀ v : F i (n + 1), ⟪a t i (n + 1) v, z⟫ = ⟪v, x⟫) ∧
      ∀ v : F (i + 1) n, ⟪d t i n x, v⟫ = κ' t * ⟪d t i (n + 1) z, a t (i + 1) n v⟫ :=
    h_square t z
  rw [weightedChain_succ_apply, weightedChain_succ_apply]
  set X : F i n := weightedChain w a t i n (j i y)
  set Y : F (i + 1) n := weightedChain w a t (i + 1) n (j (i + 1) y)
  calc
    ⟪z, a t i (n + 1) ((w t n : ℂ) • a t i n X)⟫ = w t n * ⟪x, a t i n X⟫ := by
      rw [← inner_conj_symm, adjoint_a, inner_conj_symm, inner_smul_right]
    _ = w t n * (κ t * ⟪d t i n x, Y⟫) := by rw [h_chain]
    _ = (κ * κ') t * ⟪d t i (n + 1) z, (w t n : ℂ) • a t (i + 1) n Y⟫ := by
      rw [adjoint_d, inner_smul_right, Pi.mul_apply]
      ring

/-- Take a triangle of size `m` (`IsTriangle`): spaces `F i n` with arrows `a` along the rows and
maps `d : F i (n + 1) → F (i + 1) n`, such that `⟪v, a (j i y)⟫ = ⟪d v, j (i + 1) y⟫` on the
isometric copies `j i` of `V`. Read `M c f` as "the function `c` of the parameter `t : I` has
modulus `f`". Suppose that this relation is unital and multiplicative, that the squares commute up
to constants with the moduli `L`, and that every `z` at the corner of a square has a vector `x` with
`⟪a v, z⟫ = ⟪v, x⟫` and `⟪d x, v'⟫ = κ' * ⟪d z, a v'⟫`, where `M κ' 1` (`HasSquareModuli`). Then
for `i + n < m` there is `κ` with `M κ 1` and `⟪z, a (X i n)⟫ = κ * ⟪d z, X (i + 1) n⟫`
(`ChainAdjoint`), where `X i n` is the weighted composite of `n` arrows of row `i` at `j i y`. -/
lemma IsTriangle.exists_chainAdjoint (h_tri : IsTriangle m w a d j)
    (h_moduli : HasSquareModuli m w M L a d) (i n : ℕ) (hi : i + n < m) :
    ∃ κ : I → ℂ, M κ 1 ∧ ChainAdjoint w a d j i n κ := by
  induction n with
  | zero =>
    exact ⟨1, h_moduli.modulus_one, fun t y z ↦ by
      simp [weightedChain_zero_apply, h_tri.first_adjoint i hi]⟩
  | succ n ih =>
    obtain ⟨κ, hκ, h_chain⟩ := ih (by lia)
    obtain ⟨κ', hκ', h_square⟩ := h_moduli.square_adjoint i n hi
    exact ⟨κ * κ', by simpa using h_moduli.modulus_mul hκ hκ', h_chain.succ h_square⟩

/-- For nonzero weights, `d` moves past the empty chain with constant `1`. -/
lemma chainCommutes_zero [∀ (t : I) (n : ℕ), NeZero (w t n)] (i : ℕ) :
    ChainCommutes w a d i 0 1 := by
  intro t y
  simp [weightedChain_zero_apply, weightedChain_succ_apply, NeZero.ne, ← div_div]

/-- Take a triangle of size `m` with nonzero weights (`IsTriangle`): arrows `a` along the rows and
maps `d : F i (n + 1) → F (i + 1) n` whose squares commute up to scalars, and isometries
`j i : V → F i 0`. Let `X i n` be the weighted composite of the first `n` arrows of row `i`. For
`i + n < m` there is a function `β` of the parameter with
`X (i + 1) n ∘ d ∘ a = (w (n + 1) / (w 1 * w 0 * conj β)) • d ∘ X i (n + 1)` on `F i 0`
(`ChainCommutes`). -/
lemma IsTriangle.exists_chainCommutes [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) (i n : ℕ) (hi : i + n < m) :
    ∃ β : I → ℂ, ChainCommutes w a d i n β := by
  induction n with
  | zero => exact ⟨1, chainCommutes_zero i⟩
  | succ n ih =>
    obtain ⟨β, h_chain⟩ := ih (by lia)
    obtain ⟨β', h_square⟩ := h_tri.square_commutes i n hi
    exact ⟨β * β', h_chain.succ h_square⟩

/-- Take weights `w t n ≠ 0`, arrows `a t i n : F i n → F i (n + 1)` and maps
`d t i n : F i (n + 1) → F (i + 1) n`, with a parameter `t : I`. Suppose that the relation `M c f`,
read "`c` has modulus `f`", is unital and multiplicative and that for `i + n + 2 ≤ m` the square
`w n • a ∘ d = (w (n + 2) / conj β') • d ∘ a` on `F i (n + 1)` holds with some `β'` of modulus
`L (i + 1) (i + n + 2)` (part of `HasSquareModuli`). Let `X i n` be the weighted composite of the
first `n` arrows of row `i`. For `i + n < m` some `β` whose modulus is the product of the
`L (i + 1) k` over `i + 1 < k ≤ i + 1 + n` satisfies
`X (i + 1) n ∘ d ∘ a = (w (n + 1) / (w 1 * w 0 * conj β)) • d ∘ X i (n + 1)` (`ChainCommutes`). -/
lemma HasSquareModuli.exists_chainCommutes [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_moduli : HasSquareModuli m w M L a d) (i n : ℕ) (hi : i + n < m) :
    ∃ β : I → ℂ, M β (∏ k ∈ Ioc (i + 1) (i + 1 + n), L (i + 1) k) ∧ ChainCommutes w a d i n β := by
  induction n with
  | zero => exact ⟨1, by simpa [Ioc_self] using h_moduli.modulus_one, chainCommutes_zero i⟩
  | succ n ih =>
    obtain ⟨β, hβ, h_chain⟩ := ih (by lia)
    obtain ⟨β', hβ', h_square⟩ := h_moduli.exists_modulus_commutes i n hi
    refine ⟨β * β', ?_, h_chain.succ h_square⟩
    -- The product of the moduli gains the factor of the new square.
    rw [← add_assoc, prod_Ioc_succ_top (by lia)]
    exact h_moduli.modulus_mul hβ hβ'

/-- Take a triangle of size `m` with nonzero weights (`IsTriangle`): arrows `a` along the rows and
maps `d` down a row whose squares commute up to scalars, with `a` adjoint to `d` on the copies `j i`
of `V`. Let `X i n` be the weighted composite of the first `n` arrows of row `i`. For `i + n < m`
there are `β` and `κ`, functions of the parameter `t : I`, such that `X (i + 1) n ∘ d ∘ a = (w
(n + 1) / (w 1 * w 0 * conj β)) • d ∘ X i (n + 1)` (`ChainCommutes`). Moreover, under
`HasSquareModuli`, `κ * β` has modulus the product of the `L (i + 1) k` over `i + 1 < k ≤ i + 1 + n`
and `⟪z, a (X i n)⟫ = κ * ⟪d z, X (i + 1) n⟫` at the images of any `y` in `V` (`ChainAdjoint`). -/
lemma IsTriangle.exists_chainCommutes_and_chainAdjoint [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) (i n : ℕ) (hi : i + n < m) :
    ∃ β κ : I → ℂ,
      ChainCommutes w a d i n β ∧
      (HasSquareModuli m w M L a d →
        M (κ * β) (∏ k ∈ Ioc (i + 1) (i + 1 + n), L (i + 1) k) ∧ ChainAdjoint w a d j i n κ) := by
  by_cases h_moduli : HasSquareModuli m w M L a d
  · obtain ⟨β, hβ, h_commutes⟩ := h_moduli.exists_chainCommutes i n hi
    obtain ⟨κ, hκ, h_adjoint⟩ := h_tri.exists_chainAdjoint h_moduli i n hi
    exact ⟨β, κ, h_commutes,
      fun _ ↦ ⟨by simpa only [one_mul] using h_moduli.modulus_mul hκ hβ, h_adjoint⟩⟩
  · obtain ⟨β, h_commutes⟩ := h_tri.exists_chainCommutes i n hi
    exact ⟨β, 1, h_commutes, fun h_moduli' ↦ absurd h_moduli' h_moduli⟩

/-- Take a triangle of size `m` with nonzero weights (`IsTriangle`): spaces `F i n`, arrows `a`
along the rows and maps `d` down a row whose squares commute up to scalars, and isometries
`j i : V → F i 0` such that `d ∘ a` maps the image of `j i` injectively to that of `j (i + 1)`.
For `i + n ≤ m` and any parameter `t : I`, the weighted composite of the first `n` arrows of row
`i` is injective on the image of `V`: if it kills `j i y`, then `y = 0`. -/
lemma IsTriangle.eq_zero_of_weightedChain_eq_zero [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) {t : I} (n i : ℕ) (hi : i + n ≤ m) (y : V)
    (hy : weightedChain w a t i n (j i y) = 0) :
    y = 0 := by
  induction n generalizing i y with
  | zero => rwa [weightedChain_zero_apply, map_eq_zero_iff _ (j i).injective] at hy
  | succ n ih =>
    -- Pass to row `i + 1`: the chain there kills `x`, where `j x = d (a (j y))`.
    obtain ⟨β, h_commutes⟩ := h_tri.exists_chainCommutes i n (by lia)
    obtain ⟨x, hx⟩ := h_tri.comp_mem_range i (by lia) t y
    have h_next : weightedChain w a t (i + 1) n (j (i + 1) x) = 0 := by
      rw [hx, h_commutes, hy, map_zero, smul_zero]
    have hx_zero : x = 0 := ih (i + 1) (by lia) x h_next
    exact h_tri.eq_zero_of_first i (by lia) t y (by rw [← hx, hx_zero, map_zero])

/-- Take a triangle of size `m` with nonzero weights and `V ≠ 0` (`IsTriangle`): arrows `a` along
the rows and maps `d` down a row whose squares commute up to scalars, and isometries
`j i : V → F i 0` such that `d ∘ a` maps the image of `j i` injectively to that of `j (i + 1)`. Let
`X i n` be the weighted composite of the first `n` arrows of row `i` and let `i + n < m`. If `X
(i + 1) n ∘ d ∘ a = (w (n + 1) / (w 1 * w 0 * conj β)) • d ∘ X i (n + 1)` on `F i 0`, then `β`
vanishes at no parameter `t : I`. -/
lemma IsTriangle.ne_zero_of_chainCommutes [∀ (t : I) (n : ℕ), NeZero (w t n)] [Nontrivial V]
    (h_tri : IsTriangle m w a d j) {i n : ℕ} (hi : i + n < m) {β : I → ℂ}
    (h_commutes : ChainCommutes w a d i n β) (t : I) :
    β t ≠ 0 := by
  intro hβ_zero
  obtain ⟨y, hy⟩ := exists_ne (0 : V)
  obtain ⟨x, hx⟩ : ∃ x : V, j (i + 1) x = d t i 0 (a t i 0 (j i y)) :=
    h_tri.comp_mem_range i (by lia) t y
  -- The scalar of `ChainCommutes` is a quotient by `0`, that is `0`: the chain of row `i + 1`
  -- kills `x`.
  have h_next : weightedChain w a t (i + 1) n (j (i + 1) x) = 0 := by
    simp [hx, h_commutes t, hβ_zero]
  have hx_zero : x = 0 := h_tri.eq_zero_of_weightedChain_eq_zero n (i + 1) (by lia) x h_next
  exact hy (h_tri.eq_zero_of_first i (by lia) t y (by rw [← hx, hx_zero, map_zero]))

/-- Take a triangle of size `m` with nonzero weights and `V ≠ 0` (`IsTriangle`): arrows `a` along
the rows and maps `d` down a row whose squares commute up to scalars, with `d ∘ a` mapping each copy
`j i` of `V` injectively to the next. If for `i + n + 2 ≤ m` the square at `(i, n)` satisfies
`w n • a ∘ d = (w (n + 2) / conj β') • d ∘ a` on `F i (n + 1)`, then `β'` has no zero, so both sides
differ by a nonzero factor. -/
lemma IsTriangle.ne_zero_of_squareCommutes [∀ (t : I) (n : ℕ), NeZero (w t n)] [Nontrivial V]
    (h_tri : IsTriangle m w a d j) {i n : ℕ} (hi : i + (n + 1) < m) {β' : I → ℂ}
    (h_square : SquareCommutes w a d i n β') (t : I) :
    β' t ≠ 0 := by
  obtain ⟨β, h_chain⟩ := h_tri.exists_chainCommutes i n (by lia)
  have h_prod : β t * β' t ≠ 0 := h_tri.ne_zero_of_chainCommutes hi (h_chain.succ h_square) t
  exact right_ne_zero_of_mul h_prod

/-- For a parameter `t : I`, the Gram form of the `(n + 1)`-chain of row `i` is expressed through
the `n`-chain of row `i + 1`. This holds for `i + n < m` in a triangle of size `m` with nonzero
weights. Let `X i n` be the weighted composite of the first `n` arrows of row `i`. Suppose `X
(i + 1) n ∘ d ∘ a = (w (n + 1) / (w 1 * w 0 * conj β)) • d ∘ X i (n + 1)` on `F i 0`
(`ChainCommutes`). Suppose `⟪v, a (X i n (j i y))⟫ = κ * ⟪d v, X (i + 1) n (j (i + 1) y)⟫` for all
`y`, `v` (`ChainAdjoint`). Suppose also `j (i + 1) x' = d (a (j i x))`. Then the form of the longer
chain at `(x, z)` is `κ * β * (w 0 * w 1 * w n / w (n + 1))` times the form of the shorter chain at
`(x', z)`. -/
lemma IsTriangle.inner_weightedChain_succ [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) {i n : ℕ} (hi : i + n < m) {β κ : I → ℂ}
    (h_commutes : ChainCommutes w a d i n β) (h_adjoint : ChainAdjoint w a d j i n κ) {t : I}
    {x x' : V} (hx' : j (i + 1) x' = d t i 0 (a t i 0 (j i x))) (z : V) :
    ⟪weightedChain w a t i (n + 1) (j i x), weightedChain w a t i (n + 1) (j i z)⟫ =
      κ t * β t * (w t 0 * w t 1 * w t n / w t (n + 1)) *
        ⟪weightedChain w a t (i + 1) n (j (i + 1) x'),
          weightedChain w a t (i + 1) n (j (i + 1) z)⟫ := by
  rcases subsingleton_or_nontrivial V with h_trivial | h_nontrivial
  · simp [Subsingleton.elim z 0]
  have hβ : β t ≠ 0 := h_tri.ne_zero_of_chainCommutes hi h_commutes t
  set X : F i (n + 1) := weightedChain w a t i (n + 1) (j i x) with hX
  set X' : F (i + 1) n := weightedChain w a t (i + 1) n (j (i + 1) x')
  set Y : F (i + 1) n := weightedChain w a t (i + 1) n (j (i + 1) z)
  have chain_x' : X' = (w t (n + 1) / (w t 1 * w t 0 * conj (β t)) : ℂ) • d t i n X := by
    rw [hX, ← h_commutes, ← hx']
  have inner_chain_x' : ⟪X', Y⟫ = w t (n + 1) / (w t 1 * w t 0 * β t) * ⟪d t i n X, Y⟫ := by
    simp [chain_x', mul_comm]
  have hw (k : ℕ) : (w t k : ℂ) ≠ 0 := NeZero.ne _
  calc
    ⟪X, weightedChain w a t i (n + 1) (j i z)⟫ = w t n * (κ t * ⟪d t i n X, Y⟫) := by
      rw [weightedChain_succ_apply, inner_smul_right, h_adjoint]
    _ = κ t * β t * (w t 0 * w t 1 * w t n / w t (n + 1)) * ⟪X', Y⟫ := by
      rw [inner_chain_x']
      field [hβ, hw 0, hw 1, hw (n + 1)]

/-- Take a triangle of size `m` with nonzero weights (`IsTriangle`): arrows `a` along the rows and
maps `d` down a row, with `a` adjoint to `d` on the isometric copies `j i` of `V`. Suppose that the
relation `M c f`, read "`c` has modulus `f`", is multiplicative, that the squares
`w n • a ∘ d = (w (n + 2) / conj β) • d ∘ a` at `(i, n)` hold with `β` of modulus
`L (i + 1) (i + n + 2)`, and that they obey the adjoint law `SquareAdjoint` with constants of
modulus `1` (`HasSquareModuli`). Let `s : U → V` be a map, `S t i` endomorphisms of `U` for the
parameters `t : I`, and `C i` functions of modulus `1`, with
`w 0 * ⟪a x, a (s y)⟫ = C i * ⟪x, s (S t i y)⟫` for each row `i < m`. For `i + n = m` the weighted
composite of the `n` arrows of row `i` has the Gram form `κ * (w 0 * w 1 ^ n / w n) * ⟪x, s (T y)⟫`,
`T = S t i ⋯ S t (m - 1)`. The modulus of `κ` is the product of the `L r k` over `i < r < k ≤ m`. -/
lemma IsTriangle.exists_inner_weightedChain_eq [∀ (t : I) (n : ℕ), NeZero (w t n)]
    (h_tri : IsTriangle m w a d j) (h_moduli : HasSquareModuli m w M L a d)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    {s : U → V} (S : I → ℕ → End ℂ U) {C : ℕ → I → ℂ} (hC : ∀ i : ℕ, M (C i) 1)
    (hS : ∀ i < m, ∀ (t : I) (x : V) (y : U),
      w t 0 * ⟪a t i 0 (j i x), a t i 0 (j i (s y))⟫ = C i t * ⟪x, s (S t i y)⟫)
    (n i : ℕ) (hi : i + n = m) :
    ∃ κ : I → ℂ,
      M κ (∏ r ∈ Ioc i m, ∏ k ∈ Ioc r m, L r k) ∧
      ∀ (t : I) (x : V) (y : U),
        ⟪weightedChain w a t i n (j i x), weightedChain w a t i n (j i (s y))⟫ =
          κ t * (w t 0 * w t 1 ^ n / w t n) * ⟪x, s (((List.range' i n).map (S t)).prod y)⟫ := by
  -- Induction on `n`, from row `i + 1` to row `i`. The Gram form of the chain of row `i` at `x` is
  -- a multiple of that of the shorter chain of row `i + 1` at `x'`, where `j x' = d (a (j x))`;
  -- pairing with `x'` is the Gram form of the first arrow.
  induction n generalizing i with
  | zero =>
    obtain rfl : i = m := hi
    exact ⟨1, by simpa [Ioc_self] using h_moduli.modulus_one, fun t x y ↦ by
      simp [weightedChain_zero_apply, NeZero.ne]⟩
  | succ n ih =>
    have hin_lt : i + n < m := by lia
    have hi_lt : i < m := by lia
    have h_end : i + 1 + n = m := by lia
    obtain ⟨κ, hκ, gram_next⟩ := ih (i + 1) h_end
    obtain ⟨β, hβ, h_commutes⟩ : ∃ β : I → ℂ,
        M β (∏ k ∈ Ioc (i + 1) m, L (i + 1) k) ∧ ChainCommutes w a d i n β := by
      simpa only [h_end] using h_moduli.exists_chainCommutes i n hin_lt
    obtain ⟨κ', hκ', h_adjoint⟩ := h_tri.exists_chainAdjoint h_moduli i n hin_lt
    -- The squares between rows `i` and `i + 1` give the factors with `r = i + 1`.
    have h_modulus : M (κ' * β * κ * C i) (∏ r ∈ Ioc i m, ∏ k ∈ Ioc r m, L r k) := by
      rw [← prod_Ioc_consecutive _ i.le_succ hi_lt, Nat.Ioc_succ_singleton, prod_singleton]
      simpa only [one_mul, mul_one] using
        h_moduli.modulus_mul (h_moduli.modulus_mul (h_moduli.modulus_mul hκ' hβ) hκ) (hC i)
    refine ⟨κ' * β * κ * C i, h_modulus, fun t x y ↦ ?_⟩
    rw [List.range'_succ, List.map_cons, List.prod_cons, End.mul_apply]
    obtain ⟨x', hx'⟩ : ∃ x' : V, j (i + 1) x' = d t i 0 (a t i 0 (j i x)) :=
      h_tri.comp_mem_range i hi_lt t x
    set T : End ℂ U := ((List.range' (i + 1) n).map (S t)).prod
    have gram_first : w t 0 * ⟪x', s (T y)⟫ = C i t * ⟪x, s (S t i (T y))⟫ := by
      rw [← (j (i + 1)).inner_map_map, hx', ← h_tri.first_adjoint i hi_lt, hS i hi_lt]
    have hw (k : ℕ) : (w t k : ℂ) ≠ 0 := NeZero.ne _
    calc
      ⟪weightedChain w a t i (n + 1) (j i x), weightedChain w a t i (n + 1) (j i (s y))⟫ =
          κ' t * β t * (w t 0 * w t 1 * w t n / w t (n + 1)) *
            (κ t * (w t 0 * w t 1 ^ n / w t n) * ⟪x', s (T y)⟫) := by
        rw [h_tri.inner_weightedChain_succ hin_lt h_commutes h_adjoint hx', gram_next]
      _ = κ' t * β t * κ t * (w t 0 * w t 1 ^ (n + 1) / w t (n + 1)) * (w t 0 * ⟪x', s (T y)⟫) := by
        field [hw n, hw (n + 1)]
      _ = (κ' * β * κ * C i) t * (w t 0 * w t 1 ^ (n + 1) / w t (n + 1)) *
          ⟪x, s (S t i (T y))⟫ := by
        rw [gram_first, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply]
        ring

end New.Exchange

end TriangleNorms

end GrhPort3

-- New.Determinant.Exchange.OneSquare
section GrhPort4

/-!
# One square: up then down against down then up

The exchange identity `New.Exchange.exchange_identity` for the space `U₁ ⊕ U₂`, read as a statement
on theta lifts of forms from `U₁` to `U₂`: its kernels are products of kernels for `U₁` and `U₂`.

* `New.Exchange.pairTransposedLift_comp_pairLift_mul`,
  `New.Exchange.pairLift_comp_pairTransposedLift_mul`: the path up to `A` and down, and the path
  down to `A'` and up, transform by the tame character.
* `New.Exchange.IsSquare`: the conditions on the four pairs of a square.
* `New.Exchange.exists_sum_pairLift_comp_pairTransposedLift_eq_smul`: for four pairs with their own
  splitting characters, the two paths agree on matched functions up to the factor `κ / c`, where `κ`
  may be zero.
* `New.Exchange.one_square_identity_of_isEdgeFamily`: the case of two families of characters indexed
  by finite types, in the form of the relation `New.Exchange.SquareLaw`.

Notions from other files:
* `New.modDatum S T 𝔪 Ψ v`: the theta datum on `Hom(S, T)` with real part the Fock vector `v`, given
  by the function `Ψ` on matrices modulo `𝔪` at the places dividing `𝔪` and by the vacuum elsewhere.
  The point datum at `x` is the case `Ψ = Pi.single x 1`, the indicator function of `x`;
* `New.Fock.fockMoment N v` is `∫ (1 + ‖z‖) ^ N * |v z| dz`, the moment of order `N` of the Fock
  vector `v`;
* a type of forms on a space is a function on its real unitary group, which prescribes the
  behavior of a form at the infinite places;
* `New.AutChar E`: the continuous characters of `[U(1)]`, the norm-one ideles of `E` modulo those
  from `E`;
* `New.Exchange.pairLift`, `New.Exchange.pairTransposedLift`: the lift and the transposed lift;
* `New.Exchange.IsPairEdge a b e e' P`, an edge `e → e'`: each of the families of characters `a`,
  `b` has a fixed weight, and for these weights the types `e`, `e'` and the Fock vector of `P` are
  such that the theta integral lifts forms of type `e` to forms of type `e'`;
  `New.Exchange.IsEdgeFamily` asks this of one family of characters indexed by finite types;

## Relation to the literature

A transposed lift followed by a lift is a multiple, possibly zero, of a lift followed by a
transposed lift. For forms on two unitary groups, the theta liftings through a group `A` and through
a group `A'` of no larger rank agree on matched ramified data, up to the L-value constant of the
exchange theorem and a factor free of the twist that may be zero. This moves lifts past each other
in chains. The seesaw principle and a rank-one exchange of periods are known in the literature.
Related work: Kudla, Seesaw dual reductive pairs, 1984; Chan, Period identities of CM forms on
quaternion algebras, 2020; He, Compositions of theta correspondences, 2005.
-/

noncomputable section

namespace New.Exchange

open MeasureTheory Matrix Fintype Fock Space WeilData Rows NumberField

variable {E n n' n₁ n₂ : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}

/-! ### Point data and characters -/

/-- Let `k = liftMod g` be the chosen integral finite adelic point of `U(T)` with residue `g` modulo
`𝔪`. In the Weil representation `pairWeil S T α β` of `U(S) × U(T)`, twisted by the characters `α`,
`β`, let `k⁻¹` act in the finite part of `U(T)`, all other components being `1`. It sends the point
datum at `g x` to `(α (det k))⁻¹` times the point datum at `x`. -/
lemma pairWeil_modDatum_single_mul_left (S : Space E n s) (T : Space E n' s') {𝔪 : Modulus E}
    (α β : AutChar E) (g : GL n' 𝔪.ResidueRing) (x : Matrix n' n 𝔪.ResidueRing)
    (v : PairFock E s s') :
    pairWeil S T α β ((1, 1), 1, (liftMod g).val⁻¹) (modDatum S T 𝔪 (Pi.single (g.val * x) 1) v) =
      (α⁻¹.val (detFin s' (liftMod g).val) : ℂ) • modDatum S T 𝔪 (Pi.single x 1) v := by
  have h_coe (z : Circle) : Circle.coeHom z = (z : ℂ) := rfl
  simpa [pairChar, h_coe, Prod.mk_one_one, ← map_inv] using pairWeil_modDatum_single
    (a := α) (b := β) (v := v) (x := g.val * x) (y := x) 1 (liftMod g)⁻¹ (by simp)

/-- Let `k = liftMod g` be the chosen integral finite adelic point of `U(S)` with residue `g` modulo
`𝔪`. In the Weil representation `pairWeil S T α β` of `U(S) × U(T)`, twisted by the characters `α`,
`β`, let `k` act in the finite part of `U(S)`, all other components being `1`. It sends the point
datum at `y g` to `(β (det k))⁻¹` times the point datum at `y`. -/
lemma pairWeil_modDatum_single_mul_right (S : Space E n s) (T : Space E n' s') {𝔪 : Modulus E}
    (α β : AutChar E) (g : GL n 𝔪.ResidueRing) (y : Matrix n' n 𝔪.ResidueRing)
    (v : PairFock E s s') :
    pairWeil S T α β ((1, (liftMod g).val), 1, 1) (modDatum S T 𝔪 (Pi.single (y * g.val) 1) v) =
      (β⁻¹.val (detFin s (liftMod g).val) : ℂ) • modDatum S T 𝔪 (Pi.single y 1) v := by
  have h_coe (z : Circle) : Circle.coeHom z = (z : ℂ) := rfl
  simpa [pairChar, h_coe, Prod.mk_one_one] using pairWeil_modDatum_single
    (a := α) (b := β) (v := v) (x := y * g.val) (y := y) (liftMod g) 1 (by simp)

omit [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] in
/-- Let `Ψ`, `Ψ'` be matched for the character `χ` over the whole residue ring (`⊤`), the indices
being split by `σ`; in particular `Ψ` vanishes off the blocks of rows `n'` of invertible matrices.
Then `Ψ` vanishes off the onto matrices, those whose transpose has a left inverse. -/
lemma hasLeftInv_transpose_of_areMatched {𝔪 : Modulus E} {σ : n ⊕ n' ≃ n₁ ⊕ n₂}
    {χ : MulChar 𝔪.ResidueRing ℂ} {Ψ : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing → ℂ}
    {Ψ' : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing → ℂ} (h_part : AreMatched ⊤ σ χ Ψ Ψ')
    {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} (hx : Ψ x ≠ 0) : HasLeftInv xᵀ := by
  obtain ⟨k, -, rfl⟩ := h_part.supp_left x hx
  exact hasLeftInv_invLastRows_transpose σ k

omit [WeilData E] [Fintype n] [Fintype n'] [DecidableEq n'] in
/-- Let `Ψ`, `Ψ'` be matched for the character `χ` over the whole residue ring (`⊤`), the indices
being split by `σ`; in particular `Ψ'` vanishes off the blocks of columns `n` of invertible
matrices. Then `Ψ'` vanishes off the left invertible matrices. -/
lemma hasLeftInv_of_areMatched {𝔪 : Modulus E} {σ : n ⊕ n' ≃ n₁ ⊕ n₂}
    {χ : MulChar 𝔪.ResidueRing ℂ} {Ψ : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing → ℂ}
    {Ψ' : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing → ℂ} (h_part : AreMatched ⊤ σ χ Ψ Ψ')
    {y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing} (hy : Ψ' y ≠ 0) : HasLeftInv y := by
  obtain ⟨k, -, rfl⟩ := h_part.supp_right y hy
  exact ⟨_, invFirstRows_mul_firstCols σ k⟩

/-- Let the character `ν` of `[U(1)]` be tame of weight `μ` for `(𝔪, χ)`: `𝔪 ≠ 1`, `ν` has weight
`μ` at the infinite places, its tame part is nontrivial exactly at the places dividing `𝔪`, and `χ`
is the character of the residue ring that the tame part defines. Then the inverse of
`rankTwist ν⁻¹ N = ν⁻¹ * upsilonU1 ^ (card N / 2)` is tame for `(𝔪, χ)`, of some weight `μ'`. -/
lemma IsTameFor.exists_inv_rankTwist_inv {𝔪 : Modulus E} {ν : AutChar E} {μ : InfinitePlace E → ℤ}
    {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 ν μ χ) (N : Type) [Fintype N] :
    ∃ μ' : InfinitePlace E → ℤ, IsTameFor 𝔪 (rankTwist ν⁻¹ N)⁻¹ μ' χ := by
  -- inverting turns `χ` into `χ⁻¹`; a power of `upsilonU1` changes only the weight
  have h_twist : IsTameFor 𝔪 (rankTwist ν⁻¹ N) (-μ + fun _ ↦ (↑(card N / 2) : ℤ)) χ⁻¹ :=
    h_tame.inv.mul (hasWeight_upsilonU1_pow _)
  exact ⟨_, by simpa only [inv_inv] using h_twist.inv⟩

omit [WeilData E] in
/-- Suppose each `F i` with nonzero coefficient `c i` is integrable for the product of the quotient
measures of `U₁`, `U₂` and `A`, with integral `r i`. Then the iterated integral of `∑ i, c i • F i`
equals `∑ i, c i • r i`. The inner integral is over `A` and the outer one over `U₁ × U₂`. -/
lemma integral_integral_sum_eq {A : Space E n' s'} {U₁ : Space E n₁ s₁} {U₂ : Space E n₂ s₂}
    {ι : Type*} [Fintype ι] {c r : ι → ℂ} {F : ι → (G E s₁ × G E s₂) × G E s' → ℂ}
    (hF_int : ∀ i : ι, c i ≠ 0 →
      Integrable (F i) ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure))
    (hF_val : ∀ i : ι, c i ≠ 0 → ∫ q : (G E s₁ × G E s₂) × G E s', F i q
      ∂(U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure = r i) :
    ∫ g : G E s₁ × G E s₂, ∫ h : G E s', ∑ i : ι, c i • F i (g, h) ∂A.quotMeasure
        ∂U₁.quotMeasure.prod U₂.quotMeasure = ∑ i : ι, c i • r i := by
  set μ : Measure (G E s₁ × G E s₂) := U₁.quotMeasure.prod U₂.quotMeasure
  -- a term with `c i = 0` vanishes, whether or not `F i` is integrable
  have h_int (i : ι) : Integrable (fun q ↦ c i • F i q) (μ.prod A.quotMeasure) := by
    by_cases hc : c i = 0
    · simp [hc]
    · exact (hF_int i hc).const_mul (c i)
  rw [integral_integral (integrable_finsetSum _ fun i _ ↦ h_int i),
    integral_finsetSum _ fun i _ ↦ h_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hc : c i = 0
  · simp [hc]
  · simp [integral_const_mul, hF_val i hc]

omit [WeilData E] in
/-- Let `s` be any sign vector and `fockSpace s` its Fock space. For `v` in it with finite moment
`fockMoment N v = ∫ (1 + ‖z‖) ^ N * |v z| dz`, let `K v` be a continuous kernel on `U₁ ⊕ U₂` and
`A`, bounded by a multiple of that moment times a power of the height on `U₁ ⊕ U₂`, uniformly in the
variable of `A`. Let `φ₁`, `φ₂` be rapidly decreasing functions on the adelic unitary groups of
`U₁`, `U₂`, and `ν₀` a character of `[U(1)]`. Then `φ₁ g₁ * φ₂ g₂ * ν₀ (det g₂) * K v (g₁ ⊕ g₂) z`,
as a function on `(U₁ × U₂) × A`, is integrable and bounded by a constant times a moment of `v`. -/
lemma exists_integrable_kernel_bound {A : Space E n' s'} {U₁ : Space E n₁ s₁}
    {U₂ : Space E n₂ s₂} {φ₁ : G E s₁ → ℂ} {φ₂ : G E s₂ → ℂ} (hφ₁ : φ₁ ∈ U₁.rapidFunctions)
    (hφ₂ : φ₂ ∈ U₂.rapidFunctions) (ν₀ : AutChar E)
    {K : fockSpace s → G E (s₁ ⊕ᵥ s₂) → G E s' → ℂ}
    (hK_le : ∃ (B N : ℕ) (C : ℝ), ∀ (v : fockSpace s) (g : G E (s₁ ⊕ᵥ s₂)) (z : G E s'),
      fockMoment N v ≠ ⊤ → ‖K v g z‖ ≤ C * (fockMoment N v).toReal * (U₁.sum U₂).height g ^ B)
    (hK_cont : ∀ v : fockSpace s, Continuous ↿(K v)) :
    ∃ (N : ℕ) (C : ℝ), ∀ v : fockSpace s, fockMoment N v ≠ ⊤ →
      let F : (G E s₁ × G E s₂) × G E s' → ℂ := fun ((g₁, g₂), z) ↦
        φ₁ g₁ * φ₂ g₂ * (ν₀.val g₂.det * K v (G.sum (g₁, g₂)) z)
      Integrable F ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure) ∧
      ∀ q : (G E s₁ × G E s₂) × G E s', ‖F q‖ ≤ C * (fockMoment N v).toReal := by
  -- The kernel grows at most like `(height g₁ * height g₂) ^ B`, which the rapid decay of `φ₁` and
  -- `φ₂` absorbs; the character has modulus one. A bounded continuous function is integrable.
  obtain ⟨B, N, C, hK_le⟩ := hK_le
  obtain ⟨⟨hφ₁_cont, -⟩, hφ₁_decay⟩ := hφ₁
  obtain ⟨⟨hφ₂_cont, -⟩, hφ₂_decay⟩ := hφ₂
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ g : G E s₁, ‖φ₁ g‖ * U₁.height g ^ B ≤ D := hφ₁_decay B
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ, ∀ g : G E s₂, ‖φ₂ g‖ * U₂.height g ^ B ≤ D' := hφ₂_decay B
  use N, |C| * |D| * D'
  intro v hv F
  set m : ℝ := (fockMoment N v).toReal
  have h_bound : ∀ q : (G E s₁ × G E s₂) × G E s', ‖F q‖ ≤ |C| * |D| * D' * m := by
    rintro ⟨⟨g₁, g₂⟩, z⟩
    have h_height₂ : 0 ≤ U₂.height g₂ := by simp [le_of_lt]
    have h_height : 0 ≤ (U₁.sum U₂).height (G.sum (g₁, g₂)) := by simp [le_of_lt]
    have h_K : ‖K v (G.sum (g₁, g₂)) z‖ ≤ |C| * m * (U₁.height g₁ * U₂.height g₂) ^ B := by
      grw [hK_le v _ z hv, le_abs_self C, height_sum_le]
    simp only [F, norm_mul, Circle.norm_coe, one_mul]
    calc
      _ ≤ ‖φ₁ g₁‖ * ‖φ₂ g₂‖ * (|C| * m * (U₁.height g₁ * U₂.height g₂) ^ B) := by gcongr
      _ = |C| * (‖φ₁ g₁‖ * U₁.height g₁ ^ B) * (‖φ₂ g₂‖ * U₂.height g₂ ^ B) * m := by ring
      _ ≤ |C| * |D| * D' * m := by grw [(hD g₁).trans (le_abs_self D), hD' g₂]
  have h_cont : Continuous F := by fun_prop
  exact ⟨.of_bound h_cont.aestronglyMeasurable _ (.of_forall h_bound), h_bound⟩

/-- Let `s` be a sign vector on a finite index type `n`, so that a polynomial `P` in variables
indexed by `n` has a Fock vector `polyVector s P`. Let numbers `Λ j v` depend on a Fock vector `v`,
each being Lipschitz for one moment `fockMoment N v = ∫ (1 + ‖z‖) ^ N * |v z| dz`. If, for every
polynomial `P`, the numbers `Λ j (polyVector s P)` are one multiple of given numbers `ρ j`, the same
holds for every vector `x` whose moments are all finite. -/
lemma exists_eq_mul_of_forall_polyVector {J : Type*} {Λ : J → fockSpace s → ℂ} {ρ : J → ℂ}
    (h_lipschitz : ∀ j : J, ∃ (N : ℕ) (D : ℝ), ∀ v w : fockSpace s,
      fockMoment N v ≠ ⊤ → fockMoment N w ≠ ⊤ → fockMoment N (w - v) ≠ ⊤ →
      ‖Λ j v - Λ j w‖ ≤ D * (fockMoment N (w - v)).toReal)
    (h_poly : ∀ P : MvPolynomial n ℂ, ∃ r : ℂ, ∀ j : J, Λ j (polyVector s P) = r * ρ j)
    {x : fockSpace s} (hx : IsSchwartzVector x) : ∃ κ : ℂ, ∀ j : J, Λ j x = κ * ρ j := by
  -- The functions `j ↦ Λ j (polyVector s (P m))` lie on the line through `ρ`, which is closed.
  obtain ⟨P, hP⟩ := exists_tendsto_fockMoment hx
  have h_tendsto (j : J) :
      Filter.Tendsto (fun m : ℕ ↦ Λ j (polyVector s (P m))) .atTop (nhds (Λ j x)) := by
    obtain ⟨N, D, h_le⟩ := h_lipschitz j
    have h_error : Filter.Tendsto
        (fun m : ℕ ↦ D * (fockMoment N (x - polyVector s (P m))).toReal) .atTop (nhds 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hP N)).const_mul D
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ h_error)
    filter_upwards [(hP N).eventually_ne ENNReal.zero_ne_top] with m hm
    exact h_le _ _ (fockMoment_polyVector_ne_top N (P m)) (hx N) hm
  have h_span (v : fockSpace s) :
      (fun j : J ↦ Λ j v) ∈ Submodule.span ℂ {ρ} ↔ ∃ r : ℂ, ∀ j : J, Λ j v = r * ρ j := by
    simp [Submodule.mem_span_singleton, funext_iff, eq_comm]
  exact (h_span x).1 ((Submodule.closed_of_finiteDimensional _).isSeqClosed
    (fun m ↦ (h_span _).2 (h_poly (P m))) (tendsto_pi_nhds.2 h_tendsto))

/-! ### The kernels multiply -/

section Kernels

variable (A' : Space E n s) (A : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂)
  {𝔪 : Modulus E} (ν₀ γ b : AutChar E) {f₁ : G E s₁ → ℂ} {f₂ : G E s₂ → ℂ}

/-- Let `U₁`, `U₂`, `A` be hermitian spaces, `ν₀` and `aᵢ`, `bᵢ` characters of `[U(1)]` with
`b₂ * ν₀ = b₁`. Take the indicator function of `x` and the product of `P₁` and `P₂`, read by
`renameRowsCols` in the variables of the two column blocks. Then the kernel of `(U₁ ⊕ U₂, A)` at
`g₁ ⊕ g₂`, for the characters `a₁ a₂` and `b₁`, is the product of the kernels of `(U₁, A)` and
`(U₂, A)`, for the column blocks of `x`, divided by `ν₀ (det g₂)`. -/
lemma modKernel_single_sum_left {a₁ a₂ b₁ b₂ : AutChar E} (hb : b₂ * ν₀ = b₁)
    (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing) (P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ)
    (P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ) (g₁ : G E s₁) (g₂ : G E s₂) (h : G E s') :
    ν₀.val g₂.det * modKernel (U₁.sum U₂) A (a₁ * a₂) b₁ 𝔪 (Pi.single x 1)
        (renameRowsCols id Sum.inl P₁ * renameRowsCols id Sum.inr P₂) (G.sum (g₁, g₂)) h =
      modKernel U₁ A a₁ b₁ 𝔪 (Pi.single x.toCols₁ 1) P₁ g₁ h *
        modKernel U₂ A a₂ b₂ 𝔪 (Pi.single x.toCols₂ 1) P₂ g₂ h := by
  have h_single : Pi.single x 1 = fun z : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing ↦
      (Pi.single x.toCols₁ 1 : Matrix n' n₁ 𝔪.ResidueRing → ℂ) z.toCols₁ *
        (Pi.single x.toCols₂ 1 : Matrix n' n₂ 𝔪.ResidueRing → ℂ) z.toCols₂ := by
    funext z
    simp [Pi.single_apply, ← ite_and, and_comm, ← fromCols_ext_iff]
  have h_twist : modKernel U₂ A a₂ b₁ 𝔪 (Pi.single x.toCols₂ 1) P₂ g₂ h =
      1 / ν₀.val g₂.det * modKernel U₂ A a₂ b₂ 𝔪 (Pi.single x.toCols₂ 1) P₂ g₂ h := by
    simpa [hb] using modKernel_twist U₂ A a₂ b₂ 𝔪 1 ν₀ _ P₂ g₂ h
  rw [h_single, modKernel_sum_left, h_twist]
  field_simp [Circle.coe_ne_zero]

/-- Let `A'`, `U₁`, `U₂` be hermitian spaces, `ν₀` and `aᵢ`, `bᵢ` characters of `[U(1)]` with
`b₁ * ν₀ = b₂`. Take the indicator function of `y` and the product of `P₁` and `P₂`, read by
`renameRowsCols` in the variables of the two row blocks. Then the kernel of `(A', U₁ ⊕ U₂)` at
`g₁ ⊕ g₂`, for the characters `b₁` and `a₁ a₂`, is the product of the kernels of `(A', U₁)` and
`(A', U₂)`, for the row blocks of `y`, divided by `ν₀ (det g₂)`. -/
lemma modKernel_single_sum_right {a₁ a₂ b₁ b₂ : AutChar E} (hb : b₁ * ν₀ = b₂)
    (y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing) (P₁ : MvPolynomial (InfinitePlace E × n₁ × n) ℂ)
    (P₂ : MvPolynomial (InfinitePlace E × n₂ × n) ℂ) (h : G E s) (g₁ : G E s₁) (g₂ : G E s₂) :
    ν₀.val g₂.det * modKernel A' (U₁.sum U₂) b₁ (a₁ * a₂) 𝔪 (Pi.single y 1)
        (renameRowsCols Sum.inl id P₁ * renameRowsCols Sum.inr id P₂) h (G.sum (g₁, g₂)) =
      modKernel A' U₁ b₁ a₁ 𝔪 (Pi.single y.toRows₁ 1) P₁ h g₁ *
        modKernel A' U₂ b₂ a₂ 𝔪 (Pi.single y.toRows₂ 1) P₂ h g₂ := by
  have h_single : Pi.single y 1 = fun z : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing ↦
      (Pi.single y.toRows₁ 1 : Matrix n₁ n 𝔪.ResidueRing → ℂ) z.toRows₁ *
        (Pi.single y.toRows₂ 1 : Matrix n₂ n 𝔪.ResidueRing → ℂ) z.toRows₂ := by
    funext z
    simp [Pi.single_apply, ← ite_and, and_comm, ← fromRows_ext_iff]
  have h_twist : modKernel A' U₂ b₂ a₂ 𝔪 (Pi.single y.toRows₂ 1) P₂ h g₂ =
      ν₀.val g₂.det * modKernel A' U₂ b₁ a₂ 𝔪 (Pi.single y.toRows₂ 1) P₂ h g₂ := by
    simpa [hb] using modKernel_twist A' U₂ b₁ a₂ 𝔪 ν₀ 1 _ P₂ h g₂
  rw [h_single, modKernel_sum_right, h_twist, mul_left_comm]

/-- The theta kernel of `(U₁ ⊕ U₂, A)` for the point datum at `x` with real part `w`, at
`(g₁ ⊕ g₂, h)`, times `f₁ g₁ * f₂ g₂ * ν₀ (det g₂)`. The characters `γ`, `b` of `[U(1)]` twist the
Weil representation in the kernel by `γ (det h) * (b (det (g₁ ⊕ g₂)))⁻¹`. -/
def upIntegrand (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ) (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing)
    (w : PairFock E (s₁ ⊕ᵥ s₂) s') (q : (G E s₁ × G E s₂) × G E s') : ℂ :=
  f₁ q.1.1 * f₂ q.1.2 * (ν₀.val q.1.2.det *
    pairTheta (U₁.sum U₂) A γ b (modDatum (U₁.sum U₂) A 𝔪 (Pi.single x 1) w) (G.sum q.1, q.2))

/-- The theta kernel of `(A', U₁ ⊕ U₂)` for the point datum at `y` with real part `w`, at
`(h, g₁ ⊕ g₂)`, times `f₁ g₁ * f₂ g₂ * ν₀ (det g₂)`. The characters `γ`, `b` of `[U(1)]` twist the
Weil representation in the kernel by `(γ (det h))⁻¹ * b (det (g₁ ⊕ g₂))`. -/
def downIntegrand (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ) (y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing)
    (w : PairFock E s (s₁ ⊕ᵥ s₂)) (q : (G E s₁ × G E s₂) × G E s) : ℂ :=
  f₁ q.1.1 * f₂ q.1.2 * (ν₀.val q.1.2.det *
    pairTheta A' (U₁.sum U₂) b γ (modDatum A' (U₁.sum U₂) 𝔪 (Pi.single y 1) w) (q.2, G.sum q.1))

/-- The function `upIntegrand` is additive in its real datum, the Fock vector in
`PairFock E (s₁ ⊕ᵥ s₂) s'`: its value at `v + w` is the sum of its values at `v` and at `w`. -/
lemma upIntegrand_add (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ) (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing)
    (v w : PairFock E (s₁ ⊕ᵥ s₂) s') : upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x (v + w) =
      upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x v + upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w := by
  ext q
  simp [upIntegrand, pairTheta, modDatum, mul_add]

/-- The function `upIntegrand` respects differences in its real datum, the Fock vector in
`PairFock E (s₁ ⊕ᵥ s₂) s'`: its value at `v - w` is its value at `v` minus its value at `w`. -/
lemma upIntegrand_sub (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ) (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing)
    (v w : PairFock E (s₁ ⊕ᵥ s₂) s') : upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x (v - w) =
      upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x v - upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w := by
  rw [eq_sub_iff_add_eq, ← upIntegrand_add, sub_add_cancel]

/-- Let `x` be onto modulo an ideal `𝔪` with at least one prime divisor (`𝔪 ≠ 1`), let `f₁`, `f₂`
be automorphic functions of rapid decay for the hermitian spaces `U₁`, `U₂`, and let `ν₀`, `γ`, `b`
be any characters of `[U(1)]`. At `((g₁, g₂), h)`, `upIntegrand` is `f₁ g₁ * f₂ g₂ * ν₀ (det g₂)`
times the theta kernel of `(U₁ ⊕ U₂, A)`, twisted by `γ (det h) * (b (det (g₁ ⊕ g₂)))⁻¹`, for the
point datum at `x` with real part `w`: the theta datum whose part at `𝔪` is the indicator function
of `x` and whose part at infinity is `w`, a vector of the Fock space of the pair (`PairFock`).
There are `N` and `D` such that, whenever `fockMoment N w = ∫ (1 + ‖z‖) ^ N * |w z| dz` is finite,
this function is integrable for the product of the quotient measures of `U₁`, `U₂`, `A` and
bounded by `D * fockMoment N w`. -/
lemma exists_upIntegrand_bound (h𝔪 : Nonempty 𝔪.places) (hf₁ : f₁ ∈ U₁.rapidFunctions)
    (hf₂ : f₂ ∈ U₂.rapidFunctions) {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} (hx : HasLeftInv xᵀ) :
    ∃ (N : ℕ) (D : ℝ), ∀ w : PairFock E (s₁ ⊕ᵥ s₂) s', fockMoment N w ≠ ⊤ →
      Integrable (upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w)
        ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure) ∧
      ∀ q : (G E s₁ × G E s₂) × G E s',
        ‖upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w q‖ ≤ D * (fockMoment N w).toReal := by
  let K (w : PairFock E (s₁ ⊕ᵥ s₂) s') (g : G E (s₁ ⊕ᵥ s₂)) (h : G E s') : ℂ :=
    pairTheta (U₁.sum U₂) A γ b (modDatum (U₁.sum U₂) A 𝔪 (Pi.single x 1) w) (g, h)
  have h_le : ∃ (B N : ℕ) (C : ℝ), ∀ w g h, fockMoment N w ≠ ⊤ →
      ‖K w g h‖ ≤ C * (fockMoment N w).toReal * (U₁.sum U₂).height g ^ B := by
    simpa only [pow_zero, mul_one] using pairTheta_modDatum_decay_of_rightInv (U₁.sum U₂) A γ b
      (Ψ := Pi.single x 1) h𝔪 (by simpa using hx) 0
  exact exists_integrable_kernel_bound hf₁ hf₂ ν₀ (K := K) h_le fun w ↦ by fun_prop

/-- Let `𝔪` have at least one prime divisor (`𝔪.places` nonempty), and let `x` be a matrix modulo
`𝔪` whose transpose `xᵀ` has a left inverse. Let `f₁`, `f₂` be automorphic functions of rapid decay
for `U₁`, `U₂`. Let all moments `fockMoment N w` of the Fock vector `w` be finite. Then
`upIntegrand` at `x` and `w`, for any characters `ν₀`, `γ`, `b` of `[U(1)]`, is integrable for the
product of the quotient measures of `U₁`, `U₂`, `A`. -/
lemma integrable_upIntegrand (h𝔪 : Nonempty 𝔪.places) (hf₁ : f₁ ∈ U₁.rapidFunctions)
    (hf₂ : f₂ ∈ U₂.rapidFunctions) {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} (hx : HasLeftInv xᵀ)
    {w : PairFock E (s₁ ⊕ᵥ s₂) s'} (hw : IsSchwartzVector w) :
    Integrable (upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w)
      ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure) := by
  obtain ⟨N, D, h_bound⟩ := exists_upIntegrand_bound A U₁ U₂ ν₀ γ b h𝔪 hf₁ hf₂ hx
  exact (h_bound w (hw N)).left

/-- Let `x` be onto modulo `𝔪 ≠ 1`, let `f₁`, `f₂` be automorphic functions of rapid decay for `U₁`,
`U₂`, and let `ν₀`, `γ`, `b` be any characters of `[U(1)]`. Here `upIntegrand` is the product of
`f₁ g₁`, `f₂ g₂`, `ν₀ (det g₂)` and the theta kernel of `(U₁ ⊕ U₂, A)`, twisted by `γ`, `b`, for the
indicator of `x` modulo `𝔪` and a vector `v` of the Fock space, the real part of the datum. Let
`J v` be its integral for `μA`, the product of the quotient measures of `U₁`, `U₂`, `A`. There are
`N` and `D` with `‖J v - J v'‖ ≤ D * fockMoment N (v' - v)` whenever `v`, `v'` and `v' - v` have a
finite moment of order `N`. -/
lemma exists_norm_integral_upIntegrand_sub_le (h𝔪 : Nonempty 𝔪.places)
    (hf₁ : f₁ ∈ U₁.rapidFunctions) (hf₂ : f₂ ∈ U₂.rapidFunctions)
    {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} (hx : HasLeftInv xᵀ) :
    let μA : Measure ((G E s₁ × G E s₂) × G E s') :=
      (U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure
    ∃ (N : ℕ) (D : ℝ), ∀ v v' : PairFock E (s₁ ⊕ᵥ s₂) s',
      fockMoment N v ≠ ⊤ → fockMoment N v' ≠ ⊤ → fockMoment N (v' - v) ≠ ⊤ →
      ‖∫ q : (G E s₁ × G E s₂) × G E s', upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x v q ∂μA -
          ∫ q : (G E s₁ × G E s₂) × G E s', upIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x v' q ∂μA‖ ≤
        D * (fockMoment N (v' - v)).toReal := by
  intro μA
  obtain ⟨N, D, h_bound⟩ := exists_upIntegrand_bound A U₁ U₂ ν₀ γ b h𝔪 hf₁ hf₂ hx
  refine ⟨N, D * μA.real .univ, fun v v' hv hv' hvv' ↦ ?_⟩
  rw [norm_sub_rev, ← integral_sub (h_bound v' hv').left (h_bound v hv).left, mul_right_comm]
  refine norm_integral_le_of_norm_le_const (.of_forall fun q ↦ ?_)
  simpa only [upIntegrand_sub, Pi.sub_apply] using (h_bound (v' - v) hvv').right q

/-- Let `y` be left invertible modulo `𝔪 ≠ 1`, let `f₁`, `f₂` be automorphic functions of rapid
decay for `U₁`, `U₂`, and let `ν₀`, `γ`, `b` be any characters of `[U(1)]`. At `((g₁, g₂), h)`,
`downIntegrand` is `f₁ g₁ * f₂ g₂ * ν₀ (det g₂)` times the theta kernel of `(A', U₁ ⊕ U₂)`, twisted
by `(γ (det h))⁻¹ * b (det (g₁ ⊕ g₂))`, for the point datum at `y` with real part the Fock vector
`w`. If all moments `fockMoment N w = ∫ (1 + ‖z‖) ^ N * |w z| dz` are finite, it is integrable for
the product of the quotient measures of `U₁`, `U₂`, `A'`. -/
lemma integrable_downIntegrand (h𝔪 : Nonempty 𝔪.places) (hf₁ : f₁ ∈ U₁.rapidFunctions)
    (hf₂ : f₂ ∈ U₂.rapidFunctions) {y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing} (hy : HasLeftInv y)
    {w : PairFock E s (s₁ ⊕ᵥ s₂)} (hw : IsSchwartzVector w) :
    Integrable (downIntegrand A' U₁ U₂ ν₀ γ b f₁ f₂ y w)
      ((U₁.quotMeasure.prod U₂.quotMeasure).prod A'.quotMeasure) := by
  let K (v : PairFock E s (s₁ ⊕ᵥ s₂)) (g : G E (s₁ ⊕ᵥ s₂)) (h : G E s) : ℂ :=
    pairTheta A' (U₁.sum U₂) b γ (modDatum A' (U₁.sum U₂) 𝔪 (Pi.single y 1) v) (h, g)
  have h_le : ∃ (B N : ℕ) (C : ℝ), ∀ v g h, fockMoment N v ≠ ⊤ →
      ‖K v g h‖ ≤ C * (fockMoment N v).toReal * (U₁.sum U₂).height g ^ B := by
    simpa only [pow_zero, mul_one] using pairTheta_modDatum_decay A' (U₁.sum U₂) b γ
      (Ψ := Pi.single y 1) h𝔪 (by simpa using hy) 0
  obtain ⟨N, D, h_bound⟩ :=
    exists_integrable_kernel_bound (A := A') hf₁ hf₂ ν₀ (K := K) h_le fun v ↦ by fun_prop
  exact (h_bound w (hw N)).left

/-- Let `b₂ * ν₀ = b₁`, let `x` be a matrix modulo `𝔪` and let `P₁`, `P₂` be polynomials on the
pairs `(U₁, A)`, `(U₂, A)`. `upIntegrand` is `f₁ g₁ * f₂ g₂ * ν₀ (det g₂)` times the theta kernel of
`(U₁ ⊕ U₂, A)`. Here it is taken for the point datum at `x`, the Fock vector of `P₁ P₂` and the
characters `a₁ a₂`, `b₁`. If it is integrable, its integral is the integral over `A` of the product
of the theta lifts of `f₁`, `f₂`. -/
lemma integral_upIntegrand {a₁ a₂ b₁ b₂ : AutChar E} (hb : b₂ * ν₀ = b₁)
    {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} {P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
    {P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ}
    (h_int : Integrable (upIntegrand A U₁ U₂ ν₀ (a₁ * a₂) b₁ f₁ f₂ x
        (polyVector (realSigns E (homSigns (s₁ ⊕ᵥ s₂) s'))
          (renameRowsCols id Sum.inl P₁ * renameRowsCols id Sum.inr P₂)))
      ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure)) :
    ∫ q : (G E s₁ × G E s₂) × G E s', upIntegrand A U₁ U₂ ν₀ (a₁ * a₂) b₁ f₁ f₂ x
        (polyVector (realSigns E (homSigns (s₁ ⊕ᵥ s₂) s'))
          (renameRowsCols id Sum.inl P₁ * renameRowsCols id Sum.inr P₂)) q
        ∂(U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure =
      ∫ h : G E s', lift (pairThetaKer U₁ A a₁ b₁)
          (modDatum U₁ A 𝔪 (Pi.single x.toCols₁ 1) (polyVector (realSigns E (homSigns s₁ s')) P₁))
          f₁ h *
        lift (pairThetaKer U₂ A a₂ b₂)
          (modDatum U₂ A 𝔪 (Pi.single x.toCols₂ 1) (polyVector (realSigns E (homSigns s₂ s')) P₂))
          f₂ h ∂A.quotMeasure := by
  simp_rw [integral_prod_symm _ h_int, lift, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun h ↦ integral_congr_ae (.of_forall fun g ↦ ?_))
  -- `modKernel` is by definition the theta kernel at the datum of a polynomial.
  change f₁ g.1 * f₂ g.2 * (ν₀.val g.2.det * modKernel (U₁.sum U₂) A (a₁ * a₂) b₁ 𝔪 (Pi.single x 1)
      (renameRowsCols id Sum.inl P₁ * renameRowsCols id Sum.inr P₂) (G.sum g) h) =
    (modKernel U₁ A a₁ b₁ 𝔪 (Pi.single x.toCols₁ 1) P₁ g.1 h * f₁ g.1) *
      (modKernel U₂ A a₂ b₂ 𝔪 (Pi.single x.toCols₂ 1) P₂ g.2 h * f₂ g.2)
  linear_combination (f₁ g.1 * f₂ g.2) * modKernel_single_sum_left A U₁ U₂ ν₀ hb x P₁ P₂ g.1 g.2 h

/-- Let `b₂ = b₁ ν₀`, let `y` be a matrix modulo `𝔪` and let `P₁`, `P₂` be polynomials on the pairs
`(A', U₁)`, `(A', U₂)` of spaces. Suppose `downIntegrand` is integrable for `y` and the Fock vector
`polyVector` of `P₁ P₂`, with the characters `a₁ a₂` and `b₁`. Then its integral is the integral
over `A'` of a product of two transposed lifts (`swap`). These are the lifts of `f₁` and `f₂` for
the theta kernels `pairThetaKer A' Uᵢ bᵢ aᵢ`. -/
lemma integral_downIntegrand {a₁ a₂ b₁ b₂ : AutChar E} (hb : b₁ * ν₀ = b₂)
    {y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing} {P₁ : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
    {P₂ : MvPolynomial (InfinitePlace E × n₂ × n) ℂ}
    (h_int : Integrable (downIntegrand A' U₁ U₂ ν₀ (a₁ * a₂) b₁ f₁ f₂ y
        (polyVector (realSigns E (homSigns s (s₁ ⊕ᵥ s₂)))
          (renameRowsCols Sum.inl id P₁ * renameRowsCols Sum.inr id P₂)))
      ((U₁.quotMeasure.prod U₂.quotMeasure).prod A'.quotMeasure)) :
    ∫ q : (G E s₁ × G E s₂) × G E s, downIntegrand A' U₁ U₂ ν₀ (a₁ * a₂) b₁ f₁ f₂ y
        (polyVector (realSigns E (homSigns s (s₁ ⊕ᵥ s₂)))
          (renameRowsCols Sum.inl id P₁ * renameRowsCols Sum.inr id P₂)) q
        ∂(U₁.quotMeasure.prod U₂.quotMeasure).prod A'.quotMeasure =
      ∫ h : G E s, lift (pairThetaKer A' U₁ b₁ a₁).swap
          (modDatum A' U₁ 𝔪 (Pi.single y.toRows₁ 1) (polyVector (realSigns E (homSigns s s₁)) P₁))
          f₁ h *
        lift (pairThetaKer A' U₂ b₂ a₂).swap
          (modDatum A' U₂ 𝔪 (Pi.single y.toRows₂ 1) (polyVector (realSigns E (homSigns s s₂)) P₂))
          f₂ h ∂A'.quotMeasure := by
  simp_rw [integral_prod_symm _ h_int, lift, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun h ↦ integral_congr_ae (.of_forall fun g ↦ ?_))
  -- `modKernel` is by definition the theta kernel at the datum of a polynomial.
  change f₁ g.1 * f₂ g.2 * (ν₀.val g.2.det * modKernel A' (U₁.sum U₂) b₁ (a₁ * a₂) 𝔪 (Pi.single y 1)
      (renameRowsCols Sum.inl id P₁ * renameRowsCols Sum.inr id P₂) h (G.sum g)) =
    (modKernel A' U₁ b₁ a₁ 𝔪 (Pi.single y.toRows₁ 1) P₁ h g.1 * f₁ g.1) *
      (modKernel A' U₂ b₂ a₂ 𝔪 (Pi.single y.toRows₂ 1) P₂ h g.2 * f₂ g.2)
  linear_combination (f₁ g.1 * f₂ g.2) * modKernel_single_sum_right A' U₁ U₂ ν₀ hb y P₁ P₂ h g.1 g.2

/-- Suppose that at `g = (g₁, g₂)` the theta integral `thetaIntegral` of `(U₁ ⊕ U₂, A)` with the
datum `modDatum` of `Ψ` and `w` is `c` times the integral over `A'` of the theta kernel `pairTheta`
of `(A', U₁ ⊕ U₂)` with the datum of `Ψ'` and `v`. Then the integral over `A` in `k` of
`∑ x, Ψ x • upIntegrand … x w (g, k)` is `c` times the integral over `A'` in `k` of
`∑ y, Ψ' y • downIntegrand … y v (g, k)`. -/
lemma integral_sum_upIntegrand_eq_mul {a b₀ b₀' : AutChar E} {w : PairFock E (s₁ ⊕ᵥ s₂) s'}
    {v : PairFock E s (s₁ ⊕ᵥ s₂)} {Ψ : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing → ℂ}
    {Ψ' : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing → ℂ} {c : ℂ} {g : G E s₁ × G E s₂}
    (h_theta : thetaIntegral (U₁.sum U₂) A a b₀ (modDatum (U₁.sum U₂) A 𝔪 Ψ w) (G.sum g) =
      c * ∫ k : G E s, pairTheta A' (U₁.sum U₂) b₀' a
        (modDatum A' (U₁.sum U₂) 𝔪 Ψ' v) (k, G.sum g) ∂A'.quotMeasure) :
    ∫ k : G E s', ∑ x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing,
        Ψ x • upIntegrand A U₁ U₂ ν₀ a b₀ f₁ f₂ x w (g, k) ∂A.quotMeasure =
      c * ∫ k : G E s, ∑ y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing,
        Ψ' y • downIntegrand A' U₁ U₂ ν₀ a b₀' f₁ f₂ y v (g, k) ∂A'.quotMeasure := by
  -- expand both data in point data; the factors that depend on `g` alone leave the integrals
  simp only [thetaIntegral, pairTheta, modDatum_eq_sum _ _ Ψ, modDatum_eq_sum _ _ Ψ', map_sum,
    map_smul] at h_theta
  simp only [upIntegrand, downIntegrand, pairTheta, ← mul_smul_comm, ← Finset.mul_sum,
    integral_const_mul, h_theta, mul_left_comm c]

end Kernels

section Edges

variable (A' : Space E n s) (A : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂)
  {I : Type*} {e : GInf E s' → ℂ} {e' : GInf E s → ℂ} {e₁ : GInf E s₁ → ℂ}
  {e₂ : GInf E s₂ → ℂ} {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : I → AutChar E}
  {P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
  {P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ}
  {P₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
  {P₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ}

/-- Let `(U₁, A)` and `(U₂, A)` be edges `e₁ → e` and `ē₂ → ē`: with the real data of the
polynomials `P₁`, `P₂`, the theta integrals lift forms of type `e₁`, `ē₂` to forms of type `e`, `ē`
on `A`. Let `w` be a real datum with finite moments, and let `b₂ i * ν₀ i = b₁ i` and `𝔪 i ≠ 1` for
all `i`. There is one number `κ` such that for every member `i` of the family, every `x` onto modulo
`𝔪 i` and all forms `f₁`, `f₂`, the integral of `upIntegrand` is `κ` times the pairing of `f₂` with
the lift of `f₁` to `A` followed by the transposed lift to `U₂`. -/
lemma exists_integral_upIntegrand_eq_mul_integral_lift {ν₀ : I → AutChar E} {𝔪 : I → Modulus E}
    (h₁ : IsPairEdge a₁ b₁ e₁ e P₁) (h₂ : IsPairEdge a₂ b₂ (star e₂) (star e) P₂)
    (hb : ∀ i : I, b₂ i * ν₀ i = b₁ i) (h𝔪 : ∀ i : I, Nonempty (𝔪 i).places)
    {w : PairFock E (s₁ ⊕ᵥ s₂) s'} (hw : IsSchwartzVector w) :
    ∃ κ : ℂ, ∀ (i : I) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing), HasLeftInv xᵀ →
      ∀ (f₁ : U₁.Form e₁) (f₂ : U₂.Form (star e₂)),
      ∫ q : (G E s₁ × G E s₂) × G E s', upIntegrand A U₁ U₂ (ν₀ i) (a₁ i * a₂ i) (b₁ i) f₁ f₂ x w q
          ∂(U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure =
        κ * ∫ g : G E s₂, f₂ g * pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single x.toCols₂ 1)
          e e₂ (pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single x.toCols₁ 1) e₁ e f₁) g
          ∂U₂.quotMeasure := by
  -- A case is a member of the family, an onto matrix and a form on each `Uᵢ`.
  let Case : Type _ := Σ i : I, {x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing // HasLeftInv xᵀ} ×
    U₁.Form e₁ × U₂.Form (star e₂)
  let μA : Measure ((G E s₁ × G E s₂) × G E s') :=
    (U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure
  let F : Case → PairFock E (s₁ ⊕ᵥ s₂) s' → (G E s₁ × G E s₂) × G E s' → ℂ :=
    fun ⟨i, x, f₁, f₂⟩ ↦ upIntegrand A U₁ U₂ (ν₀ i) (a₁ i * a₂ i) (b₁ i) f₁ f₂ x.val
  let path : Case → ℂ := fun ⟨i, x, f₁, f₂⟩ ↦
    ∫ h, pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single x.val.toCols₁ 1) e₁ e f₁ h *
      pairLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single x.val.toCols₂ 1) (star e₂) (star e) f₂ h
      ∂A.quotMeasure
  have hf₁ (f : U₁.Form e₁) : f.val ∈ U₁.rapidFunctions := f.prop.mem_rapidFunctions h₁.isCuspKernel
  have hf₂ (f : U₂.Form (star e₂)) : f.val ∈ U₂.rapidFunctions :=
    f.prop.mem_rapidFunctions h₂.isCuspKernel
  have h_int : ∀ (j : Case) (P : MvPolynomial (InfinitePlace E × n' × (n₁ ⊕ n₂)) ℂ),
      Integrable (F j (polyVector _ P)) μA := fun ⟨i, x, f₁, f₂⟩ P ↦
    integrable_upIntegrand A U₁ U₂ _ _ _ (h𝔪 i) (hf₁ f₁) (hf₂ f₂) x.prop
      fun N ↦ fockMoment_polyVector_ne_top N P
  -- A polynomial is a sum of products `Q₁ Q₂` of polynomials on `(U₁, A)` and `(U₂, A)`.
  have h_poly (Q : MvPolynomial (InfinitePlace E × n' × (n₁ ⊕ n₂)) ℂ) :
      ∃ r : ℂ, ∀ j : Case, ∫ q, F j (polyVector _ Q) q ∂μA = r * path j := by
    refine Submodule.mul_induction_on (mem_rename_range_mul (Prod.map id (Prod.map id Sum.inl))
      (Prod.map id (Prod.map id Sum.inr)) (by simp) Q) ?_ ?_
    · rintro _ ⟨Q₁, rfl⟩ _ ⟨Q₂, rfl⟩
      -- The lifts with `Q₁`, `Q₂` are real averages of the lifts along the edges, and averaging
      -- multiplies the pairing on `A` by a number fixed by the real data.
      obtain ⟨α₁, h_lift₁⟩ := h₁.exists_lift_eq_realConv Q₁
      obtain ⟨α₂, h_lift₂⟩ := h₂.exists_lift_eq_realConv Q₂
      obtain ⟨r, h_avg⟩ := exists_integral_realConv_mul_realConv A h₁.isCuspKernel_star α₁ α₂
      refine ⟨r, fun ⟨i, x, f₁, f₂⟩ ↦ ?_⟩
      refine (integral_upIntegrand A U₁ U₂ (ν₀ i) (hb i) (h_int ⟨i, x, f₁, f₂⟩ _)).trans ?_
      rw [h_lift₁, h_lift₂, h_avg]
    · rintro Q Q' ⟨r, hr⟩ ⟨r', hr'⟩
      refine ⟨r + r', fun j ↦ ?_⟩
      rw [map_add, add_mul, ← hr j, ← hr' j, ← integral_add (h_int j Q) (h_int j Q')]
      obtain ⟨i, x, f₁, f₂⟩ := j
      simp only [F, upIntegrand_add, Pi.add_apply]
  -- The integral is Lipschitz in the real datum, so the relation passes from polynomials to `w`.
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, ∀ j : Case, ∫ q, F j w q ∂μA = κ * path j := by
    refine exists_eq_mul_of_forall_polyVector (Λ := fun j v ↦ ∫ q, F j v q ∂μA)
      (fun ⟨i, x, f₁, f₂⟩ ↦ ?_) h_poly hw
    exact exists_norm_integral_upIntegrand_sub_le A U₁ U₂ _ _ _ (h𝔪 i) (hf₁ f₁) (hf₂ f₂) x.prop
  refine ⟨κ, fun i x hx f₁ f₂ ↦ (hκ ⟨i, ⟨x, hx⟩, f₁, f₂⟩).trans (congrArg (κ * ·) ?_)⟩
  -- the lift from `U₂` to `A` is adjoint to the transposed lift
  obtain ⟨h_arrow, -⟩ := h₂.isArrow (S := U₂) (T := A) (Ψ := Pi.single x.toCols₂ 1) i
  exact h_arrow.integral_mul_formLift_swap (h₂.isArrow_swap i) f₂ _

/-- Let `U₁`, `U₂`, `A` be hermitian spaces, `I` a set and, for `i` in `I`, let `(a₁ i, b₁ i)`,
`(a₂ i, b₂ i)` be the characters of `[U(1)]` on the pairs `(U₁, A)`, `(U₂, A)`. Let these pairs be
edges `e₁ → e` and `ē₂ → ē` (`IsPairEdge`): with the real data of the polynomials `P₁`, `P₂`, theta
integrals lift forms of the first type to forms of the second, a bar being complex conjugation. Take
the lift from `U₁` to `A` followed by the transposed lift to `U₂`, the data modulo `𝔪` being the
indicator functions of the two column blocks of a matrix `x` with rows `n'`, the index set of `A`.
Replacing `x` by `g x` multiplies this map by `χ (det g)`, if `(a₁ i * a₂ i)⁻¹` is tame for
`(𝔪, χ)`: it has some weight `μ` at the infinite places, and its tame part is nontrivial exactly at
the places dividing `𝔪 ≠ 1` and defines `χ` on the residue ring. -/
lemma pairTransposedLift_comp_pairLift_mul (h₁ : IsPairEdge a₁ b₁ e₁ e P₁)
    (h₂ : IsPairEdge a₂ b₂ (star e₂) (star e) P₂) (i : I) {𝔪 : Modulus E} {μ : InfinitePlace E → ℤ}
    {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 (a₁ i * a₂ i)⁻¹ μ χ)
    (g : GL n' 𝔪.ResidueRing) (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing) :
    pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single (g.val * x).toCols₂ 1) e e₂ ∘ₗ
        pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single (g.val * x).toCols₁ 1) e₁ e =
      χ g.val.det • (pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single x.toCols₂ 1) e e₂ ∘ₗ
        pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single x.toCols₁ 1) e₁ e) := by
  -- Translate the lifted form by the inverse of an integral point `k` of `U(A)` with residue `g`.
  ext1 f
  let k : Gf E n' := liftMod g
  let lifted : A.Form e := pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single (g.val * x.toCols₁) 1) e₁ e f
  have h_char : χ g.val.det = (a₂ i)⁻¹.val (detFin s' k) * (a₁ i)⁻¹.val (detFin s' k) := by
    simpa [mul_comm] using (h_tame.apply_det (s := s') (liftMod g)).symm
  have h_first : A.formRep e k⁻¹ lifted = ((a₁ i)⁻¹.val (detFin s' k) : ℂ) •
      pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single x.toCols₁ 1) e₁ e f := by
    simpa only [map_one, Module.End.one_apply] using (h₁.isArrow i).left.formRep_formLift_of_eq_smul
      (pairWeil_modDatum_single_mul_left U₁ A (a₁ i) (b₁ i) g x.toCols₁ _) f
  have h_second :
      pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single (g.val * x.toCols₂) 1) e e₂ lifted =
        ((a₂ i)⁻¹.val (detFin s' k) : ℂ) •
          pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single x.toCols₂ 1) e e₂
            (A.formRep e k⁻¹ lifted) := by
    simpa only [map_one, Module.End.one_apply] using (h₂.isArrow_swap i).formRep_formLift_of_eq_smul
      (pairWeil_modDatum_single_mul_left U₂ A (a₂ i) (b₂ i) g x.toCols₂ _) lifted
  rw [h_first, map_smul, smul_smul, ← h_char] at h_second
  -- the column blocks of `g * x` are by definition `g` times those of `x`
  exact h_second

/-- Let `A'`, `U₁`, `U₂` be hermitian spaces, `I` a set and, for `i` in `I`, let `(b₁' i, a₁' i)`,
`(b₂' i, a₂' i)` be the characters of `[U(1)]` on the pairs `(A', U₁)`, `(A', U₂)`. Let these pairs
be edges `ē' → ē₁` and `e' → e₂` (`IsPairEdge`): with the real data of the polynomials `P₁'`, `P₂'`,
theta integrals lift forms of the first type to forms of the second, a bar being complex
conjugation. Take the transposed lift from `U₁` to `A'` followed by the lift to `U₂`, the data
modulo `𝔪` being the indicator functions of the two row blocks of a matrix `y` with columns `n`,
the index set of `A'`. Replacing `y` by `y g` multiplies this map by `χ (det g)`, if
`(a₁' i * a₂' i)⁻¹` is tame for `(𝔪, χ)`: it has some weight `μ` at the infinite places, and its
tame part is nontrivial exactly at the places dividing `𝔪 ≠ 1` and defines `χ` on the residue
ring. -/
lemma pairLift_comp_pairTransposedLift_mul (h₁ : IsPairEdge b₁' a₁' (star e') (star e₁) P₁')
    (h₂ : IsPairEdge b₂' a₂' e' e₂ P₂') (i : I) {𝔪 : Modulus E} {μ : InfinitePlace E → ℤ}
    {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 (a₁' i * a₂' i)⁻¹ μ χ)
    (g : GL n 𝔪.ResidueRing) (y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing) :
    pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single (y * g.val).toRows₂ 1) e' e₂ ∘ₗ
        pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single (y * g.val).toRows₁ 1) e₁ e' =
      χ g.val.det • (pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single y.toRows₂ 1) e' e₂ ∘ₗ
        pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single y.toRows₁ 1) e₁ e') := by
  -- Translate the transposed lift of `f` by an integral point `k` of `U(A')` with residue `g`.
  ext1 f
  let k : Gf E n := liftMod g
  let lifted : A'.Form e' :=
    pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single (y.toRows₁ * g.val) 1) e₁ e' f
  have h_char : χ g.val.det = (a₂' i)⁻¹.val (detFin s k) * (a₁' i)⁻¹.val (detFin s k) := by
    simpa [mul_comm] using (h_tame.apply_det (s := s) (liftMod g)).symm
  have h_first : A'.formRep e' k lifted = ((a₁' i)⁻¹.val (detFin s k) : ℂ) •
      pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single y.toRows₁ 1) e₁ e' f := by
    simpa only [map_one, Module.End.one_apply] using (h₁.isArrow_swap i).formRep_formLift_of_eq_smul
      (pairWeil_modDatum_single_mul_right A' U₁ (b₁' i) (a₁' i) g y.toRows₁ _) f
  have h_second :
      pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single (y.toRows₂ * g.val) 1) e' e₂ lifted =
        ((a₂' i)⁻¹.val (detFin s k) : ℂ) • pairLift A' U₂ (b₂' i) (a₂' i) P₂'
          (Pi.single y.toRows₂ 1) e' e₂ (A'.formRep e' k lifted) := by
    simpa only [map_one, Module.End.one_apply] using (h₂.isArrow i).left.formRep_formLift_of_eq_smul
      (pairWeil_modDatum_single_mul_right A' U₂ (b₂' i) (a₂' i) g y.toRows₂ _) lifted
  rw [h_first, map_smul, smul_smul, ← h_char] at h_second
  -- the row blocks of `y * g` are by definition those of `y` times `g`
  exact h_second

/-- Let `A'`, `U₁`, `U₂` be hermitian spaces with signs `s`, `s₁`, `s₂`, let the characters
`(b₁' i, a₁' i)`, `(b₂' i, a₂' i)` of `[U(1)]` be attached to the pairs `(A', U₁)`, `(A', U₂)`, and
let these be edges `ē' → ē₁` and `e' → e₂` (`IsPairEdge`): with the real data of `P₁'`, `P₂'`, theta
integrals lift forms of the first type to forms of the second. For forms `f₁`, `f₂` on `U₁`, `U₂` of
types `e₁`, `ē₂`, the integral over the adelic unitary group of `A'`, for its quotient measure
`quotMeasure`, of the product of the transposed lifts of `f₁` and `f₂` is the pairing on `U₂` of
`f₂` with the transposed lift of `f₁` to `A'` followed by the lift to `U₂`. -/
lemma integral_transposedLift_mul_transposedLift (h₁ : IsPairEdge b₁' a₁' (star e') (star e₁) P₁')
    (h₂ : IsPairEdge b₂' a₂' e' e₂ P₂') (i : I) {𝔪 : Modulus E} (Ψ₁ : Matrix n₁ n 𝔪.ResidueRing → ℂ)
    (Ψ₂ : Matrix n₂ n 𝔪.ResidueRing → ℂ) (f₁ : U₁.Form e₁) (f₂ : U₂.Form (star e₂)) :
    ∫ h : G E s, lift (pairThetaKer A' U₁ (b₁' i) (a₁' i)).swap
          (modDatum A' U₁ 𝔪 Ψ₁ (polyVector (realSigns E (homSigns s s₁)) P₁')) f₁ h *
        lift (pairThetaKer A' U₂ (b₂' i) (a₂' i)).swap
          (modDatum A' U₂ 𝔪 Ψ₂ (polyVector (realSigns E (homSigns s s₂)) P₂')) f₂ h
        ∂A'.quotMeasure =
      ∫ g : G E s₂, f₂ g * pairLift A' U₂ (b₂' i) (a₂' i) P₂' Ψ₂ e' e₂
        (pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' Ψ₁ e₁ e' f₁) g ∂U₂.quotMeasure := by
  obtain ⟨h_lift, h_descent⟩ := h₂.isArrow (S := A') (T := U₂) (Ψ := Ψ₂) i
  rw [h_lift.integral_mul_formLift_swap h_descent, (h₁.isArrow_swap i).coe_formLift,
    h_descent.coe_formLift]

/-- Let `A'`, `U₁`, `U₂` be hermitian spaces with pairs `(A', U₁)`, `(A', U₂)` that are edges
`star e' → star e₁`, `e' → e₂` for the characters `(b₁' i, a₁' i)`, `(b₂' i, a₂' i)` of `[U(1)]`.
Let `b₁' i * ν₀ = b₂' i`, let `𝔪 ≠ 1`, let `Ψ'` vanish off the left invertible matrices, and let the
forms `f₁`, `f₂` of types `e₁`, `star e₂` be rapidly decreasing (`rapidFunctions`). Here
`downIntegrand` at `y` is the theta kernel of `(A', U₁ ⊕ U₂)` for the point datum at `y` with real
part the Fock vector of `P₁' P₂'`, the variables renamed to the two row blocks by `renameRowsCols`,
times `f₁`, `f₂` and `ν₀ ∘ det`. The integral over `U₁ × U₂` and `A'` (quotient measures) of its sum
over `y`, weighted by `Ψ'`, is the sum, weighted by `Ψ'`, of the pairings of `f₂` with the
transposed lift of `f₁` to `A'` followed by the lift to `U₂`. -/
lemma integral_integral_sum_downIntegrand (h₁ : IsPairEdge b₁' a₁' (star e') (star e₁) P₁')
    (h₂ : IsPairEdge b₂' a₂' e' e₂ P₂') (i : I) {ν₀ : AutChar E} (hb : b₁' i * ν₀ = b₂' i)
    {𝔪 : Modulus E} (h𝔪 : Nonempty 𝔪.places) {Ψ' : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing → ℂ}
    (hΨ' : ∀ y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing, Ψ' y ≠ 0 → HasLeftInv y) {f₁ : U₁.Form e₁}
    {f₂ : U₂.Form (star e₂)} (hf₁ : f₁.val ∈ U₁.rapidFunctions) (hf₂ : f₂.val ∈ U₂.rapidFunctions) :
    ∫ g : G E s₁ × G E s₂, ∫ h : G E s, ∑ y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing,
        Ψ' y • downIntegrand A' U₁ U₂ ν₀ (a₁' i * a₂' i) (b₁' i) f₁ f₂ y
          (polyVector (realSigns E (homSigns s (s₁ ⊕ᵥ s₂)))
            (renameRowsCols Sum.inl id P₁' * renameRowsCols Sum.inr id P₂')) (g, h)
        ∂A'.quotMeasure ∂U₁.quotMeasure.prod U₂.quotMeasure =
      ∑ y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing, Ψ' y • ∫ g : G E s₂, f₂ g *
        pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single y.toRows₂ 1) e' e₂
          (pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single y.toRows₁ 1) e₁ e' f₁) g
        ∂U₂.quotMeasure := by
  let v : PairFock E s (s₁ ⊕ᵥ s₂) :=
    polyVector _ (renameRowsCols Sum.inl id P₁' * renameRowsCols Sum.inr id P₂')
  have hv : IsSchwartzVector v := fun N ↦ fockMoment_polyVector_ne_top N _
  have h_int (y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing) (hy : Ψ' y ≠ 0) :
      Integrable (downIntegrand A' U₁ U₂ ν₀ (a₁' i * a₂' i) (b₁' i) f₁ f₂ y v)
        ((U₁.quotMeasure.prod U₂.quotMeasure).prod A'.quotMeasure) :=
    integrable_downIntegrand A' U₁ U₂ ν₀ (a₁' i * a₂' i) (b₁' i) h𝔪 hf₁ hf₂ (hΨ' y hy) hv
  refine integral_integral_sum_eq h_int fun y hy ↦ ?_
  rw [integral_downIntegrand A' U₁ U₂ ν₀ hb (h_int y hy),
    integral_transposedLift_mul_transposedLift _ _ _ h₁ h₂]

lemma ne_zero_of_norm_sq_eq {c : ℂ} {r : ℝ} (h : ‖c‖ ^ 2 = r) (hr : r ≠ 0) : c ≠ 0 := by
  rintro rfl
  exact hr (by simpa using h.symm)

variable (e e' e₁ e₂ a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' P₁ P₂ P₁' P₂') in
/-- A family of squares with the same real data. The corners are spaces `U₁`, `U₂`, `A`, `A'` with
signs `s₁`, `s₂`, `s'`, `s`, and `W = U₁ ⊕ U₂`. The pairs `(U₁, A)`, `(U₂, A)`, `(A', U₁)`,
`(A', U₂)` carry the characters `(a₁, b₁)`, `(a₂, b₂)`, `(b₁', a₁')`, `(b₂', a₂')`, which depend on
the member `i` of the family, and the polynomials `P₁`, `P₂`, `P₁'`, `P₂'`. For a character `α` of
`[U(1)]`, `α.baseChange` is the Hecke character `x ↦ α (x / x̄)`, and the splitting character of a
space of rank `m` that carries `α` is `α.spaceChar m = α.baseChange * υ⁻¹ ^ m`. -/
structure IsSquare (t : ℕ) (μ : InfinitePlace E → ℤ) (𝔪 : I → Modulus E) (ν : I → AutChar E)
    (χ : ∀ i : I, MulChar (𝔪 i).ResidueRing ℂ) : Prop where
  /-- `W` has as many negative signs as `A` and `A'` together. -/
  negCount_eq : negCount (s₁ ⊕ᵥ s₂) = negCount s' + negCount s
  /-- The ranks of `A` and `A'` differ by `2 t`. -/
  card_eq : card n' = card n + 2 * t
  /-- Half the rank of `W` exceeds the number of its negative signs. -/
  negCount_lt_half : 2 * negCount (s₁ ⊕ᵥ s₂) + 2 ≤ card (n₁ ⊕ n₂)
  /-- The weights are at least this excess. -/
  card_le_weight (τ : InfinitePlace E) : card (n₁ ⊕ n₂) ≤ 2 * μ τ + 2 * negCount (s₁ ⊕ᵥ s₂)
  /-- The character `ν i` of `[U(1)]` is tame of weight `μ` for `(𝔪 i, χ i)`. -/
  tame (i : I) : IsTameFor (𝔪 i) (ν i) μ (χ i)
  /-- The pair `(U₁, A)` is an edge `e₁ → e`. -/
  edge₁ : IsPairEdge a₁ b₁ e₁ e P₁
  /-- The pair `(U₂, A)` is an edge `ē₂ → ē`. -/
  edge₂ : IsPairEdge a₂ b₂ (star e₂) (star e) P₂
  /-- The pair `(A', U₁)` is an edge `ē' → ē₁`. -/
  edge₁' : IsPairEdge b₁' a₁' (star e') (star e₁) P₁'
  /-- The pair `(A', U₂)` is an edge `e' → e₂`. -/
  edge₂' : IsPairEdge b₂' a₂' e' e₂ P₂'
  /-- On the side of `A`, the splitting characters of `U₁`, `U₂` multiply to `ν̃⁻¹`, the inverse
  base change of `ν`. -/
  spaceChar_mul_up (i : I) : (a₁ i).spaceChar (card n₁) * (a₂ i).spaceChar (card n₂) =
    (ν i).baseChange⁻¹
  /-- So do those on the side of `A'`. -/
  spaceChar_mul_down (i : I) :
    (a₁' i).spaceChar (card n₁) * (a₂' i).spaceChar (card n₂) = (ν i).baseChange⁻¹
  /-- At `U₁`, the splitting characters of `A`, `A'` multiply to `ν̃⁻¹`. -/
  spaceChar_mul_first (i : I) : (b₁ i).spaceChar (card n') * (b₁' i).spaceChar (card n) =
    (ν i).baseChange⁻¹
  /-- So do those at `U₂`. -/
  spaceChar_mul_second (i : I) :
    (b₂ i).spaceChar (card n') * (b₂' i).spaceChar (card n) = (ν i).baseChange⁻¹

end Edges

/-- On matched functions, a transposed lift followed by a lift is a multiple, possibly zero, of a
lift followed by a transposed lift.

The family satisfies `IsSquare`: the four pairs are edges; `ν i` is tame for `𝔪 i ≠ 1`: weight `μ`
at infinity, tame part nontrivial exactly at the places dividing `𝔪 i`, defining `χ i` on the
residue ring; `card n' = card n + 2 t`; the number `N` of negative signs of `W = U₁ ⊕ U₂` is that of
`A` and `A'` together, with `2 N + 2 ≤ card (n₁ ⊕ n₂) ≤ 2 μ τ + 2 N`; the splitting characters
`x ↦ α (x / x̄) * υ x ^ (-m)` of spaces of rank `m` with character `α`, `υ` being the splitting
character of the Weil data, multiply in pairs to the inverse base change of `ν i`. Let `σ` order the
index set of `W` as that of `A'` followed by that of `A`. Let `Θ i x` be the lift from `U₁` to `A`
followed by the transposed lift to `U₂`, and `Θ' i y` the transposed lift to `A'` followed by the
lift to `U₂`, the data modulo `𝔪 i` being the indicator functions of the blocks of `x`, `y`.

There are `C > 0` and `κ`, possibly zero, and for each `i` a number `c` with
`‖c‖ ^ 2 = C * lValueProd (𝔪 i).places (ν i) t ≠ 0`, such that
`∑ Ψ' y • Θ' i y = (κ / c) • ∑ Ψ x • Θ i x` for all matched functions `Ψ`, `Ψ'` of matrices modulo
`𝔪 i`. Here `lValueProd S ν t = ∏_{w ∈ S} q_w ^ (t ^ 2) ∏_{1 ≤ z ≤ t} |L^S(z, ν)| ^ 2`, with `q_w`
the residue cardinality and `L^S(z, ν)` the Euler product of the base change of `ν` outside
`S ∪ S̄`. Matched over the whole residue ring (`⊤`) means: as `k` runs over the invertible matrices
indexed by `n₁ ⊕ n₂`, `Ψ` vanishes off the blocks `x` of rows `n'` of `k⁻¹`, `Ψ'` vanishes off the
blocks `y` of columns `n` of `k`, and `Ψ x = χ i (det k) * Ψ' y` for the two blocks of one `k`. -/
theorem exists_sum_pairLift_comp_pairTransposedLift_eq_smul
    (A' : Space E n s) (A : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂)
    {I : Type*} {e : GInf E s' → ℂ} {e' : GInf E s → ℂ} {e₁ : GInf E s₁ → ℂ} {e₂ : GInf E s₂ → ℂ}
    {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : I → AutChar E}
    {P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
    {P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ}
    {P₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
    {P₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ} (σ : n ⊕ n' ≃ n₁ ⊕ n₂) {t : ℕ}
    {μ : InfinitePlace E → ℤ} {𝔪 : I → Modulus E} {ν : I → AutChar E}
    {χ : ∀ i : I, MulChar (𝔪 i).ResidueRing ℂ}
    (h_square : IsSquare e e' e₁ e₂ a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' P₁ P₂ P₁' P₂' t μ 𝔪 ν χ) :
    let Θ (i : I) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing) : U₁.Form e₁ →ₗ[ℂ] U₂.Form e₂ :=
      pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single x.toCols₂ 1) e e₂ ∘ₗ
        pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single x.toCols₁ 1) e₁ e
    let Θ' (i : I) (y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing) : U₁.Form e₁ →ₗ[ℂ] U₂.Form e₂ :=
      pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single y.toRows₂ 1) e' e₂ ∘ₗ
        pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single y.toRows₁ 1) e₁ e'
    ∃ C : ℝ, 0 < C ∧ ∃ κ : ℂ, ∀ i : I, ∃ c : ℂ,
      ‖c‖ ^ 2 = C * lValueProd (𝔪 i).places (ν i) t ∧
      C * lValueProd (𝔪 i).places (ν i) t ≠ 0 ∧
      ∀ (Ψ : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing → ℂ)
        (Ψ' : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing → ℂ),
        AreMatched ⊤ σ (χ i) Ψ Ψ' →
          ∑ y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing, Ψ' y • Θ' i y =
            (κ / c) • ∑ x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing, Ψ x • Θ i x := by
  intro Θ Θ'
  obtain ⟨h_signs, h_rank, h_few_neg, hμ, h_tame, h₁, h₂, h₁', h₂', ha, ha', hb₁, hb₂⟩ := h_square
  -- All four products of characters of `[U(1)]` are the character `rankTwist ν⁻¹` of `W`.
  have h_card : card (n₁ ⊕ n₂) = card n' + card n := by simp [← card_congr σ, add_comm]
  have h_even : 2 ∣ card (n₁ ⊕ n₂) := ⟨card n + t, by omega⟩
  replace ha (i : I) : a₁ i * a₂ i = rankTwist (ν i)⁻¹ (n₁ ⊕ n₂) :=
    (spaceChar_mul_spaceChar_eq_iff card_sum h_even).1 (ha i)
  replace ha' (i : I) : a₁' i * a₂' i = rankTwist (ν i)⁻¹ (n₁ ⊕ n₂) :=
    (spaceChar_mul_spaceChar_eq_iff card_sum h_even).1 (ha' i)
  have hb (i : I) : b₁ i * b₁' i = b₂ i * b₂' i := by
    rw [(spaceChar_mul_spaceChar_eq_iff h_card h_even).1 (hb₁ i),
      (spaceChar_mul_spaceChar_eq_iff h_card h_even).1 (hb₂ i)]
  have h𝔪 (i : I) : Nonempty (𝔪 i).places := by
    obtain ⟨h_places, -⟩ := h_tame i
    exact h_places
  -- One character `ν₀` relates both pairs: `b₂ * ν₀ = b₁` on `A` and `b₁' * ν₀ = b₂'` on `A'`.
  let ν₀ (i : I) : AutChar E := b₁ i / b₂ i
  have hν₀ (i : I) : b₂ i * ν₀ i = b₁ i := mul_div_cancel (b₂ i) (b₁ i)
  have hν₀' (i : I) : b₁' i * ν₀ i = b₂' i := by
    rw [← mul_div_assoc, mul_comm, hb, mul_div_cancel_left]
  -- Apply the exchange identity to the Fock vector `v` of the product of `P₁'` and `P₂'`.
  let v : PairFock E s (s₁ ⊕ᵥ s₂) :=
    polyVector _ (renameRowsCols Sum.inl id P₁' * renameRowsCols Sum.inr id P₂')
  have hv : IsSchwartzVector v := fun N ↦ fockMoment_polyVector_ne_top N _
  obtain ⟨C, hC, w, hw, h_exch⟩ :=
    exchange_identity (U₁.sum U₂) A A' σ h_signs h_rank h_few_neg hμ hv
  obtain ⟨κ, hκ⟩ := exists_integral_upIntegrand_eq_mul_integral_lift A U₁ U₂ h₁ h₂ hν₀ h𝔪 hw
  refine ⟨C, hC, κ, fun i ↦ ?_⟩
  obtain ⟨c, h_size, h_ne, h_exch_i⟩ := h_exch (𝔪 i) (ν i) (χ i) (h_tame i)
  refine ⟨c, h_size, h_ne, fun Ψ Ψ' h_part ↦ ?_⟩
  have hc : c ≠ 0 := ne_zero_of_norm_sq_eq h_size h_ne
  -- Forms are determined by their pairings with the forms `f₂ = conj z` of type `ē₂`.
  refine LinearMap.ext fun f₁ ↦ ext_inner_left ℂ fun z ↦ ?_
  let f₂ : U₂.Form (star e₂) := conjForm rfl z
  have hf₁ : f₁.val ∈ U₁.rapidFunctions := f₁.prop.mem_rapidFunctions h₁.isCuspKernel
  have hf₂ : f₂.val ∈ U₂.rapidFunctions := f₂.prop.mem_rapidFunctions h₂.isCuspKernel
  have h_inner (L : U₂.Form e₂) : inner ℂ z L = ∫ g, f₂ g * L g ∂U₂.quotMeasure := rfl
  let μU : Measure (G E s₁ × G E s₂) := U₁.quotMeasure.prod U₂.quotMeasure
  let F (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing) : (G E s₁ × G E s₂) × G E s' → ℂ :=
    upIntegrand A U₁ U₂ (ν₀ i) (a₁ i * a₂ i) (b₁ i) f₁ f₂ x w
  let F' (y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing) : (G E s₁ × G E s₂) × G E s → ℂ :=
    downIntegrand A' U₁ U₂ (ν₀ i) (a₁' i * a₂' i) (b₁' i) f₁ f₂ y v
  -- The exchange identity at `g₁ ⊕ g₂`, expanded in point data and multiplied by
  -- `f₁ g₁ * f₂ g₂ * ν₀ (det g₂)`.
  have h_exch_at (g : G E s₁ × G E s₂) : ∫ h, ∑ x, Ψ x • F x (g, h) ∂A.quotMeasure =
      c * ∫ h, ∑ y, Ψ' y • F' y (g, h) ∂A'.quotMeasure := by
    have h_theta : thetaIntegral (U₁.sum U₂) A (rankTwist (ν i)⁻¹ (n₁ ⊕ n₂)) (b₁ i)
          (modDatum (U₁.sum U₂) A (𝔪 i) Ψ w) (G.sum g) =
        c * ∫ h, pairTheta A' (U₁.sum U₂) (b₁' i) (rankTwist (ν i)⁻¹ (n₁ ⊕ n₂))
          (modDatum A' (U₁.sum U₂) (𝔪 i) Ψ' v) (h, G.sum g) ∂A'.quotMeasure :=
      h_exch_i (b₁ i) (b₁' i) (hb₁ i) Ψ Ψ' h_part (G.sum g)
    simp only [F, F', ha, ha']
    exact integral_sum_upIntegrand_eq_mul A' A U₁ U₂ (ν₀ i) h_theta
  -- The side of `A`: `Ψ` lives on onto matrices.
  have h_up : ∫ g, ∫ h, ∑ x, Ψ x • F x (g, h) ∂A.quotMeasure ∂μU =
      ∑ x, Ψ x • (κ * inner ℂ z (Θ i x f₁)) := by
    refine integral_integral_sum_eq (fun x hx ↦ ?_) fun x hx ↦ ?_
    · exact integrable_upIntegrand A U₁ U₂ (ν₀ i) (a₁ i * a₂ i) (b₁ i) (h𝔪 i) hf₁ hf₂
        (hasLeftInv_transpose_of_areMatched h_part hx) hw
    · rw [h_inner]
      exact hκ i x (hasLeftInv_transpose_of_areMatched h_part hx) f₁ f₂
  -- The side of `A'`: `Ψ'` lives on left invertible matrices.
  have h_down : ∫ g, ∫ h, ∑ y, Ψ' y • F' y (g, h) ∂A'.quotMeasure ∂μU =
      ∑ y, Ψ' y • inner ℂ z (Θ' i y f₁) := by
    simp only [h_inner]
    exact integral_integral_sum_downIntegrand A' U₁ U₂ h₁' h₂' i (hν₀' i) (h𝔪 i)
      (fun y hy ↦ hasLeftInv_of_areMatched h_part hy) hf₁ hf₂
  have h_scalar : κ * ∑ x, Ψ x * inner ℂ z (Θ i x f₁) =
      c * ∑ y, Ψ' y * inner ℂ z (Θ' i y f₁) := by
    -- integrate `h_exch_at` over `U₁ × U₂`
    have h_eq : ∑ x, Ψ x • (κ * inner ℂ z (Θ i x f₁)) =
        c * ∑ y, Ψ' y • inner ℂ z (Θ' i y f₁) := by
      rw [← h_up, ← h_down, ← integral_const_mul]
      exact integral_congr_ae (.of_forall h_exch_at)
    simpa only [smul_eq_mul, mul_left_comm (Ψ _), ← Finset.mul_sum] using h_eq
  calc
    inner ℂ z ((∑ y, Ψ' y • Θ' i y) f₁) = ∑ y, Ψ' y * inner ℂ z (Θ' i y f₁) := by
      simp
    _ = κ / c * ∑ x, Ψ x * inner ℂ z (Θ i x f₁) := by
      rw [div_mul_eq_mul_div, h_scalar, mul_div_cancel_left₀ _ hc]
    _ = inner ℂ z (((κ / c) • ∑ x, Ψ x • Θ i x) f₁) := by simp

/-- One square: two ways to lift forms from `U₁` to `U₂`, through `A` or through `A'`, transform by
the same character and agree on matched functions up to a constant.

Let `E` be a CM field with Weil data, which fix a splitting Hecke character `υ` of `E`. Let `A'`,
`A`, `U₁`, `U₂` be hermitian spaces over `E` with index sets `n`, `n'`, `n₁`, `n₂` and signs `s`,
`s'`, `s₁`, `s₂` at the infinite places (`A'` goes with the unprimed letters). Let `σ` order the
index set of `W = U₁ ⊕ U₂` as `n` followed by `n'`. The types `e'`, `e`, `e₁`, `e₂` are functions on
the real unitary groups (`GInf`) of the four spaces; a type prescribes the behavior of a form at the
infinite places, and `U₁.Form e₁` is the space of forms of type `e₁` on `U₁`. For `i` in a set `I`,
the pairs `(U₁, A)`, `(U₂, A)`, `(A', U₁)`, `(A', U₂)` carry the characters `(a₁ i, b₁ i)`,
`(a₂ i, b₂ i)`, `(b₁' i, a₁' i)`, `(b₂' i, a₂' i)` of `[U(1)]`, the norm-one ideles of `E` modulo
those from `E`, and the polynomials `P₁`, `P₂`, `P₁'`, `P₂'`, whose Fock vectors are the real theta
data.

The hypothesis `IsSquare` says:
* the rank of `A` is that of `A'` plus `2 t`;
* the number `N` of negative signs of `W` is that of `A` and `A'` together, and
  `2 N + 2 ≤ card (n₁ ⊕ n₂) ≤ 2 μ τ + 2 N` at every infinite place `τ`;
* `ν i` is tame for `𝔪 i ≠ 1`: it has weight `μ` at the infinite places, and its tame part is
  nontrivial exactly at the places dividing `𝔪 i` and defines the character `χ i` of the residue
  ring `R = 𝓞 E / 𝔪 i`;
* the four pairs are edges `e₁ → e`, `ē₂ → ē`, `ē' → ē₁`, `e' → e₂`, a bar being complex conjugation
  (`New.Exchange.IsPairEdge`): the characters have weights independent of `i`, and the theta
  integral lifts forms of the first type to forms of the second;
* with `α[m]` the Hecke character `x ↦ α (x / x̄) * υ x ^ (-m)`, each of the four products
  `a₁[card n₁] a₂[card n₂]`, `a₁'[card n₁] a₂'[card n₂]`, `b₁[card n'] b₁'[card n]`,
  `b₂[card n'] b₂'[card n]` at `i` is the inverse of the base change `x ↦ ν i (x / x̄)`.

For a matrix `x` over `R`, `Θ i x` is the theta lift (`pairLift`) from `U₁` to `A` followed by the
transposed lift (`pairTransposedLift`) to `U₂`; the data modulo `𝔪 i` are the indicator functions of
the two column blocks of `x`. For a matrix `y` over `R`, `Θ' i y` is the transposed lift from `U₁`
to `A'` followed by the lift to `U₂`, for the indicator functions of the two row blocks of `y`.
Then:

(a) `Θ i (g x) = χ i (det g) • Θ i x` and `Θ' i (y g) = χ i (det g) • Θ' i y` for invertible `g`.

(b) There are `C > 0` and a number `κ`, possibly zero, both independent of `i`, and for each `i` a
number `c` with `‖c‖ ^ 2 = C * lValueProd S (ν i) t ≠ 0`, such that
`∑ Ψ' y • Θ' i y = (κ / c) • ∑ Ψ x • Θ i x` for all matched `Ψ`, `Ψ'`. Here `S` is the set of places
dividing `𝔪 i`, and `lValueProd S ν t = ∏_{w ∈ S} q_w ^ (t ^ 2) ∏_{1 ≤ z ≤ t} |L^S(z, ν)| ^ 2`, with
`q_w` the residue cardinality and `L^S(z, ν)` the Euler product of the base change of `ν` outside
`S ∪ S̄`. -/
theorem equivariant_and_exists_sum_eq_of_areMatched {E n n' n₁ n₂ : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}
    (A' : Space E n s) (A : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂) {I : Type*}
    {e : GInf E s' → ℂ} {e' : GInf E s → ℂ} {e₁ : GInf E s₁ → ℂ} {e₂ : GInf E s₂ → ℂ}
    {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : I → AutChar E}
    {P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
    {P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ}
    {P₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
    {P₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ} (σ : n ⊕ n' ≃ n₁ ⊕ n₂) {t : ℕ}
    {μ : InfinitePlace E → ℤ} {𝔪 : I → Modulus E} {ν : I → AutChar E}
    {χ : ∀ i : I, MulChar (𝔪 i).ResidueRing ℂ}
    (h_square : IsSquare e e' e₁ e₂ a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' P₁ P₂ P₁' P₂' t μ 𝔪 ν χ) :
    let Θ (i : I) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing) : U₁.Form e₁ →ₗ[ℂ] U₂.Form e₂ :=
      pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single x.toCols₂ 1) e e₂ ∘ₗ
        pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single x.toCols₁ 1) e₁ e
    let Θ' (i : I) (y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing) : U₁.Form e₁ →ₗ[ℂ] U₂.Form e₂ :=
      pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single y.toRows₂ 1) e' e₂ ∘ₗ
        pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single y.toRows₁ 1) e₁ e'
    -- (a)
    (∀ (i : I) (g : GL n' (𝔪 i).ResidueRing) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing),
      Θ i (g.val * x) = χ i g.val.det • Θ i x) ∧
    (∀ (i : I) (g : GL n (𝔪 i).ResidueRing) (y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing),
      Θ' i (y * g.val) = χ i g.val.det • Θ' i y) ∧
    -- (b)
    ∃ C : ℝ, 0 < C ∧ ∃ κ : ℂ, ∀ i : I, ∃ c : ℂ,
      ‖c‖ ^ 2 = C * lValueProd (𝔪 i).places (ν i) t ∧
      C * lValueProd (𝔪 i).places (ν i) t ≠ 0 ∧
      ∀ (Ψ : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing → ℂ)
        (Ψ' : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing → ℂ),
        AreMatched ⊤ σ (χ i) Ψ Ψ' →
          ∑ y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing, Ψ' y • Θ' i y =
            (κ / c) • ∑ x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing, Ψ x • Θ i x := by
  intro Θ Θ'
  -- Both products of characters of `U₁` and `U₂` are the character `rankTwist ν⁻¹` of `W`, whose
  -- inverse is tame for `(𝔪, χ)`.
  have h_card : card (n₁ ⊕ n₂) = card n' + card n := by simp [← card_congr σ, add_comm]
  have h_rank : card n' = card n + 2 * t := h_square.card_eq
  have h_even : 2 ∣ card (n₁ ⊕ n₂) := ⟨card n + t, by omega⟩
  have h_tame_inv (i : I) {α₁ α₂ : AutChar E}
      (hα : α₁.spaceChar (card n₁) * α₂.spaceChar (card n₂) = (ν i).baseChange⁻¹) :
      ∃ μ' : InfinitePlace E → ℤ, IsTameFor (𝔪 i) (α₁ * α₂)⁻¹ μ' (χ i) := by
    rw [(spaceChar_mul_spaceChar_eq_iff card_sum h_even).1 hα]
    exact (h_square.tame i).exists_inv_rankTwist_inv (n₁ ⊕ n₂)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · obtain ⟨μ', h_tame'⟩ : ∃ μ' : InfinitePlace E → ℤ,
        IsTameFor (𝔪 i) (a₁ i * a₂ i)⁻¹ μ' (χ i) := h_tame_inv i (h_square.spaceChar_mul_up i)
    exact pairTransposedLift_comp_pairLift_mul A U₁ U₂ h_square.edge₁ h_square.edge₂ i h_tame'
  · obtain ⟨μ', h_tame'⟩ : ∃ μ' : InfinitePlace E → ℤ,
        IsTameFor (𝔪 i) (a₁' i * a₂' i)⁻¹ μ' (χ i) := h_tame_inv i (h_square.spaceChar_mul_down i)
    exact pairLift_comp_pairTransposedLift_mul A' U₁ U₂ h_square.edge₁' h_square.edge₂' i h_tame'
  · exact exists_sum_pairLift_comp_pairTransposedLift_eq_smul A' A U₁ U₂ σ h_square

/-- The case of `New.Exchange.equivariant_and_exists_sum_eq_of_areMatched` in which the characters
of `[U(1)]` come from two families `a`, `b` indexed by finite types: `a` on the pairs `(U₁, A)` and
`(A', U₂)`, `b` on `(U₂, A)` and `(A', U₁)`, with `a i p * b i q = rankTwist (ν i)⁻¹ (n₁ ⊕ n₂)`
whenever `card p + card q = card n₁ + card n₂`; here `rankTwist α N = α * upsilonU1 ^ (card N / 2)`,
with `upsilonU1` the restriction to `[U(1)]` of the fixed splitting character. A type of forms is a
function on the real unitary group (`GInf`); `k₁`, `k₂`, `k`, `k'` are pairs of conjugate types on
`U₁`, `U₂`, `A`, `A'`, the edges `h₂`, `h₁'` of the family `b` are taken at `d`, the edges `h₁`,
`h₂'` of the family `a` at `!d`, and the forms in the conclusion have types `k₁ !d`, `k₂ !d`. The
four edges are edge families: the characters of each family have fixed weights, a common tame part,
and the theta integral with the Fock vector of the given polynomial lifts forms of the type at that
edge's index (`d` or `!d`) to forms of the type at the same index. The number `N` of negative signs
of `W = U₁ ⊕ U₂` is that of `A` and `A'` together, the rank of `A` is that of `A'` plus `2 t`,
`2 N + 2 ≤ card (n₁ ⊕ n₂) ≤ 2 μ τ + 2 N` at every infinite place `τ`, and `ν i` is tame of weight
`μ` for the modulus `𝔪 i`: it has weight `μ` at infinity, and its tame part is ramified exactly at
the primes of `𝔪 i` and defines the character `χ i` of the residue ring.

Send a form `f` from `U₁` to `U₂` through `A` (`Θ i x`: lift, then transposed lift) or through `A'`
(`Θ' i y`: transposed lift, then lift), the data modulo `𝔪 i` being the indicator functions of the
blocks of `x` or `y`. There are `C` and `κ`, and for each `i` some `c ≠ 0` with
`‖c‖ ^ 2 = C * lValueProd (𝔪 i).places (ν i) t`, such that for every functional `l` the functions
`L x = l (Θ i x f)` and `L' y = l (Θ' i y f)` satisfy `New.Exchange.SquareLaw` with constant
`κ / c`: both transform by `χ i ∘ det`, and `∑ Ψ' L' = (κ / c) ∑ Ψ L` for all matched `Ψ`, `Ψ'`. -/
lemma one_square_identity_of_isEdgeFamily (A' : Space E n s) (A : Space E n' s')
    (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂) {I : Type*}
    {k₁ : Bool → GInf E s₁ → ℂ} {k₂ : Bool → GInf E s₂ → ℂ} {d : Bool}
    {k : Bool → GInf E s' → ℂ} {Φ₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
    {Φ₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ} {k' : Bool → GInf E s → ℂ}
    {Φ₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
    {Φ₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ}
    {a b : I → ∀ (m : Type) [Fintype m], AutChar E} {ν : I → AutChar E} {𝔪 : I → Modulus E}
    {χ : ∀ i : I, MulChar (𝔪 i).ResidueRing ℂ}
    (h₂ : IsEdgeFamily b k₂ k d Φ₂) (h₁ : IsEdgeFamily a k₁ k (!d) Φ₁)
    (h₂' : IsEdgeFamily a k' k₂ (!d) Φ₂') (h₁' : IsEdgeFamily b k' k₁ d Φ₁') (σ : n ⊕ n' ≃ n₁ ⊕ n₂)
    (h_signs : negCount (s₁ ⊕ᵥ s₂) = negCount s' + negCount s) (t : ℕ)
    (h_rank : card n' = card n + 2 * t) (h_few_neg : 2 * negCount (s₁ ⊕ᵥ s₂) + 2 ≤ card (n₁ ⊕ n₂))
    {μ : InfinitePlace E → ℤ}
    (hμ : ∀ τ : InfinitePlace E, card (n₁ ⊕ n₂) ≤ 2 * μ τ + 2 * negCount (s₁ ⊕ᵥ s₂))
    (h_tame : ∀ i : I, IsTameFor (𝔪 i) (ν i) μ (χ i))
    (h_chars : ∀ (i : I) {p q : Type} [Fintype p] [Fintype q],
      card p + card q = card n₁ + card n₂ → a i p * b i q = rankTwist (ν i)⁻¹ (n₁ ⊕ n₂)) :
    let Θ (i : I) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing) :
        U₁.Form (k₁ !d) →ₗ[ℂ] U₂.Form (k₂ !d) :=
      modTransposedLift U₂ A (b i) Φ₂ (Pi.single x.toCols₂ 1) (k !d) (k₂ !d) ∘ₗ
        modLift U₁ A (a i) Φ₁ (Pi.single x.toCols₁ 1) (k₁ !d) (k !d)
    let Θ' (i : I) (y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing) :
        U₁.Form (k₁ !d) →ₗ[ℂ] U₂.Form (k₂ !d) :=
      modLift A' U₂ (a i) Φ₂' (Pi.single y.toRows₂ 1) (k' !d) (k₂ !d) ∘ₗ
        modTransposedLift A' U₁ (b i) Φ₁' (Pi.single y.toRows₁ 1) (k₁ !d) (k' !d)
    ∃ (C : ℝ) (κ : ℂ), ∀ i : I, ∃ c : ℂ,
      c ≠ 0 ∧
      ‖c‖ ^ 2 = C * lValueProd (𝔪 i).places (ν i) t ∧
      ∀ (f : U₁.Form (k₁ !d)) (l : U₂.Form (k₂ !d) →ₗ[ℂ] ℂ),
        SquareLaw (χ i) σ (κ / c) (fun x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing ↦ l (Θ i x f))
          (fun y : Matrix (n₁ ⊕ n₂) n (𝔪 i).ResidueRing ↦ l (Θ' i y f)) := by
  intro Θ Θ'
  have h_card : card (n₁ ⊕ n₂) = card n' + card n := by simp [← card_congr σ, add_comm]
  have h_card' : card n' + card n = card n₁ + card n₂ := h_card.symm.trans card_sum
  have h_even : 2 ∣ card (n₁ ⊕ n₂) := ⟨card n + t, by omega⟩
  -- in each pair of ranks the two splitting characters multiply to the inverse base change of `ν`
  have h_ab (i : I) {p q : Type} [Fintype p] [Fintype q]
      (hpq : card p + card q = card n₁ + card n₂) :
      (a i p).spaceChar (card p) * (b i q).spaceChar (card q) = (ν i).baseChange⁻¹ :=
    (spaceChar_mul_spaceChar_eq_iff (card_sum.trans hpq.symm) h_even).2 (h_chars i hpq)
  have h_ba (i : I) {p q : Type} [Fintype p] [Fintype q]
      (hpq : card p + card q = card n₁ + card n₂) :
      (b i p).spaceChar (card p) * (a i q).spaceChar (card q) = (ν i).baseChange⁻¹ := by
    rw [mul_comm, h_ab i ((add_comm (card q) (card p)).trans hpq)]
  obtain ⟨h_left, h_right, C, -, κ, h_law⟩ :=
    equivariant_and_exists_sum_eq_of_areMatched A' A U₁ U₂ σ
    { negCount_eq := h_signs
      card_eq := h_rank
      negCount_lt_half := h_few_neg
      card_le_weight := hμ
      tame := h_tame
      edge₁ := h₁.isPairEdge
      edge₂ := h₂.isPairEdge_star
      edge₁' := h₁'.isPairEdge_star
      edge₂' := h₂'.isPairEdge
      spaceChar_mul_up := fun i ↦ h_ab i rfl
      spaceChar_mul_down := fun i ↦ h_ba i rfl
      spaceChar_mul_first := fun i ↦ h_ab i h_card'
      spaceChar_mul_second := fun i ↦ h_ba i h_card' }
  refine ⟨C, κ, fun i ↦ ?_⟩
  obtain ⟨c, h_size, h_ne, h_part⟩ := h_law i
  have hc : c ≠ 0 := ne_zero_of_norm_sq_eq h_size h_ne
  -- each clause is an identity of linear maps, evaluated at `f` and followed by `l`
  refine ⟨c, hc, h_size, fun f l ↦
    { left_mul := fun g x ↦ ?_
      right_mul := fun g y ↦ ?_
      sum_eq_of_areMatched := fun Ψ Ψ' hΨ ↦ ?_ }⟩
  · have h_map : Θ i (g.val * x) = χ i g.val.det • Θ i x := h_left i g x
    rw [h_map, LinearMap.smul_apply, map_smul, smul_eq_mul]
  · have h_map : Θ' i (y * g.val) = χ i g.val.det • Θ' i y := h_right i g y
    rw [h_map, LinearMap.smul_apply, map_smul, smul_eq_mul]
  · have h_map : ∑ y, Ψ' y • Θ' i y = (κ / c) • ∑ x, Ψ x • Θ i x := h_part Ψ Ψ' hΨ
    simpa using congrArg (fun L ↦ l (L f)) h_map

end New.Exchange

end

end GrhPort4

-- New.Determinant.Chain.ChainNorms
section GrhPort5

/-!
# Norms along the chain of theta lifts and injectivity of ι_ϑ

This file proves the two commutation relations in the squares of the triangle of lifts and
computes the adjoints of descents. With these, the lifts satisfy the conditions
`New.Exchange.IsTriangle`. This file then compares the chain ι_ϑ (`New.Data.lowerChainAtLevel`)
with the weighted chain of the triangle `z = false`. Here J_M is the principal level at the chosen
places `New.Data.chosenPlace`, and Q is the product of the places of the twist ϑ. The weighted
chain `New.Exchange.weightedChain` is the composite of the lifts `New.Data.triangleLift`, the n-th
multiplied by N_n = `New.Data.triangleGLCard` false ϑ n, an order of GL over a residue ring.

The node `(i, n)` of a triangle is the space of the interval `[i + 1, i + n]`: it has the stem and
the blocks `i + 1, …, i + n`. The nodes `(i, 0)` are the empty intervals; they carry the space at
`(0, 0)` negated `i` times. The lift `triangleLift` goes along a right pair and adds the last block.
The descent `triangleTransposedLift` is a transposed lift along a left pair and removes the first
block; it stands for the adjoint of the map that adds this block. The ascent `triangleReversedLift`
is a transposed lift along the reversed pair and adds the first block. The flag `z = false` selects
the chain Y₀, …, Y_m, and `z = true` the second chain, which is untwisted, has blocks of length
`t - 1` and starts from Y₀ plus a line.

## Main definitions and results

* `New.Data.exists_triangleLift_triangleTransposedLift_comm`,
  `New.Data.exists_triangleTransposedLift_adjoint_comm`: the two commutation relations, with the
  moduli of their constants.
* `New.Data.exists_isTriangle`: with suitable descents these data satisfy the conditions
  `New.Exchange.IsTriangle`; for `z = false` also `New.Exchange.HasSquareModuli`, with the ratios of
  Hecke values `New.Data.quotientRatio` as moduli.
* `New.Data.inner_lowerChainAtLevel`: inner products of lifts are a multiple of those along the
  chain.
* `New.Data.lowerChainAtLevel_injective`: ι_ϑ is injective, because the chain is.

Notions from other files:
* `New.Data.RowIndex`, `New.Data.Y`: The basis index set of Y₀: e₁, …, e_ϱ, the indices of X₀, a
  middle vector, and e*₁, …, e*_ϱ. The basis index set of Y_j: the block `RowIndex`, then j blocks
  of t indices each.
* `New.Data.MFoldTwist`: a twist ϑ whose tame part ψ has ψ_wⁿ non-trivial for all places w in its
  set Q and 1 ≤ n ≤ m.
* `New.Data.chosenLevel`, `New.Data.lastLevel`: The level J_M consists of the elements of
  K₀ = `New.stdLevel` that are 1 modulo the chosen places `New.Data.chosenPlace`. The level J_ϑ(Y_m)
  on Y_m consists of those elements of J_M that are block upper triangular modulo Q.
* `New.Data.triangleModulus`, `New.Data.triangleGLCard`: the modulus 𝔪 of the triangle, and the
  order of the general linear group of a node modulo 𝔪. A lift times this order is the lift for the
  measure that gives the principal level of 𝔪 the volume 1.
* `New.Data.HasAbsUpToNormPower c f`: `‖c ϑ‖²` is `(f ϑ)²` times a constant, possibly zero, and a
  fixed integral power of the norm of Q.

## Relation to the literature

The chain of m theta lifts from U(Y_0) to the definite U(Y_m), mostly outside the range of Rallis's
formula, is injective at level J_M. On target forms its Gram form is that of a product of m Hecke
operators times a scalar whose modulus is a product of ratios of Hecke values. The norm and
injectivity of a single cuspidal theta lift, also below Weil's range, are known in the literature.
Related work: Gan–Qiu–Takeda, Regularized Siegel–Weil formula and Rallis inner product formula (Thm
1.3), 2014; Bruinier–Funke, Injectivity of the Kudla–Millson lift, 2010; He, Compositions of theta
correspondences, 2005.
-/

noncomputable section

section TriangleArrows

open MeasureTheory Matrix Complex ComplexConjugate Fintype LinearMap

namespace New

open Rows Exchange WeilData Space Modulus SiegelWeil ComplexInnerProductSpace

namespace Data

attribute [local implicit_reducible] Data.GridIndex BlockIndex kernelPair

/-! ### The two squares -/

/-- The two diagonals of the square with nodes `(i, n + 1)`, `(i, n + 2)`, `(i + 1, n)` and
`(i + 1, n + 1)` have the same number of negative signs. -/
lemma negCount_gridSigns_add {P : Parameters} (D : Data P) (z : Bool) {i n : ℕ} :
    negCount (D.gridSigns z i 0 (n + 1)) + negCount (D.gridSigns z (i + 1) 0 (n + 1)) =
      negCount (D.gridSigns z i 0 (n + 1 + 1)) + negCount (D.gridSigns z (i + 1) 0 n) := by
  simp_rw [negCount_gridSigns_eq_sum, ← Finset.sum_add_distrib]
  -- compare the parities of the exponents of `-1` entry by entry
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  grind [entrySign_eq_ite]

/-- Fewer than half of the signs `gridSigns` at the node `(0, n + 1)`, taken with the offsets `i`
and `i + 1`, are negative; both have the index set `GridIndex z 0 (n + 1)`. Only base entries can be
negative: the added blocks have sign `+1`. -/
lemma negCount_gridSigns_add_lt {P : Parameters} (D : Data P) (z : Bool) {i n : ℕ} :
    negCount (D.gridSigns z i 0 (n + 1)) + negCount (D.gridSigns z (i + 1) 0 (n + 1)) <
      card (D.GridIndex z 0 (n + 1)) := by
  have h_neg (j : ℕ) : negCount (D.gridSigns z j 0 (n + 1)) ≤ D.r + z.toNat := by
    simpa [negCount_gridSigns_eq_sum] using Finset.card_filter_le (.range (D.r + z.toNat)) _
  have h_block : D.r + z.toNat < D.t - z.toNat := by grind [D.r_add_six_le_t, z.toNat_le]
  rw [card_gridIndex]
  nlinarith [h_neg i, h_neg (i + 1)]

/-- The ranks along a row of the triangle form an arithmetic progression. -/
lemma card_gridIndex_add_card_gridIndex {P : Parameters} (D : Data P) (z : Bool) (n : ℕ) :
    card (D.GridIndex z 0 n) + card (D.GridIndex z 0 (n + 1 + 1)) =
      2 * card (D.GridIndex z 0 (n + 1)) := by
  simp +arith [card_gridIndex, add_mul]

/-- Let `1 ≤ j ≤ D.m` (`LiftIndex`), and let `quotientPair j` be the pair of the quotient of two
characters of the chain at distance `j`, of weight `-c τ = -j * D.gap` at the place `τ`. The rank in
column `j` of the triangle is at most `c τ`. -/
lemma card_gridIndex_le_quotientPair_negWeight {P : Parameters} (D : Data P) (z : Bool)
    (j : D.LiftIndex) (τ : NumberField.InfinitePlace D.E) :
    card (D.GridIndex z 0 j) ≤ (D.quotientPair j).negWeight τ := by
  change card (D.GridIndex z 0 j) ≤ j.val * (2 * D.halfGap)
  rw [card_gridIndex]
  nlinarith [D.k_add_t_add_one_le_halfGap, D.r_add_six_le_t, j.prop.1, z.toNat_le,
    D.t.sub_le z.toNat]

/-- The character of a square of the triangle `z`. Let `1 ≤ n + 1 ≤ D.m` (`LiftIndex`), and let `p`,
`q`, `r` be index types of hermitian spaces, with `card p + card q = card r` even. The character
`gridChar` of U(1)(𝔸) that the lift adding the block `n + i + 2` has at an end of index type `p`,
times the character `leftPairChar` of the left pairs of row `i` at an end of index type `q`, is
`ν * ϑ ^ (n + 1)` times the splitting character `upsilonU1` to the power `card r / 2` (`rankTwist`).
Here `ν`, the character of `quotientPair (n + 1)`, is the quotient of `untwistedLiftChar` at
`j + n + 1` by that at `j`, for any `j`, and `ϑ` is replaced by the trivial twist if `z = true`
(`triangleTwist`). -/
lemma gridChar_mul_leftPairChar {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist)
    {i n : ℕ} (hn : n + 1 ∈ D.LiftIndex) {p q r : Type} [Fintype p] [Fintype q] [Fintype r]
    (h_card : card p + card q = card r) (h_even : Even (card r)) :
    D.gridChar ϑ (!z) (n + i + 1) p * D.leftPairChar z ϑ i q =
      rankTwist ((D.quotientPair ⟨n + 1, hn⟩).character * (triangleTwist ϑ z).toAutChar ^ (n + 1))
        r := by
  -- Written additively, the identity compares the exponent of each basic character.
  apply_fun Additive.ofMul
  cases z
  all_goals
    simp [quotientPair, leftPairChar, rankTwist, gridChar, liftChar, untwistedLiftChar,
      TameChar.pow,
      toAutChar_one_and_toTwist_one_and_Q_one]
    match_scalars <;> grind

/-- The square law for point data around the square with nodes `(i, n + 1)`, `(i, n + 2)`,
`(i + 1, n)` and `(i + 1, n + 1)` of the triangle `z`, for `i + n + 1 < D.m`. The transposed lifts
`triangleTransposedLift` go from `(i, j + 1)` to `(i + 1, j)` and are formed with polynomials `Φ₀`,
`Φ₁` that make edges along the left pairs at `(i, n)`, `(i, n + 1)` (`IsLeftPair`). Let `ν` be the
character of `quotientPair (n + 1)`, of weight `-negWeight`, replace `ϑ` by the trivial twist if
`z = true`, and let `(ν * ϑ ^ (n + 1))⁻¹` be tamely ramified exactly at the modulus, where it is
given by the character `χ ϑ` of the residue ring (`IsTameFor`). Apply a linear form `L` to the two
composites around the square, each edge having as datum the indicator function of a block of the
matrix `ξ` or `η`. These functions `A ξ`, `B η` satisfy `SquareLaw` with constant `κ / c`: both
transform by `χ ϑ ∘ det`, and `∑ g B = κ / c * ∑ f A` whenever `f`, `g` are supported on the last
rows of `k⁻¹` and the first columns of `k`, for invertible `k`, with values there in the ratio
`χ ϑ (det k)` (`AreMatched`); `swapFirstTwo` reorders the blocks of indices. Here `‖c‖ ^ 2` is a
constant times `lValueProd`, the product of the `|L(k, (ν * ϑ ^ (n + 1))⁻¹)| ^ 2` off the modulus
for `k` from `1` to the block length `D.t - z.toNat`, times a power of the residue cardinalities at
the modulus. -/
lemma exists_squareLaw_triangleTransposedLift {P : Parameters} (D : Data P) (z : Bool) {i n : ℕ}
    (h_lt : i + (n + 1) < D.m) (hn : n + 1 ∈ D.LiftIndex)
    {Φ₀ : D.EdgePoly z n (n + 1)} {Φ₁ : D.EdgePoly z (n + 1) (n + 1 + 1)}
    (h_pair₀ : D.IsLeftPair z i n Φ₀) (h_pair₁ : D.IsLeftPair z i (n + 1) Φ₁)
    {χ : ∀ ϑ : D.MFoldTwist, MulChar (triangleModulus z ϑ).ResidueRing ℂ}
    (h_tame : ∀ ϑ : D.MFoldTwist, IsTameFor (triangleModulus z ϑ)
      ((D.quotientPair ⟨n + 1, hn⟩).character * (triangleTwist ϑ z).toAutChar ^ (n + 1))⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ (D.quotientPair ⟨n + 1, hn⟩).negWeight τ) (χ ϑ)) :
    ∃ (C : ℝ) (κ : ℂ), ∀ ϑ : D.MFoldTwist, ∃ c ≠ (0 : ℂ),
      ‖c‖ ^ 2 = C * lValueProd (triangleModulus z ϑ).places
        ((D.quotientPair ⟨n + 1, hn⟩).character * (triangleTwist ϑ z).toAutChar ^ (n + 1))⁻¹
        (D.t - z.toNat) ∧
      ∀ (y : D.TriangleForm z i (n + 1)) (L : D.TriangleForm z (i + 1) (n + 1) →ₗ[ℂ] ℂ),
        SquareLaw (χ ϑ)
          (swapFirstTwo : D.GridIndex z 0 n ⊕ D.GridIndex z 0 (n + 1 + 1) ≃
            D.GridIndex z 0 (n + 1) ⊕ D.GridIndex z 0 (n + 1)) (κ / c)
          (fun ξ ↦ L (D.triangleTransposedLift z ϑ i (n + 1) Φ₁ (Pi.single ξ.toCols₂ 1)
            (D.triangleDatumLift z ϑ i (n + 1) (Pi.single ξ.toCols₁ 1) y)))
          (fun η ↦ L (D.triangleDatumLift z ϑ (i + 1) n (Pi.single η.toRows₂ 1)
            (D.triangleTransposedLift z ϑ i n Φ₀ (Pi.single η.toRows₁ 1) y))) := by
  have h_upper := D.isEdgeFamily_triangleKernel z h_lt
  -- the upper and the lower lift have the same character, of index `n + i + 1`
  simp only [triangleDatumLift, n.succ_add] at h_upper ⊢
  refine one_square_identity_of_isEdgeFamily _ _ _ _ h_pair₁ h_upper
    (D.isEdgeFamily_triangleKernel z (i := i + 1) (by lia)) h_pair₀ swapFirstTwo ?signs
    (D.t - z.toNat) ?rank ?range (fun τ ↦ ?weight) h_tame ?chars
  case signs => rw [negCount_sumElim, negCount_gridSigns_add]
  case rank => simp +arith [card_gridIndex, add_mul]
  case range => grind [negCount_sumElim, card_sum, D.negCount_gridSigns_add_lt z (i := i) (n := n)]
  case weight =>
    grind [card_sum, D.card_gridIndex_le_quotientPair_negWeight z ⟨n + 1, hn⟩ τ,
      D.card_gridIndex_add_card_gridIndex z n]
  case chars =>
    intro ϑ p q _ _ h_card
    rw [inv_inv]
    exact D.gridChar_mul_leftPairChar z ϑ hn (by simpa using h_card) (by simp)

/-- The first commutation relation, in the square with nodes `(i, n + 1)`, `(i, n + 2)`,
`(i + 1, n)`, `(i + 1, n + 1)` of the triangle `z`, for `i + n + 1 < D.m`, the number of lifts of
the data `D`. The transposed lifts `triangleTransposedLift` go from `(i, j + 1)` to `(i + 1, j)` and
are formed with polynomials at infinity `Φ₀`, `Φ₁` that make edges along the left pairs at `(i, n)`,
`(i, n + 1)` (`IsLeftPair`). For every twist `ϑ` and function `Ψ` on matrices modulo the modulus,
the transposed lift with datum `Ψ` followed by the lift, weighted by the group order
`triangleGLCard z ϑ n`, is a multiple of the lift followed by the transposed lift with datum
`nextDatum Ψ`, weighted by `triangleGLCard z ϑ (n + 2)`. The factor is `conj (β ϑ)⁻¹`, which is `0`
where `β ϑ = 0`. For `z = false`, `‖β ϑ‖²` is the square of `quotientRatio`, a product of ratios of
Hecke values, times a constant and a fixed power of the norm of the modulus Q of `ϑ`. -/
theorem exists_triangleLift_triangleTransposedLift_comm {P : Parameters} (D : Data P) (z : Bool)
    {i n : ℕ} (h_lt : i + (n + 1) < D.m) {Φ₀ : D.EdgePoly z n (n + 1)}
    {Φ₁ : D.EdgePoly z (n + 1) (n + 1 + 1)} (h_pair₀ : D.IsLeftPair z i n Φ₀)
    (h_pair₁ : D.IsLeftPair z i (n + 1) Φ₁) :
    ∃ β : D.MFoldTwist → ℂ,
      (∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum z ϑ n (n + 1)) (y : D.TriangleForm z i (n + 1))
          (x : D.TriangleForm z (i + 1) (n + 1)),
        triangleGLCard z ϑ n * ⟪x, D.triangleLift z ϑ (i + 1) n
          (D.triangleTransposedLift z ϑ i n Φ₀ Ψ y)⟫ =
          conj (β ϑ)⁻¹ * triangleGLCard z ϑ (n + 2) *
            ⟪x, D.triangleTransposedLift z ϑ i (n + 1) Φ₁ (nextDatum Ψ)
              (D.triangleLift z ϑ i (n + 1) y)⟫) ∧
      (z = false → D.HasAbsUpToNormPower β (D.quotientRatio (i + 1) (i + 1 + n + 1))) := by
  -- Expand both finite data in point data, for which the square law holds, and apply
  -- `SquareLaw.sum_eq_nextDatum`.
  let dist : D.LiftIndex := ⟨n + 1, n.succ_pos, by omega⟩
  let ν : D.CriticalPair := D.quotientPair dist
  choose C κ c _hc_ne hc_norm h_law using
    D.exists_squareLaw_triangleTransposedLift z h_lt dist.prop h_pair₀ h_pair₁
      fun ϑ : D.MFoldTwist ↦ ν.isTameFor_inv_mul_pow (isRamified_quotientPair dist)
        (D.triangleExponent z) dist (triangleTwist ϑ z)
  refine ⟨fun ϑ ↦ conj (c ϑ / κ), fun ϑ Ψ y x ↦ ?_, ?_⟩
  · let R : Type := (triangleModulus z ϑ).ResidueRing
    have h_points :
        triangleGLCard z ϑ n * ∑ η : Matrix (D.GridIndex z 0 (n + 1)) (D.GridIndex z 0 n) R,
            Ψ η * ⟪x, D.triangleLift z ϑ (i + 1) n
              (D.triangleTransposedLift z ϑ i n Φ₀ (Pi.single η 1) y)⟫ =
          κ / c ϑ * triangleGLCard z ϑ (n + 2) *
            ∑ ξ : Matrix (D.GridIndex z 0 (n + 1 + 1)) (D.GridIndex z 0 (n + 1)) R, nextDatum Ψ ξ *
              ⟪x, D.triangleTransposedLift z ϑ i (n + 1) Φ₁ (Pi.single ξ 1)
                (D.triangleLift z ϑ i (n + 1) y)⟫ := by
      -- the index types of the nodes unfold to the sum types of `sum_eq_nextDatum`
      simpa [triangleLift_eq_triangleDatumLift] using! (h_law ϑ y (innerₛₗ ℂ x)).sum_eq_nextDatum Ψ
    rw [D.triangleTransposedLift_eq_sum z ϑ Φ₀, D.triangleTransposedLift_eq_sum z ϑ Φ₁]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, map_inv₀, conj_conj, inv_div]
    exact h_points
  · rintro rfl
    have h_ratio : D.quotientRatio (i + 1) (i + 1 + n + 1) =
        fun ϑ ↦ D.lRatioProd ν.character ν.z (ϑ.pow dist) :=
          funext (quotientRatio_add_eq_lRatioProd dist (i + 1))
    rw [h_ratio]
    refine ν.hasAbsUpToNormPower_of_norm_sq_eq_lValueProd 1 dist (C := C / ‖κ‖ ^ 2) fun ϑ ↦ ?_
    have h_norm : ‖c ϑ‖ ^ 2 =
        C * lValueProd (D.twistModulus ϑ 1).places (ν.character * ϑ.toAutChar ^ dist.val)⁻¹ ν.z :=
          hc_norm ϑ
    rw [RCLike.norm_conj, norm_div, div_pow, h_norm, div_mul_eq_mul_div]

/-- The square law for point data in the square with reversed pairs of the triangle `z = false` (the
twisted one), for `i + n + 1 < D.m`. The reversed lifts `triangleReversedLift` go from `(i + 1, j)`
to `(i, j + 1)` and are formed with polynomials `Φ₀`, `Φ₁` that make edges along the reversed pairs
at `(i, n)`, `(i, n + 1)` (`IsReversedPair`). Let `ν` be the character of `quotientPair (n + 1)`, of
weight `-negWeight`, and let `(ν * ϑ ^ (n + 1))⁻¹` be tamely ramified exactly at the modulus, where
it is given by the character `χ ϑ` of the residue ring (`IsTameFor`). Apply a linear form `L` to the
two composites from `(i + 1, n)` to `(i, n + 2)`, each edge having as datum the indicator function
of a block of the matrix `ξ` or `η`. These functions `A ξ`, `B η` satisfy `SquareLaw` with constant
`κ / c`: both transform by `χ ϑ ∘ det`, and `∑ g B = κ / c * ∑ f A` for all functions `f`, `g`
matched by `χ ϑ` (`AreMatched`). Here `‖c‖ ^ 2` does not depend on `ϑ`. -/
lemma exists_squareLaw_triangleReversedLift {P : Parameters} (D : Data P) {i n : ℕ}
    (h_lt : i + (n + 1) < D.m) (hn : n + 1 ∈ D.LiftIndex)
    {Φ₀ : D.EdgePoly false (n + 1) n} {Φ₁ : D.EdgePoly false (n + 1 + 1) (n + 1)}
    (h_rev₀ : D.IsReversedPair false i n Φ₀) (h_rev₁ : D.IsReversedPair false i (n + 1) Φ₁)
    {χ : ∀ ϑ : D.MFoldTwist, MulChar (triangleModulus false ϑ).ResidueRing ℂ}
    (h_tame : ∀ ϑ : D.MFoldTwist, IsTameFor (triangleModulus false ϑ)
      ((D.quotientPair ⟨n + 1, hn⟩).character * ϑ.toAutChar ^ (n + 1))⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ (D.quotientPair ⟨n + 1, hn⟩).negWeight τ) (χ ϑ)) :
    ∃ (C : ℝ) (κ : ℂ), ∀ ϑ : D.MFoldTwist, ∃ c ≠ (0 : ℂ), ‖c‖ ^ 2 = C ∧
      ∀ (y : D.TriangleForm false (i + 1) n) (L : D.TriangleForm false i (n + 1 + 1) →ₗ[ℂ] ℂ),
        SquareLaw (χ ϑ)
          (swapFirstTwo : D.GridIndex false 0 (n + 1) ⊕ D.GridIndex false 0 (n + 1) ≃
            D.GridIndex false 0 n ⊕ D.GridIndex false 0 (n + 1 + 1)) (κ / c)
          (fun ξ ↦ L (D.triangleReversedLift false ϑ i (n + 1) Φ₁ (Pi.single ξ.toCols₂ 1)
            (D.triangleDatumLift false ϑ (i + 1) n (Pi.single ξ.toCols₁ 1) y)))
          (fun η ↦ L (D.triangleDatumLift false ϑ i (n + 1) (Pi.single η.toRows₂ 1)
            (D.triangleReversedLift false ϑ i n Φ₀ (Pi.single η.toRows₁ 1) y))) := by
  have h_ranks : card (D.GridIndex false 0 n ⊕ D.GridIndex false 0 (n + 1 + 1)) =
      2 * card (D.GridIndex false 0 (n + 1)) := by
    rw [card_sum, card_gridIndex_add_card_gridIndex]
  have h_upper := D.isEdgeFamily_triangleKernel false h_lt
  -- the upper and the lower lift have the same character, of index `n + i + 1`
  simp only [triangleDatumLift, n.succ_add] at h_upper ⊢
  have h_square := one_square_identity_of_isEdgeFamily (gridSpace ..) (gridSpace ..) (gridSpace ..)
    (gridSpace ..) h_rev₁
    (D.isEdgeFamily_triangleKernel false (i := i + 1) (by lia)) h_upper h_rev₀ swapFirstTwo ?signs 0
      rfl
    ?range (fun τ ↦ ?weight) h_tame ?chars
  case signs => rw [negCount_sumElim, add_comm, ← negCount_gridSigns_add, add_comm]
  case range =>
    rw [h_ranks, negCount_sumElim, add_comm (negCount _), ← negCount_gridSigns_add]
    linarith [D.negCount_gridSigns_add_lt false (i := i) (n := n)]
  case weight => grind [D.card_gridIndex_le_quotientPair_negWeight false ⟨n + 1, hn⟩ τ]
  case chars =>
    intro ϑ p q _ _ h_card
    rw [inv_inv, ← add_assoc]
    exact D.gridChar_mul_leftPairChar false ϑ hn (by simpa using h_card) (by grind)
  -- the two middle spaces have equal rank, so the product of `L`-values is empty
  have h_empty (S : Set (FinPlace D.E)) (ν : AutChar D.E) : lValueProd S ν 0 = 1 := by
    simp [lValueProd]
  simpa only [h_empty, mul_one] using! h_square

/-- If `‖c ϑ‖ ^ 2` is the inverse of a fixed power of the number of elements of the residue ring of
`triangleModulus false ϑ`, then `c` has modulus `1` in the sense of `HasAbsUpToNormPower`. -/
lemma HasAbsUpToNormPower.of_norm_sq_mul_card_pow_eq_one {P : Parameters} {D : Data P}
    {c : D.MFoldTwist → ℂ} {k : ℕ}
    (hc : ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 * card (triangleModulus false ϑ).ResidueRing ^ k = 1) :
    D.HasAbsUpToNormPower c 1 := by
  refine .of_norm_sq_eq_mul_card_zpow 1 1 (-k) fun ϑ ↦ ?_
  rw [one_mul, _root_.zpow_neg, _root_.zpow_natCast]
  exact eq_inv_of_mul_eq_one_left (hc ϑ)

/-- The commutation relation in the square with reversed pairs of the triangle `z = false` (the
twisted one), for `i + n + 1 < D.m`, the number of lifts of the data `D`. The reversed lifts
`triangleReversedLift` go from `(i + 1, j)` to `(i, j + 1)`. They are formed with polynomials `Φ₀`,
`Φ₁` that make edges along the reversed pairs at `(i, n)`, `(i, n + 1)` (`IsReversedPair`), and with
`fourierDatum`, the Fourier transform of the complex conjugate, of a datum `Ψ` and of its extension
`nextDatum Ψ` to the next column. The reversed lift followed by the lift is `γ ϑ` times the lift
followed by the reversed lift, where `‖γ ϑ‖²` is a constant times a fixed power of the norm of the
modulus Q of the twist `ϑ` (`HasAbsUpToNormPower γ 1`). -/
theorem exists_triangleLift_triangleReversedLift_comm {P : Parameters} (D : Data P) {i n : ℕ}
    (h_lt : i + (n + 1) < D.m) {Φ₀ : D.EdgePoly false (n + 1) n}
    {Φ₁ : D.EdgePoly false (n + 1 + 1) (n + 1)} (h_rev₀ : D.IsReversedPair false i n Φ₀)
    (h_rev₁ : D.IsReversedPair false i (n + 1) Φ₁) :
    ∃ γ : D.MFoldTwist → ℂ, D.HasAbsUpToNormPower γ 1 ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1)) (y : D.TriangleForm false (i + 1) n)
          (x : D.TriangleForm false i (n + 1 + 1)),
        ⟪x, D.triangleLift false ϑ i (n + 1)
          (D.triangleReversedLift false ϑ i n Φ₀ (D.fourierDatum false ϑ Ψ) y)⟫ =
          γ ϑ * ⟪x, D.triangleReversedLift false ϑ i (n + 1) Φ₁
            (D.fourierDatum false ϑ (nextDatum Ψ))
            (D.triangleLift false ϑ (i + 1) n y)⟫ := by
  -- The modulus is squarefree, so the tame character `χ ϑ` is primitive. Expand both Fourier
  -- transforms in point data and apply `SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum`.
  let dist : D.LiftIndex := ⟨n + 1, n.succ_pos, by omega⟩
  let ν : D.CriticalPair := D.quotientPair dist
  let χ (ϑ : D.MFoldTwist) : MulChar (triangleModulus false ϑ).ResidueRing ℂ :=
    ((triangleModulus false ϑ).charOfTamePart (ν.tamePart * ϑ.tamePart ^ (n + 1)))⁻¹
  have h_tame (ϑ : D.MFoldTwist) : IsTameFor (triangleModulus false ϑ)
      (ν.character * ϑ.toAutChar ^ (n + 1))⁻¹ (fun τ ↦ ν.negWeight τ) (χ ϑ) :=
    ν.isTameFor_inv_mul_pow (isRamified_quotientPair dist) 1 dist ϑ
  choose C κ c _hc_ne hc_norm h_law using
    D.exists_squareLaw_triangleReversedLift h_lt dist.prop h_rev₀ h_rev₁ h_tame
  choose γ hγ h_fourier using fun ϑ : D.MFoldTwist ↦
    SquareLaw.exists_sum_matrixFourier_eq_sum_nextDatum (D.Y n) (Fin D.t)
      (isPrimitive_primAddChar _)
      (isPrimitiveMulChar_of_isTameFor (h_tame ϑ))
  refine ⟨γ * fun ϑ ↦ κ / c ϑ, ?_, fun ϑ Ψ y x ↦ ?_⟩
  · have h_gauss : D.HasAbsUpToNormPower γ 1 := .of_norm_sq_mul_card_pow_eq_one hγ
    have h_exchange : D.HasAbsUpToNormPower (fun ϑ ↦ κ / c ϑ) 1 :=
      .of_norm_sq_eq_mul_card_zpow 1 (‖κ‖ ^ 2 / C) 0 (by simp [hc_norm, div_pow])
    simpa using h_gauss.mul h_exchange
  · let R : Type := (triangleModulus false ϑ).ResidueRing
    have h_points :
        ∑ η : Matrix (D.GridIndex false 0 n) (D.GridIndex false 0 (n + 1)) R,
            D.fourierDatum false ϑ Ψ η *
              ⟪x, D.triangleLift false ϑ i (n + 1)
                (D.triangleReversedLift false ϑ i n Φ₀ (Pi.single η 1) y)⟫ =
          γ ϑ * (κ / c ϑ) *
            ∑ ξ : Matrix (D.GridIndex false 0 (n + 1)) (D.GridIndex false 0 (n + 1 + 1)) R,
              D.fourierDatum false ϑ (n := n + 1) (n' := n + 1 + 1) (nextDatum Ψ) ξ *
                ⟪x, D.triangleReversedLift false ϑ i (n + 1) Φ₁ (Pi.single ξ 1)
                  (D.triangleLift false ϑ (i + 1) n y)⟫ := by
      -- the index types of the nodes unfold to the sum types of
      -- `exists_sum_matrixFourier_eq_sum_nextDatum`
      simpa [triangleLift_eq_triangleDatumLift] using! h_fourier ϑ Ψ (h_law ϑ y (innerₛₗ ℂ x))
    rw [D.triangleReversedLift_eq_sum false ϑ Φ₀, D.triangleReversedLift_eq_sum false ϑ Φ₁]
    simpa [inner_sum, inner_smul_right] using h_points

/-! ### Adjoints of descents and the triangle conditions -/

/-- The scalar matrix `Modulus.flipScalar` of the modulus of the triangle, a central element of the
finite adelic unitary group of a node in column `n`. Reversing a theta kernel translates by it. -/
abbrev reversalScalar {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist) (n : ℕ) :
    Gf D.E (D.GridIndex z 0 n) :=
  (triangleModulus z ϑ).flipScalar (D.GridIndex z 0 n)

/-- Reversal of the theta kernel of a left pair of the triangle `z = false` (the twisted one),
between the hermitian spaces `V`, `W` at the nodes `(i + 1, n)`, `(i, n + 1)`, with the characters
`χ ϑ n`, `χ ϑ (n + 1)` given by `leftPairChar`. The kernel `modKernel` depends on a datum `Ψ`, a
function on matrices modulo the modulus (`EdgeDatum`), and a polynomial `Φ` at infinity
(`EdgePoly`). Its conjugate is `τ ϑ ≠ 0` times the kernel from `W` to `V` with datum
`fourierDatum Ψ`, the Fourier transform of the conjugate of `Ψ`, and with the signed transpose
`flipPoly` of the conjugate of `Φ`, translated by the scalar matrix `reversalScalar`. Here `‖τ ϑ‖²`
is a constant times a fixed power of the norm of the modulus Q of `ϑ`. -/
lemma exists_conj_modKernel_leftPair_eq {P : Parameters} (D : Data P) (i n : ℕ) :
    let V : Space D.E (D.GridIndex false 0 n) (D.gridSigns false (i + 1) 0 n) :=
      D.gridSpace (i + 1) false 0 n
    let W : Space D.E (D.GridIndex false 0 (n + 1)) (D.gridSigns false i 0 (n + 1)) :=
      D.gridSpace i false 0 (n + 1)
    let χ (ϑ : D.MFoldTwist) (j : ℕ) : AutChar D.E :=
      D.leftPairChar false ϑ i (D.GridIndex false 0 j)
    ∃ τ : D.MFoldTwist → ℂ, D.HasAbsUpToNormPower τ 1 ∧ (∀ ϑ : D.MFoldTwist, τ ϑ ≠ 0) ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1)) (Φ : D.EdgePoly false n (n + 1))
          (g : New.G D.E (D.gridSigns false (i + 1) 0 n))
          (h : New.G D.E (D.gridSigns false i 0 (n + 1))),
        conj (modKernel V W (χ ϑ n) (χ ϑ (n + 1)) (triangleModulus false ϑ) Ψ Φ g h) =
          τ ϑ * modKernel W V (χ ϑ (n + 1)) (χ ϑ n) (triangleModulus false ϑ)
            (D.fourierDatum false ϑ Ψ) (flipPoly (D.gridSigns false (i + 1) 0 n)
              (D.gridSigns false i 0 (n + 1)) (Φ.map conj)) h
                (g * (1, D.reversalScalar false ϑ n)) := by
  intro V W χ
  choose τ h_norm h_swap using fun ϑ : D.MFoldTwist ↦
    exists_conj_modKernel_eq_swap (triangleModulus false ϑ) V W (χ ϑ n) (χ ϑ (n + 1))
  refine ⟨τ, .of_norm_sq_mul_card_pow_eq_one h_norm, fun ϑ ↦ ?_, h_swap⟩
  simpa using left_ne_zero_of_mul_eq_one (h_norm ϑ)

/-- In the triangle `z = false` (the twisted one), let `Φ` make an edge along the left pair from
`(i + 1, n)` to `(i, n + 1)` (`IsLeftPair`) and `Φ'` in the other direction (`IsReversedPair`). The
adjoint of `triangleTransposedLift` with `Φ` and datum `Ψ`, from forms at `(i, n + 1)` to forms at
`(i + 1, n)`, is `c ϑ` times the following map: right translation (`triangleRep`) by the inverse of
the scalar matrix `reversalScalar`, then `triangleReversedLift` with `Φ'` and `fourierDatum Ψ`, the
Fourier transform of the conjugate of `Ψ`. Here `‖c ϑ‖²` is a constant times a fixed power of the
norm of the modulus Q of the twist `ϑ`. -/
lemma exists_inner_triangleTransposedLift_eq {P : Parameters} (D : Data P) {i n : ℕ}
    {Φ : D.EdgePoly false n (n + 1)} {Φ' : D.EdgePoly false (n + 1) n}
    (hΦ : D.IsLeftPair false i n Φ) (hΦ' : D.IsReversedPair false i n Φ') :
    ∃ c : D.MFoldTwist → ℂ, D.HasAbsUpToNormPower c 1 ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1)) (x : D.TriangleForm false i (n + 1))
          (y : D.TriangleForm false (i + 1) n),
        ⟪D.triangleTransposedLift false ϑ i n Φ Ψ x, y⟫ =
          c ϑ * ⟪x, D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ)
            (D.triangleRep false (i + 1) n (D.reversalScalar false ϑ n)⁻¹ y)⟫ := by
  -- Reverse the kernel of the descent, and trade the transposed polynomial for `Φ'` and `κ`.
  obtain ⟨turn, h_turn_modulus, -, h_turn⟩ := D.exists_conj_modKernel_leftPair_eq i n
  let Q : D.EdgePoly false (n + 1) n :=
    flipPoly (D.gridSigns false (i + 1) 0 n) (D.gridSigns false i 0 (n + 1)) (Φ.map conj)
  obtain ⟨κ, hκ⟩ := hΦ'.petersson_lift_eq_mul_inner_modTransposedLift Q
  refine ⟨turn * fun _ ↦ conj κ, by simpa using h_turn_modulus.mul (.const (conj κ)),
    fun ϑ Ψ x y ↦ ?_⟩
  let u : Gf D.E (D.GridIndex false 0 n) := D.reversalScalar false ϑ n
  let y' : D.TriangleForm false (i + 1) n := D.triangleRep false (i + 1) n u⁻¹ y
  -- `L` is the lift of the conjugate of `x` along the reversed pair
  let L : New.G D.E (D.gridSigns false (i + 1) 0 n) → ℂ := Space.lift
    (pairThetaKer (D.gridSpace i false 0 (n + 1)) (D.gridSpace (i + 1) false 0 n)
      (D.leftPairChar false ϑ i (D.GridIndex false 0 (n + 1)))
      (D.leftPairChar false ϑ i (D.GridIndex false 0 n)))
    (modDatum _ _ (triangleModulus false ϑ) (D.fourierDatum false ϑ Ψ) (Fock.polyVector _ Q))
    (star x.val)
  have h_conj (g : New.G D.E (D.gridSigns false (i + 1) 0 n)) :
      conj ((D.triangleTransposedLift false ϑ i n Φ Ψ x).val g) = turn ϑ * L (g * (1, u)) := by
    refine (congrArg conj (hΦ.modTransposedLift_apply _ _ ϑ Ψ x g)).trans ?_
    simp [L, Q, u, lift_modDatum_apply, ← integral_conj, h_turn, mul_assoc, integral_const_mul]
  have h_trade : (D.gridSpace (i + 1) false 0 n).petersson y'.val (star L) =
      κ * ⟪D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ) y', x⟫ :=
    hκ ϑ _ _ (triangleModulus false ϑ) (D.fourierDatum false ϑ Ψ) x y'
  calc ⟪D.triangleTransposedLift false ϑ i n Φ Ψ x, y⟫
      = ⟪formRep _ _ u⁻¹ (D.triangleTransposedLift false ϑ i n Φ Ψ x), y'⟫ :=
        (inner_formRep u⁻¹ _ y).symm
    _ = turn ϑ * (D.gridSpace (i + 1) false 0 n).petersson (star L) y'.val := by
      simp [inner_eq_petersson, petersson, formRep_apply, h_conj, mul_assoc, integral_const_mul,
        Prod.mk_one_one]
    _ = turn ϑ * conj κ * ⟪x, D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ)
      y'⟫ := by
      rw [← conj_petersson, h_trade, map_mul, inner_conj_symm, mul_assoc]

/-- In the triangle `z = false` (the twisted one), let `Φ` make an edge along the left pair from
`(i + 1, n)` to `(i, n + 1)` (`IsLeftPair`) and `Φ'` in the other direction (`IsReversedPair`).
Right translation (`triangleRep`) by the inverse of the scalar matrix `reversalScalar`, followed by
`triangleReversedLift` with `Φ'` and `fourierDatum Ψ`, the Fourier transform of the conjugate of
`Ψ`, is `c ϑ` times the adjoint of `triangleTransposedLift` with `Φ` and `Ψ`. Here `‖c ϑ‖²` is a
constant times a fixed power of the norm of the modulus Q of the twist `ϑ`. -/
lemma exists_inner_triangleReversedLift_eq {P : Parameters} (D : Data P) {i n : ℕ}
    {Φ : D.EdgePoly false n (n + 1)} {Φ' : D.EdgePoly false (n + 1) n}
    (hΦ : D.IsLeftPair false i n Φ) (hΦ' : D.IsReversedPair false i n Φ') :
    ∃ c : D.MFoldTwist → ℂ, D.HasAbsUpToNormPower c 1 ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1)) (x : D.TriangleForm false i (n + 1))
          (y : D.TriangleForm false (i + 1) n),
        ⟪x, D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ)
            (D.triangleRep false (i + 1) n (D.reversalScalar false ϑ n)⁻¹ y)⟫ =
          c ϑ * ⟪D.triangleTransposedLift false ϑ i n Φ Ψ x, y⟫ := by
  -- Write `Φ'` as the transpose of the conjugate of some `Q`, reverse the kernel, and trade `Q` for
  -- `Φ`.
  obtain ⟨Q, hQ⟩ :=
    exists_flipPoly_map_conj_eq (D.gridSigns false (i + 1) 0 n) (D.gridSigns false i 0 (n + 1)) Φ'
  obtain ⟨turn, h_turn_modulus, h_turn_ne, h_turn⟩ := D.exists_conj_modKernel_leftPair_eq i n
  obtain ⟨κ, hκ⟩ := hΦ.petersson_lift_eq_mul_inner_modTransposedLift Q
  refine ⟨turn⁻¹ * fun _ ↦ κ, by simpa using h_turn_modulus.inv.mul (.const κ),
    fun ϑ Ψ x y ↦ ?_⟩
  let A : D.TriangleForm false i (n + 1) :=
    D.triangleReversedLift false ϑ i n Φ' (D.fourierDatum false ϑ Ψ)
    (D.triangleRep false (i + 1) n (D.reversalScalar false ϑ n)⁻¹ y)
  -- `L` is the lift of the conjugate of `y` along the left pair, with the polynomial `Q`
  let L : New.G D.E (D.gridSigns false i 0 (n + 1)) → ℂ := Space.lift
    (pairThetaKer (D.gridSpace (i + 1) false 0 n) (D.gridSpace i false 0 (n + 1))
      (D.leftPairChar false ϑ i (D.GridIndex false 0 n))
      (D.leftPairChar false ϑ i (D.GridIndex false 0 (n + 1))))
    (modDatum _ _ (triangleModulus false ϑ) Ψ (Fock.polyVector _ Q)) (star y.val)
  have h_conj (h : New.G D.E (D.gridSigns false i 0 (n + 1))) :
      conj (L h) = turn ϑ * A.val h := by
    -- write both sides as integrals, conjugate under the integral and reverse the kernel
    refine .trans ?_ (congrArg _ (hΦ'.modTransposedLift_formRep_inv_apply _ _ ϑ _ _ y h).symm)
    simp [L, lift_modDatum_apply, ← integral_conj, h_turn, hQ, mul_assoc, integral_const_mul]
  rw [Pi.mul_apply, Pi.inv_apply, mul_assoc, eq_inv_mul_iff_mul_eq₀ (h_turn_ne ϑ)]
  calc turn ϑ * ⟪x, A⟫ = (D.gridSpace i false 0 (n + 1)).petersson x.val (star L) := by
        simp [inner_eq_petersson, petersson, h_conj, mul_left_comm _ (turn ϑ), integral_const_mul]
    _ = κ * ⟪D.triangleTransposedLift false ϑ i n Φ Ψ x, y⟫ :=
      hκ ϑ _ _ (triangleModulus false ϑ) Ψ y x

/-- Let `i + n < D.m`, the number of lifts of the data `D`. The theta lift `triangleLift` for the
twist `ϑ`, from forms at the node `(i, n)` of the triangle `z` to forms at `(i, n + 1)`, commutes up
to a scalar of absolute value `1` with the right translations (`triangleRep`) by the inverses of the
scalar matrices `reversalScalar` in the finite adelic unitary groups of the two nodes. -/
lemma exists_triangleLift_reversalScalar_eq {P : Parameters} (D : Data P) (z : Bool)
    (ϑ : D.MFoldTwist) {i n : ℕ} (h_lt : i + n < D.m) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ y : D.TriangleForm z i n,
      D.triangleLift z ϑ i n (D.triangleRep z i n (D.reversalScalar z ϑ n)⁻¹ y) =
        η • D.triangleRep z i (n + 1) (D.reversalScalar z ϑ (n + 1))⁻¹
          (D.triangleLift z ϑ i n y) := by
  -- The central pair acts on the datum of the lift through the character `pairChar`, so the lift
  -- intertwines the two translations up to a value of that character.
  have h_arrow := (D.isEdgeFamily_triangleKernel z h_lt).isArrow_lift (D.gridSpace i z 0 n)
    (D.gridSpace i z 0 (n + 1)) (pointDatum (triangleModulus z ϑ).ResidueRing) ϑ
  obtain ⟨η, hη, h_law⟩ : ∃ η : ℂ, ‖η‖ = 1 ∧ ∀ f : D.TriangleForm z i n,
      D.triangleRep z i (n + 1) (D.reversalScalar z ϑ (n + 1)) (D.triangleLift z ϑ i n f) =
        η • D.triangleLift z ϑ i n (D.triangleRep z i n (D.reversalScalar z ϑ n) f) :=
    ⟨pairChar _ _ _, Circle.norm_coe _, h_arrow.formRep_formLift_of_eq_smul
      (pairWeil_flipScalar (𝔪 := triangleModulus z ϑ) ..)⟩
  refine ⟨η, hη, fun y ↦ ?_⟩
  apply ((D.triangleRep z i (n + 1)).apply_bijective (D.reversalScalar z ϑ (n + 1))).injective
  rw [h_law, map_smul, Representation.self_inv_apply, Representation.self_inv_apply]

/-- For `i + n < D.m`, every form `x` at the node `(i, n + 1)` has an image `x'` at the node
`(i, n)` under the adjoint of the lift `triangleLift`. -/
lemma exists_inner_triangleLift_eq {P : Parameters} (D : Data P) (z : Bool) (ϑ : D.MFoldTwist)
    {i n : ℕ} (h_lt : i + n < D.m) (x : D.TriangleForm z i (n + 1)) :
    ∃ x' : D.TriangleForm z i n, ∀ y : D.TriangleForm z i n,
      ⟪D.triangleLift z ϑ i n y, x⟫ = ⟪y, x'⟫ := by
  have h_edge := D.isEdgeFamily_triangleKernel z h_lt
  obtain ⟨h_source, h_target, -⟩ := D.isEdgeFamily_triangleKernel z h_lt
  exact ⟨_, (h_edge.isArrow_lift _ _ _ ϑ).inner_formLift_adjoint (h_edge.isArrow_swap _ _ _ ϑ)
    (h_target _).2 (h_source true).2 x⟩

/-- The second commutation relation in adjoint form, in the triangle `z = false` (the twisted one),
for `i + n + 1 < D.m`, the number of lifts of the data `D`. The transposed lifts
`triangleTransposedLift` go from `(i, j + 1)` to `(i + 1, j)` and are formed with polynomials `Φ₀`,
`Φ₁` that make edges along the left pairs at `(i, n)`, `(i, n + 1)` (`IsLeftPair`). Let `x'` be the
image of `x` under the adjoint of `triangleLift` from `(i, n + 1)` to `(i, n + 2)`. Take the
transposed lift of `x` with `nextDatum Ψ`, the extension of the datum `Ψ` to the next column, and
apply the adjoint of `triangleLift` from `(i + 1, n)` to `(i + 1, n + 1)`. Up to a factor
`conj (κ ϑ)` this is the transposed lift of `x'` with `Ψ`, where `‖κ ϑ‖²` is a constant times a
fixed power of the norm of the modulus Q of the twist `ϑ` (`HasAbsUpToNormPower κ 1`). -/
theorem exists_triangleTransposedLift_adjoint_comm {P : Parameters} (D : Data P) {i n : ℕ}
    (h_lt : i + (n + 1) < D.m) {Φ₀ : D.EdgePoly false n (n + 1)}
    {Φ₁ : D.EdgePoly false (n + 1) (n + 1 + 1)} (h_pair₀ : D.IsLeftPair false i n Φ₀)
    (h_pair₁ : D.IsLeftPair false i (n + 1) Φ₁) :
    ∃ κ : D.MFoldTwist → ℂ, D.HasAbsUpToNormPower κ 1 ∧
      ∀ (ϑ : D.MFoldTwist) (Ψ : D.EdgeDatum false ϑ n (n + 1))
          (x : D.TriangleForm false i (n + 1 + 1)) (x' : D.TriangleForm false i (n + 1)),
        (∀ y : D.TriangleForm false i (n + 1), ⟪D.triangleLift false ϑ i (n + 1) y, x⟫ = ⟪y, x'⟫) →
        ∀ y : D.TriangleForm false (i + 1) n, ⟪D.triangleTransposedLift false ϑ i n Φ₀ Ψ x', y⟫ =
          κ ϑ * ⟪D.triangleTransposedLift false ϑ i (n + 1) Φ₁ (nextDatum Ψ) x,
            D.triangleLift false ϑ (i + 1) n y⟫ := by
  -- Turn the first descent into a reversed lift, commute it with the lift, and turn it back.
  obtain ⟨Φ₀', h_rev₀⟩ := D.exists_isReversedPair (i := i) (n := n) false h_lt.le
  obtain ⟨Φ₁', h_rev₁⟩ := D.exists_isReversedPair false h_lt
  obtain ⟨c₀, hc₀, h_descent⟩ := D.exists_inner_triangleTransposedLift_eq h_pair₀ h_rev₀
  obtain ⟨c₁, hc₁, h_ascent⟩ := D.exists_inner_triangleReversedLift_eq h_pair₁ h_rev₁
  obtain ⟨γ, hγ, h_comm⟩ := D.exists_triangleLift_triangleReversedLift_comm h_lt h_rev₀ h_rev₁
  choose η hη h_shift using fun ϑ : D.MFoldTwist ↦
    D.exists_triangleLift_reversalScalar_eq (i := i + 1) (n := n) false ϑ (by lia)
  have hη' : D.HasAbsUpToNormPower η 1 := ⟨1, 0, by simp [hη]⟩
  refine ⟨c₀ * γ * η * c₁, by simpa using ((hc₀.mul hγ).mul hη').mul hc₁,
    fun ϑ Ψ x x' h_adj y ↦ ?_⟩
  let A₀ : D.TriangleForm false (i + 1) n →ₗ[ℂ] D.TriangleForm false i (n + 1) :=
    D.triangleReversedLift false ϑ i n Φ₀' (D.fourierDatum false ϑ Ψ)
  let A₁ : D.TriangleForm false (i + 1) (n + 1) →ₗ[ℂ] D.TriangleForm false i (n + 1 + 1) :=
    D.triangleReversedLift false ϑ i (n + 1) Φ₁' (D.fourierDatum false ϑ (nextDatum Ψ))
  let y' : D.TriangleForm false (i + 1) n :=
    D.triangleRep false (i + 1) n (D.reversalScalar false ϑ n)⁻¹ y
  calc ⟪D.triangleTransposedLift false ϑ i n Φ₀ Ψ x', y⟫ = c₀ ϑ * ⟪x', A₀ y'⟫ := h_descent ϑ Ψ x' y
    _ = c₀ ϑ * ⟪x, D.triangleLift false ϑ i (n + 1) (A₀ y')⟫ := by
      rw [← inner_conj_symm x', ← h_adj, inner_conj_symm]
    _ = c₀ ϑ * (γ ϑ * ⟪x, A₁ (D.triangleLift false ϑ (i + 1) n y')⟫) := by rw [h_comm]
    _ = c₀ ϑ * (γ ϑ * (η ϑ * (c₁ ϑ * ⟪D.triangleTransposedLift false ϑ i (n + 1) Φ₁ (nextDatum Ψ) x,
          D.triangleLift false ϑ (i + 1) n y⟫))) := by
      rw [h_shift, map_smul, inner_smul_right, h_ascent]
    _ = _ := by simp only [Pi.mul_apply, mul_assoc]

/-- There are linear maps `d`, the descents, from `(i, n + 1)` to `(i + 1, n)` with the following
properties. With the theta lifts `triangleLift` from `(i, n)` to `(i, n + 1)`, the group orders
`triangleGLCard` as weights and the embeddings `triangleEmbedding` at `(i, 0)` of the forms at
`(0, 0)` fixed by the base level, they form a triangle `IsTriangle` of size `D.m`: each square
commutes up to a constant, on the copies of the base forms the first lift is adjoint to the first
descent, and their composite maps the copy in row `i` injectively to that in row `i + 1`. For
`z = false` the squares satisfy `HasSquareModuli`: their constants have the moduli `quotientRatio`
in the sense of `HasAbsUpToNormPower`, and the descent of the adjoint image of a form under the
upper lift is a multiple of the adjoint image of its descent under the lower lift, by a constant of
modulus `1` in the sense of `HasAbsUpToNormPower`. -/
theorem exists_isTriangle {P : Parameters} (D : Data P) (z : Bool) :
    ∃ d : D.MFoldTwist → ∀ i n : ℕ, D.TriangleForm z i (n + 1) →ₗ[ℂ] D.TriangleForm z (i + 1) n,
      IsTriangle D.m (D.triangleGLCard z) (D.triangleLift z) d (D.triangleEmbedding z) ∧
      (z = false →
        HasSquareModuli D.m (D.triangleGLCard z) D.HasAbsUpToNormPower D.quotientRatio
          (D.triangleLift z) d) := by
  -- The datum at `n = 0` makes the descent the adjoint of the lift; `nextDatum` gives the others.
  choose! Φ h_left_pair using fun (i n : ℕ) (h : i + n < D.m) ↦ D.exists_isLeftPair z h
  have h_adjoint_datum (i : ℕ) (h : i + 0 < D.m) (ϑ : D.MFoldTwist) :
      ∃ Ψ : D.EdgeDatum z ϑ 0 1, ∀ (y : D.TriangleForm z i 0) (x : D.TriangleForm z i 1),
        ⟪x, D.triangleLift z ϑ i 0 y⟫ = ⟪D.triangleTransposedLift z ϑ i 0 (Φ i 0) Ψ x,
          formNegEquiv _ _ y⟫ :=
    (D.isEdgeFamily_triangleKernel z h).exists_inner_modLift_eq_inner_modTransposedLift
      (D.gridSpace i z 0 0)
      (D.gridSpace i z 0 (0 + 1)) (h_left_pair i 0 h) ϑ
        (pointDatum (triangleModulus z ϑ).ResidueRing)
  choose! Ψ₀ h_adjoint using h_adjoint_datum
  -- the datum of the descent at `(i, n)` is defined by recursion on `n`
  let e (ϑ : D.MFoldTwist) (i : ℕ) : ∀ n : ℕ, D.EdgeDatum z ϑ n (n + 1) :=
    Nat.rec (Ψ₀ i ϑ) fun _ ↦ nextDatum
  let d (ϑ : D.MFoldTwist) (i n : ℕ) : D.TriangleForm z i (n + 1) →ₗ[ℂ] D.TriangleForm z (i + 1)
    n :=
    D.triangleTransposedLift z ϑ i n (Φ i n) (e ϑ i n)
  -- the first commutation relation
  have h_square (i n : ℕ) (h : i + (n + 1) < D.m) : ∃ β : D.MFoldTwist → ℂ,
      SquareCommutes (D.triangleGLCard z) (D.triangleLift z) d i n β ∧
      (z = false → D.HasAbsUpToNormPower β (D.quotientRatio (i + 1) (i + 1 + n + 1))) := by
    obtain ⟨β, h_comm, hβ⟩ :=
      D.exists_triangleLift_triangleTransposedLift_comm z h (h_left_pair i n h.le)
        (h_left_pair i (n + 1) h)
    refine ⟨β, fun ϑ y ↦ ext_inner_left ℂ fun x ↦ ?_, hβ⟩
    rw [inner_smul_right, inner_smul_right, div_eq_inv_mul, ← map_inv₀]
    -- the datum `e ϑ i (n + 1)` is by definition `nextDatum (e ϑ i n)`
    exact h_comm ϑ (e ϑ i n) y x
  -- With a = `triangleFirstLift`, let v be the form whose copy is d (a y). Then
  -- ⟪v, x⟫ = ⟪a y, a x⟫, which gives the level of v and the injectivity.
  have h_base (i : ℕ) (h : i < D.m) (ϑ : D.MFoldTwist) (y : D.triangleBase z)
    (v : D.TriangleForm z 0 0)
      (hv : D.triangleNegEquiv z (i + 1) v = d ϑ i 0
        (D.triangleLift z ϑ i 0 (D.triangleEmbedding z i y))) :
      v ∈ D.triangleBase z ∧ (v = 0 → y = 0) := by
    have h_pair (x : D.TriangleForm z 0 0) :
        ⟪v, x⟫ = ⟪D.triangleFirstLift z ϑ i y, D.triangleFirstLift z ϑ i x⟫ := by
      rw [← (D.triangleNegEquiv z (i + 1)).inner_map_map, hv]
      exact (h_adjoint i h ϑ (D.triangleNegEquiv z i x) _).symm
    obtain ⟨C, h_lift⟩ := D.exists_hasSum_inner_triangleFirstLift z i h
    obtain ⟨h_level, -⟩ := h_lift ϑ y
    exact h_level v h_pair
  -- the fields of `IsTriangle` in order: squares, adjointness, return to the base, injectivity
  refine ⟨d, ⟨fun i n h ↦ ?_, fun i h ϑ y ↦ ?_, fun i h ϑ y ↦ ?_, fun i h ϑ y hy ↦ ?_⟩, ?_⟩
  · obtain ⟨β, h_comm, -⟩ := h_square i n h
    exact ⟨β, h_comm⟩
  · -- the adjointness holds by the choice of the datum at `n = 0`
    exact h_adjoint i h ϑ (D.triangleEmbedding z i y)
  · obtain ⟨v, hv⟩ := (D.triangleNegEquiv z (i + 1)).surjective
      (d ϑ i 0 (D.triangleLift z ϑ i 0 (D.triangleEmbedding z i y)))
    obtain ⟨hv_mem, -⟩ := h_base i h ϑ y v hv
    exact ⟨⟨v, hv_mem⟩, hv⟩
  · obtain ⟨-, h_inj⟩ := h_base i h ϑ y 0 (by rw [hy, map_zero])
    exact h_inj rfl
  · rintro rfl
    refine ⟨.one, .mul, fun i n h ↦ ?_, fun i n h ↦ ?_⟩
    · obtain ⟨β, h_comm, hβ⟩ := h_square i n h
      exact ⟨β, hβ rfl, h_comm⟩
    · -- the second commutation relation
      obtain ⟨κ, hκ, h_adj⟩ :=
        D.exists_triangleTransposedLift_adjoint_comm h (h_left_pair i n h.le)
          (h_left_pair i (n + 1) h)
      refine ⟨κ, hκ, fun ϑ x ↦ ?_⟩
      obtain ⟨x', hx'⟩ := D.exists_inner_triangleLift_eq false ϑ h x
      exact ⟨x', hx', h_adj ϑ (e ϑ i n) x x' hx'⟩

end Data

end New

end TriangleArrows

namespace New.Data

open Finset Fintype Exchange Subgroup LevelPlaces

/-- The index set `D.Y 1` has two blocks: `blockNumber 1` is `0` on `RowIndex` and `1` on `Fin D.t`.
In `GL (D.Y 1)` over a commutative ring, the group of block upper triangular matrices (`parabolic`)
has the same index as the opposite parabolic `rangeParabolic` of the first block. -/
lemma index_rangeParabolic_inl_eq {P : Parameters} (D : Data P) (R : Type) [CommRing R] :
    (rangeParabolic (R := R) (.inl : D.RowIndex ↪ D.Y 1)).index =
      (parabolic (R := R) (blockNumber (R := D.RowIndex) (T := Fin D.t) 1)).index := by
  rw [index_rangeParabolic]
  congr 1
  -- both groups consist of the matrices with the same vanishing block
  exact ext fun _ ↦ forall₂_congr (by simp! [lt_iff_le_and_ne])

/-- The index of the level `New.Data.lastLevel` ϑ in K₀ is the product of the orders of the full
`GL (D.Y D.m)` over the residue fields at the chosen places and of the indices of the block upper
triangular groups over the residue fields at the places of ϑ. -/
lemma stdLevelIndex_lastLevel_eq_prod {P : Parameters} (D : Data P) (ϑ : D.MFoldTwist) :
    stdLevelIndex (D.lastLevel ϑ) =
      (∏ i : (D.levelPlaces ϑ).ChosenIndex,
          Nat.card (GL (D.Y D.m) (ResField ((D.levelPlaces ϑ).chosenPlace i)))) *
        ∏ w : (D.levelPlaces ϑ).TwistIndex,
          (parabolic (R := ResField ((D.levelPlaces ϑ).twistPlace w))
            (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m)).index := by
  simp +instances [lastResidueLevel, relIndex_levelOf, Seesaw.index_pi_univ, placeAt,
    -Nat.card_eq_fintype_card]

/-- The weight `triangleGLCard false ϑ n` is the product of the orders of the general linear group
of the node `(0, n)` over the residue fields at the chosen places and at the places of ϑ. -/
lemma triangleGLCard_false_eq_prod {P : Parameters} (D : Data P) (ϑ : D.MFoldTwist) (n : ℕ) :
    D.triangleGLCard false ϑ n =
      (∏ i : (D.levelPlaces ϑ).ChosenIndex,
          Nat.card (GL (D.GridIndex false 0 n) (ResField ((D.levelPlaces ϑ).chosenPlace i)))) *
        ∏ w : (D.levelPlaces ϑ).TwistIndex,
          Nat.card (GL (D.GridIndex false 0 n) (ResField ((D.levelPlaces ϑ).twistPlace w))) := by
  simp +instances [triangleGLCard, triangleModulus, LevelPlaces.card_GL_levelModulus,
    relIndex_levelOf, Nat.card_pi, placeAt, -Nat.card_eq_fintype_card,
    -Bool.cond_eq_ite]

attribute [-simp] Bool.cond_eq_ite
attribute [local simp] Bool.cond_true Bool.cond_false

/-- Let m = `D.m` be the number of lifts of the data `D`. There are a constant C and an integer k
such that [K₀ : J] = C·N(Q)^k·δ(ϑ)^m·N_m / (N₀·N₁^m) for every twist ϑ whose tame part has
non-trivial powers up to m at all places of its set Q (`MFoldTwist`). Here N(Q) is the number of
elements of the residue ring of `twistModulus ϑ 0`, the product of the places in Q. The group
K₀ = `New.stdLevel` consists of the integral points, J = `lastLevel ϑ`, and
N_n = `triangleGLCard false ϑ n` is the order of a general linear group over a finite ring, so the
denominator is not zero. The number δ(ϑ) is the `gramFactor` of `descentPair ϑ 1`, a pair of spaces
W and V of ranks r and r + t: the index in K₀ of the level `DescentPair.levelGroup` on V, times
|GL_r| modulo Q and N(Q)^(tr), over |GL_r| modulo the prime divisors `chosenPlace` of `D.piM`. -/
lemma exists_stdLevelIndex_lastLevel_eq {P : Parameters} (D : Data P) :
    ∃ (C : ℂ) (k : ℤ), ∀ ϑ : D.MFoldTwist,
      (stdLevelIndex (D.lastLevel ϑ) : ℂ) =
        C * Fintype.card (D.twistModulus ϑ 0).ResidueRing ^ k * (D.descentPair ϑ 1).gramFactor ^ D.m
          *
            D.triangleGLCard false ϑ D.m /
          (D.triangleGLCard false ϑ 0 * D.triangleGLCard false ϑ 1 ^ D.m) := by
  -- Every quantity is a product over the chosen places times a product over `TwistIndex`. The
  -- former factors do not depend on `ϑ`; the constant (values at the trivial twist) absorbs
  -- them. At `w ∈ TwistIndex`, counting the flag groups leaves a fixed power of the number of
  -- elements of the residue field at `w`.
  choose k card_parab using exists_card_parabolic_blockNumber_eq D.RowIndex (Fin D.t)
  refine ⟨D.triangleGLCard false 1 0 *
      (D.triangleGLCard false 1 1 / (D.descentPair .one 1).gramFactor) ^ D.m,
    (k 1 - D.t * card D.RowIndex) * D.m - k D.m, fun ϑ ↦ ?_⟩
  let κ (w : (D.levelPlaces ϑ).TwistIndex) : Type := ResField ((D.levelPlaces ϑ).twistPlace w)
  -- Lagrange's theorem for the flag group in `GL (D.GridIndex false 0 n)` over the residue field at
  -- `w ∈ TwistIndex`.
  have card_GL_eq (n : ℕ) (w : (D.levelPlaces ϑ).TwistIndex) :
      (parabolic (R := κ w) (blockNumber (R := D.RowIndex) (T := Fin D.t) n)).index *
          (Nat.card (GL D.RowIndex (κ w)) * Nat.card (GL (Fin D.t) (κ w)) ^ n *
            Nat.card (κ w) ^ k n) =
        Nat.card (GL (D.GridIndex false 0 n) (κ w)) := by
    rw [← card_parab]
    exact index_mul_card _
  -- The trivial twist has empty `TwistIndex`.
  have no_places : (univ : Finset (D.levelPlaces .one).TwistIndex) = ∅ :=
    univ_eq_empty_iff.2 ⟨nofun⟩
  simp only [D.stdLevelIndex_lastLevel_eq_prod ϑ, D.triangleGLCard_false_eq_prod]
  -- Write both sides as products over the places, replace the orders of
  -- `GL (D.GridIndex false 0 1)` and `GL (D.GridIndex false 0 D.m)` at `w ∈ TwistIndex` by the flag
  -- count, and clear denominators. The index that enters `DescentPair.gramFactor` is that of the
  -- flag group of `D.GridIndex false 0 1`.
  let := Prop.linearOrder
  simp +instances [κ, index_rangeParabolic_inl_eq, no_places, ← card_GL_eq 1, ← card_GL_eq D.m,
    DescentPair.gramFactor, descentPair, DescentPair.rankDiff, descentResidueLevel,
    card_levelModulus_residueRing, card_ResField, relIndex_levelOf, Nat.card_pi,
      Seesaw.index_pi_univ,
    div_pow, prod_eq_zero_iff, zpow_sub₀, zpow_add₀, zpow_mul, prod_pow,
    -Nat.card_eq_fintype_card, prod_mul_distrib]
  have h_q : (∏ i : (D.levelPlaces ϑ.toTameChar).TwistIndex,
      ((D.levelPlaces ϑ.toTameChar).twistPlace i).q : ℂ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦
      Nat.cast_ne_zero.mpr ((D.levelPlaces ϑ.toTameChar).twistPlace i).q_pos.ne'
  simp only [mul_add, add_mul, sub_mul, mul_one, ← Nat.cast_mul, zpow_sub₀ h_q,
    zpow_add₀ h_q, zpow_natCast, pow_add]
  field_simp [prod_eq_zero_iff, NeZero.ne, index_ne_zero_of_finite]
  -- The factors at the chosen places for `ϑ` and for the trivial twist agree by definition.
  ring!

/-- Let m = `D.m` be the number of lifts of the data `D`, let ϑ be an m-fold twist, and let x, y be
forms on Y₀ = `spaceY 0` fixed by J_M, the principal level at the prime divisors of `D.piM`
(`principalForms`). Their images ι_ϑ x and ι_ϑ y (`lowerChainAtLevel`) are algebraic forms on the
definite space Y_m, and their inner product, a sum over the classes of the level, is
[K₀ : J]·d·⟨u x, u y⟩. Here J = `lastLevel ϑ`, [K₀ : J] = `stdLevelIndex J`, d is the dimension of
the weight on Y_m with column counts `columnsY`, the cardinality of `WeylIndex`, and u is the chain
of m lifts Y₀ → Y_m of the triangle, each multiplied by its weight `triangleGLCard`. -/
lemma inner_lowerChainAtLevel {P : Parameters} (D : Data P) (ϑ : D.MFoldTwist)
    (x y : D.principalForms (D.spaceY 0)) :
    let u : D.TriangleForm false 0 0 →ₗ[ℂ] D.TriangleForm false 0 D.m :=
      weightedChain (D.triangleGLCard false) (D.triangleLift false) ϑ 0 D.m
    inner ℂ (D.lowerChainAtLevel ϑ x) (D.lowerChainAtLevel ϑ y) =
      stdLevelIndex (D.lastLevel ϑ) * Fintype.card (WeylIndex (D.Y D.m) D.columnsY) *
        inner ℂ (u x.val) (u y.val) := by
  intro u
  -- `erw`: the space `gridSpace 0 false 0 D.m` of the chain is `spaceY D.m` only by unfolding
  erw [LevelForm.inner_eq_petersson (D.spaceY _) D.isHCParam_paramY]
  -- The function of the algebraic form `D.lowerChainAtLevel ϑ v` is the chain of lifts of `v`: the
  -- weights of the lifts, indices of principal levels, are the orders `D.triangleGLCard false ϑ`.
  have h_chain (v : D.principalForms (D.spaceY 0)) :
      ofAlgForm (D.paramY D.m) (D.signsY D.m) (D.lowerChainAtLevel ϑ v).val = (u v.val).val := by
    simpa [u, weightedChain, triangleGLCard, triangleModulus, LevelPlaces.card_GL_levelModulus]
      using! Space.ofAlgForm_toAlgForm D.isHCParam_paramY _
  simp_rw [h_chain, Space.inner_eq_petersson]
  -- `stdLevelIndex` is by definition the relative index of the level in K₀
  rfl

/-- For every m-fold twist ϑ, the chain ι_ϑ (`New.Data.lowerChainAtLevel`) from forms of level J_M
on U(Y₀) to forms of level `New.Data.lastLevel` ϑ on U(Y_m) is injective. -/
@[simp]
lemma lowerChainAtLevel_injective {P : Parameters} (D : Data P) (ϑ : D.MFoldTwist) :
    Function.Injective (D.lowerChainAtLevel ϑ) := by
  -- If `D.lowerChainAtLevel ϑ y = 0`, the chain of lifts of `y` vanishes
  -- (`inner_lowerChainAtLevel`); chains are injective.
  obtain ⟨d, h_triangle, -⟩ := D.exists_isTriangle false
  refine (injective_iff_map_eq_zero (D.lowerChainAtLevel ϑ)).2 fun y hy ↦ ?_
  have h_chain : weightedChain (D.triangleGLCard false) (D.triangleLift false) ϑ 0 D.m y.val =
    0 := by
    simpa [hy, relIndex_ne_zero_of_isLevel, -Fintype.card_pi] using D.inner_lowerChainAtLevel ϑ y y
  exact h_triangle.eq_zero_of_weightedChain_eq_zero D.m 0 (by simp) y h_chain

end New.Data

end

end GrhPort5

-- New.Determinant.Chain.NormOfChain
section GrhPort6

/-!
# The volume of ι on the target forms as a product of volumes of theta lifts

The volume of a linear map `u` between finite-dimensional Hilbert spaces is
`det (u* u) = u.normDet ^ 2`. For data `D`, the good forms (`New.Data.goodForms`) are the image of
the idempotent `New.Data.e₀`, and the target forms are the good forms on `Y₀`. `D.goodLift ϑ j` is
the restriction of the lift `D.singleLift ϑ j` to the good forms on `W_j`; its range is the space of
lifts.

* `New.Data.liftDeterminant`, `New.Data.chainDeterminant`: the volumes of the lift on the good forms
  and of `ι` on the target forms.
* `New.Data.exists_normDet_goodLift_sq_eq`: the volume of one lift in terms of the determinant on
  the target forms of the series of Rallis' formula.
* `New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct`: on the target forms `ι* ι` is the
  product `New.Data.rallisProduct` of these series times `c_Q ^ m`, up to a factor `c ϑ`, where the
  absolute value of `c ϑ` is a product of ratios of Hecke values, a power of the norm of the modulus
  of `ϑ` and a positive constant.
* `New.Data.exists_div_chainDeterminant_one_eq`: the resulting formula for
  `chainDeterminant ϑ / chainDeterminant 1`;
  `New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq` joins it with the
  positivity of the volumes.
* `New.Data.range_goodLift_le`: the space of lifts is spanned by lifts of good eigenforms.

Notions from other files:
* `New.Data.MFoldTwist`: a twist `ϑ` whose first `m` powers are twists.
* `New.Data.principalForms`: the forms of the fixed parameter on a space that are fixed by the
  principal level at the chosen places.
* `New.Data.singleLift`: the lift from principal forms on `W_j` to algebraic forms on `V_j`.
* `New.DescentPair.twistFactor`: the constant `c_Q` in the norm of one lift.
* `New.Data.lowerChainAtLevel`: the map `ι` from forms of principal level on `Y₀` to algebraic forms
  on `Y_m` of the last level of the twist.
* `New.Data.HasAbsUpToNormPower`: `D.HasAbsUpToNormPower c f` says that `‖c ϑ‖²` is `(f ϑ)²` times a
  constant, possibly zero, and a fixed integral power of the norm of the modulus of `ϑ`.
* `New.Data.quotientRatio`: `D.quotientRatio i j ϑ` is the product of the ratios of Hecke values of
  `D.untwistedLiftChar j / D.untwistedLiftChar i` at the twist `ϑ ^ (j - i)`.

## Relation to the literature

See `New.Determinant.Chain.ChainNorms` for related work.
-/

noncomputable section

namespace New.Data

open Finset LinearMap Module

attribute [local instance low] Fintype.ofFinite

section

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]

variable {P : Parameters} (D : Data P)

/-- Let `u : U →ₗ[ℂ] V` be a linear map between finite-dimensional complex inner product spaces `U`
and `V`, and `S` an endomorphism of `U` with `⟪u x, u y⟫ = a ⟪x, S y⟫` for all `x`, `y`. Then
`u.normDet ^ 2`, the volume det(u* u), equals `a ^ finrank ℂ U * S.det`. -/
lemma _root_.New.normDet_sq_eq_pow_mul_det [Module.Finite ℂ U] (u : U →ₗ[ℂ] V) (S : End ℂ U) {a : ℂ}
    (h_gram : ∀ x y : U, inner ℂ (u x) (u y) = a * inner ℂ x (S y)) :
    u.normDet ^ 2 = a ^ finrank ℂ U * S.det := by
  -- The hypothesis says `u* u = a S`; take determinants, using `det (u* u) = normDet u ^ 2`.
  have h_adjoint_comp : u.adjoint ∘ₗ u = a • S :=
    ext fun y ↦ ext_inner_left ℂ fun x ↦ by simp [adjoint_inner_right, inner_smul_right, h_gram]
  simpa [← normDet_sq] using congrArg LinearMap.det h_adjoint_comp

/-- The volume `liftDeterminant ϑ j` = det(u* u) = `u.normDet ^ 2` of the lift u = `singleLift` at
`j` for the twist ϑ^j, restricted to the good forms on U(W_j) (`New.Data.goodLift`). -/
def liftDeterminant (ϑ : D.MFoldTwist) (j : ℕ) : ℂ := ((D.goodLift (ϑ.pow j) j).normDet : ℂ) ^ 2

/-- For `1 ≤ j ≤ m` and every tame character `ϑ`, the volume `det(u* u) = u.normDet ^ 2` is
positive, where `u` is the lift from `W_j` for `ϑ`, restricted to the good forms: the lift is
injective. -/
theorem normDet_goodLift_sq_pos (ϑ : D.TameChar) (j : D.LiftIndex) :
    0 < (D.goodLift ϑ j).normDet ^ 2 := by
  rw [sq_pos_iff, Ne, normDet_eq_zero_iff_ker_ne_bot, not_not, ker_eq_bot]
  exact (D.singleLift_injective ϑ).comp (Submodule.injective_subtype _)

open scoped ComplexOrder in
/-- For `1 ≤ j ≤ m` the volume of the lift from `W_j` for the twist `ϑ ^ j`, restricted to the good
forms, is a positive real number. -/
theorem liftDeterminant_pos (ϑ : D.MFoldTwist) (j : D.LiftIndex) : 0 < D.liftDeterminant ϑ j := by
  rw [liftDeterminant]
  exact_mod_cast D.normDet_goodLift_sq_pos (ϑ.pow j) j

/-- The map ι_ϑ (`New.Data.lowerChainAtLevel`) restricted to the target forms, that is to the good
forms on Y₀. It takes values in the algebraic forms on Y_m whose weight has `columnsY` columns of
each height and last entry `lastEntry m`, and whose level is given by `lastResidueLevel` (trivial at
the chosen places, block upper triangular at the places of the twist) with the character
`lastLevelChar` made of the tame characters of the lifts on the diagonal blocks. -/
abbrev Θ (ϑ : D.MFoldTwist) :
    D.targetForms →ₗ[ℂ] (D.levelPlaces ϑ.toTameChar).LevelForm (lastResidueLevel ϑ.toTameChar)
      (lastLevelChar ϑ.toTameChar) D.columnsY (D.lastEntry D.m) :=
        D.lowerChainAtLevel ϑ ∘ₗ D.targetForms.subtype

/-- The volume `chainDeterminant ϑ` = det(u*u) of u = ι_ϑ (`New.Data.lowerChainAtLevel`), the map
from forms of principal level on Y₀ to forms on Y_m, restricted to the target forms (the good forms
on Y₀). -/
def chainDeterminant (ϑ : D.MFoldTwist) : ℂ := ((D.Θ ϑ).normDet : ℂ) ^ 2

open scoped ComplexOrder in
/-- For every m-fold twist `ϑ : D.MFoldTwist`, `D.chainDeterminant ϑ` is a positive real number.
This is the volume det(u* u) of the map u = ι_ϑ from forms on Y₀ to forms on Y_m, restricted to the
target forms. So this map is injective. -/
theorem chainDeterminant_pos (ϑ : D.MFoldTwist) : 0 < D.chainDeterminant ϑ := by
  rw [chainDeterminant, ← Complex.ofReal_pow, Complex.zero_lt_real, sq_pos_iff, Ne,
    normDet_eq_zero_iff_ker_ne_bot, not_not, ker_eq_bot]
  exact (D.lowerChainAtLevel_injective ϑ).comp D.targetForms.injective_subtype

/-- For `j : D.LiftIndex`, so `1 ≤ j ≤ m`, there is a constant `A ≠ 0` with the following property.
For every tame character `ϑ`, let `u = D.goodLift ϑ j` be the lift `singleLift` restricted to the
good forms on `W_j = D.spaceW j`. Then its volume `normDet ^ 2 = det(u* u)` is `(A c_Q) ^ targetDim`
times a determinant, where `targetDim` is the dimension of the target forms. That determinant is the
one of `rallisOnGood`, the series of Rallis' formula for the `j`-th lift for `ϑ`, acting as a
spherical Hecke operator on the target forms, the good forms on `Y₀ = D.spaceY 0`. Here `c_Q` is the
constant `New.DescentPair.twistFactor` of `D.descentPair ϑ j`, the pair of spaces and the data of
that lift. -/
lemma exists_normDet_goodLift_sq_eq (j : D.LiftIndex) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ ϑ : D.TameChar,
      ((D.goodLift ϑ j).normDet : ℂ) ^ 2 =
        (A * (D.descentPair ϑ j).twistFactor) ^ D.targetDim *
          (D.rallisOnGood (D.spaceY 0) ϑ j).det := by
  obtain ⟨A, hA, h_norm⟩ := D.exists_adjoint_singleLift_comp_eq j
  refine ⟨A, hA, fun ϑ ↦ ?_⟩
  -- The series has the same determinant on the target forms and on the good forms on `W_j`.
  rw [D.targetDim_eq_finrank_goodForms_spaceW j, D.det_rallisOnGood_eq (D.spaceY 0) (D.spaceW j)]
  refine normDet_sq_eq_pow_mul_det _ _ fun x y ↦ ?_
  calc inner ℂ (D.goodLift ϑ j x) (D.goodLift ϑ j y)
      = inner ℂ x.val (((D.singleLift ϑ j).adjoint ∘ₗ D.singleLift ϑ j) y.val) :=
        (adjoint_inner_right (D.singleLift ϑ j) x.val (D.singleLift ϑ j y.val)).symm
    _ = A * (D.descentPair ϑ j).twistFactor * inner ℂ x (D.rallisOnGood (D.spaceW j) ϑ j y) := by
        rw [h_norm, LinearMap.smul_apply, inner_smul_right]
        rfl

/-- The product, in the order `j = 1, …, m`, of the operators `rallisOnGood` on the target forms for
the twists `ϑ ^ j` and the indices `j`. The `j`-th one is the series of Rallis' formula for the
`j`-th lift at `ϑ ^ j`, which acts as a spherical Hecke operator. -/
def rallisProduct (ϑ : D.MFoldTwist) : End ℂ D.targetForms :=
  ((List.range D.m).map fun i : ℕ ↦ D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)).prod

/-- The squared norm of the weighted chain of lifts. The triangle of lifts is a triangular array of
spaces of forms, with theta lifts `triangleLift` from position `(i, n)` to position `(i, n + 1)`;
the flag `false` picks one of the two triangles, the one whose characters are twisted by powers of
`ϑ`. The chain of its first `m` lifts from `Y₀`, each times its weight `triangleGLCard`
(`Exchange.weightedChain`), is taken on the target forms. Its Gram form is `κ ϑ` times a ratio of
group orders, divided by the `m`-th power of the number of matrices modulo `D.twistModulus ϑ 1`
indexed by `D.Y 1 × D.RowIndex`, times the form of `New.Data.rallisProduct`. Here
`triangleGLCard false ϑ n` is the order of the general linear group in the `n`-th place of the
triangle over the residue ring of its modulus, and `D.twistModulus ϑ 1` is the product of the chosen
places and the places of the twist. The statement `HasAbsUpToNormPower κ f` says
`‖κ ϑ‖² = C (normQ ϑ)^k (f ϑ)²` with `C` and `k` independent of `ϑ`; here `f` is the product over
`1 ≤ i < j ≤ m` of `quotientRatio i j`, the ratios of Hecke values of the quotient of the `j`-th and
`i`-th lift characters at `ϑ ^ (j - i)`. -/
lemma exists_inner_weightedChain_eq :
    ∃ κ : D.MFoldTwist → ℂ,
      D.HasAbsUpToNormPower κ (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j) ∧
      ∀ (ϑ : D.MFoldTwist) (x y : D.targetForms),
        let u := Exchange.weightedChain (D.triangleGLCard false) (D.triangleLift false) ϑ 0 D.m
        inner ℂ (u x.val.val) (u y.val.val) =
          κ ϑ * (triangleGLCard false ϑ 0 * triangleGLCard false ϑ 1 ^ D.m /
            triangleGLCard false ϑ D.m) /
            Fintype.card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing) ^ D.m *
            inner ℂ x (D.rallisProduct ϑ y) := by
  -- By Rallis' formula the Gram form of the first lift in place `i` of the triangle, times
  -- `triangleGLCard false ϑ 0`, is a constant `C i` times the Gram form of the series
  -- `rallisFactor ϑ i` divided by `matrixCard ϑ`. The triangle multiplies these Gram forms.
  let matrixCard (ϑ : D.MFoldTwist) : ℂ := Fintype.card
    (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing)
  let rallisFactor (ϑ : D.MFoldTwist) (i : ℕ) : End ℂ D.targetForms :=
    D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)
  choose! C _ hC_sum using D.exists_hasSum_inner_triangleFirstLift false
  have h_first (i : ℕ) (hi : i < D.m) (ϑ : D.MFoldTwist) (x : D.principalForms (D.spaceY 0))
      (y : D.targetForms) :
      triangleGLCard false ϑ 0 *
          inner ℂ (D.triangleLift false ϑ i 0 (D.triangleNegEquiv false i x.val))
            (D.triangleLift false ϑ i 0 (D.triangleNegEquiv false i y.val.val)) =
        C i * inner ℂ x (((matrixCard ϑ)⁻¹ • rallisFactor ϑ i) y).val := by
    have h_series := D.hasSum_inner_rallisOperator (ϑ.pow (i + 1)) (i + 1) (D.spaceY 0) x y.val
    rw [(hC_sum i hi ϑ y.val x.val).unique
        ((h_series.div_const (matrixCard ϑ)).mul_left (C i)),
      div_eq_inv_mul, ← inner_smul_right]
    rfl
  obtain ⟨d, h_triangle, h_moduli⟩ := D.exists_isTriangle false
  obtain ⟨κ, hκ, h_inner⟩ := h_triangle.exists_inner_weightedChain_eq (h_moduli rfl)
    (fun ϑ i ↦ (matrixCard ϑ)⁻¹ • rallisFactor ϑ i) (fun i ↦ HasAbsUpToNormPower.const (C i))
      h_first D.m 0 (zero_add D.m)
  refine ⟨κ, hκ, fun ϑ x y ↦ ?_⟩
  have h_prod : ((List.range' 0 D.m).map fun i ↦ (matrixCard ϑ)⁻¹ • rallisFactor ϑ i).prod =
      (matrixCard ϑ)⁻¹ ^ D.m • D.rallisProduct ϑ := by
    simpa [rallisProduct, rallisFactor, Function.comp_def, ← List.range_eq_range'] using
      (List.smul_prod ((List.range D.m).map (rallisFactor ϑ)) (matrixCard ϑ)⁻¹).symm
  rw [div_eq_mul_inv _ (matrixCard ϑ ^ D.m), mul_assoc _ (matrixCard ϑ ^ D.m)⁻¹, ← inv_pow,
    ← inner_smul_right, ← LinearMap.smul_apply, ← h_prod]
  exact h_inner ϑ x.val y

/-- The Gram form of the chain. For an `m`-fold twist `ϑ` let `Θ = D.Θ ϑ` be the chain of lifts from
forms on `Y₀` to forms on `Y_m`, restricted to the target forms. There are numbers `c ϑ`, a real `C`
(possibly `0`) and an integer `k` such that for all `ϑ`
* `‖c ϑ‖ ^ 2 = C (Nm Q) ^ k (∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ) ^ 2` (`HasAbsUpToNormPower`),
* `⟪Θ x, Θ y⟫ = c ϑ * c_Q ^ m * ⟪x, R y⟫` for all target forms `x` and `y`.

Here `Q` is the set of places of `ϑ` and `Nm Q = ϑ.normQ` the product of their norms `q_w`. The
operator `R = D.rallisProduct ϑ` is the product over `1 ≤ j ≤ m` of the series of Rallis' formula
for the `j`-th lift at `ϑ ^ j`. The number `c_Q = (D.descentPair ϑ 1).twistFactor` is
`(Nm Q) ^ (r t) ∏_{w ∈ Q} ∏_{t < i ≤ t + r} (1 - q_w ^ (-i))`, and `quotientRatio i j ϑ` is the
product of the ratios of Hecke values of the quotient of the `j`-th and `i`-th lift characters at
`ϑ ^ (j - i)`. -/
theorem exists_inner_chain_eq :
    ∃ c : D.MFoldTwist → ℂ,
      D.HasAbsUpToNormPower c (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j) ∧
      ∀ (ϑ : D.MFoldTwist) (x y : D.targetForms), inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) =
        c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m * inner ℂ x (D.rallisProduct ϑ y) := by
  obtain ⟨κ, hκ, h_weighted⟩ := D.exists_inner_weightedChain_eq
  -- The index of the last level is `γ * N ^ l * gramFactor ^ m * N_m / (N_0 * N_1 ^ m)`, with `N`
  -- the norm of the modulus and `N_n` the orders `triangleGLCard`.
  obtain ⟨γ, l, h_index⟩ := D.exists_stdLevelIndex_lastLevel_eq
  simp only [Fintype.card_eq_nat_card] at h_index
  -- The constant is `κ * indexFactor`; as `indexFactor` is a fixed number times a power of the norm
  -- of the modulus, `HasAbsUpToNormPower indexFactor 1` holds.
  let indexConst : ℂ :=
    Fintype.card (WeylIndex (D.Y D.m) D.columnsY) * γ * (D.descentPair .one 1).chosenFactor ^ D.m
  let indexFactor (ϑ : D.MFoldTwist) : ℂ :=
    indexConst * Nat.card (D.twistModulus ϑ 0).ResidueRing ^ l
  have h_index_factor : D.HasAbsUpToNormPower indexFactor 1 :=
    .of_norm_sq_eq_mul_card_zpow 0 (‖indexConst‖ ^ 2) (l * 2) fun ϑ ↦ by
      simp [indexFactor, mul_pow, zpow_mul]
  refine ⟨κ * indexFactor, by simpa using hκ.mul h_index_factor, fun ϑ x y ↦ ?_⟩
  let matrixCard : ℂ := Fintype.card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing)
  -- On the target the inner product is the index times a dimension times the Petersson product.
  have h_chain : inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) =
      stdLevelIndex (lastLevel ϑ.toTameChar) * Fintype.card (WeylIndex (D.Y D.m) D.columnsY) *
        (κ ϑ * (triangleGLCard false ϑ 0 * triangleGLCard false ϑ 1 ^ D.m /
          triangleGLCard false ϑ D.m) / matrixCard ^ D.m * inner ℂ x (D.rallisProduct ϑ y)) := by
    rw [← h_weighted ϑ x y]
    exact D.inner_lowerChainAtLevel ϑ x.val y.val
  -- The chosen places and the ranks do not depend on `ϑ`.
  have h_factor : (D.descentPair ϑ 1).gramFactor / matrixCard =
      (D.descentPair .one 1).chosenFactor * (D.descentPair ϑ 1).twistFactor :=
    (D.descentPair ϑ 1).gramFactor_div_card
  -- The orders `triangleGLCard` cancel.
  rw [h_chain, h_index, (div_eq_iff (NeZero.out : matrixCard ≠ 0)).1 h_factor]
  simp [indexFactor, indexConst, matrixCard, mul_pow, field]

/-- Let `ij = (i, j)` be a pair with `1 ≤ i < j ≤ m` and `χ_j = D.untwistedLiftChar j` the character
of the `j`-th lift without twist. Then `quotientRatio i j`, the product of the ratios of Hecke
values of `χ_j / χ_i`, is a ramified ratio: for some fixed `1 ≤ n ≤ m` and some ramified pair (a
character ramified at the chosen places and an integer `z`, the ratios taken at `1, …, z`), its
value at a twist `ϑ` is the product of the ratios of Hecke values of that pair at `ϑ ^ n`. -/
lemma isRamifiedRatio_of_mem_sigma {ij : Σ _ : ℕ, ℕ}
    (hij : ij ∈ (Ioc 0 D.m).sigma fun i : ℕ ↦ Ioc i D.m) :
    D.IsRamifiedRatio (D.quotientRatio ij.1 ij.2) := by
  obtain ⟨h_lt, h_le⟩ : ij.1 < ij.2 ∧ ij.2 ≤ D.m := mem_Ioc.1 (mem_sigma.1 hij).2
  exact isRamifiedRatio_quotientRatio h_lt h_le

/-- There are at most `m²` pairs `1 ≤ i < j ≤ m`. -/
lemma card_sigma_Ioc_le (m : ℕ) : #((Ioc 0 m).sigma fun i : ℕ ↦ Ioc i m) ≤ m * m := by
  simpa using sum_le_card_nsmul (Ioc 0 m) (fun i ↦ #(Ioc i m)) m (by simp)

/-- At the trivial twist the product of the ratios `quotientRatio i j` over `1 ≤ i < j ≤ m` is
`1`. -/
lemma prod_quotientRatio_one :
    ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j 1 = 1 := by
  rw [prod_sigma']
  exact prod_eq_one fun x hx ↦ (D.isRamifiedRatio_of_mem_sigma hx).apply_one

/-- At every m-fold twist `ϑ : D.MFoldTwist`, the product of the ratios `D.quotientRatio i j ϑ` over
`1 ≤ i < j ≤ m` is nonnegative. -/
lemma prod_quotientRatio_nonneg (ϑ : D.MFoldTwist) :
    0 ≤ ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ := by
  rw [prod_sigma']
  exact prod_nonneg fun x hx ↦ (D.isRamifiedRatio_of_mem_sigma hx).nonneg ϑ

/-- Let `c` satisfy `HasAbsUpToNormPower c f`, that is `‖c ϑ‖² = C (normQ ϑ)^k (f ϑ)²` with `C` and
`k` independent of `ϑ`, where `f` is the product of the ratios of Hecke values `quotientRatio i j`
over `1 ≤ i < j ≤ m`, and let `c 1 ≠ 0`. Then `‖c ϑ / c 1‖` is `normQ ϑ ^ (e / 2)` times the product
of the `quotientRatio i j ϑ`, for an integer `e` independent of the twist `ϑ`. -/
lemma HasAbsUpToNormPower.exists_norm_div_eq_mul_prod_quotientRatio {D : Data P}
    {c : D.MFoldTwist → ℂ}
    (h_modulus : D.HasAbsUpToNormPower c (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j))
    (hc : c 1 ≠ 0) :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist, ‖c ϑ / c 1‖ =
      (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ := by
  simpa only [Finset.prod_apply] using h_modulus.exists_norm_div_eq
    (by simp [prod_quotientRatio_one]) (by simp [prod_quotientRatio_nonneg]) hc

/-- **Norm of the chain.** For an `m`-fold twist `ϑ` let `Θ = D.Θ ϑ` be the chain of lifts from
forms on `Y₀` to forms on `Y_m`, restricted to the target forms. There are a constant `C > 0`, an
integer `e` and numbers `c ϑ` such that for all `ϑ`
* `‖c ϑ‖ = C (Nm Q) ^ (e / 2) ∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ`, and
* `Θ* Θ = c ϑ * c_Q ^ m * R`.

Here `Q` is the set of places of `ϑ` and `Nm Q = ϑ.normQ` the product of their norms `q_w`. The
operator `R = D.rallisProduct ϑ` is the product over `1 ≤ j ≤ m` of the series of Rallis' formula
for the `j`-th lift at `ϑ ^ j`. The number `c_Q = (D.descentPair ϑ 1).twistFactor` is
`(Nm Q) ^ (r t) ∏_{w ∈ Q} ∏_{t < i ≤ t + r} (1 - q_w ^ (-i))`, and `quotientRatio i j ϑ` is the
product of the ratios of Hecke values of the quotient of the `j`-th and `i`-th lift characters at
`ϑ ^ (j - i)`. -/
theorem exists_adjoint_chain_comp_eq_smul_rallisProduct (D : Data P) :
    ∃ (C : ℝ) (e : ℤ) (c : D.MFoldTwist → ℂ),
      0 < C ∧
      (∀ ϑ : D.MFoldTwist, ‖c ϑ‖ = C * ((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ)) ∧
      ∀ ϑ : D.MFoldTwist, (D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ =
        (c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m) • D.rallisProduct ϑ := by
  -- The Gram form of the chain gives the operator identity. If `c 1 ≠ 0`, divide by `c 1` to get
  -- the modulus of `c`; if `c 1 = 0`, the target forms are zero and any factor serves.
  obtain ⟨c, h_modulus, h_gram⟩ := D.exists_inner_chain_eq
  let ratio (ϑ : D.MFoldTwist) : ℝ := ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ
  by_cases hc_one : c 1 = 0
  · have h_injective : Function.Injective (D.Θ 1) :=
      (D.lowerChainAtLevel_injective 1).comp D.targetForms.injective_subtype
    have h_forms_zero (y : D.targetForms) : y = 0 := by
      have h_inner : inner ℂ (D.Θ 1 y) (D.Θ 1 y) = 0 := by
        rw [h_gram, hc_one, zero_mul, zero_mul]
      have h_image : D.Θ 1 y = 0 := inner_self_eq_zero.1 h_inner
      exact (map_eq_zero_iff (D.Θ 1) h_injective).1 h_image
    have h_end (S : End ℂ D.targetForms) : S = 0 := LinearMap.ext fun y ↦ h_forms_zero (S y)
    have h_norm (ϑ : D.MFoldTwist) :
        ‖(ratio ϑ : ℂ)‖ = 1 * ((ϑ.normQ : ℝ) ^ ((0 : ℤ) / 2 : ℝ) * ratio ϑ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (D.prod_quotientRatio_nonneg ϑ), Int.cast_zero,
        zero_div, Real.rpow_zero, one_mul, one_mul]
    refine ⟨1, 0, fun ϑ ↦ ratio ϑ, one_pos, h_norm, fun ϑ ↦ ?_⟩
    rw [h_end ((D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ), h_end (D.rallisProduct ϑ), smul_zero]
  · obtain ⟨e, h_div⟩ : ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
        ‖c ϑ / c 1‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) * ratio ϑ :=
      h_modulus.exists_norm_div_eq_mul_prod_quotientRatio hc_one
    have h_pos : 0 < ‖c 1‖ := norm_pos_iff.2 hc_one
    have h_norm (ϑ : D.MFoldTwist) :
        ‖c ϑ‖ = ‖c 1‖ * ((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) * ratio ϑ) :=
      calc ‖c ϑ‖ = ‖c 1‖ * (‖c ϑ‖ / ‖c 1‖) := (mul_div_cancel₀ ‖c ϑ‖ h_pos.ne').symm
        _ = ‖c 1‖ * ((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) * ratio ϑ) := by rw [← norm_div, h_div]
    have h_inner (ϑ : D.MFoldTwist) (x y : D.targetForms) :
        inner ℂ x (((D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ) y) =
          inner ℂ x (((c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m) • D.rallisProduct ϑ) y) := by
      rw [comp_apply, adjoint_inner_right, h_gram, LinearMap.smul_apply, inner_smul_right]
    refine ⟨‖c 1‖, e, c, h_pos, h_norm, fun ϑ ↦ ?_⟩
    exact LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ h_inner ϑ x y

/-- There are a constant `C > 0` and an integer `e` such that for every `m`-fold twist `ϑ` `det (Θ*
Θ) = (C (Nm Q) ^ (e / 2) ∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ) ^ d ∏_{1 ≤ j ≤ m} λ_j`. Here
`Θ = D.Θ ϑ` is the chain of lifts from forms on `Y₀` to forms on `Y_m`, restricted to the target
forms (the good forms on `Y₀`, of dimension `d = D.targetDim`), and `det (Θ* Θ)` is
`D.chainDeterminant ϑ`. The number `λ_j = D.liftDeterminant ϑ j` is `det (u* u)` for the `j`-th
single lift `u` at `ϑ ^ j` on the good forms (`goodLift`), `Nm Q = ϑ.normQ` is the product of the
norms of the places of `ϑ`, and `quotientRatio i j ϑ` is the product of the ratios of Hecke values
of the quotient of the `j`-th and `i`-th lift characters at `ϑ ^ (j - i)`. -/
lemma exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant :
    ∃ (C : ℝ) (e : ℤ), 0 < C ∧ ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant ϑ =
        ((C * ((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ) : ℝ) : ℂ) ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j := by
  -- Take determinants in the norms of the chain and of the single lifts. The determinants of the
  -- series and the factor `c_Q` cancel.
  obtain ⟨C, e, c, hC, hc, h_chain⟩ := D.exists_adjoint_chain_comp_eq_smul_rallisProduct
  choose A hA h_lift using fun i : Fin D.m ↦ D.exists_normDet_goodLift_sq_eq ⟨i + 1, by simp⟩
  have hA_prod : ∏ i, A i ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ hA i
  refine ⟨C * ‖∏ i, A i‖⁻¹, e, by positivity, fun ϑ ↦ ?_⟩
  let cQ : ℂ := (D.descentPair ϑ 1).twistFactor
  let rallisDet (i : ℕ) : ℂ := (D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)).det
  -- The powers of `ϑ` have the same modulus `Q`, hence the same `c_Q`.
  have h_liftDet (i : Fin D.m) :
      D.liftDeterminant ϑ (i + 1) = (A i * cQ) ^ D.targetDim * rallisDet i :=
    h_lift i (ϑ.pow (i + 1))
  have h_det : (D.rallisProduct ϑ).det = ∏ i : Fin D.m, rallisDet i := by
    simp [rallisProduct, rallisDet, map_list_prod, Function.comp_def, prod_range,
      ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  have h_prod : ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j = ∏ i : Fin D.m,
    D.liftDeterminant ϑ (i + 1) := by
    rw [← prod_range fun i ↦ D.liftDeterminant ϑ (i + 1), range_eq_Ico, prod_Ico_add',
      zero_add, Ico_add_one_right_eq_Icc]
  have h_eq : D.chainDeterminant ϑ =
      (c ϑ * (∏ i, A i)⁻¹) ^ D.targetDim * ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j := by
    calc D.chainDeterminant ϑ = ((D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ).det := by
          simpa [chainDeterminant] using (D.Θ ϑ).normDet_sq
      _ = (c ϑ * cQ ^ D.m) ^ D.targetDim * ∏ i : Fin D.m, rallisDet i := by
        rw [h_chain, det_smul, h_det]
      _ = (c ϑ * (∏ i, A i)⁻¹) ^ D.targetDim * ∏ i, ((A i * cQ) ^ D.targetDim * rallisDet i) := by
        simp_rw [prod_mul_distrib, prod_pow, prod_mul_distrib, Fin.prod_const]
        rw [← mul_assoc, ← mul_pow]
        field_simp
      _ = _ := by simp_rw [h_prod, h_liftDet]
  -- The determinants are squares of real numbers, so they equal their norms.
  rw [mul_right_comm, ← hc]
  simpa [chainDeterminant, liftDeterminant] using congrArg (fun z : ℂ ↦ (‖z‖ : ℂ)) h_eq

/-- There is an integer `e` such that, for every twist `ϑ` whose first `m` powers are twists, the
ratio `chainDeterminant ϑ / chainDeterminant 1` is `(normQ ϑ ^ (e / 2) * ∏_{1 ≤ i < j ≤ m}
quotientRatio i j ϑ) ^ targetDim` times the product over `1 ≤ j ≤ m` of the ratios
`liftDeterminant ϑ j / liftDeterminant 1 j`. -/
theorem exists_div_chainDeterminant_one_eq :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant ϑ / D.chainDeterminant 1 =
        (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ) ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j / D.liftDeterminant 1 j := by
  obtain ⟨C, e, hC, h_volume⟩ := D.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant
  refine ⟨e, fun ϑ ↦ ?_⟩
  -- Divide by the identity for `ϑ = 1`, where the norm of the level and the ratios are `1`.
  have h_one : D.chainDeterminant 1 = C ^ D.targetDim * ∏ j ∈ Icc 1 D.m, D.liftDeterminant 1 j := by
    simp [h_volume, D.prod_quotientRatio_one, toAutChar_one_and_toTwist_one_and_Q_one]
  rw [h_volume ϑ, h_one, prod_div_distrib, Complex.ofReal_mul, mul_pow, mul_assoc,
    mul_div_mul_left _ _ (by simp [hC.ne']), mul_div_assoc]

open scoped ComplexOrder in
/-- **Factorization of the determinant.** For the data `D`, let `ϑ` be an `m`-fold twist
(`MFoldTwist`): a twist whose tame part has `ψ_wⁿ` nontrivial for all `w` in `Q` and `1 ≤ n ≤ m`.
Let `Θ = D.Θ ϑ` be the chain of lifts restricted to the target forms, and `u = goodLift` the lift at
`1 ≤ j ≤ m` for `ϑ ^ j`, restricted to the good forms on W_j. Then the volumes
`chainDeterminant ϑ` = det(Θ* Θ) and `liftDeterminant ϑ j` = det(u* u), with * the adjoint, are
positive. The ratio `chainDeterminant ϑ / chainDeterminant 1` is `(normQ ϑ ^ (e / 2) * ∏_{i < j}
quotientRatio i j ϑ) ^ targetDim` times the product of the ratios
`liftDeterminant ϑ j / liftDeterminant 1 j`, with an integer `e` independent of `ϑ`. -/
theorem exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      0 < D.chainDeterminant ϑ ∧
      (∀ j : D.LiftIndex, 0 < D.liftDeterminant ϑ j) ∧
      D.chainDeterminant ϑ / D.chainDeterminant 1 =
        (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ) ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j / D.liftDeterminant 1 j := by
  obtain ⟨e, h_factor⟩ := D.exists_div_chainDeterminant_one_eq
  exact ⟨e, fun ϑ ↦ ⟨D.chainDeterminant_pos ϑ, D.liftDeterminant_pos ϑ, h_factor ϑ⟩⟩

/-- Let `θ` be a family of twists indexed by the isomorphisms `ι : ℂ ≃ ℚ̄_l` for primes `l`, with
small ratios: `normQ (θ ι)`, the product of the norms of the places of the twist, is prime to `l`,
and for every ramified pair the inverse ratios of L-values at the powers `(θ ι) ^ (±j)`,
`1 ≤ j ≤ m`, have height at most `D.x₁`, the second cut-off of the data. Then the inverses of `normQ
^ (e / 2) * ∏_{1 ≤ i < j ≤ m} quotientRatio i j` at the `θ ι` form a family of height at most
`m² * D.t * D.x₁`. -/
lemma HasSmallRatios.heightLe_inv_rpow_mul_prod_quotientRatio {D : Data P}
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ) (e : ℤ) :
    HeightLe (D.m * D.m * (D.t * D.x₁)) fun ι : PrimePadicIso ↦
      ((((θ ι).normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j (θ ι) : ℝ) : ℂ)⁻¹ := by
  have h_height := hθ.heightLe_inv_rpow_mul_prod e
    (s := (Ioc 0 D.m).sigma fun i : ℕ ↦ Ioc i D.m) fun x hx ↦ D.isRamifiedRatio_of_mem_sigma hx
  simp only [prod_sigma']
  -- There are at most `m²` pairs, and a height bound may be increased.
  refine h_height.mono ?_ fun ι ↦ le_rfl
  grw [card_sigma_Ioc_le, Nat.cast_mul]

open scoped Classical in
/-- Let `f` be a representation of the group algebra of `D.chosenGL`, the product of the finite
general linear groups at the chosen places, on a complex inner product space `U`. Let `c` be a good
tuple family: one of the finitely many admissible labellings of the chosen places by polynomials
over their residue fields. Then the range of the idempotent `tupleIdem D.RowIndex c` under `f` lies
in the range of `New.Data.e₀`, the sum of these idempotents over all good tuple families. -/
lemma range_tupleIdem_le {f : MonoidAlgebra ℂ D.chosenGL →ₐ[ℂ] End ℂ U}
    {c : (x : Σ i : Fin 2, D.ChosenPlace i) → Polynomial (ResField (D.chosenPlace x))}
    (hc : c ∈ D.goodTupleFamilies) :
    (f (tupleIdem D.RowIndex c)).range ≤ (f D.e₀).range := by
  -- the idempotent of `c` is its product with the central idempotent `e₀`
  have h_mul : D.e₀ * tupleIdem D.RowIndex c = tupleIdem D.RowIndex c := by
    rw [← (D.isCentralProj_e₀.2 : IsClassFunction D.e₀.coeff).commute]
    exact tupleIdem_orthogonal.mul_sum_of_mem hc
  rw [← h_mul, map_mul]
  exact range_comp_le_range _ _

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- The theta lift `D.singleLift ϑ j`, for a tame character `ϑ` and `1 ≤ j ≤ m`, commutes with the
group algebra of `D.chosenGL`, the product of the groups `GL_r` over the residue fields of the
chosen places. An element `x` acts through `principalRep` on `principalForms`, the forms on the
hermitian space `W_j = D.spaceW j` fixed by the principal level at the chosen places. It acts by
`groupAlgAction` on the forms on the larger space of `D.descentPair ϑ j`, the datum of the lift. -/
lemma singleLift_asAlgebraHom {ϑ : D.TameChar} {j : D.LiftIndex} {x : MonoidAlgebra ℂ D.chosenGL}
    (y : D.principalForms (D.spaceW j)) :
    D.singleLift ϑ j ((D.principalRep (D.spaceW j)).asAlgebraHom x y) =
      (D.descentPair ϑ j).groupAlgAction x (D.singleLift ϑ j y) := by
  -- Both sides are sums over the group, and `singleLift` commutes with each group element.
  have h_sum : (D.descentPair ϑ j).groupAlgAction x (D.singleLift ϑ j y) =
      ∑ g : D.chosenGL, x.coeff g • (D.descentPair ϑ j).formAction g (D.singleLift ϑ j y) :=
    -- A term, as `rw` does not see that `D.chosenGL` is the group acting on the forms.
    (LinearMap.congr_fun (asAlgebraHom_eq_sum (D.descentPair ϑ j).formAction) _).trans
      (LinearMap.sum_apply ..)
  rw [h_sum, asAlgebraHom_eq_sum]
  simp [singleLift_principalRep]

open scoped Classical in
/-- Let `ϑ` be a tame character and `1 ≤ j ≤ m`. The range of `D.goodLift ϑ j`, the lift
`singleLift` restricted to the good forms on `W_j = D.spaceW j`, is spanned by the lifts of good
eigenforms whose lifts lie in the range of the idempotent of a good tuple family. A good tuple
family `c` is one of the finitely many admissible labellings of the chosen places by polynomials
over their residue fields. `tupleIdem D.RowIndex c` is the tensor product of the idempotents
labelled by these polynomials in the group algebra of the finite groups at the chosen places, which
acts on forms by `groupAlgAction`. A good form is a form of principal level at the chosen places
that lies in the image of `e₀`, the sum of these idempotents over all good tuple families.
Precisely, let a subspace `N` of the forms `FormV` on the larger space of the pair
`D.descentPair ϑ j` contain the lift `singleLift ϑ j y` for every good form `y` in `eigenPart p`
whose lift lies in the range of some `tupleIdem D.RowIndex c`. Here `eigenPart p` is the joint
eigenspace of the Hecke operators for a system `p`. Then `N` contains the range of
`goodLift ϑ j`. -/
lemma range_goodLift_le {ϑ : D.TameChar} {j : D.LiftIndex}
    {N : Submodule ℂ (D.descentPair ϑ j).FormV}
    (h_eigen : ∀ p : FinPlace D.E × ℕ → ℂ,
      ∀ y ∈ D.goodForms (D.spaceW j) ⊓ D.eigenPart (D.spaceW j) p, ∀ c ∈ D.goodTupleFamilies,
      D.singleLift ϑ j y ∈ (DescentPair.groupAlgAction (D.descentPair ϑ j)
        (tupleIdem D.RowIndex c)).range →
      D.singleLift ϑ j y ∈ N) :
    (D.goodLift ϑ j).range ≤ N := by
  -- Good forms are the values of `e₀`, and Hecke eigenforms span; so it suffices to lift `e₀ y`
  -- with `y` an eigenform. Split `e₀` into the idempotents of the good tuples `c`: each piece of
  -- `y` is a good eigenform, and its lift lies in the range of the same idempotent
  -- (`singleLift_asAlgebraHom`).
  suffices h_top_le : ⊤ ≤ N.comap
      (D.singleLift ϑ j ∘ₗ (D.principalRep (D.spaceW j)).asAlgebraHom D.e₀) by
    rintro _ ⟨⟨_, y, rfl⟩, rfl⟩
    exact h_top_le (Submodule.mem_top (x := y))
  rw [← D.iSup_eigenPart_eq_top]
  refine iSup_le fun p y hy ↦ ?_
  change D.singleLift ϑ j ((D.principalRep (D.spaceW j)).asAlgebraHom D.e₀ y) ∈ N
  simp only [e₀, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine sum_mem fun c hc ↦ ?_
  -- The piece of `y` at `c` is a good eigenform.
  refine h_eigen p _ ⟨D.range_tupleIdem_le hc ⟨y, rfl⟩, principalRep_mem_eigenPart _ _ hy _⟩ c hc ?_
  exact ⟨D.singleLift ϑ j y, (D.singleLift_asAlgebraHom y).symm⟩

end

end New.Data

end

end GrhPort6

-- New.OneLift.HeckeValues.CentralAction
section GrhPort7

/-!
# Central action on lifts from U(1) and a rank-one denominator bound

For a lift from the definite `U(1)` to the definite `U(n)` (data `New.LValueData`, kernel
`New.LValueData.kernelForm`, lift `New.LValueData.trivialLift` of the trivial character), the finite
adelic `U(1)` acts on forms on `U(n)` through the centre. This file defines this action,
`New.LValueData.centralRep`, and its twist `New.LValueData.normalizedCentralOp`, which fixes the
lift. The central translations commute with Hecke polynomials at split places off the level. The
file uses this action to bound the denominator of the product of the projections of two test forms
to the line of the lift, given a bound `New.Selmer.DenominatorLe` on that line.

## Main definitions and results

* `New.Selmer.DenominatorLe.norm_inner_starProjection_le`: a bound `New.Selmer.DenominatorLe` on the
  line of the lift bounds the denominator of the product of the projections of two test forms to
  that line, at the cost of the class number of `U(1)` at the chosen level.
* `New.LValueData.normalizedCentralOp_trivialLift`: the twisted central translations fix the lift
  of the constant function.

## Relation to the literature

See `New.OneLift.HeckeValues.TwistedValueHeights` for related work.
-/

noncomputable section

namespace New

open Matrix Submodule Real Seesaw LValueData

variable {P : Parameters} {D : Data P} {n : Type} [Fintype n] [DecidableEq n]
variable (Y : LValueData D.E n)

/-- The finite points of `U(1)` act on the forms on `U(n)` for the lift data `Y` through translation
by scalar matrices. -/
def LValueData.centralRep : Representation ℂ (Gf D.E Unit) Y.descentPair.FormV :=
  algFormCentralRep.comp (U.det (by simp))

/-- Translation by the scalar `z`, multiplied by the value at `det z` of `Y.descentPair.charV`, the
character by which the kernel of the lift twists the action of `U(1)`. -/
def LValueData.normalizedCentralOp (z : Gf D.E Unit) : Module.End ℂ Y.descentPair.FormV :=
  (Y.descentPair.charV.val (detFin 1 z) : ℂ) • Y.centralRep z

/-- Under `Y.centralRep`, an element `z` of `Gf D.E Unit` acts on the underlying algebraic forms by
right translation (`algFormRep`) by the scalar matrix `scalarFin n` of `det z`. -/
lemma LValueData.coe_centralRep_apply (z : Gf D.E Unit) (y : Y.descentPair.FormV) :
    (Y.centralRep z y).val =
      algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n (U.det (by simp) z))
        y.val :=
  rfl

/-- Translation by a scalar preserves the inner product of forms on `U(n)`. -/
lemma LValueData.inner_centralRep_centralRep (z : Gf D.E Unit) (x y : Y.descentPair.FormV) :
    inner ℂ (Y.centralRep z x) (Y.centralRep z y) = inner ℂ x y := by
  change (Y.centralRep z x).innerAt 1 (Y.centralRep z y) = x.innerAt 1 y
  -- The product is a multiple of the translation-invariant pairing `smoothPairing`.
  unfold LevelPlaces.LevelForm.innerAt
  exact congrArg (_ * ·) (smoothPairing_formTranslation _ _ x.toSmoothForm y.toSmoothForm)

/-- For data `Y` of a lift from `U(1)` to `U(n)` and `z` in `U(1)(𝔸_f)`, the adjoint of the
normalized translation `T z = Y.normalizedCentralOp z` is `T z⁻¹`: `⟪x, T z y⟫ = ⟪T z⁻¹ x, y⟫`. -/
lemma LValueData.inner_normalizedCentralOp (z : Gf D.E Unit) (x y : Y.descentPair.FormV) :
    inner ℂ x (Y.normalizedCentralOp z y) = inner ℂ (Y.normalizedCentralOp z⁻¹ x) y := by
  have h_adj : inner ℂ x (Y.centralRep z y) = inner ℂ (Y.centralRep z⁻¹ x) y := by
    rw [← Y.inner_centralRep_centralRep z (Y.centralRep z⁻¹ x), Representation.self_inv_apply]
  have h_conj :
      starRingEnd ℂ (Y.descentPair.charV.val (detFin 1 z⁻¹)) = Y.descentPair.charV.val
        (detFin 1 z) := by
    simp [← Circle.coe_inv_eq_conj, ← MonoidHom.inr_apply]
  simp only [normalizedCentralOp, LinearMap.smul_apply, inner_smul_left, inner_smul_right, h_adj,
    h_conj]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- For lift data `Y` and `z`, `g` in `Gf D.E Unit` (the finite adelic `U(1)`), the normalized
translation `normalizedCentralOp` at `z⁻¹` carries the theta kernel at `g`, as a form on `U(n)`
(`kernelForm`), to the kernel at `g * z`. -/
lemma LValueData.normalizedCentralOp_kernelForm (z g : Gf D.E Unit) :
    Y.normalizedCentralOp z⁻¹ (Y.kernelForm g) = Y.kernelForm (g * z) := by
  -- `z⁻¹` is the scalar `ν = det z⁻¹`, and the pair of scalars `(ν, ν)` acts in the Weil
  -- representation on `blockDatum` by a number. So translating the kernel by `ν` on `U(n)` amounts
  -- to translating it by `z` on `U(1)`, up to the scalar in `Y.normalizedCentralOp`.
  let ν : unitary (𝔸f D.E) := U.det (by simp) z⁻¹
  have hν : scalarFin Unit ν = z⁻¹ := by ext; simp [ν, Gf.atPlace, scalarFin, U.det]
  let χ : ℂ := Y.descentPair.charV.val (detFin 1 z⁻¹)
  have h_datum :
      pairWeilFinite (stdSpace D.E Unit) (stdSpace D.E n) Y.descentPair.charW Y.descentPair.charV
        (z⁻¹, scalarFin n ν) Y.descentPair.blockDatum = χ⁻¹ • Y.descentPair.blockDatum := by
    simp [← hν, pairWeilFinite_scalarFin, χ, Prod.mk_one_one]
  refine Subtype.ext ?_
  ext k : 2
  change χ • Y.kernelValue 1 Y.descentPair.blockDatum g (k * scalarFin n ν) =
    Y.kernelValue 1 Y.descentPair.blockDatum (g * z) k
  simpa [χ, kernelValue, ← mul_apply_eq_comp, ← map_mul, eq_inv_smul_iff₀, smul_mulVec] using
    congrArg (fun f ↦ Y.kernelValue 1 f.val (g * z) k) h_datum

/-- The normalized central translations fix the lift of the constant function. -/
lemma LValueData.normalizedCentralOp_trivialLift (z : Gf D.E Unit) :
    Y.normalizedCentralOp z Y.trivialLift = Y.trivialLift :=
  calc Y.normalizedCentralOp z Y.trivialLift
      = stdClassSum Y.chosenLevel fun g ↦ Y.normalizedCentralOp z (Y.kernelForm g) :=
        map_classSum _ _
    _ = stdClassSum Y.chosenLevel fun g ↦ Y.kernelForm (g * z⁻¹) := by
        simp [← normalizedCentralOp_kernelForm]
    _ = Y.trivialLift := (Y.trivialLift_eq_stdClassSum_translate z⁻¹).symm

/-- On algebraic forms of the weight of `Y`, translation by a scalar matrix commutes with every
translation. -/
lemma LValueData.commute_algFormRep_scalarFin (ν : unitary (𝔸f D.E)) (g : Gf D.E n) :
    Commute (algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n ν))
      (algFormRep Y.descentPair.columnCount Y.descentPair.detExp g) :=
  (commute_scalarFin g).map _

/-- On an algebraic form `φ` of the weight of `Y`, translation (`algFormRep`) by the scalar matrix
`scalarFin n ν` commutes with translation by `g`: applying the two in either order gives the same
form. -/
lemma LValueData.algFormRep_scalarFin_apply_comm (ν : unitary (𝔸f D.E)) (g : Gf D.E n)
    (φ : AlgForm (E := D.E) n Y.descentPair.columnCount Y.descentPair.detExp) :
    algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n ν)
        (algFormRep Y.descentPair.columnCount Y.descentPair.detExp g φ) =
      algFormRep Y.descentPair.columnCount Y.descentPair.detExp g
        (algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n ν) φ) := by
  rw [← Module.End.mul_apply, (Y.commute_algFormRep_scalarFin ν g).eq, Module.End.mul_apply]

/-- Central translations preserve the image of an element `e` of the group algebra of the residue
units at the chosen places. -/
lemma LValueData.centralRep_mem_range_groupAlgAction (z : Gf D.E Unit)
    {e : MonoidAlgebra ℂ (Y.descentPair.ChosenGL Unit)} {y : Y.descentPair.FormV}
    (hy : y ∈ (Y.descentPair.groupAlgAction e).range) :
    Y.centralRep z y ∈ (Y.descentPair.groupAlgAction e).range := by
  refine DescentPair.range_groupAlgAction_mem_invtSubmodule _
    (fun g ↦ LinearMap.ext fun x ↦ Subtype.ext ?_) hy
  -- The action `Y.descentPair.formAction g` is a right translation times a number.
  rw [Module.End.mul_apply, Module.End.mul_apply, coe_centralRep_apply, DescentPair.coe_formAction,
    DescentPair.coe_formAction, coe_centralRep_apply, map_smul,
    algFormRep_scalarFin_apply_comm]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `D.E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)`. Translation `Y.centralRep z` by a
scalar `z ∈ U(1)(𝔸_f)` commutes with the operator
`heckePolyOnForms = ∑ i, (-X) ^ i q ^ (i (i - 1) / 2) T_{w,i}`, for any number `X` and any split
place `w` of norm `q` such that `w` and its conjugate are off the level. -/
lemma LValueData.centralRep_heckePolyOnForms (z : Gf D.E Unit) {w : FinPlace D.E}
    (hw : star w ≠ w) (hS : w ∉ Y.descentPair.places.conjClosure) (X : ℂ)
      (y : Y.descentPair.FormV) :
    Y.centralRep z (Y.descentPair.heckePolyOnForms hw hS X y) =
      Y.descentPair.heckePolyOnForms hw hS X (Y.centralRep z y) := by
  -- `Y.centralRep z` is translation by a scalar matrix, which commutes with every translation.
  have h_coe (x : Y.descentPair.FormV) : (Y.descentPair.heckePolyOnForms hw hS X x).val =
      heckePolyOp (algFormRep Y.descentPair.columnCount Y.descentPair.detExp) hw X x.val := rfl
  refine Subtype.ext ?_
  rw [coe_centralRep_apply, h_coe, h_coe, coe_centralRep_apply]
  refine map_heckePolyOp (σ := RingHom.id ℂ) _ X fun g _ ↦ ?_
  exact Y.algFormRep_scalarFin_apply_comm _ g y.val

/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `D.E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)`, and `T z = Y.normalizedCentralOp z`
the translation by the scalar `z ∈ U(1)(𝔸_f) = Gf D.E Unit` times the value of the character
`Y.descentPair.charV` at `z`. Let `j : ℂ → ℂ_ℓ` be an embedding for a prime `ℓ`. If `z` is integral
at the places above `ℓ`, then `T z⁻¹` preserves the forms whose values are all integral at `j`
(`integralForms j`). -/
lemma LValueData.normalizedCentralOp_inv_mem_integralForms {ℓ : ℕ} [Fact ℓ.Prime] (j : PadicPlace ℓ)
    {z : Gf D.E Unit} (hz : z ∈ integralAbove Unit ℓ) {Ξ : Y.descentPair.FormV}
    (hΞ : Ξ ∈ LevelPlaces.LevelForm.integralForms j) :
    Y.normalizedCentralOp z⁻¹ Ξ ∈ LevelPlaces.LevelForm.integralForms j := by
  intro g
  let k : Gf D.E n := scalarFin n (U.det (by simp) z⁻¹)
  have hk : k ∈ integralAbove n ℓ := by
    -- The entries of `k` and `k⁻¹` are `0` or the entry of `z⁻¹`, resp. `z`.
    simp only [mem_localLevel, mem_intGL, ← map_inv, k] at hz ⊢
    simp_all [scalarFin, U.det, diagonal, apply_ite, Gf.atPlace, -map_inv]
  have h_norm : ‖ιₚ (Y.descentPair.charV.1 (detFin 1 z⁻¹) : ℂ)‖ = 1 :=
    Y.charV_hasWeight.norm_apply_detFin_eq_one (hg := inv_mem hz)
  have h_value : Y.normalizedCentralOp z⁻¹ Ξ g = (Y.descentPair.charV.1 (detFin 1 z⁻¹) : ℂ) • Ξ
    (g * k) := rfl
  calc weylGauge Y.descentPair.columnCount Y.descentPair.detExp g (Y.normalizedCentralOp z⁻¹ Ξ g)
      = weylGauge Y.descentPair.columnCount Y.descentPair.detExp g (Ξ (g * k)) := by
        rw [h_value, weylGauge_smul, h_norm, one_mul]
    _ = weylGauge Y.descentPair.columnCount Y.descentPair.detExp (g * k) (Ξ (g * k)) :=
        (weylGauge_mul_of_mem_integralAbove (hk := hk) ..).symm
    _ ≤ 1 := hΞ (g * k)

/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `D.E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)`, lift `Y.trivialLift`, and
`T z = Y.normalizedCentralOp z` the translation by the scalar `z ∈ U(1)(𝔸_f) = Gf D.E Unit` times
the value of the character `Y.descentPair.charV` at `z`. Let all stabilisers `classAut` of `U(1)` at
the chosen level be trivial, and let `s c` represent the class `c` modulo the rational points `Γf`
and that level. If `y` is orthogonal to `Y.trivialLift`, then the descent
`Y.descentPair.normalizedDescent` from `U(n)` to `U(1)`, the adjoint of the lift, kills
`∑ c, T (s c) y`. -/
lemma LValueData.sum_normalizedCentralOp_mem_ker_normalizedDescent
    (h_aut : ∀ g : Gf D.E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    {s : StdClasses Y.chosenLevel → Gf D.E Unit}
    (hs : ∀ c : StdClasses Y.chosenLevel,
      DoubleCoset.mk (stdSpace D.E Unit).Γf Y.chosenLevel (s c) = c)
    {y : Y.descentPair.FormV} (hy : y ∈ (ℂ ∙ Y.trivialLift)ᗮ) :
    ∑ c : StdClasses Y.chosenLevel, Y.normalizedCentralOp (s c) y ∈
      Y.descentPair.normalizedDescent.ker := by
  -- At `(x, g)` the descent is the inner product with `Y.kernelForm g`, and the translates of this
  -- kernel add up to `Y.trivialLift`.
  funext ⟨x, g⟩
  have h_rep (c : StdClasses Y.chosenLevel) : Y.kernelForm c.out = Y.kernelForm (s c) := by
    simpa [hs] using Y.kernelForm_invariant.elim apply_doubleCoset_out (s c)
  have h_lift : Y.trivialLift = ∑ c : StdClasses Y.chosenLevel, Y.kernelForm (s c) := by
    rw [trivialLift, stdClassSum, classSum, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [h_aut, h_rep]
    simp
  have h_translate :
      ∑ c : StdClasses Y.chosenLevel, Y.normalizedCentralOp (s c)⁻¹ (Y.kernelForm g) =
        Y.trivialLift := by
    rw [← Y.normalizedCentralOp_trivialLift g⁻¹, h_lift, map_sum]
    simp only [normalizedCentralOp_kernelForm, mul_comm' g]
  calc Y.descentPair.normalizedDescent (∑ c, Y.normalizedCentralOp (s c) y) (x, g)
      = inner ℂ (∑ c, Y.normalizedCentralOp (s c)⁻¹ (Y.kernelForm g)) y := by
        simp only [normalizedDescent_eq_inner_kernelForm, inner_sum, sum_inner,
          inner_normalizedCentralOp]
    _ = 0 := by
        rw [h_translate]
        exact mem_orthogonal_singleton_iff_inner_right.1 hy

/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `D.E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)`, lift `Y.trivialLift`, and
`T z = Y.normalizedCentralOp z` the translation by the scalar `z ∈ U(1)(𝔸_f) = Gf D.E Unit` times
the value of the character `Y.descentPair.charV` at `z`. Let all stabilisers of `U(1)` at the chosen
level be trivial and let `s c` represent the class `c`. Let `e` be an element of the group algebra
of the residue units at the chosen places. For a subspace `Z` the false lifts at a split place `w`
off the level are the forms in `Z` and in the image of `e` that the Hecke polynomial
`heckePolyOnForms` of `w`, evaluated at `liftHeckeRoot w`, kills. Let `Ξ` be orthogonal to them at
all such `w` for `Z` the kernel of the descent `normalizedDescent` to `U(1)`. Then
`∑ c, T (s c)⁻¹ Ξ` is orthogonal to them for `Z` the orthogonal complement of the line
`ℂ ∙ Y.trivialLift`. -/
lemma LValueData.isOrthogonalToFalseLifts_sum_normalizedCentralOp_inv
    (h_aut : ∀ g : Gf D.E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    {s : StdClasses Y.chosenLevel → Gf D.E Unit}
    (hs : ∀ c : StdClasses Y.chosenLevel,
      DoubleCoset.mk (stdSpace D.E Unit).Γf Y.chosenLevel (s c) = c)
    {e : MonoidAlgebra ℂ (Y.descentPair.ChosenGL Unit)} {Ξ : Y.descentPair.FormV}
    (hΞ : Y.descentPair.IsOrthogonalToFalseLifts e Y.descentPair.normalizedDescent.ker Ξ) :
    Y.descentPair.IsOrthogonalToFalseLifts e (ℂ ∙ Y.trivialLift)ᗮ
      (∑ c : StdClasses Y.chosenLevel, Y.normalizedCentralOp (s c)⁻¹ Ξ) := by
  rintro w hw hS y ⟨⟨hy_range, hy_hecke⟩, hy_orth⟩
  -- The scalars preserve the image of `e` and the kernel of the Hecke polynomial.
  have h_mem (z : Gf D.E Unit) :
      Y.normalizedCentralOp z y ∈ (Y.descentPair.groupAlgAction e).range ⊓
        (Y.descentPair.heckePolyOnForms hw hS (Y.descentPair.liftHeckeRoot w)).ker := by
    refine smul_mem _ _ ⟨Y.centralRep_mem_range_groupAlgAction z hy_range, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← centralRep_heckePolyOnForms,
      LinearMap.mem_ker.1 hy_hecke, map_zero]
  -- So the sum of the translates of `y` lies in the space to which `Ξ` is orthogonal.
  have h_zero : inner ℂ (∑ c, Y.normalizedCentralOp (s c) y) Ξ = 0 :=
    hΞ w hw hS _ ⟨sum_mem fun c _ ↦ h_mem (s c),
      Y.sum_normalizedCentralOp_mem_ker_normalizedDescent h_aut hs hy_orth⟩
  simpa [inner_sum, inner_normalizedCentralOp, ← sum_inner] using h_zero

open scoped Classical in
/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `D.E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)` and lift `φ = Y.trivialLift`, let `ℓ`
be a prime and `ι : ℂ ≃ ℚ̄_ℓ`. Let the projection to the line `ℂ φ` have denominator at most `exp β`
at `ι` (`DenominatorLe`): an operator on the line, of determinant at least `exp (-β)` in norm, makes
integral the projection of every integral form that is orthogonal to the false lifts. Let all
stabilisers of `U(1)` at the chosen level be trivial. Let `Ξ`, `Ξ'` be integral above `ℓ` and
orthogonal to the false lifts in the kernel of the descent (`IsTestForm`). Then the class number of
`U(1)` at that level times the inner product of `Ξ` with the projection of `Ξ'` to the line has norm
at most `exp β` under `ι`. -/
lemma Selmer.DenominatorLe.norm_card_mul_inner_starProjection_le {ℓ : ℕ} [Fact ℓ.Prime]
    {ι : ℂ ≃+* PadicAlgCl ℓ} {β : ℝ}
    (h_denom : DenominatorLe ι Y.descentPair
      (tupleIdem Unit fun _ : Y.descentPair.ChosenIndex ↦ Polynomial.X - 1) (ℂ ∙ Y.trivialLift) β)
    (h_aut : ∀ g : Gf D.E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    {Ξ Ξ' : Y.descentPair.FormV} (hΞ : Y.descentPair.IsTestForm ℓ Ξ)
      (hΞ' : Y.descentPair.IsTestForm ℓ Ξ') :
    ‖ι (Nat.card (StdClasses Y.chosenLevel) *
      inner ℂ Ξ ((ℂ ∙ Y.trivialLift).starProjection Ξ'))‖ ≤ exp β := by
  -- Apply the bound on the line to `Ξ` and to the sum `Ξ''` of the twisted translates of `Ξ'` by
  -- the inverses of scalars `s c`, one for each class of `U(1)`. The twisted translations fix
  -- `Y.trivialLift`, so its pairing with `Ξ''` is the class number times its pairing with `Ξ'`.
  by_cases h_zero : Y.trivialLift = 0
  · simp [h_zero, exp_nonneg]
  obtain ⟨s, hs_mk, hs_int⟩ : ∃ s : StdClasses Y.chosenLevel → Gf D.E Unit,
      (∀ c, DoubleCoset.mk (stdSpace D.E Unit).Γf Y.chosenLevel (s c) = c) ∧
        ∀ c, s c ∈ integralAbove Unit ℓ :=
    exists_reps_integralAbove (K := Y.chosenLevel) ℓ
  obtain ⟨hΞ_int, -⟩ := hΞ
  obtain ⟨hΞ'_int, hΞ'_test⟩ := hΞ'
  let Ξ'' : Y.descentPair.FormV := ∑ c, Y.normalizedCentralOp (s c)⁻¹ Ξ'
  have h_int (j : PadicPlace ℓ) : Ξ'' ∈ LevelPlaces.LevelForm.integralForms j :=
    sum_mem fun c _ ↦ Y.normalizedCentralOp_inv_mem_integralForms j (hs_int c) (hΞ'_int j)
  have h_test : Y.descentPair.IsOrthogonalToFalseLifts (tupleIdem Unit fun _ ↦ Polynomial.X - 1)
      (ℂ ∙ Y.trivialLift)ᗮ Ξ'' :=
    Y.isOrthogonalToFalseLifts_sum_normalizedCentralOp_inv h_aut hs_mk hΞ'_test
  have h_proj : (ℂ ∙ Y.trivialLift).starProjection Ξ'' =
      (Nat.card (StdClasses Y.chosenLevel) : ℂ) • (ℂ ∙ Y.trivialLift).starProjection Ξ' := by
    simp [Ξ'', inner_sum, inner_normalizedCentralOp, normalizedCentralOp_trivialLift,
      starProjection_singleton ℂ, smul_smul, mul_div_assoc]
  -- On a line the operator `Λ` that clears the denominators is a number `μ`, its determinant.
  obtain ⟨Λ, h_det, h_clear⟩ := h_denom
  have h_rank : Module.finrank ℂ (ℂ ∙ Y.trivialLift) = 1 := finrank_span_singleton h_zero
  obtain ⟨μ, rfl⟩ : ∃ μ : ℂ, Λ = μ • LinearMap.id :=
    (Λ.existsUnique_eq_smul_id_of_finrank_eq_one h_rank).exists
  have hμ : exp (-β) ≤ ‖ι μ‖ := by simpa [h_rank] using h_det
  obtain ⟨-, h_inner⟩ := h_clear Ξ'' (h_int _) h_test
  have h_one : ‖ι μ‖ * ‖ι (inner ℂ Ξ ((ℂ ∙ Y.trivialLift).starProjection Ξ''))‖ ≤ 1 := by
    simpa [inner_smul_right] using h_inner Ξ hΞ_int
  grw [← hμ] at h_one
  rwa [Real.exp_neg, inv_mul_le_iff₀ (exp_pos β), mul_one, h_proj, inner_smul_right] at h_one

open scoped Classical in
/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `D.E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)` and lift `φ = Y.trivialLift`, let `ℓ`
be a prime and `ι : ℂ ≃ ℚ̄_ℓ`. Let the projection to the line `ℂ φ` have denominator at most `exp β`
at `ι` (`DenominatorLe`): an operator on the line, of determinant at least `exp (-β)` in norm, makes
integral the projection of every integral form that is orthogonal to the false lifts. Let all
stabilisers of `U(1)` at the chosen level be trivial. Let `Ξ`, `Ξ'` be integral above `ℓ` and
orthogonal to the false lifts in the kernel of the descent (`IsTestForm`). Then the inner product of
their projections to the line has norm under `ι` at most `exp β` times the `ℓ`-part of the class
number of `U(1)` at that level. -/
lemma Selmer.DenominatorLe.norm_inner_starProjection_le {ℓ : ℕ} [Fact ℓ.Prime]
    {ι : ℂ ≃+* PadicAlgCl ℓ} {β : ℝ}
    (h_denom : DenominatorLe ι Y.descentPair
      (tupleIdem Unit fun _ : Y.descentPair.ChosenIndex ↦ Polynomial.X - 1) (ℂ ∙ Y.trivialLift) β)
    (h_aut : ∀ g : Gf D.E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    {Ξ Ξ' : Y.descentPair.FormV} (hΞ : Y.descentPair.IsTestForm ℓ Ξ)
      (hΞ' : Y.descentPair.IsTestForm ℓ Ξ') :
    ‖ι (inner ℂ ((ℂ ∙ Y.trivialLift).starProjection Ξ) ((ℂ ∙ Y.trivialLift).starProjection Ξ'))‖ ≤
      exp (β + padicValNat ℓ (Nat.card (StdClasses Y.chosenLevel)) * log ℓ) := by
  set N : ℕ := Nat.card (StdClasses Y.chosenLevel)
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.2 (Fact.out : ℓ.Prime).pos
  have h_norm : ‖ι N‖ = (ℓ : ℝ)⁻¹ ^ padicValNat ℓ N := by
    rw [← norm_natCast_eq_inv_pow_padicValNat Nat.card_pos.ne', map_natCast,
      ← PadicComplex.norm_extends ℓ]
    exact congrArg norm (map_natCast (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]) N)
  have h_bound : ‖ι (N * inner ℂ Ξ ((ℂ ∙ Y.trivialLift).starProjection Ξ'))‖ ≤ exp β :=
    h_denom.norm_card_mul_inner_starProjection_le Y h_aut hΞ hΞ'
  rw [map_mul, norm_mul, h_norm, inv_pow, inv_mul_le_iff₀ (by positivity)] at h_bound
  rwa [inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.2 (starProjection_apply_mem _ Ξ'), exp_add, exp_nat_mul,
    exp_log hℓ, mul_comm]

end New

end

end GrhPort7
