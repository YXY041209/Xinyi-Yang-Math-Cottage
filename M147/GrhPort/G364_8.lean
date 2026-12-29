module

public import GrhPort.G351_7
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import GrhPort.G339_9
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Lib.Weil.Construction.FiniteMultiplier
public import Lib.Weil.Unramified.HeckeGL
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Lib.Adelic.AutomorphicForms.PAdicGauge

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.SiegelWeil.Formula.WeilRange
section GrhPort0

/-!
# Siegel sets and the Siegel–Weil formula in Weil's range

This file develops reduction theory for a hermitian space `S` split into `p` hyperbolic planes
(`P : New.SiegelWeil.CompleteSplitting S p`). It proves the Siegel–Weil formula for a space `T` of
rank greater than `2 p`. Write `a_x` for the Levi element `P.levi (Core.dyadicDiag x, 1)`, where
`New.Core.dyadicDiag x` is diagonal with entries `2 ^ x i` at the infinite places and `1` at the
finite places. Write `n(ν)` for `P.radicalElement 0 ν`. Siegel sets give the bound in the cusp used
in the proof of the formula.

## Main definitions and results

* `New.SiegelWeil.exists_compact_parabolic_normal_form`: a normal form `δ⁻¹ g = n(ν) a_x⁻¹ κ`
  adapted to a given rational Lagrangian.
* `New.SiegelWeil.exists_siegel_set`: every adelic point is `γ a_x κ` with `γ` rational, `x ≥ 0`,
  `κ` in a compact set.
* `New.SiegelWeil.exists_summable_zeroTerm_bound`: in Weil's range the zero terms
  `New.SiegelWeil.Lagrangian.zeroTerm`, composed with the normalised torus action
  `New.SiegelWeil.normalisedTorus` (`splitWeil S T`, the Weil representation on `𝒮 (S.hom T)`, of
  `a_x` scaled by `2 ^ (-d * card m * ∑ i, x i)`, with `d` the number of infinite places), are
  bounded by one summable function of the Lagrangian.
* `New.SiegelWeil.siegel_weil`: the mean of theta over `[U(T)]` is the sum of the zero terms.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s) at the infinite places and 1 at the finite places.
* `New.SiegelWeil.CompleteSplitting`: The splittings S = lE^p ⊕ kE^p into two isotropic frames l and
  k, which pair to p hyperbolic planes; `P.k` is the isotropic frame k and `P.kAdelic` is x⁻¹k, the
  same frame in standard coordinates.
* `New.Space.Splitting.levi`: The homomorphism GL_p(𝔸) × G(V₀) → G(V) sending (m, g₀) to the element
  with k ↦ km, ι ↦ ιg₀, l ↦ l m*⁻¹.
* `New.Space.Splitting.radicalElement`: `P.radicalElement 0 b`, written `n(b)`, is the unipotent
  element with k ↦ k and l ↦ l − k(½ȷ⁻¹(b + b*)), where ȷ is the purely imaginary element of
  `WeilData E`.
* `New.SiegelWeil.Lagrangian.zeroTerm`: The zero term along a Lagrangian L, which is the value at 0
  (`New.SiegelWeil.mixedValue`) in the Schrödinger model of a chosen complete splitting with
  kE^p = L.

## Relation to the literature

Siegel–Weil formula in the convergent range. Here a split space of rank 2p is paired
with a hermitian space of rank above 2p, both unimodular at every finite place, over a CM field `E`
with `WeilData E` (so it contains the 5040th roots of unity and E/E⁺ is unramified at the finite
places), and the Eisenstein series is written as a sum over Lagrangians. Source: A. Weil, Sur la
formule de Siegel dans la théorie des groupes classiques, Acta Math. 113 (1965), n° 52 Thm 5; the
method of proof follows Andrianov (1979), Harris (1981), and P. Garrett, The Siegel-Weil formula in
the convergent range (notes, 2005).

Reduction theory, namely the existence of Siegel sets. The compactness criterion of Mahler that it
uses is from `Lib.Adelic.Reduction.FiniteVolume`.
-/

/-! ## Siegel sets and uniform summability of the zero terms -/

section SiegelSets

namespace New.SiegelWeil

open ENNReal Matrix Space _root_.New.Core Splitting Finset Fintype Set MonoidHom Int G
  Subsingleton Lagrangian
variable {E n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s}
  (T : Space E m t) (P : CompleteSplitting S p)

/-- Conjugation by the Levi element of the invertible adelic matrix `a` sends the element
`n(b) = P.radicalElement 0 b` of the unipotent radical to `n(a b a*)`. -/
@[local simp]
lemma radicalElement_eq_conj_levi (a : GL p (𝔸 E)) (b : Matrix p p (𝔸 E)) :
    P.radicalElement 0 (a.val * (b * a.valᴴ)) = MulAut.conj (P.levi (a, 1))
      (P.radicalElement 0 b) := by
  simp [↓P.levi_conj_radicalElement, mul_assoc]

/-- Normal form for the complete splitting `P` of `S` into `p` hyperbolic planes, with isotropic
frame `k`. There is a compact set `Ω` such that for every adelic `g` and rational `γ` there
are a rational `δ`, integers `x`, a rational invertible `y` and a matrix `ν` with (a)
`δ⁻¹ g = n(ν) a_x⁻¹ κ` and `(ν, κ) ∈ Ω`, where `n(ν) = P.radicalElement 0 ν` is unipotent and
`a_x = P.levi (Core.dyadicDiag x, 1)` is the Levi element of the diagonal matrix with entries
`2 ^ x i` at the infinite places, and (b) `δ⁻¹ γ` acting on the isotropic frame `k` by
`k ↦ k y` (`P.ActsOnFrame`); so `δ k` and `γ k` span the same Lagrangian. -/
lemma exists_compact_parabolic_normal_form :
    ∃ Ω : Set (Matrix p p (𝔸 E) × G E s),
      IsCompact Ω ∧
      ∀ (g : G E s) (γ : U S.J), ∃ (δ : U S.J) (x : p → ℤ), ∃ y : GL p E, ∃ ν : Matrix p p (𝔸 E),
        -- (a)
        (ν, P.levi (dyadicDiag x, 1) * (P.radicalElement 0 ν)⁻¹ * S.ratEmbed δ⁻¹ * g) ∈ Ω ∧
        -- (b)
        P.ActsOnFrame (S.ratEmbed (δ⁻¹ * γ)) (y.map toAdele).val := by
  -- Write `γ⁻¹ g κ = n(z) m(a)` by Iwasawa. Reduction theory gives a rational basis `y` with
  -- `a⁻¹ y (dyadicDiag x)⁻¹` in a compact set, and a rational `r` moves the conjugate of `z` into a
  -- compact set. With `δ = n(r) m(y⁻¹)`, the rational point that is asked for is `γ δ⁻¹`.
  obtain ⟨N, hN, hN_cover⟩ := IsCovolOneLattice.exists_compact_cover (ratMatrices E p p)
  obtain ⟨M, _, hM, h_bases⟩ := exists_isCompact_profileBases E p
  have h_levi : Continuous fun a : GL p (𝔸 E) ↦ P.levi (a, 1) := by
    simp [↓continuous_iff, Splitting.levi, -coe_units_inv]
    fun_prop
  -- The compact set is `N ×ˢ (K * levi '' M)⁻¹` with `K` the maximal compact subgroup.
  open Pointwise in
    let Ω : Set (Matrix p p (𝔸 E) × G E s) :=
      N ×ˢ ((maxCompact E s : Set (G E s)) * (fun a : GL p (𝔸 E) ↦ P.levi (a, 1)) '' M)⁻¹
    refine ⟨Ω, hN.prod (isCompact_maxCompact.mul (hM.image h_levi)).inv, fun g γ ↦ ?_⟩
  obtain ⟨κ, hκ, a, -, -, c, z, u, h_iwa⟩ := P.iwasawa ((S.ratEmbed γ)⁻¹ * g) (wt := 0)
  -- The complement of the splitting is zero-dimensional.
  obtain rfl : c = 0 := eq_zero c
  obtain rfl : u = 1 := eq_one u
  obtain ⟨x, y, hy, -⟩ := h_bases a
  obtain ⟨r, hr, hr_mem⟩ := hN_cover ((y⁻¹.map toAdele).val * z * (y⁻¹.map toAdele).valᴴ)
  obtain ⟨δ, hδ⟩ := mul_mem (P.radicalElement_mem_Gamma 0 hr) (P.levi_mem_Gamma y⁻¹ (one_mem _))
  let ν : Matrix p p (𝔸 E) := r + (y⁻¹.map toAdele).val * z * (y⁻¹.map toAdele).valᴴ
  refine ⟨γ * δ⁻¹, x, y⁻¹, ν, ⟨hr_mem, κ, hκ, _, mem_image_of_mem _ hy, ?_⟩, ?_⟩
  · -- The unipotent parts cancel, and the Levi parts multiply.
    have h_eq : (S.ratEmbed γ)⁻¹ * g = P.radicalElement 0 z * P.levi (a, 1) * κ⁻¹ :=
      eq_mul_inv_of_mul_eq h_iwa
    simp [ν, hδ, h_eq, ← inl_apply, mul_assoc, ↓ ← radicalElement_zero_mul, -coe_units_inv]
  · -- Here `(γ δ⁻¹)⁻¹ γ = δ = n(r) m(y⁻¹)`, which acts on the frame by `y⁻¹`.
    simp [hδ, ← (adeleMatrix _).mul_assoc, Matrix.mul_assoc, actsOnFrame_levi,
      actsOnFrame_radicalElement]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Siegel sets for a hermitian space `S` with complete splitting `P`: there is a compact `Ω` such
that every adelic point `g` of the unitary group is a rational point (embedded by `S.ratEmbed`)
times the Levi element of `dyadicDiag x`, the diagonal matrix with entries `2 ^ x i` at infinity and
`1` at the finite places, `x i ≥ 0`, times an element of `Ω`. -/
lemma exists_siegel_set :
    ∃ Ω : Set (G E s), IsCompact Ω ∧ ∀ g : G E s, ∃ (γ : U S.J) (x : p → ℕ), ∃ κ ∈ Ω,
      g = S.ratEmbed γ * P.levi (dyadicDiag fun i : p ↦ x i, 1) * κ := by
  -- By Mahler's criterion there are a rational basis `W` and a set `I` of columns such that, for
  -- `D = projectionOff E I`, `(S.x g)⁻¹ W D` lies in a compact set and the Gram matrix of `W D`
  -- in a finite set `F`. An isotropic frame `r` fixed for each `I` and each member of `F` gives a
  -- rational Lagrangian with a basis bounded at `g`; in the normal form
  -- `exists_compact_parabolic_normal_form` this bounds the torus exponents on one side.
  obtain ⟨Ω, hΩ, normal⟩ := exists_compact_parabolic_normal_form P
  obtain ⟨F, C, Cf, hF, hC, -, mahler⟩ :=
    exists_isBoundedDualBasis ((toFinite {stdForm E s}).preimage
      Units.val_injective.injOn).isCompact
  -- For each `I` and `A`, fix once and for all an `R` with `projectionOff E I * R` left invertible
  -- and `Rᴴ A R = 0`, if there is one (`hr` has its existence as a hypothesis).
  choose! r hr using fun (I : Finset n) (A : Matrix n n E)
    (h : ∃ R : Matrix n p E, HasLeftInv (projectionOff E I * R) ∧ Rᴴ * A * R = 0) ↦ h
  let entries (i : p) : Set (𝔸 E) := ⋃ G ∈ F, ⋃ (I : Finset n), ⋃ (j : p),
    (fun q : (Matrix p p (𝔸 E) × _) × Matrix n n (𝔸 E) ↦
      (P.kCoord * q.1.2.adeleMatrix * q.2 * (r I G).map toAdele) i j) '' (Ω ×ˢ C)
  -- A rational `a` with `2 ^ (-e) * a` in the compact set `entries i` and `e < c i` is zero.
  have h_compact (i : p) : IsCompact (entries i) :=
    hF.isCompact_biUnion fun G _ ↦ isCompact_iUnion fun I ↦ isCompact_iUnion fun j ↦
      (hΩ.prod hC).image_of_continuous _
  have h_threshold : ∀ i : p, ∃ c : ℤ, ∀ e < c, ∀ {a : E},
      (twoAtInfinity E ^ (-e)).val * a ∈ entries i → a = 0 := fun i ↦
    exists_eq_zero_of_zpow_mul_mem (h_compact i)
  choose c hc using h_threshold
  refine ⟨_, ((isCompact_closedBall_prod_integral (E := E)).matrix.prod hΩ).image_of_continuous
    fun (a, b, κ) ↦ P.radicalElement 0 (a * b * aᴴ) * ((P.levi (dyadicDiag (-c), 1))⁻¹ * κ),
    fun g ↦ ?_⟩
  obtain ⟨Y, I, hY⟩ := mahler S.isUnit_J.unit _ (S.move g).gram_point
  let W : GL n E := formDual S.isUnit_J.unit Y
  let D : Matrix n n E := projectionOff E I
  have mem_F : (W.val * D)ᴴ * S.J * (W.val * D) ∈ F := hY.gram_mem
  have mem_C : (S.move g).x⁻¹.val * (W.val * D).map toAdele ∈ C := hY.frame_mem
  -- The columns `Y i` with `i ∈ I` span an isotropic subspace, so are orthogonal to a Lagrangian
  -- `γ k`, which is then fixed by `W D W⁻¹`.
  let A : Matrix n I E := Y.val.submatrix id ((↑) : I → n)
  have hA_inv : HasLeftInv A :=
    ⟨_, (congrArg (submatrix · _ _) Y.inv_val).trans (submatrix_one _ (by simp))⟩
  have hA_isotropic : Aᴴ * S.J * A = 0 := funext₂ fun i j ↦ hY.isotropic i i.2 j j.2
  obtain ⟨γ, hγ⟩ := exists_isometry_orthogonal P hA_inv hA_isotropic
  let γk : Matrix n p E := γ.val.val * P.k
  have fix : W.val * (D * (⅟W.val * γk)) = γk := by
    suffices h : D * (⅟W.val * γk) = ⅟W.val * γk by rw [h, Matrix.mul_invOf_cancel_left]
    ext i j
    simp only [D, projectionOff, diagonal_mul, ite_mul, zero_mul, one_mul, ite_eq_right_iff]
    exact fun hi ↦ (congrFun₂ hγ ⟨i, hi⟩ j).symm
  -- So `W⁻¹ γ k` has the property asked of `r`; hence so does the value `R` of `r`, and by Witt's
  -- theorem `W D R = a k` for a rational isometry `a`.
  have left_inv : HasLeftInv (D * (⅟W.val * γk)) :=
    ⟨(γ.val.val * P.l)ᴴ * S.J * W.val, by
      rw [Matrix.mul_assoc, fix, U.gram_invariant, P.gram_lk]⟩
  have isotropic : γkᴴ * S.J * γk = 0 := by rw [U.gram_invariant, P.gram_kk]
  rw [← fix, ← W.val.mul_assoc, gram_mul] at isotropic
  obtain ⟨⟨L, hL⟩, R_iso⟩ := hr I _ ⟨_, left_inv, isotropic⟩
  let R : Matrix n p E := r I ((W.val * D)ᴴ * S.J * (W.val * D))
  have frame_left_inv : L * W.val⁻¹ * (W.val * D * R) = 1 := by
    simpa [R, D, Matrix.mul_assoc] using hL
  have frame_gram : P.kᴴ * S.J * P.k = (W.val * D * R)ᴴ * S.J * (W.val * D * R) :=
    P.gram_kk.trans ((gram_mul ..).trans R_iso).symm
  obtain ⟨a, ha⟩ := S.witt ⟨_, P.gram_lk⟩ ⟨L * W.val⁻¹, frame_left_inv⟩ frame_gram
  obtain ⟨δ, x, y, ν, hκ, hy⟩ :
      ∃ (δ : U S.J) (x : p → ℤ) (y : GL p E) (ν : Matrix p p (𝔸 E)),
        (ν, P.levi (dyadicDiag x, 1) * (P.radicalElement 0 ν)⁻¹ * S.ratEmbed δ⁻¹ * g) ∈ Ω ∧
          P.ActsOnFrame (S.ratEmbed (δ⁻¹ * a)) (y.map toAdele).val :=
    normal g a
  -- In standard coordinates `δ⁻¹` carries the frame `W D R = a k` to `k y`.
  have h_act : (S.ratEmbed δ)⁻¹.adeleMatrix * (S.x⁻¹.val * (W.val * D * R).map toAdele) =
      P.kAdelic * y.val.map toAdele := by
    simpa [← ha, kAdelic, adeleMatrix_ratEmbed, Matrix.map_mul, map_inv, Matrix.mul_assoc] using hy
  -- The entries `2 ^ x i * y i j` lie in the compact set that defines `c i`, and row `i` of `y` is
  -- not zero; hence `x i ≤ -c i`.
  have x_le (i : p) : x i ≤ -c i := by
    refine le_neg.1 (not_lt.1 fun hi ↦ y.det_ne_zero (det_eq_zero_of_row_eq_zero i fun j ↦ ?_))
    -- It suffices that `2 ^ x i * y i j` is an entry of a product that defines `entries i`.
    refine hc i (-x i) hi
      (mem_biUnion mem_F (mem_iUnion₂.2 ⟨I, j, (_, _), ⟨hκ, mem_C⟩, ?_⟩))
    simp [R, move, adeleMatrix.eq_1 g, radicalElement_inv, mul_assoc, Matrix.mul_assoc, dyadicDiag,
      ↓ ← Matrix.map_mul, -coe_units_inv] at h_act ⊢
    rw [h_act]
    simp [← Matrix.mul_assoc, actsOnFrame_radicalElement, actsOnFrame_levi]
  -- With `x i + t i = -c i`, the torus part of `g` is `dyadicDiag t` up to the fixed factor
  -- `(dyadicDiag (-c))⁻¹`.
  choose t ht using fun i : p ↦ le.dest (x_le i)
  refine ⟨δ, t, _, ⟨(_, _), ⟨dyadicDiag_inv_mem t, hκ⟩, rfl⟩, ?_⟩
  simp [← inl_apply, ← ht, dyadicDiag, mul_assoc, _root_.zpow_add, ↓ ← Pi.mul_def,
    -coe_units_inv]

/-- Let `exps : ι → p → ℕ` give a vector of exponents for each index, let `d ≠ 0` and `C ≠ ∞`, and
suppose that, for every vector `x`, at most `C * (2 ^ d) ^ (∑ i, ∑ j, (x i + x j)) * N` indices have
exponents `x`. Then the sum over the indices `L` of `A / ((2 ^ d) ^ ∑ i, exps L i) ^ k` is finite
if `2 * card p < k`. -/
lemma tsum_div_two_pow_lt_top {ι : Type*} {exps : ι → p → ℕ} {d k N : ℕ} {C : ℝ≥0∞} (A : NNReal)
    (hd : d ≠ 0) (hk : 2 * Fintype.card p < k) (hC : C ≠ ∞)
    (fibre_le : ∀ x : p → ℕ,
      ((exps ⁻¹' {x}).encard : ℝ≥0∞) ≤
        C * ENNReal.ofReal ((2 ^ d) ^ ∑ i : p, ∑ j : p, (x i + x j : ℤ).toNat) * N) :
    ∑' L : ι, (A / ((2 ^ d) ^ ∑ i : p, exps L i) ^ k : ℝ≥0∞) < ∞ := by
  -- Sum over the fibres of `exps`: a product of geometric series of ratio `ratio < 1`.
  let ratio : ℝ≥0∞ := .ofReal (2 ^ (2 * card p) / 2 ^ k) ^ d
  have summand_eq (x : p → ℕ) :
      C * ENNReal.ofReal ((2 ^ d) ^ ∑ i : p, ∑ j : p, (x i + x j : ℤ).toNat) * N *
          (A / ((2 ^ d) ^ ∑ i : p, x i) ^ k) =
        C * N * A * ∏ i : p, ratio ^ x i := by
    simp [ratio, toNat_add, division_def, prod_pow_eq_pow_sum, ← mul_sum, ENNReal.inv_pow,
      sum_add_distrib, mul_assoc]
    ring
  calc ∑' L : ι, (A / ((2 ^ d) ^ ∑ i : p, exps L i) ^ k : ℝ≥0∞)
    _ = ∑' x : p → ℕ, ((exps ⁻¹' {x}).encard : ℝ≥0∞) * (A / ((2 ^ d) ^ ∑ i : p, x i) ^ k) := by
      rw [← tsum_fiberwise _ exps]
      exact tsum_congr fun x ↦ by rw [tsum_congr fun L ↦ by rw [L.prop], tsum_set_const]
    _ ≤ ∑' x : p → ℕ, C * N * A * ∏ i : p, ratio ^ x i := by
      grw [fibre_le, tsum_congr summand_eq]
    _ ≤ C * N * A * ∏ _i : p, ∑' a : ℕ, ratio ^ a := by
      grw [ENNReal.tsum_mul_left, tsum_prod_le_prod_tsum]
    _ < ∞ := by
      simp [ratio, mul_lt_top_iff, hC.lt_top, div_lt_one, pow_lt_one_iff, pow_lt_pow_right₀, hk, hd]

omit [WeilData E] in
/-- Let `δ` be a rational point of the unitary group of `S`. No column of `δ k` vanishes, where `k`
is the isotropic frame of the complete splitting `P`. -/
lemma exists_mul_k_apply_ne_zero (δ : U S.J) (j : p) :
    ∃ i : n, (δ.val.val * P.k) i j ≠ 0 := by
  by_contra! h_col
  have h_pair : (δ.val.val * P.l)ᴴ * S.J * (δ.val.val * P.k) = 1 :=
    (U.gram_invariant ..).trans P.gram_lk
  -- The diagonal entry `j` of this pairing would be zero.
  simpa [Matrix.mul_apply, h_col] using congrFun₂ h_pair j j

/-- Let `γ k` be orthogonal to the Lagrangian `L` of `S`, where `k` is the isotropic frame of the
complete splitting `P` (`h_orth` tests this on the frame of the chosen splitting of `L`), and let
`δ` be a rational isometry with `γ k = δ k y` for an invertible `y`. Then `L` is the Lagrangian
spanned by the columns of `δ k`: that is the Lagrangian of `(isometrySplitting δ).comp P`, the
splitting `P` moved by `δ`. -/
lemma lagrangian_isometrySplitting_comp_eq (L : Lagrangian S) {γ δ : U S.J} {y : GL p E}
    (h_orth : L.chosenSplitting.kᴴ * S.J * (γ.val.val * P.k) = 0)
    (h_frame : γ.val.val * P.k = δ.val.val * (P.k * y.val)) :
    CompleteSplitting.lagrangian ((isometrySplitting δ).comp P) = L := by
  -- The columns of `δ k` are orthogonal to `L`, so they lie in `L`.
  refine eq_of_le ?_
  rintro _ ⟨v, rfl⟩
  have h_zero : L.chosenSplitting.kᴴ * S.J * (δ.val.val * P.k) = 0 := by
    -- Cancel the invertible `y` in `γ k = δ k y`.
    rw [← Matrix.mul_one (_ * (δ.val.val * P.k)), ← y.mul_inv, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ y.val, Matrix.mul_assoc δ.val.val, ← h_frame, h_orth, Matrix.zero_mul]
  have h_dot : L.chosenSplitting.kᴴ *ᵥ S.J *ᵥ
      ((isometrySplitting δ).comp P).k.mulVecLin v = 0 := by
    simpa [Splitting.comp, isometrySplitting, Matrix.mul_assoc]
      using congrArg (· *ᵥ (v ∘ Sum.inr)) h_zero
  refine (L.property _).2 ?_
  rw [← congrArg Subtype.val L.lagrangian_chosenSplitting]
  exact forall_colSpan_dot_eq_zero_iff.2 h_dot

open Pointwise in
/-- Let `P` be a complete splitting of `S` into `p` hyperbolic planes and let `T` have rank greater
than `2 p`. There is a summable function `c` on the Lagrangians `L` of `S` such that, for every
`x : p → ℕ`, the operator norm of `Lagrangian.zeroTerm T L` composed with `normalisedTorus T P x` is
at most `c L`. Here the zero term along `L` sends `f` to its value at `0` in the Schrödinger model
of a splitting whose frame `k` spans `L`, and `normalisedTorus T P x` is `splitWeil S T` of the Levi
element `diag (2 ^ x i)` (entries `1` at the finite places) scaled by
`2 ^ (-d * rank T * ∑ i, x i)`, with `d` the number of infinite places. At `x = 0` this is the
convergence of the Eisenstein series in the Siegel–Weil formula. -/
lemma exists_summable_zeroTerm_bound (hm : 2 * Fintype.card p < Fintype.card m) :
    ∃ c : Lagrangian S → ℝ,
      Summable c ∧
      ∀ (x : p → ℕ) (L : Lagrangian S),
        ‖Lagrangian.zeroTerm T L ∘L normalisedTorus T P x‖ ≤ c L := by
  -- Put each `L` in the normal form `exists_compact_parabolic_normal_form` at `g = 1`, with torus
  -- exponents `d + t L`, `t L ∈ ℕ^p`. Then the term of `L` is `O(2 ^ (-f ∑ t L i * card m))` with
  -- `f = Core.numInfPlaces E`, while only `O(2 ^ (2 f ∑ t i * card p))` Lagrangians have a given
  -- `t`; the geometric series converges as `2 * card p < card m`.
  obtain ⟨Ω, hΩ, normal⟩ := exists_compact_parabolic_normal_form P
  obtain ⟨N, hN, hN_cover⟩ := IsCovolOneLattice.exists_compact_cover (ratMatrices E p p)
  -- The columns of `γ L * k` are orthogonal to `L`.
  choose γ hγ using fun L : Lagrangian S ↦
    exists_isometry_orthogonal P ⟨_, gram_lk _⟩ L.chosenSplitting.gram_kk
  choose δ x y ν hκ hy using fun L ↦ normal 1 (γ L)
  -- `d j` is a threshold below which a scaled rational entry in column `j` must vanish.
  let column (j : p) : Set (𝔸 E) := ⋃ i : n,
    (fun q : Matrix p p (𝔸 E) × _ ↦ (S.x.val * q.2⁻¹.adeleMatrix * P.kAdelic) i j) '' Ω
  choose d hd using fun j : p ↦ exists_eq_zero_of_zpow_mul_mem (B := column j) <|
    isCompact_iUnion fun i ↦ hΩ.image_of_continuous _
  -- Column `j` of `δ L * k` is rational, not zero, and `2 ^ x L j` times a bounded vector.
  have d_le (L : Lagrangian S) (j : p) : d j ≤ x L j := by
    refine not_lt.1 fun hlt ↦ ?_
    obtain ⟨i, hi⟩ := exists_mul_k_apply_ne_zero P (δ L) j
    refine hi (hd j (x L j) hlt ⟨_, ⟨i, rfl⟩, _, hκ L, ?_⟩)
    simp [← (adeleMatrix _).mul_assoc, ← map_inv, adeleMatrix_ratEmbed, dyadicDiag,
      Matrix.mul_assoc, actsOnFrame_levi, actsOnFrame_radicalElement]
    simp [kAdelic, ← Matrix.mul_assoc, mul_comm, ↓ ← Matrix.map_mul]
  choose t ht using fun (L : Lagrangian S) (j : p) ↦ le.dest (d_le L j)
  obtain rfl : (fun L j ↦ d j + t L j : Lagrangian S → p → ℤ) = x := funext₂ ht
  let K : Set (G E s) :=
    P.radicalElement 0 '' N * (fun q ↦ (P.levi (dyadicDiag d, 1))⁻¹ * q.2) '' Ω
  have hK : IsCompact K := (hN.image_of_continuous _).mul (hΩ.image_of_continuous _)
  -- Three uniform bounds: on the operators attached to points of `K`, on rational points of
  -- `K⁻¹ * K`, and on rational hermitian matrices in a scaled compact set.
  obtain ⟨R, hR⟩ := exists_zeroTerm_normalisedTorus_le T P P P.kCoord (by simp) hK
  obtain ⟨F, hF⟩ : ∃ F : ℕ, (S.ratEmbed ⁻¹' (K⁻¹ * K)).encard = F :=
    (tendsto_cofinite_cocompact_iff.1 (tendsto_coe_cofinite_of_isDiscrete S.ratEmbed_injective
      ⟨S.discreteTopology_Gamma⟩) _ (hK.inv.mul hK)).exists_encard_eq_coe
  obtain ⟨C, hC, herm_le⟩ := encard_hermitian_le <|
    ((isCompact_closedBall_prod_integral (E := E)).matrix.prod (hN.prod hΩ)).image_of_continuous
    fun (a, u, v, _) ↦ a * (u + uᴴ) * aᴴ - (v + vᴴ)
  -- Restate `hy` with matrices over `E`.
  replace hy (L : Lagrangian S) :
      (γ L).val.val * P.k = (δ L).val.val * (P.k * (y L).val) := by
    simpa [kAdelic, -map_inv, adeleMatrix_ratEmbed, coe_units_inv,
      inv_mul_eq_iff_eq_mul_of_invertible,
      (map_injective (toAdele (E := E)).injective).eq_iff, Matrix.mul_assoc,
      ↓ ← Matrix.map_mul] using hy L
  -- The unipotent of a rational `b L` moves `P.levi (dyadicDiag (t L), 1) * (δ L)⁻¹` into `K`;
  -- `InK L ρ` says this with `ρ` for `δ L`.
  let diagT (L : Lagrangian S) : GL p (𝔸 E) := dyadicDiag fun i ↦ t L i
  choose b b_mem using fun L ↦ show ∃ a : Matrix p p E,
      a.map toAdele + (diagT L).val * ν L * (diagT L).valᴴ ∈ N by
    simpa [ratMatrices] using hN_cover ((diagT L).val * ν L * (diagT L).valᴴ)
  let InK (L : Lagrangian S) (ρ : U S.J) : Prop :=
    P.radicalElement 0 ((b L).map toAdele) * P.levi (diagT L, 1) * S.ratEmbed ρ⁻¹ ∈ K
  have h_inK (L : Lagrangian S) : InK L (δ L) :=
    ⟨_, ⟨_, b_mem L, rfl⟩, _, ⟨_, hκ L, rfl⟩, by simp [diagT, ← inl_apply, -coe_diagGL,
      ↓ ← radicalElement_zero_mul, dyadicDiag, mul_assoc, _root_.zpow_add, ↓ ← Pi.mul_def]⟩
  have lag_eq (L : Lagrangian S) :
      CompleteSplitting.lagrangian ((isometrySplitting (δ L)).comp P) = L :=
    lagrangian_isometrySplitting_comp_eq P L (hγ L) (hy L)
  -- Counting: on a fibre of `t`, `InK L` depends only on `b L + (b L)ᴴ`, so `L` is determined by
  -- that hermitian matrix and the rational point `epsilon (InK L) * (δ L)⁻¹` of `K⁻¹ * K`.
  have fibre_le (x : p → ℕ) : ((t ⁻¹' {x}).encard : ℝ≥0∞) ≤
      C * .ofReal ((2 ^ Core.numInfPlaces E) ^ ∑ i : p, ∑ j : p, (x i + x j : ℤ).toNat) * F := by
    refine (mul_le_mul_left (herm_le fun i ↦ x i) F).trans' ?_
    rw_mod_cast [← hF, ← encard_prod]
    refine encard_le_encard_of_injOn
      (f := fun L ↦ (b L + (b L)ᴴ, Classical.epsilon (InK L) * (δ L)⁻¹))
      (fun L hL ↦ ⟨⟨by simp [add_comm], ?_⟩, ?_⟩) fun L hL M hM ↦ ?_
    · refine ⟨(_, _, _), ⟨dyadicDiag_inv_mem x, b_mem L, hκ L⟩, ?_⟩
      ext <;> simp [diagT, hL.symm, ← map_inv, add_sub_add_comm, mul_add, twoAtInfinity, field,
        dyadicDiag, _root_.zpow_add]
    · exact ⟨_, inv_mem_inv.2 (Classical.epsilon_spec ⟨_, h_inK L⟩), _, h_inK L,
        by simp [mul_assoc]⟩
    · simp +contextual [InK, diagT, radicalElement, ← Matrix.map_add, hL.trans hM.symm,
        ← (lag_eq L).congr (lag_eq M)]
  let bound (L : Lagrangian S) : ℝ≥0∞ :=
    R / ((2 ^ Core.numInfPlaces E) ^ ∑ i : p, t L i) ^ card m
  have h_finite : ∑' L : Lagrangian S, bound L < ∞ :=
    tsum_div_two_pow_lt_top R (by simp) hm hC fibre_le
  refine ⟨fun L ↦ (bound L).toReal, summable_toReal h_finite.ne,
    fun x L ↦ (_ ∘L _).opNorm_le_bound toReal_nonneg fun f ↦ ?_⟩
  -- The term of `L` is the term of `P.lagrangian` after `(δ L)⁻¹`; the factors `radicalElement` and
  -- `levi` of the point of `K` multiply its norm by `1` and by
  -- `√|det (dyadicDiag (t L))| ^ card m` (`norm_zeroTerm_parabolic_mul`).
  have h_term (g : 𝒮 (S.hom T)) : L.zeroTerm T g =
      P.lagrangian.zeroTerm T (splitWeil S T (S.ratEmbed (δ L)⁻¹, 1) g) := by
    rw [← zeroTerm_lagrangian_isometrySplitting_comp, lag_eq L]
  have h_norm (g : 𝒮 (S.hom T)) : ‖P.lagrangian.zeroTerm T (splitWeil S T
      (P.radicalElement 0 ((b L).map toAdele) * P.levi (diagT L, 1) * S.ratEmbed (δ L)⁻¹, 1) g)‖ =
      √(ideleAbs (diagT L).det) ^ card m * ‖L.zeroTerm T g‖ := by
    rw [mul_assoc, norm_zeroTerm_parabolic_mul (a := 1) (by simp [actsOnFrame_radicalElement]),
      norm_zeroTerm_parabolic_mul (actsOnFrame_levi ..), h_term]
    simp
  have h_bound : √(ideleAbs (diagT L).det) ^ card m *
      ‖L.zeroTerm T (normalisedTorus T P x f)‖ ≤ R * ‖f‖ := by
    simpa [← h_norm] using hR _ (h_inK L) x x rfl f
  simpa [bound, diagT, field, mul_comm, ideleAbs_det_dyadicDiag_natCast,
    Real.sqrt_sq_eq_abs] using h_bound

end New.SiegelWeil

end SiegelSets

/-!
## The Siegel–Weil formula in Weil's range

`New.SiegelWeil.normalisedTorus T P x`, for `x : p → ℕ`, is the normalised action of the torus
element `diag (2 ^ x i)` (at the infinite places) of the Levi subgroup of `P`. Let `ℓ` be the
difference of the two sides of `New.SiegelWeil.siegel_weil`. Splitting off one isotropic line and
using induction on the rank of `S`, `ℓ ∘ normalisedTorus T P x` tends to `0` as any `x ι → ∞`.
Siegel sets turn this into a bound in the cusp, from which
`New.SiegelWeil.eq_zero_of_le_tsum_zeroTerm` gives `ℓ = 0`.
-/

section SiegelWeilFormula

open Set Matrix MeasureTheory Filter Fintype New Core Space Splitting SiegelWeil.Lagrangian Metric
  Subsingleton

variable {E n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {t : m → ℤˣ}
  {S : Space E n s} (T : Space E m t) (P : SiegelWeil.CompleteSplitting S p)

omit [WeilData E] in
/-- Let `P` be a complete splitting of `S` with frame `k` and let `D₁` split off the line spanned by
the column `ι` of `k`. The Levi element of `diag (2 ^ x i)` scales the row `D₁.lCoord` by the
conjugate of `2 ^ (-x ι)` (at the infinite places; `twoAtInfinity E` is `2` there and `1` at the
finite places; `adeleMatrix` is the matrix of a group element in standard coordinates). The row
`D₁.lCoord` gives the `l`-coordinate of an adelic vector in `D₁`. -/
lemma New.SiegelWeil.lCoord_mul_levi_dyadicDiag {n₁ : Type} [Fintype n₁] [DecidableEq n₁]
    {s₁ : n₁ → ℤˣ} {S₁ : Space E n₁ s₁} {ι : p}
    (D₁ : S.Splitting S₁ Unit) (hk : D₁.k = replicateCol Unit fun i : n ↦ P.k i ι) (x : p → ℕ) :
    D₁.lCoord * (P.levi (dyadicDiag (x ·), 1)).adeleMatrix =
      star (twoAtInfinity E ^ x ι)⁻¹.val • D₁.lCoord := by
  have h_row : P.lCoord * (P.levi (dyadicDiag (x ·), 1)).adeleMatrix =
      ((dyadicDiag (x ·) : GL p (𝔸 E))⁻¹.val)ᴴ * P.lCoord :=
    P.lCoord_mul_adeleMatrix (P.actsOnFrame_levi (dyadicDiag (x ·)) 1)
  ext1
  -- Entry `ι` of the row identity for `P`.
  simpa [dyadicDiag, ← map_inv, lCoord, kAdelic, hk] using! congrFun₂ h_row ι _

/-- Let `P` be a complete splitting of `S` into `p` planes, let the rank of `T` exceed `2 p`, and
let `D₁` split off the isotropic line spanned by the column `ι` of `P.k`, with complement `S₁`. As
`x ι → ∞`, uniformly for `f` in a compact set `C`, the integral over `[U(T)]` of the difference
between the theta function of the zero term of `normalisedTorus T P x f` along the line and that of
`normalisedTorus T P x f` tends to `0`. Here `splitWeil` is the Weil representation of the pair of
unitary groups, `D₁.homSource T` is the splitting that `D₁` gives of the space on which it acts, and
`T.quotMeasure` is the measure of `[U(T)]`. -/
lemma New.SiegelWeil.tendsto_integral_theta_zeroTerm_sub
    (hm : 2 * card p < card m) {n₁ : Type} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ}
    {S₁ : Space E n₁ s₁} {ι : p} (D₁ : S.Splitting S₁ Unit)
    (hk : D₁.k = replicateCol Unit fun i : n ↦ P.k i ι) {C : Set (𝒮 (S.hom T))} (hC : IsCompact C) :
    Tendsto
      (fun z : (p → ℕ) × C ↦
        ∫ h : G E t, θ (S₁.hom T)
            (splitWeil S₁ T (1, h) ((D₁.homSource T).zeroTerm (normalisedTorus T P z.1 z.2))) -
          θ (S.hom T) (splitWeil S T (1, h) (normalisedTorus T P z.1 z.2)) ∂T.quotMeasure)
      (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds 0) := by
  -- The zero term is a mean of Heisenberg translates. Moved through the torus element, the
  -- translations shrink by `2 ^ x ι` at infinity, and `theta_normalisedTorus_le` bounds the error
  -- by `B h` times the modulus of continuity of the translates on `C`.
  -- `B h` bounds the normalised theta function at `h`, uniformly in the torus element.
  obtain ⟨B, hB_meas, hB_fin, h_theta⟩ :
      ∃ B : G E t → ENNReal,
        Measurable B ∧
        ∫⁻ (h : G E t), B h ∂T.quotMeasure ≠ ⊤ ∧
        ∀ (h : G E t) (x : p → ℕ) (f : 𝒮 (S.hom T)),
          ‖(S.hom T).θ (splitWeil S T (1, h) (normalisedTorus T P x f))‖ₑ ≤ B h * ‖f‖ₑ :=
    theta_normalisedTorus_le T P hm
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ f ∈ C, ‖f‖ ≤ R := hC.isBounded.exists_norm_le
  obtain ⟨Ω, hΩ, h_cover⟩ := IsCovolOneLattice.exists_compact_cover (ratVectors E (m × Unit))
  let translate (h : G E t) (y : m × Unit → 𝔸 E) (f : 𝒮 (S.hom T)) : 𝒮 (S.hom T) :=
    ϱ _ ((h⁻¹.adeleMatrix * T.dualFrame⁻¹.val).kronecker D₁.lCoordᵀ *ᵥ y) f
  -- `modulus (a, h)` is the largest distance of `translate h (a • y) f` from `f` for
  -- `y ∈ Ω` and `f ∈ C`.
  let modulus : C(𝔸 E × G E t, ENNReal) :=
    ⟨fun a ↦ sSup ((fun y ↦ ‖translate a.2 (a.1 • y.1) y.2 - y.2‖ₑ) '' Ω ×ˢ C),
      (hΩ.prod hC).continuous_sSup (by fun_prop [kronecker, kroneckerMap])⟩
  have modulus_le (a : 𝔸 E × G E t) : modulus a ≤ ENNReal.ofReal (R + R) :=
    sSup_le <| forall_mem_image.mpr fun ⟨_, f⟩ ⟨_, hf⟩ ↦ by
      grw [← ofReal_norm, norm_sub_le, (heisenbergRep _).norm_map, hR _ hf]
  have modulus_zero (h : G E t) : modulus (0, h) = 0 := by simp [modulus, translate, sSup_image]
  -- By dominated convergence the integral of `B * modulus` tends to `0` with the scalar `a`.
  have h_lim : Tendsto (fun a : 𝔸f E × (NumberField.InfinitePlace E → ℂ) ↦
      ∫⁻ h : G E t, B h * modulus (a.swap, h) ∂T.quotMeasure) (nhds 0) (nhds 0) := by
    let Φ (a : 𝔸f E × (NumberField.InfinitePlace E → ℂ)) (h : G E t) : ENNReal :=
      B h * modulus (a.swap, h)
    have h_integrable : ∫⁻ h : G E t, B h * .ofReal (R + R) ∂T.quotMeasure ≠ ⊤ :=
      (lintegral_mul_const _ hB_meas).trans_ne (by finiteness)
    have h_meas (a : 𝔸f E × (NumberField.InfinitePlace E → ℂ)) : Measurable (Φ a) := by fun_prop
    have h_bound (a : 𝔸f E × (NumberField.InfinitePlace E → ℂ)) (h : G E t) :
        Φ a h ≤ B h * .ofReal (R + R) := mul_right_mono (modulus_le _)
    have h_pointwise : ∀ᵐ h ∂T.quotMeasure, Tendsto (Φ · h) (nhds 0) (nhds (Φ 0 h)) :=
      (ae_lt_top hB_meas hB_fin).mono fun _ _ ↦
        Continuous.tendsto (by fun_prop (disch := order)) 0
    simpa [Φ, modulus_zero] using tendsto_lintegral_filter_of_dominated_convergence _
      (.of_forall h_meas) (.of_forall fun a ↦ .of_forall (h_bound a)) h_integrable h_pointwise
  refine tendsto_zero_iff_enorm_tendsto_zero.mpr (ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_)
  -- The scalar that is `M` at the finite places and `M / 2 ^ j` at infinity is small for a
  -- suitable integer `M` and large `j`.
  obtain ⟨M, hM, h_small⟩ : ∃ M : ℕ, M ≠ 0 ∧
      ∀ a ∈ Ô E, ∀ᶠ z : NumberField.InfinitePlace E → ℂ in nhds 0,
        ∫⁻ h : G E t, B h * modulus (Prod.swap (M * a, z), h) ∂T.quotMeasure ≤ ε :=
    mem_nhds_zero_finAdele_iff.mp (h_lim.eventually_le_const hε).curry_nhds
  let z (j : ℕ) : NumberField.InfinitePlace E → ℂ := (1 / 2 : ℝ) ^ j • ↑M
  have hz : Tendsto z atTop (nhds 0) := (summable_geometric_two.smul_const _).tendsto_atTop_zero
  filter_upwards [(hz.comp tendsto_comap).eventually (h_small 1 (one_mem _))] with ⟨x, f⟩ hx
  grw [enorm_integral_le_lintegral_enorm]
  refine le_trans (lintegral_mono fun h ↦ ?_) hx
  -- The torus element scales the row `D₁.lCoord`, and `h` commutes with the zero term.
  have h_torus := lCoord_mul_levi_dyadicDiag P D₁ hk x
  have h_comm (g : 𝒮 (S.hom T)) : splitWeil S₁ T (1, h) ((D₁.homSource T).zeroTerm g) =
      (D₁.homSource T).zeroTerm (splitWeil S T (1, h) g) := by
    simpa [splitWeil, D₁.card_eq, pow_succ, Prod.mk_one_one] using
      (D₁.homSlice_levi T _ 1 1 1 h 0 g).symm
  let F : 𝒮 (S.hom T) := splitWeil S T (1, h) (normalisedTorus T P x f)
  rw [h_comm, theta_apply, Splitting.zeroTerm_apply, ← edist_eq_enorm_sub]
  -- A mean lies in a closed ball if all values do.
  refine (convex_closedEBall ..).integral_mem isClosed_closedEBall (.of_forall fun q ↦ ?_)
    (isContPeriodic_along_k ..).integrable_out
  -- Write `q = M b` and move `b` into `Ω` by a rational `c`; the integrand is periodic.
  obtain ⟨b, hb⟩ : ∃ b : m × Unit → 𝔸 E, toAdele (M : E) • b = q.out :=
    ((Nat.cast_ne_zero (R := E).mpr hM).isUnit.map toAdele).smul_bijective.2 q.out
  obtain ⟨c, hc, hcb⟩ : ∃ γ ∈ ratVectors E (m × Unit), γ + b ∈ Ω := h_cover b
  let y : m × Unit → 𝔸 E := star (twoAtInfinity E ^ x ι)⁻¹.val • (M • c + q.out)
  have hy : (Prod.swap (M * 1, z (x ι)) : 𝔸 E) • (c + b) = y := by
    ext <;> simp [y, z, ← hb, twoAtInfinity, mul_add]
  let along (v : m × Unit → 𝔸 E) : _ :=
    F ((D₁.homSource T).iAdelic *ᵥ 0 + (D₁.homSource T).kAdelic *ᵥ v)
  have h_periodic : along (M • c + q.out) = along q.out :=
    (isContPeriodic_along_k F 0).2 _ (nsmul_mem hc M) q.out
  have h_mem : ‖translate h y f - f‖ₑ ≤ modulus (Prod.swap (M * 1, z (x ι)), h) :=
    le_sSup ⟨(c + b, f), ⟨hcb, f.prop⟩, by simp only [hy]⟩
  calc edist (along q.out) (θ _ F)
    _ = edist (along (M • c + q.out)) (θ _ F) := by rw [h_periodic]
    _ = ‖θ _ (splitWeil S T (1, h) (normalisedTorus T P x (translate h y f - f)))‖ₑ := by
      -- Commute the translation past `h` and the torus element, using `h_torus`.
      simp only [along, F, translate, y]
      simp [normalisedTorus, rho_pairWeil, -theta_apply, h_torus, ← mul_sub, ← theta_rho,
        splitWeil, ↓mulVec_smul, kronecker_mulVec_eq_matrixToVec, homSource_kAdelic,
        edist_eq_enorm_sub, Matrix.mul_assoc]
    _ ≤ B h * ‖translate h y f - f‖ₑ := h_theta h x _
    _ ≤ B h * modulus (Prod.swap (M * 1, z (x ι)), h) := mul_right_mono h_mem

/-- Let `T` have nonzero rank, and let the Lagrangian `L` of `S` not contain the column `ι` of
`P.k`, where `P` is a complete splitting `S = l E ^ p ⊕ k E ^ p` with isotropic frame `P.k`. Then
the zero term along `L` of `normalisedTorus T P x f` tends to `0` as `x ι → ∞`, uniformly for `f` in
a set `C` of norm at most `R`. Here `normalisedTorus T P x` is the normalised action of the torus
element `diag (2 ^ x i)`, and the zero term along `L` sends `f` to the mean of `θ (ϱ z f)` over the
maps `z : S → T` vanishing on `L`, adelic modulo rational. -/
lemma New.SiegelWeil.tendsto_zeroTerm_of_notMem (hm : card m ≠ 0) {L : Lagrangian S} {ι : p}
    (hL_notMem : P.k.col ι ∉ L.val) {C : Set (𝒮 (S.hom T))} {R : ℝ}
    (h_norm_le : ∀ f ∈ C, ‖f‖ ≤ R) :
    Tendsto (fun z : (p → ℕ) × C ↦ Lagrangian.zeroTerm T L (normalisedTorus T P z.1 z.2))
      (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds 0) := by
  -- Write `L = k' E^r` and extend `l'* J` from `L` to a rational `Y` that kills column `ι` of `k`.
  obtain ⟨⟨r, P'⟩, rfl⟩ : { P : (r : ℕ) × CompleteSplitting S (Fin r) // P.snd.lagrangian = L } :=
    L.completeSplitting
  obtain ⟨Y, hY, hYι⟩ : ∃ Y : Matrix (Fin r) n E,
      (∀ v ∈ P'.lagrangian.val, Y *ᵥ v = (P'.lᴴ * S.J) *ᵥ v) ∧ Y *ᵥ P.k.col ι = 0 := by
    obtain ⟨φ, hφ, hφι⟩ :=
      ((P'.lᴴ * S.J).toLin'.domRestrict P'.lagrangian.val).exists_extend_of_notMem hL_notMem 0
    exact ⟨LinearMap.toMatrix' φ, fun v hv ↦ by simpa using LinearMap.congr_fun hφ ⟨v, hv⟩,
      by simpa using hφι⟩
  have hYk : Y * P'.k = 1 :=
    ext_iff_mulVec.mpr fun v ↦ by simpa [← Matrix.mul_assoc] using hY _ ⟨v, rfl⟩
  have h_left_inv : Y.map (toAdele : E → 𝔸 E) * (S.x : Matrix n n (𝔸 E)) * kAdelic P' = 1 := by
    simp [kAdelic, ← Matrix.mul_assoc, ← Matrix.map_mul, hYk]
  obtain ⟨c, hc⟩ := exists_zeroTerm_normalisedTorus_le T P P' (Y.map toAdele * S.x.val) h_left_inv
    (isCompact_singleton (x := 1))
  -- Column `ι` of `Y k` vanishes, so the exponent `x ι` may be replaced by `0`.
  have hYkι (i : Fin r) : (Y * P.k) i ι = 0 := congrFun hYι i
  have bound (x : p → ℕ) (f : 𝒮 (S.hom T)) :
      ‖Lagrangian.zeroTerm T P'.lagrangian (normalisedTorus T P x f)‖ ≤
        c * ‖f‖ / ((2 ^ Core.numInfPlaces E) ^ x ι) ^ card m := by
    let u : p → ℕ := indicator {ι}ᶜ x
    -- `Z` applies `Y`, a left inverse of the frame of `P'`, to the columns of the frame of `P`.
    let Z : Matrix (Fin r) p (𝔸 E) :=
      Y.map toAdele * S.x.val * G.adeleMatrix (1 : G E s) * kAdelic P
    have h_same : Z * (dyadicDiag (x ·) : GL p (𝔸 E)).val =
        Z * (dyadicDiag (u ·) : GL p (𝔸 E)).val := by
      simp [Z, u, indicator, kAdelic, dyadicDiag, ← ext_iff, ← Matrix.mul_assoc, ← Matrix.map_mul,
        apply_ite, hYkι]
    have h_exp : ∑ i : p, (u i : ℤ) - ∑ i : p, (x i : ℤ) = -(x ι : ℤ) := by
      simp [u, indicator, ← Finset.sum_sub_distrib, apply_ite, ite_sub]
    simpa [h_exp, div_eq_mul_inv, Prod.mk_one_one] using hc 1 rfl x u h_same f
  refine squeeze_zero_norm (fun z ↦ (bound z.1 z.2).trans (by grw [h_norm_le _ z.2.prop])) ?_
  have h_grow : Tendsto (fun z : (p → ℕ) × C ↦ (((2 : ℝ) ^ Core.numInfPlaces E) ^ z.1 ι) ^ card m)
      (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) atTop :=
    (tendsto_pow_atTop hm).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (mod_cast by simp)).comp tendsto_comap)
  exact h_grow.const_div_atTop _

/-- Let `ℓ` be a continuous linear functional on `𝒮 (S.hom T)` that is invariant under the rational
points of `S`. Suppose that `ℓ (normalisedTorus T P x f)` tends to `0` as any `x ι → ∞`, uniformly
for `f` in compact sets, and that the zero terms are absolutely summable over the Lagrangians of
`S`. Then for each `f`, `‖ℓ (ω(g) f)‖` exceeds `∑' L, ‖zeroTerm L (ω(g) vacElem)‖` by at most a
constant independent of `g`. Here `ω(g)` is `splitWeil S T (g, 1)`, `vacElem` is the vacuum vector
of `𝒮`, `normalisedTorus T P x` is the normalised action of the torus element `diag (2 ^ x i)`, and
the zero term along a Lagrangian `L` sends `f` to the mean of `θ (ϱ z f)` over the maps `z : S → T`
vanishing on `L`, adelic modulo rational. -/
lemma New.SiegelWeil.bddAbove_norm_sub_tsum_norm_zeroTerm {ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ}
    (h_inv : ∀ (γ : U S.J) (f : 𝒮 (S.hom T)), ℓ (splitWeil S T (S.ratEmbed γ, 1) f) = ℓ f)
    (h_lim : ∀ C : Set (𝒮 (S.hom T)), IsCompact C → ∀ ι : p,
      Tendsto (fun z : (p → ℕ) × C ↦ ℓ (normalisedTorus T P z.1 z.2))
        (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds 0))
    (h_summable : ∀ f : 𝒮 (S.hom T),
      Summable fun L : Lagrangian S ↦ ‖Lagrangian.zeroTerm T L f‖)
    (f : 𝒮 (S.hom T)) :
    BddAbove
      (range fun g : G E s ↦
        ‖ℓ (splitWeil S T (g, 1) f)‖ -
          ∑' L : Lagrangian S,
            ‖Lagrangian.zeroTerm T L (splitWeil S T (g, 1) (vacElem (S.hom T)))‖) := by
  -- Write `g = γ a_x κ` with `κ` in a compact set (`exists_siegel_set`). The uniform limit settles
  -- all but finitely many `x`; for the others `a_x κ` ranges over a compact set.
  obtain ⟨Ω, hΩ, h_siegel⟩ := exists_siegel_set P
  -- `K` holds the translates of `f` by `κ ∈ Ω`, divided by the size `vacSize κ > 0` of the zero
  -- term of the translated vacuum.
  let vacSize (κ : G E s) : ℝ := ‖P.lagrangian.zeroTerm T (splitWeil S T (κ, 1) (vacElem _))‖
  let K : Set (𝒮 (S.hom T)) := (fun κ ↦ (vacSize κ)⁻¹ • splitWeil S T (κ, 1) f) '' Ω
  have h_vacSize : Continuous fun κ : G E s ↦ (vacSize κ)⁻¹ :=
    .inv₀ (by fun_prop) fun κ ↦ (norm_zeroTerm_vacElem_pos T P κ).ne'
  have hK : IsCompact K := hΩ.image (by fun_prop)
  let bad : Set (p → ℕ) := {x | ∃ v ∈ K, 1 < ‖ℓ (normalisedTorus T P x v)‖}
  have h_fin : bad.Finite := by
    -- For each `ι` the norm is at most `1` for large `x ι`, so each coordinate of a bad `x` lies
    -- in a finite set.
    have h_ev (ι : p) : ∀ᶠ j : ℕ in cofinite,
        ∀ z : (p → ℕ) × K, z.1 ι = j → ‖ℓ (normalisedTorus T P z.1 z.2)‖ ≤ 1 :=
      Nat.cofinite_eq_atTop.le (eventually_comap.mp
        ((h_lim K hK ι).norm.eventually_le_const (by simp)))
    exact (Finite.pi' h_ev).subset
      fun x ⟨v, hv, h_gt⟩ ι h_le ↦ h_gt.not_ge (h_le (x, ⟨v, hv⟩) rfl)
  let a (x : p → ℕ) : G E s := P.levi (dyadicDiag (x ·), 1)
  obtain ⟨B, hB₀, hB⟩ :
      ∃ B > (0 : ℝ),
        ∀ z ∈ (fun g : G E s ↦ ℓ (splitWeil S T (g, 1) f)) '' Set.image2 (· * ·) (a '' bad) Ω,
        ‖z‖ ≤ B :=
    (((h_fin.image a).isCompact.mul hΩ).image (by fun_prop)).isBounded.exists_pos_norm_le
  refine ⟨B, forall_mem_range.mpr fun g ↦ sub_le_iff_le_add'.mpr ?_⟩
  obtain ⟨γ, x, κ, hκ, rfl⟩ := h_siegel g
  -- `ℓ` does not see `γ`, which moves the zero term along each `L` to that along `σ L`.
  obtain ⟨σ, hσ⟩ :
      ∃ σ : Lagrangian S ≃ { L : Lagrangian S // colSpan (isometrySplitting γ).k ≤ L },
        ∀ (L : Lagrangian S) (f : 𝒮 (S.hom T)),
        Lagrangian.zeroTerm T (σ L) f = Lagrangian.zeroTerm T L (Splitting.zeroTerm f) :=
    exists_lagrangian_equiv_containing T (isometrySplitting γ)
  rw [mul_assoc, ← Prod.mk_one_mul_mk_one, ← rep_apply_apply, h_inv]
  by_cases hx : x ∈ bad
  · exact le_add_of_nonneg_of_le (by positivity)
      (hB _ (mem_image_of_mem _ (mul_mem_mul (mem_image_of_mem a hx) hκ)))
  have h_small : ‖ℓ (normalisedTorus T P x ((vacSize κ)⁻¹ • splitWeil S T (κ, 1) f))‖ ≤ 1 :=
    not_lt.1 fun h_gt ↦ hx ⟨_, mem_image_of_mem _ hκ, h_gt⟩
  -- Keep only the term of `σ P.lagrangian`; the torus scales it by the factor that normalises
  -- `normalisedTorus`.
  let v : 𝒮 (S.hom T) := splitWeil S T ((S.ratEmbed γ, 1) * (a x * κ, 1)) (vacElem (S.hom T))
  have h_term :
      ‖ℓ (splitWeil S T (a x * κ, 1) f)‖ ≤ ‖Lagrangian.zeroTerm T (σ P.lagrangian).val v‖ := by
    simpa [v, a, vacSize, hσ, zeroTerm_isometrySplitting, normalisedTorus,
      norm_zeroTerm_parabolic_mul (actsOnFrame_levi ..), rep_apply_apply, field,
      div_le_iff₀ (norm_zeroTerm_vacElem_pos ..), mul_assoc, ideleAbs_det_dyadicDiag_natCast,
      Real.sqrt_sq_eq_abs] using h_small
  exact (h_term.trans ((h_summable v).le_tsum _ fun L _ ↦ norm_nonneg _)).trans
    (le_add_of_nonneg_right hB₀.le)

/-- Let `D₁` split off the isotropic line spanned by the column `ι` of `P.k`. The Lagrangians of the
complement `S₁` correspond to the Lagrangians of `S` through that line, and the zero term along the
image of `L` is the zero term along `L` taken after the zero term along the line. -/
lemma New.SiegelWeil.exists_lagrangian_equiv_col_mem
    {n₁ : Type} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {S₁ : Space E n₁ s₁} {ι : p}
    (D₁ : S.Splitting S₁ Unit) (hk : D₁.k = replicateCol Unit fun i : n ↦ P.k i ι) :
    ∃ σ : Lagrangian S₁ ≃ {L : Lagrangian S // P.k.col ι ∈ L.val},
      ∀ (L : Lagrangian S₁) (f : 𝒮 (S.hom T)),
        Lagrangian.zeroTerm T (σ L).val f =
          Lagrangian.zeroTerm T L ((D₁.homSource T).zeroTerm f) := by
  obtain ⟨τ, hτ⟩ := exists_lagrangian_equiv_containing T D₁
  refine ⟨τ.trans (.subtypeEquivRight fun L ↦ ?_), hτ⟩
  -- The span of a single column lies in `L` exactly when the column does.
  have h_col : D₁.k.col PUnit.unit = P.k.col ι := congrArg (·.col PUnit.unit) hk
  simp [range_mulVecLin, range_unique, h_col]

/-- The induction step of the Siegel–Weil formula. In Weil's range, let `D₁` split off the line
spanned by the column `ι` of `P.k`, let the zero terms of `S` be summable and theta integrable, and
let the formula hold for the complement `S₁`. Then the difference of the two sides of the formula
for `S` at `normalisedTorus T P x f` tends to `0` as `x ι → ∞`, uniformly for `f` in a compact
set. Here Weil's range means `2 * card p < card m`, `θ` is the theta functional on the test
functions and `splitWeil` is the Weil representation of the pair of unitary groups. -/
lemma New.SiegelWeil.tendsto_tsum_zeroTerm_sub_integral_theta (hm : 2 * card p < card m)
    (h_summable : ∀ f : 𝒮 (S.hom T), Summable fun L : Lagrangian S ↦ Lagrangian.zeroTerm T L f)
    (h_int : ∀ f : 𝒮 (S.hom T),
      Integrable (fun h : G E t ↦ θ (S.hom T) (splitWeil S T (1, h) f)) T.quotMeasure)
    {n₁ : Type} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {S₁ : Space E n₁ s₁} {ι : p}
    (D₁ : S.Splitting S₁ Unit) (hk : D₁.k = replicateCol Unit fun i : n ↦ P.k i ι)
    (h_formula : ∀ f : 𝒮 (S₁.hom T),
      Integrable (fun h : G E t ↦ θ (S₁.hom T) (splitWeil S₁ T (1, h) f)) T.quotMeasure ∧
      ∫ h : G E t, θ (S₁.hom T) (splitWeil S₁ T (1, h) f) ∂T.quotMeasure =
        T.quotMeasure.real univ * ∑' L : Lagrangian S₁, Lagrangian.zeroTerm T L f)
    {C : Set (𝒮 (S.hom T))} (hC : IsCompact C) :
    Tendsto
      (fun z : (p → ℕ) × C ↦
        T.quotMeasure.real univ *
            ∑' L : Lagrangian S, Lagrangian.zeroTerm T L (normalisedTorus T P z.1 z.2) -
          ∫ h : G E t, θ (S.hom T) (splitWeil S T (1, h) (normalisedTorus T P z.1 z.2))
            ∂T.quotMeasure)
      (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds 0) := by
  -- The terms through the line give theta of `S₁` by the formula; those off the line tend to `0`.
  obtain ⟨σ, hσ⟩ := exists_lagrangian_equiv_col_mem T P D₁ hk
  let A : Set (Lagrangian S) := {L | P.k.col ι ∈ L.val}
  have h_on (g : 𝒮 (S.hom T)) :
      (T.quotMeasure.real univ : ℂ) * ∑' L : A, Lagrangian.zeroTerm T L.val g =
        ∫ h : G E t, θ (S₁.hom T) (splitWeil S₁ T (1, h) ((D₁.homSource T).zeroTerm g))
          ∂T.quotMeasure := by
    rw [(h_formula _).2]
    exact congrArg _ ((σ.tsum_eq _).symm.trans (tsum_congr (hσ · g)))
  have h_split (g : 𝒮 (S.hom T)) :
      T.quotMeasure.real univ * ∑' L : Lagrangian S, Lagrangian.zeroTerm T L g -
          ∫ h : G E t, θ (S.hom T) (splitWeil S T (1, h) g) ∂T.quotMeasure =
        ∫ h : G E t, (θ (S₁.hom T) (splitWeil S₁ T (1, h) ((D₁.homSource T).zeroTerm g)) -
            θ (S.hom T) (splitWeil S T (1, h) g)) ∂T.quotMeasure +
          T.quotMeasure.real univ * ∑' L : ↑Aᶜ, Lagrangian.zeroTerm T L.val g := by
    rw [integral_sub (h_formula _).1 (h_int g), ← h_on,
      ← (h_summable g).tsum_subtype_add_tsum_subtype_compl A]
    ring
  -- The terms off the line tend to `0` one by one, and are dominated by `b L * R`.
  obtain ⟨b, hb, h_term⟩ := exists_summable_zeroTerm_bound T P hm
  obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
  have h_off : Tendsto
      (fun z : (p → ℕ) × C ↦
        ∑' L : ↑Aᶜ, Lagrangian.zeroTerm T L.val (normalisedTorus T P z.1 z.2))
      (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds (∑' _ : ↑Aᶜ, 0)) :=
    tendsto_tsum_of_dominated_convergence ((hb.mul_right R).subtype _)
      (fun L ↦ tendsto_zeroTerm_of_notMem T P hm.ne_bot L.prop hR) (.of_forall fun z L ↦
        ((Lagrangian.zeroTerm T L.val).comp (normalisedTorus T P z.1)).le_of_opNorm_le_of_le
          (h_term z.1 L) (hR _ z.2.prop))
  simpa [h_split, -theta_apply] using
    (tendsto_integral_theta_zeroTerm_sub T P hm D₁ hk hC).add
      (h_off.const_mul (T.quotMeasure.real univ : ℂ))

/-- If `T` has rank greater than `2 p`, the theta function `h ↦ θ (ω(1, h) f)` is integrable over
the quotient `[U(T)]` for every test function `f`, where `ω` is `splitWeil S T`. -/
lemma New.SiegelWeil.integrable_theta_splitWeil (P : SiegelWeil.CompleteSplitting S p)
    (hm : 2 * card p < card m) (f : 𝒮 (S.hom T)) :
    Integrable (fun h : G E t ↦ θ (S.hom T) (splitWeil S T (1, h) f)) T.quotMeasure := by
  -- It is dominated by `N h * ‖f‖ₑ`: this is `theta_normalisedTorus_le` at `x = 0`.
  obtain ⟨N, mN, hN, h_theta⟩ := theta_normalisedTorus_le T P hm
  refine ⟨by fun_prop, ?_⟩
  calc ∫⁻ h, ‖θ _ (splitWeil S T (1, h) f)‖ₑ ∂T.quotMeasure ≤ ∫⁻ h, N h * ‖f‖ₑ ∂T.quotMeasure :=
      lintegral_mono fun h ↦ by simpa [normalisedTorus_zero, -theta_apply] using h_theta h 0 f
    _ < ⊤ := (lintegral_mul_const _ mN).trans_lt (by finiteness)

/-- The Siegel–Weil formula in Weil's range. Let `S` be split into `p` hyperbolic planes and let `T`
have rank greater than `2 p`. Then the operator norms of the zero terms along the Lagrangians `L` of
`S` are summable. Moreover, for every `f` the function `h ↦ θ (ω(1, h) f)` is integrable for the
measure `T.quotMeasure` of the quotient `[U(T)]`, and its mean (integral divided by total mass)
equals the sum of the zero terms of `f`, that is, the Eisenstein series at `f`. Here `ω` is the Weil
representation `splitWeil S T`, `𝒮 (S.hom T)` is the space of test functions on which it acts, and
the zero term of `f` along `L` is the value of `f` at `0` in the Schrödinger model of a splitting
whose isotropic frame spans `L`. An integrable majorant of theta that is uniform in `f` is given by
`New.SiegelWeil.theta_normalisedTorus_le`.

The pairs are unimodular over a CM field with `WeilData`, and the test functions are taken in `𝒮`
rather than among Schwartz–Bruhat functions. -/
theorem New.SiegelWeil.siegel_weil (P : SiegelWeil.CompleteSplitting S p)
    (hm : 2 * card p < card m) :
    (Summable fun L : Lagrangian S ↦ ‖Lagrangian.zeroTerm T L‖) ∧
    ∀ f : 𝒮 (S.hom T),
      Integrable (fun h : G E t ↦ θ (S.hom T) (splitWeil S T (1, h) f)) T.quotMeasure ∧
      ∫ h : G E t, θ (S.hom T) (splitWeil S T (1, h) f) ∂T.quotMeasure =
        T.quotMeasure.real univ * ∑' L : Lagrangian S, Lagrangian.zeroTerm T L f := by
  classical
  -- Let `ℓ` be the volume times the sum of the zero terms minus the integral of theta. By
  -- induction on `card n`, `ℓ` tends to `0` along the torus, so it is small in the cusp and
  -- `eq_zero_of_le_tsum_zeroTerm` gives `ℓ = 0`.
  induction h_card : card n using Nat.strongRec generalizing n p with | _ d IH =>
  -- The zero terms of `normalisedTorus T P x` have norm at most `b L` with `b` summable; at
  -- `x = 0` this gives summability.
  obtain ⟨b, hb, h_term⟩ := exists_summable_zeroTerm_bound T P hm
  have h_int := integrable_theta_splitWeil T P hm
  have hs : Summable fun L : Lagrangian S ↦ ‖Lagrangian.zeroTerm T L‖ :=
    hb.of_nonneg_of_le (fun L ↦ norm_nonneg _) fun L ↦ by
      simpa [ContinuousLinearMap.one_def] using h_term 0 L
  have h_sum (f : 𝒮 (S.hom T)) : HasSum (fun L : Lagrangian S ↦ Lagrangian.zeroTerm T L f)
      ((∑' L : Lagrangian S, Lagrangian.zeroTerm T L) f) := hs.of_norm.hasSum.mapL (.apply ℂ _ f)
  let ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ :=
    T.quotMeasure.real univ • ∑' L : Lagrangian S,
      Lagrangian.zeroTerm T L - strongIntegral T.quotMeasure fun h ↦ θ _ ∘L splitWeil S T (1, h)
  have hℓ (f : 𝒮 (S.hom T)) :
      ℓ f = T.quotMeasure.real univ * ∑' L : Lagrangian S, Lagrangian.zeroTerm T L f -
        ∫ h : G E t, θ _ (splitWeil S T (1, h) f) ∂T.quotMeasure := by
    rw [(h_sum f).tsum_eq]
    simp [ℓ, strongIntegral_apply T.quotMeasure (fun h ↦ θ _ ∘L splitWeil S T (1, h)) h_int,
      -theta_apply]
  refine ⟨hs, fun f ↦ ⟨h_int f, ?_⟩⟩
  cases isEmpty_or_nonempty n
  · -- For `S = 0` there is one Lagrangian, and theta is its zero term.
    simp [Lagrangian.zeroTerm, mixedValue, Splitting.zeroTerm_apply, pairWeil, eq_one (G.onHom _),
      eq_zero (_ + _), sum_subsingleton _ P.lagrangian]
  have h_lim (C : Set (𝒮 (S.hom T))) (hC : IsCompact C) (ι : p) :
      Tendsto (fun z : (p → ℕ) × C ↦ ℓ (normalisedTorus T P z.1 z.2))
        (atTop.comap fun z : (p → ℕ) × C ↦ z.1 ι) (nhds 0) := by
    -- Split off the line spanned by the column `ι`. Its complement `S₁` has a Lagrangian, hence a
    -- complete splitting, and the formula holds for it by induction.
    let k : Matrix n Unit E := replicateCol Unit fun i : n ↦ P.k i ι
    have hk_ne : (fun i : n ↦ P.k i ι) ≠ 0 := fun h_zero ↦ by
      simpa [funext_iff.mp h_zero] using exists_mul_k_apply_ne_zero P 1 ι
    have hk_isotropic : kᴴ * S.J * k = 0 :=
      congrArg (fun M : Matrix p p E ↦ M.submatrix (fun _ : Unit ↦ ι) fun _ : Unit ↦ ι) P.gram_kk
    obtain ⟨n₁, s₁, S₁, D₁, hk⟩ := S.exists_splitting (HasLeftInv.of_ne_zero hk_ne) hk_isotropic
    obtain ⟨σ, -⟩ := exists_lagrangian_equiv_col_mem T P D₁ hk
    let L₁ := σ.symm ⟨P.lagrangian, Pi.single ι 1, mulVec_single_one P.k ι⟩
    have P₁ : CompleteSplitting S₁ (Fin L₁.numPlanes) := L₁.chosenSplitting
    obtain ⟨-, ih⟩ := IH _ (by simp [← h_card, D₁.card_eq]) P₁
      (by linarith [P.card_eq, P₁.card_eq, D₁.card_eq]) rfl
    simpa only [hℓ] using tendsto_tsum_zeroTerm_sub_integral_theta T P hm
      (fun g ↦ (h_sum g).summable) h_int D₁ hk ih hC
  -- `ℓ` is invariant under `U(T)(𝔸)` and under the rational points of `S`.
  have h_invT (h : G E t) (g : 𝒮 (S.hom T)) : ℓ (splitWeil S T (1, h) g) = ℓ g := by
    simpa [hℓ, Lagrangian.zeroTerm, mixedValue_splitWeil] using!
      Exchange.thetaIntegral_pairWeil (S := S) (T := T) (1, h) 1
  have h_invS (γ : U S.J) (g : 𝒮 (S.hom T)) :
      ℓ (splitWeil S T (S.ratEmbed γ, 1) g) = ℓ g := by
    obtain ⟨σ, hσ⟩ := exists_lagrangian_equiv_containing T (isometrySplitting γ)
    have h_aut (h : G E t) :
        θ _ (splitWeil S T (S.ratEmbed γ, h) g) = θ _ (splitWeil S T (1, h) g) := by
      simpa only [mul_one] using (pairThetaKer ..).theta_rat_mul _ ⟨γ, rfl⟩ 1
    rw [hℓ, ← (σ.trans (.subtypeUnivEquiv (by simp [isometrySplitting, colSpan]))).tsum_eq]
    simp [hℓ, hσ, zeroTerm_isometrySplitting, rep_apply_apply, h_aut, -theta_apply, Prod.mk_one_one]
  rw [eq_comm, ← sub_eq_zero, ← hℓ]
  exact eq_zero_of_le_tsum_zeroTerm (by simp [P.card_eq]) hm h_invT (fun g ↦ (h_sum g).summable)
    (bddAbove_norm_sub_tsum_norm_zeroTerm T P h_invS h_lim fun g ↦ (h_sum g).summable.norm)

end SiegelWeilFormula

end GrhPort0

-- Lib.ClassField.HeckeCharacter.SplittingCharacters
section GrhPort1

/-!
# Splitting characters

Here a pair of spaces is indexed by two characters `ν_S`, `ν_T` of `[U(1)]`; one can also use
splitting characters `χ_S`, `χ_T`. The two descriptions agree: `ν ↦ ν.spaceChar k`, the Hecke
character `y ↦ ν(y / ȳ) υ(y)⁻ᵏ` (with `υ` the splitting character from `WeilData`), is a bijection
onto the splitting characters of rank `k` (`HeckeChar.isSplitting_iff`). Here `divStar` is the map
`y ↦ y / ȳ` from the ideles onto the norm-one ideles `unitary (𝔸 E)`. The file also gives the rules
for products, inverses and hyperbolic planes, the character of `[U(1)]` that gives the power of `υ`
by minus the signature of a space, and the splitting characters of a pair with one character.

## Relation to the literature

Known result: splitting characters of a CM extension, described through Hilbert's Theorem 90.
Source: Harris–Kudla–Sweet (1996), §1.
-/

noncomputable section

namespace New

open WeilData Fintype

variable {E : Type} [Field E] [CMType E]

lemma divStar_eq_iff {y : (𝔸 E)ˣ} {u : unitary (𝔸 E)} :
    divStar y = u ↔ (y : 𝔸 E) = u * star (y : 𝔸 E) := by
  rw [Subtype.ext_iff, coe_divStar]
  exact Units.mul_inv_eq_iff_eq_mul (star y)

lemma divStar_eq_one_iff {x : (𝔸 E)ˣ} : divStar x = 1 ↔ star x = x := by
  rw [divStar_eq_iff, OneMemClass.coe_one, one_mul, Units.ext_iff, eq_comm, Units.coe_star]

variable [WeilData E]

/-- A Hecke character `ξ` that is trivial on the ideles of the totally real subfield, that is, on
the ideles fixed by conjugation, is a base change from `[U(1)]`: `ξ(y) = ν(y / ȳ)` for a character
`ν` of `[U(1)]`. -/
theorem HeckeChar.exists_baseChange_eq {ξ : HeckeChar E}
    (h_fixed : ∀ x : (𝔸 E)ˣ, star x = x → ξ.val x = 1) : ∃ ν : AutChar E, ν.baseChange = ξ := by
  -- The character descends along `f : y ↦ y / ȳ`, which is a quotient map by the open mapping
  -- theorem; the descended character is trivial on the points of `E` by Hilbert's Theorem 90.
  let f : (𝔸 E)ˣ →* unitary (𝔸 E) := (divStar : (𝔸 E)ˣ →ₜ* unitary (𝔸 E)).toMonoidHom
  have f_cont : Continuous f := (divStar : (𝔸 E)ˣ →ₜ* unitary (𝔸 E)).continuous_toFun
  have : SecondCountableTopology (𝔸 E)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  have : SecondCountableTopology (𝔸 E)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  have : LocallyCompactSpace (unitary (𝔸 E)) :=
    isClosed_unitary.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have f_quot : Topology.IsQuotientMap f :=
    (f.isOpenMap_of_sigmaCompact divStar_surjective f_cont).isQuotientMap f_cont divStar_surjective
  have h_ker : f.ker ≤ ξ.val.toMonoidHom.ker := fun x hx ↦ h_fixed x (divStar_eq_one_iff.mp hx)
  let ν : unitary (𝔸 E) →* Circle :=
    f.liftOfSurjective divStar_surjective ⟨ξ.val.toMonoidHom, h_ker⟩
  have ν_f (x : (𝔸 E)ˣ) : ν (f x) = ξ.val x :=
    f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv divStar_surjective) _ x
  have ν_cont : Continuous ν :=
    f_quot.continuous_iff.mpr (ξ.val.continuous_toFun.congr fun x ↦ (ν_f x).symm)
  -- A point `a` of `E` of norm one is `b / b̄` with `b ∈ Eˣ`, so its image `u` has
  -- `ν u = ξ(b) = 1`.
  have ν_eq_one (u : unitary (𝔸 E)) (a : E) (ha : toAdele a = (u : 𝔸 E)) : ν u = 1 := by
    have norm_a : a * star a = 1 := (toAdele (E := E)).injective <| by
      rw [map_mul, ← star_toAdele, ha, map_one]
      exact Unitary.coe_mul_star_self u
    obtain ⟨b, hb_ne, hb_eq⟩ := exists_eq_mul_star j_ne_zero star_j norm_a
    let y : (𝔸 E)ˣ := (Units.mk0 b hb_ne).map (toAdele (E := E)).toMonoidHom
    have f_y : f y = u := by
      refine divStar_eq_iff.mpr ?_
      show toAdele b = u * star (toAdele b)
      rw [← ha, star_toAdele, ← map_mul, ← hb_eq]
    rw [← f_y, ν_f, ξ.prop y ⟨b, rfl⟩]
  refine ⟨⟨⟨ν, ν_cont⟩, fun u ⟨a, ha⟩ ↦ ν_eq_one u a ha⟩, Subtype.ext ?_⟩
  ext x : 1
  exact ν_f x

/-- A Hecke character is a base change from `[U(1)]` if and only if it is trivial on the ideles
fixed by conjugation. -/
theorem HeckeChar.exists_baseChange_iff {ξ : HeckeChar E} :
    (∃ ν : AutChar E, ν.baseChange = ξ) ↔ ∀ x : (𝔸 E)ˣ, star x = x → ξ.val x = 1 := by
  refine ⟨?_, exists_baseChange_eq⟩
  rintro ⟨ν, rfl⟩ x hx
  show ν.val (divStar x) = 1
  rw [divStar_eq_one_iff.mpr hx, map_one]

/-- A splitting character for a space of rank `k`: a Hecke character whose restriction to the ideles
of the totally real subfield (the ideles fixed by conjugation) is that of `υ ^ k`. Classically this
restriction is `η ^ k`, with `η` the quadratic character of the CM extension; here we use only that
the restriction of `υ` has order at most two. -/
def HeckeChar.IsSplitting (χ : HeckeChar E) (k : ℕ) : Prop :=
  ∀ x : (𝔸 E)ˣ, star x = x → χ.val x = υ.val x ^ k

namespace AutChar

variable {ν ν' : AutChar E} {χ : HeckeChar E} {k l : ℕ}

lemma spaceChar_eq_iff : ν.spaceChar k = χ ↔ ν.baseChange = χ * υ ^ k := by
  rw [spaceChar, inv_pow, mul_inv_eq_iff_eq_mul]

/-- A Hecke character `χ` is a splitting character for rank `k` if and only if
`ν(y / ȳ) = χ(y) υ(y) ^ k` for exactly one character `ν` of `[U(1)]`. -/
theorem _root_.New.HeckeChar.isSplitting_iff :
    χ.IsSplitting k ↔ ∃! ν : AutChar E, ν.spaceChar k = χ := by
  -- Both sides say that `χ * υ ^ k` is trivial on the ideles fixed by conjugation, since `υ`
  -- takes values of order at most two there.
  have h_υ_inv (x : (𝔸 E)ˣ) (hx : star x = x) : (υ.val x)⁻¹ = υ.val x := by rw [← υ_star x, hx]
  have h_existsUnique_iff : (∃! ν : AutChar E, ν.spaceChar k = χ) ↔
      ∀ x : (𝔸 E)ˣ, star x = x → (χ * υ ^ k).val x = 1 := by
    simp only [spaceChar_eq_iff]
    rw [← baseChange_injective.mem_range_iff_existsUnique, Set.mem_range,
      HeckeChar.exists_baseChange_iff]
  rw [HeckeChar.IsSplitting, h_existsUnique_iff]
  refine forall₂_congr fun x hx ↦ ?_
  show χ.val x = υ.val x ^ k ↔ χ.val x * (υ.val ^ k) x = 1
  rw [ContinuousMonoidHom.pow_apply, mul_eq_one_iff_eq_inv, ← inv_pow, h_υ_inv x hx]

/-- The character `ν` of `[U(1)]` with `ν(y / ȳ) = χ(y) υ(y) ^ k`, for a splitting character `χ` of
rank `k`. The Weil representation `ω_{χ_S, χ_T}` is `pairWeil` at these characters for `χ_S` and
`χ_T`. -/
def _root_.New.HeckeChar.IsSplitting.autChar (h : χ.IsSplitting k) : AutChar E :=
  (HeckeChar.isSplitting_iff.mp h).choose

lemma spaceChar_autChar (h_split : χ.IsSplitting k) : h_split.autChar.spaceChar k = χ :=
  (HeckeChar.isSplitting_iff.mp h_split).choose_spec.left

/-- The splitting character of `ν * ν'` at rank `k + l` is the product of those of `ν` at rank `k`
and of `ν'` at rank `l`, as for an orthogonal sum of spaces. -/
lemma spaceChar_mul : (ν * ν').spaceChar (k + l) = ν.spaceChar k * ν'.spaceChar l := by
  rw [spaceChar, map_mul, pow_add, mul_mul_mul_comm, spaceChar, spaceChar]

/-- For a character `ν` of `[U(1)]` and `k : ℕ`, `ν.spaceChar k` is the Hecke character
x ↦ `ν (x / x̄) * υ x ^ (-k)` of `E`, where `υ` is the splitting character from `WeilData`.
Replacing `ν` by `ν⁻¹ * upsilonU1 ^ k`, where `upsilonU1` is the restriction of `υ` to the norm-one
ideles, inverts this rank-`k` Hecke character. -/
lemma spaceChar_inv_mul_upsilonU1_pow : (ν⁻¹ * upsilonU1 ^ k).spaceChar k = (ν.spaceChar k)⁻¹ := by
  simp only [spaceChar, map_mul, map_inv, map_pow, baseChange_upsilonU1, mul_inv]
  group

/-- Adding `l` hyperbolic planes, that is, raising the rank by `2 * l`, keeps the splitting
character if `ν` is multiplied by `upsilonU1 ^ l`. Here `ν.spaceChar k` is the Hecke character
`x ↦ ν (x / x̄) * υ x ^ (-k)` of `E`, where `υ` is the splitting character of the Weil data.
`upsilonU1` is the restriction of `υ` to the norm-one ideles. -/
lemma spaceChar_add_two_mul : (ν * upsilonU1 ^ l).spaceChar (k + 2 * l) = ν.spaceChar k := by
  simp only [spaceChar, map_mul, map_pow, baseChange_upsilonU1]
  group

/-- For signs `s : n → ℤˣ` of a space of rank `card n`, with `n₊ = negCount (-s)` signs `1` and
`n₋ = negCount s` signs `-1`, consider the standard character `stdChar s = upsilonU1 ^ n₋`, where
`upsilonU1` is the restriction to `U(1)` of the splitting character `υ` from `WeilData`. Its
rank-`card n` Hecke character `spaceChar` (x ↦ `stdChar s (x / x̄) * υ x ^ (-card n)`) is
`υ ^ (-(n₊ - n₋))`, the power of `υ` by minus the signature. -/
theorem spaceChar_stdChar {n : Type*} [Fintype n] (s : n → ℤˣ) :
    (stdChar s : AutChar E).spaceChar (card n) =
      υ ^ (-((Exchange.negCount (-s) : ℤ) - Exchange.negCount s)) := by
  -- `(υ ^ 2) ^ n₋ * υ⁻¹ ^ (n₊ + n₋) = υ ^ (n₋ - n₊)`
  rw [spaceChar, stdChar, map_pow, baseChange_upsilonU1, ← Exchange.negCount_neg_add s]
  group

/-- Let `E` be a CM field with Weil data, whose splitting character is `υ`. For a character `ν` of
`[U(1)]` and a finite type `n`, let `rankTwist ν n = ν · υ^⌊card n / 2⌋` (with `υ` restricted to
norm-one ideles). Its space character at rank `card n`, the Hecke character
`x ↦ (rankTwist ν n)(x / x̄) · υ(x)^(-card n)`, equals `ν.baseChange` if `card n` is even and
`ν.baseChange * υ⁻¹` if `card n` is odd. -/
theorem spaceChar_rankTwist_eq_ite (ν : AutChar E) (n : Type*) [Fintype n] :
    (rankTwist ν n).spaceChar (card n) =
      if Even (card n) then ν.baseChange else ν.baseChange * υ⁻¹ := by
  -- `rankTwist` adds `card n / 2` hyperbolic planes to a space of rank `card n % 2`.
  have h_mod_two : (rankTwist ν n).spaceChar (card n) = ν.spaceChar (card n % 2) := by
    rw [rankTwist, ← spaceChar_add_two_mul (ν := ν), Nat.mod_add_div]
  split_ifs with hn
  · rw [h_mod_two, Nat.even_iff.mp hn, spaceChar, pow_zero, mul_one]
  · rw [h_mod_two, Nat.not_even_iff.mp hn, spaceChar, pow_one]

/-- Let `E` be a CM field with Weil data, whose splitting character is `υ`. For a character `ν` of
`[U(1)]` and a finite type `n`, let `rankTwist ν⁻¹ n = ν⁻¹ · υ^⌊card n / 2⌋` (with `υ` restricted to
norm-one ideles). Its space character at rank `card n` is the Hecke character
`x ↦ (rankTwist ν⁻¹ n)(x / x̄) · υ(x)^(-card n)`. The inverse of that character equals
`ν.baseChange` if `card n` is even and `ν.baseChange * υ` if `card n` is odd. -/
theorem inv_spaceChar_rankTwist_inv (ν : AutChar E) (n : Type*) [Fintype n] :
    ((rankTwist ν⁻¹ n).spaceChar (card n))⁻¹ =
      if Even (card n) then ν.baseChange else ν.baseChange * υ := by
  rw [spaceChar_rankTwist_eq_ite, map_inv]
  split_ifs <;> simp [mul_comm]

end AutChar

end New

end

end GrhPort1

-- Lib.ClassField.HeckeCharacter.TameModulus
section GrhPort2

/-!
# Characters on determinants, local values and characters tame for a modulus

This file evaluates characters of U(1)(𝔸), the norm-one ideles of the CM field E, on determinants of
elements of K₀ = `New.stdLevel E n`. Here `New.stdLevel E n` is the stabiliser of the standard
lattice in the finite adelic unitary group `New.Gf E n`. A character of weight `e` and residue
characters `ψ` (`New.AutChar.HasWeight`) takes at `det k`, for `k` in K₀, the product of the `ψ w`
at the determinants of the reductions of `k`. Local values are read through `New.atPlaces P`, the
map to the components at the places of a finite set `P`, and through `New.Exchange.localChar P ξ k`,
the character `ξ |·| ^ (k / 2)` of the product of the completions at `P`. For a modulus 𝔪
(`New.Modulus`, an ideal of O_E prime to its conjugate), the reduction K₀ → GL_n(O_E/𝔪) is onto, and
a character tame for 𝔪 is given on determinants of K₀ by a character of O_E/𝔪.

## Main definitions and results

* `New.Exchange.SplitTameChar.character_detFin_eq_of_mem_stdLevel`,
  `New.Exchange.upsilonU1_detFin_eq_one_of_mem_stdLevel`: on determinants of `stdLevel E n`, a tame
  character is its local character at the ramified places, and `New.WeilData.upsilonU1` is trivial.
* `New.Rows.exists_reductionGL_eq`, `New.Rows.liftMod`: reduction `New.Modulus.reductionGL` :
  K₀ → GL_n(O_E/𝔪) is onto, with lifts supported at the places dividing 𝔪 and their conjugates.
* `New.Modulus.charOfTamePart`: the character of O_E/𝔪 with given components at the residue fields.
* `New.Exchange.IsTameFor`, `New.Exchange.IsTameFor.apply_det`: ν is tame for 𝔪 with character χ;
  then ν(det k) = χ(det(k mod 𝔪)) for k in K₀.

Notions from other files:
* `New.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `New.Gf`: The finite adelic unitary group G_f: matrices g in GL_n(𝔸_f) with gᴴg = 1; K₀ = G_f ∩
  GL_n(Ô) is the stabiliser of the standard lattice.
* `New.G.det`: The determinant, from the adelic unitary group of signs s (pairs of an archimedean
  and a finite part) to the adeles x of E with x x̄ = 1.
* `New.Exchange.SplitTameChar.semilocalChar`: The character t ↦ ν(t/t̄) of ∏_{w∈S} E_w, t read as an
  idele supported on S, extended by 0 to non-invertible elements.

## Relation to the literature

Known; see `Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

noncomputable section

/-! ## Characters of given weight on determinants of integral unitary points -/

namespace New.AutChar.HasWeight

open Matrix Prod IsIntMatrix

variable {E n : Type _} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {μ : AutChar E} {e : NumberField.InfinitePlace E → ℤ}
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {s : n → ℤˣ}

/-- Let `μ` have weight `e` and tame part `ψ` (`μ.HasWeight e ψ`, with `ψ u` a character of the
residue field at `u`), and let `ψ` be trivial outside the distinct places `w i`. Then for `k` in the
stabiliser `K₀ = stdLevel E n` of the standard lattice, `μ (det k) = ∏ i, ψ (w i) (det (k mod w
i))`, where `detFin s k` is the determinant of `k` as a norm-one adele. -/
lemma apply_det_eq_prod (h : μ.HasWeight e ψ) {ι : Type*} [Fintype ι] {w : ι → FinPlace E}
    (hw : w.Injective) (hψ : ∀ u : FinPlace E, u ∉ Set.range w → ψ u = 1) (k : stdLevel E n) :
    μ.val (detFin s k.val) = ∏ i : ι, ψ (w i) (stdLevel.reduceAt (w i) k).val.det := by
  -- Reduction modulo a place is a ring homomorphism on `Ô E`, so it commutes with `det`.
  have h_red (u : FinPlace E) (h_int : ((G.adeleMatrix (s := s) (1, k.val)).map snd).det ∈ Ô E) :
      reduceAt u ⟨_, h_int⟩ = (stdLevel.reduceAt u k).val.det := by
    -- `convert!` matches `RingHom.map_det` across the coercions between `Ô E`, `𝔸f E` and the
    -- finite part of `(1, k)`; the remaining goal is the finite part of the determinant.
    convert! RingHom.map_det ..
    -- `simp` reduces both sides to the entries of `k`; they agree up to the coercion into `Ô E`.
    simp [det_apply']
    rfl
  -- `μ (det k)` is the archimedean part, which is `1`, times the tame product, which is a product
  -- over the places `w i` because `ψ` is trivial elsewhere.
  have hψ_map : ∀ u : FinPlace E, u ∉ Finset.univ.map ⟨w, hw⟩ → ψ u = 1 := by simpa using hψ
  have h_int : (detFin s k.val : 𝔸 E).snd ∈ Ô E := by simp [det_mem (mem_stdLevel.mp k.property)]
  rw [h.apply_eq _ h_int, finprod_tame_eq_prod_reduceU1 (u := detFin s k.val) hψ_map h_int]
  simp [reduceU1, h_red]

/-- A character `μ` with trivial tame part (`μ.HasWeight e 1`) is trivial on the determinant
`detFin s k` of every `k` in the stabiliser `stdLevel E n` of the standard lattice. -/
lemma apply_det_eq_one (h : μ.HasWeight e 1) {k : Gf E n} (hk : k ∈ stdLevel E n) :
    μ.val (detFin s k) = 1 := by
  -- The archimedean part of `det (1, k)` is `1`, and the tame part is trivial at every place.
  ext
  -- `↓` turns the tame product into a product over `∅` before simp unfolds it; without it
  -- `∏ᶠ w, 1 (reduceAt w (det k))` is left.
  simp [h.apply_eq, det_mem (mem_stdLevel.mp hk), ↓finprod_tame_eq_prod_reduceU1 (S := ∅)]

/-- Let `μ` have weight `e` and tame part `ψ`, trivial at the places of `A` and their conjugates.
Then `μ` is trivial on `det k` for every integral point `k` supported on `A` and its conjugate. -/
lemma apply_det_eq_one_of_supportedOn (h : μ.HasWeight e ψ) {A : Set (FinPlace E)}
    (hψ : ∀ w ∈ A.conjClosure, ψ w = 1) {k : Gf E n} (hk : k ∈ stdLevel E n ⊓ Gf.supportedOn n A) :
    μ.val (detFin s k) = 1 := by
  -- `μ (det k)` is a product over the places where `ψ` is not trivial, and there `k` is `1`.
  obtain ⟨k_int, k_supp⟩ := hk
  have : Fintype {w : FinPlace E | ψ w ≠ 1} := h.finite_ramification.fintype
  have h_red (w : FinPlace E) (hw : ψ w ≠ 1) : stdLevel.reduceAt w ⟨k, k_int⟩ = 1 := by
    obtain ⟨h_not, h_star_not⟩ : w ∉ A ∧ star w ∉ A := not_or.1 fun h_mem ↦ hw (hψ w h_mem)
    exact stdLevel.reduceAt_eq_one_of_atPlace (Gf.mem_supportedOn.1 k_supp w h_not h_star_not)
  have h_prod : (μ.val (detFin s k) : ℂ) =
      ∏ w : {w : FinPlace E | ψ w ≠ 1}, ψ w (stdLevel.reduceAt w.val ⟨k, k_int⟩).val.det :=
    h.apply_det_eq_prod Subtype.val_injective (by simp) ⟨k, k_int⟩
  exact Circle.ext (h_prod.trans (Finset.prod_eq_one fun w _ ↦ by simp [h_red w.val w.property]))

end New.AutChar.HasWeight

/-!
## Values of the local characters at determinants

* `New.Exchange.spaceChar_rankTwist`: in even rank the two twists by the splitting character cancel.
-/

namespace New.Exchange

open Matrix Fintype WeilData Gf Finset

variable {E : Type} [Field E] [CMType E] {n : Type _} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {P : Finset (FinPlace E)} {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ) {k : Gf E n}

/-- Given Weil data on E, `upsilonU1` is the restriction of its splitting character υ to the
norm-one ideles, a character of U(1)(𝔸) trivial on E, with trivial tame part. It is trivial on
`detFin s k`, the determinant of (1, k) in G, for every `k` in the stabiliser `stdLevel E n` of the
standard lattice Ô^n. -/
@[simp]
lemma upsilonU1_detFin_eq_one_of_mem_stdLevel [WeilData E] (hk : k ∈ stdLevel E n) :
    upsilonU1.val (detFin s k) = 1 :=
  upsilonU1_hasWeight.apply_det_eq_one hk

omit [DecidableEq n] in
/-- In even rank `n`, multiplying `ν` by `upsilonU1 ^ (n / 2)`, taking the base change and dividing
by `υ ^ n`, for the splitting character `υ`, gives the base change `ν.baseChange`, the character
t ↦ ν(t/t̄) of the ideles of E: the two twists by the splitting character cancel. -/
lemma spaceChar_rankTwist [WeilData E] {ν : AutChar E} (hn : 2 ∣ card n) :
    (rankTwist ν n).spaceChar (card n) = ν.baseChange := by
  rw [ν.spaceChar_rankTwist_eq_ite, ite_eq_left (even_iff_two_dvd.mpr hn)]

lemma atPlaces_eq_one_of_mem_trivialOn (hk : k ∈ Gf.trivialOn n P) : atPlaces P k = 1 := by
  -- The entries of `k` are those of `1` at every place of `P`, so are their components at `P`.
  have h_entry : ∀ w ∈ P, ∀ i j : n, (k.val.val i j) w = if i = j then 1 else 0 := by
    simpa [GeneralLinearGroup.ext_iff, atPlace, Matrix.one_apply] using hk
  ext i j w
  simp [atPlaces, evalPlaces, Matrix.one_apply, ite_apply, h_entry w.val w.property i j]

/-- The local character `localChar P ξ k` at the determinant of the components of `g` at `P` is
`ξ t * |t| ^ (k / 2)`, for the idele `t = detOn P g.val` that is `det g` at `P` and `1`
elsewhere. -/
@[simp]
lemma localChar_det (ξ : HeckeChar E) (k : ℤ) (g : Gf E n) :
    localChar P ξ k (atPlaces P g).val.det =
      ξ.val (detOn P g.val) * √(ideleAbs (detOn P g.val)) ^ k := by
  -- Both sides are products over the places `w` of `P` of `ξ (t w) * √‖t w‖ ^ k`, where `t w` is
  -- the idele with the component of the determinant of `g` at `w` and `1` elsewhere.
  let t (w : P) : (𝔸 E)ˣ := locFullIdele w.val (GeneralLinearGroup.det (atPlace w.val g))
  -- The inclusion of the circle into `ℂ` is multiplicative.
  have h_coe (s : Finset P) (f : P → Circle) : ((∏ w ∈ s, f w : Circle) : ℂ) = ∏ w ∈ s, (f w : ℂ) :=
    map_prod Circle.coeHom f s
  calc localChar P ξ k (atPlaces P g).val.det
    _ = ∏ w : P, (ξ.val (t w) * √(ideleAbs (t w)) ^ k : ℂ) := by
      rw [← GeneralLinearGroup.val_det_apply, localChar, MulChar.ofUnitHom_coe]
      simp [t, g.val.map_det, atPlaces, atPlace, ideleAbs_locFullIdele, prod_mul_distrib]
      -- The values of `ξ` agree factor by factor, by the definitions of `finPart` and
      -- `locFullIdele`.
      exact .inl rfl
    _ = ξ.val (∏ w, t w) * √(ideleAbs (∏ w, t w)) ^ k := by
      simp [t, h_coe, Real.sqrt_prod, ideleAbs_locFullIdele, prod_zpow, prod_mul_distrib]
    _ = _ := by rw [detOn_eq_prod, ← P.prod_coe_sort]

/-- Every invertible matrix over the product of the completions at the ramified places
`𝔠.ramifiedPlaces` is the family of components at `𝔠.ramifiedPlaces` of an element of the finite
adelic unitary group supported on `𝔠.ramifiedPlaces` and its conjugate
(`supportedOn n 𝔠.ramifiedPlaces`). -/
lemma SplitTameChar.exists_atPlaces_eq (g : GL n (LocProd 𝔠.ramifiedPlaces)) :
    ∃ k ∈ supportedOn n 𝔠.ramifiedPlaces, atPlaces 𝔠.ramifiedPlaces k = g := by
  -- Place the component `c w` of `g` at each `w ∈ 𝔠.ramifiedPlaces` by `ofSplitPlaces`.
  let c (w : 𝔠.ramifiedPlaces) : GL n (LocField w.val) := g.map (Pi.evalRingHom _ w)
  refine ⟨ofSplitPlaces 𝔠.star_notMem c, ofSplitPlaces_mem_supportedOn 𝔠.star_notMem c, ?_⟩
  ext i j w : 3
  -- At `w` the element `ofSplitPlaces c` has the component `c w`.
  exact congrArg (fun A : GL n (LocField w.val) ↦ A i j) (atPlace_ofSplitPlaces 𝔠.star_notMem c w)

/-- On the determinant of an integral finite point `k`, the character `𝔠.character` of the tame
character `𝔠` of weight `μ`, ramified at the finite set `𝔠.ramifiedPlaces` of split places, is the
local character `𝔠.semilocalChar` at the determinant of the components of `k` at
`𝔠.ramifiedPlaces`. -/
lemma SplitTameChar.character_detFin_eq_of_mem_stdLevel (hk : k ∈ stdLevel E n) :
    𝔠.character.val (detFin s k) = 𝔠.semilocalChar (atPlaces 𝔠.ramifiedPlaces k).val.det := by
  simp [character_apply_of_integral, IsIntMatrix.det_mem (mem_stdLevel.mp hk), RingHom.map_det,
    atPlaces]

end New.Exchange

/-! ## Reduction of K₀ modulo 𝔪 and characters tame for a modulus -/

namespace New

open Ideal MulChar NumberField stdLevel Rows Set Modulus Function AutChar Finset Subgroup

attribute [local instance low] Fintype.ofFinite

section

variable {E n : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {𝔪 : Modulus E} {a : 𝓞 E} (g : GL n 𝔪.ResidueRing) {H : Subgroup (GL n 𝔪.ResidueRing)}

/-! ### Reduction modulo 𝔪 -/

/-- Let `𝔪` be a modulus of the CM field `E`, that is, a nonzero ideal of O_E that no prime divides
together with its conjugate. Then every `g` in GL_n(O_E/𝔪) is the reduction modulo `𝔪` of some `k`
in K₀ = `stdLevel E n`, the stabiliser of Ô^n in the finite adelic unitary group `Gf`. Moreover `k`
can be chosen supported on the places dividing `𝔪` and their conjugates, meaning its component is 1
at every other place. -/
lemma Rows.exists_reductionGL_eq :
    ∃ k : stdLevel E n, k.val ∈ Gf.supportedOn n 𝔪.places ∧ 𝔪.reductionGL k = g := by
  -- Lift the entries of `g` to `Ô`. At each place dividing `𝔪` the component of the lift is
  -- invertible over the local integers; `ofSplitPlaces` glues these components to a unitary
  -- element.
  have h_lift (i j : n) : ∃ m : Ô E, 𝔪.reduction m = g i j := 𝔪.reduction_surjective (g i j)
  choose M hM using h_lift
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinPlace E), ↑S = 𝔪.places := 𝔪.places.toFinite.exists_finset_coe
  have h_split (w : FinPlace E) (hw : w ∈ S) : star w ∉ S :=
    fun hw' ↦ 𝔪.isConjDisjoint_places.le_compl_right (hS.le hw) (hS.le hw')
  let Mloc (w : S) : Matrix n n (LocInt w.val) :=
    fun i j ↦ ⟨(M i j).val w, mem_Ô.mp (M i j).property w⟩
  -- The residue of `Mloc w` is the invertible matrix `g` read modulo `w`.
  have h_unit (w : S) : IsUnit (Mloc w) := by
    refine isUnit_of_mapMatrix (IsLocalRing.residue _)
      ⟨g.map (modulusResidue 𝔪 (hS.le w.property)), ?_⟩
    -- Both sides are the residue at `w` of the entry `M i j`.
    have h_res (i j : n) :
        reduceAt w.val (M i j) = IsLocalRing.residue (LocInt w.val) (Mloc w i j) := rfl
    ext i j
    simp [← hM, h_res]
  let γ (w : S) : GL n (LocField w.val) := .map (LocInt w.val).subtype (h_unit w).unit
  -- `ofSplitPlaces` glues the local components `γ w`, which are integral, into an element of `K₀`.
  have h_int : ofSplitPlaces h_split γ ∈ stdLevel E n :=
    (ofSplitPlaces_mem_stdLevel h_split γ).mpr fun w ↦ ⟨(h_unit w).unit, rfl⟩
  refine ⟨⟨ofSplitPlaces h_split γ, h_int⟩, ?_, ?_⟩
  · simpa only [← hS] using ofSplitPlaces_mem_supportedOn h_split γ
  -- Reduction modulo `𝔪` only sees the components at `𝔪.places`, where the entries agree with `M`.
  have h_comp (i j : n) (w : FinPlace E) (hw : w ∈ 𝔪.places) :
      (ofSplitPlaces h_split γ).val.val i j w = (M i j).val w := by
    have h_at : (ofSplitPlaces h_split γ).atPlace w = γ ⟨w, hS.ge hw⟩ :=
      atPlace_ofSplitPlaces h_split γ ⟨w, hS.ge hw⟩
    exact congrArg (fun A : GL n (LocField w) ↦ A i j) h_at
  ext i j
  rw [← hM]
  exact reduction_congr 𝔪 (h_comp i j)

/-- A chosen lift of g ∈ GL_n(O_E/𝔪) to K₀, with component 1 outside the places dividing 𝔪 and their
conjugates. -/
def Rows.liftMod : stdLevel E n := (exists_reductionGL_eq g).choose

@[simp]
lemma Rows.reductionGL_liftMod : 𝔪.reductionGL (liftMod g) = g :=
  (exists_reductionGL_eq g).choose_spec.right

@[simp]
lemma Rows.reductionGL_surjective : Surjective (𝔪.reductionGL (n := n)) :=
  fun g ↦ ⟨liftMod g, reductionGL_liftMod g⟩

/-- The level cut out by a subgroup H of GL_n(O_E/𝔪): the elements of K_0 (`New.stdLevel`) whose
reduction modulo 𝔪 lies in H, as a subgroup of G_f. -/
abbrev Modulus.levelOfSubgroup (𝔪 : Modulus E) (H : Subgroup (GL n 𝔪.ResidueRing)) :
    Subgroup (Gf E n) :=
  (Subgroup.comap (reductionGL 𝔪) H).map (stdLevel E n).subtype

/-- If `a ∈ 𝔪`, the principal level of `a` (the elements of `K₀` congruent to `1` modulo `a`) lies
in the level `𝔪.levelOfSubgroup H` of every subgroup `H`. -/
lemma Modulus.principalLevel_le_levelOfSubgroup (ha : a ∈ 𝔪.ideal) :
    principalLevel n a ≤ 𝔪.levelOfSubgroup H := by
  -- An element of level `a` reduces to `1` modulo `𝔪`, because `a` reduces to `0`.
  intro k hk
  have hk_int : k ∈ stdLevel E n := hk.left
  have h_red : 𝔪.reduction (algebraMap (𝓞 E) (Ô E) a) = 0 := by simpa [← RingHom.mem_ker] using ha
  have h_one : 𝔪.reductionGL ⟨k, hk_int⟩ = 1 := map_eq_one_of_mem_principalLevel hk h_red
  exact ⟨⟨k, hk_int⟩, H.ker_le_comap _ h_one, rfl⟩

/-- `𝔪.levelOfSubgroup H` is a level: it lies in `K₀` and is open. -/
instance : IsLevel (𝔪.levelOfSubgroup H) where
  le := map_subtype_le _
  -- it contains the open principal level of the norm of `𝔪`
  isOpen := isOpen_mono (principalLevel_le_levelOfSubgroup 𝔪.ideal.absNorm_mem)
    (isOpen_principalLevel (by simp [ne_bot, absNorm_eq_zero_iff]))

/-- Let `𝔪` be a modulus of the CM field `E` and `H` a subgroup of `GL_n(O_E/𝔪)`. Let
`𝔪.levelOfSubgroup H` be the preimage of `H` under reduction mod `𝔪` inside `K₀ = stdLevel`, the
stabiliser G_f ∩ GL_n(Ô) of the standard lattice. Then the index of `𝔪.levelOfSubgroup H` in `K₀`
equals the index of `H` in `GL_n(O_E/𝔪)`. -/
lemma Modulus.stdLevelIndex_levelOfSubgroup : stdLevelIndex (𝔪.levelOfSubgroup H) = H.index := by
  simp [relIndex, subgroupOf, comap_map_eq, index_comap_of_surjective]

/-- If 𝔪 = (a), an element of K₀ has principal level a exactly when it reduces to 1 modulo 𝔪. -/
lemma Modulus.mem_principalLevel_iff (h𝔪 : 𝔪.ideal = span {a}) (k : stdLevel E n) :
    k.val ∈ principalLevel n a ↔ 𝔪.reductionGL k = 1 := by
  -- both sides say that the entries of `k - 1` are multiples of `a` in `Ô E`
  -- `↓` applies `reduction_eq_zero_iff` before simp splits `reduction (k - 1)` into a difference.
  simpa [principalLevel, h𝔪, reductionGL, stdLevel.map_eq_one, ↓reduction_eq_zero_iff, map_span,
    mem_span_singleton, dvd_def, Subtype.ext_iff, Subgroup.copy] using .rfl

/-! ### Tame characters -/

/-- The multiplicative character x ↦ ∏_{w∣𝔪} ψ_w(x mod w) of O_E/𝔪, for characters ψ_w of the
residue fields. -/
@[simps -isSimp]
def Modulus.charOfTamePart (𝔪 : Modulus E) (ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ) :
    MulChar 𝔪.ResidueRing ℂ :=
  MulChar.mk
    { toFun x := ∏ᶠ w : places 𝔪, ψ w (modulusResidue 𝔪 w.2 x)
      map_one' := by simp
      map_mul' := by simp [finprod_eq_prod_of_fintype, Finset.prod_mul_distrib] }
    (by
      -- a non-unit lies in a maximal ideal `M`; the factor at the place under `M` vanishes
      rintro ⟨x⟩ hx
      obtain ⟨M, hM_max, hM⟩ := exists_max_ideal_of_mem_nonunits hx
      let w : places 𝔪 := ⟨⟨M.under _, inferInstance, NeZero.out⟩, le_comap_of_map_le (by simp)⟩
      refine finprod_eq_zero _ w ?_ (toFinite _)
      -- The residue of `x` at `w` is `0`, as `x` lies in the maximal ideal `M` over `w`.
      show ψ w.val (algebraMap (𝓞 E) (ResField w.val) x) = 0
      rw [algebraMap_ResField_eq_zero.mpr hM, MulChar.map_zero])

/-- ν is tame for 𝔪 with weight e and character χ: 𝔪 ≠ (1), ν has weight e and a tame part (ψ_w)
that is nontrivial exactly at the primes w dividing 𝔪, and χ = ∏_{w∣𝔪} ψ_w on O_E/𝔪. -/
def Exchange.IsTameFor {E : Type} [Field E] [CMType E] (𝔪 : Modulus E) (ν : AutChar E)
    (e : InfinitePlace E → ℤ) (χ : MulChar 𝔪.ResidueRing ℂ) : Prop :=
  Nonempty 𝔪.places ∧ ∃ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ,
    ν.HasWeight e ψ ∧ (∀ w : FinPlace E, ψ w ≠ 1 ↔ w ∈ 𝔪.places) ∧ χ = 𝔪.charOfTamePart ψ

end

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {𝔪 : Modulus E} {a : 𝓞 E}
  {ν : AutChar E} {e : InfinitePlace E → ℤ} {χ : MulChar 𝔪.ResidueRing ℂ} {s : n → ℤˣ}

/-- Let `ν` be a character of `[U(1)]`, that is, an `AutChar E`, a character of U(1)(𝔸) trivial on
elements coming from E, that has weight `e` and tame part `ψ` (`HasWeight`), where `ψ` is a family
of residue-field characters ψ_w that are trivial for every finite place w not dividing the modulus
`𝔪`. Then for `k` in K₀ = `stdLevel E n`, the value of `ν` at the norm-one adele `detFin s k` is
`𝔪.charOfTamePart ψ` at the determinant of `k` mod `𝔪`. Here `𝔪.charOfTamePart ψ` is the character
x ↦ ∏_{w∣𝔪} ψ_w(x mod w) of O_E/𝔪. -/
lemma AutChar.HasWeight.apply_det_eq_charOfTamePart {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hν : HasWeight ν e ψ) (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) (k : stdLevel E n) :
    ν.val (detFin s k.val) = 𝔪.charOfTamePart ψ (𝔪.reductionGL k).val.det := by
  -- `apply_det_eq_prod`: `ν (det k)` is the product over `w ∣ 𝔪` of `ψ w (det (k mod w))`.
  rw [hν.apply_det_eq_prod (ι := 𝔪.places) Subtype.val_injective (by simpa using hψ)]
  simp [charOfTamePart, Matrix.det_apply, stdLevel.reduceAt, finprod_eq_prod_of_fintype,
    reductionGL]

namespace Exchange.IsTameFor

/-- If ν is tame for 𝔪 with weight e and character χ, then ν⁻¹ is so with -e and χ⁻¹. -/
lemma inv (h : IsTameFor 𝔪 ν e χ) : IsTameFor 𝔪 ν⁻¹ (-e) χ⁻¹ := by
  obtain ⟨h_ne, ψ, hν, h_ram, rfl⟩ := h
  refine ⟨h_ne, ψ⁻¹, hν.inv, by simpa using h_ram, ?_⟩
  ext x
  simp [charOfTamePart_apply, inv_apply_eq_inv, finprod_eq_prod_of_fintype]

/-- Multiplying by a character of weight d with trivial tame part keeps ν tame with the same χ. -/
lemma mul (h : IsTameFor 𝔪 ν e χ) {μ : AutChar E} {d : InfinitePlace E → ℤ}
    (hμ : μ.HasWeight d 1) : IsTameFor 𝔪 (ν * μ) (e + d) χ := by
  obtain ⟨h_ne, ψ, hν, h_ram, rfl⟩ := h
  exact ⟨h_ne, ψ, by simpa using hν.mul hμ, h_ram, rfl⟩

/-- If ν is tame for 𝔪 with character χ, then ν(det k) = χ(det(k mod 𝔪)) for k in K₀. -/
lemma apply_det (h : IsTameFor 𝔪 ν e χ) (k : stdLevel E n) :
    ν.val (detFin s k.val) = χ (𝔪.reductionGL k).val.det := by
  obtain ⟨-, ψ, hν, h_ram, rfl⟩ := h
  exact hν.apply_det_eq_charOfTamePart (fun w hw ↦ by simpa [hw] using h_ram w) k

end Exchange.IsTameFor

end New

/-!
## The tame character on unit ideles and the idele of the uniformisers

Two facts on ideles for a tame character 𝔠 (`New.Exchange.SplitTameChar`) ramified at a finite set S
of split places.
-/

namespace New.Exchange

open Finset SemilocalField

variable {E : Type} [Field E] [CMType E] {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ)

/-- For a finite idele `u` that is a unit at every place, `χ(u_S)⁻¹ · ν(u/ū) / χ(ū_S)⁻¹ = 1`.
Here `χ` is `New.Exchange.SplitTameChar.semilocalChar`, `u_S = evalPlaces 𝔠.ramifiedPlaces u`
denotes the components of `u` at `S`, and `invOnUnits χ x` is `(χ x)⁻¹` when `x` is a unit at every
place of `S`. -/
lemma SplitTameChar.invOnUnits_mul_finPart_div_star_eq_one {u : (𝔸f E)ˣ}
    (hu : u ∈ idelesUnitOff ∅) :
    invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces u) * 𝔠.character.baseChange.finPart u /
      invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces (star u)) = 1 := by
  obtain ⟨u_mem, inv_mem⟩ : u.val ∈ Ô E ∧ u⁻¹.val ∈ Ô E := idelesUnitOff_empty.le hu
  -- The base change of `ν` at `u` is `ν` at the integral idele `u / star u`, whose archimedean
  -- components are `1`, so it is a value of `𝔠.semilocalChar`.
  have h_bc : 𝔠.character.baseChange.finPart u =
      (∏ v, (1 * star 1) ^ μ v) * 𝔠.semilocalChar
        (evalPlaces 𝔠.ramifiedPlaces (u * star u⁻¹.val)) :=
    𝔠.character_apply_of_integral (divStar (finIdeleIncl u)) (mul_mem u_mem (star_mem_Ô inv_mem))
  -- `u` and `star u` are units at every place, so both `invOnUnits` factors are values of `χ⁻¹`.
  suffices (𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces u))⁻¹ *
    (𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces u) *
      𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces (star u⁻¹.val))) * 𝔠.semilocalChar
        (evalPlaces 𝔠.ramifiedPlaces (star u.val)) = 1 by
    simpa [h_bc, invOnUnits, isIntegralUnit_iff_v_eq_one, mem_idelesUnitOff.mp hu]
  -- `star u⁻¹ * star u = 1`, and `χ (u_S) ≠ 0` since `u_S` is a unit.
  simp [mul_assoc, ← map_mul, ← star_mul, MulChar.apply_eq_zero_iff, IsUnit.map]

/-- There is a finite idele `c` with component `1` outside `S̄` (the conjugates of
`S = 𝔠.ramifiedPlaces`), whose conjugate has at `S` the chosen uniformisers `ϖ` (the uniformiser
`SemilocalField.ϖ` of the product `LocProd S` of the completions at `S`), and whose inverse has
absolute value `finIdeleAbs c⁻¹ = ∏_{w∈S} q_w`, with `q_w` the order of the residue field at `w`. -/
lemma exists_idele_star_eq_uniformizer :
    ∃ c : (𝔸f E)ˣ, (∀ v : FinPlace E, star v ∉ 𝔠.ramifiedPlaces → c.val v = 1) ∧
      evalPlaces 𝔠.ramifiedPlaces (star c.val) = (ϖ : (LocProd 𝔠.ramifiedPlaces)ˣ).val ∧
      finIdeleAbs c⁻¹ = ∏ i : 𝔠.ramifiedPlaces, ↑i.val.q := by
  -- Take the conjugate of the idele with the uniformisers at the places of `𝔠.ramifiedPlaces`.
  refine ⟨star (∏ i : 𝔠.ramifiedPlaces, locIdele _ (uniformizer i)), fun v hv ↦ ?_, funext fun i ↦
    ?_, ?_⟩
  · -- Each factor is `locIdele (star x) _` with `x ∈ 𝔠.ramifiedPlaces`; its component at
    -- `v ≠ star x` is `1`.
    have h_ne (x : 𝔠.ramifiedPlaces) : v ≠ star x.val := fun h_eq ↦ hv (by simp [h_eq])
    simp only [star_prod, star_locIdele, Units.coe_prod, ← evalAt_apply, map_prod]
    exact Finset.prod_eq_one fun x _ ↦ by rw [evalAt_apply, locIdele_apply_of_ne (h_ne x)]
  · -- At the place `i` only the factor at `i` is not `1` (`prod_eq_single i`); it is the
    -- uniformiser at `i`, which is the component of `ϖ` at `i`.
    simp_all [evalPlaces, prod_eq_single i, eq_comm, ϖ]
  · simp [star_locIdele, norm_locField_eq_q_zpow]

end New.Exchange

end

end GrhPort2

-- Lib.SiegelWeil.NeighbourLattices
section GrhPort3

/-!
# Neighbours of the standard lattice

Let E be a CM field with Weil data (`WeilData E`, used here for a primitive 5040th root of unity,
hence √-1, and an element of trace 1), so that every finite place of its real subfield is split or
inert; let L = Ô^n be the standard lattice (`New.stdLattice`) with the form ⟨x, z⟩ = x* z, and w a
finite place of E with uniformiser ϖ and residue field k_w of order q_w. A vector x that is
supported at w, lies outside L, and has ϖx ∈ L and ⟨x, x⟩ integral defines a neighbour L₁ = L₀ + Ôx
of L, where L₀ = {z ∈ L : ⟨x, z⟩ integral}. A quasi-reflection ρ supported on w and its conjugate
maps L₁ into L. The same ρ serves all x with the same line of ϖx in k_w^n and the same residue of
ϖ⟨b, cx − b⟩, where b is a fixed such vector with this line and c a unit with cx − b ∈ L; these
residues number at most √q_w, and at most one if w is split. A lattice γL ≠ L, for γ unitary, holds
such a vector x at some place w, and passing from γ to ργ divides the index [L : L ∩ γ⁻¹L] = [γL : L
∩ γL] by at least q_w. So a step from L to L₁ towards γL is read as a step from γL to ργL towards L.
This file treats one step; the steps are summed in `Lib.SiegelWeil.UnramifiedSeries.RallisSeries`.

If w is split, L₁ is L enlarged by a line at w and cut down to a hyperplane at w̄. So the steps at w
and at w̄ go up by a line and down by a hyperplane at w. If w is inert, the line of ϖx determines L₀
and its dual L + Ôx, and the residues index the isotropic lines other than L/L₀ in the hermitian
plane (L + Ôx)/L₀.

## Main definitions and results

* `New.SiegelWeil.IsNeighbourVector`, `New.SiegelWeil.MapsNeighbour`: the vector x, and the relation
  ρL₁ ⊆ L.
* `New.SiegelWeil.neighbourResidues`: the residue classes that tell apart the neighbours with the
  same line; `New.SiegelWeil.card_neighbourResidues_le_one` and
  `New.SiegelWeil.card_neighbourResidues_sq_le` bound their number.
* `New.SiegelWeil.exists_family_mapsNeighbour`: a family of ρ, indexed by lines and residue classes,
  serves all x.
* `New.SiegelWeil.exists_isNeighbourVector_mulVec`: a lattice γL ≠ L holds such a vector.
* `New.SiegelWeil.q_mul_norm_finMultiplier_mul_sq_le`: one step lowers the index.

Notions from other files:
* `New.stdLattice E n`: the standard lattice Ô^n, where `Ô E` is the ring of integral finite adeles
  in the finite adele ring `𝔸f E`; `singleAdele w a` is the finite adele with component a at w and 0
  elsewhere, so `singleAdele w c • x` is the multiple c x at w.
* `New.finMultiplier γ`: its squared absolute value is the index [L : L ∩ γ⁻¹L].

## Relation to the literature

Known result: Kneser's neighbours. Here only the standard lattice over the integral finite adeles
and its translates by unitary elements are treated; split and inert places are treated by the same
step, taken at w or at its conjugate. Source: M. Greenberg, J. Voight, Lattice methods for algebraic
modular forms on classical groups (2014), section 5.
-/

namespace New.SiegelWeil

open NumberField Matrix WithZero Valued IsLocalRing

section NeighbourVector

variable {E n : Type*} [Field E] [NumberField E] {w : FinPlace E}

/-! ### Integral finite adeles and products at one place -/

/-- A finite adele that vanishes away from `w` and is integral at `w` is integral. -/
lemma mem_Ô_of_eq_zero_of_ne {s : 𝔸f E} (h_supp : ∀ u : FinPlace E, u ≠ w → s u = 0)
    (h_le : v (s w) ≤ 1) : s ∈ Ô E := by
  refine mem_Ô.2 fun u ↦ ?_
  rcases eq_or_ne u w with rfl | hu <;> simp [*]

lemma singleAdele_mem_Ô {a : LocField w} (ha : v a ≤ 1) : singleAdele w a ∈ Ô E :=
  mem_Ô_of_eq_zero_of_ne (fun _ hu ↦ singleAdele_of_ne hu a) (by rwa [singleAdele_same])

/-- Multiplication by the idempotent at `w` keeps the component at `w` and deletes the others. -/
lemma singleAdele_one_mul (s : 𝔸f E) : singleAdele w 1 * s = singleAdele w (s w) := by
  ext1 u
  rcases eq_or_ne u w with rfl | hu <;> simp [singleAdele_of_ne, *]

/-- The standard lattice contains the vectors with one integral coordinate and all others zero. -/
lemma single_mem_stdLattice [Fintype n] [DecidableEq n] {a : 𝔸f E} (ha : a ∈ Ô E) (k : n) :
    Pi.single k a ∈ stdLattice E n := by
  intro j
  rcases eq_or_ne j k with rfl | hj <;> simp [*]

/-- The component at `u` of the adelic product `x* z = ∑ j, x̄ j * z j`, computed in the local field
at `u`. -/
lemma star_dotProduct_apply [IsCMField E] [Fintype n] (x z : n → 𝔸f E) (u : FinPlace E) :
    (star x ⬝ᵥ z) u = ∑ j : n, star (x j) u * z j u :=
  map_sum (evalAt u) (fun j : n ↦ star (x j) * z j) Finset.univ

/-! ### Neighbour vectors and their residues -/

/-- The vector `x` defines a neighbour at `w` of the standard lattice `L`: it is supported at
`w`, `ϖ x ∈ L` and `x ∉ L` for a uniformiser `ϖ` at `w`, and its norm `x* x` is integral. -/
structure IsNeighbourVector [IsCMField E] [Fintype n] (w : FinPlace E) (x : n → 𝔸f E) : Prop where
  /-- The components away from `w` vanish. -/
  eq_zero_of_ne (j : n) : ∀ u : FinPlace E, u ≠ w → x j u = 0
  /-- The coordinates have poles of order at most one at `w`. -/
  v_le (j : n) : v (x j w) ≤ exp 1
  /-- Some coordinate has a pole at `w`. -/
  exists_v_eq : ∃ k : n, v (x k w) = exp 1
  /-- The norm is integral. -/
  norm_mem : star x ⬝ᵥ x ∈ Ô E

/-- The unitary element `ρ` maps the neighbour `L₀ + Ô x` into the standard lattice `L`, where
`L₀` is the lattice of the `z ∈ L` with `x* z` integral. -/
structure MapsNeighbour [IsCMField E] [Fintype n] [DecidableEq n] (ρ : Gf E n) (x : n → 𝔸f E) :
    Prop where
  /-- `ρ` maps `L₀` into `L`. -/
  mulVec_mem_of_dot_mem :
    ∀ z ∈ stdLattice E n, star x ⬝ᵥ z ∈ Ô E → ρ.val.val *ᵥ z ∈ stdLattice E n
  /-- `ρ` maps `x` into `L`. -/
  mulVec_mem : ρ.val.val *ᵥ x ∈ stdLattice E n

/-- The residue class of `ϖ s` at `w`, for the chosen uniformiser `ϖ` (and `0` if `ϖ s` is not
integral). -/
noncomputable def polarResidue (s : LocField w) : ResField w :=
  residueOrZero ((uniformizer w).val * s)

/-- The residue classes of `ϖ s` for the finite adeles `s` that are supported at `w`, have a pole
of order at most one and have integral trace `s + s̄`. They tell apart the neighbours that belong
to the same line: for `w` inert, a neighbour vector `b` and `a ∈ L`, the norm of `b + a` is integral
exactly when `s = b* a` has integral trace. -/
def neighbourResidues [IsCMField E] (w : FinPlace E) : Set (ResField w) :=
  {r : ResField w | ∃ s : 𝔸f E, (∀ u : FinPlace E, u ≠ w → s u = 0) ∧ v (s w) ≤ exp 1 ∧
    s + star s ∈ Ô E ∧ r = polarResidue (s w)}

lemma uniformizer_mul_mem {s : LocField w} (hs : v s ≤ exp 1) :
    (uniformizer w).val * s ∈ LocInt w := by
  rwa [mem_LocInt, map_mul, v_uniformizer, WithZero.exp_neg, inv_mul_le_one₀ exp_pos]

/-- If `s` has a pole of order at most one, its polar residue is the residue of the local integer
`ϖ s`. -/
lemma polarResidue_eq_residue {s : LocField w} (hs : v s ≤ exp 1) :
    polarResidue s = residue (LocInt w) ⟨(uniformizer w).val * s, uniformizer_mul_mem hs⟩ :=
  residueOrZero_coe (⟨(uniformizer w).val * s, uniformizer_mul_mem hs⟩ : LocInt w)

/-- An element with a pole of order at most one is integral if and only if its polar residue, the
residue class of `ϖ s`, vanishes. -/
lemma polarResidue_eq_zero_iff {s : LocField w} (hs : v s ≤ exp 1) :
    polarResidue s = 0 ↔ v s ≤ 1 := by
  rw [polarResidue, residueOrZero_eq_zero, map_mul, v_uniformizer, WithZero.exp_neg, Ne,
    inv_mul_eq_one₀ exp_ne_zero]
  refine ⟨fun h_ne ↦ ?_, fun h_le ↦ (h_le.trans_lt (by decide : (1 : ℤᵐ⁰) < exp 1)).ne'⟩
  have h_lt : v s < 1 * exp 1 := by simpa using hs.lt_of_ne' h_ne
  exact (lt_mul_exp_iff_le one_ne_zero).1 h_lt

/-- If `s` and `s'` have poles of order at most one, so does `s + c s'` for a local integer `c`. -/
lemma v_add_mul_le {s s' : LocField w} (hs : v s ≤ exp 1) (hs' : v s' ≤ exp 1) (c : LocInt w) :
    v (s + c * s') ≤ exp 1 :=
  v.map_add_le hs (by simpa using mul_le_mul' (mem_LocInt.1 c.prop) hs')

/-- The residue of a local integer vanishes if and only if it is not a unit. -/
lemma residue_eq_zero_iff_v_ne_one (a : LocInt w) :
    residue (LocInt w) a = 0 ↔ v (a : LocField w) ≠ 1 := by
  rw [← residueOrZero_coe, residueOrZero_eq_zero]

/-- On elements with a pole of order at most one, the polar residue is linear over the local
integers. -/
lemma polarResidue_add_mul {s s' : LocField w} (hs : v s ≤ exp 1) (hs' : v s' ≤ exp 1)
    (c : LocInt w) : polarResidue (s + (c : LocField w) * s') =
      polarResidue s + residue (LocInt w) c * polarResidue s' := by
  rw [polarResidue_eq_residue hs, polarResidue_eq_residue hs',
    polarResidue_eq_residue (v_add_mul_le hs hs' c), ← map_mul, ← map_add]
  exact congrArg _ (Subtype.ext (by simp [mul_add, mul_left_comm]))

/-- For `s`, `s'` with poles of order at most one, the polar residue of `s` is `c` times that of
`s'` if and only if `s - c s'` is integral. -/
lemma polarResidue_eq_mul_iff {s s' : LocField w} (hs : v s ≤ exp 1) (hs' : v s' ≤ exp 1)
    (c : LocInt w) :
    polarResidue s = residue (LocInt w) c * polarResidue s' ↔ v (s - c * s') ≤ 1 := by
  have h_sub : s - c * s' = s + (-c : LocInt w) * s' := by simp [sub_eq_add_neg]
  rw [h_sub, ← polarResidue_eq_zero_iff (v_add_mul_le hs hs' (-c)), polarResidue_add_mul hs hs',
    map_neg, neg_mul, add_neg_eq_zero]

/-- Two elements with poles of order at most one have the same polar residue if and only if their
difference is integral. -/
lemma polarResidue_eq_iff {s s' : LocField w} (hs : v s ≤ exp 1) (hs' : v s' ≤ exp 1) :
    polarResidue s = polarResidue s' ↔ v (s - s') ≤ 1 := by
  simpa using polarResidue_eq_mul_iff hs hs' 1

variable [IsCMField E]

/-- At a split place `w` (one that differs from its conjugate) there is at most one class in
`neighbourResidues w`, namely `0`: an integral trace `s + s̄` of an adele supported at `w` makes
`s` integral. -/
lemma card_neighbourResidues_le_one (hw : w.IsSplit) : Nat.card (neighbourResidues w) ≤ 1 := by
  have h_zero : ∀ r ∈ neighbourResidues w, r = 0 := by
    rintro _ ⟨s, h_supp, h_le, h_trace, rfl⟩
    -- As `w` is split, `star w ≠ w`, so `s̄` vanishes at `w`.
    have h_int : v (s w) ≤ 1 := by simpa [h_supp (star w) hw] using mem_Ô.1 h_trace w
    exact (polarResidue_eq_zero_iff h_le).2 h_int
  exact Finite.card_le_one_iff_subsingleton.2 (Set.subsingleton_of_forall_eq 0 h_zero).coe_sort

/-- If `y` is integral, `y - ȳ` has an integral inverse `d`, and `s + y t` and the traces of `s` and
`t` are integral, then `t` is integral. -/
lemma mem_Ô_of_add_mul_mem {d y s t : 𝔸f E} (hd : d ∈ Ô E) (hy : y ∈ Ô E)
    (h_inv : d * (y - star y) = 1) (hs : s + star s ∈ Ô E) (ht : t + star t ∈ Ô E)
    (h_mem : s + y * t ∈ Ô E) : t ∈ Ô E := by
  have h_eq : t = d * (s + y * t + star (s + y * t) - (s + star s) - star y * (t + star t)) := by
    simp only [star_add, star_mul]
    linear_combination -t * h_inv
  rw [h_eq]
  exact mul_mem hd (sub_mem (sub_mem (add_mem h_mem (star_mem_Ô h_mem)) hs)
    (mul_mem (star_mem_Ô hy) ht))

/-- Let `y` be integral with `y - ȳ` inverted by an integral `d`, and let `s`, `s'`, `t`, `t'`
be supported at `w`, with poles of order at most one and integral traces. If `s + y t` and
`s' + y t'` have the same polar residue at `w` (residue of `ϖ` times the component at `w`), then so
do `t` and `t'`. -/
lemma polarResidue_eq_of_add_mul_eq {d y s s' t t' : 𝔸f E} (hd : d ∈ Ô E) (hy : y ∈ Ô E)
    (h_inv : d * (y - star y) = 1) (hs_supp : ∀ u : FinPlace E, u ≠ w → s u = 0)
    (hs'_supp : ∀ u : FinPlace E, u ≠ w → s' u = 0) (ht_supp : ∀ u : FinPlace E, u ≠ w → t u = 0)
    (ht'_supp : ∀ u : FinPlace E, u ≠ w → t' u = 0) (hs_le : v (s w) ≤ exp 1)
    (hs'_le : v (s' w) ≤ exp 1) (ht_le : v (t w) ≤ exp 1) (ht'_le : v (t' w) ≤ exp 1)
    (hs_trace : s + star s ∈ Ô E) (hs'_trace : s' + star s' ∈ Ô E)
    (ht_trace : t + star t ∈ Ô E) (ht'_trace : t' + star t' ∈ Ô E)
    (h_res : polarResidue (s w + y w * t w) = polarResidue (s' w + y w * t' w)) :
    polarResidue (t w) = polarResidue (t' w) := by
  let Y : LocInt w := ⟨y w, mem_Ô.1 hy w⟩
  have h_int : v (s w + y w * t w - (s' w + y w * t' w)) ≤ 1 :=
    (polarResidue_eq_iff (v_add_mul_le hs_le ht_le Y) (v_add_mul_le hs'_le ht'_le Y)).1 h_res
  have h_mem : s - s' + y * (t - t') ∈ Ô E := mem_Ô_of_eq_zero_of_ne (w := w)
    (fun u hu ↦ by simp [hs_supp, hs'_supp, ht_supp, ht'_supp, hu])
    (by simpa [mul_sub, add_sub_add_comm] using h_int)
  have ht_sub : t - t' ∈ Ô E := mem_Ô_of_add_mul_mem hd hy h_inv
    (by simpa [add_sub_add_comm] using sub_mem hs_trace hs'_trace)
    (by simpa [add_sub_add_comm] using sub_mem ht_trace ht'_trace) h_mem
  exact (polarResidue_eq_iff ht_le ht'_le).2 (mem_Ô.1 ht_sub w)

/-- Let `E` contain a primitive 5040th root of unity (`HasPrimitiveRoot5040`). Then the number of
classes in `neighbourResidues w` (the residues of `ϖ s` for `s` supported at `w` with a pole of
order at most one and integral trace) is at most the square root of the order `q_w` of the residue
field at `w`. -/
lemma card_neighbourResidues_sq_le [HasPrimitiveRoot5040 E] :
    Nat.card (neighbourResidues w) ^ 2 ≤ w.q := by
  -- For an integer `y` with `y - ȳ` a unit, the map `(r, r') ↦ r + y r'` is injective on pairs of
  -- classes in `neighbourResidues w`.
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 E, IsUnit (y - star y) := HasPrimitiveRoot5040.exists_isUnit_sub_star
  obtain ⟨d, hd⟩ := hy.exists_left_inv
  let ι (a : 𝓞 E) : 𝔸f E := algebraMap E (𝔸f E) a
  have h_int (a : 𝓞 E) : ι a ∈ Ô E := algebraMap_mem_Ô.2 a.prop
  have h_inv : ι d * (ι y - star (ι y)) = 1 := by simpa [ι] using congrArg ι hd
  let Y : LocInt w := ⟨ι y w, mem_Ô.1 (h_int y) w⟩
  have h_lift (r : neighbourResidues w) : ∃ s : 𝔸f E, (∀ u : FinPlace E, u ≠ w → s u = 0) ∧
      v (s w) ≤ exp 1 ∧ s + star s ∈ Ô E ∧ r = polarResidue (s w) := r.prop
  choose s hs_supp hs_le hs_trace hs_res using h_lift
  rw [sq, ← Nat.card_prod, ← card_ResField]
  refine Nat.card_le_card_of_injective (fun p : neighbourResidues w × neighbourResidues w ↦
    (p.1 : ResField w) + residue (LocInt w) Y * (p.2 : ResField w)) ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩ h_eq
  have h_res : polarResidue (s a w + (Y : LocField w) * s b w) =
      polarResidue (s a' w + (Y : LocField w) * s b' w) := by
    simpa only [polarResidue_add_mul (hs_le _) (hs_le _), ← hs_res] using h_eq
  have hb : (b : ResField w) = b' := by
    rw [hs_res b, hs_res b']
    exact polarResidue_eq_of_add_mul_eq (h_int d) (h_int y) h_inv (hs_supp a) (hs_supp a')
      (hs_supp b) (hs_supp b') (hs_le a) (hs_le a') (hs_le b) (hs_le b') (hs_trace a)
      (hs_trace a') (hs_trace b) (hs_trace b') h_res
  have ha : (a : ResField w) = a' := by simpa [hb] using h_eq
  exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)

/-! ### The line of a neighbour vector -/

variable [Fintype n] {x b : n → 𝔸f E}

/-- The reduction of `ϖ x` modulo `w`, whose coordinates are the polar residues of those of `x`,
is not zero, for a neighbour vector `x`. -/
lemma IsNeighbourVector.polarResidue_ne_zero (hx : IsNeighbourVector w x) :
    (fun j : n ↦ polarResidue (x j w)) ≠ 0 := by
  obtain ⟨k, hk⟩ := hx.exists_v_eq
  refine Function.ne_iff.2 ⟨k, ?_⟩
  simp [polarResidue_eq_zero_iff (hx.v_le k), hk, ← exp_zero]

/-- The line spanned by the reduction of `ϖ x` modulo `w`, for a neighbour vector `x`. -/
noncomputable def IsNeighbourVector.line (hx : IsNeighbourVector w x) :
    Projectivization (ResField w) (n → ResField w) :=
  Projectivization.mk (ResField w) (fun j : n ↦ polarResidue (x j w)) hx.polarResidue_ne_zero

/-- A multiple of a neighbour vector by a local unit is a neighbour vector. -/
lemma IsNeighbourVector.smul (hx : IsNeighbourVector w x) {c : LocField w} (hc : v c = 1) :
    IsNeighbourVector w (singleAdele w c • x) where
  eq_zero_of_ne j u hu := by simp [hx.eq_zero_of_ne j u hu]
  v_le j := by simpa [hc] using hx.v_le j
  exists_v_eq := by simpa [hc] using hx.exists_v_eq
  norm_mem := by
    have hc_mem : singleAdele w c ∈ Ô E := singleAdele_mem_Ô hc.le
    simpa using mul_mem hc_mem (mul_mem (star_mem_Ô hc_mem) hx.norm_mem)

/-- Two neighbour vectors with the same line differ, after scaling by a local unit, by a vector of
the standard lattice. -/
lemma IsNeighbourVector.exists_smul_sub_mem (hb : IsNeighbourVector w b)
    (hx : IsNeighbourVector w x) (h_line : hb.line = hx.line) :
    ∃ c : LocField w, v c = 1 ∧ singleAdele w c • x - b ∈ stdLattice E n := by
  obtain ⟨a, ha⟩ : ∃ a : (ResField w)ˣ,
      a • (fun j : n ↦ polarResidue (x j w)) = fun j : n ↦ polarResidue (b j w) :=
    (Projectivization.mk_eq_mk_iff ..).1 h_line
  obtain ⟨c, hc⟩ : ∃ c : LocInt w, residue (LocInt w) c = a := residue_surjective _
  have hc_val : v (c : LocField w) = 1 :=
    by_contra fun h_ne ↦ hc.trans_ne a.ne_zero ((residue_eq_zero_iff_v_ne_one c).2 h_ne)
  refine ⟨c, hc_val, fun j ↦ mem_Ô_of_eq_zero_of_ne (w := w)
    (fun u hu ↦ by simp [hx.eq_zero_of_ne j u hu, hb.eq_zero_of_ne j u hu]) ?_⟩
  have h_res : polarResidue (b j w) = residue (LocInt w) c * polarResidue (x j w) := by
    simpa [hc, Units.smul_def] using (congrFun ha j).symm
  simpa [Valuation.map_sub_swap v (b j w)] using
    (polarResidue_eq_mul_iff (hb.v_le j) (hx.v_le j) c).1 h_res

/-- For neighbour vectors `b` and `x` at `w`, the product `⟨b, x - b⟩` vanishes away from `w`. -/
lemma IsNeighbourVector.star_dotProduct_sub_eq_zero_of_ne (hb : IsNeighbourVector w b)
    (hx : IsNeighbourVector w x) (u : FinPlace E) (hu : u ≠ w) : (star b ⬝ᵥ (x - b)) u = 0 := by
  simp [star_dotProduct_apply, hx.eq_zero_of_ne _ u hu, hb.eq_zero_of_ne _ u hu]

/-- For a neighbour vector `b` at `w` and a vector `z` of the standard lattice, the product
`b* z = star b ⬝ᵥ z` has a pole of order at most one at `w`. -/
lemma IsNeighbourVector.v_star_dotProduct_le (hb : IsNeighbourVector w b) {z : n → 𝔸f E}
    (hz : z ∈ stdLattice E n) : v ((star b ⬝ᵥ z) w) ≤ exp 1 := by
  rw [star_dotProduct_apply]
  refine v.map_sum_le fun j _ ↦ ?_
  grw [map_mul, v_star_apply, mem_Ô.1 (hz j) w, mul_one]
  rcases eq_or_ne (star w) w with hw | hw
  · rw [hw]
    exact hb.v_le j
  · simp [hb.eq_zero_of_ne j _ hw]

/-- If `a x` and `a' x` are congruent modulo the standard lattice, for a neighbour vector `x` and
local integers `a` and `a'`, then `a` and `a'` have the same residue. -/
lemma IsNeighbourVector.residue_eq_of_smul_mem (hx : IsNeighbourVector w x) {a a' : LocInt w}
    (h_mem : (-singleAdele w (a : LocField w) + singleAdele w (a' : LocField w)) • x ∈
      stdLattice E n) : residue (LocInt w) a = residue (LocInt w) a' := by
  obtain ⟨k, hk⟩ := hx.exists_v_eq
  set d : LocInt w := -a + a' with hd
  have h_le : v (d : LocField w) * exp 1 ≤ 1 := by simpa [hk, hd] using mem_Ô.1 (h_mem k) w
  have h_ne : v (d : LocField w) ≠ 1 := fun h_one ↦ by simp +decide [h_one] at h_le
  simpa [hd, neg_add_eq_zero] using (residue_eq_zero_iff_v_ne_one d).2 h_ne

/-! ### A quasi-reflection maps the neighbour into the standard lattice -/

/-- Let the coordinate `x k` of a neighbour vector have a pole at `w`, and let `t` be integral and,
away from `w`, inverse to an integral `t'`. Then `x k + t` has an integral inverse `c`, and `c x`
lies in the standard lattice. -/
lemma IsNeighbourVector.exists_mul_add_eq_one (hx : IsNeighbourVector w x) {k : n}
    (hk : v (x k w) = exp 1) {t t' : 𝔸f E} (ht : t ∈ Ô E) (ht' : t' ∈ Ô E)
    (h_inv : ∀ u : FinPlace E, u ≠ w → t' u * t u = 1) :
    ∃ c ∈ Ô E, c * (x k + t) = 1 ∧ c • x ∈ stdLattice E n := by
  have h_lt : v (t w) < v (x k w) := ((mem_Ô.1 ht w).trans_lt (by decide)).trans_eq hk.symm
  have h_val : v (x k w + t w) = exp 1 := (v.map_add_eq_of_lt_left h_lt).trans hk
  have h_ne : x k w + t w ≠ 0 := v.ne_zero_iff.1 (h_val.trans_ne exp_ne_zero)
  have h_inv_le : v (x k w + t w)⁻¹ ≤ 1 := by simp +decide [h_val]
  -- The inverse is `1 / (x k + t)` at `w` and `t'` at the other places.
  set c : 𝔸f E := singleAdele w (x k w + t w)⁻¹ + (1 - singleAdele w 1) * t' with hc
  have hc_apply : c w = (x k w + t w)⁻¹ := by simp [hc]
  have hc_mem : c ∈ Ô E := add_mem (singleAdele_mem_Ô h_inv_le)
    (mul_mem (sub_mem (one_mem _) (singleAdele_mem_Ô (by simp))) ht')
  refine ⟨c, hc_mem, ?_, fun j ↦ mem_Ô_of_eq_zero_of_ne (w := w)
    (fun u hu ↦ by simp [hx.eq_zero_of_ne j u hu]) ?_⟩
  · ext1 u
    rcases eq_or_ne u w with rfl | hu
    · simp [hc_apply, h_ne]
    · simpa [hc, singleAdele_of_ne hu, hx.eq_zero_of_ne k u hu] using h_inv u hu
  · have h_le : v ((x k w + t w)⁻¹ * x j w) ≤ 1 := by
      rw [map_mul, map_inv₀, h_val, inv_mul_le_one₀ exp_pos]
      exact hx.v_le j
    simpa [hc_apply] using h_le

end NeighbourVector

section Reflection

section

variable {E n : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]

/-- Let `u` be a vector that vanishes away from a set `S` of places and its conjugate, and let `c`
satisfy `c + c̄ = c̄ c ⟨u, u⟩`. Then the quasi-reflection `z ↦ z - c ⟨u, z⟩ u` is a unitary element
`ρ` supported on `S` and its conjugate, that is, its components at all other places are `1`. -/
lemma exists_quasiReflection {S : Set (FinPlace E)} {u : n → 𝔸f E} {c : 𝔸f E}
    (h_supp : ∀ a : FinPlace E, a ∉ S → star a ∉ S → ∀ i : n, u i a = 0)
    (h_trace : c + star c = star c * c * (star u ⬝ᵥ u)) :
    ∃ ρ ∈ Gf.supportedOn n S,
      ∀ z : n → 𝔸f E, (ρ : Matrix n n (𝔸f E)) *ᵥ z = z - (c * (star u ⬝ᵥ z)) • u := by
  -- The matrix `R = 1 - c P` with `P = u u*` is unitary for the standard form (whose matrix is
  -- `1`), as `P² = ⟨u, u⟩ P`.
  set P : Matrix n n (𝔸f E) := vecMulVec u (star u) with hP
  have hP_star : Pᴴ = P := by rw [hP, conjTranspose_vecMulVec, star_star]
  have hP_sq : P * P = (star u ⬝ᵥ u) • P := by simp [hP, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have h_unitary : (1 - c • P)ᴴ * 1 * (1 - c • P) = 1 := calc
    (1 - c • P)ᴴ * 1 * (1 - c • P) = 1 - (c + star c) • P + (star c * c) • (P * P) := by
      simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hP_star, mul_one,
        sub_mul, mul_sub, one_mul, smul_mul_smul_comm, add_smul]
      abel
    _ = 1 := by rw [hP_sq, smul_smul, ← h_trace, sub_add_cancel]
  refine ⟨U.of isUnit_one _ h_unitary,
    Gf.mem_supportedOn.2 fun a ha ha' ↦ Units.ext (Matrix.ext fun i j ↦ ?_), fun z ↦ ?_⟩
  · change (1 - c • P) i j a = (1 : Matrix n n (LocField a)) i j
    rcases eq_or_ne i j with rfl | hij <;> simp [vecMulVec_apply, h_supp a ha ha', *]
  · change (1 - c • P) *ᵥ z = _
    rw [hP, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

end

variable {E n : Type*} [Field E] [CMType E] {w : FinPlace E} [Fintype n] {x b : n → 𝔸f E}
  [DecidableEq n] {ρ γ : Gf E n}

/-- An integral, self-conjugate finite adele `N` supported at `w` is the trace of an integral `t`
that has an integral inverse away from `w`. The Weil data (instance `WeilData E`) supply the
primitive 5040th root of unity, hence `√-1`, and an element of trace `1`. -/
lemma exists_add_star_eq [WeilData E] {N : 𝔸f E} (hN : N ∈ Ô E) (h_star : star N = N)
    (h_supp : ∀ u : FinPlace E, u ≠ w → N u = 0) :
    ∃ t ∈ Ô E, t + star t = N ∧ ∃ t' ∈ Ô E, ∀ u : FinPlace E, u ≠ w → t' u * t u = 1 := by
  -- Take `t = c₀ N + i`, where `c₀` has trace `1`, `i² = -1` and `ī = -i`.
  obtain ⟨i, hi_sq, hi_star⟩ : ∃ i : 𝓞 E, i * i = -1 ∧ star i = -i :=
    HasPrimitiveRoot5040.exists_mul_self_eq_neg_one
  set I : 𝔸f E := algebraMap E (𝔸f E) i with hI
  have hI_mem : I ∈ Ô E := algebraMap_mem_Ô.2 i.prop
  have hI_sq : -I * I = 1 := by
    simpa [hI] using congrArg (fun a : 𝓞 E ↦ -algebraMap E (𝔸f E) a) hi_sq
  have hI_star : star I = -I := by
    simpa [hI] using congrArg (fun a : 𝓞 E ↦ algebraMap E (𝔸f E) a) hi_star
  refine ⟨stdLattice.traceOneAdele * N + I,
    add_mem (mul_mem stdLattice.traceOneAdele_mem hN) hI_mem, ?_, -I, neg_mem hI_mem,
    fun u hu ↦ by simpa [h_supp u hu] using congr_arg (fun a : 𝔸f E ↦ a u) hI_sq⟩
  rw [star_add, star_mul, h_star, hI_star]
  linear_combination N * stdLattice.traceOneAdele_add_star (E := E)

/-- For a neighbour vector `x` at the finite place `w` (supported at `w`, with `ϖ x ∈ L`, `x ∉ L`
and `⟨x, x⟩` integral), some unitary element `ρ` supported on `w` and its conjugate maps the
neighbour `L₀ + Ô x` into the standard lattice `L` (`MapsNeighbour`). Here `L₀` is the set of
`z ∈ L` with `⟨x, z⟩` integral. The standing data `[WeilData E]` include a primitive 5040th root of
unity in the CM field `E`, so `E/E⁺` is unramified at the finite places. -/
lemma IsNeighbourVector.exists_mapsNeighbour [WeilData E] (hx : IsNeighbourVector w x) :
    ∃ ρ ∈ Gf.supportedOn n {w}, MapsNeighbour ρ x := by
  -- Let `x k` have a pole and let `y ∈ L` be the vector with `⟨y, z⟩ = z k` at `w` and `0`
  -- elsewhere. Reflect in `x + y` with the scalar `c = (x k + t)⁻¹`, where `t` has trace
  -- `⟨x, x⟩ + ⟨y, y⟩`.
  obtain ⟨k, hk⟩ : ∃ k : n, v (x k w) = exp 1 := hx.exists_v_eq
  set y : n → 𝔸f E := Pi.single k (star (singleAdele w 1)) with hy
  have hy_mem : y ∈ stdLattice E n :=
    single_mem_stdLattice (star_mem_Ô (singleAdele_mem_Ô (map_one v).le)) k
  have hy_dot (z : n → 𝔸f E) : star y ⬝ᵥ z = singleAdele w (z k w) := by
    rw [← singleAdele_one_mul, hy, Pi.star_single, star_star, single_dotProduct]
  have hyx : star y ⬝ᵥ x = x k := by
    rw [hy_dot]
    ext u
    rcases eq_or_ne u w with rfl | hu <;> simp [hx.eq_zero_of_ne k u, *]
  have h_real : star (star x ⬝ᵥ x + star y ⬝ᵥ y) = star x ⬝ᵥ x + star y ⬝ᵥ y := by
    rw [star_add, ← star_dotProduct, ← star_dotProduct]
  have h_supp (u : FinPlace E) (hu : u ≠ w) : (star x ⬝ᵥ x + star y ⬝ᵥ y) u = 0 := by
    simp [hy_dot, star_dotProduct_apply x, hu, hx.eq_zero_of_ne _ u hu]
  obtain ⟨t, ht, ht_trace, t', ht', h_inv⟩ :
      ∃ t ∈ Ô E, t + star t = star x ⬝ᵥ x + star y ⬝ᵥ y ∧
        ∃ t' ∈ Ô E, ∀ u : FinPlace E, u ≠ w → t' u * t u = 1 :=
    exists_add_star_eq (add_mem hx.norm_mem (stdLattice.star_dotProduct_mem hy_mem hy_mem)) h_real
      h_supp
  obtain ⟨c, hc, hc_mul, hcx⟩ : ∃ c ∈ Ô E, c * (x k + t) = 1 ∧ c • x ∈ stdLattice E n :=
    hx.exists_mul_add_eq_one hk ht ht' h_inv
  have h_dot : star (x + y) ⬝ᵥ x = star x ⬝ᵥ x + x k := by rw [star_add, add_dotProduct, hyx]
  have hc_trace : c + star c = star c * c * (star (x + y) ⬝ᵥ (x + y)) := by
    have hc_star : star (x k + t) * star c = 1 := by rw [← star_mul, hc_mul, star_one]
    have h_norm : star (x + y) ⬝ᵥ (x + y) = x k + t + star (x k + t) := by
      rw [dotProduct_add, h_dot, star_add x, add_dotProduct, star_dotProduct x y, hyx, star_add]
      linear_combination -ht_trace
    rw [h_norm]
    linear_combination -star c * hc_mul - c * hc_star
  have h_zero (a : FinPlace E) (ha : a ∉ ({w} : Set (FinPlace E)))
      (ha' : star a ∉ ({w} : Set (FinPlace E))) (i : n) : (x + y) i a = 0 := by
    rcases eq_or_ne i k with rfl | hi
    · simp [hy, hx.eq_zero_of_ne i a ha, singleAdele_of_ne ha']
    · simp [hy, hx.eq_zero_of_ne i a ha, hi]
  obtain ⟨ρ, hρ_supp, hρ⟩ : ∃ ρ ∈ Gf.supportedOn n {w},
      ∀ z : n → 𝔸f E, (ρ : Matrix n n (𝔸f E)) *ᵥ z = z - (c * (star (x + y) ⬝ᵥ z)) • (x + y) :=
    exists_quasiReflection h_zero hc_trace
  refine ⟨ρ, hρ_supp, fun z hz hxz ↦ ?_, ?_⟩
  · set s : 𝔸f E := star (x + y) ⬝ᵥ z with hs
    have hs_mem : s ∈ Ô E := by
      rw [hs, star_add, add_dotProduct]
      exact add_mem hxz (stdLattice.star_dotProduct_mem hz hy_mem)
    have h_eq : z - (c * s) • (x + y) = z - (s • c • x + (s * c) • y) := by
      rw [smul_add, mul_comm c s, mul_smul s c x]
    rw [hρ, ← hs, h_eq]
    exact sub_mem hz (add_mem (stdLattice.smul_mem_stdLattice hs_mem hcx)
      (stdLattice.smul_mem_stdLattice (mul_mem hs_mem hc) hy_mem))
  · have h_eq : x - (c * (star x ⬝ᵥ x + x k)) • (x + y) =
        (t - star x ⬝ᵥ x) • c • x - (c * (star x ⬝ᵥ x) + (c • x) k) • y := by
      ext1 j
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination -x j * hc_mul
    rw [hρ, h_dot, h_eq]
    exact sub_mem (stdLattice.smul_mem_stdLattice (sub_mem ht hx.norm_mem) hcx)
      (stdLattice.smul_mem_stdLattice (add_mem (mul_mem hc hx.norm_mem) (hcx k)) hy_mem)

/-! ### A finite family that serves all neighbours -/

/-- Let `x` be a neighbour vector at the finite place `w` and `c` a local unit. If `ρ` maps the
neighbour of `c x` into the standard lattice, then it does the same for the neighbour of `x`. -/
lemma MapsNeighbour.of_smul (hx : IsNeighbourVector w x) {c : LocField w} (hc : v c = 1)
    (hρ : MapsNeighbour ρ (singleAdele w c • x)) : MapsNeighbour ρ x where
  mulVec_mem_of_dot_mem z hz hxz := by
    refine hρ.mulVec_mem_of_dot_mem z hz ?_
    rw [star_smul, smul_dotProduct]
    exact mul_mem (star_mem_Ô (singleAdele_mem_Ô hc.le)) hxz
  mulVec_mem := by
    have h_eq : x = singleAdele w c⁻¹ • singleAdele w c • x := by
      have hc_ne : c ≠ 0 := v.ne_zero_iff.1 (by simp [hc])
      ext j u
      rcases eq_or_ne u w with rfl | hu <;> simp [hx.eq_zero_of_ne j u, *]
    rw [h_eq, mulVec_smul]
    exact stdLattice.smul_mem_stdLattice (singleAdele_mem_Ô (by simp [hc])) hρ.mulVec_mem

omit [DecidableEq n] in
/-- If two neighbour vectors `b` and `x` at the finite place `w` differ by a vector of the standard
lattice, then the polar residue of `s = ⟨b, x - b⟩`, the residue of `ϖ s` at `w`, lies in the set
`neighbourResidues w` of such residues for `s` supported at `w` with a pole of order at
most one and with integral trace. -/
lemma IsNeighbourVector.polarResidue_dot_sub_mem (hb : IsNeighbourVector w b)
    (hx : IsNeighbourVector w x) (h_sub : x - b ∈ stdLattice E n) :
    polarResidue ((star b ⬝ᵥ (x - b)) w) ∈ neighbourResidues w := by
  refine ⟨_, hb.star_dotProduct_sub_eq_zero_of_ne hx, hb.v_star_dotProduct_le h_sub, ?_, rfl⟩
  have h_trace : star b ⬝ᵥ (x - b) + star (star b ⬝ᵥ (x - b)) =
      star x ⬝ᵥ x - star b ⬝ᵥ b - star (x - b) ⬝ᵥ (x - b) := by
    simp only [← star_dotProduct, star_sub, sub_dotProduct, dotProduct_sub]
    ring
  rw [h_trace]
  exact sub_mem (sub_mem hx.norm_mem hb.norm_mem) (stdLattice.star_dotProduct_mem h_sub h_sub)

/-- Let the neighbour vectors `x₁` and `x₂` at the finite place `w` be congruent to the neighbour
vector `b` modulo the standard lattice. If `⟨b, x₁ - b⟩` and `⟨b, x₂ - b⟩` have the same polar
residue (the residue of `ϖ` times the component at `w`) and `ρ` maps the neighbour of `x₁` into the
lattice, then it does the same for the neighbour of `x₂`. -/
lemma MapsNeighbour.of_polarResidue_eq {x₁ x₂ : n → 𝔸f E} (hb : IsNeighbourVector w b)
    (hx₁ : IsNeighbourVector w x₁) (hx₂ : IsNeighbourVector w x₂)
    (h_sub₁ : x₁ - b ∈ stdLattice E n) (h_sub₂ : x₂ - b ∈ stdLattice E n)
    (h_res : polarResidue ((star b ⬝ᵥ (x₂ - b)) w) = polarResidue ((star b ⬝ᵥ (x₁ - b)) w))
    (hρ : MapsNeighbour ρ x₁) : MapsNeighbour ρ x₂ := by
  have h_sub : x₂ - x₁ ∈ stdLattice E n := by simpa using sub_mem h_sub₂ h_sub₁
  have hb_dot : star b ⬝ᵥ (x₂ - x₁) ∈ Ô E := by
    rw [← sub_sub_sub_cancel_right x₂ x₁ b, dotProduct_sub]
    exact mem_Ô_of_eq_zero_of_ne (w := w)
      (fun u hu ↦ by
        rw [finAdele_sub_apply, hb.star_dotProduct_sub_eq_zero_of_ne hx₁ u hu,
          hb.star_dotProduct_sub_eq_zero_of_ne hx₂ u hu, sub_zero])
      ((polarResidue_eq_iff (hb.v_star_dotProduct_le h_sub₂) (hb.v_star_dotProduct_le h_sub₁)).1
        h_res)
  have hx₁_dot : star x₁ ⬝ᵥ (x₂ - x₁) ∈ Ô E := by
    have h_eq : star x₁ ⬝ᵥ (x₂ - x₁) = star b ⬝ᵥ (x₂ - x₁) + star (x₁ - b) ⬝ᵥ (x₂ - x₁) := by
      rw [← add_dotProduct, ← star_add, add_sub_cancel]
    rw [h_eq]
    exact add_mem hb_dot (stdLattice.star_dotProduct_mem h_sub h_sub₁)
  refine ⟨fun z hz hxz ↦ hρ.mulVec_mem_of_dot_mem z hz ?_, ?_⟩
  · have h_eq : star x₁ ⬝ᵥ z = star x₂ ⬝ᵥ z - star (x₂ - x₁) ⬝ᵥ z := by
      rw [← sub_dotProduct, ← star_sub, sub_sub_cancel]
    rw [h_eq]
    exact sub_mem hxz (stdLattice.star_dotProduct_mem hz h_sub)
  · rw [← add_sub_cancel x₁ x₂, mulVec_add]
    exact add_mem hρ.mulVec_mem (hρ.mulVec_mem_of_dot_mem _ h_sub hx₁_dot)

/-- There is a family of unitary elements supported on the finite place `w` and its conjugate,
indexed by pairs of a line in `k_w^n` (`k_w` is the residue field at `w`) and a class in
`neighbourResidues w` (the residues of `ϖ s` for `s` supported at `w` with a pole of order at most
one and integral trace). For every neighbour vector `x` at `w`, some member of the family maps the
neighbour `L₀ + Ô x` into the standard lattice `L`. Here a neighbour vector is supported at `w`, has
`ϖ x ∈ L` and `x ∉ L` for a uniformiser `ϖ`, and has integral norm `x* x`, and `L₀` is the set of
`z ∈ L` with `⟨x, z⟩` integral. -/
theorem exists_family_mapsNeighbour [WeilData E] (w : FinPlace E) :
    ∃ ρ : Projectivization (ResField w) (n → ResField w) × neighbourResidues w → Gf E n,
      (∀ p : Projectivization (ResField w) (n → ResField w) × neighbourResidues w,
        ρ p ∈ Gf.supportedOn n {w}) ∧
      ∀ x : n → 𝔸f E, IsNeighbourVector w x →
        ∃ p : Projectivization (ResField w) (n → ResField w) × neighbourResidues w,
          MapsNeighbour (ρ p) x := by
  -- Choose a base vector `b ℓ` on each line `ℓ` that occurs, and then one quasi-reflection for
  -- all `x ≡ b ℓ` with a given polar residue of `⟨b ℓ, x - b ℓ⟩`.
  have h_base (ℓ : Projectivization (ResField w) (n → ResField w)) :
      ∃ b : n → 𝔸f E, ∀ (x : n → 𝔸f E) (hx : IsNeighbourVector w x), hx.line = ℓ →
        ∃ hb : IsNeighbourVector w b, hb.line = ℓ := by
    by_cases h_ex : ∃ (b : n → 𝔸f E) (hb : IsNeighbourVector w b), hb.line = ℓ
    · exact h_ex.imp fun b hb_line _ _ _ ↦ hb_line
    · exact ⟨0, fun x hx h_line ↦ absurd ⟨x, hx, h_line⟩ h_ex⟩
  choose b hb_base using h_base
  have h_refl (p : Projectivization (ResField w) (n → ResField w) × neighbourResidues w) :
      ∃ ρ ∈ Gf.supportedOn n {w}, IsNeighbourVector w (b p.1) →
        ∀ x : n → 𝔸f E, IsNeighbourVector w x → x - b p.1 ∈ stdLattice E n →
          polarResidue ((star (b p.1) ⬝ᵥ (x - b p.1)) w) = p.2 → MapsNeighbour ρ x := by
    by_cases h_ex : ∃ x : n → 𝔸f E, IsNeighbourVector w x ∧ x - b p.1 ∈ stdLattice E n ∧
      polarResidue ((star (b p.1) ⬝ᵥ (x - b p.1)) w) = p.2
    · obtain ⟨x₁, hx₁, h_sub₁, h_res₁⟩ := h_ex
      -- The quasi-reflection of one such `x₁` serves all others.
      obtain ⟨ρ, hρ_supp, hρ⟩ := hx₁.exists_mapsNeighbour
      exact ⟨ρ, hρ_supp, fun hb x₂ hx₂ h_sub₂ h_res₂ ↦
        hρ.of_polarResidue_eq hb hx₁ hx₂ h_sub₁ h_sub₂ (h_res₂.trans h_res₁.symm)⟩
    · exact ⟨1, one_mem _, fun _ x hx h_sub h_res ↦ absurd ⟨x, hx, h_sub, h_res⟩ h_ex⟩
  choose ρ hρ_supp hρ using h_refl
  refine ⟨ρ, hρ_supp, fun x hx ↦ ?_⟩
  obtain ⟨hb, h_line⟩ := hb_base hx.line x hx rfl
  obtain ⟨c, hc, h_sub⟩ := hb.exists_smul_sub_mem hx h_line
  set x' : n → 𝔸f E := singleAdele w c • x
  have hx' : IsNeighbourVector w x' := hx.smul hc
  let p : Projectivization (ResField w) (n → ResField w) × neighbourResidues w :=
    (hx.line, ⟨polarResidue ((star (b hx.line) ⬝ᵥ (x' - b hx.line)) w),
      hb.polarResidue_dot_sub_mem hx' h_sub⟩)
  exact ⟨p, (hρ p hb x' hx' h_sub rfl).of_smul hx hc⟩

/-! ### One step towards the standard lattice -/

/-- If the unitary element `γ` does not stabilise the standard lattice `L` (that is, lies outside
`stdLevel`), then at some finite place `w` where `γ` has a nontrivial component, `γ L` holds a
neighbour vector: a vector supported at `w`, outside `L`, in `L` after multiplication by a
uniformiser, and with integral norm. -/
theorem exists_isNeighbourVector_mulVec (hγ : γ ∉ stdLevel E n) :
    ∃ w : FinPlace E, γ.atPlace w ≠ 1 ∧
      ∃ z ∈ stdLattice E n, IsNeighbourVector w ((γ : Matrix n n (𝔸f E)) *ᵥ z) := by
  -- Take a column `j` with a pole at `w` and scale it so that its largest pole has order one.
  obtain ⟨i, j, w, h_pole⟩ : ∃ (i j : n) (w : FinPlace E),
      1 < v ((γ : Matrix n n (𝔸f E)) i j w) := by simpa [mem_stdLevel, mem_Ô] using hγ
  set g : n → LocField w := fun a ↦ (γ : Matrix n n (𝔸f E)) a j w with hg
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_max_image Finset.univ (fun a : n ↦ v (g a)) ⟨i, Finset.mem_univ i⟩
  have hk_pole : 1 < v (g k) := h_pole.trans_le (hk i (Finset.mem_univ i))
  set s : LocField w := (uniformizer w).val⁻¹ * (g k)⁻¹ with hs
  have hs_le : v s ≤ 1 := by
    rw [hs, v_uniformizer_inv_mul_le_one_iff, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hk_pole
  set z : n → 𝔸f E := Pi.single j (singleAdele w s) with hz_def
  have hz : z ∈ stdLattice E n := single_mem_stdLattice (singleAdele_mem_Ô hs_le) j
  have h_val (a : n) :
      v (((γ : Matrix n n (𝔸f E)) *ᵥ z) a w) = exp 1 * (v (g a) * (v (g k))⁻¹) := by
    have h_apply : ((γ : Matrix n n (𝔸f E)) *ᵥ z) a w = g a * s := by simp [hz_def, hg]
    rw [h_apply, hs, map_mul, map_mul, map_inv₀, map_inv₀, v_uniformizer, WithZero.exp_neg, inv_inv,
      mul_left_comm]
  have h_atPlace : γ.atPlace w ≠ 1 := fun h_one ↦ by
    have h_apply : (γ : Matrix n n (𝔸f E)) i j w = (1 : Matrix n n (LocField w)) i j :=
      congr_arg (fun g : GL n (LocField w) ↦ g.val i j) h_one
    rcases eq_or_ne i j with rfl | hij <;> simp [*] at h_pole
  refine ⟨w, h_atPlace, z, hz,
    { eq_zero_of_ne := fun a u hu ↦ by simp [hz_def, hu]
      v_le := fun a ↦ (h_val a).trans_le
        (mul_le_of_le_one_right' (mul_inv_le_one_of_le₀ (hk a (Finset.mem_univ a)) zero_le))
      exists_v_eq := ⟨k, by rw [h_val, mul_inv_cancel₀ (zero_lt_one.trans hk_pole).ne', mul_one]⟩
      norm_mem := by
        rw [stdLattice.star_mulVec_dotProduct_mulVec]
        exact stdLattice.star_dotProduct_mem hz hz }⟩

/-- One step lowers the index. For `ρ`, `γ` in the finite adelic unitary group over the CM field `E`
with Weil data, let `z` be in the standard lattice `L` and let `γ z` be a neighbour vector at the
finite place `w`: it is supported at `w`, `ϖ (γ z) ∈ L` and `γ z ∉ L` for a uniformiser `ϖ` at `w`,
and its norm is integral. If `ρ` maps its neighbour `L₀ + Ô (γ z)` into `L`, where `L₀` is the set
of `y ∈ L` with `(γ z)* y` integral, then `q_w |Δ(ρ γ)|² ≤ |Δ(γ)|²`, where `q_w` is the order of the
residue field at `w` and `|Δ(g)|²` (`Δ` is `finMultiplier`) is the index of `L ∩ g⁻¹ L` in `L`. -/
theorem q_mul_norm_finMultiplier_mul_sq_le [WeilData E] {z : n → 𝔸f E} (hz : z ∈ stdLattice E n)
    (h_vec : IsNeighbourVector w ((γ : Matrix n n (𝔸f E)) *ᵥ z))
    (hρ : MapsNeighbour ρ ((γ : Matrix n n (𝔸f E)) *ᵥ z)) :
    w.q * ‖finMultiplier (ρ * γ)‖ ^ 2 ≤ ‖finMultiplier γ‖ ^ 2 := by
  -- With `H = L ∩ γ⁻¹ L` and `K = L ∩ (ρ γ)⁻¹ L` we have `H ≤ K`, and the multiples of `z` give
  -- `q_w` different classes in `K / H`.
  set H : AddSubgroup (n → 𝔸f E) :=
    (stdLattice E n).comap ((γ : Matrix n n (𝔸f E)).mulVecLin : (n → 𝔸f E) →+ (n → 𝔸f E)) ⊓
      stdLattice E n
  set K : AddSubgroup (n → 𝔸f E) :=
    (stdLattice E n).comap (((ρ * γ : Gf E n) : Matrix n n (𝔸f E)).mulVecLin :
      (n → 𝔸f E) →+ (n → 𝔸f E)) ⊓ stdLattice E n
  have hH_index : ‖finMultiplier γ‖ ^ 2 = H.relIndex (stdLattice E n) := by
    rw [norm_finMultiplier_sq, AddSubgroup.inf_relIndex_right]
  have hK_index : ‖finMultiplier (ρ * γ)‖ ^ 2 = K.relIndex (stdLattice E n) := by
    rw [norm_finMultiplier_sq, AddSubgroup.inf_relIndex_right]
  have mem_K {a : n → 𝔸f E} : a ∈ K ↔
      (ρ : Matrix n n (𝔸f E)) *ᵥ (γ : Matrix n n (𝔸f E)) *ᵥ a ∈ stdLattice E n ∧
        a ∈ stdLattice E n := by
    rw [mulVec_mulVec]
    rfl
  have h_le : H ≤ K := fun a ⟨hγa, ha⟩ ↦ mem_K.2 ⟨hρ.mulVec_mem_of_dot_mem _ hγa
    (by simpa [stdLattice.star_mulVec_dotProduct_mulVec] using stdLattice.star_dotProduct_mem ha
          hz), ha⟩
  have h_tower : H.relIndex K * K.relIndex (stdLattice E n) = H.relIndex (stdLattice E n) :=
    AddSubgroup.relIndex_mul_relIndex H K _ h_le inf_le_right
  have h_finite : Finite (K ⧸ H.addSubgroupOf K) := by
    refine Nat.finite_of_card_ne_zero (left_ne_zero_of_mul (h_tower.trans_ne ?_))
    simpa [← Nat.cast_ne_zero (R := ℝ), ← hH_index] using finMultiplier_ne_zero γ
  obtain ⟨σ, hσ⟩ := (IsLocalRing.residue_surjective (R := LocInt w)).hasRightInverse
  have h_mem (a : ResField w) : singleAdele w (σ a : LocField w) • z ∈ K := by
    refine mem_K.2 ⟨?_, stdLattice.smul_mem_stdLattice (singleAdele_mem_Ô (σ a).prop) hz⟩
    rw [mulVec_smul, mulVec_smul]
    exact stdLattice.smul_mem_stdLattice (singleAdele_mem_Ô (σ a).prop) hρ.mulVec_mem
  let classOf (a : ResField w) : K ⧸ H.addSubgroupOf K :=
    (⟨singleAdele w (σ a : LocField w) • z, h_mem a⟩ : K)
  have h_inj : Function.Injective classOf := by
    intro a a' h_eq
    obtain ⟨h_diff, -⟩ : -(singleAdele w (σ a : LocField w) • z) +
        singleAdele w (σ a' : LocField w) • z ∈ H :=
      AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 h_eq)
    have h_smul : (-singleAdele w (σ a : LocField w) + singleAdele w (σ a' : LocField w)) •
        ((γ : Matrix n n (𝔸f E)) *ᵥ z) ∈ stdLattice E n := by
      simpa [add_smul, mulVec_add, mulVec_smul, mulVec_neg] using h_diff
    exact (hσ a).symm.trans ((h_vec.residue_eq_of_smul_mem h_smul).trans (hσ a'))
  have h_card : w.q ≤ H.relIndex K :=
    (card_ResField w).ge.trans (Nat.card_le_card_of_injective classOf h_inj)
  rw [hH_index, hK_index, ← h_tower, Nat.cast_mul]
  gcongr
end Reflection

end New.SiegelWeil

end GrhPort3

-- Lib.SiegelWeil.UnramifiedSeries.VacuumCoefficients
section GrhPort4

/-!
# Vacuum coefficients, coset representatives and the weight of steps through neighbours

This file defines the coefficients of the vacuum `New.SiegelWeil.vacuumCoeff`, the representatives
`New.SiegelWeil.cosetRep` of the cosets of `localLevel n A` and the series
`New.SiegelWeil.rallisSeries`. It shows that the coefficients and the cosets are multiplicative over
two sets of places with disjoint supports. It bounds sums along a walk (`New.tsum_le_of_walk`) and
shows that every residue field has at least four elements if `E` contains a primitive root of unity
of order `5040` (`New.FinPlace.four_le_q`). It defines the weight `New.SiegelWeil.stepWeight` of the
steps at a place to a neighbouring lattice and bounds it for `2 * card n < M`. If these weights over
`A` and its conjugate add up to at most `1 / 3`, it bounds the sum of the moduli of the coefficients
(`New.SiegelWeil.tsum_ofReal_norm_vacuumCoeff_le`).

## Main definitions and results

* `New.SiegelWeil.vacuumCoeff`, `New.SiegelWeil.cosetRep`, `New.SiegelWeil.rallisSeries`: the
  coefficients, the representatives of the cosets and the series.
* `New.SiegelWeil.stepWeight`: the number `stepWeight n M w`, with the bounds
  `New.SiegelWeil.tsum_stepWeight_conjClosure_singleton_le` and
  `New.SiegelWeil.summable_stepWeight`.

Notions from other files:
* `localLevel n A`: the points of `Gf E n` integral at the places of `A`; `stdLevel E n`: the points
  integral at all finite places.
* `supportedOn n A`: the points with component `1` outside `A` and its conjugate, whose union is
  `A.conjClosure`; `trivialOn n A`: the points with component `1` at `A`.
* `finMultiplier`: the multiplier of a finite point; its squared modulus is the index
  `[L : L ∩ γ⁻¹ L] = [γ L : L ∩ γ L]` at the point `γ`.
* `AutChar E`: the characters `b` of the norm-one adeles of `E` trivial on the norm-one elements of
  `E`; `detFin 1 g`: the determinant of the finite point `g`, as such an adele with component `1` at
  the infinite places.
* `HasLevel y K`: right translation by each point of `K` fixes the function `y` on the adelic points
  `G E s`, the products of a point of `GInf E s` (the real points, the only part that depends on the
  signs `s : n → ℤˣ`) and a point of `Gf E n`.

## Relation to the literature

Known; see `Lib.SiegelWeil.UnramifiedSeries.RallisSeries` for sources.
-/

noncomputable section

namespace New.SiegelWeil

open Matrix MeasureTheory Fintype Space Gf G WeilData NumberField Rows

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  {s : n → ℤˣ} {b : AutChar E} {A : Set (FinPlace E)} {y : G E s → ℂ}

/-! ### Vacuum coefficients and coset representatives -/

/-- For `g` in the finite adelic unitary group, the multiplier `finMultiplier g` is the
`glMultiplier` of its underlying matrix in GL_n(𝔸_f). It is unchanged by multiplying `g` on either
side by integral finite points: `finMultiplier (k * g * k') = finMultiplier g` for all `k, k'` in
`stdLevel E n` = G_f ∩ GL_n(Ô). -/
lemma finMultiplier_mul_mul_of_mem_stdLevel {k k' : Gf E n} (hk : k ∈ stdLevel E n)
    (hk' : k' ∈ stdLevel E n) (g : Gf E n) : finMultiplier (k * g * k') = finMultiplier g :=
  glMultiplier_mul_of_mem g.val hk hk'

/-- The multiplier of a product of two finite points of which, at each place, one has component
`1` is the product of their multipliers. -/
lemma finMultiplier_mul_of_forall_atPlace_eq_one_or {g g' : Gf E n}
    (h_atPlace : ∀ w : FinPlace E, g.atPlace w = 1 ∨ g'.atPlace w = 1) :
    finMultiplier (g * g') = finMultiplier g * finMultiplier g' :=
  glMultiplier_mul_of_map_evalAt_eq_one h_atPlace

/-- The number `(b(det g) * finMultiplier g ^ M)⁻¹` for a finite point `g`. For `M` the rank of
the second hermitian space of a pair it is the factor by which `g` changes the matrix coefficient
of a vacuum (`New.SiegelWeil.weilMatrixCoeff_mul`). -/
def vacuumCoeff (M : ℕ) (b : AutChar E) (g : Gf E n) : ℂ :=
  (b.val (detFin 1 g) * finMultiplier g ^ M)⁻¹

/-- For a coset `γ` of `localLevel n A`, the finite points integral at `A`, the component above
`A` and its conjugate of a chosen element of `γ`. It represents `γ` (`mk_cosetRep`) and is
supported on `A` and its conjugate. -/
def cosetRep (γ : Gf E n ⧸ localLevel n A) : supportedOn n A :=
  ⟨componentOn n A γ.out, componentOn_mem_supportedOn⟩

omit [WeilData E] in
lemma mk_cosetRep (q : Gf E n ⧸ localLevel n A) :
    ((cosetRep q).val : Gf E n ⧸ localLevel n A) = q := by
  conv_rhs => rw [← q.out_eq']
  rw [QuotientGroup.eq, mem_localLevel]
  exact fun w hw ↦ by simp [cosetRep, atPlace_componentOn, hw]

omit [WeilData E] in
lemma isOpen_coe_localLevel (A : Set (FinPlace E)) : IsOpen (localLevel n A : Set (Gf E n)) :=
  Subgroup.isOpen_mono stdLevel_le_localLevel isOpen_stdLevel

omit [WeilData E] in
lemma countable_quotient_localLevel (A : Set (FinPlace E)) :
    Countable (Gf E n ⧸ localLevel n A) := by
  have := QuotientGroup.discreteTopology (isOpen_coe_localLevel (n := n) A)
  exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance

/-- The character `b ∘ det` is trivial on `stdLevel E n ⊓ supportedOn n A`, the integral finite
points whose component is `1` at every place outside `A` and its conjugate. -/
def IsUnramifiedOn (b : AutChar E) (n : Type) [Fintype n] [DecidableEq n]
    (A : Set (FinPlace E)) : Prop :=
  ∀ k ∈ stdLevel E n ⊓ supportedOn n A, b.val (detFin 1 k) = 1

omit [WeilData E] in
/-- If `b` has weight `γ` at the infinite places and a tame part `ψ` (the characters of the residue
fields through which `b` acts on integral units) that is trivial at `A` and its conjugate, then
`b ∘ det` is trivial on the integral finite points supported there. -/
lemma _root_.New.AutChar.HasWeight.isUnramifiedOn {γ : InfinitePlace E → ℤ}
    {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ} (hb : b.HasWeight γ ψ)
    (hψ : ∀ w ∈ A.conjClosure, ψ w = 1) : IsUnramifiedOn b n A :=
  fun _k hk ↦ hb.apply_det_eq_one_of_supportedOn hψ hk

/-- Let `b ∘ det` be trivial on the integral points supported on `A` and its conjugate. The
coefficient of the vacuum is invariant on both sides under these points. -/
lemma vacuumCoeff_mul_mul_of_mem (hb : IsUnramifiedOn b n A) (M : ℕ) {k k' : Gf E n}
    (hk : k ∈ stdLevel E n ⊓ supportedOn n A) (hk' : k' ∈ stdLevel E n ⊓ supportedOn n A)
    (g : Gf E n) :
    vacuumCoeff M b (k * g * k') = vacuumCoeff M b g := by
  have h_det : detFin 1 (k * g * k') = detFin 1 k * detFin 1 g * detFin 1 k' := by simp [← map_mul]
  rw [vacuumCoeff, vacuumCoeff, h_det, finMultiplier_mul_mul_of_mem_stdLevel hk.1 hk'.1 g, map_mul,
    map_mul, hb _ hk, hb _ hk', one_mul, mul_one]

/-- Let `b ∘ det` be trivial on the integral finite points whose component is `1` outside `A` and
its conjugate (`IsUnramifiedOn`). Then for every `M : ℕ`, the coefficient of the vacuum `vacuumCoeff
M b k = (b(det k) · finMultiplier k ^ M)⁻¹` equals `1` at each such point `k`. -/
lemma vacuumCoeff_eq_one_of_mem (hb : IsUnramifiedOn b n A) (M : ℕ) {k : Gf E n}
    (hk : k ∈ stdLevel E n ⊓ supportedOn n A) : vacuumCoeff M b k = 1 := by
  simp [vacuumCoeff, hb _ hk, finMultiplier_eq_one_of_mem hk.1]

/-- The coefficient of the vacuum is multiplicative on two finite points of which, at each place,
one has component `1`. -/
lemma vacuumCoeff_mul_of_atPlace (M : ℕ) (b : AutChar E) {g g' : Gf E n}
    (h_atPlace : ∀ w : FinPlace E, g.atPlace w = 1 ∨ g'.atPlace w = 1) :
    vacuumCoeff M b (g * g') = vacuumCoeff M b g * vacuumCoeff M b g' := by
  have h_det : detFin 1 (g * g') = detFin 1 g * detFin 1 g' := by simp [← map_mul]
  rw [vacuumCoeff, vacuumCoeff, vacuumCoeff, h_det,
    finMultiplier_mul_of_forall_atPlace_eq_one_or h_atPlace,
    map_mul, Circle.coe_mul]
  ring

/-- The series `∑ mc(q) R(q) y` of right translates of a function `y` on the adelic points. The sum
is over the cosets `q`, in the finite points, of the subgroup of the points integral at `A`. The
coefficient of the vacuum `mc = vacuumCoeff M b` and the right translation `R` are taken at the
representative `cosetRep q`, which is supported on `A` and its conjugate; see
`mk_eq_mk_iff_of_supportedOn` for the cosets among such points and
`vacuumCoeff_mul_apply_cosetRep` for conditions under which the choice does not matter. The value
is `0` where the terms are not summable. -/
def rallisSeries (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) (y : G E s → ℂ) (g : G E s) : ℂ :=
  ∑' q : Gf E n ⧸ localLevel n A, vacuumCoeff M b (cosetRep q).val * y (g * (1, (cosetRep q).val))

omit [WeilData E] in
/-- Two finite points supported on `A` and its conjugate lie in the same coset of the points
integral at `A` exactly when they lie in the same coset of the integral points with such support. -/
lemma mk_eq_mk_iff_of_supportedOn {u u' : Gf E n} (hu : u ∈ supportedOn n A)
    (hu' : u' ∈ supportedOn n A) :
    (u : Gf E n ⧸ localLevel n A) = u' ↔ u⁻¹ * u' ∈ stdLevel E n ⊓ supportedOn n A := by
  rw [QuotientGroup.eq, Subgroup.mem_inf, and_iff_left (mul_mem (inv_mem hu) hu'),
    mem_stdLevel_iff_of_supportedOn (mul_mem (inv_mem hu) hu'), mem_localLevel]

omit [WeilData E] in
/-- The chosen representative of the coset of a point `u` supported on `A` and its conjugate differs
from `u` on the right by an integral point with such support. -/
lemma inv_mul_cosetRep_mem {u : Gf E n} (hu : u ∈ supportedOn n A) :
    u⁻¹ * (cosetRep (u : Gf E n ⧸ localLevel n A)).val ∈ stdLevel E n ⊓ supportedOn n A :=
  (mk_eq_mk_iff_of_supportedOn hu (cosetRep _).property).1 (mk_cosetRep _).symm

/-- The terms of `rallisSeries` do not depend on the representatives. Let `b ∘ det` be trivial on
the integral points supported on `A` and its conjugate, and let `y` be fixed by these points. The
term of the coset of a point `u` supported on `A` and its conjugate may be computed at `u`. -/
lemma vacuumCoeff_mul_apply_cosetRep (hb : IsUnramifiedOn b n A) (M : ℕ)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A)) {u : Gf E n} (hu : u ∈ supportedOn n A)
    (g : G E s) :
    vacuumCoeff M b (cosetRep (u : Gf E n ⧸ localLevel n A)).val *
        y (g * (1, (cosetRep (u : Gf E n ⧸ localLevel n A)).val)) =
      vacuumCoeff M b u * y (g * (1, u)) := by
  -- The representative is `u * j` with `j` integral and supported on `A` and its conjugate.
  let j : Gf E n := u⁻¹ * (cosetRep (u : Gf E n ⧸ localLevel n A)).val
  have hj : j ∈ stdLevel E n ⊓ supportedOn n A := inv_mul_cosetRep_mem hu
  have h_coeff : vacuumCoeff M b (u * j) = vacuumCoeff M b u := by
    simpa only [one_mul] using vacuumCoeff_mul_mul_of_mem hb M (one_mem _) hj u
  have h_assoc : g * (1, u * j) = g * (1, u) * (1, j) := by simp [mul_assoc]
  have h_rep : (cosetRep (u : Gf E n ⧸ localLevel n A)).val = u * j :=
    (mul_inv_cancel_left u _).symm
  rw [h_rep, h_coeff, h_assoc, hy j hj]

/-- The modulus of the coefficient of the vacuum at `g` is `‖finMultiplier g‖ ^ (-M)`; it does not
depend on the character. -/
lemma norm_vacuumCoeff (M : ℕ) (b : AutChar E) (g : Gf E n) :
    ‖vacuumCoeff M b g‖ = ‖finMultiplier g‖⁻¹ ^ M := by
  simp [vacuumCoeff, Circle.norm_coe]

/-- The multiplier of the chosen representative of the coset of a point `u` supported on `A` and its
conjugate is the multiplier of `u`. -/
lemma finMultiplier_cosetRep_mk {u : Gf E n} (hu : u ∈ supportedOn n A) :
    finMultiplier (cosetRep (u : Gf E n ⧸ localLevel n A)).val = finMultiplier u := by
  obtain ⟨h_int, -⟩ := Subgroup.mem_inf.1 (inv_mul_cosetRep_mem hu)
  have h_mult : finMultiplier (1 * u * (u⁻¹ * (cosetRep (u : Gf E n ⧸ localLevel n A)).val)) =
      finMultiplier u :=
    finMultiplier_mul_mul_of_mem_stdLevel (one_mem _) h_int u
  rwa [one_mul, mul_inv_cancel_left] at h_mult

/-- The coefficient of the vacuum has modulus `1` on the trivial coset. -/
lemma norm_vacuumCoeff_cosetRep_one (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) :
    ‖vacuumCoeff M b (cosetRep ((1 : Gf E n) : Gf E n ⧸ localLevel n A)).val‖ = 1 := by
  simp [norm_vacuumCoeff, finMultiplier_cosetRep_mk (one_mem _),
    finMultiplier_eq_one_of_mem (one_mem _)]

/-! ### Sums bounded by a walk -/

open scoped ENNReal in
/-- One stage of summation along a walk. Suppose that each point `x ≠ x₀` has a step `σ` that lowers
its height and satisfies `f x ≤ c σ * f (step σ x)`, and that each step is injective. Then the sum
of `f` over the points of height below `N + 1` is at most `f x₀` plus `∑ c` times the sum over the
points of height below `N`. -/
lemma _root_.New.tsum_ite_lt_succ_le_of_walk {X Step : Type*} {f : X → ℝ≥0∞}
    {c : Step → ℝ≥0∞} {height : X → ℕ} {step : Step → X → X} {x₀ : X}
    (h_inj : ∀ σ : Step, Function.Injective (step σ))
    (h_step : ∀ x : X, x ≠ x₀ →
      ∃ σ : Step, height (step σ x) < height x ∧ f x ≤ c σ * f (step σ x))
    (N : ℕ) :
    (∑' x : X, if height x < N + 1 then f x else 0) ≤
      f x₀ + (∑' σ : Step, c σ) * ∑' x : X, if height x < N then f x else 0 := by
  choose σ h_lt h_le using fun x : ({x₀}ᶜ : Set X) ↦ h_step x x.property
  let truncate (N : ℕ) (x : X) : ℝ≥0∞ := if height x < N then f x else 0
  have h_pair : Function.Injective fun x : ({x₀}ᶜ : Set X) ↦ (σ x, step (σ x) x) := by
    intro x x' h_eq
    obtain ⟨hσ, h_image⟩ : σ x = σ x' ∧ step (σ x) x = step (σ x') x' := Prod.mk.inj h_eq
    rw [hσ] at h_image
    exact Subtype.ext (h_inj (σ x') h_image)
  have h_term (x : ({x₀}ᶜ : Set X)) :
      truncate (N + 1) x ≤ c (σ x) * truncate N (step (σ x) x) := by
    by_cases hx : height x < N + 1
    · have h_next : height (step (σ x) x) < N := (h_lt x).trans_le (Nat.lt_succ_iff.1 hx)
      simpa only [truncate, ite_eq_left hx, ite_eq_left h_next] using h_le x
    · simp [truncate, hx]
  have h_base : truncate (N + 1) x₀ ≤ f x₀ := by
    by_cases hx : height x₀ < N + 1
    · simp [truncate, hx]
    · simp [truncate, hx]
  calc ∑' x : X, truncate (N + 1) x
      = truncate (N + 1) x₀ + ∑' x : ({x₀}ᶜ : Set X), truncate (N + 1) x := by
        rw [← tsum_singleton x₀ (truncate (N + 1)),
          ENNReal.summable.tsum_add_tsum_compl ENNReal.summable]
    _ ≤ f x₀ + ∑' x : ({x₀}ᶜ : Set X), c (σ x) * truncate N (step (σ x) x) :=
        add_le_add h_base (ENNReal.tsum_le_tsum h_term)
    _ ≤ f x₀ + ∑' p : Step × X, c p.1 * truncate N p.2 := add_le_add le_rfl
        (ENNReal.tsum_comp_le_tsum_of_injective h_pair fun p ↦ c p.1 * truncate N p.2)
    _ = f x₀ + (∑' σ : Step, c σ) * ∑' x : X, truncate N x := by
        simp only [ENNReal.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

open scoped ENNReal in
/-- Summation along a walk. Suppose that each point `x ≠ x₀` has a step `σ` that lowers its height
and satisfies `f x ≤ c σ * f (step σ x)`, and that each step is injective. Then `∑ f ≤ B` for
every `B` with `f x₀ + (∑ c) * B ≤ B`, such as `f x₀` times the geometric series of ratio `∑ c`. -/
lemma _root_.New.tsum_le_of_walk {X Step : Type*} {f : X → ℝ≥0∞} {c : Step → ℝ≥0∞}
    {height : X → ℕ} {step : Step → X → X} {x₀ : X} {B : ℝ≥0∞}
    (h_inj : ∀ σ : Step, Function.Injective (step σ))
    (h_step : ∀ x : X, x ≠ x₀ →
      ∃ σ : Step, height (step σ x) < height x ∧ f x ≤ c σ * f (step σ x))
    (hB : f x₀ + (∑' σ : Step, c σ) * B ≤ B) :
    ∑' x : X, f x ≤ B := by
  -- Bound the sum over the points of height below `N` by induction on `N`.
  let truncate (N : ℕ) (x : X) : ℝ≥0∞ := if height x < N then f x else 0
  have h_trunc (N : ℕ) : ∑' x : X, truncate N x ≤ B := by
    induction N with
    | zero => simp [truncate]
    | succ N ih =>
      calc ∑' x : X, truncate (N + 1) x ≤ f x₀ + (∑' σ : Step, c σ) * ∑' x : X, truncate N x :=
            tsum_ite_lt_succ_le_of_walk h_inj h_step N
        _ ≤ f x₀ + (∑' σ : Step, c σ) * B := by gcongr
        _ ≤ B := hB
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun t ↦ ?_
  calc ∑ x ∈ t, f x = ∑ x ∈ t, truncate (t.sup height + 1) x :=
        Finset.sum_congr rfl fun x hx ↦ (ite_eq_left (Nat.lt_succ_of_le (Finset.le_sup hx))).symm
    _ ≤ B := (ENNReal.sum_le_tsum t).trans (h_trunc _)

/-! ### Two sets of places with disjoint supports -/

section Union

variable {A₁ A₂ : Set (FinPlace E)}

omit [WeilData E] in
/-- If `A₂` is disjoint from `A₁` and its conjugate, the points supported on `A₁` and its conjugate
are trivial at `A₂`. -/
lemma supportedOn_le_trivialOn_right (h_disj : Disjoint A₁.conjClosure A₂) :
    supportedOn n A₁ ≤ trivialOn n A₂ := fun _ hg ↦
  mem_trivialOn.2 fun w hw ↦ mem_supportedOn.1 hg w
    (fun hw₁ ↦ h_disj.notMem_of_mem_left (.inl hw₁) hw)
    (fun hw₁ ↦ h_disj.notMem_of_mem_left (.inr hw₁) hw)

omit [WeilData E] in
/-- If `A₂` is disjoint from `A₁` and its conjugate, the points supported on `A₂` and its conjugate
are trivial at `A₁`. -/
lemma supportedOn_le_trivialOn_left (h_disj : Disjoint A₁.conjClosure A₂) :
    supportedOn n A₂ ≤ trivialOn n A₁ := fun g hg ↦
  mem_trivialOn.2 fun w hw ↦ mem_supportedOn.1 hg w (h_disj.notMem_of_mem_left (.inl hw))
    (h_disj.notMem_of_mem_left (.inr (by simpa)))

omit [WeilData E] in
/-- Let `A₂` be disjoint from `A₁` and its conjugate, and let `u₁`, `u₂` be supported on `A₁`, `A₂`
and their conjugates. Then `u₁ * u₂` represents the coset of `g` at `A₁ ∪ A₂` exactly when `u₁`
represents it at `A₁` and `u₂` represents it at `A₂`. -/
lemma mk_mul_eq_mk_iff (h_disj : Disjoint A₁.conjClosure A₂) {u₁ u₂ : Gf E n}
    (hu₁ : u₁ ∈ supportedOn n A₁) (hu₂ : u₂ ∈ supportedOn n A₂) (g : Gf E n) :
    ((u₁ * u₂ : Gf E n) : Gf E n ⧸ localLevel n (A₁ ∪ A₂)) = g ↔
      (u₁ : Gf E n ⧸ localLevel n A₁) = g ∧ (u₂ : Gf E n ⧸ localLevel n A₂) = g := by
  have h_left : ∀ w ∈ A₁, u₂.atPlace w = 1 :=
    mem_trivialOn.1 (supportedOn_le_trivialOn_left h_disj hu₂)
  have h_right : ∀ w ∈ A₂, u₁.atPlace w = 1 :=
    mem_trivialOn.1 (supportedOn_le_trivialOn_right h_disj hu₁)
  have h_at₁ : ∀ w ∈ A₁, ((u₁ * u₂)⁻¹ * g).atPlace w = (u₁⁻¹ * g).atPlace w :=
    fun w hw ↦ by simp [h_left w hw]
  have h_at₂ : ∀ w ∈ A₂, ((u₁ * u₂)⁻¹ * g).atPlace w = (u₂⁻¹ * g).atPlace w :=
    fun w hw ↦ by simp [h_right w hw]
  simp +contextual only [QuotientGroup.eq, mem_localLevel, Set.mem_union, or_imp, forall_and,
    h_at₁, h_at₂]

omit [WeilData E] in
/-- Let `A₂` be disjoint from `A₁` and its conjugate. The cosets at `A₁ ∪ A₂` are the products of a
coset at `A₁` and a coset at `A₂`. -/
lemma bijective_mk_cosetRep_mul (h_disj : Disjoint A₁.conjClosure A₂) :
    Function.Bijective fun p : (Gf E n ⧸ localLevel n A₁) × (Gf E n ⧸ localLevel n A₂) ↦
      (((cosetRep p.1).val * (cosetRep p.2).val : Gf E n) : Gf E n ⧸ localLevel n (A₁ ∪ A₂)) := by
  -- The product represents the coset of `g` exactly when `p` is the pair of cosets of `g`.
  have h_iff (p : (Gf E n ⧸ localLevel n A₁) × (Gf E n ⧸ localLevel n A₂)) (g : Gf E n) :
      (((cosetRep p.1).val * (cosetRep p.2).val : Gf E n) : Gf E n ⧸ localLevel n (A₁ ∪ A₂)) = g ↔
        p = ((g : Gf E n ⧸ localLevel n A₁), (g : Gf E n ⧸ localLevel n A₂)) := by
    simp [mk_mul_eq_mk_iff h_disj (cosetRep _).property (cosetRep _).property, mk_cosetRep,
      Prod.ext_iff]
  refine ⟨fun p p' h_eq ↦ ((h_iff p _).1 h_eq).trans ((h_iff p' _).1 rfl).symm, fun q ↦ ?_⟩
  induction q using QuotientGroup.induction_on with
  | H g => exact ⟨_, (h_iff _ g).2 rfl⟩

/-- For `M : ℕ` and a character `b`, `vacuumCoeff M b g = (b(det g) · finMultiplier g ^ M)⁻¹` is the
factor by which a finite point `g` changes the matrix coefficient of a vacuum when `M` is the rank
of the second hermitian space. If `A₂` is disjoint from `A₁` and its conjugate, then `vacuumCoeff M
b (u₁ * u₂) = vacuumCoeff M b u₁ * vacuumCoeff M b u₂`. This holds whenever `u₁` is a finite point
supported on `A₁` and its conjugate, and `u₂` is one supported on `A₂` and its conjugate; supported
means having component `1` at every other place. -/
lemma vacuumCoeff_mul_of_disjoint (h_disj : Disjoint A₁.conjClosure A₂) (M : ℕ) (b : AutChar E)
    {u₁ u₂ : Gf E n} (hu₁ : u₁ ∈ supportedOn n A₁) (hu₂ : u₂ ∈ supportedOn n A₂) :
    vacuumCoeff M b (u₁ * u₂) = vacuumCoeff M b u₁ * vacuumCoeff M b u₂ :=
  vacuumCoeff_mul_of_atPlace M b
    (atPlace_eq_one_or hu₁ (supportedOn_le_trivialOn_left h_disj hu₂))

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `A₂` be disjoint from `A₁` and its conjugate. If the coefficients of the vacuum are
absolutely summable over the cosets at `A₁` and at `A₂`, they are so over the cosets at
`A₁ ∪ A₂`. -/
lemma summable_norm_vacuumCoeff_union (h_disj : Disjoint A₁.conjClosure A₂) {M : ℕ}
    (h₁ : Summable fun q : Gf E n ⧸ localLevel n A₁ ↦ ‖vacuumCoeff M b (cosetRep q).val‖)
    (h₂ : Summable fun q : Gf E n ⧸ localLevel n A₂ ↦ ‖vacuumCoeff M b (cosetRep q).val‖) :
    Summable fun q : Gf E n ⧸ localLevel n (A₁ ∪ A₂) ↦ ‖vacuumCoeff M b (cosetRep q).val‖ := by
  -- The terms at `A₁ ∪ A₂` are the products of a term at `A₁` and a term at `A₂`.
  have h_prod : Summable fun p : (Gf E n ⧸ localLevel n A₁) × (Gf E n ⧸ localLevel n A₂) ↦
      ‖vacuumCoeff M b (cosetRep p.1).val‖ * ‖vacuumCoeff M b (cosetRep p.2).val‖ :=
    h₁.mul_of_nonneg h₂ (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _
  refine (Equiv.ofBijective _ (bijective_mk_cosetRep_mul h_disj)).summable_iff.1
    (h_prod.congr fun p ↦ ?_)
  have h_supp : (cosetRep p.1).val * (cosetRep p.2).val ∈ supportedOn n (A₁ ∪ A₂) :=
    mul_mem (supportedOn_mono Set.subset_union_left (cosetRep _).property)
      (supportedOn_mono Set.subset_union_right (cosetRep _).property)
  rw [← norm_mul,
    ← vacuumCoeff_mul_of_disjoint h_disj M b (cosetRep _).property (cosetRep _).property,
    Function.comp_apply, Equiv.ofBijective_apply, norm_vacuumCoeff, norm_vacuumCoeff,
    finMultiplier_cosetRep_mk h_supp]

end Union

/-! ### The number of steps at a place -/

omit [CMType E] [WeilData E] in
/-- If the CM field `E` contains a primitive root of unity of order `5040`, hence the third and
fourth roots of unity, the order `w.q` of the residue field at a finite place `w` is at least
`4`. -/
lemma _root_.New.FinPlace.four_le_q [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E]
    (w : FinPlace E) : 4 ≤ w.q := by
  -- The polynomial `1 + X + X ^ 2` has no root in the field with two elements, and `1 + X ^ 2` has
  -- none in the field with three elements; both have a root in the integers of `E`.
  obtain ⟨i, hi, -⟩ := HasPrimitiveRoot5040.exists_mul_self_eq_neg_one (E := E)
  obtain ⟨z, hz⟩ : ∃ z : 𝓞 E, IsPrimitiveRoot z 3 :=
    HasPrimitiveRoot5040.exists_isPrimitiveRoot_of_dvd (by norm_num)
  have hz_sum : 1 + z + z ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hz.geom_sum_eq_zero (by norm_num)
  let φ : 𝓞 E →+* ResField w := algebraMap (𝓞 E) (ResField w)
  have hi' : φ i * φ i = -1 := by rw [← map_mul, hi, map_neg, map_one]
  have hz' : 1 + φ z + φ z ^ 2 = 0 := by simpa using congrArg φ hz_sum
  have : Fintype (ResField w) := Fintype.ofFinite _
  have h_card : card (ResField w) = w.q := Nat.card_eq_fintype_card.symm.trans (card_ResField w)
  have h_pow (a : ResField w) : a ^ w.q = a := by rw [← h_card, FiniteField.pow_card]
  have h_char : (w.q : ResField w) = 0 := by rw [← h_card, FiniteField.cast_card_eq_zero]
  by_contra! h_lt
  refine one_ne_zero (α := ResField w) ?_
  have h_one_lt := w.one_lt_q
  obtain hq | hq : w.q = 2 ∨ w.q = 3 := by omega
  · rw [hq] at h_pow h_char
    linear_combination hz' - h_pow (φ z) - φ z * h_char
  · rw [hq] at h_pow h_char
    linear_combination h_char - φ i * h_pow (φ i) + (φ i ^ 2 - 2) * hi'

omit [WeilData E] in
variable (n) in
/-- The steps at `w` from a lattice to a neighbour: a line in the `n`-space over the residue field
and one of the classes in `neighbourResidues w`, which tell apart the neighbours that belong to the
same line. -/
abbrev NeighbourStep (w : FinPlace E) : Type :=
  Projectivization (ResField w) (n → ResField w) × neighbourResidues w

omit [WeilData E] in
variable (n) in
/-- The number of steps at `w` (see `NeighbourStep`) times `q_w ^ (-M / 2)`, where `q_w = w.q` is
the order of the residue field at `w`. A step at `w` towards the standard lattice multiplies the
modulus of the coefficient of the vacuum `vacuumCoeff M b` by at least `q_w ^ (M / 2)`. -/
def stepWeight (M : ℕ) (w : FinPlace E) : ℝ := Nat.card (NeighbourStep n w) * (√w.q)⁻¹ ^ M

omit [WeilData E] [Fintype n] [DecidableEq n] in
lemma stepWeight_nonneg (M : ℕ) (w : FinPlace E) : 0 ≤ stepWeight n M w := by
  unfold stepWeight
  positivity

omit [WeilData E] [DecidableEq n] in
/-- For `2 n < M` the weight of the steps at `w` is at most the number of classes in
`neighbourResidues w` divided by `(q_w - 1) √q_w`: there are at most `q_w ^ n / (q_w - 1)` lines. -/
lemma stepWeight_le_card_div {M : ℕ} (h_rank : 2 * card n < M) (w : FinPlace E) :
    stepWeight n M w ≤ Nat.card (neighbourResidues w) / ((w.q - 1) * √w.q) := by
  have hq : (1 : ℝ) < w.q := by exact_mod_cast w.one_lt_q
  have hq_sub : (0 : ℝ) < w.q - 1 := sub_pos.2 hq
  have h_lines : (Nat.card (Projectivization (ResField w) (n → ResField w)) : ℝ) ≤
      w.q ^ card n / (w.q - 1) := by
    have h_eq : Nat.card (Projectivization (ResField w) (n → ResField w)) * (w.q - 1) =
        w.q ^ card n - 1 := by
      simpa [Nat.card_fun, card_ResField] using
        (Projectivization.card (ResField w) (n → ResField w)).symm
    rw [le_div_iff₀ hq_sub, ← Nat.cast_pred (zero_lt_one.trans w.one_lt_q)]
    exact_mod_cast h_eq.trans_le (Nat.sub_le _ 1)
  have h_pow : (w.q : ℝ) ^ card n * √w.q ≤ √w.q ^ M :=
    calc (w.q : ℝ) ^ card n * √w.q = √w.q ^ (2 * card n + 1) := by
          rw [pow_succ, pow_mul, Real.sq_sqrt (by positivity)]
      _ ≤ √w.q ^ M := pow_le_pow_right₀ (Real.one_le_sqrt.2 hq.le) h_rank
  calc stepWeight n M w
      = Nat.card (Projectivization (ResField w) (n → ResField w)) *
          Nat.card (neighbourResidues w) * (√w.q ^ M)⁻¹ := by
        rw [stepWeight, Nat.card_prod, Nat.cast_mul, inv_pow]
    _ ≤ w.q ^ card n / (w.q - 1) * Nat.card (neighbourResidues w) * (w.q ^ card n * √w.q)⁻¹ := by
        gcongr
    _ = Nat.card (neighbourResidues w) / ((w.q - 1) * √w.q) := by field_simp

omit [WeilData E] [DecidableEq n] in
/-- For `2 n < M` and `w` split, that is, different from its conjugate, the weight of the steps at
`w` is at most `1 / ((q_w - 1) √q_w)`. -/
lemma stepWeight_le_of_isSplit {M : ℕ} (h_rank : 2 * card n < M) {w : FinPlace E}
    (hw : w.IsSplit) : stepWeight n M w ≤ ((w.q - 1) * √w.q)⁻¹ := by
  have hq : (1 : ℝ) ≤ w.q := by exact_mod_cast w.one_lt_q.le
  have h_card : (Nat.card (neighbourResidues w) : ℝ) ≤ 1 := by
    exact_mod_cast card_neighbourResidues_le_one hw
  calc stepWeight n M w ≤ Nat.card (neighbourResidues w) / ((w.q - 1) * √w.q) :=
        stepWeight_le_card_div h_rank w
    _ ≤ 1 / ((w.q - 1) * √w.q) := by gcongr
    _ = ((w.q - 1) * √w.q)⁻¹ := one_div _

omit [DecidableEq n] in
/-- For `2 n < M` the weight of the steps at any place `w` is at most `1 / (q_w - 1)`, where
`q_w` is the order of the residue field at `w`. -/
lemma stepWeight_le {M : ℕ} (h_rank : 2 * card n < M) (w : FinPlace E) :
    stepWeight n M w ≤ (w.q - 1 : ℝ)⁻¹ := by
  have hq_sub : (0 : ℝ) < w.q - 1 := sub_pos.2 (by exact_mod_cast w.one_lt_q)
  calc stepWeight n M w ≤ Nat.card (neighbourResidues w) / ((w.q - 1) * √w.q) :=
        stepWeight_le_card_div h_rank w
    _ ≤ √w.q / ((w.q - 1) * √w.q) := by
        gcongr
        exact Real.le_sqrt_of_sq_le (by exact_mod_cast card_neighbourResidues_sq_le)
    _ = (w.q - 1 : ℝ)⁻¹ := by
        have hsqrt : (0 : ℝ) < √w.q := Real.sqrt_pos.2 (by linarith)
        rw [mul_comm, div_mul_eq_div_div, div_self hsqrt.ne', one_div]

omit [DecidableEq n] in
/-- For `2 n < M` the weights `stepWeight n M` of the steps at a place `w` and its conjugate add up
to at most `1 / 3`, since every residue field of `E` has at least four elements. -/
lemma tsum_stepWeight_conjClosure_singleton_le {M : ℕ} (h_rank : 2 * card n < M) (w : FinPlace E) :
    ∑' u : ({w} : Set (FinPlace E)).conjClosure, ENNReal.ofReal (stepWeight n M u.val) ≤ 3⁻¹ := by
  classical
  have h_split {u : FinPlace E} (hu : u.IsSplit) : stepWeight n M u ≤ 6⁻¹ := by
    have hq : (4 : ℝ) ≤ u.q := by exact_mod_cast u.four_le_q
    have h_sqrt : 2 ≤ √u.q := Real.le_sqrt_of_sq_le (by linarith)
    have h_six : (6 : ℝ) ≤ (u.q - 1) * √u.q := by nlinarith
    exact (stepWeight_le_of_isSplit h_rank hu).trans (inv_anti₀ (by norm_num) h_six)
  have h_sum : ∑ u ∈ {w, star w}, stepWeight n M u ≤ 3⁻¹ := by
    by_cases hw : star w = w
    · have hq : (4 : ℝ) ≤ w.q := by exact_mod_cast w.four_le_q
      simpa [hw] using (stepWeight_le h_rank w).trans (inv_anti₀ three_pos (by linarith))
    · have hw_star : (star w).IsSplit := fun h_eq ↦ hw (star_injective h_eq)
      rw [Finset.sum_pair (Ne.symm hw)]
      linarith [h_split hw, h_split hw_star]
  have h_set : ({w} : Set (FinPlace E)).conjClosure = ({w, star w} : Finset (FinPlace E)) := by
    ext u
    simp [eq_comm.trans eq_star_iff_eq_star]
  rw [h_set, Finset.tsum_subtype' _ fun u ↦ ENNReal.ofReal (stepWeight n M u),
    ← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ stepWeight_nonneg M u,
    ENNReal.ofReal_le_iff_le_toReal (by finiteness)]
  simpa using h_sum

omit [DecidableEq n] in
lemma stepWeight_le_two_mul_inv {M : ℕ} (h_rank : 2 * card n < M) (w : FinPlace E) :
    stepWeight n M w ≤ 2 * (w.q : ℝ)⁻¹ := by
  have hq : (2 : ℝ) ≤ w.q := by exact_mod_cast w.one_lt_q
  calc stepWeight n M w ≤ (w.q - 1 : ℝ)⁻¹ := stepWeight_le h_rank w
    _ ≤ ((w.q : ℝ) / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    _ = 2 * (w.q : ℝ)⁻¹ := by rw [inv_div, div_eq_mul_inv]

omit [WeilData E] [DecidableEq n] in
/-- For `2 n < M` and `w` split the weight of the steps at `w` is at most `2 q_w ^ (-3 / 2)`. -/
lemma stepWeight_le_two_mul_rpow_of_isSplit {M : ℕ} (h_rank : 2 * card n < M) {w : FinPlace E}
    (hw : w.IsSplit) : stepWeight n M w ≤ 2 * (w.q : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hq : (2 : ℝ) ≤ w.q := by exact_mod_cast w.one_lt_q
  have h_exp : (w.q : ℝ) ^ (-(3 / 2) : ℝ) = (w.q : ℝ)⁻¹ * (√w.q)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_neg (by positivity),
      ← Real.rpow_add (by positivity)]
    norm_num
  calc stepWeight n M w ≤ ((w.q - 1) * √w.q)⁻¹ := stepWeight_le_of_isSplit h_rank hw
    _ ≤ ((w.q : ℝ) / 2 * √w.q)⁻¹ := by
        gcongr
        linarith
    _ = 2 * (w.q : ℝ) ^ (-(3 / 2) : ℝ) := by rw [h_exp, mul_inv, inv_div, div_eq_mul_inv, mul_assoc]

omit [DecidableEq n] in
/-- For `2 n < M` and `w` not split the weight of the steps at `w` is at most `2 / p ^ 2`, where
`p` is the least prime factor of `q_w`: the residue field at such a place is not of prime order. -/
lemma stepWeight_le_two_mul_inv_minFac_sq {M : ℕ} (h_rank : 2 * card n < M) {w : FinPlace E}
    (hw : ¬w.IsSplit) : stepWeight n M w ≤ 2 * (w.q.minFac ^ 2 : ℝ)⁻¹ := by
  have h_sq : (w.q.minFac ^ 2 : ℝ) ≤ w.q := by
    exact_mod_cast Nat.minFac_sq_le_self (zero_lt_one.trans w.one_lt_q)
      fun h_prime ↦ hw (isSplit_of_q_prime h_prime)
  have h_pos : (0 : ℝ) < w.q.minFac := Nat.cast_pos.2 w.q.minFac_pos
  exact (stepWeight_le_two_mul_inv h_rank w).trans (by gcongr)

omit [DecidableEq n] in
/-- For `2 n < M` the weights of the steps are summable over all finite places. -/
lemma summable_stepWeight {M : ℕ} (h_rank : 2 * card n < M) :
    Summable fun w : FinPlace E ↦ stepWeight n M w := by
  -- The weight is `O(q ^ (-3 / 2))` at a split place. At a place that is not split it is
  -- `O(1 / q)`, and `q` is at least the square of its least prime factor.
  have h_rpow : Summable fun w : FinPlace E ↦ (w.q : ℝ) ^ (-(3 / 2) : ℝ) :=
    (summable_absNorm_rpow (by norm_num)).comp_injective
      IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
  have h_minFac : Summable fun w : FinPlace E ↦ (w.q.minFac ^ 2 : ℝ)⁻¹ :=
    summable_of_sum_le (fun _ ↦ by positivity) sum_inv_minFac_sq_le_finrank
  refine ((h_rpow.add h_minFac).mul_left 2).of_nonneg_of_le (stepWeight_nonneg M) fun w ↦ ?_
  by_cases hw : w.IsSplit
  · linarith [stepWeight_le_two_mul_rpow_of_isSplit h_rank hw,
      inv_nonneg.2 (sq_nonneg (w.q.minFac : ℝ))]
  · linarith [stepWeight_le_two_mul_inv_minFac_sq h_rank hw,
      Real.rpow_nonneg w.q.cast_nonneg (-(3 / 2) : ℝ)]

/-! ### The walk through neighbours -/

/-- One step of the walk through neighbours. For every set `A` of finite places there are elements
`ρ σ` of the finite adelic unitary group `Gf E n`, one for each step `σ` (a line in the `n`-space
over the residue field at `w` and a neighbour class) at a place `w` of `A` or its conjugate, with
the following property. Every nontrivial coset `q` of `localLevel n A` (the points integral at `A`)
has a step `σ` at some `w` such that
`q_w * ‖finMultiplier (cosetRep (ρ σ • q))‖ ^ 2 ≤ ‖finMultiplier (cosetRep q)‖ ^ 2`. Here
`finMultiplier` is the multiplier Δ_f (`glMultiplier` of the underlying matrix). -/
lemma exists_steps_q_mul_norm_finMultiplier_le (A : Set (FinPlace E)) :
    ∃ ρ : (Σ w : A.conjClosure, NeighbourStep n w.val) → Gf E n,
      ∀ q : Gf E n ⧸ localLevel n A, q ≠ (1 : Gf E n) →
        ∃ σ : Σ w : A.conjClosure, NeighbourStep n w.val,
          (σ.fst : FinPlace E).q * ‖finMultiplier (cosetRep (ρ σ • q)).val‖ ^ 2 ≤
            ‖finMultiplier (cosetRep q).val‖ ^ 2 := by
  -- The lattice of `γ = cosetRep q` holds a vector that defines a neighbour at a place `w` in the
  -- support of `γ`, and one of the points `ρ w p` maps this neighbour into the standard lattice.
  have h_family : ∀ w : FinPlace E, ∃ ρ : NeighbourStep n w → Gf E n,
      (∀ p : NeighbourStep n w, ρ p ∈ supportedOn n {w}) ∧
        ∀ x : n → 𝔸f E, IsNeighbourVector w x →
          ∃ p : NeighbourStep n w, MapsNeighbour (ρ p) x := exists_family_mapsNeighbour
  choose ρ h_supp h_cover using h_family
  refine ⟨fun σ ↦ ρ σ.fst σ.snd, fun q hq ↦ ?_⟩
  let γ : Gf E n := (cosetRep q).val
  have h_not_int : γ ∉ stdLevel E n := fun h_int ↦ hq <| by
    rw [← mk_cosetRep q, eq_comm, QuotientGroup.eq, inv_one, one_mul]
    exact stdLevel_le_localLevel h_int
  obtain ⟨w, hw_ne, z, hz, h_vec⟩ : ∃ w : FinPlace E, γ.atPlace w ≠ 1 ∧
      ∃ z ∈ stdLattice E n, IsNeighbourVector w (γ.val.val *ᵥ z) :=
    exists_isNeighbourVector_mulVec h_not_int
  obtain ⟨p, hp⟩ : ∃ p : NeighbourStep n w, MapsNeighbour (ρ w p) (γ.val.val *ᵥ z) :=
    h_cover w _ h_vec
  have hw : w ∈ A.conjClosure := by
    by_contra h_out
    exact hw_ne (mem_supportedOn.1 (cosetRep q).property w (h_out ∘ .inl) (h_out ∘ .inr))
  have hρ : ρ w p ∈ supportedOn n A := by
    refine mem_supportedOn.2 fun u hu hu_star ↦ mem_supportedOn.1 (h_supp w p) u ?_ ?_
    · rintro rfl
      exact hw.elim hu hu_star
    · rintro rfl
      exact hw.elim hu_star fun h ↦ hu (by simpa using h)
  have h_next : finMultiplier (cosetRep (ρ w p • q)).val = finMultiplier (ρ w p * γ) := by
    rw [← finMultiplier_cosetRep_mk (mul_mem hρ (cosetRep q).property), ← smul_eq_mul,
      ← MulAction.Quotient.smul_mk, mk_cosetRep]
  refine ⟨⟨⟨w, hw⟩, p⟩, ?_⟩
  rw [h_next]
  exact q_mul_norm_finMultiplier_mul_sq_le hz h_vec hp

/-- If `r > 0` and `r * ‖finMultiplier g'‖ ^ 2 ≤ ‖finMultiplier g‖ ^ 2`, then the coefficient of
the vacuum at `g` is at most `r ^ (-M / 2)` times the one at `g'` in modulus. -/
lemma norm_vacuumCoeff_le_of_mul_sq_le (M : ℕ) (b : AutChar E) {g g' : Gf E n} {r : ℝ} (hr : 0 < r)
    (h_sq_le : r * ‖finMultiplier g'‖ ^ 2 ≤ ‖finMultiplier g‖ ^ 2) :
    ‖vacuumCoeff M b g‖ ≤ (√r)⁻¹ ^ M * ‖vacuumCoeff M b g'‖ := by
  have h_pos : 0 < ‖finMultiplier g'‖ := norm_pos_iff.2 (finMultiplier_ne_zero g')
  have h_sqrt : √r * ‖finMultiplier g'‖ ≤ ‖finMultiplier g‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1
      (by rwa [mul_pow, Real.sq_sqrt hr.le])
  rw [norm_vacuumCoeff, norm_vacuumCoeff, ← mul_pow, ← mul_inv]
  gcongr

/-- The weight `stepWeight n M w` is the number of steps at `w` (a line in the `n`-space over the
residue field, together with a neighbour class) times `q_w ^ (-M / 2)`. If these weights, over the
places of `A` and their conjugates, add up to at most `1 / 3`, then the moduli of the vacuum
coefficients `vacuumCoeff M b g = (b(det g) * finMultiplier g ^ M)⁻¹` add up to at most
`1 / (1 - 1 / 3) = 3 / 2`, where `g = cosetRep q` runs over the representatives of the cosets `q` of
`localLevel n A` (the points integral at `A`) in the finite adelic unitary group `Gf E n`. -/
lemma tsum_ofReal_norm_vacuumCoeff_le (M : ℕ) (b : AutChar E)
    (hA : ∑' w : A.conjClosure, ENNReal.ofReal (stepWeight n M w.val) ≤ 3⁻¹) :
    ∑' q : Gf E n ⧸ localLevel n A, ENNReal.ofReal ‖vacuumCoeff M b (cosetRep q).val‖ ≤
      1 + 2⁻¹ := by
  -- Descend along the index `[L : L ∩ γ⁻¹ L] = ‖finMultiplier γ‖ ^ 2`, `L` the standard lattice.
  obtain ⟨ρ, h_step⟩ := exists_steps_q_mul_norm_finMultiplier_le (n := n) A
  let height (q : Gf E n ⧸ localLevel n A) : ℕ :=
    ((stdLattice E n).comap (cosetRep q).val.val.val.mulVecLin).relIndex (stdLattice E n)
  have h_height (q : Gf E n ⧸ localLevel n A) :
      (height q : ℝ) = ‖finMultiplier (cosetRep q).val‖ ^ 2 := (norm_finMultiplier_sq _).symm
  let f (q : Gf E n ⧸ localLevel n A) : ENNReal :=
    ENNReal.ofReal ‖vacuumCoeff M b (cosetRep q).val‖
  let c (σ : Σ w : A.conjClosure, NeighbourStep n w.val) : ENNReal :=
    ENNReal.ofReal ((√(σ.fst : FinPlace E).q)⁻¹ ^ M)
  have h_weights : ∑' σ, c σ = ∑' w : A.conjClosure, ENNReal.ofReal (stepWeight n M w.val) := by
    rw [ENNReal.tsum_sigma']
    refine tsum_congr fun w ↦ ?_
    have : Fintype (NeighbourStep n w.val) := Fintype.ofFinite _
    simp [c, stepWeight, tsum_fintype, ENNReal.ofReal_mul]
  have h_descent (q : Gf E n ⧸ localLevel n A) (hq : q ≠ (1 : Gf E n)) :
      ∃ σ : Σ w : A.conjClosure, NeighbourStep n w.val,
        height (ρ σ • q) < height q ∧ f q ≤ c σ * f (ρ σ • q) := by
    obtain ⟨σ, hσ⟩ := h_step q hq
    have hq_gt : (1 : ℝ) < (σ.fst : FinPlace E).q := by exact_mod_cast σ.fst.val.one_lt_q
    refine ⟨σ, ?_, ?_⟩
    · rw [← Nat.cast_lt (α := ℝ), h_height, h_height]
      exact (lt_mul_left (pow_pos (norm_pos_iff.2 (finMultiplier_ne_zero _)) 2) hq_gt).trans_le hσ
    · rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (norm_vacuumCoeff_le_of_mul_sq_le M b (zero_lt_one.trans hq_gt) hσ)
  have h_bound : f (1 : Gf E n) + (∑' σ, c σ) * (1 + 2⁻¹) ≤ 1 + 2⁻¹ := by
    have h_arith : (3⁻¹ * (1 + 2⁻¹) : ENNReal) = 2⁻¹ := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      norm_num [ENNReal.toReal_add]
    simp only [f, norm_vacuumCoeff_cosetRep_one, ENNReal.ofReal_one, h_weights]
    grw [hA, h_arith]
  exact tsum_le_of_walk (fun σ ↦ MulAction.injective (ρ σ)) h_descent h_bound

end New.SiegelWeil

end

end GrhPort4

-- Lib.SiegelWeil.RallisInner.Doubling
section GrhPort5

/-!
# Doubling: clean data, the doubling identity and the inner product formula

This file defines the doubled datum `New.SiegelWeil.doubleDatum` on `Hom(S ⊕ S⁻, T)`, clean data
(`New.SiegelWeil.IsClean`) and sharp data (`New.SiegelWeil.IsSharp`), for hermitian spaces `S`,
`T` of ranks `n`, `m`. It applies Siegel–Weil to `S ⊕ S⁻` to prove the doubling identity for
`2 n < m`. It then integrates that identity to the inner product formula before the choice of a
sharp datum. It also computes the coefficient of a vacuum at points supported above a set of
places (`New.SiegelWeil.weilMatrixCoeff_mul`) and constructs an integral isotropic frame.
Conventions: `New.G E s` is the adelic unitary group, a pair of an archimedean and a finite part;
`New.pairWeil S T a b` is the twisted Weil representation of `U(S) × U(T)` on the data
`𝒮 (S.hom T)`, with inner product `New.Space.dataInner`; `New.localLevel n A` consists of the
finite points that are integral at the places of `A`, and `New.stdLevel E n` of those integral at
all places, the stabiliser of `Ô ^ n`.

## Main definitions and results

* `New.SiegelWeil.integral_conj_theta_mul_theta`: the doubling identity for `2 n < m`:
  apply Siegel–Weil (`New.SiegelWeil.siegel_weil`) to `S ⊕ S⁻`; for a clean datum
  (`New.SiegelWeil.IsClean`) only the Lagrangians that are graphs of isometries contribute
  (`New.SiegelWeil.exists_graph_eq_of_zeroTerm_ne_zero`, `New.SiegelWeil.zeroTerm_graphSplitting`).
* `New.SiegelWeil.inner_product_formula`: Rallis' inner product formula, obtained by integrating
  the doubling identity against two functions on `[U(S)]`.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by signs s, a matrix J over E and x in GL_n(𝔸)
  with xᴴJx equal to diag(s) at the infinite places and 1 at the finite places.
* `New.SiegelWeil.Lagrangian.zeroTerm`: the term of a Lagrangian L in the Siegel–Weil formula, the
  value at 0 in the Schrödinger model of a complete splitting along L.
* `New.Space.projOn`: the mean of the finite Heisenberg operators of the integral vectors above a
  set A of places and its conjugate; the data that it fixes are the vacua above A.

## Relation to the literature

Rallis inner product formula by doubling. Here only Weil's range is treated, with forms that are
rapidly decreasing rather than cuspidal. The boundary orbits are removed by the test datum. Source:
S. Rallis, L-functions and the oscillator representation, LNM 1245 (1987); J.-S. Li, Crelle 428
(1992); the unitary unfolding is written out in Y. Liu (2011) Prop 2.3 and
Eischen–Harris–Li–Skinner 4.1.4.
-/

noncomputable section

section InnerProductFormula

open Matrix MeasureTheory Filter ComplexConjugate Kronecker

namespace New.SiegelWeil

open WeilData Fintype Space Prod Lagrangian G Splitting Gf stdLattice Valued

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {T : Space E m t}

/-- A chosen number `c` of modulus one with `θ (c • conj f) = conj (θ f)` for all data `f` on
`Hom(S, T)`, where `conj f = negSource.map f` is the transport of `f` to `Hom(S⁻, T)`; see
`norm_negSourceFactor` and `theta_negSourceFactor_smul`. -/
def negSourceFactor (S : Space E n s) (T : Space E m t) : ℂ := (exists_theta_negSource S T).choose

lemma norm_negSourceFactor (S : Space E n s) (T : Space E m t) : ‖negSourceFactor S T‖ = 1 :=
  (exists_theta_negSource S T).choose_spec.1

/-- The theta functional of `S⁻, T` at the transport of `f`, multiplied by `negSourceFactor S T`,
is the complex conjugate of the theta functional of `S, T` at `f`. -/
lemma theta_negSourceFactor_smul (f : 𝒮 (S.hom T)) :
    θ (S.neg.hom T) (negSourceFactor S T • negSource.map (V := S.neg.hom T) f) =
      conj (θ (S.hom T) f) :=
  (exists_theta_negSource S T).choose_spec.2 f

/-- The doubling map sending `(f', f)` to the datum `f ⊠ c • conj f'` on `Hom(S ⊕ S⁻, T)`,
conjugate-linear in `f'` and linear in `f`. Here `conj f' = negSource.map f'` is the transport of
`f'` to `Hom(S⁻, T)`, and `c = negSourceFactor S T`, so that `θ (c • conj f') = conj (θ f')`. -/
def doubleDatum : 𝒮 (S.hom T) →L⋆[ℂ] 𝒮 (S.hom T) →L[ℂ] 𝒮 ((S.sum S.neg).hom T) :=
  (Space.boxProd homSigns_sum_source).flip.comp
    (negSourceFactor S T • negSource.map (V := S.neg.hom T))

/-- For a rational isometry `δ` of `S`, the splitting of `S ⊕ S⁻` into hyperbolic planes whose
Lagrangian is the graph `{(δ y, -y)}`; the dual frame spans `{(δ y, y)}`. Here `k` is the isotropic
frame, `l` the dual frame (`lᴴ J k = 1`), and the anisotropic part `i` is empty. -/
@[simp]
def graphSplitting (S : Space E n s) (δ : U S.J) : CompleteSplitting (S.sum S.neg) n where
  k := fromRows δ (-1)
  l := fromRows (δ : Matrix n n E) 1 * (2⁻¹ : E) • S.J⁻¹
  i := 0
  gram_kk := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, ← U.form_mul_inv_eq, mul_assoc]
  gram_ll := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, ← U.form_mul_inv_eq, S.isHermitian_J.inv.eq, mul_assoc]
  gram_lk := by
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
      fromCols_mul_fromRows, ← U.form_mul_inv_eq, S.isHermitian_J.inv.eq, ← two_smul E, mul_assoc]
  gram_ii := by ext ⟨⟩
  gram_ik := by simp
  gram_il := by simp
  card_eq := by simp [two_mul]

/-- The term `ρ(g) ⟨y', g y⟩` of a coset `γ` of the finite points integral at `A`. Here
`g = cosetRep γ` is the representative of `γ` supported above `A` and its conjugate,
`ρ = vacuumCoeff M b`, and `y'`, `y` are forms of type `e` on `S`, on which `g` acts by right
translation. -/
def cosetTerm (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) {e : GInf E s → ℂ} (y' y : S.Form e)
    (γ : Gf E n ⧸ localLevel n A) : ℂ :=
  vacuumCoeff M b (cosetRep γ : Gf E n) * inner ℂ y' (S.formRep e (cosetRep γ) y)

/-- The matrix coefficient `g ↦ ⟨f', ω(g, 1) f⟩` of the twisted Weil representation
`ω = pairWeil S T 1 b`. The argument `f'` defaults to `f`: `weilMatrixCoeff b f` is the function
`g ↦ weilMatrixCoeff b f f g`. -/
abbrev weilMatrixCoeff (b : AutChar E) (f : 𝒮 (S.hom T)) (f' : 𝒮 (S.hom T) := f) (g : G E s) : ℂ :=
  dataInner (S.hom T) f' (pairWeil S T 1 b (g, 1) f)

/-- The datum `F` is clean: (a) all signs of `S` agree, or (b) `F` is a datum
`Ψ ⊗ f = (S.hom T).schrodingerOp A Ψ f`, where `A` is a set of places disjoint from its conjugate,
`Ψ` is Schwartz–Bruhat above `A`, and at some place `w` every matrix `y` with `Ψ y ≠ 0` has a left
inverse. In both cases the only Lagrangians with a nonzero term are graphs
(`New.SiegelWeil.exists_graph_eq_of_zeroTerm_ne_zero`). -/
def IsClean (F : 𝒮 (S.hom T)) : Prop :=
  (∀ i j : n, s i = s j) ∨
  ∃ (A : Set (FinPlace E)) (Ψ : (m × n → 𝔸f E) → ℂ) (w : FinPlace E) (f : 𝒮 (S.hom T)),
    A.IsConjDisjoint ∧ IsSchwartzBruhat A Ψ ∧
    (∀ y : m × n → 𝔸f E, Ψ y ≠ 0 → HasLeftInv ((vecToMatrix y).map (evalAt w))) ∧
    F = (S.hom T).schrodingerOp A Ψ f

open scoped Classical in
/-- The datum `F` of the finite part is sharp for the level `J` off `S₀`. With `K₀ = stdLevel E n`
the stabiliser of `Ô ^ n`, at the finite points `g` integral off `S₀` the coefficient `⟨F, ω(g) F⟩`
equals `⟨F, F⟩` if `g ∈ J ∩ K₀` and is zero otherwise, and the quotient of `⟨F, F⟩` by the index
`[K₀ : J ∩ K₀]` is the constant `c`. Also `⟨F, F⟩ ≠ 0`, and for each vector `v` of the Fock model
the datum `v ⊗ F = integrated (S.hom T) v F` is clean and a vacuum off `S₀`. The datum `Ψ ⊗ vac` of
a sharp function `Ψ` modulo `𝔪` has these properties if `𝔪 ≠ (1)` or all signs of `S` agree
(`New.SiegelWeil.IsSharpFn.isSharp`). -/
structure IsSharp (b : AutChar E) (S₀ : Set (FinPlace E)) (F : 𝒮 (S.hom T)) (J : Subgroup (Gf E n))
    (c : ℂ) : Prop where
  /-- The inner product `⟨F, F⟩` is not zero. -/
  self_ne_zero : dataInner (S.hom T) F F ≠ 0
  /-- The datum `F` lies in the finite part, the span of the finite translates of the vacuum. -/
  mem_finitePart : F ∈ finitePart (S.hom T)
  /-- For every `v`, the datum `v ⊗ F` is a vacuum above any set `A` of places disjoint from
  `S₀`. -/
  vacuum_off (A : Set (FinPlace E))
    (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns s t)))) :
    Disjoint S₀ A → projOn (S.hom T) A (integrated (S.hom T) v F) = integrated (S.hom T) v F
  /-- At the finite points `g` integral off `S₀`, the coefficient `⟨F, ω(g) F⟩` is `⟨F, F⟩` on
  `J ∩ stdLevel E n` and zero elsewhere. -/
  weilMatrixCoeff_eq : ∀ g ∈ localLevel n S₀ᶜ,
    weilMatrixCoeff b F F g = if g ∈ J ⊓ stdLevel E n then dataInner (S.hom T) F F else 0
  /-- The quotient of `⟨F, F⟩` by the index `stdLevelIndex J = [K₀ : J ∩ K₀]` is `c`. -/
  mass_eq : dataInner (S.hom T) F F / stdLevelIndex J = c
  /-- For every `v`, the datum `v ⊗ F` is clean (`IsClean`). -/
  clean (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns s t)))) :
    IsClean (integrated (S.hom T) v F)

lemma doubleDatum_apply (f f' : 𝒮 (S.hom T)) :
    doubleDatum f' f = boxProd homSigns_sum_source f
      (negSourceFactor S T • negSource.map (V := S.neg.hom T) f') := rfl

/-- The theta functional of `S ⊕ S⁻, T` at the doubled datum is `conj (θ f') * θ f`. -/
lemma theta_doubleDatum (f f' : 𝒮 (S.hom T)) :
    θ ((S.sum S.neg).hom T) (doubleDatum f' f) = conj (θ (S.hom T) f') * θ (S.hom T) f := by
  rw [doubleDatum_apply, theta_boxProd_source, theta_negSourceFactor_smul, mul_comm]

/-- The Heisenberg operator of a map on `S ⊕ S⁻` with blocks `X`, `Y` moves the first factor of
`f ⊠ f'` by `X` and the second by `Y`. -/
lemma rho_fromCols_boxProd (f : 𝒮 (S.hom T)) (f' : 𝒮 (S.neg.hom T)) (X Y : Matrix m n (𝔸 E)) :
    ((S.sum S.neg).hom T).ϱ (matrixToVec (fromCols X Y)) (boxProd homSigns_sum_source f f') =
      boxProd homSigns_sum_source ((S.hom T).ϱ (matrixToVec X) f)
        ((S.neg.hom T).ϱ (matrixToVec Y) f') :=
  rho_boxProd ..

/-- The value of the doubled datum `doubleDatum f' f` at a map on `S ⊕ S⁻` with blocks `X`, `Y` is
the value of `f` at `X` times the conjugate value of `f'` at `u⁻¹ Y`. Here `u = normNegOneIdele E`
is the idele by which the point of `S⁻` differs from the point of `S`. -/
lemma doubleDatum_apply_fromCols (f f' : 𝒮 (S.hom T)) (X Y : Matrix m n (𝔸 E)) :
    doubleDatum f' f (matrixToVec (fromCols X Y)) =
      f (matrixToVec X) * conj (f' ((normNegOneIdele E)⁻¹ • matrixToVec Y)) := by
  have h_neg : (negSource (E := E) (s := s) (s' := t)).φ (matrixToVec Y) =
      (normNegOneIdele E)⁻¹ • matrixToVec Y := rfl
  -- The value at a vector is `θ` of the translate, and `θ` is multiplicative on `⊠`.
  rw [doubleDatum_apply, ← theta_rho, rho_fromCols_boxProd, theta_boxProd_source, map_smul,
    ← CoordChange.map_rho, theta_negSourceFactor_smul, theta_rho, theta_rho, h_neg]

/-- The Heisenberg operator of a map on `S ⊕ S⁻` that vanishes on `S⁻` moves only the factor `f` of
`doubleDatum f' f`. -/
lemma rho_fromCols_zero_doubleDatum (f f' : 𝒮 (S.hom T)) (X : Matrix m n (𝔸 E)) :
    ((S.sum S.neg).hom T).ϱ (matrixToVec (fromCols X 0)) (doubleDatum f' f) =
      doubleDatum f' ((S.hom T).ϱ (matrixToVec X) f) := by
  simp [doubleDatum_apply, rho_fromCols_boxProd]

/-- For a rational isometry `δ` of `S`, the zero term of the Siegel–Weil formula along the graph of
`δ`, taken at the doubled datum `doubleDatum f' f`, is the matrix coefficient `⟨f', ω(δ⁻¹, 1) f⟩`
of the Weil representation `ω = pairWeil S T 1 b` twisted by the character `b`. -/
lemma zeroTerm_graphSplitting (b : AutChar E) (δ : U S.J) (f f' : 𝒮 (S.hom T)) :
    (graphSplitting S δ).lagrangian.zeroTerm T (doubleDatum f' f) =
      weilMatrixCoeff b f f' (S.ratEmbed δ⁻¹) := by
  -- Both sides are means over the adelic vectors modulo the rational ones: the left one by the
  -- formula for the zero term, the right one after the change of variables `P`.
  let P : Matrix (m × n) (m × n) (𝔸 E) := (S.hom T).x⁻¹.val * (T.J⁻¹ ⊗ₖ S.Jᵀ).map toAdele
  have hP_rat : ∀ x ∈ ratVectors E (m × n), P.toLin' x ∈ (S.hom T).ratVectors := by
    simp +contextual [P, map_mulVec_mem_ratVectors, mem_ratVectors_iff]
  have hP_unit : IsUnit P := by
    have hT : IsUnit (T.x⁻¹.val * T.J⁻¹.map toAdele) := by simp [map_J_inv]
    have hS : IsUnit (S.J.map toAdele * S.x.val)ᵀ := by simp [isUnit_transpose, S.map_J]
    simp only [P, hom_point_inv_mul_kronecker]
    exact (kroneckerGL hT.unit hS.unit).isUnit
  have h_per : IsContPeriodic (S.hom T).ratVectors fun x : m × n → 𝔸 E ↦
      pairWeil S T 1 b (S.ratEmbed δ⁻¹, 1) f x * conj (f' x) := by
    obtain ⟨h_invariant, -⟩ := (S.hom T).isThetaFunctional_rawTheta
    apply h_invariant.isContPeriodic h_invariant
  rw [weilMatrixCoeff, dataInner_eq_quotMean, zeroTerm_lagrangian_eq_theta, theta_apply,
    Splitting.zeroTerm_apply, ← quotMean_comp (ratVectors E (m × n)) P.toLin' h_per hP_rat
      (mulVec_surjective_iff_isUnit.2 hP_unit)]
  -- It remains to compare the integrands at `x`. Let `M` be the matrix of `P *ᵥ x`.
  congr! with x
  let M : Matrix m n (𝔸 E) := vecToMatrix (P *ᵥ x)
  have h_frame : ((graphSplitting S δ).homSource T).kAdelic *ᵥ x =
      matrixToVec (fromCols (M * (S.ratEmbed δ⁻¹).adeleMatrix) (normNegOneIdele E • M)) := by
    dsimp only [M, P, kAdelic, homSource, graphSplitting]
    simp_rw [hom_point_inv_mul_kronecker, kronecker_mulVec_eq_matrixToVec, adeleMatrix_ratEmbed]
    simp [Space.sum, Space.neg, ← U.form_mul_inv_eq, Matrix.mul_assoc,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks, fromCols_map]
  have h_rat : pairWeil S T 1 b (S.ratEmbed δ⁻¹, 1) f (P *ᵥ x) =
      f (matrixToVec (M * (S.ratEmbed δ⁻¹).adeleMatrix)) := by
    rw [pairWeil_of_mem_Gamma S T 1 b ⟨δ⁻¹, rfl⟩ (one_mem _), kronecker_mulVec_eq_matrixToVec]
    simp [M]
  have h_scale : (normNegOneIdele E)⁻¹ • matrixToVec (normNegOneIdele E • M) = P *ᵥ x :=
    inv_smul_smul (normNegOneIdele E) (P *ᵥ x)
  rw [mulVec_zero, zero_add, h_frame, doubleDatum_apply_fromCols, h_scale, ← h_rat]
  rfl

/-- Let the isotropic frame of a complete splitting `D` of `S ⊕ S⁻` have blocks `K` (in `S`) and
`K'` (in `S⁻`), and let `K' c = 0`, so that the columns of `K c` are vectors of `S` in the
Lagrangian of `D`. Then the zero term at `doubleDatum f' f` does not change when `f` is moved by the
Heisenberg operator of `X⁻¹ Z Yᴴ ε`, where `Z` is any adelic matrix, `X` is the dual frame of `T`,
`Y` holds the adelic coordinates of `K c` and `ε` is the standard form. -/
lemma zeroTerm_doubleDatum_rho {p : Type} [Fintype p] [DecidableEq p]
    (D : CompleteSplitting (S.sum S.neg) p) {K K' : Matrix n p E} (hk : D.k = fromRows K K')
    {c : Matrix p n E} (hc : K' * c = 0) (Z : Matrix m n (𝔸 E)) (f f' : 𝒮 (S.hom T)) :
    D.lagrangian.zeroTerm T (doubleDatum f' ((S.hom T).ϱ
        (matrixToVec (T.dualFrame⁻¹.val * Z * ((S.coordMatrix 1 (K * c))ᴴ * stdForm E s))) f)) =
      D.lagrangian.zeroTerm T (doubleDatum f' f) := by
  -- The map on `S ⊕ S⁻` attached to `c` is the pairing with `K * c` on `S` and zero on `S⁻`.
  have h_block : (c.map toAdele)ᴴ * D.lCoord =
      fromCols ((S.coordMatrix 1 (K * c))ᴴ * stdForm E s) 0 := by
    simp [lCoord, kAdelic, ← map_inv, hk, hc, Space.sum, ← stdForm_sum, ← (c.map _)ᴴ.mul_assoc,
      ← conjTranspose_mul, ← Matrix.map_mul, -conjTranspose_map_toAdele, Matrix.mul_assoc,
      coordMatrix, fromRows_map, fromBlocks_mul_fromRows,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks]
  have h_along : (D.homSource T).kAdelic *ᵥ matrixToVec (Z * (c.map toAdele)ᴴ) = matrixToVec
    (fromCols
      (T.dualFrame⁻¹.val * Z * ((S.coordMatrix 1 (K * c))ᴴ * stdForm E s)) 0) := by
    rw [homSource_kAdelic, kronecker_mulVec_eq_matrixToVec]
    simp [h_block, Matrix.mul_assoc, -conjTranspose_map_toAdele]
  rw [← rho_fromCols_zero_doubleDatum, ← h_along, zeroTerm_lagrangian_eq_theta,
    zeroTerm_lagrangian_eq_theta, zeroTerm_rho_kAdelic]

/-- Moving the Heisenberg operator of `shiftMatrix s X Y *ᵥ z = X z Yᴴ ε` (`ε` the standard form)
through the Weil operator `pairWeil S T a b (g, 1)` turns the adelic coordinates
`Y = S.coordMatrix g c` of a rational matrix `c` at `g` into its coordinates at `1`. -/
lemma pairWeil_rho_shiftMatrix (a b : AutChar E) (g : G E s) (X : Matrix m m (𝔸 E))
    (c : Matrix n n E) (z : m × n → 𝔸 E) (f : 𝒮 (S.hom T)) :
    pairWeil S T a b (g, 1) ((S.hom T).ϱ (shiftMatrix s X (S.coordMatrix g c) *ᵥ z) f) =
      (S.hom T).ϱ (matrixToVec (X * vecToMatrix z * ((S.coordMatrix 1 c)ᴴ * stdForm E s)))
        (pairWeil S T a b (g, 1) f) := by
  have h_coord : (S.coordMatrix g c)ᴴ * stdForm E s * g⁻¹.adeleMatrix =
      (S.coordMatrix 1 c)ᴴ * stdForm E s := by
    have h_form : g⁻¹.adeleMatrixᴴ * (stdForm E s * g⁻¹.adeleMatrix) = stdForm E s := by
      rw [← Matrix.mul_assoc, conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix]
    simp [coordMatrix, h_form, Matrix.mul_assoc]
  have h_vec : (1 : Matrix m m (𝔸 E)) ⊗ₖ g⁻¹.adeleMatrixᵀ *ᵥ shiftMatrix s X (S.coordMatrix g c) *ᵥ
    z =
      matrixToVec (X * vecToMatrix z * ((S.coordMatrix 1 c)ᴴ * stdForm E s)) := by
    rw [kronecker_mulVec_eq_matrixToVec, kronecker_mulVec_eq_matrixToVec, ← h_coord]
    simp [Matrix.mul_assoc]
  simp [pairWeil, omega_rho, ← h_vec]

/-- Let `f` be a clean datum (`IsClean`), and let the isotropic frame of a complete splitting `D` of
`S ⊕ S⁻` have blocks `K` (in `S`) and `K'` (in `S⁻`). If the zero term along the Lagrangian of `D`
is not zero at the doubled datum of `f'` and `ω(g, 1) f`, where `ω = pairWeil S T a b`, then the
Lagrangian contains no nonzero vector of `S`: `K' c = 0` forces `K c = 0`. -/
lemma mul_eq_zero_of_zeroTerm_ne_zero {p : Type} [Fintype p] [DecidableEq p] {a b : AutChar E}
    {f f' : 𝒮 (S.hom T)} {g : G E s} (hf : IsClean f) (D : CompleteSplitting (S.sum S.neg) p)
    (h_ne : D.lagrangian.zeroTerm T (doubleDatum f' (pairWeil S T a b (g, 1) f)) ≠ 0)
    {K K' : Matrix n p E} (hk : D.k = fromRows K K') {c : Matrix p n E} (hc : K' * c = 0) :
    K * c = 0 := by
  obtain hs | ⟨A, Ψ, w, f₀, hA, hΨ, hΨ_inj, rfl⟩ := hf
  · -- All signs agree: the columns of `K * c` are isotropic in an anisotropic space.
    have h_form : (K * c)ᴴ * (S.J * (K * c)) = 0 := calc
      _ = cᴴ * (D.kᴴ * (S.sum S.neg).J * D.k) * c := by
        simp [hk, hc, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, fromBlocks_mul_fromRows,
          conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
      _ = 0 := by rw [D.gram_kk, Matrix.mul_zero, Matrix.zero_mul]
    exact ext_col fun j ↦ S.eq_zero_of_isotropic_of_definite hs _ (congrFun₂ h_form j j)
  · -- Otherwise the term is a bounded functional `ℓ` of the datum that is invariant under the
    -- translations attached to `K * c ≠ 0`. No point of the support of `Ψ` is orthogonal to all
    -- of them, as these points are injective at `w`; so `ℓ` vanishes at
    -- `(S.hom T).schrodingerOp A Ψ f₀`.
    by_contra hKc
    let ℓ : 𝒮 (S.hom T) →L[ℂ] ℂ :=
      D.lagrangian.zeroTerm T ∘L doubleDatum f' ∘L pairWeil S T a b (g, 1)
    have h_inv (z : m × n → 𝔸 E) (φ : 𝒮 (S.hom T)) :
        ℓ ((S.hom T).ϱ (shiftMatrix s T.dualFrame⁻¹.val (S.coordMatrix g (K * c)) *ᵥ z) φ) =
          ℓ φ := by
      simp only [ℓ, ContinuousLinearMap.comp_apply, pairWeil_rho_shiftMatrix,
        zeroTerm_doubleDatum_rho D hk hc]
    exact h_ne (map_schrodingerOp_eq_zero_of_invariant hA _ _ h_inv
      (fun y hy ↦ S.mul_coordMatrix_ne_zero hKc T.dualFrame⁻¹ (hΨ_inj y hy)) f₀)

/-- Let `f` be a clean datum (`IsClean`) and `L` a Lagrangian of `S ⊕ S⁻`. If the term of `L` in the
Siegel–Weil formula is not zero at the doubled datum of `f'` and `ω(g, 1) f`, where
`ω = pairWeil S T a b`, then `L` is the graph of a rational isometry of `S`. -/
lemma exists_graph_eq_of_zeroTerm_ne_zero {a b : AutChar E} {f : 𝒮 (S.hom T)} {g : G E s}
    {f' : 𝒮 (S.hom T)} (hf : IsClean f) (L : Lagrangian (S.sum S.neg))
    (h_ne : L.zeroTerm T (doubleDatum f' (pairWeil S T a b (g, 1) f)) ≠ 0) :
    ∃ δ : U S.J, (graphSplitting S δ⁻¹).lagrangian = L := by
  -- Write the frame of `L` as blocks `K` (in `S`) and `K'` (in `S⁻`). The term being nonzero forces
  -- `K'` to be invertible, and then `L` is the graph of the isometry `-K * K'⁻¹`.
  obtain ⟨⟨r, D⟩, rfl⟩ := L.completeSplitting
  obtain ⟨K, K', hk⟩ : ∃ K K' : Matrix n (Fin r) E, D.k = fromRows K K' :=
    ⟨D.k.toRows₁, D.k.toRows₂, D.k.fromRows_toRows.symm⟩
  have h_iso : Kᴴ * S.J * K = K'ᴴ * S.J * K' := by
    simpa [hk, add_neg_eq_zero, Matrix.mul_assoc, fromBlocks_mul_fromRows,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows] using D.gram_kk
  obtain rfl : card n = r := by simpa [← two_mul] using D.card_eq
  -- As the frame `D.k` has the left inverse `D.lᴴ * J`, multiplication by `K'` is injective, hence
  -- surjective by counting dimensions.
  have h_inj : Function.Injective (mulLeftLinearMap n E K') := by
    refine (injective_iff_map_eq_zero _).2 fun c (hc : K' * c = 0) ↦ ?_
    have hkc : D.k * c = 0 := by simp [hk, hc, mul_eq_zero_of_zeroTerm_ne_zero hf D h_ne hk hc]
    rw [← c.one_mul, ← D.gram_lk, Matrix.mul_assoc, hkc, Matrix.mul_zero]
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin (card n)) n E, K' * B = 1 :=
    ((mulLeftLinearMap n E K').linearEquivOfInjective h_inj
      (by simp [Module.finrank_matrix])).surjective 1
  have h_unitary : (-K * B)ᴴ * S.J * (-K * B) = S.J := calc
    _ = Bᴴ * (Kᴴ * S.J * K) * B := by simp [Matrix.mul_assoc]
    _ = (K' * B)ᴴ * S.J * (K' * B) := by simp only [h_iso, conjTranspose_mul, Matrix.mul_assoc]
    _ = S.J := by simp [hB]
  -- The graph lies in `L`, since its vector at `y` is `D.k *ᵥ (-B *ᵥ y)`; Lagrangians are maximal.
  refine ⟨(U.of (by simp) (-K * B) h_unitary)⁻¹, eq_of_le ?_⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨-B *ᵥ y, by simp [hk, hB]⟩

/-- Distinct isometries `δ` of `S` have distinct graphs, so `δ ↦ (graphSplitting S δ⁻¹).lagrangian`
is injective. -/
lemma graphSplitting_lagrangian_injective :
    Function.Injective fun δ : U S.J ↦ (graphSplitting S δ⁻¹).lagrangian := by
  -- Equal graphs have frames `(δ'⁻¹, -1) = (δ⁻¹, -1) * c`; the lower block forces `c = 1`.
  intro δ δ' h_eq
  have h_frames : ∃ c : Matrix n n E, (graphSplitting S δ⁻¹).k * c = (graphSplitting S δ'⁻¹).k :=
    Filling.exists_mul_eq_of_col_mem_range fun i ↦ h_eq.ge ⟨_, mulVec_single_one _ i⟩
  -- `-coe_units_inv` keeps the inverse of a unit from turning into a matrix inverse.
  simpa [fromRows_ext_iff, ← Units.ext_iff, -coe_units_inv] using h_frames

/-- For spaces `S`, `T` with data `f`, `f'`, the conjugate theta kernel of `f'` at
`(g', x)` times the theta kernel of `f` at `(g, x)` is the theta kernel of the pair `S ⊕ S⁻, T` at
`x`, acting by `splitWeil`, and the doubled datum `doubleDatum` of `ω(g', 1) f'` and `ω(g, 1) f`.
Here `θ` is the theta functional and `ω` is `pairWeil` with characters `a`, `b`; at a point `(g, 1)`
the character `a` does not matter and is taken to be `1`. -/
lemma theta_splitWeil_doubleDatum (a b : AutChar E) (f f' : 𝒮 (S.hom T)) (g g' : G E s)
    (x : G E t) :
    θ ((S.sum S.neg).hom T) (splitWeil (S.sum S.neg) T (1, x)
        (doubleDatum (pairWeil S T 1 b (g', 1) f') (pairWeil S T 1 b (g, 1) f))) =
      conj (θ (S.hom T) (pairWeil S T a b (g', x) f')) *
        θ (S.hom T) (pairWeil S T a b (g, x) f) := by
  -- At `(1, x)` the second character does not matter; `b'` is the one that negation produces.
  let b' : AutChar E := b⁻¹ * upsilonU1 ^ card m
  have h_char : splitWeil (S.sum S.neg) T (1, x) =
      pairWeil (S.sum S.neg) T (a * (a⁻¹ * upsilonU1 ^ card n)) b' (.sum (1, neg 1), x) := by
    simp [pairWeil, ← two_mul, mk_one_one]
  have h_act (u u' : 𝒮 (S.hom T)) : splitWeil (S.sum S.neg) T (1, x) (doubleDatum u' u) =
      doubleDatum (pairWeil S T a b (1, x) u') (pairWeil S T a b' (1, x) u) := by
    rw [h_char, doubleDatum_apply, pairWeil_boxProd_source, map_smul, pairWeil_negSource a b,
      doubleDatum_apply]
  have h_comp (c : AutChar E) (k : G E s) (u : 𝒮 (S.hom T)) :
      pairWeil S T a c (1, x) (pairWeil S T 1 b (k, 1) u) = pairWeil S T a b (k, x) u := by
    simp [pairWeil, ← map_mul, rep_apply_apply, smul_smul, mul_comm (a.val x.det : ℂ)]
  rw [h_act, h_comp, h_comp, theta_doubleDatum]

/-- For a rational isometry `δ` of `S`, the zero term of the Lagrangian `{(δ⁻¹ y, -y)}` of
`S ⊕ S⁻`, at the doubled datum of `ω(g', 1) f'` and `ω(g, 1) f`, is the matrix coefficient
`⟨f', ω(g'⁻¹ δ g, 1) f⟩`. -/
lemma zeroTerm_graphSplitting_doubleDatum (b : AutChar E) (f f' : 𝒮 (S.hom T)) (g g' : G E s)
    (δ : U S.J) :
    (graphSplitting S δ⁻¹).lagrangian.zeroTerm T
        (doubleDatum (pairWeil S T 1 b (g', 1) f') (pairWeil S T 1 b (g, 1) f)) =
      weilMatrixCoeff b f f' (g'⁻¹ * (S.ratEmbed δ * g)) := by
  rw [zeroTerm_graphSplitting b, weilMatrixCoeff, ← dataInner_pairWeil _ _ 1 b (g'⁻¹, 1)]
  simp [← mul_apply_eq_comp, ← map_mul, mk_one_one]

/-- Doubling. Let `T` have rank `m`, `S` rank `n`, with `2 n < m`, and let the datum `f` be clean
(`IsClean`: only graphs of isometries have nonzero terms). The integral over `[U(T)]` of the theta
kernel of `f` at `g` times the conjugate kernel of any datum `f'` at `g'` is the volume of `[U(T)]`
times the sum over the rational points `γ` of `U(S)` of `⟨f', ω(g'⁻¹ γ g) f⟩`. -/
theorem integral_conj_theta_mul_theta (h_rank : 2 * card n < card m) (a b : AutChar E)
    {f : 𝒮 (S.hom T)} (hf : IsClean f) (f' : 𝒮 (S.hom T)) (g g' : G E s) :
    ∫ x : G E t, conj (θ (S.hom T) (pairWeil S T a b (g', x) f')) *
        θ (S.hom T) (pairWeil S T a b (g, x) f) ∂T.quotMeasure =
      T.quotMeasure.real Set.univ * ∑' γ : S.Γ, weilMatrixCoeff b f f' (g'⁻¹ * (γ * g)) := by
  -- Siegel–Weil turns the integral into a sum over the Lagrangians of `S ⊕ S⁻`; only the graphs
  -- of isometries contribute, each once.
  let d : 𝒮 ((S.sum S.neg).hom T) :=
    doubleDatum (pairWeil S T 1 b (g', 1) f') (pairWeil S T 1 b (g, 1) f)
  let e : U S.J ≃ S.Γ := .ofInjective _ S.ratEmbed_injective
  have h_support : Function.support (fun L : Lagrangian (S.sum S.neg) ↦ L.zeroTerm T d) ⊆
      Set.range fun δ : U S.J ↦ (graphSplitting S δ⁻¹).lagrangian :=
    exists_graph_eq_of_zeroTerm_ne_zero hf
  obtain ⟨-, h_integral⟩ := (siegel_weil T (graphSplitting S 1) h_rank).2 d
  calc _ = T.quotMeasure.real Set.univ * ∑' L : Lagrangian (S.sum S.neg), L.zeroTerm T d := by
        simp_rw [← theta_splitWeil_doubleDatum a b, ← h_integral, d]
    _ = _ := by
        rw [← graphSplitting_lagrangian_injective.tsum_eq h_support, ← e.tsum_eq]
        exact congrArg _ (tsum_congr (zeroTerm_graphSplitting_doubleDatum b f f' g g'))

open ContinuousLinearMap in
/-- Let the rank of `T` exceed twice that of `S`. There is a finite constant `C` such that, with
absolute values inside, both sides of the doubling identity (the integral of the product of two
theta kernels over `[U(T)]` and the sum of matrix coefficients over the rational points of `U(S)`)
are at most `C ‖ω(g') f'‖ ‖ω(g) f‖`. -/
lemma exists_doubling_bound (h_rank : 2 * card n < card m) : ∃ C : ENNReal, C ≠ ⊤ ∧
    ∀ (a b : AutChar E) (f f' : 𝒮 (S.hom T)) (g g' : G E s),
      ∫⁻ x : G E t, ‖conj (θ (S.hom T) (pairWeil S T a b (g', x) f')) *
          θ (S.hom T) (pairWeil S T a b (g, x) f)‖ₑ ∂T.quotMeasure ≤
        C * (‖pairWeil S T 1 b (g', 1) f'‖ₑ * ‖pairWeil S T 1 b (g, 1) f‖ₑ) ∧
      ∑' γ : S.Γ, ‖weilMatrixCoeff b f f' (g'⁻¹ * (γ * g))‖ₑ ≤
        C * (‖pairWeil S T 1 b (g', 1) f'‖ₑ * ‖pairWeil S T 1 b (g, 1) f‖ₑ) := by
  -- The theta kernel of `S ⊕ S⁻, T` at a datum `d` is at most `N x * ‖d‖` with `N` integrable, and
  -- the sum `Z` of the norms of the terms of the graphs is finite by the Siegel–Weil theorem.
  obtain ⟨N, hN_meas, hN_int, hN⟩ := theta_normalisedTorus_le T (graphSplitting S 1) h_rank
  have h_kernel (x : G E t) (d : 𝒮 ((S.sum S.neg).hom T)) :
      ‖θ ((S.sum S.neg).hom T) (splitWeil (S.sum S.neg) T (1, x) d)‖ₑ ≤ N x * ‖d‖ₑ := by
    simpa [-theta_apply] using hN x 0 d
  let Z : ENNReal := ∑' δ : U S.J, ‖(graphSplitting S δ⁻¹).lagrangian.zeroTerm T‖ₑ
  have hZ : Z ≠ ⊤ := tsum_enorm_ne_top_iff_summable_norm.2 <|
    (siegel_weil T (graphSplitting S 1) h_rank).1.comp_injective graphSplitting_lagrangian_injective
  refine ⟨(∫⁻ x, N x ∂T.quotMeasure + Z) * ‖doubleDatum (S := S) (T := T)‖ₑ, by finiteness,
    fun a b f f' g g' ↦ ?_⟩
  let d : 𝒮 ((S.sum S.neg).hom T) :=
    doubleDatum (pairWeil S T 1 b (g', 1) f') (pairWeil S T 1 b (g, 1) f)
  have hd : ‖d‖ₑ ≤ ‖doubleDatum (S := S) (T := T)‖ₑ *
      (‖pairWeil S T 1 b (g', 1) f'‖ₑ * ‖pairWeil S T 1 b (g, 1) f‖ₑ) :=
    (le_opENorm₂ ..).trans_eq (mul_assoc ..)
  constructor
  · calc _ ≤ (∫⁻ x, N x ∂T.quotMeasure) * ‖d‖ₑ := by
          simp_rw [← theta_splitWeil_doubleDatum a b, ← lintegral_mul_const _ hN_meas]
          exact lintegral_mono fun x ↦ h_kernel x d
      _ ≤ _ := by grw [hd, mul_assoc, ← le_self_add]
  · let e : U S.J ≃ S.Γ := .ofInjective _ S.ratEmbed_injective
    calc _ ≤ Z * ‖d‖ₑ := by
          rw [← e.tsum_eq, ← ENNReal.tsum_mul_right]
          refine ENNReal.tsum_le_tsum fun δ ↦ .trans (le_of_eq ?_) (le_opENorm _ d)
          exact congrArg enorm (zeroTerm_graphSplitting_doubleDatum b f f' g g' δ).symm
      _ ≤ _ := by grw [hd, mul_assoc, ← le_add_self]

open ContinuousLinearMap in
/-- Let the rank of `T` exceed twice that of `S`. For any data `f`, `f'`, both sides of the doubling
identity, with absolute values inside (the integral over `[U(T)]` and the sum over the rational
points of `U(S)`), are at most a finite constant times a common power of the heights `S.height`
of `g` and `g'`. -/
lemma exists_doubling_le_height (h_rank : 2 * card n < card m) (a b : AutChar E)
    (f f' : 𝒮 (S.hom T)) : ∃ (l : ℕ) (C : ENNReal), C ≠ ⊤ ∧ ∀ g g' : G E s,
      ∫⁻ x : G E t, ‖conj (θ (S.hom T) (pairWeil S T a b (g', x) f')) *
          θ (S.hom T) (pairWeil S T a b (g, x) f)‖ₑ ∂T.quotMeasure ≤
        C * (.ofReal (S.height g' ^ l) * .ofReal (S.height g ^ l)) ∧
      ∑' γ : S.Γ, ‖weilMatrixCoeff b f f' (g'⁻¹ * (γ * g))‖ₑ ≤
        C * (.ofReal (S.height g' ^ l) * .ofReal (S.height g ^ l)) := by
  -- Both sides are invariant under rational points, so `g` may be replaced by a point `η g * g` at
  -- which `ω` grows at most like a power of the height.
  obtain ⟨C, hC, h_bound⟩ := exists_doubling_bound (S := S) (T := T) h_rank
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ∀ g : G E s, ∃ γ ∈ S.Γ,
      ‖pairWeil S T 1 b (γ * g, 1)‖ ≤ 2 ^ l * S.height g ^ l :=
    ((pairThetaKer S T 1 b).swap.eventually_exists_norm_omega_le_mul_height_pow 1).exists
  choose η hη h_growth using hl
  have h_norm (φ : 𝒮 (S.hom T)) (g : G E s) : ‖pairWeil S T 1 b (η g * g, 1) φ‖ₑ ≤
      2 ^ l * ‖φ‖ₑ * .ofReal (S.height g ^ l) := by
    grw [le_opENorm, ← ofReal_norm, h_growth, ENNReal.ofReal_mul (by positivity), mul_right_comm]
    simp
  refine ⟨l, C * (2 ^ l * ‖f'‖ₑ * (2 ^ l * ‖f‖ₑ)), by finiteness, fun g g' ↦ ?_⟩
  have h_inv (φ : 𝒮 (S.hom T)) (g : G E s) (x : G E t) :
      θ (S.hom T) (pairWeil S T a b (η g * g, x) φ) = θ (S.hom T) (pairWeil S T a b (g, x) φ) :=
    (pairThetaKer S T a b).theta_rat_mul _ (hη g) g
  let e : S.Γ ≃ S.Γ := .trans (.mulLeft ⟨η g', hη g'⟩⁻¹) (.mulRight ⟨η g, hη g⟩)
  have h_shift : ∑' γ : S.Γ, ‖weilMatrixCoeff b f f' (g'⁻¹ * (γ * g))‖ₑ =
      ∑' γ : S.Γ, ‖weilMatrixCoeff b f f' ((η g' * g')⁻¹ * (γ * (η g * g)))‖ₑ := by
    rw [← e.tsum_eq]
    simp [e, mul_assoc]
  have h_moved := h_bound a b f f' (η g * g) (η g' * g')
  simp only [h_inv, ← h_shift] at h_moved
  grw [h_norm, h_norm, mul_mul_mul_comm, ← mul_assoc C] at h_moved
  exact h_moved

omit [WeilData E] in
/-- Unfolding: `((g', g), γ) ↦ (g', g'⁻¹ * (γ * g))` carries the measure of
`[U(S)] × [U(S)] × Γ` (counting measure on the rational points `Γ`) to that of
`[U(S)] × U(S)(𝔸)`. -/
lemma measurePreserving_quotMeasure_unfold (S : Space E n s) :
    MeasurePreserving (fun p : (G E s × G E s) × S.Γ ↦ (p.1.1, p.1.1⁻¹ * (p.2 * p.1.2)))
      ((S.quotMeasure.prod S.quotMeasure).prod .count) (S.quotMeasure.prod volume) :=
  -- Reassociate, map `(g, γ)` to `γ * g`, then translate the second component by `g'⁻¹`.
  (measurePreserving_prod_inv_mul S.quotMeasure volume).comp <|
    ((MeasurePreserving.id S.quotMeasure).prod measurePreserving_orbitMeasure).comp
      (measurePreserving_prodAssoc S.quotMeasure S.quotMeasure Measure.count)

omit [WeilData E] in
/-- If `‖y g‖ * height g ^ l ≤ B` and `‖y' g‖ * height g ^ l ≤ B'` for all `g`, then a constant `C`
times the two powers of the heights, weighted by `‖y' g'‖ * ‖y g‖`, is at most `C B' B`. -/
lemma enorm_mul_height_pow_le {y y' : G E s → ℂ} {l : ℕ} {B B' : ℝ}
    (hB : ∀ g : G E s, ‖y g‖ * S.height g ^ l ≤ B)
    (hB' : ∀ g : G E s, ‖y' g‖ * S.height g ^ l ≤ B') (C : ENNReal) (g g' : G E s) :
    ‖y' g'‖ₑ * ‖y g‖ₑ * (C * (.ofReal (S.height g' ^ l) * .ofReal (S.height g ^ l))) ≤
      C * (.ofReal B' * .ofReal B) :=
  calc _ = C * (.ofReal (‖y' g'‖ * S.height g' ^ l) * .ofReal (‖y g‖ * S.height g ^ l)) := by
        simp only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
        ring
    _ ≤ C * (.ofReal B' * .ofReal B) := by grw [hB, hB']

open ContinuousLinearMap Continuous in
/-- The inner product formula before the choice of a sharp datum. Let `2 n < m` for the ranks of
`S`, `T`, let `f` be clean (`IsClean`) and `f'` any datum (by default `f`); `a`, `b` are the
characters that twist the Weil representation `ω`. For automorphic `y`, `y'` of rapid decay
(`rapidFunctions`), the Petersson product of the theta lifts `⟨Θ_{f'} y', Θ_f y⟩` (`lift`,
`petersson`) is the volume of `[U(T)]` times `∫ ⟨f', ω(g) f⟩ ⟨y', R(g) y⟩ dg` over the adelic
points of `U(S)`, with `⟨f', ω(g) f⟩ = weilMatrixCoeff b f f' g` and `R` the right translation,
and this integral converges absolutely. -/
theorem inner_product_formula (h_rank : 2 * card n < card m) (a b : AutChar E)
    {f : 𝒮 (S.hom T)} (hf : IsClean f) {y y' : G E s → ℂ} (hy : y ∈ S.rapidFunctions)
    (hy' : y' ∈ S.rapidFunctions) (f' : 𝒮 (S.hom T) := f) :
    let k (g : G E s) : ℂ :=
      weilMatrixCoeff b f f' g * S.petersson y' (rightRegular ℂ (G E s) ℂ g y)
    Integrable k ∧
    T.petersson (lift (pairThetaKer S T a b) f' y') (lift (pairThetaKer S T a b) f y) =
      T.quotMeasure.real Set.univ * ∫ g : G E s, k g := by
  -- Integrate the doubling identity against `conj (y' g') * y g` over `[U(S)] × [U(S)]`; the sum
  -- over the rational points unfolds one of the two integrals.
  let Θ (g g' : G E s) (x : G E t) : ℂ :=
    conj (θ (S.hom T) (pairWeil S T a b (g', x) f')) * θ (S.hom T) (pairWeil S T a b (g, x) f)
  let Φ (p : G E s × G E s) : ℂ := weilMatrixCoeff b f f' p.2 * (conj (y' p.1) * y (p.1 * p.2))
  obtain ⟨hy_aut, hy_rapid⟩ := hy
  obtain ⟨hy'_aut, hy'_rapid⟩ := hy'
  have hy_cont : Continuous y := hy_aut.continuous
  have hy'_cont : Continuous y' := hy'_aut.continuous
  -- Convergence: the decay of `y` and `y'` beats the powers of the heights.
  obtain ⟨l, C, hC, h_bound⟩ := exists_doubling_le_height h_rank a b f f'
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ g : G E s, ‖y g‖ * S.height g ^ l ≤ B := hy_rapid l
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, ∀ g : G E s, ‖y' g‖ * S.height g ^ l ≤ B' := hy'_rapid l
  have h_finite : ∫⁻ _ : G E s × G E s, C * (.ofReal B' * .ofReal B)
      ∂S.quotMeasure.prod S.quotMeasure < ⊤ := lintegral_const_lt_top (by finiteness)
  -- Unfolding turns the double integral of the sum over `S.Γ` into the integral of `Φ`.
  have h_unfold := measurePreserving_quotMeasure_unfold S
  have hΦ_unfold (g g' : G E s) (γ : S.Γ) : Φ (g', g'⁻¹ * (γ * g)) =
      conj (y' g') * y g * weilMatrixCoeff b f f' (g'⁻¹ * (γ * g)) := by
    simp only [Φ, mul_inv_cancel_left, hy_aut.rat_mul γ γ.2]
    exact mul_comm ..
  have hΦ : Integrable Φ (S.quotMeasure.prod volume) := by
    refine ⟨aestronglyMeasurable (by fun_prop), h_finite.trans_le' ?_⟩
    grw [← h_unfold.lintegral_comp (by fun_prop), lintegral_prod_le]
    gcongr with p
    calc ∫⁻ γ : S.Γ, ‖Φ (p.1, p.1⁻¹ * (γ * p.2))‖ₑ ∂.count
        = ‖y' p.1‖ₑ * ‖y p.2‖ₑ * ∑' γ : S.Γ, ‖weilMatrixCoeff b f f' (p.1⁻¹ * (γ * p.2))‖ₑ := by
          simp [lintegral_count, hΦ_unfold, enorm_mul, ENNReal.tsum_mul_left]
      _ ≤ _ := by grw [(h_bound p.2 p.1).2, enorm_mul_height_pow_le hB hB']
  have h_swap : Integrable
      (Function.uncurry fun (p : G E s × G E s) x ↦ conj (y' p.1) * y p.2 * Θ p.2 p.1 x)
      ((S.quotMeasure.prod S.quotMeasure).prod T.quotMeasure) := by
    refine ⟨by fun_prop, h_finite.trans_le' ?_⟩
    grw [lintegral_prod_le]
    gcongr with p
    calc ∫⁻ x, ‖conj (y' p.1) * y p.2 * Θ p.2 p.1 x‖ₑ ∂T.quotMeasure
        = ‖y' p.1‖ₑ * ‖y p.2‖ₑ * ∫⁻ x, ‖Θ p.2 p.1 x‖ₑ ∂T.quotMeasure := by
          simp [enorm_mul, lintegral_const_mul', ENNReal.mul_eq_top]
      _ ≤ _ := by grw [(h_bound p.2 p.1).1, enorm_mul_height_pow_le hB hB']
  have h_fubini (g : G E s) : weilMatrixCoeff b f f' g *
      S.petersson y' (rightRegular ℂ (G E s) ℂ g y) = ∫ g', Φ (g', g) ∂S.quotMeasure := by
    simp [Space.petersson, Φ, integral_const_mul]
  simp only [h_fubini]
  refine ⟨hΦ.integral_prod_right, ?_⟩
  calc _ = ∫ x, ∫ p : G E s × G E s, conj (y' p.1) * y p.2 * Θ p.2 p.1 x
          ∂S.quotMeasure.prod S.quotMeasure ∂T.quotMeasure := by
        simp_rw [petersson, lift, ← integral_conj, ← integral_prod_mul]
        congr! 4 with x p
        simp only [Θ, map_mul]
        ring
    _ = ∫ p : G E s × G E s, T.quotMeasure.real Set.univ *
          ∑' γ : S.Γ, Φ (p.1, p.1⁻¹ * (γ * p.2)) ∂S.quotMeasure.prod S.quotMeasure := by
        rw [← integral_integral_swap h_swap]
        simp_rw [integral_const_mul (conj (y' _) * y _), Θ,
          integral_conj_theta_mul_theta h_rank a b hf, hΦ_unfold, tsum_mul_left]
        exact integral_congr_ae (.of_forall fun p ↦ mul_left_comm ..)
    _ = T.quotMeasure.real Set.univ * ∫ g, ∫ g', Φ (g', g) ∂S.quotMeasure := by
        rw [integral_const_mul, ← integral_prod_symm _ hΦ, ← (h_unfold.fubini hΦ).2]
        simp_rw [integral_count_eq_tsum]

/-! ### The coefficient of the vacuum -/

/-- Let `f` be a vacuum above `A` (fixed by `projOn` at `A`), let the finite point `γ` be supported
on `A` and its conjugate, and let `g` be integral at `A`. Then `⟨f, ω(γ g, 1) f⟩` is
`⟨f, ω(g, 1) f⟩` times the vacuum coefficient `vacuumCoeff (card m) b γ`, the inverse of the product
of `b (det γ)` and the `card m`-th power of the multiplier of `γ`. -/
lemma weilMatrixCoeff_mul {A : Set (FinPlace E)} (b : AutChar E) {f : 𝒮 (S.hom T)}
    (hf : projOn (S.hom T) A f = f) {γ : Gf E n} (hγ : γ ∈ supportedOn n A) {g : G E s}
    (hg : g.2 ∈ localLevel n A) :
    weilMatrixCoeff b f f (γ * g) = vacuumCoeff (card m) b γ * weilMatrixCoeff b f f g := by
  -- The vector `u = ω(g, 1) f` is again a vacuum above `A`, so the projection of `ω(γ, 1) u` is
  -- a multiple of `u`.
  set u : 𝒮 (S.hom T) := pairWeil S T 1 b (g, 1) f with hu
  have hu_vac : projOn (S.hom T) A u = u :=
    projOn_pairWeil hf (g, 1) fun w hw ↦ onHom_atPlace_mem (hg w hw) (by simp)
  have h_char : pairChar (s' := t) 1 b ((γ : G E s), 1) = (b.1 (detFin 1 γ) : ℂ)⁻¹ := by
    -- The determinant of a finite point does not depend on the signs.
    have h_det : detFin 1 γ = detFin s γ := by ext <;> simp
    change _ = (Circle.coeHom (b.1 (detFin 1 γ)))⁻¹
    simp [pairChar, h_det]
  have h_mult : finMultiplier (onHom (s' := t) ((γ : G E s), 1)).2⁻¹ =
      finMultiplier γ ^ card m := by simp [finMultiplier_inv, finMultiplier_onHom_left]
  have h_proj : projOn (S.hom T) A (pairWeil S T 1 b ((γ : G E s), 1) u) =
      vacuumCoeff (card m) b γ • u := by
    have h_fin : onHom (s' := t) ((γ : G E s), 1) = ↑(onHom (s' := t) ((γ : G E s), 1)).2 :=
      onHom_fin γ 1
    rw [pairWeil_apply, map_smul, h_fin, projOn_omega _ (onHom_mem_supportedOn hγ (one_mem _))
      hu_vac,
      smul_smul, h_char, h_mult, vacuumCoeff, mul_inv]
  calc _ = dataInner (S.hom T) (projOn (S.hom T) A f) (pairWeil S T 1 b ((γ : G E s), 1) u) := by
        rw [hf, hu, rep_apply_apply, Prod.mk_mul_mk (γ : G E s) g, one_mul (1 : G E t)]
    _ = dataInner (S.hom T) f (vacuumCoeff (card m) b γ • u) := by rw [dataInner_projOn, h_proj]
    _ = vacuumCoeff (card m) b γ * weilMatrixCoeff b f f g := by rw [map_smul, smul_eq_mul]

/-! ### An integral isotropic frame -/

/-- If `2 n ≤ m` for the cardinalities of `n` and `m`, there is an `m × n` matrix `x` over the
integral adeles `Ô E` with `xᴴ x = 0` (an integral isotropic frame), some `n` of whose rows form the
identity matrix. -/
lemma exists_integral_isotropic_frame (h_rank : 2 * card n ≤ card m) :
    ∃ x : Matrix m n (𝔸f E), (∀ (i : m) (j : n), x i j ∈ Ô E) ∧ xᴴ * x = 0 ∧
      ∃ u : n ↪ m, ∀ i : n, x (u i) = Pi.single i 1 := by
  -- Pick `2 n` distinct rows; column `j` of `x` has `1` in row `ι (inl j)` and the integral element
  -- `ε = normNegOne` of norm `-1` in row `ι (inr j)`.
  obtain ⟨ι⟩ : Nonempty (n ⊕ n ↪ m) := Function.Embedding.nonempty_of_card_le (by grind [card_sum])
  let ε : 𝔸f E := Weil.normNegOne.val.val
  let col (j : n) : m → 𝔸f E := Pi.single (ι (.inl j)) 1 + Pi.single (ι (.inr j)) ε
  refine ⟨(of col)ᵀ, fun i j ↦ ?_, ?_, Function.Embedding.inl.trans ι, fun i ↦ ?_⟩
  · simp [col, ε, Pi.single_apply, ite_mem, add_mem]
  · -- Distinct columns have disjoint supports, and a column has norm `1 + ε̄ ε = 0`.
    refine Matrix.ext fun (j k : n) ↦ ?_
    have h_entry : ((of col)ᵀᴴ * (of col)ᵀ) j k = if j = k then 1 + star ε * ε else 0 := by
      by_cases h_eq : j = k <;> simp [col, Matrix.mul_apply, apply_ite star, Pi.single_apply,
        mul_add, add_mul, Finset.sum_add_distrib, h_eq, eq_comm (a := k), Function.swap]
    exact h_entry.trans (by simp [ε, star_normNegOne_mul_self])
  · simp [col, funext_iff, eq_comm, Pi.single_apply, Function.swap]

end New.SiegelWeil

end InnerProductFormula

end

end GrhPort5

-- Lib.SiegelWeil.UnramifiedSeries.RallisSeries
section GrhPort6

/-!
# The series of translates weighted by the coefficients of the vacuum

This file extends the bound on the coefficients of the vacuum to all sets of places, by induction
over the weights `New.SiegelWeil.stepWeight`. For `2 n < m` it proves that the coefficients are
absolutely summable and that the series `New.SiegelWeil.rallisSeries` converges uniformly. It proves
that the series keeps levels and forms, is multiplicative over the places and is injective. The last
section defines the sum of the coefficients `New.SiegelWeil.vacuumSum` and writes it as a product
over the pairs of conjugate places.

Let `G_f` be the finite adelic unitary group of rank `n` over the CM field `E`, and let `A` be a set
of finite places. The series `∑ mc(γ) R(γ) y` runs over the cosets `γ` of the points integral at
`A`; here `R` is right translation and `mc(γ)` is the coefficient of the vacuum for a second space
of rank `m`, of modulus `[γ L : L ∩ γ L] ^ (-m / 2)` for the standard lattice `L`. In the inner
product formula `A` is the set of the places off the level and its conjugate. For `2 n < m` the
coefficients are absolutely summable, and, if the character in `mc` is unramified on `A`
(`IsUnramifiedOn`: `b ∘ det` is trivial on the integral points supported on `A` and its conjugate),
the series is an injective operator on the bounded functions fixed by the integral points supported
on `A` and its conjugate.

Both facts come from counting lattices through neighbours. A lattice other than `L` is brought
nearer to `L` by a step at a place `w`. The weight `s_w` is the number of steps at `w` times
`q_w ^ (-m / 2)`, where `q_w` is the order of the residue field at `w`. For `2 n < m` it is at most
`1 / (q_w - 1)`, and at most `1 / ((q_w - 1) √q_w)` if `w` is split. If the `s_w` over `A` and its
conjugate add up to `ϱ ≤ 1 / 3`, the nontrivial cosets contribute at most `ϱ + ϱ ^ 2 + ⋯ ≤ 1 / 2`,
so the series is close to the identity. This holds for one place and its conjugate, because
`q_w ≥ 4` (under `WeilData E`, `E` has a primitive root of unity of order `5040`, hence the third
and fourth roots of unity), and for the places outside a finite set, because `∑ s_w` converges. The
series is multiplicative over the places, which gives all `A`. The last section writes the sum of
the coefficients as a product over the pairs of conjugate places.

## Main definitions and results

* `New.SiegelWeil.summable_norm_vacuumCoeff`: the coefficients are absolutely summable.
* `New.SiegelWeil.exists_form_eq_rallisSeries`: the series keeps forms and their levels.
* `New.SiegelWeil.rallisSeries_union`: the series is multiplicative over the places.
* `New.SiegelWeil.eq_zero_of_rallisSeries_eq_zero`: a function with series `0` is `0`.

Notions from other files:
* `localLevel n A`: the points of `G_f` integral at the places of `A`; `stdLevel E n`: the points
  integral at all finite places; `supportedOn n A`: the points with component `1` outside `A` and
  its conjugate, whose union is `A.conjClosure`.
* `HasLevel y K`: right translation by each point of `K` fixes the function `y` on the adelic points
  `G E s`, the products of a point of `GInf E s` (the real points, the only part that depends on the
  signs `s : n → ℤˣ`) and a point of `Gf E n`.
* `New.SiegelWeil.rallisSeries M b A y`: the series `∑ mc(q) R(q) y`, with coefficient
  `New.SiegelWeil.vacuumCoeff M b` and right translation taken at `New.SiegelWeil.cosetRep q`.
* `New.SiegelWeil.stepWeight n M w`: the number of steps at `w` to a neighbouring lattice times
  `q_w ^ (-M / 2)`.
* `New.SiegelWeil.IsUnramifiedOn`: `b ∘ det` is trivial on the integral finite points supported on
  `A` and its conjugate.

## Relation to the literature

Part of a known result: non-vanishing of theta lifts in large rank. See
`Lib.SiegelWeil.RallisInner.SharpData`. The series is the contribution of the unramified places to
Rallis' inner product formula, left as a sum over cosets instead of being evaluated as an L-value;
for the constant `1` in rank one it is evaluated in `New.vacuumSum_eq_L_div_eulerProd`. The count of
lattices uses neighbours in Kneser's sense; see M. Greenberg and J. Voight, Lattice methods for
algebraic modular forms on classical groups (2014), §5.
-/

noncomputable section

namespace New.SiegelWeil

open Matrix MeasureTheory Fintype Space Gf G WeilData NumberField Rows

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  {s : n → ℤˣ} {b : AutChar E} {A : Set (FinPlace E)} {y : G E s → ℂ}

/-! ### From few steps to all places -/

omit [DecidableEq n] in
/-- Induction over sets of places. Let `2 * card n < M`, and let `stepWeight n M w` be the number of
steps at `w` (lines in the `n`-space over the residue field, with a neighbour class) times
`q_w ^ (-M / 2)`. A property `P` of arbitrary (possibly infinite) sets of finite places holds for
all sets if two conditions hold: it holds for every `A` whose weights `stepWeight n M w`, summed
over `A` and its conjugates, add up to at most `1 / 3`; and it passes from `A₁` and `A₂` to
`A₁ ∪ A₂` whenever `A₂` is disjoint from `A₁` and its conjugate. -/
lemma induction_on_stepWeight {M : ℕ} (h_rank : 2 * card n < M) {P : Set (FinPlace E) → Prop}
    (h_small : ∀ A : Set (FinPlace E),
      ∑' w : A.conjClosure, ENNReal.ofReal (stepWeight n M w.val) ≤ 3⁻¹ → P A)
    (h_union : ∀ A₁ A₂ : Set (FinPlace E), Disjoint A₁.conjClosure A₂ → P A₁ → P A₂ → P (A₁ ∪ A₂))
    (A : Set (FinPlace E)) : P A := by
  -- The weights off a finite set `T` add up to at most `1 / 3`; split off the places of `T` and
  -- their conjugates one at a time.
  classical
  let weight (w : FinPlace E) : ENNReal := ENNReal.ofReal (stepWeight n M w)
  suffices h_induct : ∀ (T : Finset (FinPlace E)) (A : Set (FinPlace E)),
      ∑' w : (A.conjClosure \ T : Set (FinPlace E)), weight w ≤ 3⁻¹ → P A by
    obtain ⟨T, hT⟩ :
        ∃ T : Finset (FinPlace E), ∑' w : ((↑T)ᶜ : Set (FinPlace E)), weight w ≤ 3⁻¹ :=
      ((ENNReal.tendsto_tsum_compl_atTop_zero
        (summable_stepWeight h_rank).tsum_ofReal_ne_top).eventually
          (ge_mem_nhds (by norm_num))).exists
    exact h_induct T A ((ENNReal.tsum_mono_subtype weight (Set.sdiff_subset_compl _ _)).trans hT)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro A h_le
    exact h_small A (by rwa [Finset.coe_empty, Set.sdiff_empty] at h_le)
  | insert w T _ ih =>
    intro A h_le
    let W : Set (FinPlace E) := ({w} : Set (FinPlace E)).conjClosure
    have h_star (u : FinPlace E) : star u ∈ W ↔ u ∈ W := by simp [W, or_comm]
    have h_left : (A ∩ W).conjClosure ⊆ W := by
      rintro u (⟨-, huW⟩ | ⟨-, huW⟩)
      · exact huW
      · exact (h_star u).1 huW
    have h_off {u : FinPlace E} (huW : u ∉ W) (huT : u ∉ T) : u ∉ insert w T := by
      have h_ne : u ≠ w := fun h_eq ↦ huW (.inl h_eq)
      simp [h_ne, huT]
    have h_right : (A \ W).conjClosure \ T ⊆ A.conjClosure \ ↑(insert w T) := by
      rintro u ⟨(⟨huA, huW⟩ | ⟨huA, huW⟩), huT⟩
      · exact ⟨.inl huA, h_off huW huT⟩
      · exact ⟨.inr huA, h_off ((h_star u).not.1 huW) huT⟩
    have h_inter : P (A ∩ W) :=
      h_small _ ((ENNReal.tsum_mono_subtype weight h_left).trans
        (tsum_stepWeight_conjClosure_singleton_le h_rank w))
    have h_diff : P (A \ W) := ih _ ((ENNReal.tsum_mono_subtype weight h_right).trans h_le)
    rw [← Set.inter_union_sdiff A W]
    exact h_union _ _ (Set.disjoint_sdiff_right.mono_left h_left) h_inter h_diff

/-! ### Convergence, level and forms -/

/-- For `2 * card n < card m`, consider the numbers `vacuumCoeff (card m) b g = (b(det g) *
finMultiplier g ^ card m)⁻¹`. This is the factor by which `g` changes the vacuum matrix coefficient
when the second space has rank `m`. These numbers are absolutely summable over the representatives
`cosetRep q` of the cosets `q` of `Gf E n` modulo `localLevel n A`, the points integral at `A`. -/
theorem summable_norm_vacuumCoeff (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) :
    Summable fun q : Gf E n ⧸ localLevel n A ↦ ‖vacuumCoeff (card m) b (cosetRep q).val‖ := by
  refine induction_on_stepWeight h_rank (fun A hA ↦ ?_)
    (fun _ _ h_disj ↦ summable_norm_vacuumCoeff_union h_disj) A
  simpa using ENNReal.summable_toReal
    (ne_top_of_le_ne_top (by finiteness) (tsum_ofReal_norm_vacuumCoeff_le _ b hA))

/-- For `2 * card n < card m` and `y` bounded, the series `rallisSeries` converges uniformly: its
partial sums over finite sets of cosets tend to it uniformly. -/
lemma tendstoUniformly_rallisSeries (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) (hy : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C) :
    TendstoUniformly
      (fun (Q : Finset (Gf E n ⧸ localLevel n A)) (g : G E s) ↦
        ∑ q ∈ Q, vacuumCoeff (card m) b (cosetRep q).val * y (g * (1, (cosetRep q).val)))
      (rallisSeries (card m) b A y) Filter.atTop := by
  obtain ⟨C, hC⟩ := hy
  exact tendstoUniformly_tsum ((summable_norm_vacuumCoeff h_rank b A).mul_right C)
    fun q g ↦ norm_mul_le_of_le le_rfl (hC _)

/-- For `2 * card n < card m` and `y` bounded by `C`, the series `rallisSeries` is bounded by `C`
times the sum of the moduli of the coefficients of the vacuum. -/
lemma norm_rallisSeries_le (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) {C : ℝ} (hC : ∀ g : G E s, ‖y g‖ ≤ C) (g : G E s) :
    ‖rallisSeries (card m) b A y g‖ ≤
      (∑' q : Gf E n ⧸ localLevel n A, ‖vacuumCoeff (card m) b (cosetRep q).val‖) * C :=
  tsum_of_norm_bounded ((summable_norm_vacuumCoeff h_rank b A).hasSum.mul_right C)
    fun _ ↦ norm_mul_le_of_le le_rfl (hC _)

/-- For `2 * card n < card m` and `y` continuous and bounded, the series `rallisSeries` is
continuous. -/
lemma continuous_rallisSeries (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) (hy_cont : Continuous y) (hy_bdd : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C) :
    Continuous (rallisSeries (card m) b A y) :=
  (tendstoUniformly_rallisSeries h_rank b A hy_bdd).continuous
    (.of_forall fun _ ↦ by fun_prop)

/-- The series `rallisSeries M b A y` is `∑_q vacuumCoeff M b (cosetRep q) · R(cosetRep q) y`, a sum
of right translates of a function `y` on the adelic points `G E s`. The sum runs over the cosets
`q`, in the finite points, of the subgroup of points integral at `A`, with representatives supported
on `A` and its conjugate. The series commutes with left translations with no convergence hypothesis:
applied to `g' ↦ y (x * g')` and evaluated at `g`, it equals `rallisSeries M b A y` at `x * g`. -/
lemma rallisSeries_comp_mul_left (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) (y : G E s → ℂ)
    (x g : G E s) :
    rallisSeries M b A (fun g' : G E s ↦ y (x * g')) g = rallisSeries M b A y (x * g) := by
  simp only [rallisSeries, mul_assoc]

/-- For a natural number `M`, a character `b : AutChar E` and a set `A` of finite places,
`rallisSeries M b A y` is the series `∑ mc(q) R(q) y` of right translates of `y`. The sum runs over
the cosets `q` of the subgroup of finite points integral at `A`, and the coefficient
`vacuumCoeff M b` and the right translation are taken at the representative `cosetRep q`. The series
commutes with right translation: if the finite part `x.2` of `x` has component `1` at every place of
`A`, then the series of `g' ↦ y (g' * x)` at `g` equals the series of `y` at `g * x`. -/
lemma rallisSeries_comp_mul_right (M : ℕ) (b : AutChar E) (y : G E s → ℂ)
    {x : G E s} (hx : x.2 ∈ trivialOn n A) (g : G E s) :
    rallisSeries M b A (fun g' : G E s ↦ y (g' * x)) g = rallisSeries M b A y (g * x) := by
  have h_comm (q : Gf E n ⧸ localLevel n A) :
      ((1, (cosetRep q).val) : G E s) * x = x * (1, (cosetRep q).val) :=
    Prod.ext (by simp) (commute_supportedOn_trivialOn (cosetRep q).property hx).eq
  simp only [rallisSeries, mul_assoc, h_comm]

/-- Let `b ∘ det` be trivial on the integral points supported on `A` and its conjugate, and let `y`
be fixed by these points. A finite point `k` integral at `A` that fixes `y` also fixes
`rallisSeries M b A y`, the series of translates of `y` weighted by the coefficients of the
vacuum. -/
lemma rallisSeries_mul_of_mem_localLevel (hb : IsUnramifiedOn b n A) (M : ℕ)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A)) {k : Gf E n} (hk : k ∈ localLevel n A)
    (hk_fix : ∀ g : G E s, y (g * (1, k)) = y g) (g : G E s) :
    rallisSeries M b A y (g * (1, k)) = rallisSeries M b A y g := by
  -- Write `k = a * d` with `a` supported on `A` and its conjugate and `d` trivial at `A`. Both fix
  -- `y`; `d` commutes with the representatives, and `a` permutes the cosets.
  obtain ⟨a, ha : a ∈ supportedOn n A, d, hd : d ∈ trivialOn n A, rfl : k = a * d, -⟩ :=
    k.exists_supportedOn_mul_trivialOn A
  have d_int : d ∈ localLevel n A := fun w hw ↦ by simp [mem_trivialOn.1 hd w hw]
  have a_int : a ∈ localLevel n A := (mul_mem_cancel_right d_int).1 hk
  have a_level : a ∈ stdLevel E n ⊓ supportedOn n A :=
    Subgroup.mem_inf.2 ⟨(mem_stdLevel_iff_of_supportedOn ha).2 a_int, ha⟩
  have d_fix (g : G E s) : y (g * (1, d)) = y g := by
    rw [show g * (1, d) = g * (1, a⁻¹) * (1, a * d) by simp [mul_assoc], hk_fix,
      hy a⁻¹ (inv_mem a_level)]
  let term (g : G E s) (q : Gf E n ⧸ localLevel n A) : ℂ :=
    vacuumCoeff M b (cosetRep q).val * y (g * (1, (cosetRep q).val))
  have h_term (q : Gf E n ⧸ localLevel n A) : term (g * (1, a * d)) q = term g (a • q) := by
    set r : Gf E n := (cosetRep q).val with h_rep
    have hr : r ∈ supportedOn n A := (cosetRep q).property
    have h_coset : a • q = (a * r : Gf E n) := by
      rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, mk_cosetRep]
    have h_coeff : vacuumCoeff M b (a * r) = vacuumCoeff M b r := by
      simpa using vacuumCoeff_mul_mul_of_mem hb M a_level (one_mem _) r
    have h_comm : g * (1, a * d) * (1, r) = g * (1, a * r) * (1, d) := by
      simp [mul_assoc, (commute_supportedOn_trivialOn hr hd).eq]
    simp only [term, h_coset, vacuumCoeff_mul_apply_cosetRep hb M hy (mul_mem ha hr), ← h_rep,
      h_coeff, h_comm, d_fix]
  rw [rallisSeries, rallisSeries]
  calc ∑' q, term (g * (1, a * d)) q = ∑' q, term g (a • q) := tsum_congr h_term
    _ = ∑' q, term g q := (MulAction.toPerm a).tsum_eq (term g)

/-- The series `rallisSeries M b A y` (the sum over cosets `q` of the points integral at `A` of the
right translates `R(cosetRep q) y`, weighted by `vacuumCoeff M b (cosetRep q)`) keeps the level. Let
`b ∘ det` be trivial on the integral points supported on `A` and its conjugate (`IsUnramifiedOn`).
Let the subgroup `J` of the finite points contain those points and lie in `localLevel n A`, the
points integral with integral inverse at each place of `A`; then if `y` is right invariant under
`J`, so is `rallisSeries M b A y`. -/
lemma hasLevel_rallisSeries (hb : IsUnramifiedOn b n A) (M : ℕ) {J : Subgroup (Gf E n)}
    (h_ge : stdLevel E n ⊓ supportedOn n A ≤ J) (h_le : J ≤ localLevel n A) (hy : HasLevel y J) :
    HasLevel (rallisSeries M b A y) J := fun k hk ↦
  rallisSeries_mul_of_mem_localLevel hb M (fun j hj ↦ hy j (h_ge hj)) (h_le hk) (hy k hk)

/-- The series `rallisSeries` may be integrated term by term. Let `2 * card n < card m`, let `y` be
bounded and measurable, `f` integrable and `j` measurable. The integral of `f z` times the series
at `j z` is the sum over the cosets `q` of the coefficient of the vacuum at `u = cosetRep q` times
the integral of `f z * y (j z * u)`. -/
lemma hasSum_integral_mul_rallisSeries (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) (hy : IsBoundedMeasurable y) {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {f : Z → ℂ} (hf : Integrable f μ) {j : Z → G E s} (hj : Measurable j) :
    HasSum (fun q : Gf E n ⧸ localLevel n A ↦ vacuumCoeff (card m) b (cosetRep q).val *
        ∫ z : Z, f z * y (j z * (1, (cosetRep q).val)) ∂μ)
      (∫ z : Z, f z * rallisSeries (card m) b A y (j z) ∂μ) := by
  obtain ⟨C, hC⟩ := hy.bounded
  let term (q : Gf E n ⧸ localLevel n A) (z : Z) : ℂ :=
    vacuumCoeff (card m) b (cosetRep q).val * (f z * y (j z * (1, (cosetRep q).val)))
  have h_int (q : Gf E n ⧸ localLevel n A) : Integrable (term q) μ :=
    (hy.integrable_mul_comp hf (fun z ↦ j z * (1, (cosetRep q).val)) (hj.mul_const _)).const_mul _
  have h_le (q : Gf E n ⧸ localLevel n A) : ∫ z, ‖term q z‖ ∂μ ≤
      ‖vacuumCoeff (card m) b (cosetRep q).val‖ * ∫ z, ‖f z‖ * C ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (h_int q).norm ((hf.norm.mul_const C).const_mul _) fun z ↦ ?_
    simp only [term, norm_mul]
    gcongr
    exact hC _
  have h_summable : Summable fun q ↦ ∫ z, ‖term q z‖ ∂μ :=
    ((summable_norm_vacuumCoeff h_rank b A).mul_right _).of_nonneg_of_le
      (fun q ↦ integral_nonneg fun z ↦ norm_nonneg _) h_le
  have h_series (z : Z) : ∑' q, term q z = f z * rallisSeries (card m) b A y (j z) := by
    simp [term, rallisSeries, ← tsum_mul_left, mul_left_comm]
  have : Countable (Gf E n ⧸ localLevel n A) := countable_quotient_localLevel A
  simpa only [h_series, term, integral_const_mul] using
    hasSum_integral_of_summable_integral_norm h_int h_summable

/-- For `2 * card n < card m` and `y` bounded and measurable, the series `rallisSeries` commutes
with `realConv κ`, the right convolution by an integrable function `κ` on the real points. -/
lemma realConv_rallisSeries (h_rank : 2 * card n < card m) (b : AutChar E)
    (A : Set (FinPlace E)) (hy : IsBoundedMeasurable y) {κ : GInf E s → ℂ} (hκ : Integrable κ) :
    realConv κ (rallisSeries (card m) b A y) = rallisSeries (card m) b A (realConv κ y) := by
  ext g
  have h_comm (x : GInf E s) (u : Gf E n) : g * (1, u) * (x, 1) = g * (x, 1) * (1, u) := by
    simp [mul_assoc]
  have h_sum : ∑' q : Gf E n ⧸ localLevel n A, vacuumCoeff (card m) b (cosetRep q).val *
        ∫ x, κ x * y (g * (x, 1) * (1, (cosetRep q).val)) =
      ∫ x, κ x * rallisSeries (card m) b A y (g * (x, 1)) :=
    (hasSum_integral_mul_rallisSeries h_rank b A hy hκ (by fun_prop)).tsum_eq
  simpa only [rallisSeries, realConv, h_comm] using h_sum.symm

/-- The Petersson product with the series `rallisSeries` may be taken term by term. Let `S` be a
hermitian space of rank `card n` over `E` with signs `s` and adelic points `G E s`, and let
`⟨y', z⟩ = S.petersson y' z` be the integral of `conj (y' g) * z g` against `S.quotMeasure`, the
measure that computes integrals over the quotient by the rational points of `S`. Let
`2 * card n < card m`, let `y` be bounded and strongly measurable, let `y'` be integrable for this
measure, let `x` be an adelic point, and write `R(x) z` for the translate `g ↦ z (g * x)`.
Let `q` run over the cosets of `localLevel n A`, the finite points integral at `A`, with
representatives `u = cosetRep q`. Then the numbers `vacuumCoeff (card m) b u * ⟨y', R(x u) y⟩`,
where `vacuumCoeff M b u = (b(det u) * finMultiplier u ^ M)⁻¹`, have sum `⟨y', R(x) z⟩` for the
series `z = rallisSeries (card m) b A y = ∑ vacuumCoeff (card m) b u * R(u) y`. -/
lemma hasSum_petersson_rallisSeries {s : n → ℤˣ} {y : G E s → ℂ} {S : Space E n s}
    (h_rank : 2 * card n < card m) (b : AutChar E) (A : Set (FinPlace E))
    (hy : IsBoundedMeasurable y) {y' : G E s → ℂ} (hy' : Integrable y' S.quotMeasure) (x : G E s) :
    HasSum (fun q : Gf E n ⧸ localLevel n A ↦ vacuumCoeff (card m) b (cosetRep q).val *
        S.petersson y' fun g : G E s ↦ y (g * x * (1, (cosetRep q).val)))
      (S.petersson y' fun g : G E s ↦ rallisSeries (card m) b A y (g * x)) := by
  have h_conj : Integrable (fun g : G E s ↦ starRingEnd ℂ (y' g)) S.quotMeasure :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hy'
  unfold Space.petersson
  exact hasSum_integral_mul_rallisSeries h_rank b A hy h_conj (measurable_mul_const x)

/-- Let `2 * card n < card m` and let `b ∘ det` be trivial on the integral points supported on `A`
and its conjugate (`IsUnramifiedOn`). The series `rallisSeries` of a bounded automorphic function
fixed by these points is automorphic: continuous, invariant on the left by the rational points of
`S` and fixed by an open subgroup of the finite points. -/
lemma isAutomorphic_rallisSeries {S : Space E n s} (h_rank : 2 * card n < card m)
    (hb : IsUnramifiedOn b n A) (hy : S.IsAutomorphic y) (hy_bdd : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C)
    (h_level : HasLevel y (stdLevel E n ⊓ supportedOn n A)) :
    S.IsAutomorphic (rallisSeries (card m) b A y) where
  continuous := continuous_rallisSeries h_rank b A hy.continuous hy_bdd
  rat_mul δ hδ g := by simp only [← rallisSeries_comp_mul_left, hy.rat_mul δ hδ]
  exists_level := by
    -- The points of a level `K` of `y` that are integral at `A` form a level of the series.
    obtain ⟨K, hK⟩ := hy.exists_level
    refine ⟨K ⊓ ⟨localLevel n A, isOpen_coe_localLevel A⟩, fun k hk ↦ ?_⟩
    obtain ⟨k_mem, k_int⟩ : k ∈ K ∧ k ∈ localLevel n A := hk
    exact rallisSeries_mul_of_mem_localLevel hb (card m) h_level k_int (hK k k_mem)

/-- The series `rallisSeries (card m) b A y` is the sum, over the cosets `q` of the finite points
modulo those integral at `A`, of the right translates of `y` by a representative of `q`, each
weighted by the vacuum coefficient `vacuumCoeff (card m) b`; it keeps the forms of each type. Let
`2 * card n < card m` and let `b ∘ det` be unramified on `A`. Let `y` be a form of type `e` for the
hermitian space `S`, meaning it is automorphic, bounded and, if `e` is integrable, fixed by
convolution with `e` over the real points, and let it be right invariant under the integral points
supported on `A` and its conjugate. Then `rallisSeries (card m) b A y` is a form of type `e` for
`S`. -/
lemma isForm_rallisSeries {S : Space E n s} (h_rank : 2 * card n < card m)
    (hb : IsUnramifiedOn b n A) {e : GInf E s → ℂ} (hy : S.IsForm e y)
    (h_level : HasLevel y (stdLevel E n ⊓ supportedOn n A)) :
    S.IsForm e (rallisSeries (card m) b A y) where
  toIsAutomorphic := isAutomorphic_rallisSeries h_rank hb hy.toIsAutomorphic hy.bounded h_level
  bounded := by
    obtain ⟨C, hC⟩ := hy.bounded
    exact ⟨_, norm_rallisSeries_le h_rank b A hC⟩
  realConv_eq he := by
    rw [realConv_rallisSeries h_rank b A hy.isBoundedMeasurable he, hy.realConv_eq he]

/-- The series `rallisSeries (card m) b A` keeps the forms of each type and level for a hermitian
space `S : Space E n s`. This series is `∑ mc(q) R(q) y`, summed over the cosets `q` of the finite
points integral at `A`, with coefficient `vacuumCoeff (card m) b` and right translation taken at
`cosetRep q`. Let `2 * card n < card m`, let `b ∘ det` be unramified on `A`, and let `J` consist of
points integral at `A` and contain the integral points supported on `A` and its conjugate; then the
series of a form `y` of type `e` for `S` (automorphic, bounded and, if `e` is integrable, fixed by
convolution with `e`) that is fixed by `J` is again a form of type `e` for `S` fixed by `J`. -/
theorem exists_form_eq_rallisSeries {S : Space E n s} (h_rank : 2 * card n < card m)
    (hb : IsUnramifiedOn b n A) {J : Subgroup (Gf E n)} (h_ge : stdLevel E n ⊓ supportedOn n A ≤ J)
    (h_le : J ≤ localLevel n A) {e : GInf E s → ℂ} {y : S.Form e} (hy : HasLevel y J) :
    ∃ z : S.Form e, HasLevel z J ∧ ⇑z = rallisSeries (card m) b A y := by
  have h_form : S.IsForm e (rallisSeries (card m) b A y) :=
    isForm_rallisSeries h_rank hb y.property fun k hk ↦ hy k (h_ge hk)
  exact ⟨⟨_, h_form⟩, hasLevel_rallisSeries hb (card m) h_ge h_le hy, rfl⟩

/-! ### Injectivity -/

/-- The series is multiplicative over the places. Let `2 * card n < card m`, let `A₂` be disjoint
from `A₁` and its conjugate, let `b ∘ det` be unramified on `A₁ ∪ A₂`, and let `y` be bounded and
fixed by the integral points supported on `A₁ ∪ A₂` and its conjugate. The series of `y` at
`A₁ ∪ A₂` is the series at `A₁` of the series of `y` at `A₂`. -/
lemma rallisSeries_union {A₁ A₂ : Set (FinPlace E)} (h_rank : 2 * card n < card m)
    (h_disj : Disjoint A₁.conjClosure A₂) (hb : IsUnramifiedOn b n (A₁ ∪ A₂))
    (hy_bdd : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n (A₁ ∪ A₂))) :
    rallisSeries (card m) b (A₁ ∪ A₂) y =
      rallisSeries (card m) b A₁ (rallisSeries (card m) b A₂ y) := by
  ext g
  obtain ⟨C, hC⟩ := hy_bdd
  let e : (Gf E n ⧸ localLevel n A₁) × (Gf E n ⧸ localLevel n A₂) ≃
      Gf E n ⧸ localLevel n (A₁ ∪ A₂) := .ofBijective _ (bijective_mk_cosetRep_mul h_disj)
  let term (q : Gf E n ⧸ localLevel n (A₁ ∪ A₂)) : ℂ :=
    vacuumCoeff (card m) b (cosetRep q).val * y (g * (1, (cosetRep q).val))
  have h_summable : Summable term :=
    .of_norm_bounded ((summable_norm_vacuumCoeff h_rank b _).mul_right C)
      fun q ↦ norm_mul_le_of_le le_rfl (hC _)
  have h_term (q₁ : Gf E n ⧸ localLevel n A₁) (q₂ : Gf E n ⧸ localLevel n A₂) :
      term (e (q₁, q₂)) = vacuumCoeff (card m) b (cosetRep q₁).val *
        (vacuumCoeff (card m) b (cosetRep q₂).val *
          y (g * (1, (cosetRep q₁).val) * (1, (cosetRep q₂).val))) := by
    have h_supp : (cosetRep q₁).val * (cosetRep q₂).val ∈ supportedOn n (A₁ ∪ A₂) :=
      mul_mem (supportedOn_mono Set.subset_union_left (cosetRep _).property)
        (supportedOn_mono Set.subset_union_right (cosetRep _).property)
    simp only [term, e, Equiv.ofBijective_apply, vacuumCoeff_mul_apply_cosetRep hb _ hy h_supp,
      vacuumCoeff_mul_of_disjoint h_disj _ b (cosetRep q₁).property (cosetRep q₂).property,
      mul_assoc, Prod.mk_mul_mk, mul_one]
  calc rallisSeries (card m) b (A₁ ∪ A₂) y g = ∑' p, term (e p) := (e.tsum_eq term).symm
    _ = ∑' q₁, ∑' q₂, term (e (q₁, q₂)) := (e.summable_iff.2 h_summable).tsum_prod
    _ = _ := by simp only [h_term, tsum_mul_left, rallisSeries]

/-- Let `2 * card n < card m` and let `A` be a set of finite places. The weight
`stepWeight n (card m) w` is the number of neighbour steps at `w` times `q_w ^ (-card m / 2)`, where
`q_w` is the order of the residue field at `w`. Suppose the weights over the places of `A` and their
conjugates add up to at most `1 / 3`. Let `q` run over the cosets other than that of `1` of
`localLevel n A`, the points integral at `A`, in the finite adelic unitary group `Gf E n`. Then the
moduli of the coefficients `vacuumCoeff (card m) b u = (b(det u) * finMultiplier u ^ card m)⁻¹` at
the representatives `u = cosetRep q` add up to at most `1 / 2`. -/
lemma tsum_compl_one_norm_vacuumCoeff_le {A : Set (FinPlace E)} (h_rank : 2 * card n < card m)
    (b : AutChar E)
    (hA : ∑' w : A.conjClosure, ENNReal.ofReal (stepWeight n (card m) w.val) ≤ 3⁻¹) :
    ∑' q : ({((1 : Gf E n) : Gf E n ⧸ localLevel n A)}ᶜ : Set (Gf E n ⧸ localLevel n A)),
      ‖vacuumCoeff (card m) b (cosetRep q.val).val‖ ≤ 2⁻¹ := by
  -- The whole sum is at most `3 / 2`, and the trivial coset `q₀` contributes `1`.
  let q₀ : Gf E n ⧸ localLevel n A := (1 : Gf E n)
  let c (q : Gf E n ⧸ localLevel n A) : ℝ := ‖vacuumCoeff (card m) b (cosetRep q).val‖
  have h_summable : Summable c := summable_norm_vacuumCoeff h_rank b A
  have h_total : ∑' q : Gf E n ⧸ localLevel n A, c q ≤ 1 + 2⁻¹ := by
    have h_walk : ∑' q : Gf E n ⧸ localLevel n A, ENNReal.ofReal (c q) ≤ 1 + 2⁻¹ :=
      tsum_ofReal_norm_vacuumCoeff_le (card m) b hA
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) h_summable,
      ENNReal.ofReal_le_iff_le_toReal (by finiteness)] at h_walk
    simpa [ENNReal.toReal_add] using h_walk
  have h_base : c q₀ = 1 := norm_vacuumCoeff_cosetRep_one (card m) b A
  have h_split : 1 + ∑' q : ({q₀}ᶜ : Set (Gf E n ⧸ localLevel n A)), c q =
      ∑' q : Gf E n ⧸ localLevel n A, c q := by
    rw [← h_base, ← Finset.sum_singleton c, ← Finset.coe_singleton, h_summable.sum_add_tsum_compl]
  exact le_of_add_le_add_left (h_split.trans_le h_total)

/-- The series `rallisSeries (card m) b A y` is the sum, over the cosets `q` of the finite points
modulo those integral at `A`, of the right translates of `y` by a representative of `q`, each
weighted by the vacuum coefficient `vacuumCoeff (card m) b`. This series is injective where it is
close to the identity. Let `2 * card n < card m`, let `b ∘ det` be unramified on `A`, and let the
sum of the weights `stepWeight` over the places `w` of `A` and its conjugate be at most `1 / 3`;
here `stepWeight` is the number of neighbour steps at `w` times `q_w ^ (-card m / 2)`. Then a
bounded function `y` on `G E s` that is right invariant under the integral points supported on `A`
and its conjugate, and whose series is `0`, is itself `0`. -/
lemma eq_zero_of_rallisSeries_eq_zero_of_tsum_le (h_rank : 2 * card n < card m)
    (hA : ∑' w : A.conjClosure, ENNReal.ofReal (stepWeight n (card m) w.val) ≤ 3⁻¹)
    (hb : IsUnramifiedOn b n A) (hy_bdd : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A)) (h_zero : rallisSeries (card m) b A y = 0) :
    y = 0 := by
  -- The term of the trivial coset is `y`, and the moduli of the other coefficients add up to at
  -- most `1 / 2`. So the supremum `C` of `‖y‖` is at most `C / 2`.
  let q₀ : Gf E n ⧸ localLevel n A := (1 : Gf E n)
  let c (q : Gf E n ⧸ localLevel n A) : ℂ := vacuumCoeff (card m) b (cosetRep q).val
  have h_summable : Summable fun q ↦ ‖c q‖ := summable_norm_vacuumCoeff h_rank b A
  have h_tail : ∑' q : ({q₀}ᶜ : Set (Gf E n ⧸ localLevel n A)), ‖c q‖ ≤ 2⁻¹ :=
    tsum_compl_one_norm_vacuumCoeff_le h_rank b hA
  let C : ℝ := ⨆ g : G E s, ‖y g‖
  have hC (g : G E s) : ‖y g‖ ≤ C :=
    le_ciSup (hy_bdd.imp fun _ h ↦ Set.forall_mem_range.2 h) g
  have h_half (g : G E s) : ‖y g‖ ≤ 2⁻¹ * C := by
    let term (q : Gf E n ⧸ localLevel n A) : ℂ := c q * y (g * (1, (cosetRep q).val))
    have h_le (q : Gf E n ⧸ localLevel n A) : ‖term q‖ ≤ ‖c q‖ * C :=
      norm_mul_le_of_le le_rfl (hC _)
    have h_base : term q₀ = y g := by
      simp [term, c, q₀, vacuumCoeff_mul_apply_cosetRep hb _ hy (one_mem _),
        vacuumCoeff_eq_one_of_mem hb _ (one_mem _), Prod.mk_one_one]
    have h_split : y g + ∑' q : ({q₀}ᶜ : Set (Gf E n ⧸ localLevel n A)), term q = 0 := by
      rw [← h_base, ← Finset.sum_singleton term, ← Finset.coe_singleton,
        (Summable.of_norm_bounded (h_summable.mul_right C) h_le).sum_add_tsum_compl]
      exact congrFun h_zero g
    calc ‖y g‖ = ‖∑' q : ({q₀}ᶜ : Set _), term q‖ := by
          rw [eq_neg_of_add_eq_zero_left h_split, norm_neg]
      _ ≤ (∑' q : ({q₀}ᶜ : Set _), ‖c q‖) * C :=
          tsum_of_norm_bounded ((h_summable.subtype _).hasSum.mul_right C) fun q ↦ h_le q
      _ ≤ 2⁻¹ * C := mul_le_mul_of_nonneg_right h_tail ((norm_nonneg _).trans (hC g))
  exact funext fun g ↦ norm_le_zero_iff.1 ((hC g).trans (by linarith [ciSup_le h_half]))

/-- Let `A₂` be disjoint from `A₁` and its conjugate, and let `y` be fixed by the integral
points supported on `A₁` and its conjugate. These points also fix the series of `y` at `A₂`. -/
lemma hasLevel_rallisSeries_of_disjoint {A₁ A₂ : Set (FinPlace E)}
    (h_disj : Disjoint A₁.conjClosure A₂) (M : ℕ) (b : AutChar E)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A₁)) :
    HasLevel (rallisSeries M b A₂ y) (stdLevel E n ⊓ supportedOn n A₁) := by
  intro k hk g
  rw [← rallisSeries_comp_mul_right M b y
    (supportedOn_le_trivialOn_right h_disj (Subgroup.mem_inf.1 hk).2)]
  simp only [hy k hk]

/-- Let `2 * card n < card m` and let `b ∘ det` be unramified on `A`. A bounded function fixed by
the integral points supported on `A` and its conjugate whose series `rallisSeries`, the sum of its
translates weighted by the coefficients of the vacuum, is `0` is itself `0`. -/
theorem eq_zero_of_rallisSeries_eq_zero (h_rank : 2 * card n < card m) (hb : IsUnramifiedOn b n A)
    (hy_bdd : ∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C) (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A))
    (h_zero : rallisSeries (card m) b A y = 0) : y = 0 := by
  -- Induct over the sets of places. The series at `A₁ ∪ A₂` is the series at `A₁` of the series at
  -- `A₂`.
  let IsInjectiveAt (A : Set (FinPlace E)) : Prop :=
    IsUnramifiedOn b n A → ∀ y : G E s → ℂ, (∃ C : ℝ, ∀ g : G E s, ‖y g‖ ≤ C) →
      HasLevel y (stdLevel E n ⊓ supportedOn n A) → rallisSeries (card m) b A y = 0 → y = 0
  have h_small (A : Set (FinPlace E))
      (hA : ∑' w : A.conjClosure, ENNReal.ofReal (stepWeight n (card m) w.val) ≤ 3⁻¹) :
      IsInjectiveAt A :=
    fun hb _ ↦ eq_zero_of_rallisSeries_eq_zero_of_tsum_le h_rank hA hb
  have h_union (A₁ A₂ : Set (FinPlace E)) (h_disj : Disjoint A₁.conjClosure A₂)
      (h_inj₁ : IsInjectiveAt A₁) (h_inj₂ : IsInjectiveAt A₂) : IsInjectiveAt (A₁ ∪ A₂) := by
    intro hb_union y' hy_bdd' hy' h_zero'
    have h_le₁ : stdLevel E n ⊓ supportedOn n A₁ ≤ stdLevel E n ⊓ supportedOn n (A₁ ∪ A₂) :=
      inf_le_inf_left _ (supportedOn_mono Set.subset_union_left)
    have h_le₂ : stdLevel E n ⊓ supportedOn n A₂ ≤ stdLevel E n ⊓ supportedOn n (A₁ ∪ A₂) :=
      inf_le_inf_left _ (supportedOn_mono Set.subset_union_right)
    have h_outer : rallisSeries (card m) b A₁ (rallisSeries (card m) b A₂ y') = 0 :=
      (rallisSeries_union h_rank h_disj hb_union hy_bdd' hy').symm.trans h_zero'
    obtain ⟨C, hC⟩ := hy_bdd'
    have h_inner : rallisSeries (card m) b A₂ y' = 0 :=
      h_inj₁ (fun k hk ↦ hb_union k (h_le₁ hk)) _ ⟨_, norm_rallisSeries_le h_rank b A₂ hC⟩
        (hasLevel_rallisSeries_of_disjoint h_disj _ b fun k hk ↦ hy' k (h_le₁ hk)) h_outer
    exact h_inj₂ (fun k hk ↦ hb_union k (h_le₂ hk)) y' ⟨C, hC⟩ (fun k hk ↦ hy' k (h_le₂ hk)) h_inner
  exact induction_on_stepWeight h_rank h_small h_union A hb y hy_bdd hy h_zero

/-! ### The sum of the coefficients as a product over the places -/

variable (n) in
/-- The sum `∑ mc(q)` of the coefficients of the vacuum `mc = vacuumCoeff M b` over the cosets `q`,
in the finite points, of the subgroup of the points integral at `A`, taken at the representatives
`cosetRep q`. It is the value of the series of the constant function `1` (`rallisSeries_const`),
and it is `0` if the terms are not summable. -/
def vacuumSum (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) : ℂ :=
  ∑' q : Gf E n ⧸ localLevel n A, vacuumCoeff M b (cosetRep q).val

/-- Translations fix a constant function, so its series is the constant times the sum of the
coefficients of the vacuum. -/
lemma rallisSeries_const (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) (c : ℂ) :
    rallisSeries M b A (fun _ : G E s ↦ c) = fun _ : G E s ↦ vacuumSum n M b A * c :=
  funext fun _ ↦ tsum_mul_right

omit [WeilData E] in
lemma IsUnramifiedOn.mono (hb : IsUnramifiedOn b n A) {A' : Set (FinPlace E)} (h_sub : A' ⊆ A) :
    IsUnramifiedOn b n A' :=
  fun k hk ↦ hb k (inf_le_inf_left (stdLevel E n) (supportedOn_mono h_sub) hk)

/-- Let `b ∘ det` be unramified on `A`. The coefficient of the vacuum at the chosen representative
of the coset of a point `u` supported on `A` and its conjugate is the coefficient at `u`. -/
lemma vacuumCoeff_cosetRep_mk (hb : IsUnramifiedOn b n A) (M : ℕ) {u : Gf E n}
    (hu : u ∈ supportedOn n A) :
    vacuumCoeff M b (cosetRep (u : Gf E n ⧸ localLevel n A)).val = vacuumCoeff M b u := by
  simpa only [one_mul, mul_inv_cancel_left] using
    vacuumCoeff_mul_mul_of_mem hb M (one_mem _) (inv_mul_cosetRep_mem hu) u

/-- Let `b ∘ det` be unramified on `A`. The sum `vacuumSum` may be computed with any points `r γ`
that are supported on `A` and its conjugate and represent the cosets of the points integral at
`A`. -/
lemma vacuumSum_eq_tsum (hb : IsUnramifiedOn b n A) (M : ℕ) {ι : Type*} {r : ι → Gf E n}
    (h_supp : ∀ γ : ι, r γ ∈ supportedOn n A)
    (h_rep : ∀ g : Gf E n, ∃! γ : ι, (r γ)⁻¹ * g ∈ localLevel n A) :
    vacuumSum n M b A = ∑' γ : ι, vacuumCoeff M b (r γ) := by
  have h_bij : Function.Bijective fun γ : ι ↦ (r γ : Gf E n ⧸ localLevel n A) := by
    refine (Function.bijective_iff_existsUnique _).2 fun q ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    simpa only [QuotientGroup.eq] using h_rep g
  rw [vacuumSum, ← (Equiv.ofBijective _ h_bij).tsum_eq]
  exact tsum_congr fun γ ↦ vacuumCoeff_cosetRep_mk hb M (h_supp γ)

/-- Over the empty set of places there is one coset, and the sum `vacuumSum` is `1`. -/
lemma vacuumSum_empty (M : ℕ) (b : AutChar E) : vacuumSum n M b ∅ = 1 := by
  have hb : IsUnramifiedOn b n ∅ := by
    rintro k ⟨-, hk_supp⟩
    have hk_one : k = 1 := eq_of_supportedOn hk_supp (one_mem _) (by simp)
    simp [hk_one, Prod.mk_one_one]
  rw [vacuumSum_eq_tsum hb M (r := fun _ : Unit ↦ 1) (fun _ ↦ one_mem _) (by simp [mem_localLevel]),
    vacuumCoeff_eq_one_of_mem hb M (one_mem _), tsum_const, Nat.card_unique, one_smul]

/-- The sum `vacuumSum` is multiplicative over the places. Let `2 * card n < card m`, let `A₂` be
disjoint from `A₁` and its conjugate, and let `b ∘ det` be unramified on `A₁ ∪ A₂`. The sum at
`A₁ ∪ A₂` is the product of the sums at `A₁` and at `A₂`. -/
lemma vacuumSum_union {A₁ A₂ : Set (FinPlace E)} (h_rank : 2 * card n < card m)
    (h_disj : Disjoint A₁.conjClosure A₂) (hb : IsUnramifiedOn b n (A₁ ∪ A₂)) :
    vacuumSum n (card m) b (A₁ ∪ A₂) =
      vacuumSum n (card m) b A₁ * vacuumSum n (card m) b A₂ := by
  let one : G E (1 : n → ℤˣ) → ℂ := fun _ ↦ 1
  have h_series : rallisSeries (card m) b (A₁ ∪ A₂) one =
      rallisSeries (card m) b A₁ (rallisSeries (card m) b A₂ one) :=
    rallisSeries_union h_rank h_disj hb ⟨1, by simp [one]⟩ fun _ _ _ ↦ rfl
  simpa only [one, rallisSeries_const, mul_one] using congrFun h_series 1

/-- Let `2 * card n < card m`, and let `b ∘ det` be trivial on the integral finite points supported
on `A` and its conjugate (`IsUnramifiedOn`). Let `vacuumSum n (card m) b A` be the sum, over the
cosets `q` in the finite adelic unitary group `Gf E n` of the points integral at `A`, of the vacuum
coefficients `(b(det g) * finMultiplier g ^ card m)⁻¹` at the representatives `g = cosetRep q` (and
`0` if the sum is not summable). Then, as the finite set `R` of places grows, `vacuumSum` at `A ∩ R`
tends to `vacuumSum` at `A`. -/
lemma tendsto_vacuumSum_inter (h_rank : 2 * card n < card m) (hb : IsUnramifiedOn b n A) :
    Filter.Tendsto (fun R : Finset (FinPlace E) ↦ vacuumSum n (card m) b (A ∩ R)) Filter.atTop
      (nhds (vacuumSum n (card m) b A)) := by
  -- The cosets at `A ∩ R` embed in those at `A` and exhaust them, as a point is integral off a
  -- finite set; the series at `A` converges absolutely.
  let c (q : Gf E n ⧸ localLevel n A) : ℂ := vacuumCoeff (card m) b (cosetRep q).val
  let incl (R : Finset (FinPlace E)) (q : Gf E n ⧸ localLevel n (A ∩ R)) :
      Gf E n ⧸ localLevel n A := (cosetRep q).val
  have h_inj (R : Finset (FinPlace E)) : Function.Injective (incl R) := by
    intro q q' h_eq
    rw [← mk_cosetRep q, ← mk_cosetRep q', QuotientGroup.eq]
    exact fun w hw ↦ QuotientGroup.eq.1 h_eq w hw.left
  have h_sum (R : Finset (FinPlace E)) :
      ∑' q : Gf E n ⧸ localLevel n A, (Set.range (incl R)).indicator c q =
        vacuumSum n (card m) b (A ∩ R) := by
    rw [← tsum_subtype, tsum_range c (h_inj R)]
    exact tsum_congr fun q ↦
      vacuumCoeff_cosetRep_mk hb _ (supportedOn_mono Set.inter_subset_left (cosetRep q).property)
  have h_exhaust (g : Gf E n) :
      ∀ᶠ R : Finset (FinPlace E) in Filter.atTop, ↑g ∈ Set.range (incl R) := by
    have h_finite : {w : FinPlace E | g.atPlace w ∉ localIntGL n w}.Finite :=
      eventually_atPlace_mem_localIntGL
    filter_upwards [Filter.eventually_ge_atTop h_finite.toFinset] with R hR
    let r : supportedOn n (A ∩ R) := cosetRep (g : Gf E n ⧸ localLevel n (A ∩ R))
    have hr : r.val⁻¹ * g ∈ localLevel n (A ∩ R) := QuotientGroup.eq.1 (mk_cosetRep _)
    refine ⟨g, QuotientGroup.eq.2 fun w hw ↦ ?_⟩
    change (r.val⁻¹ * g).atPlace w ∈ localIntGL n w
    by_cases hw_mem : w ∈ A ∩ R
    · exact hr w hw_mem
    by_cases hw_star : star w ∈ A ∩ R
    · exact atPlace_star_mem_iff.1 (hr _ hw_star)
    · have hg : g.atPlace w ∈ localIntGL n w :=
        by_contra fun h_not ↦ hw_mem ⟨hw, hR (h_finite.mem_toFinset.2 h_not)⟩
      simpa [mem_supportedOn.1 r.property w hw_mem hw_star] using hg
  simp only [← h_sum]
  refine tendsto_tsum_of_dominated_convergence (summable_norm_vacuumCoeff h_rank b A)
    (fun q ↦ ?_) (.of_forall fun R q ↦ norm_indicator_le_norm_self c q)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact tendsto_const_nhds.congr' ((h_exhaust g).mono fun R hR ↦ (Set.indicator_of_mem hR c).symm)

open scoped Classical in
/-- Let `vacuumSum n (card m) b A` be the sum, over the cosets `q` in `Gf E n` of the points
integral at `A`, of the vacuum coefficients `(b(det g) * finMultiplier g ^ card m)⁻¹` at
`g = cosetRep q`. It is a product over the pairs of conjugate places: let `2 * card n < card m`, let
`A` be stable under conjugation, and let `b ∘ det` be unramified on `A`; let the factors `loc w` be
`1` off `A` and have product `L`. If for each `w` in `A` the sum at `{w, w̄}` is `loc w * loc w̄` (a
single factor when `w = w̄`), then the sum at `A` is `L`. -/
lemma vacuumSum_eq_of_hasProd (h_rank : 2 * card n < card m)
    (hA : ∀ w : FinPlace E, star w ∈ A ↔ w ∈ A) (hb : IsUnramifiedOn b n A)
    {loc : FinPlace E → ℂ} {L : ℂ} (h_prod : HasProd loc L)
    (h_off : ∀ w : FinPlace E, w ∉ A → loc w = 1)
    (h_pair : ∀ w : FinPlace E, w ∈ A → vacuumSum n (card m) b {w, star w} =
      ∏ u ∈ ({w, star w} : Finset (FinPlace E)), loc u) :
    vacuumSum n (card m) b A = L := by
  -- `T R` consists of the places of `R` and their conjugates; add the places of `R` one by one.
  let T (R : Finset (FinPlace E)) : Finset (FinPlace E) := R.image star ∪ R
  have h_mem (R : Finset (FinPlace E)) (u : FinPlace E) : u ∈ T R ↔ star u ∈ R ∨ u ∈ R := by
    simp [T, star_involutive.eq_iff]
  have h_finite (R : Finset (FinPlace E)) :
      vacuumSum n (card m) b (A ∩ T R) = ∏ u ∈ T R, loc u := by
    induction R using Finset.induction with
    | empty => simp [T, Set.inter_empty, vacuumSum_empty]
    | insert w R _ ih =>
      have h_insert : T (insert w R) = {w, star w} ∪ T R := by simp [T]
      have h_star : star w ∈ T R ↔ w ∈ T R := by simp [h_mem, or_comm]
      by_cases hw : w ∈ T R
      · have h_subset : {w, star w} ⊆ T R := by simp [Finset.insert_subset_iff, hw, h_star]
        rwa [h_insert, Finset.union_eq_right.2 h_subset]
      have h_disj : Disjoint {w, star w} (T R) := by simp [hw, h_star]
      rw [h_insert, Finset.prod_union h_disj, ← ih, Finset.coe_union, Finset.coe_pair,
        Set.inter_union_distrib_left]
      by_cases hw_mem : w ∈ A
      · have h_sub : {w, star w} ⊆ A := Set.pair_subset hw_mem ((hA w).2 hw_mem)
        have h_closure : ({w, star w} : Set (FinPlace E)).conjClosure = {w, star w} := by
          ext u
          simp [star_involutive.eq_iff, or_comm]
        have h_disj_conj : Disjoint ({w, star w} : Set (FinPlace E)).conjClosure (A ∩ T R) := by
          rw [h_closure, ← Finset.coe_pair]
          exact (Finset.disjoint_coe.2 h_disj).mono_right Set.inter_subset_right
        have hb_union : IsUnramifiedOn b n ({w, star w} ∪ A ∩ T R) :=
          hb.mono (Set.union_subset h_sub Set.inter_subset_left)
        rw [Set.inter_eq_right.2 h_sub, vacuumSum_union h_rank h_disj_conj hb_union,
          h_pair w hw_mem]
      · have hw_star : star w ∉ A := (hA w).not.2 hw_mem
        have h_one : ∏ u ∈ {w, star w}, loc u = 1 :=
          Finset.prod_eq_one (by simp [h_off, hw_mem, hw_star])
        simp [h_one, Set.inter_insert_of_notMem hw_mem, hw_star]
  -- Let `R` exhaust the places.
  have h_frequently : ∃ᶠ R : Finset (FinPlace E) in Filter.atTop,
      vacuumSum n (card m) b (A ∩ R) = ∏ u ∈ R, loc u :=
    Filter.frequently_atTop.2 fun R ↦ ⟨T R, le_sup_right, h_finite R⟩
  exact tendsto_nhds_unique_of_frequently_eq (tendsto_vacuumSum_inter h_rank hb) h_prod
    h_frequently

end New.SiegelWeil

end
end GrhPort6

-- Lib.SiegelWeil.RallisInner.SharpData
section GrhPort7

/-!
# Rallis' inner product formula for sharp data and injectivity of the theta lift

This file proves Rallis' inner product formula for the theta lift `New.Space.lift` from `U(S)` to
`U(T)` when `rk T > 2 rk S`, for data `v ⊗ F` with `F` sharp (`New.SiegelWeil.IsSharp`). It starts
from `New.SiegelWeil.inner_product_formula`. For `v` an edge from type `e`, the lift is injective
on `J`-invariant forms of type `e`. The file then derives `IsSharp` from `New.SiegelWeil.IsSharpFn`,
a condition on a level `J` and a function `Ψ` on matrices modulo 𝔪, if all signs of `S` agree or
𝔪 ≠ (1), with `S₀` the set of places of 𝔪𝔪̄ and the mass `c` the mean of `|Ψ|²` over the index of
`J`. Finally it computes the vacuum sum in rank one as a partial Hecke L-value over a partial
Euler product.

## Main definitions and results

* `New.SiegelWeil.IsSharp.petersson_lift_eq_integral`: for a sharp datum the Petersson product
  (`New.Space.petersson`) of two lifts is a real integral against the series
  `New.SiegelWeil.rallisSeries` of the places off `S₀`. The finite points are cut into cosets in
  `New.SiegelWeil.IsSharp.hasSum_integral_weilMatrixCoeff_mul`.
* `New.SiegelWeil.exists_petersson_formLift_eq_rallisSeries`: for `v` an edge (`New.IsEdge`) from
  type `e`, the lift is injective on `J`-invariant forms of type `e`, and the product of two lifts
  is a multiple of the pairing with the series; `New.SiegelWeil.rallis_inner_product_cosetTerm`
  expands the series.
* `New.SiegelWeil.IsSharpFn.isSharp`: if all signs of `S` agree or 𝔪 ≠ (1), a function on matrices
  modulo 𝔪 that is sharp for a level J (`New.SiegelWeil.IsSharpFn`) gives a finite datum whose
  matrix coefficient is constant on J and zero at the other points integral off 𝔪𝔪̄
  (`New.SiegelWeil.IsSharp`). `New.SiegelWeil.isSharp_vacuumDatum_of_mul_eq_one` is the case of the
  principal level.
* `New.vacuumSum_eq_L_div_eulerProd`: in rank one and for target rank 2k with k > 1, the sum
  `New.SiegelWeil.vacuumSum` of the vacuum coefficient over the cosets at the places off a set and
  its conjugate, where the tame part is trivial, is a partial Hecke L-value at k over the partial
  Euler product of the signs `New.placeSign` (a partial value of ζ_F at 2k if E is unramified
  over its real subfield F).

Notions from other files:
* `New.Space.integrated`: the datum v ⊗ F = ∫ v(y) ϱ(y) F dy, for v in the Fock model and ϱ the
  Heisenberg operators of the real vectors y.
* `New.IsEdge`: what the formula uses of the real vector v and the types e, e'. The vector of the
  joint harmonic of corresponding parameters is an edge between the types of these parameters
  (`New.ParamsCorrespond.isEdge_jointHarmonic`).
* `New.Modulus.liftFn`: a function of vectors modulo 𝔪, read on finite adelic vectors: its value at
  the reduction if the components at the places of 𝔪 are integral, and 0 otherwise.
* `New.SiegelWeil.IsSharp` (from `Lib.SiegelWeil.RallisInner.Doubling`): `F` is a vacuum off a
  set `S₀` of places; at the finite points integral off `S₀` the coefficient `⟨F, ω(g) F⟩` is
  `⟨F, F⟩` on `J ∩ stdLevel E n` and zero otherwise, and `⟨F, F⟩` over the index of
  `J ∩ stdLevel E n` in `stdLevel E n` is the mass `c`.

## Relation to the literature

Rallis inner product formula by doubling. Here the unramified integrals are left as a convergent
sum over cosets. For its sources see `Lib.SiegelWeil.RallisInner.Doubling`.

Non-vanishing of theta lifts in large rank. Here it is proved for unitary groups with target rank
more than twice the source rank, for finite data sharp at a level and without L-functions. If the
lift vanishes, the real matrix coefficient of the datum convolves the form to zero. Source:
S. Rallis, Injectivity properties of liftings associated to Weil representations, Compositio 52
(1984); J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic quotients,
Crelle 428 (1992).

Critical Hecke L-values of CM fields as squared norms of theta lifts from U(1). Here the values are
taken at integers k at least 2, and the trivial character of U(1) is lifted to a definite U(2k),
with the tame Hecke character entering through the splitting. The squared norm is an explicit
constant times the L-value, and the lift is integral. Galois conjugates of the lift belong to
conjugate characters. This file contains only the local sum and the Euler product; the norm formula
is `New.LValueData.inner_trivialLift_self_eq_L`. Source: G. Shimura, On some arithmetic properties
of modular forms of one and several variables, Ann. of Math. 102 (1975); method: T. Yang, Theta
liftings and Hecke L-functions, J. reine angew. Math. 485 (1997); Harris, Li, Skinner, The Rallis
inner product formula and p-adic L-functions (2005); Finis, Ann. of Math. 163 (2006).
-/

noncomputable section

/-!
## Rallis' inner product formula for sharp data, and injectivity

Rallis' inner product formula for the theta lift `New.Space.lift` from `U(S)` to `U(T)` in the range
`rk T > 2 rk S`, for data `φ = v ⊗ F` (`New.Space.integrated`) with `v` in the Fock space and `F` a
sharp finite datum (`New.SiegelWeil.IsSharp`): a vacuum off a set `S₀` of places, whose matrix
coefficient at the points integral off `S₀` is supported on `J ∩ stdLevel E n` and constant there,
of mass `c`.

The proofs start from the doubling formula `New.SiegelWeil.inner_product_formula`, an integral over
`U(S)(𝔸)`.
-/

namespace New.SiegelWeil

open MeasureTheory Fock Space Fintype Set

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} {S : Space E n s} {a b : AutChar E}
  {S₀ : Set (FinPlace E)} {J : Subgroup (Gf E n)} {c : ℂ} {T : Space E m t} {F : 𝒮 (S.hom T)}
  {γ' : NumberField.InfinitePlace E → ℤ} {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
  {y : G E s → ℂ}

/-- If the finite datum `F` is sharp for the group `J`, then `J` is open. -/
lemma IsSharp.isOpen_level (hF : IsSharp b S₀ F J c) : IsOpen (J : Set (Gf E n)) := by
  -- The matrix coefficient of `F` is continuous, nonzero at `1` and zero on `stdLevel E n` outside
  -- `J`.
  let U : Set (Gf E n) := (stdLevel E n : Set (Gf E n)) ∩ {g | weilMatrixCoeff b F F (1, g) ≠ 0}
  have h_open : IsOpen U := isOpen_stdLevel.inter isOpen_ne.preimage_of_continuous
  have h_one : 1 ∈ U := by simp [U, weilMatrixCoeff, hF.self_ne_zero, Prod.mk_one_one]
  have h_sub : U ⊆ J := fun g ⟨g_int, h_ne⟩ ↦ by_contra fun h_not ↦ h_ne <|
    (hF.weilMatrixCoeff_eq g (stdLevel_le_localLevel g_int)).trans
      (ite_eq_right (mt And.left h_not))
  exact J.isOpen_of_mem_nhds (mem_nhds_iff.2 ⟨U, h_sub, h_open, h_one⟩)

lemma IsSharp.mass_ne_zero (hF : IsSharp b S₀ F J c) : c ≠ 0 := by
  simp [← hF.mass_eq, hF.self_ne_zero, isCompact_stdLevel.relIndex_ne_zero hF.isOpen_level]

open scoped Classical in
/-- For `F` sharp for `J`, of mass `c`, the function equal to `⟨F, F⟩` on `J ⊓ stdLevel E n` and to
zero elsewhere has integral `c` over the finite points, for the Haar measure that gives
`stdLevel E n` volume `1`. -/
lemma IsSharp.integral_ite_eq_mass (hF : IsSharp b S₀ F J c) :
    ∫ g : Gf E n, (if g ∈ J ⊓ stdLevel E n then dataInner (S.hom T) F F else 0) = c := by
  -- As `stdLevel E n` has volume `1`, the volume of `J ⊓ stdLevel E n` is the inverse of its index.
  trans ∫ g, (J ∩ stdLevel E n : Set (Gf E n)).indicator (fun _ ↦ dataInner (S.hom T) F F) g
  · simp [Set.indicator]
  rw [integral_indicator_const _ (hF.isOpen_level.inter isOpen_stdLevel).measurableSet,
    ← hF.mass_eq]
  simp [measure_inter_eq_inv_relIndex isCompact_stdLevel hF.isOpen_level, Measure.real, field]

/-- Let `F` be a finite datum, `v` a vector of the Fock space and `φ = v ⊗ F`. The matrix
coefficient of `φ` at the point `(x, g)` is the real coefficient `⟨v, Ω(x) v⟩` times the finite
coefficient `⟨F, ω(g) F⟩`. Here `Ω(x) = realPairWeil γ γ' (x, 1)`, with `γ'` the weight of `b` and
any `γ`. -/
lemma weilMatrixCoeff_integrated [b.HasWeight γ' ψ] (hF : F ∈ finitePart (S.hom T))
    (γ : NumberField.InfinitePlace E → ℤ) (v : PairFock E s t) (x : GInf E s) (g : Gf E n) :
    weilMatrixCoeff b (integrated (S.hom T) v F) (integrated (S.hom T) v F) (x, g) =
      fockInner v (realPairWeil γ γ' (x, 1) v) * weilMatrixCoeff b F F (1, g) := by
  rw [weilMatrixCoeff, pairWeil_integrated_all, dataInner_integrated, ← pairWeil_integrated_fin]
  simp [hF, realPairWeil, Prod.mk_one_one]

open scoped Classical in
/-- The coefficient of a sharp datum. Let `F` be sharp for `J` off `S₀`, `v` a vector of the Fock
space and `φ = v ⊗ F`. For a real point `x`, a finite point `u` supported on `S₀ᶜ` and its conjugate
and a finite point `g` integral off `S₀`, `⟨φ, ω(x u g) φ⟩` is the product of the real coefficient
`⟨v, Ω(x) v⟩`, the coefficient of the vacuum at `u`, and `⟨F, F⟩` times the indicator of
`J ⊓ stdLevel E n` at `g`. Here `Ω(x) = realPairWeil γ γ' (x, 1)`, with `γ'` the weight of `b` and
any `γ`. -/
theorem IsSharp.weilMatrixCoeff_integrated_mul (hF : IsSharp b S₀ F J c) [b.HasWeight γ' ψ]
    (γ : NumberField.InfinitePlace E → ℤ) (v : PairFock E s t) (x : GInf E s) {u g : Gf E n}
    (hu : u ∈ Gf.supportedOn n S₀ᶜ) (hg : g ∈ localLevel n S₀ᶜ) :
    weilMatrixCoeff b (integrated (S.hom T) v F) (integrated (S.hom T) v F) (x, u * g) =
      fockInner v (realPairWeil γ γ' (x, 1) v) * vacuumCoeff (card m) b u *
        if g ∈ J ⊓ stdLevel E n then dataInner (S.hom T) F F else 0 := by
  rw [show ((x, u * g) : G E s) = (1, u) * (x, g) by simp,
    weilMatrixCoeff_mul b (hF.vacuum_off S₀ᶜ v disjoint_compl_right) hu hg,
    weilMatrixCoeff_integrated hF.mem_finitePart γ, hF.weilMatrixCoeff_eq g hg, mul_left_comm,
    mul_assoc]

/-- Let `b` have weight `γ'` and tame part `ψ`, and let `F` be sharp for `J` off `S₀` (see
`IsSharp`). Then `J` contains every point of `stdLevel E n`, the stabiliser in `G_f` of `Ô ^ n`,
whose component is 1 at every place outside `S₀ᶜ` and the conjugate places of `S₀ᶜ`. -/
lemma IsSharp.inf_supportedOn_le (hF : IsSharp b S₀ F J c) [b.HasWeight γ' ψ] :
    stdLevel E n ⊓ Gf.supportedOn n S₀ᶜ ≤ J := by
  -- Compute the coefficient of `vac ⊗ F` at `k = k * 1 = 1 * k` in two ways.
  rintro k ⟨k_int, k_supp⟩
  by_contra h_not
  let φ : 𝒮 (S.hom T) := integrated (S.hom T) vacVector F
  have h_ne : weilMatrixCoeff b φ φ (1, k * 1) ≠ 0 := by
    rw [hF.weilMatrixCoeff_integrated_mul 0 vacVector 1 k_supp (one_mem _)]
    simp [Prod.mk_one_one, vacuumCoeff, finMultiplier_ne_zero, hF.self_ne_zero, Fock.realVac]
  have h_zero : weilMatrixCoeff b φ φ (1, 1 * k) = 0 := by
    rw [hF.weilMatrixCoeff_integrated_mul 0 vacVector 1 (one_mem _) (stdLevel_le_localLevel k_int)]
    simp [h_not]
  exact h_ne (by rw [mul_one, ← h_zero, one_mul])

/-- Let `b` have a weight and a tame part. If `F` is sharp, a vacuum off `S₀`, then `b ∘ det` is
trivial on the integral points supported on the places of `S₀ᶜ` and their conjugates. -/
lemma IsSharp.isUnramifiedOn (hF : IsSharp b S₀ F J c) [b.HasWeight γ' ψ] :
    IsUnramifiedOn b n S₀ᶜ := by
  -- Compute the coefficient of `vac ⊗ F` at `k = k * 1 = 1 * k` in two ways.
  intro k hk
  let φ : 𝒮 (S.hom T) := integrated (S.hom T) vacVector F
  let realCoeff : ℂ := fockInner (vacVector : PairFock E s t) (realPairWeil 0 γ' (1, 1) vacVector)
  have h_left : weilMatrixCoeff b φ φ (1, k) =
      realCoeff * vacuumCoeff (card m) b k * dataInner (S.hom T) F F := by
    rw [← mul_one k, hF.weilMatrixCoeff_integrated_mul 0 vacVector 1 hk.2 (one_mem _),
      ite_eq_left (one_mem _), mul_one]
  have h_right : weilMatrixCoeff b φ φ (1, k) =
      realCoeff * vacuumCoeff (card m) b (1 : Gf E n) * dataInner (S.hom T) F F := by
    rw [← one_mul k, hF.weilMatrixCoeff_integrated_mul 0 vacVector 1 (one_mem _)
      (stdLevel_le_localLevel hk.1), ite_eq_left ⟨hF.inf_supportedOn_le hk, hk.1⟩]
  have h_real : realCoeff ≠ 0 := by simp [realCoeff, Prod.mk_one_one, Fock.realVac]
  have h_coeff : vacuumCoeff (card m) b k = vacuumCoeff (card m) b (1 : Gf E n) :=
    mul_left_cancel₀ h_real (mul_right_cancel₀ hF.self_ne_zero (h_left.symm.trans h_right))
  simpa [vacuumCoeff, finMultiplier_eq_one_of_mem hk.1, Prod.mk_one_one, ← Circle.coe_inj,
    finMultiplier_eq_one_of_mem (one_mem (stdLevel E n))] using h_coeff

/-- Cutting an integral over a group into cosets. Let `μ` be left invariant on `H`, let `L` be a
measurable subgroup with countably many cosets, represented by the points `r q`. The integral of an
integrable `Φ` is the sum over the cosets `q` of the integrals of `g ↦ Φ (r q * g)` over `L`. -/
lemma _root_.New.hasSum_setIntegral_mul_coset {H : Type*} [Group H] [MeasurableSpace H]
    [MeasurableMul H] {μ : Measure H} [μ.IsMulLeftInvariant] {L : Subgroup H} [Countable (H ⧸ L)]
    (hL : MeasurableSet (L : Set H)) {r : H ⧸ L → H} (hr : ∀ q : H ⧸ L, (r q : H ⧸ L) = q)
    {Φ : H → ℂ} (hΦ : Integrable Φ μ) :
    HasSum (fun q : H ⧸ L ↦ ∫ g in (L : Set H), Φ (r q * g) ∂μ) (∫ g, Φ g ∂μ) := by
  let coset (q : H ⧸ L) : Set H := (fun g ↦ (r q)⁻¹ * g) ⁻¹' L
  have mem_coset (q : H ⧸ L) (g : H) : g ∈ coset q ↔ q = (g : H ⧸ L) := by
    rw [Set.mem_preimage, SetLike.mem_coe, ← QuotientGroup.eq, hr]
  have h_disjoint : Pairwise (Function.onFun Disjoint coset) := by
    grind [Pairwise]
  have h_cover : ⋃ q, coset q = Set.univ := by simp [Set.eq_univ_iff_forall, mem_coset]
  have h_coset (q : H ⧸ L) : ∫ g in coset q, Φ g ∂μ = ∫ g in (L : Set H), Φ (r q * g) ∂μ := by
    simpa using (measurePreserving_mul_left μ (r q)⁻¹).setIntegral_preimage_emb
      (measurableEmbedding_mulLeft _) (fun g ↦ Φ (r q * g)) L
  simpa only [h_coset, h_cover, Measure.restrict_univ] using
    hasSum_integral_iUnion (s := coset) (fun q ↦ measurable_const_mul _ hL) h_disjoint hΦ.restrict

/-- Let `F` be sharp for `J` off `S₀`, of mass `c`, let `v` be a vector of the Fock space,
`φ = v ⊗ F` and `x` a real point, and let `P` be a right `J`-invariant function on the finite
points. If `g ↦ ⟨φ, ω(x g) φ⟩ P(g)` is integrable, its integral is the sum, over the cosets `q` of
the points integral off `S₀`, of `c ⟨v, Ω(x) v⟩` times the coefficient of the vacuum and the value
of `P` at `cosetRep q`, the representative of `q` supported on `S₀ᶜ` and its conjugate. Here
`Ω(x) = realPairWeil γ γ' (x, 1)`, with `γ'` the weight of `b` and any `γ`. -/
lemma IsSharp.hasSum_integral_weilMatrixCoeff_mul (hF : IsSharp b S₀ F J c) [b.HasWeight γ' ψ]
    (γ : NumberField.InfinitePlace E → ℤ) (v : PairFock E s t) (x : GInf E s) {P : Gf E n → ℂ}
    (hP : ∀ k ∈ J, ∀ g : Gf E n, P (g * k) = P g)
    (h_int : Integrable fun g : Gf E n ↦
      weilMatrixCoeff b (integrated (S.hom T) v F) (integrated (S.hom T) v F) (x, g) * P g) :
    HasSum (fun q : Gf E n ⧸ localLevel n S₀ᶜ ↦ c * (fockInner v (realPairWeil γ γ' (x, 1) v) *
        (vacuumCoeff (card m) b (cosetRep q).val * P (cosetRep q).val)))
      (∫ g : Gf E n,
        weilMatrixCoeff b (integrated (S.hom T) v F) (integrated (S.hom T) v F) (x, g) * P g) := by
  classical
  -- Cut the finite points into the cosets; on each, `weilMatrixCoeff_integrated_mul` gives the
  -- integrand, a multiple of the function whose integral is the mass.
  let φ : 𝒮 (S.hom T) := integrated (S.hom T) v F
  have h_meas : MeasurableSet (localLevel n S₀ᶜ : Set (Gf E n)) :=
    (isOpen_coe_localLevel S₀ᶜ).measurableSet
  have h_coset (u : Gf E n) (hu : u ∈ Gf.supportedOn n S₀ᶜ) :
      ∫ g in (localLevel n S₀ᶜ : Set (Gf E n)), weilMatrixCoeff b φ φ (x, u * g) * P (u * g) =
      c * (fockInner v (realPairWeil γ γ' (x, 1) v) * (vacuumCoeff (card m) b u * P u)) := by
    rw [← integral_indicator h_meas, ← hF.integral_ite_eq_mass, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    by_cases h_level : g ∈ J ⊓ stdLevel E n
    · have hg : g ∈ localLevel n S₀ᶜ := stdLevel_le_localLevel h_level.2
      simp only [φ, Set.indicator_of_mem hg, hF.weilMatrixCoeff_integrated_mul γ v x hu hg,
        ite_eq_left h_level, hP g h_level.1]
      ring
    · simp +contextual only [φ, Set.indicator_apply_eq_zero, SetLike.mem_coe, ite_eq_right h_level,
        hF.weilMatrixCoeff_integrated_mul γ v x hu, mul_zero, zero_mul, implies_true]
  have : Countable (Gf E n ⧸ localLevel n S₀ᶜ) := countable_quotient_localLevel S₀ᶜ
  exact (hasSum_setIntegral_mul_coset h_meas mk_cosetRep h_int).congr_fun
    fun q ↦ (h_coset _ (cosetRep q).property).symm

/-- Inner product formula. Let `2 * card n < card m`, let `F` be sharp for `J` off `S₀` with mass
`c` (see `IsSharp`), let `v` be a Fock-space vector, and let `Θ` be the lift by `v ⊗ F` for the
characters `a`, `b`. Let `y`, `y'` be rapidly decreasing automorphic functions with `y` fixed by
`J`. Let `z = rallisSeries (card m) b S₀ᶜ y` be the series `∑ mc(q) R(q) y` over the cosets `q` of
the finite points integral at `S₀ᶜ`, with `mc` the vacuum coefficient. Then `⟨Θ y', Θ y⟩` equals the
volume of `[U(T)]` times `c` times the absolutely convergent integral of `⟨v, Ω(x) v⟩ ⟨y', R(x) z⟩`
over the real points `x` of `U(S)`. Here `R` is right translation and
`Ω(x) = realPairWeil γ γ' (x, 1)`, with `γ'` the weight of `b` and `γ` arbitrary. -/
theorem IsSharp.petersson_lift_eq_integral {S₀ : Set (FinPlace E)} {F : 𝒮 (S.hom T)}
    {J : Subgroup (Gf E n)} {c : ℂ} (hF : IsSharp b S₀ F J c) [b.HasWeight γ' ψ]
    (h_rank : 2 * card n < card m) (a : AutChar E) (γ : NumberField.InfinitePlace E → ℤ)
    (v : PairFock E s t) {y y' : G E s → ℂ} (hy : y ∈ S.rapidFunctions)
    (hy' : y' ∈ S.rapidFunctions) (hJ : HasLevel y J) :
    Integrable (fun x : GInf E s ↦ fockInner v (realPairWeil γ γ' (x, 1) v) *
      S.petersson y' fun g : G E s ↦ rallisSeries (card m) b S₀ᶜ y (g * (x, 1))) ∧
    T.petersson (lift (pairThetaKer S T a b) (integrated (S.hom T) v F) y')
        (lift (pairThetaKer S T a b) (integrated (S.hom T) v F) y) =
      T.quotMeasure.real Set.univ * c * ∫ x : GInf E s, fockInner v (realPairWeil γ γ' (x, 1) v) *
        S.petersson y' fun g : G E s ↦ rallisSeries (card m) b S₀ᶜ y (g * (x, 1)) := by
  -- `inner_product_formula` gives the product as an absolutely convergent adelic integral;
  -- integrate first over the finite points.
  let φ : 𝒮 (S.hom T) := integrated (S.hom T) v F
  let P (g : G E s) : ℂ := S.petersson y' fun g' ↦ y (g' * g)
  obtain ⟨h_int, h_adelic⟩ : Integrable (fun g : G E s ↦ weilMatrixCoeff b φ φ g * P g) volume ∧
      T.petersson (lift (pairThetaKer S T a b) φ y') (lift (pairThetaKer S T a b) φ y) =
        T.quotMeasure.real Set.univ * ∫ g, weilMatrixCoeff b φ φ g * P g :=
    inner_product_formula h_rank a b (hF.clean v) hy hy'
  obtain ⟨y_aut : S.IsAutomorphic y, y_rapid : S.IsRapid y⟩ := hy
  obtain ⟨y'_aut : S.IsAutomorphic y', y'_rapid : S.IsRapid y'⟩ := hy'
  have y_bdd : IsBoundedMeasurable y := .of_continuous y_rapid.bounded y_aut.continuous
  have y'_int : Integrable y' S.quotMeasure := y'_rapid.integrable y'_aut.continuous
  have h_level (x : GInf E s) (k : Gf E n) (hk : k ∈ J) (g : Gf E n) : P (x, g * k) = P (x, g) := by
    have h_split : ((x, g * k) : G E s) = (x, g) * (1, k) := by simp
    simp only [P, h_split, ← mul_assoc, hJ k hk]
  have h_finite : ∀ᵐ x : GInf E s, ∫ g : Gf E n, weilMatrixCoeff b φ φ (x, g) * P (x, g) =
      c * (fockInner v (realPairWeil γ γ' (x, 1) v) *
        S.petersson y' fun g ↦ rallisSeries (card m) b S₀ᶜ y (g * (x, 1))) := by
    filter_upwards [h_int.prod_right_ae] with x hx
    have h_series : HasSum (fun q : Gf E n ⧸ localLevel n S₀ᶜ ↦
        vacuumCoeff (card m) b (cosetRep q).val * P (x, (cosetRep q).val))
        (S.petersson y' fun g ↦ rallisSeries (card m) b S₀ᶜ y (g * (x, 1))) := by
      simpa [P, mul_assoc] using hasSum_petersson_rallisSeries h_rank b S₀ᶜ y_bdd y'_int (x, 1)
    exact (hF.hasSum_integral_weilMatrixCoeff_mul γ v x (h_level x) hx).unique
      ((h_series.mul_left _).mul_left c)
  refine ⟨(integrable_const_mul_iff hF.mass_ne_zero.isUnit _).1
    (h_int.integral_prod_left.congr h_finite), ?_⟩
  rw [h_adelic, Measure.volume_eq_prod, integral_prod _ h_int, integral_congr_ae h_finite,
    integral_const_mul, mul_assoc]

/-- Let `card m > 2 * card n` and let `F` on `Hom(S, T)` be sharp for `J` off `S₀` with mass `c`
(see `IsSharp`). Let `y` be automorphic, rapidly decreasing and fixed by `J`, let `v` be a
Fock-space vector and let `a`, `b` be characters. If the theta lift of `y` by `v ⊗ F` for
`pairThetaKer S T a b` vanishes and `x ↦ ⟨v, Ω(x) v⟩` is integrable, then its convolution `realConv`
with `y` is zero. Here `Ω(x) = realPairWeil γ γ' (x, 1)`, with `γ'` the weight of `b`. -/
lemma realConv_eq_zero_of_lift_eq_zero (hF : IsSharp b S₀ F J c) [b.HasWeight γ' ψ]
    (v : PairFock E s t) (hJ : HasLevel y J) (hy : y ∈ S.rapidFunctions)
    (h_rank : 2 * card n < card m)
    (h_lift : lift (pairThetaKer S T a b) (integrated (S.hom T) v F) y = 0)
    (γ : NumberField.InfinitePlace E → ℤ)
    (h_int : Integrable fun x : GInf E s ↦ fockInner v (realPairWeil γ γ' (x, 1) v)) :
    realConv (fun x : GInf E s ↦ fockInner v (realPairWeil γ γ' (x, 1) v)) y = 0 := by
  -- The convolution `y₁` is bounded and fixed by the integral points supported off `S₀`, so it is
  -- enough to show that its series `z` vanishes, that is, `⟨z, z⟩ = 0`.
  set κ : GInf E s → ℂ := fun x ↦ fockInner v (realPairWeil γ γ' (x, 1) v)
  let y₁ : G E s → ℂ := realConv κ y
  let z : G E s → ℂ := rallisSeries (card m) b S₀ᶜ y₁
  have ⟨y_aut, y_rapid⟩ : S.IsAutomorphic y ∧ S.IsRapid y := hy
  have y_bdd : IsBoundedMeasurable y := .of_continuous y_rapid.bounded y_aut.continuous
  obtain ⟨K, hK⟩ := y_aut.exists_level
  obtain ⟨y₁_aut, y₁_bdd⟩ : S.IsAutomorphic y₁ ∧ IsBoundedMeasurable y₁ :=
    isAutomorphic_realConv K y_bdd y_aut.rat_mul hK h_int
  have y₁_level : HasLevel y₁ (stdLevel E n ⊓ Gf.supportedOn n S₀ᶜ) := fun k hk_mem g ↦ by
    have h_comm (x : GInf E s) : g * (1, k) * (x, 1) = g * (x, 1) * (1, k) := by simp [mul_assoc]
    simp only [y₁, realConv, h_comm, hJ k (hF.inf_supportedOn_le hk_mem)]
  refine eq_zero_of_rallisSeries_eq_zero h_rank hF.isUnramifiedOn y₁_bdd.bounded y₁_level ?_
  have z_aut : S.IsAutomorphic z :=
    isAutomorphic_rallisSeries h_rank hF.isUnramifiedOn y₁_aut y₁_bdd.bounded y₁_level
  have series_bdd {φ : G E s → ℂ} (φ_aut : S.IsAutomorphic φ) (φ_bdd : IsBoundedMeasurable φ) :
      IsBoundedMeasurable (rallisSeries (card m) b S₀ᶜ φ) := by
    obtain ⟨B, hB⟩ := φ_bdd.bounded
    exact .of_continuous ⟨_, norm_rallisSeries_le h_rank b S₀ᶜ hB⟩
      (continuous_rallisSeries h_rank b S₀ᶜ φ_aut.continuous φ_bdd.bounded)
  have z_bdd : IsBoundedMeasurable z := series_bdd y₁_aut y₁_bdd
  -- The series commutes with real translations, so by the inner product formula `z` is orthogonal
  -- to every rapidly decreasing `y'`.
  have h_orth {y' : G E s → ℂ} (hy' : y' ∈ S.rapidFunctions) : S.petersson y' z = 0 := by
    obtain ⟨-, h_formula⟩ := hF.petersson_lift_eq_integral h_rank a γ v hy hy' hJ
    have y'_bdd : IsBoundedMeasurable y' := .of_continuous hy'.2.bounded hy'.1.continuous
    rw [← petersson_realConv_right (series_bdd y_aut y_bdd) h_int y'_bdd,
      realConv_rallisSeries h_rank b S₀ᶜ y_bdd h_int, h_lift] at h_formula
    simpa [petersson, hF.mass_ne_zero, measureReal_univ_ne_zero, z, y₁] using h_formula
  -- `z` is a sum of averages of translates of `y`, and the translates are rapidly decreasing.
  have h_translate (x : G E s) : S.petersson z (fun g : G E s ↦ y (g * x)) = 0 := by
    rw [← conj_petersson, h_orth ⟨y_aut.comp_mul_right x, y_rapid.comp_mul_right⟩, map_zero]
  have h_average (u : Gf E n) : S.petersson z (fun g : G E s ↦ y₁ (g * (1, u))) = 0 := by
    have h_conv : (fun g : G E s ↦ y₁ (g * (1, u))) = realConv κ fun g ↦ y (g * (1, u)) :=
      funext fun g ↦ by simp [y₁, realConv, mul_assoc]
    rw [h_conv, petersson_realConv_right (y_bdd.comp (measurable_mul_const (1, u))) h_int z_bdd]
    simp only [mul_assoc, h_translate, mul_zero, integral_zero]
  apply z_aut.eq_zero_of_petersson_self (z_bdd.memLp_top.mono_exponent le_top)
  have z_int : Integrable z S.quotMeasure := z_bdd.memLp_top.integrable le_top
  have h_series : HasSum (fun q : Gf E n ⧸ localLevel n S₀ᶜ ↦
      vacuumCoeff (card m) b (cosetRep q).val *
        S.petersson z fun g : G E s ↦ y₁ (g * (1, (cosetRep q).val))) (S.petersson z z) := by
    simpa only [mul_one] using hasSum_petersson_rallisSeries (S := S) h_rank b S₀ᶜ y₁_bdd z_int 1
  simpa only [h_average, mul_zero, tsum_zero] using h_series.tsum_eq.symm

/-- Injectivity and norm of the lift, in Weil's range `2 * card n < card m`. Let the vector `v` of
the Fock space be an edge (a real datum that carries type `e` to type `e'`, such as the vector of
the joint harmonic of corresponding parameters) for the weights `γ`, `γ'`. There is `C ≠ 0`,
depending only on these real data and the spaces, with the following property. Let `a`, `b` be
characters of weights `γ`, `γ'`, let the finite datum `F` be sharp for `J`
off `S₀`, of mass `c` (see `IsSharp`), and let `L` be the lift by `v ⊗ F`. On the forms `y` of type
`e` fixed by `J` the lift is injective, and `⟨L y', L y⟩` is `C c` times the Petersson product of
`y'` with the series `rallisSeries` of `y` off `S₀`, for all forms `y'` of type `e`. -/
theorem exists_petersson_formLift_eq_rallisSeries {γ : NumberField.InfinitePlace E → ℤ}
    {v : PairFock E s t} {e : GInf E s → ℂ} {e' : GInf E t → ℂ}
    (h_edge : IsEdge (realPairWeil γ γ') e e' v) (h_rank : 2 * card n < card m) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ (a b : AutChar E) {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
      {S₀ : Set (FinPlace E)} {J : Subgroup (Gf E n)} {F : 𝒮 (S.hom T)} {c : ℂ}
      [a.HasWeight γ ψ] [b.HasWeight γ' ψ'], IsSharp b S₀ F J c →
      ∀ y : S.Form e, HasLevel y J →
        let L : S.Form e →ₗ[ℂ] T.Form e' :=
          formLift (pairThetaKer S T a b) e e' ((S.hom T).integrated v F)
        (L y = 0 → y = 0) ∧
        ∀ y' : S.Form e,
          T.petersson (L y') (L y) = C * c * S.petersson y' (rallisSeries (card m) b S₀ᶜ y) := by
  -- The real integral `Z` of `⟨v, Ω(x) v⟩` against the coefficient of the type `e` is not zero for
  -- an edge.
  let Z : ℂ :=
    ∫ x : GInf E s, fockInner v (realPairWeil γ γ' (x, 1) v) * (starRingEnd ℂ (e x) / e 1)
  have hZ : Z ≠ 0 := h_edge.zetaIntegral_ne_zero
  refine ⟨T.quotMeasure.real univ * Z, by simp [hZ, measureReal_univ_ne_zero], ?_⟩
  intro a b ψ ψ' S₀ J F c _ _ hF y hJ
  -- Forms of type `e` are rapid, and on them `formLift` is the lift of functions.
  have h_arr : IsArrow (pairThetaKer S T a b) e e' ((S.hom T).integrated v F) :=
    (h_edge.isArrow a b hF.mem_finitePart).1
  simp only [h_arr.coe_formLift]
  -- On forms of type `e`, real translates scale the Petersson product by `conj (e x) / e 1`.
  have h_real (y' z : S.Form e) : ∫ x : GInf E s, fockInner v (realPairWeil γ γ' (x, 1) v) *
      S.petersson y' (fun g : G E s ↦ z.val (g * (x, 1))) = Z * S.petersson y' z := by
    simp [y'.property.petersson_real_translate h_edge.isCuspKernel_source z.property, ← mul_assoc,
      Z, integral_mul_const]
  -- The series `z` of `y` is a form of type `e`, so the real integral of the inner product formula
  -- is `h_real` for `z`.
  have y_level : HasLevel y (stdLevel E n ⊓ Gf.supportedOn n S₀ᶜ) :=
    fun k hk ↦ hJ k (hF.inf_supportedOn_le hk)
  obtain ⟨z : S.Form e, -, hz : ⇑z = rallisSeries (card m) b S₀ᶜ y⟩ :=
    exists_form_eq_rallisSeries h_rank hF.isUnramifiedOn le_rfl
      (inf_le_left.trans stdLevel_le_localLevel) y_level
  rw [← hz]
  set Θ : (G E s → ℂ) → G E t → ℂ := lift (pairThetaKer S T a b) ((S.hom T).integrated v F)
  have h_norm (y' : S.Form e) :
      T.petersson (Θ y') (Θ y) = T.quotMeasure.real univ * Z * c * S.petersson y' z := by
    obtain ⟨y_rapid, -⟩ := h_arr y
    obtain ⟨y'_rapid, -⟩ := h_arr y'
    obtain ⟨-, h_integral⟩ := hF.petersson_lift_eq_integral h_rank a γ v y_rapid y'_rapid hJ
    rw [h_integral, ← hz, h_real y' z]
    ring
  refine ⟨fun h_zero ↦ ?_, h_norm⟩
  -- If the lift vanishes, `z` is orthogonal to itself; and the series is injective.
  have h_lift : Θ y = 0 := (h_arr.coe_formLift y).symm.trans (congrArg Subtype.val h_zero)
  have z_zero : z = 0 := by
    have h_inner : T.petersson (Θ z) (Θ y) =
        T.quotMeasure.real univ * Z * c * S.petersson z z := h_norm z
    rw [h_lift, ← inner_eq_petersson] at h_inner
    simpa [petersson, hZ, hF.mass_ne_zero, measureReal_univ_ne_zero] using h_inner
  have h_series : rallisSeries (card m) b S₀ᶜ y = 0 := hz.symm.trans (congrArg Subtype.val z_zero)
  exact Subtype.ext (eq_zero_of_rallisSeries_eq_zero h_rank hF.isUnramifiedOn y.property.bounded
    y_level h_series)

/-- Rallis' inner product formula with the series written out as a sum over cosets. Let
`2 * card n < card m` and let `v` be an edge from type `e` to type `e'` for the weights `γ`, `γ'`.
There is `A ≠ 0`, depending only on the spaces `S`, `T` and the real data, with the following
property. Let `a`, `b` be characters of weights `γ`, `γ'`, let the finite datum `F` be sharp for `J`
off `S₀`, of mass `c`, and let `L` be the lift by `v ⊗ F`. Then `L` is injective on the forms of
type `e` fixed by `J`, and for such a form `y` and any form `y'` of type `e`, `⟨L y', L y⟩` is the
absolutely convergent sum of `A * c` times `cosetTerm` (the vacuum coefficient at `q` times
`⟨y', R(q) y⟩`) over the cosets `q` of the points integral off `S₀`. -/
lemma rallis_inner_product_cosetTerm {γ : NumberField.InfinitePlace E → ℤ} {v : PairFock E s t}
    {e : GInf E s → ℂ} {e' : GInf E t → ℂ} (h_edge : IsEdge (realPairWeil γ γ') e e' v)
    (h_rank : 2 * card n < card m) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ (a b : AutChar E) {ψ ψ' : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
      {S₀ : Set (FinPlace E)} {J : Subgroup (Gf E n)} {F : 𝒮 (S.hom T)} {c : ℂ}
      [a.HasWeight γ ψ] [b.HasWeight γ' ψ'], IsSharp b S₀ F J c →
      ∀ y : S.Form e, HasLevel y J →
        let L : S.Form e →ₗ[ℂ] T.Form e' :=
          formLift (pairThetaKer S T a b) e e' ((S.hom T).integrated v F)
        (L y = 0 → y = 0) ∧
        ∀ y' : S.Form e,
          HasSum (fun q : Gf E n ⧸ localLevel n S₀ᶜ ↦ A * c * cosetTerm (card m) b S₀ᶜ y' y q)
            (T.petersson (L y') (L y)) := by
  obtain ⟨C, hC, h_rallis⟩ :=
    exists_petersson_formLift_eq_rallisSeries (S := S) (T := T) h_edge h_rank
  refine ⟨C, hC, ?_⟩
  intro a b ψ ψ' S₀ J F c _ _ hF y hJ L
  obtain ⟨h_inj, h_norm⟩ : (L y = 0 → y = 0) ∧ ∀ y' : S.Form e,
      T.petersson (L y') (L y) = C * c * S.petersson y' (rallisSeries (card m) b S₀ᶜ y) :=
    h_rallis a b hF y hJ
  refine ⟨h_inj, fun y' ↦ ?_⟩
  -- Expand the pairing with the series term by term.
  have h_series : HasSum (fun q : Gf E n ⧸ localLevel n S₀ᶜ ↦
      vacuumCoeff (card m) b (cosetRep q).val *
        S.petersson y' fun g : G E s ↦ y (g * (1, (cosetRep q).val)))
      (S.petersson y' (rallisSeries (card m) b S₀ᶜ y)) := by
    simpa only [mul_one] using hasSum_petersson_rallisSeries h_rank b S₀ᶜ
      y.property.isBoundedMeasurable (y'.property.memLp.integrable one_le_two) 1
  rw [h_norm y']
  exact h_series.mul_left (C * c)

end New.SiegelWeil

/-!
## Sharp data modulo 𝔪 and the vacuum sum in rank one

A modulus 𝔪 (`New.Modulus`) is a nonzero ideal of O_E prime to its conjugate; `𝔪.ResidueRing` is
O_E/𝔪 and `𝔪.places` the set of places dividing 𝔪.
-/

namespace New

open HeckeChar Gf Matrix Fintype Valued Rows Space Modulus SiegelWeil WeilData Finset NumberField
variable {E n m : Type} [Field E] [CMType E] {𝔪 : Modulus E} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ} [WeilData E] {w : FinPlace E}
  {ν : AutChar E}

/-- A function `Ψ ≠ 0` on matrices modulo `𝔪` is sharp for a group `J` with `J(𝔪) ≤ J ≤ K₀` if `J`
fixes `Ψ ⊗ vac` and, for a fixed matrix `A`, the matrix `A x` lies in the image of `J` whenever
`Ψ x ≠ 0`. Here `K₀ = stdLevel E n` is the group of integral points, `J(𝔪)` consists of those that
are `1` modulo `𝔪`, and `Ψ ⊗ vac = vacuumDatum S T 𝔪 Ψ`. -/
structure SiegelWeil.IsSharpFn (S : Space E n s) (T : Space E m t) (b : AutChar E) (𝔪 : Modulus E)
    (J : Subgroup (Gf E n)) (Ψ : Matrix m n 𝔪.ResidueRing → ℂ) : Prop where
  /-- The principal level of `𝔪` lies in `J`. -/
  principal_le : 𝔪.levelOfSubgroup ⊥ ≤ J
  /-- The points of `J` are integral. -/
  le_stdLevel : J ≤ stdLevel E n
  /-- The function is not zero. -/
  ne_zero : Ψ ≠ 0
  /-- The group `J` fixes the datum `Ψ ⊗ vac`. -/
  fixes : ∀ k ∈ J, pairWeil S T 1 b ((1, k), 1) (vacuumDatum S T 𝔪 Ψ).1 = (vacuumDatum S T 𝔪 Ψ).1
  /-- On the support of `Ψ` the matrix `A x` is the reduction of a point of `J`. -/
  exists_mul_eq : ∃ A : Matrix n m 𝔪.ResidueRing,
    ∀ x : Matrix m n 𝔪.ResidueRing,
      Ψ x ≠ 0 → ∃ k : stdLevel E n, k.1 ∈ J ∧ (𝔪.reductionGL k).1 = A * x

section IsSharpFn

variable {S : Space E n s} {T : Space E m t} {b : AutChar E} {J : Subgroup (Gf E n)}
  {Ψ : Matrix m n 𝔪.ResidueRing → ℂ}

/-- If `Ψ` is sharp for `J`, then at a place of `𝔪` every matrix in the support of the lift of `Ψ`
to finite adelic vectors is primitive: integral with an integral left inverse. -/
lemma SiegelWeil.IsSharpFn.isPrimitiveMatrix (hΨ : IsSharpFn S T b 𝔪 J Ψ) {w : FinPlace E}
    (hw : w ∈ 𝔪.places) {x : m × n → 𝔸f E} (hx : 𝔪.liftFn (Ψ ∘ vecToMatrix) x ≠ 0) :
    IsPrimitiveMatrix (LocInt w).toSubring ((vecToMatrix x).map (evalAt w)) := by
  obtain ⟨A, hA⟩ := hΨ.exists_mul_eq
  refine isPrimitiveMatrix_of_liftFn_ne_zero (of Prod.mk) (fun y hy ↦ ?_) hw hx
  -- The matrix `A y` is invertible, so `y` has a left inverse modulo `𝔪`.
  obtain ⟨k, -, hk⟩ := hA (vecToMatrix y) hy
  have h_inv : (𝔪.reductionGL k)⁻¹.val * A * vecToMatrix y = (1 : Matrix n n 𝔪.ResidueRing) := by
    rw [Matrix.mul_assoc, ← hk, Units.inv_mul]
  exact ⟨_, h_inv⟩

/-- Let `Ψ` be sharp for `J` and let the integral point `g` lie outside `J`. Then `x` and `x ḡ`,
where `ḡ` is `g` modulo `𝔪`, are not both in the support of `Ψ`. -/
lemma SiegelWeil.IsSharpFn.eq_zero_or_eq_zero (hΨ : IsSharpFn S T b 𝔪 J Ψ) {g : stdLevel E n}
    (hg : g.val ∉ J) (x : Matrix m n 𝔪.ResidueRing) :
    Ψ x = 0 ∨ Ψ (x * (𝔪.reductionGL g).val) = 0 := by
  -- Otherwise `g` would be congruent to `(A x)⁻¹ (A x g)`, a quotient of points of `J`.
  obtain ⟨A, hA⟩ := hΨ.exists_mul_eq
  by_contra! ⟨hx, hxg⟩
  obtain ⟨k₁, hk₁_mem, hk₁⟩ := hA _ hx
  obtain ⟨k₂, hk₂_mem, hk₂⟩ := hA _ hxg
  have red_eq : 𝔪.reductionGL (k₂⁻¹ * (k₁ * g)) = 1 := by
    simp [inv_mul_eq_one, Units.ext_iff, hk₁, hk₂, Matrix.mul_assoc]
  have h_mem : k₂.val⁻¹ * (k₁.val * g.val) ∈ J := hΨ.principal_le ⟨_, red_eq, rfl⟩
  exact hg (by simpa [mul_mem_cancel_left, hk₁_mem, hk₂_mem] using h_mem)

/-- An integral finite point `k` of `U(S)` sends the datum `Ψ ⊗ vac` to `b(det k)⁻¹` times the datum
of `x ↦ Ψ (x k̄)`, where `k̄` is `k` modulo `𝔪`. -/
lemma SiegelWeil.pairWeil_stdLevel_vacuumDatum (S : Space E n s) (T : Space E m t) (b : AutChar E)
    (k : stdLevel E n) (Ψ : Matrix m n 𝔪.ResidueRing → ℂ) :
    pairWeil S T 1 b ((1, k.val), 1) (vacuumDatum S T 𝔪 Ψ).1 = ((b.val (detFin s k.val))⁻¹ : ℂ) •
      (vacuumDatum S T 𝔪 fun x : Matrix m n 𝔪.ResidueRing ↦ Ψ (x * (𝔪.reductionGL k).val)).1 := by
  simpa [vacuumDatum, Prod.mk_one_one] using pairWeil_modDatum_stdLevel S T 1 b 𝔪 k 1 Ψ
    Fock.vacVector

/-- Let `Ψ` be sharp for `J` and let the integral point `g` lie outside `J`. Then the matrix
coefficient at `g` of the datum `Ψ ⊗ vac` is zero. -/
lemma SiegelWeil.IsSharpFn.weilMatrixCoeff_eq_zero_of_mem_stdLevel_of_notMem
    (hΨ : IsSharpFn S T b 𝔪 J Ψ) (g : stdLevel E n) (hg : g.val ∉ J) :
    weilMatrixCoeff b (vacuumDatum S T 𝔪 Ψ).1 (vacuumDatum S T 𝔪 Ψ).1 (1, g.val) = 0 := by
  -- The point `g` acts on `Ψ` through its reduction, up to a scalar.
  have h_sum : star (Ψ ∘ vecToMatrix) ⬝ᵥ (fun x ↦ Ψ (x * (𝔪.reductionGL g).val)) ∘ vecToMatrix =
    0 :=
    sum_eq_zero fun x _ ↦ by simpa using hΨ.eq_zero_or_eq_zero hg (vecToMatrix x)
  rw [weilMatrixCoeff, pairWeil_stdLevel_vacuumDatum]
  simp [vacuumDatum, h_sum, ↓ isConjDisjoint_places, ↓ dataInner_schrodingerOp, ↓ localInner_liftFn]

/-- Let `Ψ` be sharp for `J` and let the finite point `g` be integral off `𝔪 𝔪̄` but not everywhere.
Then the matrix coefficient at `g` of the datum `Ψ ⊗ vac` is zero. -/
lemma SiegelWeil.IsSharpFn.weilMatrixCoeff_eq_zero_of_notMem_stdLevel (hΨ : IsSharpFn S T b 𝔪 J Ψ)
    {g : Gf E n} (g_off : g ∈ localLevel n 𝔪.places.conjClosureᶜ) (hg : g ∉ stdLevel E n) :
    weilMatrixCoeff b (vacuumDatum S T 𝔪 Ψ).1 (vacuumDatum S T 𝔪 Ψ).1 (1, g) = 0 := by
  -- If `x` and `x g` were both primitive at the places of `𝔪`, `g` would be integral there, hence
  -- everywhere.
  have h_supp (x : m × n → 𝔸f E) : 𝔪.liftFn (Ψ ∘ vecToMatrix) x = 0 ∨
      𝔪.liftFn (Ψ ∘ vecToMatrix) (matrixToVec (vecToMatrix x * g.val.val)) = 0 := by
    by_contra! ⟨hx, hxg⟩
    have h_integral (w : FinPlace E) (hw : w ∈ 𝔪.places) : g.atPlace w ∈ localIntGL n w := by
      have h_prod : IsPrimitiveMatrix (LocInt w).toSubring
          ((vecToMatrix x).map (evalAt w) * (g.atPlace w).val) := by
        simpa [Matrix.map_mul] using! hΨ.isPrimitiveMatrix hw hxg
      exact (isPrimitiveMatrix_iff_mem_intGL _).1 ((hΨ.isPrimitiveMatrix hw hx).mul_iff.1 h_prod)
    -- Integrality passes from a place to its conjugate by unitarity.
    grind [mem_stdLevel_iff, atPlace_star_mem_iff, mem_localLevel]
  -- The point `g` translates `Ψ` (`omega_schrodingerOp`), so the matrix coefficient is a multiple
  -- of the integral of `conj (Ψ x) * Ψ (x g)`, whose integrand vanishes.
  let p : G E (homSigns s t) := G.onHom ((1, g), 1)
  have h_local : localInner 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMatrix))
      (fun x ↦ 𝔪.liftFn (Ψ ∘ vecToMatrix) (p.2⁻¹.val.val *ᵥ x)) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simpa [p] using h_supp x
  rw [vacuumDatum, weilMatrixCoeff, pairWeil_apply,
    (omega_schrodingerOp 𝔪.isConjDisjoint_places _ p _).2,
    map_smul, dataInner_schrodingerOp 𝔪.isConjDisjoint_places, h_local, zero_mul, smul_zero]

/-- The coefficient of a sharp datum. Let the signs of `S` agree or `𝔪 ≠ (1)`, and let `Ψ` be sharp
for `J` relative to `b` (`IsSharpFn`): `Ψ ≠ 0` is a function on `m × n` matrices modulo `𝔪`,
`J(𝔪) ≤ J ≤ K₀` with `K₀ = stdLevel E n`, `J` fixes `Ψ ⊗ vac`, and for a fixed matrix `A` the matrix
`A x` lies in the image of `J` whenever `Ψ x ≠ 0`. Then `Ψ ⊗ vac` (`vacuumDatum`) satisfies
`IsSharp` for `J` off the places of `𝔪 𝔪̄`: its matrix coefficient at the finite points integral off
`𝔪 𝔪̄` is the mean of `|Ψ|²` times the indicator of `J`, and its mass is this mean divided by the
index `[K₀ : J ∩ K₀]`. -/
lemma SiegelWeil.IsSharpFn.isSharp (hΨ : IsSharpFn S T b 𝔪 J Ψ)
    (hn : (∀ i j : n, s i = s j) ∨ Nonempty 𝔪.places) :
    IsSharp b 𝔪.places.conjClosure (vacuumDatum S T 𝔪 Ψ).1 J
      (star Ψ ⬝ᵥ Ψ / card (m × n → 𝔪.ResidueRing) / stdLevelIndex J) := by
  -- On `J` the datum is fixed. If the coefficient at `g` is not zero, some `x` and `x g` lie in the
  -- support of `Ψ`; this makes `g` integral and then puts it in `J` (the two lemmas above). The
  -- hypothesis `hn` serves only for cleanness.
  -- Sums over matrices are sums over vectors indexed by `m × n`.
  have h_curry : star (Ψ ∘ vecToMatrix) ⬝ᵥ (Ψ ∘ vecToMatrix) = star Ψ ⬝ᵥ Ψ :=
    comp_equiv_dotProduct_comp_equiv (star Ψ) Ψ (Equiv.curry m n 𝔪.ResidueRing)
  have h_norm : dataInner (S.hom T) (vacuumDatum S T 𝔪 Ψ).1 (vacuumDatum S T 𝔪 Ψ).1 =
      star Ψ ⬝ᵥ Ψ / card (m × n → 𝔪.ResidueRing) := by
    simp [vacuumDatum, ← h_curry, ↓ isConjDisjoint_places, ↓ dataInner_schrodingerOp,
      ↓ localInner_liftFn]
  refine ⟨?_, (vacuumDatum S T 𝔪 Ψ).2, fun B v hB ↦ ?_, fun g g_off ↦ ?_, by rw [h_norm],
    fun v ↦ hn.imp_right fun ⟨w⟩ ↦ ?_⟩
  · open scoped ComplexOrder in simp [h_norm, dotProduct_star_self_eq_zero, hΨ.ne_zero]
  · -- a vacuum off `𝔪 𝔪̄`
    simp [vacuumDatum, projOn_schrodingerOp_vacElem, hB]
  · -- the coefficient at a point `g` integral off `𝔪 𝔪̄`
    split_ifs with g_lvl
    · exact congrArg (dataInner (S.hom T) (vacuumDatum S T 𝔪 Ψ).1) (hΨ.fixes g g_lvl.1)
    by_cases g_int : g ∈ stdLevel E n
    · exact hΨ.weilMatrixCoeff_eq_zero_of_mem_stdLevel_of_notMem ⟨g, g_int⟩ fun h_mem ↦
        g_lvl ⟨h_mem, g_int⟩
    · exact hΨ.weilMatrixCoeff_eq_zero_of_notMem_stdLevel g_off g_int
  · -- cleanness: if `𝔪` has a place `w`, primitive matrices have a left inverse there
    refine ⟨𝔪.places, 𝔪.liftFn (Ψ ∘ vecToMatrix), w.val, _, 𝔪.isConjDisjoint_places,
      inferInstance, fun y hy ↦ ?_, integrated_schrodingerOp ..⟩
    exact (hΨ.isPrimitiveMatrix w.property hy).2.imp fun L h ↦ h.2

end IsSharpFn

/-- Let `b` have weight `γ` and tame part `ψ` trivial at every finite place not dividing `𝔪`. Let
`F ≠ 0` be a function on `m × n` matrices modulo `𝔪` with `A * x = 1` whenever `F x ≠ 0`. Then `F`
is sharp (`IsSharpFn`) for the principal level `J(𝔪) = 𝔪.levelOfSubgroup ⊥`, the points of
`stdLevel E n` that are `1` modulo `𝔪`: `J(𝔪)` fixes `F ⊗ vac`, and `A x` lies in the trivial image
of `J(𝔪)` modulo `𝔪` whenever `F x ≠ 0`. Examples are the point datum, which is the indicator of the
matrix with blocks `1` and `0`, and the constant `1` for `𝔪 = (1)`. -/
lemma SiegelWeil.isSharpFn_of_mul_eq_one (S : Space E n s) (T : Space E m t) (b : AutChar E)
    {γ : InfinitePlace E → ℤ} {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ} [hb : b.HasWeight γ ψ]
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) {F : Matrix m n 𝔪.ResidueRing → ℂ}
    (hF_ne : F ≠ 0) (A : Matrix n m 𝔪.ResidueRing)
    (hA : ∀ x : Matrix m n 𝔪.ResidueRing, F x ≠ 0 → A * x = 1) :
    IsSharpFn S T b 𝔪 (𝔪.levelOfSubgroup ⊥) F := by
  refine
    { principal_le := le_rfl
      le_stdLevel := Subgroup.map_subtype_le _
      ne_zero := hF_ne
      fixes := ?_
      exists_mul_eq := ⟨A, fun x hx ↦ ⟨1, one_mem _, by simp [hA x hx]⟩⟩ }
  rintro _ ⟨k, hk, rfl⟩
  -- An element `k ≡ 1` modulo `𝔪` acts by the scalar `b (det k)⁻¹ = 1`.
  have h_red : 𝔪.reductionGL k = 1 := by simpa using hk
  change pairWeil S T 1 b ((1, k.val), 1) (vacuumDatum S T 𝔪 F).1 = (vacuumDatum S T 𝔪 F).1
  simp [pairWeil_stdLevel_vacuumDatum, h_red, hb.apply_det_eq_charOfTamePart hψ k]

/-- The case of the principal level. Let the signs of `S` agree or `𝔪 ≠ (1)`, let `b` have trivial
tame part off `𝔪`, and let `F ≠ 0` be supported in `{x | A x = 1}`. Then the datum
`vacuumDatum S T 𝔪 F`, which is `F` at `𝔪` and the vacuum elsewhere, satisfies `IsSharp` for
`J(𝔪)` off the places of `𝔪 𝔪̄`. Its mass is the mean of `|F|²` divided by the order of
`GL_n(𝓞/𝔪)`. -/
lemma SiegelWeil.isSharp_vacuumDatum_of_mul_eq_one {S : Space E n s} (T : Space E m t)
    (b : AutChar E) (hn : (∀ i j : n, s i = s j) ∨ Nonempty 𝔪.places) (A : Matrix n m 𝔪.ResidueRing)
    {F : Matrix m n 𝔪.ResidueRing → ℂ} (hA : ∀ x : Matrix m n 𝔪.ResidueRing, F x ≠ 0 → A * x = 1)
    {γ : InfinitePlace E → ℤ} {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ} [hb : b.HasWeight γ ψ]
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) (h_norm : star F ⬝ᵥ F ≠ 0) :
    IsSharp b 𝔪.places.conjClosure (vacuumDatum S T 𝔪 F).1 (𝔪.levelOfSubgroup ⊥)
      (star F ⬝ᵥ F / card (m × n → 𝔪.ResidueRing) / card (GL n 𝔪.ResidueRing)) := by
  simpa [stdLevelIndex_levelOfSubgroup] using
    (isSharpFn_of_mul_eq_one S T b hψ (fun h ↦ h_norm (by simp [h])) A hA).isSharp hn

/-! ### The value of the vacuum coefficient -/

omit [WeilData E] in
/-- Let the character `b` have weight `l` and tame part `ψ` (`New.AutChar.HasWeight`). Then `b` is
trivial at an adelic point `u` of `U(1)` that is `1` at infinity, integral at the finite places,
and `1` at every finite place where `ψ` is not trivial. -/
lemma AutChar.HasWeight.apply_eq_one {b : AutChar E} {l : InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (hb : b.HasWeight l ψ) {u : unitary (𝔸 E)}
    (h_inf : u.val.1 = 1) (h_int : u.val.2 ∈ Ô E)
    (h_fin : ∀ w : FinPlace E, ψ w = 1 ∨ u.val.2 w = 1) : b.val u = 1 := by
  have h_tame (w : FinPlace E) : ψ w (reduceAt w ⟨u.val.2, h_int⟩) = 1 := by
    obtain hψ | hu := h_fin w
    · simp [hψ, MulChar.one_apply]
    · have h_red : reduceAt w ⟨u.val.2, h_int⟩ = 1 :=
        (congrArg (IsLocalRing.residue (LocInt w)) (Subtype.ext hu)).trans (map_one _)
      rw [h_red, map_one]
  ext
  simp [hb.apply_eq u h_int, h_tame, h_inf]

/-- Let the finite unitary point `γ` be supported on the places in `A` and their conjugates, and
let the character `b` have a weight and a tame part `ψ` that is trivial there. Let `y` saturate `γ`,
that is `y Ôⁿ = Ôⁿ ∩ γ⁻¹ Ôⁿ`, and let `c` be an idele of the ideal `𝔣` of `det y` that is `1` at
the other places. Then the vacuum coefficient `(b(det γ) * finMultiplier γ ^ M)⁻¹` is
`χ(c) |c| ^ (M / 2) = χ(𝔣) N𝔣 ^ (-M / 2)`, where `χ = b.spaceChar M` is the splitting character. -/
lemma SiegelWeil.vacuumCoeff_eq_spaceChar (M : ℕ) {b : AutChar E} {l : InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (hb : b.HasWeight l ψ) {A : Set (FinPlace E)}
    (hψ : ∀ w ∈ A.conjClosure, ψ w = 1) {γ : Gf E n} (hγ : γ ∈ supportedOn n A)
    {y : GL n (𝔸f E)} (hy : IsSaturating (Ô E).matrix γ.val y) {c : (𝔸f E)ˣ}
    (hc_val : ∀ w : FinPlace E, v (c.val w) = v (y.val.det w))
    (hc_one : ∀ w ∉ A.conjClosure, c.val w = 1) :
    vacuumCoeff M b γ =
      (b.spaceChar M).val (finIdeleIncl c) * √(ideleAbs (finIdeleIncl c)) ^ M := by
  -- The multiplier of `γ` is `υ(c) |c| ^ (-1 / 2)`. As `γ⁻¹` is the adjoint of `γ`, the ideal of
  -- `det (γ y)` is the conjugate of `𝔣`, so `det γ` is `c̄ / c` times a unit that `b` does not see.
  have h_mult : finMultiplier γ = chiFin c :=
    hy.glMultiplier_eq.trans (chiFin_congr fun w ↦ (hc_val w).symm)
  -- The element `u = det γ * c / c̄` of norm one is a unit, and it is `1` off `A` and its
  -- conjugate.
  let u : unitary (𝔸 E) := detFin 1 γ * divStar (finIdeleIncl c)
  have hu_apply (w : FinPlace E) :
      u.val.2 w = γ.val.val.det w * (c.val w * conjLoc (star_star w) (c.val (star w))⁻¹) := by
    have h_inv : c⁻¹.val (star w) = (c.val (star w))⁻¹ := map_units_inv (evalAt (star w)) c
    rw [← h_inv, ← finAdele_star_apply, Submonoid.coe_mul, Prod.snd_mul, coe_divStar, ← map_inv,
      G.det_snd]
    rfl
  have h_inf : u.val.1 = 1 := by
    rw [Submonoid.coe_mul, Prod.fst_mul, coe_divStar, ← map_inv, det_fst]
    ext
    simp
  have h_int : u.val.2 ∈ Ô E := by
    refine mem_Ô.2 fun w ↦ ?_
    calc v (u.val.2 w)
        = v (γ.val.val.det w) * v (y.val.det w) * (v (y.val.det (star w)))⁻¹ := by
          rw [hu_apply, map_mul, map_mul, v_conjLoc, map_inv₀, hc_val, hc_val, mul_assoc]
      _ = v (y.val.det (star w)) * (v (y.val.det (star w)))⁻¹ := by rw [hy.v_det_mul_v_det]
      _ ≤ 1 := mul_inv_le_one_of_le₀ le_rfl zero_le
  have h_off (w : FinPlace E) (hw : w ∉ A.conjClosure) : u.val.2 w = 1 := by
    obtain ⟨hw_notMem, hw_star⟩ : w ∉ A ∧ star w ∉ A := not_or.1 hw
    have h_det : γ.val.val.det w = 1 := ((evalAt w).map_det γ.val.val).trans
      (show (γ.atPlace w).val.det = 1 by simp [mem_supportedOn.1 hγ w hw_notMem hw_star])
    have h_conj : star w ∉ A.conjClosure := not_or.2 ⟨hw_star, by simpa using hw_notMem⟩
    simp [hu_apply, h_det, hc_one w hw, hc_one _ h_conj]
  have h_char : b.val u = 1 := by
    refine hb.apply_eq_one h_inf h_int fun w ↦ ?_
    by_cases hw : w ∈ A.conjClosure
    · exact .inl (hψ w hw)
    · exact .inr (h_off w hw)
  -- So `b (det γ)⁻¹ = b (c / c̄)`, which is `χ(c) υ(c) ^ M`.
  have h_det : (b.val (detFin 1 γ))⁻¹ = b.baseChange.val (finIdeleIncl c) :=
    inv_eq_of_mul_eq_one_right ((map_mul b.val _ _).symm.trans h_char)
  have h_chi : chiFin c = υ.val (finIdeleIncl c) * (√(ideleAbs (finIdeleIncl c)) : ℂ)⁻¹ := rfl
  have h_space : ((b.spaceChar M).val (finIdeleIncl c) : ℂ) =
      b.baseChange.val (finIdeleIncl c) * ((υ.val (finIdeleIncl c) : ℂ) ^ M)⁻¹ := by
    simp [AutChar.spaceChar]
  calc vacuumCoeff M b γ = b.baseChange.val (finIdeleIncl c) * (chiFin c ^ M)⁻¹ := by
        rw [vacuumCoeff, h_mult, mul_inv, ← Circle.coe_inv, h_det]
    _ = (b.spaceChar M).val (finIdeleIncl c) * √(ideleAbs (finIdeleIncl c)) ^ M := by
        rw [h_chi, h_space, mul_pow, mul_inv, inv_pow, inv_inv, mul_assoc]

/-! ### The vacuum sum in rank one -/

open scoped Classical in
/-- The sign −1 if w precedes w̄ in a fixed well-ordering, else 1: so 1 if w = w̄, and one of
each sign on a split pair. The product over the places w above a place of norm q of the real
subfield F of the factors 1 − ε_w q_w^(−k) is 1 − q^(−2k) if this place is split or inert, an
inverse Euler factor of ζ_F(2k). -/
noncomputable def placeSign (w : FinPlace E) : ℂ := if WellOrderingRel w (star w) then -1 else 1

omit [WeilData E] in
lemma norm_placeSign_le (w : FinPlace E) : ‖placeSign w‖ ≤ 1 := by
  simp [placeSign, apply_ite]

omit [WeilData E] in
/-- At a place `w` that differs from its conjugate `w̄`, the signs `placeSign` of `w` and `w̄`
are opposite, so `(1 - ε_w̄ x) (1 - ε_w x) = 1 - x ^ 2`. -/
lemma placeSign_factor_mul (hw : w.IsSplit) (x : ℂ) :
    (1 - placeSign (star w) * x) * (1 - placeSign w * x) = 1 - x ^ 2 := by
  -- Exactly one of `w`, `star w` precedes the other, so the two coefficients are `1` and `-1`.
  have h_one : WellOrderingRel (star w) w ↔ ¬WellOrderingRel w (star w) :=
    ⟨asymm, fun h ↦ ((trichotomous_of _ w (star w)).resolve_left h).resolve_left (Ne.symm hw)⟩
  grind [placeSign, star_star]

/-- The value of the multiplier `glMultiplier` of the Weil representation at `singleGL w (ϖ_w ^ z)`,
the adelic point that is the power `z` of the uniformiser at `w` and `1` elsewhere: it is
`(υ(ϖ_w) √q_w) ^ (-z)` for `z ≤ 0` and `1` for `z ≥ 0`. -/
lemma glMultiplier_singleGL_uniformizer_zpow (z : ℤ) :
    glMultiplier (singleGL w (diagGL fun _ : Unit ↦ uniformizer w ^ z)) =
      (υ.atUniformizer w * √w.q) ^ (-z).toNat := by
  -- Apply `glMultiplier_eq_pow_of_local` with the denominator `y`: both `y` and
  -- `uniformizer w ^ z * y` are integral, and one of them is `1`.
  let g : GL Unit (LocField w) := diagGL fun _ ↦ uniformizer w ^ z
  let y : GL Unit (LocField w) := diagGL fun _ ↦ uniformizer w ^ (-z).toNat
  have h_pow (i : ℕ) : (uniformizer w).val ^ i ∈ LocInt w :=
    (LocInt w).pow_mem ((v_uniformizer w).trans_le (by decide)) i
  have h_sat : IsSaturating (LocInt w).matrix ((singleGL w g).map (evalAt w)) y := by
    -- The witnesses are `l = y⁻¹ - g` and `m = 1` in `y⁻¹ = l + m g`.
    refine ⟨?_, ?_, _, ?_, 1, ?_, eq_add_of_sub_eq rfl⟩
    all_goals cases z <;> simp [g, y, mem_subring_matrix_iff, sub_mem, h_pow]
  have h_ord : (-(v y.val.det).log).toNat = (-z).toNat := by cases z <;> simp [y]
  rw [glMultiplier_eq_pow_of_local (by simp +contextual [g]) h_sat, h_ord]

omit [WeilData E] in
/-- In rank one a point at `w` lies in the integral level `localIntGL Unit w` exactly when its
determinant has order zero. -/
lemma mem_localIntGL_unit_iff (g : GL Unit (LocField w)) :
    g ∈ localIntGL Unit w ↔ (v g.1.det).log = 0 := by
  have h_ne : v g.1.det ≠ 0 := by simp [-det_unique, GeneralLinearGroup.det_ne_zero]
  rw [← WithZero.exp_eq_one, WithZero.exp_log h_ne]
  exact mem_intGL_iff_det.trans (by aesop)

/-- The vacuum coefficient in rank one at a split place `w`. Here `vacuumCoeff M b g = (b(det g) *
finMultiplier g ^ M)⁻¹` is the factor by which `g` changes the matrix coefficient of a vacuum. Let
`ν` have weight `l` and tame part `ψ`, trivial at `w` and `w̄`. Let `γ = ofSplitPlace (ϖ_w ^ z)` be
the unitary point with component `ϖ_w ^ z` at `w`, its conjugate inverse at `w̄` and `1` elsewhere.
Write `υ` for the splitting character (`upsilonU1` on `U(1)`), and
`ν̃(ϖ_u) = ν.baseChange.atUniformizer u` for the value of the base change of `ν`. Then
`vacuumCoeff (2 k) (ν υ ^ k) γ` is `(ν̃(ϖ_u) / q_u ^ k) ^ |z|`, with `u = w̄` if `z ≥ 0` and `u = w`
otherwise, where `q_u` is the norm of `u`. -/
lemma vacuumCoeff_ofSplitPlace_uniformizer_zpow {l : InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (hν : ν.HasWeight l ψ) (hw : w.IsSplit)
    (hψ : ψ w = 1) (hψ_star : ψ (star w) = 1) (k : ℕ) (z : ℤ) :
    vacuumCoeff (2 * k) (ν * upsilonU1 ^ k)
        (ofSplitPlace hw (diagGL fun _ : Unit ↦ uniformizer w ^ z)) =
      (ν.baseChange.atUniformizer (star w) / (star w).q ^ k) ^ z.toNat *
        (ν.baseChange.atUniformizer w / w.q ^ k) ^ (-z).toNat := by
  set g : GL Unit (LocField w) := diagGL fun _ ↦ uniformizer w ^ z with hg
  let χ : HeckeChar E := (ν * upsilonU1 ^ k).baseChange
  -- The multiplier is the product of the factors at `w` and `w̄`.
  have h_mult : finMultiplier (ofSplitPlace hw g) =
      (υ.atUniformizer w * √w.q) ^ (-z).toNat * starRingEnd ℂ
        ((υ.atUniformizer w * √w.q) ^ z.toNat) := by
    have h_split : finMultiplier (ofSplitPlace hw g) = glMultiplier
      (singleGL w g * star (singleGL w g⁻¹)) :=
      rfl
    rw [h_split, glMultiplier_mul_of_map_evalAt_eq_one
        (by grind [evalAt_star_singleGL, evalAt_singleGL_of_ne]),
      glMultiplier_star]
    simp [hg, ← map_inv, Pi.inv_def, ← _root_.zpow_neg, glMultiplier_singleGL_uniformizer_zpow]
  -- The determinant is `x / x̄` for the idele `x` of `det g` at `w`, where `χ` is unramified.
  have h_idele : detFin 1 (ofSplitPlace hw g) = divStar (locFullIdele w g.det) := by
    simp [G.detFin_of_mem_supportedOn (by simp [hw]) (ofSplitPlace_mem_supportedOn hw g),
      ← coe_singleton, detOn_eq_prod]
  have h_det : ((ν * upsilonU1 ^ k).val (detFin 1 (ofSplitPlace hw g)) : ℂ) = χ.atUniformizer w ^
    z := by
    have h_unram : CharUnramifiedAt χ.finPart w :=
      (hν.mul_upsilonU1_pow k).charUnramifiedAt hψ hψ_star
    rw [h_idele]
    exact (h_unram.apply_locFullIdele g.det).trans (by simp [hg])
  have h_unif : χ.atUniformizer w = ν.baseChange.atUniformizer w * υ.atUniformizer w ^ (2 * k) := by
    simp [χ, HeckeChar.atUniformizer, finPart, pow_mul]
  have h_conj : starRingEnd ℂ (υ.atUniformizer w) = (υ.atUniformizer w)⁻¹ := by
    simp [HeckeChar.atUniformizer, finPart, ← Circle.coe_inv_eq_conj]
  rw [vacuumCoeff, h_det, h_mult, h_unif, hν.atUniformizer_star hψ hψ_star, q_star,
    w.coe_q_eq_sq_sqrt]
  have h_ne : υ.atUniformizer w ≠ 0 := Units.ne_zero _
  -- For either sign of `z` the powers of `υ.atUniformizer w` cancel.
  obtain ⟨i, rfl | rfl⟩ := z.eq_nat_or_neg
  all_goals
    simp [h_conj, mul_pow, div_pow]
    field

open scoped Classical in
/-- Let `ν` have weight `l` and tame part `ψ`, trivial at the place `w` and at its conjugate `w̄`,
and let `k > 1`.
There is a family `r` of finite points of `U(1)` supported at `w` and `w̄` such that (a) `r`
represents the cosets of the points integral at `w`, and (b) the sum over `r` of the vacuum
coefficients `vacuumCoeff (2 k) (ν υ ^ k)` is the product over `u ∈ {w, w̄}` of
`(1 - ε_u q_u ^ (-k)) / (1 - ν̃(ϖ_u)⁻¹ q_u ^ (-k))`, where `ν̃` is the base change `ν.baseChange`.
Here `ε = placeSign` is the sign that is `1` when `u = ū` (inert or ramified), and `-1` for one
place and `1` for the other of a split pair `u ≠ ū` (fixed by a well-ordering); `υ` is the splitting
character, `upsilonU1` its restriction to `U(1)`, and `localLevel Unit {w}` consists of the points
integral at `w`. -/
lemma exists_hasSum_vacuumCoeff_at_place {l : InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {k : ℕ} (hν : ν.HasWeight l ψ) (hψ : ψ w = 1)
    (hψ_star : ψ (star w) = 1) (hk : 1 < k) :
    ∃ (ι : Type) (r : ι → supportedOn Unit {w}),
      (∀ g : Gf E Unit, ∃! γ : ι, (r γ).val⁻¹ * g ∈ localLevel Unit {w}) ∧
      HasSum (fun γ : ι ↦ vacuumCoeff (2 * k) (ν * upsilonU1 ^ k) (r γ).val)
        (∏ u ∈ {w, star w},
          (1 - placeSign u / u.q ^ k) / (1 - (ν.baseChange.atUniformizer u)⁻¹ / u.q ^ k)) := by
  -- The coset of `g` is determined by the valuation of its component at `w`. If `star w = w`
  -- there is one coset; if not, the cosets are those of the powers of the uniformiser, and the sum
  -- over `ℤ` splits into two geometric series.
  by_cases hw : star w = w
  · refine ⟨Unit, 1, fun g ↦ ?_, ?_⟩
    · -- Unitarity makes the valuation equal to its negative.
      have h_log : (v (g.atPlace w).val.det).log = 0 := by
        simpa [self_eq_neg] using congrArg (fun A ↦ (v A.det).log) (g.atPlace_star hw)
      simpa [mem_localIntGL_unit_iff, localLevel] using h_log
    · -- Both sides are `1`: the coefficient at `g = 1`, and the factor, as `placeSign w` and
      -- `ν.baseChange.atUniformizer w` are both `1`.
      have h_value : ν.baseChange.atUniformizer w = 1 := by
        rw [HeckeChar.atUniformizer, hν.baseChange_finPart_locIdele_eq_one hw hψ, Units.val_one]
      simp [vacuumCoeff, finMultiplier_eq_one_of_mem, placeSign, irrefl, hw, h_value,
        hk.ne_zero, w.one_lt_q.ne', Prod.mk_one_one, sub_eq_zero]
  -- Split case: `r z` has the component `uniformizer w ^ z` at `w`.
  let r (z : ℤ) : supportedOn Unit {w} :=
    ⟨_, ofSplitPlace_mem_supportedOn hw (diagGL fun _ ↦ uniformizer w ^ z)⟩
  have h_coset (g : Gf E Unit) (z : ℤ) :
      (r z).val⁻¹ * g ∈ localLevel Unit {w} ↔ z = -(v (g.atPlace w).val.det).log := by
    simp [r, mem_localIntGL_unit_iff, localLevel, add_eq_zero_iff_eq_neg, -det_unique,
      GeneralLinearGroup.det_ne_zero]
  refine ⟨ℤ, r, fun g ↦ by simp only [h_coset, existsUnique_eq], ?_⟩
  -- The ratios of the two geometric series.
  let ξ (u : FinPlace E) : ℂ := ν.baseChange.atUniformizer u / u.q ^ k
  have norm_lt (u : FinPlace E) : ‖ξ u‖ < 1 := by simp [ξ, field, one_lt_pow₀, hk.ne_zero]
  have geometric (u : FinPlace E) : HasSum (fun i : ℕ ↦ ξ u ^ i) (1 - ξ u)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (norm_lt u)
  have at_star : ν.baseChange.atUniformizer (star w) = (ν.baseChange.atUniformizer w)⁻¹ :=
    hν.atUniformizer_star hψ hψ_star
  have h_coeff (z : ℤ) : vacuumCoeff (2 * k) (ν * upsilonU1 ^ k) (r z).val =
      ξ (star w) ^ z.toNat * ξ w ^ (-z).toNat :=
    vacuumCoeff_ofSplitPlace_uniformizer_zpow hν hw hψ hψ_star k z
  -- By `placeSign_factor_mul` the numerators multiply to `1 - x ^ 2` with `x = (w.q ^ k)⁻¹`,
  -- and `x ^ 2` is the product of the two ratios.
  have numerator : (1 - placeSign w / w.q ^ k) *
      (1 - placeSign (star w) / (star w).q ^ k) = 1 - ξ (star w) * ξ w := by
    have h_ne : ν.baseChange.atUniformizer w ≠ 0 := Units.ne_zero _
    rw [mul_comm, q_star, div_eq_mul_inv, div_eq_mul_inv, placeSign_factor_mul hw]
    simp [ξ, at_star, q_star, field]
  have denominator : (1 - (ν.baseChange.atUniformizer w)⁻¹ / w.q ^ k) *
      (1 - (ν.baseChange.atUniformizer (star w))⁻¹ / (star w).q ^ k) = (1 - ξ (star w)) *
        (1 - ξ w) := by
    simp [ξ, at_star, q_star]
  have ne_zero (u : FinPlace E) : 1 - ξ u ≠ 0 := (isUnit_one_sub_of_norm_lt_one (norm_lt u)).ne_zero
  have sum_eq : (1 - ξ (star w) * ξ w) / ((1 - ξ (star w)) * (1 - ξ w)) =
      (1 - ξ (star w))⁻¹ + (1 - ξ w)⁻¹ * ξ w := by
    field_simp [ne_zero]
    ring
  rw [prod_pair (Ne.symm hw), div_mul_div_comm, numerator, denominator, sum_eq, funext h_coeff]
  -- The terms with `z ≥ 0` and those with `z < 0` form one geometric series each.
  refine .of_nat_of_neg_add_one (by simpa using geometric (star w)) ?_
  have h_toNat (i : ℕ) : (-1 + -(i : ℤ)).toNat = 0 := by omega
  simpa [pow_succ, add_nonneg, h_toNat] using (geometric w).mul_right (ξ w)

variable {l : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}

open scoped Classical in
/-- The sum of the vacuum coefficients at one place of the real subfield. Let `ν` have weight `l`
and tame part `ψ`, trivial at `w` and `w̄`, and let `k > 1`. In rank one the sum `vacuumSum` at
`{w, w̄}` of the coefficients `vacuumCoeff (2 k) (ν υ ^ k)` is the product over `u ∈ {w, w̄}` of
`(1 - ε_u q_u ^ (-k)) / (1 - ν̃(ϖ_u)⁻¹ q_u ^ (-k))`. Here `υ` is the splitting character
(`upsilonU1` on `U(1)`), `ε` is `placeSign`, `ν̃` is the base change `ν.baseChange`, `ϖ_u` is
the uniformiser at `u` and `q_u` the norm of `u`. -/
lemma vacuumSum_pair {k : ℕ} (hν : ν.HasWeight l ψ) (hψ : ψ w = 1) (hψ_star : ψ (star w) = 1)
    (hk : 1 < k) :
    vacuumSum Unit (2 * k) (ν * upsilonU1 ^ k) {w, star w} =
      ∏ u ∈ {w, star w},
        (1 - placeSign u / u.q ^ k) / (1 - (ν.baseChange.atUniformizer u)⁻¹ / u.q ^ k) := by
  obtain ⟨ι, r, h_rep, h_sum⟩ := exists_hasSum_vacuumCoeff_at_place hν hψ hψ_star hk
  have hψ_pair : ∀ u ∈ ({w, star w} : Set (FinPlace E)).conjClosure, ψ u = 1 := by
    grind [star_star, star_inj]
  have h_unram : IsUnramifiedOn (ν * upsilonU1 ^ k) Unit {w, star w} :=
    (hν.mul_upsilonU1_pow k).isUnramifiedOn hψ_pair
  -- A point is integral at `w̄` if and only if it is integral at `w`.
  have h_level : localLevel Unit ({w, star w} : Set (FinPlace E)) = localLevel Unit {w} :=
    Subgroup.ext fun g ↦ by simp [mem_localLevel]
  rw [vacuumSum_eq_tsum h_unram (2 * k) (r := fun γ : ι ↦ (r γ).val)
    (fun γ ↦ supportedOn_mono (by simp) (r γ).property) (by rwa [h_level]), h_sum.tsum_eq]

omit [DecidableEq m] in
/-- The Euler product in rank one. Let `ν` have weight `l` and tame part `ψ`, trivial off the set
`S` of places, let `D = S ∪ S̄`, and let the second space have rank `card m = 2 k` with `k > 1`. The
sum `vacuumSum` of the coefficients `vacuumCoeff (2 k) (ν υ ^ k)` over the cosets at the places off
`D` is `L^D(k)` divided by the Euler product at `k` of the signs `placeSign` off `D`. Here `υ` is
the splitting character (`upsilonU1` on `U(1)`), and `L^D = ν⁻¹.L S` is the `L`-function of the base
change of `ν⁻¹` without the factors at `D`, equal to `ν.L S` (`New.AutChar.HasWeight.L_inv`). If `E`
is unramified over its real subfield `F` off `D`, the denominator is the value at `2 k` of the zeta
function of `F` without the places below `D`. -/
theorem vacuumSum_eq_L_div_eulerProd {k : ℕ} (hν : ν.HasWeight l ψ) {S : Set (FinPlace E)}
    (hψ : ∀ w : FinPlace E, w ∉ S → ψ w = 1) (h_rank : card m = 2 * k) (hk : 1 < k) :
    vacuumSum Unit (card m) (ν * upsilonU1 ^ k) S.conjClosureᶜ =
      ν⁻¹.L S k / eulerProd (S.conjClosureᶜ.indicator placeSign) k := by
  classical
  -- Both sides are products over the pairs `{w, w̄}` off `D`, and `vacuumSum_pair` compares the
  -- factors.
  let D : Set (FinPlace E) := S.conjClosure
  have hD_star (w : FinPlace E) : star w ∈ Dᶜ ↔ w ∈ Dᶜ := by simp [D, and_comm]
  have hψ_off (w : FinPlace E) (hw : w ∈ Dᶜ) : ψ w = 1 := hψ w fun h ↦ hw (.inl h)
  have hk_real : 1 < (k : ℝ) := by exact_mod_cast hk
  let a : FinPlace E → ℂ := heckeCoeff ν⁻¹.baseChange.finPart D
  let ε : FinPlace E → ℂ := Dᶜ.indicator placeSign
  have ha (w : FinPlace E) : ‖a w‖ ≤ 1 := hν.inv.isHeckeOfType.norm_heckeCoeff_le w
  have hε (w : FinPlace E) : ‖ε w‖ ≤ 1 :=
    (norm_indicator_le_norm_self _ w).trans (norm_placeSign_le w)
  have hζ_ne : eulerProd ε k ≠ 0 := by
    simp [eulerProd_eq_exp_neg_tsum_log_of_norm_le_one hε hk_real]
  let loc (w : FinPlace E) : ℂ :=
    (1 - a w * w.q ^ (-(k : ℝ) : ℂ))⁻¹ / (1 - ε w * w.q ^ (-(k : ℝ) : ℂ))⁻¹
  have h_prod : HasProd loc (ν⁻¹.L S k / eulerProd ε k) :=
    (hasProd_eulerProd ha hk_real).div₀ (hasProd_eulerProd hε hk_real) hζ_ne
  have h_loc_one (w : FinPlace E) (hw : w ∉ Dᶜ) : loc w = 1 := by
    simp [loc, a, ε, heckeCoeff, Set.indicator_of_notMem hw]
  have h_loc_eq (w : FinPlace E) (hw : w ∈ Dᶜ) : loc w =
      (1 - placeSign w / w.q ^ k) / (1 - (ν.baseChange.atUniformizer w)⁻¹ / w.q ^ k) := by
    simp [loc, a, ε, heckeCoeff, Set.indicator_of_mem hw, HeckeChar.atUniformizer, Complex.cpow_neg,
      div_eq_mul_inv, mul_comm]
  have h_unram : IsUnramifiedOn (ν * upsilonU1 ^ k) Unit Dᶜ :=
    (hν.mul_upsilonU1_pow k).isUnramifiedOn fun w hw ↦ hψ_off w (hw.elim id (hD_star w).1)
  refine vacuumSum_eq_of_hasProd (by simp [h_rank, hk]) hD_star h_unram h_prod h_loc_one
    fun w hw ↦ ?_
  have hw_star : star w ∈ Dᶜ := (hD_star w).2 hw
  rw [h_rank, vacuumSum_pair hν (hψ_off w hw) (hψ_off _ hw_star) hk]
  exact prod_congr rfl (by simp [h_loc_eq w hw, h_loc_eq _ hw_star])

end New

end

end GrhPort7
