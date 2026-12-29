module

public import Lib.General.Geometry.GaloisCovers
public import GrhPort.G213_6
public import Lib.Adelic.AutomorphicForms.HeckeEigenforms
public import Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Lib.General.LinearAlgebra.Eigenvalues
public import Lib.LocalGL.Iwahori.ParahoricStructure
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import Lib.Weil.Unramified.HeckeGL
public import Lib.Weil.Construction.CanonicalTheta
public import Lib.Weil.DualPair.WeilAction
public import Lib.GLn.SchurModule.SchurNorm
public import Lib.PadicHodge.Characters

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.LocalGL.Green.LabelCharacters
section GrhPort0

/-!
# Label characters Ξ_c: orthonormality, central idempotents and twisting by χ∘det

Let k be a finite field, and let T be an injective multiplicative character of an algebraically
closed extension K of k. A label of degree r (`New.IsLabel`) is a monic squarefree polynomial c of
degree r with c(0) ≠ 0. The character Ξ_c = `New.labelChar` T c is the product in `New.Hall`
(parabolic induction) of Green's functions τ_P = `New.greenTau` T P over the irreducible factors P
of c. The file shows that the Ξ_c are orthonormal irreducible characters of GL_r(k). It then studies
the elements e_c = `New.labelIdem` n c of ℂ[GL_n(k)] formed from Ξ_c (0 if c is not a label of
degree |n|), and computes the twist of Ξ_c by χ∘det.

## Main definitions and results

* `New.rankPart_labelChar`, `New.rankInner_labelChar`: Ξ_c lives in dimension r, and the Ξ_c are
  orthonormal.
* `New.IsLabel.isIrreducibleChar_labelChar`: Ξ_c is an irreducible character of GL_r(k).
  `New.lift_labelChar_self` says in the form `New.Lift` that Ξ_c is a genuine character, an
  ℕ-combination of characters. It does not record irreducibility.
* `New.labelIdem_orthogonal`: the e_c are orthogonal idempotents.
* `New.hyperplaneSum_mul_labelIdem`: let l be a nonzero vector. Then e_c kills the sum of χ(det h)⁻¹
  h over the invertible h = 1 + u lᵀ, when the element of kˣ naming χ (`New.charName`) is not a root
  of c.
* `New.tupleIdem`, `New.isCentralProj_tupleIdem`, `New.tupleIdem_orthogonal`: the tensor products
  ⊗_w e_{c_w} over a finite family of fields k_w are orthogonal central idempotents.
* `New.evalGL_labelChar_mul_det`: multiplying the character Ξ_c by `χ ∘ det` scales the roots of `c`
  by the unit x_χ of `k` that corresponds to `χ` under `T`.

Notions from other files:
* `New.charName`: For T injective, the group isomorphism χ ↦ x_χ from the multiplicative characters
  of k to k^×, inverse to a ↦ θ_a restricted to k, with θ_a taken for Q = |k|.
* `New.Hall.rankInner`: For complex functions F, H on similarity classes, the average over GL_n(k)
  of the conjugate of F times H.
* `New.IsIrreducibleChar`: `f` is an irreducible character, stated as three conditions: (a) `f` is a
  character, (b) `New.classInner f f = 1`, and (c) for every class function `h` and every `y`,
  `f 1 * New.classInner f (h (· * y)) = New.classInner f h * f y`.
* `New.IsFaithfulMulChar`: K is algebraically closed and the character T of Kˣ is injective.
* `New.thetaChar`: The character θ_x = T^a of K, where a is a chosen natural number with
  T(x) = exp(2πi/(Q−1))^a.

## Relation to the literature

Known; see `Lib.LocalGL.Green.TauFunctions` for sources.
-/

/-- For `v ≠ 0`, the map `u ↦ u vᵀ` from vectors to matrices is injective. -/
private lemma Matrix.vecMulVec_left_injective_of_ne_zero {m p R : Type*} [Field R] {v : p → R}
    (hv : v ≠ 0) : Function.Injective fun u : m → R ↦ Matrix.vecMulVec u v := by
  intro u u' h_eq
  obtain ⟨j, hj⟩ : ∃ j : p, v j ≠ 0 := Function.ne_iff.mp hv
  funext i
  simpa [Matrix.vecMulVec_apply, hj] using congrFun (congrFun h_eq i) j

/-- For a linear map `g` from a field `R` to itself, `g 1` (its determinant) is minus the
constant coefficient of its characteristic polynomial. -/
private lemma LinearMap.apply_one_eq_neg_charpoly_coeff_zero {R : Type*} [Field R]
    (g : Module.End R R) : g 1 = -(LinearMap.charpoly g).coeff 0 := by
  simp [← LinearMap.det_ring, LinearMap.det_eq_sign_charpoly_coeff]

namespace New

/-!
## Orthonormality and irreducibility of Green's characters

Most proofs go by induction on the irreducible factors of c. Orthonormality uses `New.Hall.skew`,
which is adjoint to multiplication by τ_P and is a derivation.
-/

section LabelCharacters

open Polynomial Hall

variable {k K n : Type*} {r : ℕ} [Field k] [Finite k] [Field K] [Algebra k K] (T : MulChar K ℂ)
  [IsFaithfulMulChar K T] [Fintype n] [DecidableEq n] {c P : k[X]}

/-- Let K be an algebraically closed field over the finite field k, with an injective multiplicative
character T : K → ℂ. For a multiplicative character χ of k, let a ∈ kˣ be its name under T, the
inverse of the isomorphism a ↦ θ_a restricted to k, with θ_a formed with Q = |k|. Then Green's class
function Ξ_{X − a} equals χ∘det on similarity classes of dimension 1 and is zero on all other
classes.

A case of Green's identification of his rank-one characters with the multiplicative characters of
`k`. -/
lemma labelChar_X_sub_C (χ : MulChar k ℂ) :
    labelChar T (X - C (charName T χ).val : k[X]) = (detChar χ).rankPart 1 := by
  -- The left side is minus the rank `1` part of `greenCuspidal k θ`, where `θ` extends `χ`.
  let θ : MulChar K ℂ := thetaChar T (Nat.card k) (algebraMap k K (charName T χ))
  have h_tau : labelChar T (X - C (charName T χ).val : k[X]) =
      (-1 : ℂ) • (greenCuspidal k θ).rankPart 1 := by
    rw [labelChar_eq_greenTau T (irreducible_X_sub_C _) (monic_X_sub_C _), greenTau,
      natDegree_X_sub_C, chosenRoot_X_sub_C, pow_one, pow_one]
  rw [h_tau]
  ext m g
  obtain hm | rfl : m ≠ 1 ∨ m = 1 := ne_or_eq m 1
  · simp [hm]
  -- In rank `1`, `greenCuspidal k θ = -brauerLift k θ`: both `greenCuspidal k θ` and
  -- `1 - constOne` vanish in rank `0`, so their product `greenCuspidal k θ + brauerLift k θ`
  -- vanishes in rank `1`.
  have h_rank_one : greenCuspidal k θ (simClassOf g) = -brauerLift k θ (simClassOf g) := by
    simpa [mul_sub, add_eq_zero_iff_eq_neg] using
      mul_apply_eq_zero_of_dim_lt (greenCuspidal_eq_zero_of_dim_lt_one θ)
        (one_sub_constOne_pow_apply_eq_zero 1) (simClassOf g) (by simp)
  -- The characteristic polynomial is linear, so `brauerLift` has a single term.
  have h_linear : g.charpoly = X + C (g.charpoly.coeff 0) :=
    g.charpoly_monic.eq_X_add_C (by simp [g.charpoly_natDegree])
  have h_roots : g.charpoly.aroots K = {algebraMap k K (-g.charpoly.coeff 0)} := by
    conv_lhs => rw [h_linear]
    simp [aroots]
  -- (`map_neg` and `map_mul` are left out so that `thetaChar_charName` applies to the argument)
  simp [h_rank_one, h_roots, detChar, θ, -map_neg, -map_mul, thetaChar_charName]

/-- A polynomial over the finite field `k` splits over `k` if each of its roots in the
algebraically closed field `K` is fixed by `x ↦ x ^ q`, where `q` is the order of `k`. -/
lemma splits_of_forall_root_pow_card_eq [IsAlgClosed K]
    (h_roots_fixed : ∀ x : K, aeval x c = 0 → x ^ Nat.card k = x) : c.Splits := by
  -- It suffices that each root `x` lies in `k`, that is, that its minimal polynomial is linear.
  refine .of_splits_map_of_injective (algebraMap k K).injective (IsAlgClosed.splits _)
    fun x hx_mem ↦ ?_
  obtain ⟨hc_ne, hx_root⟩ : c ≠ 0 ∧ aeval x c = 0 := mem_aroots.mp hx_mem
  have hx_fixed : x ^ Nat.card k ^ 1 = x := by rw [pow_one, h_roots_fixed x hx_root]
  have h_irred : Irreducible (minpoly k x) :=
    minpoly.irreducible (IsAlgebraic.isIntegral ⟨c, hc_ne, hx_root⟩)
  have h_deg_dvd : (minpoly k x).natDegree ∣ 1 :=
    (root_pow_card_pow_eq_self_iff h_irred (minpoly.aeval k x)).mp hx_fixed
  exact minpoly.natDegree_eq_one_iff.mp (Nat.dvd_one.mp h_deg_dvd)

/-- A label `c` of degree `r` that splits over `k` is the product of the `X - charName T (χ i)`
for some `r` multiplicative characters `χ i` of `k`. -/
lemma IsLabel.exists_eq_prod_charName_of_splits (hc : IsLabel r c) (h_splits : c.Splits) :
    ∃ χ : Fin r → MulChar k ℂ, c = ∏ i : Fin r, (X - C (charName T (χ i) : k)) := by
  -- Induct on the irreducible factors. Each factor `P` splits, so it is `X - a` with `a ≠ 0`,
  -- and every unit `a` is the name of a character.
  refine hc.induction_irreducible_mul K (fun _ ↦ ⟨1, by simp⟩)
    (fun P r' c _ hP_monic hP_irred hP_coeff _ ih h_mul_splits ↦ ?_) h_splits
  obtain ⟨hP_splits, hc_splits⟩ : (P.Splits ∨ c = 0) ∧ (c.Splits ∨ P = 0) :=
    splits_mul'.mp h_mul_splits
  obtain ⟨χ, rfl⟩ := ih (hc_splits.resolve_right hP_irred.ne_zero)
  have hP_deg : P.natDegree = 1 :=
    (hP_splits.resolve_right (monic_prod_X_sub_C _ _).ne_zero).natDegree_eq_one_of_irreducible
      hP_irred
  have hP_linear : P = X + C (P.coeff 0) := hP_monic.eq_X_add_C hP_deg
  rw [hP_deg, hP_linear]
  -- The name of the new character is `-P(0)`.
  refine ⟨Fin.append ![(charName T).symm (-Units.mk0 (P.coeff 0) hP_coeff)] χ, ?_⟩
  simp [Fin.prod_univ_add]

/-- `IsLabel.exists_eq_prod_charName_of_splits` with the splitting of `c` tested on its roots in
`K`: each is fixed by `x ↦ x ^ q`, where `q` is the order of `k`. -/
lemma IsLabel.exists_eq_prod_charName_of_root_pow_card_eq (hc : IsLabel r c)
    (h_roots_fixed : ∀ x : K, aeval x c = 0 → x ^ Nat.card k = x) :
    ∃ χ : Fin r → MulChar k ℂ, c = ∏ i : Fin r, (X - C (charName T (χ i) : k)) :=
  hc.exists_eq_prod_charName_of_splits T (splits_of_forall_root_pow_card_eq h_roots_fixed)

/-- For a label `c` of degree `r`, the character `New.labelChar T c` lives in dimension `r`: its
part of rank `r` is the whole of it. -/
lemma rankPart_labelChar (hc : IsLabel r c) : (labelChar T c).rankPart r = labelChar T c := by
  refine hc.induction_irreducible_mul K (Hall.ext (by simp))
    fun P r c _ξ hP_monic hP_irred _hP_coeff _hP_root ih ↦ Hall.ext fun m g ↦ ?_
  rw [map_mul, labelChar_eq_greenTau T hP_irred hP_monic, rankPart, ite_eq_left_iff,
    mul_simClassOf]
  intro h_dim_ne
  -- In a term of the product at `g`, the dimensions of the subspace `U` and of the quotient add up
  -- to that of `g`; so one differs from `P.natDegree` or the other from `r`, and a factor vanishes.
  refine (finsum_eq_zero_of_forall_eq_zero fun U ↦ ?_).symm
  have h_dim_add :
      (simClassOf U.endOnQuot).dim + (simClassOf U.endOnSub).dim = (simClassOf g).dim := by
    simpa only [dim_simClassOf] using U.val.finrank_quotient_add_finrank
  by_cases h_sub : (simClassOf U.endOnSub).dim = P.natDegree
  · rw [← ih, rankPart, ite_eq_right (by omega), mul_zero]
  · rw [greenTau_eq_zero_of_dim_ne _ h_sub, zero_mul]

/-- Let K be an algebraically closed field over the finite field k, with an injective multiplicative
character T : K → ℂ. A label of degree d is a monic squarefree polynomial of degree d with nonzero
constant term. Let c be a label of degree r, and P an irreducible label of degree d that does not
divide c. Then skewing Ξ_c by τ_P in dimension d gives zero: for every class a, the average over
b ∈ GL_d(k) of conj τ_P(b) times the block average of Ξ_c at (a, b) is 0, where the block average is
the mean, over the corner block x, of Ξ_c at the block triangular matrix with diagonal blocks a, b
and corner x. Here τ_P is Green's class function, (−1)^d times the dimension-d part of Green's
cuspidal function, and Ξ_c is the parabolic-induction product of the τ_Q over the irreducible
factors Q of c. -/
lemma skew_greenTau_labelChar_eq_zero (hc : IsLabel r c) {d : ℕ} (hP : Irreducible P)
    (hP_label : IsLabel d P) (h_not_dvd : ¬P ∣ c) :
    skew d (greenTau T P) (labelChar T c) = 0 := by
  -- Induct on the factors of `c`, using that `skew d (greenTau T P)` is a derivation.
  obtain ⟨hP_monic, -, rfl, hP_coeff⟩ := hP_label
  have h_deriv (F H : Hall k) : skew P.natDegree (greenTau T P) (F * H) =
      skew P.natDegree (greenTau T P) F * H + F * skew P.natDegree (greenTau T P) H :=
    skew_mul isCuspidal_greenTau hP.natDegree_pos.ne'
  refine hc.induction_irreducible_mul K (fun _ ↦ ?_)
    (fun Q _ c _ hQ_monic hQ_irred hQ_coeff _ ih h_not_dvd_mul ↦ ?_) h_not_dvd
  · -- A derivation kills `1`.
    simpa only [map_one, mul_one, one_mul, left_eq_add] using h_deriv 1 1
  · -- For a factor `Q ≠ P` it kills `greenTau T Q`, which is orthogonal to `greenTau T P`.
    have h_ne : P ≠ Q := fun h_eq ↦ h_not_dvd_mul (h_eq.dvd.mul_right c)
    have h_skew_Q : skew P.natDegree (greenTau T P) (greenTau T Q) = 0 := by
      rw [skew_of_isCuspidal isCuspidal_greenTau hP.natDegree_pos.ne',
        (rankInner_greenTau hP hP_coeff hP_monic).left Q hQ_irred hQ_monic hQ_coeff,
        ite_eq_right h_ne, zero_smul]
    rw [map_mul, labelChar_eq_greenTau T hQ_irred hQ_monic, h_deriv, h_skew_Q,
      ih fun h_dvd ↦ h_not_dvd_mul (h_dvd.mul_left Q), zero_mul, mul_zero, add_zero]

/-- Let T be faithful (`New.IsFaithfulMulChar`) and c a label of degree r with c(1) ≠ 0. Then
⟨Ξ_c, A * 1⟩ = ⟨Ξ_c, A⟩ on GL_r(k) for every class function A, where * is parabolic induction and 1
the constant function. -/
lemma rankInner_labelChar_mul_constOne (hc : IsLabel r c) (h_eval_one : c.eval 1 ≠ 0) (A : Hall k) :
    rankInner r (labelChar T c) (A * constOne) = rankInner r (labelChar T c) A := by
  refine hc.induction_irreducible_mul K (fun _ A ↦ by simp [rankInner])
    (fun P r c _ hP_monic hP_irred hP_coeff _ ih h_one A ↦ ?_) h_eval_one A
  obtain ⟨hP_one, hc_one⟩ : P.eval 1 ≠ 0 ∧ c.eval 1 ≠ 0 := by simpa using h_one
  -- Move the factor `greenTau T P` to the other side, where it acts as `skew`.
  rw [map_mul, labelChar_eq_greenTau T hP_irred hP_monic,
    rankInner_mul_eq_rankInner_skew greenTau_eq_zero_of_dim_ne,
    rankInner_mul_eq_rankInner_skew greenTau_eq_zero_of_dim_ne]
  -- `skew` is a derivation (`skew_mul`) that kills `constOne`, as `1` is not a root of `P`.
  have h_skew_mul_constOne : skew P.natDegree (greenTau T P) (A * constOne) =
      skew P.natDegree (greenTau T P) A * constOne := by
    rw [skew_mul isCuspidal_greenTau hP_irred.natDegree_pos.ne',
      (rankInner_greenTau hP_irred hP_coeff hP_monic).right hP_one, mul_zero, add_zero]
  rw [h_skew_mul_constOne, ih hc_one]

open scoped Classical in
/-- Orthonormality: let T : K → ℂ be an injective multiplicative character of an algebraically
closed field K over the finite field k, and let c, c' be labels of degree r, i.e. monic squarefree
polynomials over k of degree r with nonzero constant term. Ξ_c is the product, by parabolic
induction, of Green's class functions τ_P over the monic irreducible factors P of c. Then the
average over GL_r(k) of conj Ξ_c · Ξ_{c'} (`rankInner r`) is 1 if c = c' and 0 otherwise.

A case of Green's theorem that his characters of general linear groups over a finite field are
irreducible and distinct: the class functions Ξ_c attached to labels of one degree are orthonormal.

This corresponds to the Deligne–Lusztig orthogonality formula, restricted to GL_r and to the class
functions Ξ_c of labels of degree r, which are defined by Green's formula rather than by
Deligne–Lusztig induction. -/
lemma rankInner_labelChar (hc : IsLabel r c) (c' : k[X]) (hc' : IsLabel r c') :
    rankInner r (labelChar T c) (labelChar T c') = if c = c' then 1 else 0 := by
  -- Induct on the factors of `c`. A factor `greenTau T P` moves to the right as the derivation
  -- `skew`, which removes `P` from `c'` if `P ∣ c'` and gives `0` otherwise.
  refine hc.induction_irreducible_mul K (fun c' hc' ↦ ?_)
    (fun P r c _ hP_monic hP_irred hP_coeff _ ih c' hc' ↦ ?_) c' hc'
  · obtain ⟨hc'_monic, -, hc'_deg, -⟩ := hc'
    obtain rfl : c' = 1 := hc'_monic.natDegree_eq_zero.mp hc'_deg
    simp [rankInner]
  have hP_label : IsLabel P.natDegree P := ⟨hP_monic, hP_irred.squarefree, rfl, hP_coeff⟩
  rw [map_mul, labelChar_eq_greenTau T hP_irred hP_monic,
    rankInner_mul_eq_rankInner_skew greenTau_eq_zero_of_dim_ne]
  rcases em' (P ∣ c') with h_not_dvd | h_dvd
  · rw [skew_greenTau_labelChar_eq_zero T hc' hP_irred hP_label h_not_dvd,
      ite_eq_right fun h_eq ↦ h_not_dvd ⟨c, h_eq.symm⟩]
    simp [rankInner, finMean]
  · obtain ⟨c'', rfl⟩ := h_dvd
    obtain ⟨h_monic, h_squarefree, h_deg, h_coeff⟩ := hc'
    have hc''_monic : c''.Monic := hP_monic.of_mul_monic_left h_monic
    have hc''_label : IsLabel r c'' := by
      rw [hP_monic.natDegree_mul hc''_monic, add_right_inj] at h_deg
      rw [mul_coeff_zero] at h_coeff
      exact ⟨hc''_monic, h_squarefree.of_mul_right, h_deg, right_ne_zero_of_mul h_coeff⟩
    have h_not_dvd : ¬P ∣ c'' :=
      hP_irred.isRelPrime_iff_not_dvd.mp (squarefree_mul_iff.mp h_squarefree).left
    have h_norm : rankInner P.natDegree (greenTau T P) (greenTau T P) = 1 := by
      rw [(rankInner_greenTau hP_irred hP_coeff hP_monic).left P hP_irred hP_monic hP_coeff,
        ite_eq_left rfl]
    -- Of the two terms of `skew_mul`, the one that acts on `labelChar T c''` vanishes.
    have h_skew : skew P.natDegree (greenTau T P) (labelChar T (P * c'')) = labelChar T c'' := by
      rw [map_mul, labelChar_eq_greenTau T hP_irred hP_monic,
        skew_mul isCuspidal_greenTau hP_irred.natDegree_pos.ne',
        skew_greenTau_labelChar_eq_zero T hc''_label hP_irred hP_label h_not_dvd,
        skew_of_isCuspidal isCuspidal_greenTau hP_irred.natDegree_pos.ne', h_norm, one_smul,
        one_mul, mul_zero, add_zero]
    rw [h_skew, ih c'' hc''_label]
    simp only [mul_right_inj' hP_irred.ne_zero]

/-- This is a case of Green's theorem: let K be an algebraically closed field over the finite field
k, with an injective multiplicative character T : K → ℂ. Let c be a label of degree |n|, i.e. a
monic squarefree polynomial of degree |n| with nonzero constant term. Then Green's class function
Ξ_c, evaluated on GL_n(k), is an irreducible character in the sense of `IsIrreducibleChar`, which
also requires that class functions act by scalars. Ξ_c is the parabolic-induction product of τ_P
over the monic irreducible factors P of c. -/
lemma IsLabel.isIrreducibleChar_labelChar (hc : IsLabel (Fintype.card n) c) :
    IsIrreducibleChar ((labelChar T c).evalGL (n := n)) := by
  -- `labelChar T c` is a virtual character, as it has a lift over `ℤ` along `k/k`: the Brauer lift
  -- has one (`exists_lift_brauerLift`), and each `greenTau T P` and their products are built
  -- from it.
  obtain ⟨F, hF⟩ : ∃ F : Hall k, Lift ℤ (labelChar T c) F := by
    refine hc.induction_irreducible_mul K ⟨1, by simp⟩
      fun P _r c _ξ hP_monic hP_irred _hP_coeff _hP_root ⟨F, hF⟩ ↦ ?_
    obtain ⟨G, hG⟩ : ∃ G : Hall k, Lift ℤ (greenTau T P) G :=
      ⟨_, (exists_lift_brauerLift ..).choose_spec.rankPart_mulMoebius_mul_constOne⟩
    rw [map_mul, labelChar_eq_greenTau T hP_irred hP_monic]
    exact ⟨G * F, hG.mul hF⟩
  have h_virtual : (labelChar T c).evalGL ∈ virtualChars ℤ (GL n k) := hF.evalGL_mem_virtualChars
  have h_norm : classInner ((labelChar T c).evalGL (n := n)) (labelChar T c).evalGL = 1 := by
    simp [classInner_evalGL, rankInner_labelChar T hc c hc]
  have h_degree : 0 ≤ ((labelChar T c).evalGL (n := n) 1).re := (labelChar_degree_bounds K hc).1
  -- With the function itself as test function: norm `1`, a value at `1` with nonnegative real part
  -- and integer inner products with all characters make it irreducible.
  exact (isIrreducibleChar_and_mem_virtualChars_and_exists_mul ℤ isClassFunction_evalGL).left
    (labelChar T c).evalGL
    isClassFunction_evalGL (h_norm.trans_ne one_ne_zero) h_norm h_degree
    fun χ hχ _ _ ↦ hχ.exists_classInner_eq h_virtual

/-- Green's function with label `c` is a character of `GL n k` for every `n`. -/
lemma IsLabel.isChar_labelChar (hc : IsLabel r c) : IsChar ((labelChar T c).evalGL (n := n)) := by
  -- `labelChar T c` is an irreducible character in dimension `r` and vanishes in the others.
  obtain rfl | h_card_ne := eq_or_ne (Fintype.card n) r
  · exact (hc.isIrreducibleChar_labelChar (n := n) T).left
  · have h_zero : (labelChar T c).evalGL (n := n) = 0 := by
      rw [← rankPart_labelChar T hc]
      funext g
      simp [Hall.evalGL, h_card_ne]
    simpa [h_zero] using isChar_of_mem_virtualChars (zero_mem _)

/-- Green's function with label `c` lifts to itself over `ℕ` along the trivial extension `k/k`. This
is `IsLabel.isChar_labelChar` in terms of `Lift`: for each m, Ξ_c on GL_m(k) is an ℕ-combination of
characters. -/
lemma lift_labelChar_self (hc : IsLabel r c) : Lift ℕ (labelChar T c) (labelChar T c) := by
  intro m
  exact hasCommonLift_of_gal_trivial Subsingleton.eq_one
    (hc.isChar_labelChar (n := Fin m) T).mem_virtualChars fun g ↦ by simp

/-- If x_χ = `New.charName` T χ is not a root of the label c, then the skewing operator of the
character χ of GL_1(k) kills Ξ_c. -/
lemma skew_detChar_labelChar_eq_zero (hc : IsLabel r c) {χ : MulChar k ℂ}
    (h_not_root : c.eval (charName T χ : k) ≠ 0) :
    skew 1 ((detChar χ).rankPart 1) (labelChar T c) = 0 := by
  -- `(detChar χ).rankPart 1` is `greenTau T P` for the linear `P = X - charName T χ`.
  let a : k := charName T χ
  have h_irred : Irreducible (X - C a) := irreducible_X_sub_C a
  have h_label : IsLabel 1 (X - C a) :=
    ⟨monic_X_sub_C a, h_irred.squarefree, natDegree_X_sub_C a, by simp [a]⟩
  rw [← labelChar_X_sub_C T, labelChar_eq_greenTau T h_irred (monic_X_sub_C a)]
  exact skew_greenTau_labelChar_eq_zero T hc h_irred h_label (mt dvd_iff_isRoot.mp h_not_root)

end LabelCharacters

/-!
## Label idempotents and hyperplane sums

For a polynomial `c` over `k`, `New.labelIdem n c` is the element
`e_c = ∑ (Ξ_c(1) / |G|) · conj Ξ_c(g) · g` of `ℂ[G]`, `G = GL_n(k)`, where `Ξ_c` is Green's
character with label `c` (`New.labelChar`); it is `0` unless `c` is a label of degree `|n|`.
-/

section LabelIdempotents

open Matrix Finset Hall LinearMap Function Submodule MonoidAlgebra Representation

attribute [local instance low] Fintype.ofFinite

variable {n ι : Type _} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {k : Type _}
  [Field k] [Finite k]

/-- Each polynomial c over k gives an element e_c of ℂ[G], where G = GL_n(k). If c is a label of
degree |n| (monic, squarefree, nonzero constant term), e_c = ∑_g (Ξ_c(1)/|G|)·conj Ξ_c(g)·g, with
Green's class function Ξ_c formed with a fixed faithful character. If c is not such a label,
e_c = 0. The family (e_c), indexed by all polynomials c, consists of idempotents, and those of
distinct polynomials have product zero. -/
lemma labelIdem_orthogonal : OrthogonalIdempotents (labelIdem (k := k) n) := by
  classical
  refine OrthogonalIdempotents.iff_mul_eq.mpr fun c d ↦ ?_
  obtain h_not_labels | ⟨hc, hd⟩ := em' (IsLabel (Fintype.card n) c ∧ IsLabel (Fintype.card n) d)
  · -- If `c` or `d` is not a label of degree `|n|`, one factor is `0`.
    aesop (add simp labelIdem)
  ext x
  let Ξ (c : Polynomial k) : GL n k → ℂ := (labelChar (faithfulChar k) c).evalGL
  obtain ⟨hc_isChar, -, -⟩ := hc.isIrreducibleChar_labelChar (n := n) (faithfulChar k)
  -- The convolution identity of the irreducible character `Ξ d` (last clause of
  -- `IsIrreducibleChar`); the inner product of `Ξ d` and `Ξ c` on its right side is `1` or `0` by
  -- `rankInner_labelChar`.
  have h_conv : Ξ d 1 * ((∑ t, starRingEnd ℂ (Ξ d t) * Ξ c (t * x⁻¹)) / Fintype.card (GL n k)) =
      (if d = c then 1 else 0) * Ξ d x⁻¹ := by
    obtain ⟨-, -, h_conv⟩ := hd.isIrreducibleChar_labelChar (n := n) (faithfulChar k)
    simpa only [Ξ, classInner_evalGL, rankInner_labelChar _ hd c hc, finMean,
      finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] using h_conv (Ξ c) isClassFunction_evalGL
        x⁻¹
  -- The coefficient at `x` of the product is `Ξ c 1 / |GL n k|` times the left side of `h_conv`.
  suffices h_coeff : Ξ c 1 / Fintype.card (GL n k) * (Ξ d 1 / Fintype.card (GL n k)) *
      ∑ t, Ξ c (t * x⁻¹) * starRingEnd ℂ (Ξ d t) =
        if d = c then Ξ c 1 / Fintype.card (GL n k) * Ξ c x⁻¹ else 0 by
    simpa [hc, hd, apply_ite (coeff · x), eq_comm (a := c),
      ← hc_isChar.apply_inv, mul_mul_mul_comm _ _ (_ / _), ← mul_sum, labelIdem,
      coeff_mul_apply_right, Finsupp.sum_fintype] using h_coeff
  grind

/-- The coefficients of `e_c = New.labelIdem n c` form a class function on `GL_n(k)`: they are
constant on conjugacy classes. -/
lemma isClassFunction_labelIdem_coeff (c : Polynomial k) :
    IsClassFunction (labelIdem n c).coeff := by
  aesop (add simp [labelIdem, isClassFunction_evalGL])

/-- Let χ be a multiplicative character of k whose name x_χ ∈ kˣ (`New.charName`) is not a root of
the polynomial c, and let l be a nonzero vector. Here e_c = `labelIdem n c` is ∑ (Ξ_c(1)/|G|)·conj
Ξ_c(g)·g in ℂ[G], G = GL_n(k), with Ξ_c formed with `New.faithfulChar` k, a fixed injective
multiplicative character of an algebraically closed field over k (`New.IsFaithfulMulChar`), when c
is a label of degree
|n|, and is 0 otherwise. Then the sum of χ(det h)⁻¹ h over the invertible h = 1 + u lᵀ (the matrices
that fix the hyperplane l ⬝ᵥ x = 0 pointwise), multiplied on the right by e_c, is zero. -/
lemma hyperplaneSum_mul_labelIdem {c : Polynomial k} {χ : MulChar k ℂ}
    (hχ : ¬c.IsRoot (charName (faithfulChar k) χ)) {l : n → k} (hl : l ≠ 0) :
    hyperplaneSum χ l * labelIdem n c = 0 := by
  -- Let `N` be the group of invertible `1 + u lᵀ`. The character of `c` restricted to `N` is
  -- orthogonal to `χ ∘ det`: in a suitable basis `N` consists of the block triangular matrices with
  -- diagonal blocks a scalar and `1`, so the inner product is a value of the skew function, which
  -- vanishes by `skew_detChar_labelChar_eq_zero`.
  rw [IsClassFunction.commute (isClassFunction_labelIdem_coeff c)]
  obtain hc | hc := em' (IsLabel (Fintype.card n) c)
  · -- If `c` is not a label of degree `|n|`, then `e_c = 0`.
    simp [hc, labelIdem]
  let N : Submonoid (GL n k) :=
    { carrier := {g : GL n k | ∃ u : n → k, g.val = 1 + vecMulVec u l}
      mul_mem' := by
        simp_all [mul_add, mul_vecMulVec, add_assoc, ← add_vecMulVec, add_mulVec]
        tauto
      one_mem' := by simp }
  -- A finite submonoid of a group is a group: `N` inherits left cancellation from `GL n k`.
  let inst_cancel : LeftCancelMonoid N := {}
  let inst_group : Group N := LeftCancelMonoid.groupOfFinite
  -- Split `n → k` as `k` times a copy of the hyperplane `l ⬝ᵥ u = 0`.
  obtain ⟨L, hL⟩ := (ker (dotProductEquiv k n l)).exists_isCompl
  have h_range_dot : LinearMap.range (dotProductEquiv k n l) = ⊤ := by
    simpa [range_eq_top, surjective_iff_ne_zero]
  let e : (n → k) ≃ₗ[k] k × ((n → k) ⧸ L) :=
    (dotProductEquiv k n l).equivProdOfSurjectiveOfIsCompl L.mkQ h_range_dot L.range_mkQ
      (by simpa using hL)
  -- `1 + (E u).1` and `(E u).2` are the scalar block and the off-diagonal block of `1 + u lᵀ`.
  let E : (n → k) ≃ₗ[k] (k →ₗ[k] k) × (k →ₗ[k] (n → k) ⧸ L) :=
    e ≪≫ₗ .symm (prodEquiv k ≪≫ₗ ringLmapEquivSelf k k (k × ((n → k) ⧸ L)))
  have h_det (u : n → k) : (1 + vecMulVec u l).det = (1 + (E u).1).det := by
    simp [E, e, vecMulVec_eq Unit, det_one_add_mul_comm]
  have h_cls (u : n → k) : simClassOf (.id + (vecMulVec u l).toLin') =
      simClassOf (blockTriangularEnd 1 (1 + (E u).1) (E u).2) :=
    simClassOf_eq_of_equiv e (by simp [E, e, vecMulVec_mulVec, add_comm])
  -- `N` is parametrized by an invertible scalar block `g` and an arbitrary off-diagonal block `x`.
  let param (g : (Module.End k k)ˣ) (x : k →ₗ[k] (n → k) ⧸ L) : N :=
    ⟨.mk'' (1 + vecMulVec (E.symm (g.val - 1, x)) l)
      (by simpa [h_det] using g.isUnit.map LinearMap.det), _, rfl⟩
  have h_param : Bijective (uncurry param) := by
    refine ⟨?_, fun ⟨g, u, hu⟩ ↦ ⟨(g.det • 1, (E u).2), ?_⟩⟩
    · rintro ⟨g, x⟩ ⟨g', x'⟩ h_param_eq
      have h_vecMulVec_eq :
          vecMulVec (E.symm (g.val - 1, x)) l = vecMulVec (E.symm (g'.val - 1, x')) l := by
        simpa [param, Units.ext_iff] using h_param_eq
      simpa [Units.ext_iff] using E.symm.injective
        (vecMulVec_left_injective_of_ne_zero hl h_vecMulVec_eq)
    · simp_all [param, E, Units.smul_def, Units.ext_iff]
  -- `ρ` is the one-dimensional representation `χ⁻¹ ∘ det` of `N`.
  let ρ : Representation ℂ N ℂ :=
    .comp .smulOneHom { toFun g := χ⁻¹ g.val.det, map_one' := by simp, map_mul' := by simp }
  let Ξ : GL n k → ℂ := (labelChar (faithfulChar k) c).evalGL
  obtain ⟨h_isChar, -, -⟩ := hc.isIrreducibleChar_labelChar (n := n) (faithfulChar k)
  have h_orth : finMean (Ξ ∘ N.subtype * ρ.character) = 0 := by
    -- Through `param`, the mean over `N` becomes the mean over the scalar block `g` of `χ⁻¹(det g)`
    -- times the block average over `x`: a value of the skew function of `χ ∘ det`.
    have h_skew : skew (Module.finrank k k) ((detChar χ).rankPart (Module.finrank k k))
        (labelChar (faithfulChar k) c) = 0 := by
      simpa using skew_detChar_labelChar_eq_zero (faithfulChar k) hc hχ
    have h_skew_at : (finMean fun g : (Module.End k k)ˣ ↦
        starRingEnd ℂ ((detChar χ).rankPart (Module.finrank k k) (simClassOf g.val)) *
          finMean fun x : k →ₗ[k] (n → k) ⧸ L ↦
            labelChar (faithfulChar k) c (simClassOf (blockTriangularEnd 1 g.val x))) = 0 := by
      simpa only [skew, rankInner_eq_classInner_simClassOf, classInner, blockAverage_simClassOf,
        Hall.zero_apply] using congrFun h_skew (simClassOf (1 : Module.End k ((n → k) ⧸ L)))
    have h_term (g : (Module.End k k)ˣ) (x : k →ₗ[k] (n → k) ⧸ L) :
        (Ξ ∘ N.subtype * ρ.character) (param g x) =
          starRingEnd ℂ ((detChar χ).rankPart (Module.finrank k k) (simClassOf g.val)) *
            labelChar (faithfulChar k) c (simClassOf (blockTriangularEnd 1 g.val x)) := by
      simp [Ξ, ρ, param, mul_comm (labelChar _ c _), h_det, h_cls, ← χ.star_apply', Hall.evalGL,
        LinearMap.apply_one_eq_neg_charpoly_coeff_zero, character, detChar]
    rw [finMean_equiv (.ofBijective _ h_param) (fun p ↦ h_term p.1 p.2), finMean_prod]
    simpa only [finMean_const_mul] using h_skew_at
  -- Orthogonality kills every translate of the character, hence every coefficient of the product.
  ext x
  -- The coefficient at `x` is `Ξ 1 / |GL n k|` times this sum, which simp writes over the subtype
  -- of the `g` with `g = 1 + u lᵀ`: that is `N` with its definition unfolded.
  have h_sum_zero : ∑ g : {g : GL n k // ∃ u : n → k, (g : Matrix n n k) = 1 + vecMulVec u l},
      (labelChar (faithfulChar k) c).evalGL (g.val * x⁻¹) * χ⁻¹ g.val.val.det = 0 := by
    change ∑ g : N, Ξ (g.val * x⁻¹) * χ⁻¹ (g : GL n k).val.det = 0
    simpa [ρ, asAlgebraHom_eq_sum, LinearMap.ext_ring_iff] using
      h_isChar.asAlgebraHom_groupAlgElem_eq_zero N.subtype x⁻¹ h_orth
  simp [hc, sum_ite, ← sum_subtype_eq_sum_filter, ← h_isChar.apply_inv, mul_assoc, ← mul_sum,
    labelIdem, hyperplaneSum, coeff_mul_apply_right, Finsupp.sum_fintype, h_sum_zero]

variable {k : ι → Type _} [∀ w : ι, Field (k w)] [∀ w : ι, Finite (k w)]
  (c : ∀ w : ι, Polynomial (k w))

variable (n) in
/-- For a tuple (c_w) of polynomials over the fields k_w, the tensor product of the label
idempotents e_{c_w} in the group algebra of ∏ GL_n(k_w). -/
noncomputable def tupleIdem : MonoidAlgebra ℂ ((i : ι) → GL n (k i)) :=
  piTensorElem fun w ↦ labelIdem n (c w)

/-- Let `c = (c_w)` be a tuple of polynomials over the finite fields `k w`, and let `tupleIdem n c`
be the tensor product of the label idempotents `e_{c_w}`, an element of the complex group algebra of
`∏_w GL_n(k w)`. This element is a central idempotent (`New.IsCentralProj`): it is idempotent and
its coefficients form a class function on `∏_w GL_n(k w)`. -/
lemma isCentralProj_tupleIdem : IsCentralProj (tupleIdem n c) :=
  .piTensorElem fun w ↦ ⟨labelIdem_orthogonal.idem (c w), isClassFunction_labelIdem_coeff (c w)⟩

/-- For each tuple (c_w) of polynomials over the finite fields k_w, `tupleIdem` is the tensor
product ⊗_w e_{c_w} of the label idempotents of the group algebras of GL_n(k_w). It lies in the
group algebra of ∏_w GL_n(k_w). These elements are idempotents, and those of distinct tuples have
product zero. -/
lemma tupleIdem_orthogonal : OrthogonalIdempotents (tupleIdem (k := k) n) := by
  refine ⟨fun c ↦ (isCentralProj_tupleIdem c).left, fun c d hcd ↦ ?_⟩
  -- Distinct tuples differ at some `w`, where the label idempotents are orthogonal.
  obtain ⟨w, hw⟩ : ∃ w : ι, c w ≠ d w := ne_iff.mp hcd
  exact piTensorElem_mul_eq_zero w (labelIdem_orthogonal.ortho hw)

/-- Let `tupleIdem n c` be the tensor product of the label idempotents `e_{c_w}` for a tuple
`c = (c_w)` of polynomials over the finite fields `k w`, an element of the complex group algebra of
`∏_w GL_n(k w)`. For any finite set `s` of such tuples, the sum of `tupleIdem n c` over `c ∈ s` is a
central idempotent of this algebra (`New.IsCentralProj`): it is idempotent and its coefficients form
a class function. -/
lemma isCentralProj_sum_tupleIdem {s : Finset ((w : ι) → Polynomial (k w))} :
    IsCentralProj (∑ c ∈ s, tupleIdem (k := k) n c) :=
  -- A sum of class functions is a class function.
  ⟨tupleIdem_orthogonal.isIdempotentElem_sum, by simp [(isCentralProj_tupleIdem _).right]⟩

end LabelIdempotents

/-!
## Twisting by χ∘det and distinct conjugates of powers of a generator

* `New.scaleRootsEquiv`, `New.IsLabel.scaleRoots`: scaling the roots of a label by a unit `a` of `k`
  is multiplicative and preserves labels.
* `New.injOn_Iio_pow_card_pow_of_isPrimitiveRoot`: for `9 ∣ |k| - 1`, a power `ξ ^ l ^ a`, with `l`
  prime, of a primitive `(|k| ^ 3 ^ (e + 1) - 1)`-th root of unity has `3 ^ (e + 1)` distinct
  conjugates over `k`.
* `New.evalGL_labelChar_mul_det`: twisting `Ξ_c` by `χ ∘ det` scales the roots of `c` by the name of
  `χ`.
-/

section LabelTwist

open Polynomial Hall Matrix Finset Finite Nat Function

variable {k K n : Type*} {r : ℕ} [Field k] [Finite k] [Field K] [Fintype n]
  {T : MulChar K ℂ} [IsFaithfulMulChar K T] {c : k[X]} (a : kˣ)

/-- For nonzero a in k, the multiplicative bijection of k[X] to itself scaling the roots of a
polynomial by a, with inverse scaling by a⁻¹. -/
noncomputable def scaleRootsEquiv : k[X] ≃* k[X] where
  toFun P := P.scaleRoots a
  invFun P := P.scaleRoots a⁻¹
  left_inv P := by simp [← scaleRoots_mul]
  right_inv P := by simp [← scaleRoots_mul]
  map_mul' P Q := mul_scaleRoots_of_noZeroDivisors P Q a

omit [Finite k] in
/-- Scaling the roots of a label `c` of degree `r` (`New.IsLabel`: monic, squarefree, of degree `r`,
with nonzero constant term) by a unit `a` of `k` gives a label of degree `r`. -/
lemma IsLabel.scaleRoots (hc : IsLabel r c) : IsLabel r (c.scaleRoots a) := by
  obtain ⟨h_monic, h_sqfree, h_deg, h_coeff⟩ := hc
  refine ⟨(monic_scaleRoots_iff _).mpr h_monic, ?_, by simpa using h_deg, by simpa using h_coeff⟩
  -- `scaleRootsEquiv a` is a multiplicative isomorphism, so it preserves squarefreeness.
  refine (scaleRootsEquiv a).surjective.forall.mpr fun x hx ↦ (h_sqfree x ?_).map _
  rw [← map_dvd_iff (scaleRootsEquiv a), map_mul]
  exact hx

/-- Let `q = Nat.card k ≡ 1 mod 9` (`h_nine`), `r = 3 ^ (e + 1)`, `ξ` a primitive `(q ^ r - 1)`-th
root of unity in `K` and `l` a prime. Then `ξ ^ l ^ a` has `r` distinct conjugates: its `q ^ i`-th
powers, `0 ≤ i < r`, are distinct. -/
lemma injOn_Iio_pow_card_pow_of_isPrimitiveRoot {ξ : K} {e l : ℕ} (a : ℕ)
    (h_nine : 9 ∣ Nat.card k - 1)
    (hξ : IsPrimitiveRoot ξ (Nat.card k ^ 3 ^ (e + 1) - 1)) (hl : Nat.Prime l) :
    (Set.Iio (3 ^ (e + 1))).InjOn fun i : ℕ ↦ (ξ ^ l ^ a) ^ Nat.card k ^ i := by
  -- The period of `ξ ^ l ^ a` under `x ↦ x ^ Nat.card k` divides `3 ^ (e + 1)`; it is enough to see
  -- that it does not divide `3 ^ e`.
  have h_one_lt_card : 1 < Nat.card k := one_lt_card
  obtain ⟨s, hs_sub⟩ : 9 ∣ Nat.card k ^ 3 ^ e - 1 :=
    h_nine.trans (sub_one_dvd_pow_sub_one _ (3 ^ e))
  have hs : Nat.card k ^ 3 ^ e = 9 * s + 1 := by grind
  obtain ⟨hξ_ne, hξ_fixed⟩ : ξ ≠ 0 ∧ ξ ^ Nat.card k ^ 3 ^ (e + 1) = ξ := by
    simpa [pow_pred_eq_one_iff, succ_le_iff, h_one_lt_card] using hξ.pow_eq_one
  -- `(9 * s + 1) ^ 3 - 1 = 9 * s * b`, so `ξ ^ (9 * s)` has order `b`
  set b : ℕ := s * (81 * s + 27) + 3
  have h_order_eq : Nat.card k ^ 3 ^ (e + 1) - 1 = 9 * s * b := by
    rw [pow_succ, pow_mul, hs]
    lia
  have h_primitive : IsPrimitiveRoot (ξ ^ (9 * s)) b := hξ.pow (by simpa) h_order_eq
  -- `b` is no power of `l`: it is divisible by `3`, not by `9`, and `b ≠ 3` as `s ≠ 0`
  have h_not_dvd : ¬b ∣ l ^ a := by
    intro h_dvd_pow
    have h_three_dvd_b : 3 ∣ b := by lia
    obtain rfl : 3 = l := prime_eq_prime_of_dvd_pow prime_three hl (h_three_dvd_b.trans h_dvd_pow)
    obtain ⟨i, hi_le, hb_eq⟩ : ∃ i ≤ a, b = 3 ^ i := (dvd_prime_pow hl).mp h_dvd_pow
    -- `b ≥ 3`, `b = 3` would force `s = 0`, and `9` divides `3 ^ (i + 2)` but not `b`.
    rcases i with _ | _ | i <;> grind [one_lt_pow]
  have h_period : minimalPeriod (fun x : K ↦ x ^ Nat.card k) (ξ ^ l ^ a) = 3 ^ (e + 1) := by
    refine minimalPeriod_eq_prime_pow ?_ ?_
    · -- `ξ ^ l ^ a` is not fixed by `x ↦ x ^ Nat.card k ^ 3 ^ e`: that would make
      -- `(ξ ^ (9 * s)) ^ l ^ a = 1`, so `b ∣ l ^ a`.
      have h_pow_ne_one : ¬(ξ ^ (9 * s)) ^ l ^ a = 1 :=
        mt (h_primitive.dvd_of_pow_eq_one _) h_not_dvd
      simpa [IsPeriodicPt, IsFixedPt, hs, pow_right_comm ξ (l ^ a), pow_succ ξ, mul_pow, hξ_ne]
        using h_pow_ne_one
    · simp [IsPeriodicPt, IsFixedPt, pow_right_comm ξ (l ^ a), hξ_fixed]
  simpa [h_period] using
    iterate_injOn_Iio_minimalPeriod (f := fun x : K ↦ x ^ Nat.card k) (x := ξ ^ l ^ a)

/-- Let T be faithful, let c be a label of degree r (monic squarefree, with nonzero constant term)
and let χ be a multiplicative character of k. Then Ξ_c(g)·χ(det g) = Ξ_{c'}(g) for g in GL_n(k), for
any n, where c' = `c.scaleRoots x_χ` has roots x_χ times those of c. Here Ξ_c = `labelChar T c` is
the parabolic-induction product of the τ_P over the irreducible factors P of c, and
x_χ = `charName T χ` ∈ kˣ. A case of the compatibility of Green's characters with twisting by
χ∘det. -/
lemma evalGL_labelChar_mul_det [Algebra k K]
    [DecidableEq n] (hc : IsLabel r c) (χ : MulChar k ℂ) (g : GL n k) :
    (labelChar T c).evalGL g * χ g.val.det =
      (labelChar T (c.scaleRoots (charName T χ))).evalGL g := by
  -- `θ` extends `χ` to `K` (`thetaChar_charName`), so `χ (det g)` is the value `w` of `θ` at the
  -- product of the eigenvalues of `g` in `K`. It is multiplicative in stable subspace and quotient,
  -- so by induction on `c` it is enough to twist each factor `labelChar T P`.
  let a : kˣ := charName T χ
  let θ : MulChar K ℂ := thetaChar T (.card k) (algebraMap k K a)
  let w (x : SimClass k) : ℂ := θ (x.charpoly.aroots K).prod
  have h_det_eq : χ g.val.det = w (simClassOf g.val.toLin') := by
    rw [← thetaChar_charName T, RingHom.map_det, det_eq_prod_roots_charpoly,
      RingHom.mapMatrix_apply, charpoly_map, ← charpoly_toLin', ← charpoly_simClassOf]
  have h_w_mul {m : ℕ} {f : Module.End k (Fin m → k)} (W : StableSubspace f) :
      w (simClassOf f) = w (simClassOf W.endOnSub) * w (simClassOf W.endOnQuot) := by
    simp [w, ← charpoly_endOnSub_mul_endOnQuot _ W, aroots_mul,
      (LinearMap.charpoly_monic _).ne_zero]
  have h_scale_irred {P : k[X]} {y : K} (hP_monic : P.Monic) (hP_irred : Irreducible P)
      (hP_coeff : P.coeff 0 ≠ 0) (hy : P.aeval y = 0) :
      labelChar T (P.scaleRoots a) = fun x ↦ labelChar T P x * w x := by
    ext m f
    have hP_irred_scaled : Irreducible (P.scaleRoots a) := hP_irred.map (scaleRootsEquiv a)
    -- `greenTau` may be computed with any root: take `y` for `P` and `a * y` for the scaled `P`.
    rw [labelChar_eq_greenTau T hP_irred_scaled ((monic_scaleRoots_iff _).mpr hP_monic),
      labelChar_eq_greenTau T hP_irred hP_monic, greenTau_eq hP_irred hP_coeff hy,
      greenTau_eq hP_irred_scaled (by simpa) (scaleRoots_aeval_eq_zero hy)]
    suffices h_cusp : m = P.natDegree →
      greenCuspidal k (thetaChar T (.card k ^ P.natDegree) (algebraMap k K a * y)) (simClassOf f) =
        w (simClassOf f) * greenCuspidal k (thetaChar T (.card k ^ P.natDegree) y) (simClassOf f) by
      -- Both sides vanish unless `m = P.natDegree`, where `h_cusp` applies.
      by_cases hm : m = P.natDegree <;> simp_all [mul_comm (w (simClassOf f)), mul_assoc]
    -- By `greenCuspidal_simClassOf_eq_mul`, compare the two characters at `z` when the eigenvalues
    -- of `f` are the `z ^ q ^ i`, `i < deg P`, `q = |k|`. Then `w (simClassOf f)` is `θ` at the
    -- norm of `z`, which is the value at `z` of the character named by `a` for `q ^ deg P`
    -- (`thetaChar_eq_apply_norm_pow`).
    refine fun hm ↦ greenCuspidal_simClassOf_eq_mul _ _ fun z ↦ ?_
    by_cases hz : z = 0
    · -- At `z = 0` both sides vanish.
      simp_all [w, θ, ← range_val, MulChar.map_zero, mul_comm, prod_pow_eq_pow_sum]
    · simp_all [w, θ, thetaChar_mul, root_pow_card_pow_pred_eq_one hP_irred hP_coeff hy,
        ← range_val, thetaChar_eq_apply_norm_pow T one_lt_card _ _ rfl (pow_one _), mul_comm,
        prod_pow_eq_pow_sum, root_pow_card_pow_eq_self_iff (irreducible_X_sub_C a.val)]
  have h_scaleRoots_eq : labelChar T (c.scaleRoots a) = fun x ↦ labelChar T c x * w x := by
    refine hc.induction_irreducible_mul K ?_ fun P _ c y hP_monic hP_irred hP_coeff hy ih ↦
      Hall.ext fun _ f ↦ ?_
    · -- The constant `1`: both sides are read in dimension `0`.
      funext x
      simp_all [w, eq_simClassOf_zero_of_dim_eq_zero]
    simp only [mul_scaleRoots_of_noZeroDivisors, map_mul, ih, mul_simClassOf, finsum_mul]
    refine finsum_congr fun W ↦ ?_
    rw [h_scale_irred hP_monic hP_irred hP_coeff hy, h_w_mul W, mul_mul_mul_comm]
  simp [h_det_eq, h_scaleRoots_eq, a, Hall.evalGL]

end LabelTwist

end New

end GrhPort0

-- Lib.LocalGL.Shintani.LiftingGreenCharacters
section GrhPort1

/-!
# Shintani lifting of Green's characters along extensions of prime degree

For an extension `k'/k` of finite fields of prime degree, the file shows that Green's characters of
`GL_m` lift from `k` to `k'` by true characters. `New.Hall k` is the ring of complex functions on
similarity classes of square matrices over `k` of all sizes, with parabolic induction as product,
and μ is the inverse of the constant function 1 in it. For a label `c` (monic, squarefree,
`c(0) ≠ 0`), `New.labelChar T c` is the product Ξ_c of Green's functions `New.greenTau T P` over the
irreducible factors `P` of `c`. `thetaChar T q x` is a character of `K` attached to `x` and a field
size `q`; for `x` in `k`, `thetaChar T |k| x` at the norm from `k'` is `thetaChar T |k'| x`.
`New.Lift Z F F'` says that in each rank `m` one `Z`-combination of characters of
`GL_m(k') ⋊ Gal(k'/k)` restricts to `F'` on `GL_m(k')` and is `F` of the norm on the cosets of the
`σ` with fixed field `k` (`New.DescendsTo Φ F` for `F` over `k`; for `F'` over `k'`,
`DescendsTo Φ F'` means `Φ ∘ inl = F'.evalGL`).

## Main definitions and results

* `New.sum_evalGL_prod_eq_zero_iff`: the element `∑ conj (χ g) g` of a parabolically induced
  character `χ` kills a vector `v` if and only if the corresponding sum over the block upper
  triangular matrices kills all translates of `v`.
* `New.exists_isChar_descendsTo_labelChar`: let `P` be irreducible of degree `r = [L : k]`, a label
  (`IsLabel r P`), with a root `x`. Then one character of `GL_r(k') ⋊ Gal(k'/k)` descends both to
  the cuspidal function of `θ_x` times `μ` and to `(-1) ^ r Ξ_P μ` over `k'`. This is used to lift
  `Ξ_P` from `k` to `k'`.
* `New.lift_detChar`: the lift of `χ ∘ det`.
* `New.DescendsTo.card_mul_classInner`: the inner product of two lifts in terms of the inner
  products over `k'` and over `k`.
* `New.shintani_lift_labelChar`: the lift by true characters for any label (`New.IsLabel`: monic,
  squarefree, non-zero constant term).

Notions from other files:
* `New.Hall.evalGL`: for `F : Hall k` and `g : GL n k`, the value of `F` at the similarity class of
  the endomorphism of `n → k` given by `g`.
* `New.blockHom b a`: the homomorphism sending a block upper triangular invertible matrix (for the
  level function `b`) to its diagonal block of level `a`.
* `New.classInner f h`: the inner product of complex functions on a finite set, the average of
  `conj (f g) * h g`; `New.Hall.rankInner n F H` is the same over `GL_n(k)` for functions on
  classes, `F.mulMoebius` is `F` times `μ`, and `New.finMean f` is the average of `f` over a finite
  type.

## Relation to the literature

Known result: Shintani lifting of characters of GL_n(F_q) to an extension field, with the lift
identified for Green's characters. Here the degree is prime, and only Green's characters with
squarefree labels and characters of the determinant are treated. For these, one character of the
semidirect product with the Galois group is the lifted character on GL_n(k'), and on the cosets of
the σ with fixed field k it is the original character at the norm; no bijection of characters is
given. Source: T. Shintani, J. Math. Soc. Japan 28 (1976) 396-414; A. Silberger and E.-W. Zink, J.
Algebra 319 (2008) 4147-4176, Thm 5.1; for tensor induction, Gluck-Isaacs, Illinois J. Math. 27
(1983).

See also `Lib.LocalGL.Green.TauFunctions`.
-/

/-!
## Frobenius reciprocity for parabolically induced characters

A criterion for the element `∑ conj (χ g) g` of a parabolically induced character `χ` to kill a
vector, in terms of the sum over the block upper triangular matrices.
-/

namespace New

open MonoidAlgebra Representation Finset Fintype Matrix

attribute [local instance low] Fintype.ofFinite

variable {k n V ι : Type*} [Field k] [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V]

/-- Let each `F a` be a character in every size (`hF`: the lift from `k` to itself makes each
`(F a).evalGL` an `ℕ`-combination of characters), and let the operators `A g` act on `v` like a
representation of `GL n k` (`hA_mul`). Let `χ` be the induction product of the `F a`, each cut down
to the size of the block of level `a`. Then `∑ g, conj (χ g) • A g v = 0` if and only if, for all
`y`, the sum of `conj (∏ a, F a (p_a)) • A (p * y) v` over the block upper triangular `p` with
diagonal blocks `p_a` vanishes. -/
lemma sum_evalGL_prod_eq_zero_iff [Finite k]
    [LinearOrder ι] (b : n → ι) [Fintype ι] {F : ι → Hall k}
    (hF : ∀ a : ι, Lift ℕ (F a) (F a)) (A : GL n k → Module.End ℂ V) {v : V}
    (hA_mul : ∀ g x : GL n k, A g (A x v) = A (g * x) v) :
    ∑ᶠ g : GL n k,
        star ((∏ a : ι, (F a).rankPart (Fintype.card {i // b i = a})).evalGL g) • A g v = 0 ↔
      ∀ y : GL n k,
        ∑ᶠ p : parabolic b, star (∏ a : ι, (F a).evalGL (blockHom b a p)) • A (p * y) v = 0 := by
  -- Let `ρ` be the representation of `GL n k` on `ℂ[GL n k] / ker L`, `L g = A g v`. Each side says
  -- that a character is orthogonal to that of `ρ`, and Frobenius reciprocity matches the two.
  let L : MonoidAlgebra ℂ (GL n k) →ₗ[ℂ] V :=
    Finsupp.linearCombination ℂ (fun g ↦ A g v) ∘ₗ (coeffLinearEquiv ℂ).toLinearMap
  have h_ker (g : GL n k) : L.ker ≤ L.ker.comap (leftRegular ℂ (GL n k) g) := by
    have h_comm : A g ∘ₗ L = L ∘ₗ leftRegular ℂ (GL n k) g := by aesop
    grw [← LinearMap.ker_comp, ← h_comm, ← L.ker_le_ker_comp (A g)]
  let ρ : Representation ℂ (GL n k) (MonoidAlgebra ℂ (GL n k) ⧸ L.ker) :=
    (leftRegular ℂ (GL n k)).quotient L.ker h_ker
  set χ : GL n k → ℂ := (∏ a, (F a).rankPart (card {i // b i = a})).evalGL
  let κ : parabolic b → ℂ := ∏ a, (F a).evalGL ∘ blockHom b a
  -- `Lift ℕ` is closed under `rankPart` and products, and `Lift ℕ F F` makes `F.evalGL` an
  -- `ℕ`-combination of characters.
  have hχ : IsChar χ := isChar_of_mem_virtualChars (Lift.evalGL_mem_virtualChars
    (univ.prod_hom_rel .one fun a _ _ ↦ .mul (.rankPart_of_hasCommonLift (hF a _))))
  have hκ : IsChar κ := isChar_of_mem_virtualChars
    (prod_mem fun a _ ↦ comp_mem_virtualChars (hF a).evalGL_mem_virtualChars (blockHom b a))
  have h_frob : classInner χ ρ.character = classInner κ (character (ρ.domRestrict (parabolic b))) :=
    classInner_evalGL_prod b F (fun i ↦ mem_univ (b i)) _ ρ.char_conj
  -- `∑ conj (χ g) g` acts as zero in a representation iff `χ` is orthogonal to its character.
  have h_kill : ρ.asAlgebraHom (groupAlgElem (starRingEnd ℂ ∘ χ)) = 0 ↔
      asAlgebraHom (ρ.domRestrict (parabolic b)) (groupAlgElem (starRingEnd ℂ ∘ κ)) = 0 := by
    rw [hχ.asAlgebraHom_groupAlgElem_eq_zero_iff, hκ.asAlgebraHom_groupAlgElem_eq_zero_iff, h_frob]
  -- An element of the group algebra acts as zero in `ρ` iff it kills the class of every `y`.
  have h_iff : (∀ y, ∑ᶠ g, star (χ g) • A (g * y) v = 0) ↔
      ∀ y, ∑ᶠ p : parabolic b, star (∏ a, (F a).evalGL (blockHom b a p)) • A (p * y) v = 0 := by
    simpa [L, ρ, κ, Submodule.linearMap_qext_iff, MonoidAlgebra.lhom_ext'_iff, Subtype.ext_iff,
      LinearMap.ext_ring_iff, ← L.quotKerEquivRange.map_eq_zero_iff, asAlgebraHom_eq_sum,
      finsum_eq_sum_of_fintype]
      using h_kill
  refine Iff.trans ⟨fun h_one y ↦ ?_, fun h_all ↦ ?_⟩ h_iff
  · -- As `χ` is a class function, the case `y = 1` gives all `y`: apply `A y` and conjugate by
    -- `y`.
    have h_apply : A y (∑ᶠ g : GL n k, star (χ g) • A g v) = A y 0 := congrArg (A y) h_one
    rw [finsum_eq_sum_of_fintype, ← (MulAut.conj y).sum_comp]
    simpa [hA_mul, hχ.isClassFunction, finsum_eq_sum_of_fintype] using h_apply
  · -- the case `y = 1` of the right side is the left side
    simpa using h_all 1

@[simp]
lemma evalGL_detChar (χ : MulChar k ℂ) (g : GL n k) : (detChar χ).evalGL g = χ g.val.det := by
  simp [Hall.evalGL, detChar, det_eq_sign_charpoly_coeff]

end New

/-! ## A Galois-twisted character descending to Green's functions -/

section TorusLift

namespace New

open Polynomial Module Finset Hall ComplexConjugate LinearMap Algebra TensorProduct
  FiniteField Function Fin IntermediateField IsGalois Units minpoly Nat

attribute [local instance low] Fintype.ofFinite

variable {k L K : Type*} {r : ℕ}
  (k' : Type*) [Field k] [Field k'] [Algebra k k'] [Finite k] [Finite k'] [Field L]
  [Algebra k L] [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
  (T : MulChar K ℂ) [IsFaithfulMulChar K T] {P : k[X]} {x : K}

omit [IsScalarTower k k' K] in
/-- Let irreducible polynomials `S` over `k'` and `P` over `k` have a common root `z`. Then
`deg S ∣ n ↔ deg P ∣ [k' : k] * n`, as both sides say that `z ^ |k'| ^ n = z`. -/
lemma natDegree_dvd_iff_of_common_root (hP : Irreducible P) {S : k'[X]} (hS : Irreducible S)
    {z : K} (hzS : Polynomial.aeval z S = 0) (hzP : Polynomial.aeval z P = 0) (n : ℕ) :
    S.natDegree ∣ n ↔ P.natDegree ∣ finrank k k' * n := by
  rw [← root_pow_card_pow_eq_self_iff hS hzS, ← root_pow_card_pow_eq_self_iff hP hzP, Nat.pow_mul,
    ← natCard_eq_pow_finrank (K := k) (V := k')]

/-- Let `P` be irreducible over `k` with root `x`, and let the label `c` (monic, squarefree, nonzero
constant term) of degree `n` over `k'` divide `P`. For some `a j` (`j < b`): (a) each root of `c` is
`k'`-conjugate to some `x ^ |k| ^ a j` with `a j < deg P`; (b) `b * [k'(x) : k'] = n`; (c) for each
class function `B` over `k'`, `(-1) ^ n` times the `GL_n(k')`-mean of
`conj (labelChar T c) * mulMoebius B` equals the mean over units `u` of `k'(x) ^ b` of `B` at
multiplication by `u` times `∏ j, conj` of the `thetaChar` of `x ^ |k| ^ a j` at `u j`. Here
`labelChar` is the product of Green's `τ_Q` over the factors `Q` of `c`, and
`mulMoebius B = B · μ`. -/
lemma exists_rankInner_labelChar_eq_finMean (hP : Irreducible P) (hx : Polynomial.aeval x P = 0)
    (hx_int : IsIntegral k' x) [FiniteDimensional k' k'⟮x⟯] [Finite k'⟮x⟯] {n : ℕ} {c : k'[X]}
    (hc : IsLabel n c) (h_dvd : c ∣ P.map (algebraMap k k')) :
    ∃ b : ℕ, ∃ a : Fin b → ℕ,
      -- (a) the roots
      (∀ z : K, Polynomial.aeval z c = 0 → ∃ j : Fin b, ∃ v < finrank k' k'⟮x⟯,
        a j < P.natDegree ∧ z ^ Nat.card k' ^ v = x ^ Nat.card k ^ a j) ∧
      -- (b) the degree
      b * finrank k' k'⟮x⟯ = n ∧
      -- (c) the pairing
      ∀ B : Hall k',
        (-1) ^ n * rankInner n (labelChar T c) (mulMoebius B) =
          finMean fun u : Fin b → k'⟮x⟯ˣ ↦
            (∏ j : Fin b, conj (thetaChar T (Nat.card k'⟮x⟯) (x ^ Nat.card k ^ a j) (u j))) *
              B (simClassOf (LinearMap.mulLeft k' fun j : Fin b ↦ (u j).val)) := by
  -- Induction on the number of irreducible factors of `c`.
  revert h_dvd
  refine hc.induction_irreducible_mul K (fun _ ↦ ?_)
    fun S m c z hS_monic hS hS_zero hzS ih h_dvd ↦ ?_
  · simp [eq_simClassOf_zero_of_dim_eq_zero, finMean, univ_eq_empty, rankInner,
    finsum_eq_sum_of_fintype,
      mulMoebius, finrank_pi_fintype]
  -- The new factor `S` has a root `x ^ |k| ^ e`, and its degree is `[k'(x) : k']`.
  have hzP : Polynomial.aeval z P = 0 := by simpa [hzS] using map_dvd (aeval z) h_dvd
  have h_dvd_iff (d : ℕ) : S.natDegree ∣ d ↔ finrank k' k'⟮x⟯ ∣ d := by
    rw [adjoin.finrank hx_int, natDegree_dvd_iff_of_common_root k' hP hS hzS hzP,
      natDegree_dvd_iff_of_common_root k' hP (irreducible hx_int) (minpoly.aeval k' x) hx]
  have degree_eq : S.natDegree = finrank k' k'⟮x⟯ := Nat.dvd_right_iff_eq.mp h_dvd_iff
  obtain ⟨e, he, rfl⟩ : ∃ e < P.natDegree, x ^ Nat.card k ^ e = z :=
    exists_pow_card_pow_eq_of_root hP hx hzP
  -- the statement for `c`, by induction
  obtain ⟨b, a, roots, rfl, h_avg⟩ := ih (dvd_of_mul_left_dvd h_dvd)
  refine ⟨b + 1, cons e a, ?_, by grind, fun B ↦ ?_⟩
  · -- A root of `S * c` is a root of `S`, and then conjugate to `x ^ |k| ^ e`, or a root of `c`.
    suffices h_roots : ∀ z : K, Polynomial.aeval z S = 0 ∨ Polynomial.aeval z c = 0 →
        (∃ v < finrank k' k'⟮x⟯, e < P.natDegree ∧ z ^ Nat.card k' ^ v = x ^ Nat.card k ^ e) ∨
          ∃ i : Fin b, ∃ v < finrank k' k'⟮x⟯,
            a i < P.natDegree ∧ z ^ Nat.card k' ^ v = x ^ Nat.card k ^ a i by
      simpa [exists_fin_succ] using h_roots
    grind [exists_pow_card_pow_eq_of_root]
  -- Removing the factor `greenTau T S` replaces `B` by `B'`: up to sign, `B' o` is the mean over
  -- `z` in `k'(x)ˣ` of `conj (θ z)` times `B` at the direct sum of `o` and multiplication by `z`.
  let θ : MulChar K ℂ := thetaChar T (.card k'⟮x⟯) (x ^ .card k ^ e)
  let B' : Hall k' := fun o ↦ (-1) ^ finrank k' k'⟮x⟯ * finMean fun z : k'⟮x⟯ˣ ↦
    conj (θ (k'⟮x⟯.val z.val)) *
      B (simClassOf ((simClassOf (mulLeft k' z.val)).out.2.prodMap o.out.2))
  have h_skew : skew (finrank k' k'⟮x⟯) (greenTau T S) (mulMoebius B) = mulMoebius B' := by
    -- `greenTau T S` is Green's function of `θ` up to sign, and
    -- `rankInner_greenCuspidal_mulMoebius` computes its pairing.
    funext o
    simp only [mulMoebius, B']
    rw [← rankInner_greenCuspidal_mulMoebius θ k'⟮x⟯.val fun o' ↦
      B (simClassOf (o'.out.2.prodMap o.out.2))]
    simp [θ, mul_comm (finMean _), greenTau_eq hS hS_zero hzS, degree_eq, skew, rankInner,
      ← card_eq_pow_finrank, mulMoebius, ← finMean_const_mul]
    ac_rfl
  -- Multiplication by `cons z u` is the direct sum of the multiplications by `z` and by `u`.
  have block (z : k'⟮x⟯ˣ) (u : Fin b → k'⟮x⟯ˣ) :
      simClassOf ((simClassOf (mulLeft k' z.val)).out.2.prodMap
          (simClassOf (mulLeft k' fun j : Fin b ↦ (u j).val)).out.2) =
        simClassOf (mulLeft k' fun j : Fin (b + 1) ↦
          ((Fin.cons z u : Fin (b + 1) → k'⟮x⟯ˣ) j).val) := by
    obtain ⟨f, hf⟩ := exists_equiv_simClassOf_out (mulLeft k' z.val)
    obtain ⟨g, hg⟩ := exists_equiv_simClassOf_out (mulLeft k' fun j ↦ (u j).val)
    refine simClassOf_eq_of_equiv (f.prodCongr g ≪≫ₗ consLinearEquiv k' fun _ ↦ k'⟮x⟯) fun v ↦ ?_
    simp [hf, hg, funext_iff, forall_fin_succ]
  -- Split off the factor `greenTau T S` with its sign, and apply the case of `c` to `B'`.
  trans (-1 : ℂ) ^ finrank k' k'⟮x⟯ * finMean fun u : Fin b → k'⟮x⟯ˣ ↦
      (∏ j : Fin b, conj (thetaChar T (Nat.card k'⟮x⟯) (x ^ Nat.card k ^ a j) (u j))) *
        B' (simClassOf (LinearMap.mulLeft k' fun j : Fin b ↦ (u j).val))
  · rw [pow_add, map_mul, labelChar_eq_greenTau T hS hS_monic,
      rankInner_mul_eq_rankInner_skew greenTau_eq_zero_of_dim_ne, degree_eq, h_skew, mul_assoc,
      h_avg]
  -- Both sides are double sums, over `z` and over the other coordinates `u`; compare the terms.
  rw [finMean_equiv (consEquiv _) fun _ ↦ rfl]
  simp only [finMean_prod]
  simp [finMean, prod_univ_succ, mul_sum, sum_div, sum_comm (α := _ˣ), B', finsum_eq_sum_of_fintype]
  congr! 2 with z _ u
  rw [block z u]
  -- The sign in `B'` cancels the one split off by `pow_add`.
  simp [θ, field, ← pow_mul]

/-- Let `x` be a root of the irreducible `P` over `k`, and let `a j < deg P` (`j < g`) be exponents
such that every root of `P` over `k'` is conjugate over `k'` to some `x ^ |k| ^ a j`. If
`g * [k'(x) : k'] = deg P` and `[k' : k] * [k'(x) : k'] = deg P * s`, then the map
`(j, i) ↦ F ^ (a j + deg P * i)`, for `F` the Frobenius of `k'` over `k`, is a bijection from
`Fin g × Fin s` onto `Gal(k'/k)`. -/
private lemma bijective_frobeniusAlgEquivOfAlgebraic_pow_of_roots (hP : Irreducible P)
    (hx : Polynomial.aeval x P = 0) [FiniteDimensional k' k'⟮x⟯] {g s : ℕ} {a : Fin g → ℕ}
    (roots : ∀ z : K, Polynomial.aeval z (P.map (algebraMap k k')) = 0 →
      ∃ j : Fin g, ∃ v < finrank k' k'⟮x⟯,
        a j < P.natDegree ∧ z ^ Nat.card k' ^ v = x ^ Nat.card k ^ a j)
    (hg : g * finrank k' k'⟮x⟯ = P.natDegree)
    (hs : finrank k k' * finrank k' k'⟮x⟯ = P.natDegree * s) :
    Bijective fun i : Fin g × Fin s ↦
      frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2) := by
  -- Every element `F ^ u` of `Gal(k'/k)` is hit; both sides have `g * s = [k' : k]` elements.
  set F : k' ≃ₐ[k] k' := frobeniusAlgEquivOfAlgebraic k k'
  have h_surj : Surjective fun i : Fin g × Fin s ↦ F ^ (a i.1 + P.natDegree * i.2) := by
    refine (bijective_frobeniusAlgEquivOfAlgebraic_pow k k').2.forall.mpr fun u ↦ ?_
    -- The root `x ^ |k| ^ u` of `P` is conjugate over `k'` to some `x ^ |k| ^ a j`.
    have h_root : Polynomial.aeval (x ^ Nat.card k ^ (u : ℕ)) (P.map (algebraMap k k')) = 0 := by
      simpa [hx, coe_frobeniusAlgHom] using P.aeval_algHom_apply (frobeniusAlgHom k K ^ (u : ℕ)) x
    obtain ⟨j, v, hv, a_lt, h_conj⟩ : ∃ j : Fin g, ∃ v < finrank k' k'⟮x⟯, a j < P.natDegree ∧
        (x ^ Nat.card k ^ (u : ℕ)) ^ Nat.card k' ^ v = x ^ Nat.card k ^ a j :=
      roots _ h_root
    have h_mod : (u + finrank k k' * v) % P.natDegree = a j := by
      rw [natCard_eq_pow_finrank (K := k) (V := k'), ← pow_mul, ← pow_mul, ← pow_add,
        root_pow_card_pow_eq_iff_modEq hP hx] at h_conj
      exact mod_eq_of_modEq h_conj a_lt
    have h_bound : u + finrank k k' * v < P.natDegree * s := by nlinarith [u.isLt]
    have h_exp : a j + P.natDegree * ((u + finrank k k' * v) / P.natDegree) =
        u + finrank k k' * v := by rw [← h_mod, mod_add_div]
    refine ⟨(j, ⟨_, Nat.div_lt_of_lt_mul h_bound⟩), ?_⟩
    ext
    simp [h_exp, F, pow_add, pow_mul, coe_frobeniusAlgEquivOfAlgebraic,
      ← card_eq_pow_finrank, pow_card_pow]
  refine h_surj.bijective_of_nat_card_le ?_
  rw [IsGalois.card_aut_eq_finrank, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  nlinarith [hP.natDegree_pos]

/-- Let `χ m : k' ⊗ L → k'(x)` be `k'`-algebra maps such that `χ 0` after the power
`F ^ (a j + deg P * i)` of the Frobenius `F` of `k'` over `k` is `χ (a j)` followed by the same
power of the Frobenius of `k'(x)` (`χ_frob`), and let these powers run once through `Gal(k'/k)`
(`frob_bij`). Then for a unit `t` of `k' ⊗ L`, `conj θ_x` at `χ 0` of the norm `∏ τ, τ t` is the
product over `j` of `conj θ_(x ^ |k| ^ a j)` at `χ (a j) t`. -/
private lemma conj_thetaChar_prod_eq_prod_conj_thetaChar (hP : Irreducible P)
    (hP_coeff : P.coeff 0 ≠ 0) (hx : Polynomial.aeval x P = 0) [FiniteDimensional k' k'⟮x⟯]
    [Finite k'⟮x⟯] {g s : ℕ} {a : Fin g → ℕ}
    (hs : finrank k k' * finrank k' k'⟮x⟯ = P.natDegree * s)
    (χ : ℕ → k' ⊗[k] L →ₐ[k'] k'⟮x⟯)
    (frob_bij : Bijective fun i : Fin g × Fin s ↦
      frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2))
    (χ_frob : ∀ (i : Fin g × Fin s) (t : k' ⊗[k] L),
      χ 0 (map (frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2)).toAlgHom
          (.id k L) t) =
        (frobeniusAlgEquivOfAlgebraic k k'⟮x⟯ ^ (a i.1 + P.natDegree * i.2)) (χ (a i.1) t))
    (t : (k' ⊗[k] L)ˣ) :
    conj (thetaChar T (.card k ^ P.natDegree) x
        (k'⟮x⟯.val.comp (χ 0) (∏ τ : Gal(k'/k), map τ.toAlgHom (.id k L) (t : k' ⊗[k] L)))) =
      ∏ j : Fin g, conj (thetaChar T (.card k'⟮x⟯) (x ^ .card k ^ a j) (χ (a j) t)) := by
  -- Group the norm by `j`. Each group is the `|k| ^ a j`-th power of the norm of `χ (a j) t` from
  -- `k'(x)` to its subfield with `|k| ^ deg P` elements, to which `thetaChar_eq_apply_norm_pow`
  -- applies.
  obtain ⟨x_pow, two_le⟩ := root_pow_card_pow_pred_eq_one hP hP_coeff hx
  have card_eq : Nat.card k'⟮x⟯ = (Nat.card k ^ P.natDegree) ^ s := by
    rw [← pow_mul, ← hs, finrank_mul_finrank, ← natCard_eq_pow_finrank]
  simp_rw [← frob_bij.prod_comp, map_prod, AlgHom.comp_apply, χ_frob, Fintype.prod_prod_type]
  congr! 1 with j
  -- the value `χ (a j) t`, seen in `K`, in the form of `thetaChar_eq_apply_norm_pow`
  have h_coe : ((χ (a j) (t : k' ⊗[k] L) : k'⟮x⟯) : K) =
      algebraMap k'⟮x⟯ K (t.map (χ (a j) : k' ⊗[k] L →* k'⟮x⟯)).val := rfl
  rw [h_coe, thetaChar_eq_apply_norm_pow T two_le x_pow Finite.one_lt_card card_eq rfl
    (algebraMap_pow_card_pred_eq_one _)]
  simp [prod_range, prod_pow, pow_add, pow_mul, coe_frobeniusAlgEquivOfAlgebraic,
    ← prod_pow_eq_pow_sum]

/-- Let `P` over `k` be irreducible and a label of degree `r` (`IsLabel r P`: monic, squarefree,
nonzero constant term), with a root `x` in `K`, and let `[L : k] = r`. There is a character `Φ` of
the semidirect product `GL_r(k') ⋊ Gal(k'/k)` that descends (`DescendsTo`) to `μ` times the
cuspidal function `greenCuspidal k θ_x`, where `θ_x = thetaChar T (|k| ^ r) x`. The same `Φ`
descends to `(-1) ^ r Ξ_P μ`, with `Ξ_P = labelChar T P` formed over `k'`. -/
lemma exists_isChar_descendsTo_labelChar [Finite L] (hP : Irreducible P) (hP_label : IsLabel r P)
    (hx : Polynomial.aeval x P = 0) (hL_rank : finrank k L = r) :
    ∃ Φ : GalSemidirect k k' (Fin r) → ℂ,
      -- (a) a character
      IsChar Φ ∧
      -- (b) that lifts the function over `k` induced from the torus `Lˣ`
      DescendsTo Φ (greenCuspidal k (thetaChar T (Nat.card k ^ r) x)).mulMoebius ∧
      -- (c) and on `GL r k'` is, up to sign, the function with label `P` times `μ`
      DescendsTo Φ ((-1 : ℂ) ^ r • (labelChar T (P.map (algebraMap k k'))).mulMoebius) := by
  -- `exists_rankInner_labelChar_eq_finMean` gives a mean over the units of `k'(x) ^ g`. We identify
  -- `k' ⊗ L` with `k'(x) ^ g`, check that `thetaChar` of the norm `∏ τ, τ t` is the product of the
  -- characters, and conclude by `exists_torus_induced_descendsTo`.
  obtain ⟨hP_monic, -, rfl, hP_coeff⟩ :
    P.Monic ∧ Squarefree P ∧ P.natDegree = r ∧ P.coeff 0 ≠ 0 := id hP_label
  have hx_int : IsIntegral k' x := .tower_top ⟨P, hP_monic, hx⟩
  have := adjoin.finiteDimensional hx_int
  have : Finite k'⟮x⟯ := finite_of_finite k'
  have : Finite (k' ⊗[k] L) := finite_of_finite k'
  obtain ⟨g, a, roots, hg, h_avg⟩ := exists_rankInner_labelChar_eq_finMean k' T hP hx hx_int
    (hP_label.map k') dvd_rfl
  -- `s = [k'(x) : L]`, for an embedding `ψ` of `L` in `k'(x)`.
  obtain ⟨s, hs⟩ : P.natDegree ∣ finrank k k' * finrank k' k'⟮x⟯ := by
    rw [adjoin.finrank hx_int,
      ← natDegree_dvd_iff_of_common_root k' hP (irreducible hx_int) (minpoly.aeval k' x) hx]
  obtain ⟨ψ⟩ : Nonempty (L →ₐ[k] k'⟮x⟯) :=
    nonempty_algHom_of_finrank_dvd ⟨s, by rw [hL_rank, ← hs, finrank_mul_finrank]⟩
  let F : k' ≃ₐ[k] k' := frobeniusAlgEquivOfAlgebraic k k'
  let F_x : k'⟮x⟯ ≃ₐ[k] k'⟮x⟯ := frobeniusAlgEquivOfAlgebraic k k'⟮x⟯
  let n (i : Fin g × Fin s) : ℕ := a i.1 + P.natDegree * i.2
  -- On `L`, `χ m` is `ψ` followed by the inverse of `z ↦ z ^ |k| ^ m`.
  let χ (m : ℕ) : k' ⊗[k] L →ₐ[k'] k'⟮x⟯ := AlgHom.liftEquiv k k' L _ (.comp ↑(F_x ^ m)⁻¹ ψ)
  -- On `L` the map `z ↦ z ^ |k| ^ deg P` is the identity, so `n i` and `a i.1` act alike there.
  have χ_frob (i : Fin g × Fin s) (t : k' ⊗[k] L) :
      χ 0 (Algebra.TensorProduct.map (F ^ n i).toAlgHom (.id k L) t) =
        (F_x ^ n i) (χ (a i.1) t) := by
    induction t with
    | add t u ht hu => simp [ht, hu]
    | tmul c l =>
      simp [χ, n, F, F_x, Algebra.smul_def, mul_pow, ← map_pow, ← hL_rank,
        coe_frobeniusAlgEquivOfAlgebraic, pow_add, pow_mul, ← card_eq_pow_finrank, pow_card_pow,
        AlgEquiv.eq_symm_apply]
  -- Every element of `Gal(k'/k)` is `F ^ n i` for exactly one `i`.
  have frob_bij : Bijective (F ^ n ·) :=
    bijective_frobeniusAlgEquivOfAlgebraic_pow_of_roots k' hP hx roots hg hs
  -- The coordinates of `t` in the trace-dual basis are traces, which the `χ (a j) t` determine.
  let e := equivFinsuppOfBasisLeft (N := L) (finBasis k k').traceDual
  have coord (t : k' ⊗[k] L) (i : Fin (finrank k k')) :
      ψ (e t i) = ∑ τ : Gal(k'/k), χ 0 (map τ.toAlgHom (.id k L) (t * finBasis k k' i ⊗ₜ 1)) := by
    induction t with
    | add t u ht hu => simp [ht, hu, e, add_mul, sum_add_distrib]
    | tmul c l => simp [e, χ, ← sum_smul, -map_mul, ← trace_eq_sum_automorphisms]
  let π : k' ⊗[k] L →ₐ[k'] (Fin g → k'⟮x⟯) := AlgHom.pi fun j ↦ χ (a j)
  have π_inj : Injective π.toLinearMap := by
    refine fun t u htu ↦ e.injective (Finsupp.ext fun i ↦ ψ.injective ?_)
    simp_all [π, ← frob_bij.sum_comp, funext_iff]
  let E : k' ⊗[k] L ≃ₗ[k'] (Fin g → k'⟮x⟯) :=
    linearEquivOfInjective _ π_inj (by simp [*, finrank_pi_fintype])
  obtain ⟨Ψ, hΨ_char, hΨ_down, hΨ_up⟩ :=
    exists_torus_induced_descendsTo k k' (thetaChar T (.card k ^ P.natDegree) x) hL_rank
      (k'⟮x⟯.val.comp (χ 0))
  -- `E` respects multiplication, so it keeps the similarity classes of the multiplications.
  have h_cls (t : (k' ⊗[k] L)ˣ) :
      simClassOf (mulLeft k' (t : k' ⊗[k] L)) = simClassOf (mulLeft k' (π t)) :=
    simClassOf_eq_of_equiv E (map_mul π _)
  refine ⟨Ψ, hΨ_char, hΨ_down, hΨ_up _ fun B ↦ ?_⟩
  calc
    _ = (-1) ^ P.natDegree *
        rankInner P.natDegree (labelChar T (P.map (algebraMap k k'))) (mulMoebius B) := by
      simp [rankInner, mulMoebius, ← finMean_const_mul]
      ac_rfl
    _ = finMean fun u : Fin g → k'⟮x⟯ˣ ↦
          (∏ j : Fin g, conj (thetaChar T (Nat.card k'⟮x⟯) (x ^ Nat.card k ^ a j) (u j))) *
            B (simClassOf (mulLeft k' fun j : Fin g ↦ (u j).val)) := h_avg B
    _ = finMean fun t : (k' ⊗[k] L)ˣ ↦
          conj (thetaChar T (.card k ^ P.natDegree) x
            (k'⟮x⟯.val.comp (χ 0) (∏ τ : Gal(k'/k), map τ.toAlgHom (.id k L) (t : k' ⊗[k] L)))) *
          B (simClassOf (mulLeft k' (t : k' ⊗[k] L))) := by
      -- Change variables by `E`: the weights agree by `conj_thetaChar_prod_eq_prod_conj_thetaChar`.
      refine finMean_equiv ((mapEquiv ⟨E.toEquiv, map_mul π⟩).trans .piUnits) fun t ↦ ?_
      simp only [h_cls t,
        conj_thetaChar_prod_eq_prod_conj_thetaChar k' T hP hP_coeff hx hs χ frob_bij χ_frob t]
      rfl

end New

end TorusLift

namespace New

open Module Polynomial Finset Matrix Hall FiniteField Finite SemidirectProduct Subgroup Function
  Subalgebra IsScalarTower

variable {k k' n K : Type*} {r : ℕ} [Field k] [Field k'] [Algebra k k'] [Finite k] [Finite k']
  [Fintype n] [DecidableEq n] [Field K] [Algebra k K] [Algebra k' K] (hp : (finrank k k').Prime)
  (T : MulChar K ℂ) [IsFaithfulMulChar K T] {c : k[X]}

/-- Let `k'` be an algebra over itself (through some automorphism) whose Galois group is trivial
(`h_gal`), and let the structure map raise the roots of every polynomial to the power `a`
(`h_roots`). Then for every `η : K → ℂ` the Brauer lift of `y ↦ η (y ^ a)` lifts to the Brauer
lift of `η`: over `ℂ` every class function is a combination of characters. -/
private lemma lift_brauerLift_pow_of_forall_eq_one [Algebra k' k']
    (h_gal : ∀ τ : Gal(k'/k'), τ = 1) {a : ℕ}
    (h_roots : ∀ P : k'[X], (P.map (algebraMap k' k')).aroots K =
      (P.aroots K).map fun y : K ↦ y ^ a)
    (η : K → ℂ) : Lift ℂ (brauerLift k' fun y : K ↦ η (y ^ a)) (brauerLift k' η) := by
  intro m
  have h_span : (brauerLift k' η).evalGL ∈ virtualChars ℂ (GL (Fin m) k') := by
    -- part (b) of `isIrreducibleChar_and_mem_virtualChars_and_exists_mul`: every inner product with
    -- a character is a complex number
    obtain ⟨-, h_crit, -⟩ := isIrreducibleChar_and_mem_virtualChars_and_exists_mul ℂ
      (isClassFunction_evalGL (F := brauerLift k' η) (n := Fin m))
    exact h_crit fun χ _ ↦ ⟨_, rfl⟩
  refine hasCommonLift_of_gal_trivial h_gal h_span fun g ↦ ?_
  simp [Hall.evalGL, charpoly_map, h_roots]

/-- In the situation of `lift_brauerLift_pow_of_forall_eq_one`, let the structure map of `k'` over
itself also keep irreducible polynomials irreducible (`h_irr`). Then for every label `c` over `k'`
the function `labelChar T` of the image of `c` lifts to `labelChar T c`, by induction on the
irreducible factors of `c`. -/
private lemma lift_labelChar_map_of_forall_eq_one [Algebra k' k']
    (h_gal : ∀ τ : Gal(k'/k'), τ = 1) {a : ℕ} [NeZero a]
    (h_roots : ∀ P : k'[X], (P.map (algebraMap k' k')).aroots K =
      (P.aroots K).map fun y : K ↦ y ^ a)
    (h_irr : ∀ P : k'[X], Irreducible P → Irreducible (P.map (algebraMap k' k')))
    {c : k'[X]} (hc : IsLabel r c) :
    Lift ℂ (labelChar T (c.map (algebraMap k' k'))) (labelChar T c) := by
  refine hc.induction_irreducible_mul (p := fun _ c ↦
      Lift ℂ (labelChar T (c.map (algebraMap k' k'))) (labelChar T c)) K (by simp)
    fun P _ c x hP_monic hP hP_coeff hx h_lift_c ↦ ?_
  -- An irreducible factor: as `x` is a root of `P`, `x ^ a` is a root of the image of `P`.
  have hPσ : Irreducible (P.map (algebraMap k' k')) := h_irr P hP
  have hx_pow : aeval (x ^ a) (P.map (algebraMap k' k')) = 0 := by
    refine (mem_aroots.mp (?_ : x ^ a ∈ (P.map (algebraMap k' k')).aroots K)).right
    rw [h_roots]
    exact Multiset.mem_map_of_mem _ (mem_aroots.mpr ⟨hP.ne_zero, hx⟩)
  -- Write both sides through `greenCuspidal`: passing from `θ_x` to `θ_(x ^ a)` composes with
  -- the `a`-th power map (`rankPart_greenCuspidal_pow`), so the lift of Brauer lifts applies.
  have h_lift_P : Lift ℂ (labelChar T (P.map (algebraMap k' k'))) (labelChar T P) := by
    rw [labelChar_eq_greenTau T hP hP_monic, labelChar_eq_greenTau T hPσ (hP_monic.map _),
      greenTau_eq hP hP_coeff hx, greenTau_eq hPσ (by simpa using hP_coeff) hx_pow, natDegree_map,
      rankPart_greenCuspidal_pow hP hP_coeff hx]
    exact (lift_brauerLift_pow_of_forall_eq_one T h_gal h_roots _).rankPart_mulMoebius_mul_constOne
  simpa using h_lift_P.mul h_lift_c

/-- Let `k'` be an algebra over itself with surjective structure map `s` (`h_surj`), and let `F`
lift to `F'` over it. Then `F'` at `s(g)` is `F` at `g`: a common lift `Φ` is `F'` on `GL n k'`
and descends to `F` on the coset of `1`, whose fixed field is `k'`. -/
private lemma evalGL_map_eq_of_lift [Algebra k' k'] {F F' : Hall k'} (h_lift : Lift ℂ F F')
    (h_surj : Function.Surjective (algebraMap k' k')) (g : GL n k') :
    F'.evalGL (g.map (algebraMap k' k')) = F.evalGL g := by
  obtain ⟨Φ, -, hΦ_twist, hΦ⟩ := h_lift.hasCommonLift n
  have h_fixed : HasFixedField k' (1 : Gal(k'/k')) :=
    Set.ext fun y ↦ iff_of_true (h_surj y) rfl
  calc F'.evalGL (g.map (algebraMap k' k'))
    _ = Φ (inl (g.map (algebraMap k' k'))) := by rw [← DescendsTo.iff_comp_inl_eq_evalGL.mp hΦ]
    _ = F.evalGL g := hΦ_twist 1 h_fixed (inl (g.map (algebraMap k' k'))) g rfl (by simp)

/-- Galois equivariance of Green's functions. Let `T` be a faithful character (`K` algebraically
closed, `T : K → ℂ` injective), and let `Ξ_c = labelChar T c`, the parabolic-induction product of
the `τ_P` over the irreducible factors `P` of `c`. Then for `σ ∈ Gal(k'/k)`, every label `c` of
degree `r` over `k'` (monic, squarefree, of degree `r`, with nonzero constant term) and every
`g ∈ GL_n(k')`, we have Ξ_c(σ(g)) = Ξ_{σ(c)}(g). -/
lemma evalGL_labelChar_map (σ : Gal(k'/k)) {c : k'[X]} (hc : IsLabel r c) (g : GL n k') :
    (labelChar T c).evalGL (g.map σ) = (labelChar T (c.map σ)).evalGL g := by
  -- View `k'` as an extension of itself through `σ`; its Galois group is trivial. For this
  -- extension `labelChar T (c.map σ)` lifts to `labelChar T c`, by induction on the irreducible
  -- factors of `c`. Evaluating the common combination of characters at `g.map σ` gives the claim.
  let twist : Algebra k' k' := σ.toRingEquiv.toRingHom.toAlgebra
  have h_gal (τ : Gal(k'/k')) : τ = 1 := by
    ext y
    obtain ⟨z, rfl⟩ := σ.surjective y
    exact τ.commutes z
  -- `σ` is the power map `y ↦ y ^ a`, so it raises the roots of a polynomial to the power `a`.
  obtain ⟨i, hσ_pow⟩ : ∃ i : ℕ, ∀ y : k', σ y = y ^ Nat.card k ^ i :=
    exists_forall_apply_eq_pow k _ k' σ
  set a : ℕ := Nat.card k ^ i
  have h_roots (P : k'[X]) :
      (P.map (algebraMap k' k')).aroots K = (P.aroots K).map fun y ↦ y ^ a :=
    aroots_map_frobenius_pow _ hσ_pow P
  -- `σ` keeps irreducible polynomials irreducible; the lemmas above give the lift.
  have h_irr (P : k'[X]) (hP : Irreducible P) : Irreducible (P.map (algebraMap k' k')) :=
    hP.map (mapEquiv σ.toRingEquiv)
  have h_lift : Lift ℂ (labelChar T (c.map (algebraMap k' k'))) (labelChar T c) :=
    lift_labelChar_map_of_forall_eq_one T h_gal h_roots h_irr hc
  -- Evaluate the common lift at `g.map σ`; the structure map of the twisted algebra is `σ`.
  have h_alg : algebraMap k' k' = (σ : k' →+* k') := RingHom.ext fun _ ↦ rfl
  simpa [h_alg] using evalGL_map_eq_of_lift h_lift σ.surjective g

/-- Let `T` be an injective character of the algebraically closed field `K`, and let `χ`, `χ'` be
multiplicative characters of `k` and `k'` whose names correspond, that is, the name of `χ'` is the
image of the name of `χ`. Here `charName T χ` is the unit `x_χ ∈ kˣ` with `χ = θ_{x_χ}` on `k`, and
`θ` is built from `T` with `Q = |k|`. Then `χ ∘ det` lifts to `χ' ∘ det` by characters: for every
`m`, some character `Φ` of `GL_m(k') ⋊ Gal(k'/k)` descends (`DescendsTo`) both to `χ ∘ det` over `k`
and to `χ' ∘ det` over `k'`. -/
lemma lift_detChar [IsScalarTower k k' K] {χ : MulChar k ℂ} {χ' : MulChar k' ℂ}
    (h_name : (charName T χ' : k') = algebraMap k k' (charName T χ)) :
    Lift ℕ (detChar χ) (detChar χ') := by
  -- With `x = x_χ`, the lift is `(g, σ) ↦ ∏ τ, θ_x (det (τ g))`: `θ_x` of the norm of `det g`.
  intro m
  let ν : Matrix (Fin m) (Fin m) k' →* ℂ :=
    (thetaChar T (Nat.card k) (algebraMap k K (charName T χ))).comp
      (.comp (algebraMap k' K) detMonoidHom)
  obtain ⟨ϑ, hϑ_char, hϑ, hϑ_lifts⟩ := exists_norm_char_semidirect (galActionGL k k' (Fin m)) ν
  refine ⟨ϑ, hϑ_char.mem_virtualChars, fun σ hσ ↦ ?_,
    DescendsTo.iff_comp_inl_eq_evalGL.mpr (funext fun g ↦ ?_)⟩
  · -- over `σ` with fixed field `k`, `ϑ` descends to `θ_x ∘ det`, which is `χ ∘ det` on `GL m k`
    simp +contextual [DescendsOnCoset, hϑ_lifts σ hσ _, ν, RingHom.map_det, ← thetaChar_charName T,
      algebraMap_apply k k' K]
  · -- on `GL m k'`: `θ_x` for `#k` at the norm of `z` is `θ_x` for `#k'` at `z`
    set x : K := algebraMap k K (charName T χ)
    set z : K := algebraMap k' K g.val.det
    have h_det (τ : Gal(k'/k)) : (galActionGL k k' (Fin m) τ g).val.det = τ g.val.det :=
      (τ.map_det _).symm
    calc ϑ (inl g)
      _ = thetaChar T (Nat.card k) x (algebraMap k' K (∏ τ : Gal(k'/k), τ g.val.det)) := by
        simp [hϑ, ν, h_det, x]
      _ = thetaChar T (Nat.card k) x (z ^ ∑ i ∈ range (finrank k k'), Nat.card k ^ i) := by
        rw [← Algebra.norm_eq_prod_automorphisms, algebraMap_norm_eq_pow_sum, map_pow]
      _ = thetaChar T (Nat.card k') x z := by
        simpa using (thetaChar_eq_apply_norm_pow T one_lt_card
          (algebraMap_pow_card_pred_eq_one (charName T χ)) one_lt_card natCard_eq_pow_finrank
          (pow_one _) (algebraMap_pow_card_pred_eq_one g.det)).symm
      _ = (detChar χ').evalGL g := by
        simp [← thetaChar_charName T χ', h_name, ← IsScalarTower.algebraMap_apply, x, z]

/-- Let `P` be a label of degree `m` over `k` with `P(1) ≠ 0`, and suppose that `Ξ_P` is `(-1) ^ m`
times the rank-`m` part of `greenCuspidal k θ`. Then the inner product in rank `m` of
`greenCuspidal k θ` times `μ` with the Brauer lift of `θ` is `1`. -/
private lemma rankInner_greenCuspidal_mulMoebius_brauerLift {P : k[X]} {m : ℕ} (hL : IsLabel m P)
    (h_not_root_one : ¬P.IsRoot 1) {θ : K → ℂ}
    (h_labelChar_eq : labelChar T P = (-1 : ℂ) ^ m • rankPart m (greenCuspidal k θ)) :
    rankInner m (greenCuspidal k θ).mulMoebius (brauerLift k θ) = 1 := by
  -- Move `μ` and the sign across, pass from the Brauer lift times `μ` to `greenCuspidal` by
  -- multiplying with `constOne`, and use that `Ξ_P` has norm `1`.
  calc rankInner m (greenCuspidal k θ).mulMoebius (brauerLift k θ)
    _ = (-1) ^ m * rankInner m (labelChar T P) (brauerLift k θ).mulMoebius := by
      simp [h_labelChar_eq, rankInner, rankPart, ← finMean_const_mul, ← mul_assoc, ← mul_pow,
        mul_right_comm _ (moebius _)]
    _ = (-1) ^ m * rankInner m (labelChar T P) (greenCuspidal k θ) := by
      rw [greenCuspidal, rankInner_labelChar_mul_constOne T hL h_not_root_one]
    _ = rankInner m (labelChar T P) ((-1 : ℂ) ^ m • rankPart m (greenCuspidal k θ)) := by
      simp [rankInner, rankPart, ← finMean_const_mul, mul_left_comm]
    _ = 1 := by
      rw [← h_labelChar_eq]
      simpa using rankInner_labelChar T hL _ hL

/-- Let `c` be a label of degree `m` over `k'` with `c(1) ≠ 0`, and `B` a class function. The inner
product in rank `m` of `(-1) ^ m` times `Ξ_c μ` with `B` is the inner product of `Ξ_c` with
`(-1) ^ m` times the rank-`m` part of `B μ` times the constant function `1`. -/
private lemma rankInner_neg_one_pow_smul_mulMoebius_labelChar {c : k'[X]} {m : ℕ} (hc : IsLabel m c)
    (hc_one : c.eval 1 ≠ 0) (B : Hall k') :
    rankInner m ((-1 : ℂ) ^ m • (labelChar T c).mulMoebius) B =
      rankInner m (labelChar T c) ((-1 : ℂ) ^ m • rankPart m (B.mulMoebius * constOne)) :=
  calc rankInner m ((-1 : ℂ) ^ m • (labelChar T c).mulMoebius) B
    _ = (-1) ^ m * rankInner m (labelChar T c) B.mulMoebius := by
      simp [rankInner, ← finMean_const_mul, mul_comm, mul_left_comm]
    _ = (-1) ^ m * rankInner m (labelChar T c) (B.mulMoebius * constOne) := by
      rw [rankInner_labelChar_mul_constOne T hc hc_one]
    _ = rankInner m (labelChar T c) ((-1 : ℂ) ^ m • rankPart m (B.mulMoebius * constOne)) := by
      simp [rankInner, rankPart, ← finMean_const_mul, mul_left_comm]

/-- For a label `P` over `k`, the function `Ξ` of `P` formed over `k'` is Galois stable: its value
at `σ(g)` is its value at `g`, as `σ` fixes the coefficients of `P`. -/
private lemma labelChar_map_evalGL_galActionGL {P : k[X]} {m : ℕ}
    (hL' : IsLabel m (P.map (algebraMap k k'))) (σ : Gal(k'/k)) (g : GL (Fin m) k') :
    (labelChar T (P.map (algebraMap k k'))).evalGL (galActionGL k k' (Fin m) σ g) =
      (labelChar T (P.map (algebraMap k k'))).evalGL g := by
  have hσP : (P.map (algebraMap k k')).map σ = P.map (algebraMap k k') :=
    Polynomial.ext fun _ ↦ by simp
  change (labelChar T (P.map (algebraMap k k'))).evalGL (g.map σ) = _
  rw [evalGL_labelChar_map T σ hL', hσP]

variable [IsScalarTower k k' K]

include hp

omit [Finite k] [Finite k'] in
/-- In an extension `k'/k` of prime degree, the fixed field of `σ` is `k` exactly when `σ ≠ 1`. -/
lemma hasFixedField_iff_ne_one {σ : Gal(k'/k)} : HasFixedField k σ ↔ σ ≠ 1 := by
  -- As the degree is prime, the fixed subalgebra of `σ` is `⊥` unless it is `⊤`, that is `σ = 1`.
  set fixed : Subalgebra k k' := σ.toAlgHom.equalizer 1 with h_fixed
  calc HasFixedField k σ
    _ ↔ fixed = ⊥ := by
      simp [h_fixed, HasFixedField, SetLike.ext_iff, Set.ext_iff, Algebra.mem_bot, IsFixedPt,
        iff_comm]
    _ ↔ fixed < ⊤ := (isSimpleOrder_of_finrank_prime k k' hp).lt_top_iff_eq_bot.symm
    _ ↔ σ ≠ 1 := by simp [h_fixed, lt_top_iff_ne_top, SetLike.ext_iff, DFunLike.ext_iff]

/-- Let `k'/k` have prime degree, and let the class functions `Φ` and `Ψ` on
`GL n k' ⋊ Gal(k'/k)` descend to `F` and `G`. Then `#Gal(k'/k)` times the inner product of `Φ` and
`Ψ` is the inner product of their restrictions to `GL n k'`, plus `#Gal(k'/k) - 1` times the inner
product of `F` and `G` in rank `#n`. -/
lemma DescendsTo.card_mul_classInner {F G : Hall k} {Φ Ψ : GalSemidirect k k' n → ℂ}
    (hΦ : IsClassFunction Φ) (hΨ : IsClassFunction Ψ)
    (hΦF : DescendsTo Φ F) (hΨG : DescendsTo Ψ G) :
    Nat.card Gal(k'/k) * classInner Φ Ψ =
      classInner (Φ ∘ inl) (Ψ ∘ inl) + (Nat.card Gal(k'/k) - 1) * rankInner (Nat.card n) F G := by
  classical
  -- Split the mean over the cosets of `GL n k'`. The coset of `1` gives the inner product of the
  -- restrictions. Each `σ ≠ 1` has fixed field `k`, so by
  -- `IsRootChoice.index_mul_finMean_eq_classInner` its coset gives the inner product over `k`.
  set π : GalSemidirect k k' n →* Gal(k'/k) := rightHom with hπ
  set coset : Gal(k'/k) → ℂ := fun σ ↦
    π.ker.index * finMean fun s ↦ if π s = σ then starRingEnd ℂ (Φ s) * Ψ s else 0 with h_coset
  have h_one : coset 1 = New.classInner (Φ ∘ inl) (Ψ ∘ inl) := by
    simp [h_coset, hπ, New.classInner, index_ker, ↓rightHom_surjective,
      rightHom_eq_right, field]
  have h_other (σ : Gal(k'/k)) (hσ : σ ∈ univ.erase 1) :
      coset σ = rankInner (Fintype.card n) F G := by
    have h_fixed : HasFixedField k σ := (hasFixedField_iff_ne_one hp).2 (ne_of_mem_erase hσ)
    obtain ⟨root, h_root, -⟩ := exists_isRootChoice_GL (n := n) h_fixed
    rw [← classInner_evalGL]
    exact h_root.index_mul_finMean_eq_classInner (hΦF σ h_fixed) (hΨG σ h_fixed)
      (fun s x _ ↦ hΦ s x) fun s x _ ↦ hΨ s x
  calc Nat.card Gal(k'/k) * New.classInner Φ Ψ
    _ = ∑ σ, coset σ := by
      simp [h_coset, hπ, New.classInner, index_ker, rightHom_surjective, ← mul_sum, ← finMean_sum,
        -rightHom_eq_right]
    _ = New.classInner (Φ ∘ inl) (Ψ ∘ inl) +
        (Nat.card Gal(k'/k) - 1) * rankInner (Nat.card n) F G := by
      rw [← add_sum_erase _ _ (mem_univ 1), h_one, sum_congr rfl h_other]
      simp [Fintype.card_pos]

/-- The irreducible case of `shintani_lift_labelChar` when `1` is not a root. Let `P` be a label of
degree `m` over `k` with `P(1) ≠ 0` and `Ξ_P = (-1) ^ m` times the rank-`m` part of
`greenCuspidal k θ`, and let the character `J` descend to `greenCuspidal k θ` times `μ` over `k` and
to `(-1) ^ m` times `Ξ_P μ` formed over `k'`. Then `Ξ_P` lifts by characters to `Ξ_P` over `k'`. -/
private lemma lift_labelChar_of_not_isRoot_one {P : k[X]} {m : ℕ} [NeZero m] (hL : IsLabel m P)
    (h_not_root_one : ¬P.IsRoot 1) {θ : MulChar K ℂ}
    (h_labelChar_eq : labelChar T P = (-1 : ℂ) ^ m • rankPart m (greenCuspidal k θ))
    {J : GalSemidirect k k' (Fin m) → ℂ} (hJ : IsChar J)
    (hJ_down : DescendsTo J (greenCuspidal k θ).mulMoebius)
    (hJ_up : DescendsTo J ((-1 : ℂ) ^ m • (labelChar T (P.map (algebraMap k k'))).mulMoebius)) :
    Lift ℕ (labelChar T P) (labelChar T (P.map (algebraMap k k'))) := by
  classical
  -- Take a virtual lift `Φ` of `Y = Ξ_P` and replace it on `GL m k'` by the irreducible character
  -- `Y'` of label `P` over `k'`. By `IsIrreducibleChar.extend_semidirect` the result is a character
  -- once `Y'` is Galois stable (`labelChar_map_evalGL_galActionGL`, as `σ` fixes `P`),
  -- `⟨Y', Φ⟩ ≡ 1` modulo `#Gal` on `GL m k'` (`h_pair`), and the cosets of the `σ ≠ 1` add
  -- `#Gal - 1` to the norm (`h_self`).
  have hL' : IsLabel m (P.map (algebraMap k k')) := hL.map k'
  suffices h_rank : Lift ℕ (rankPart m (labelChar T P))
      (rankPart m (labelChar T (P.map (algebraMap k k')))) by
    rwa [rankPart_labelChar T hL, rankPart_labelChar T hL'] at h_rank
  set Y : Hall k := labelChar T P
  set Y' : Hall k' := labelChar T (P.map (algebraMap k k'))
  -- `β` lifts `(brauerLift k θ, B)` and `Φ` lifts `(Y, C)`.
  obtain ⟨B, hB⟩ := exists_lift_brauerLift k k' θ
  obtain ⟨β, hβ, hβ_down, hβ_up⟩ := hB m
  obtain ⟨Φ, hΦ, hΦ_down, hΦ_up⟩ := hB.rankPart_mulMoebius_mul_constOne (m := m) m
  set C : Hall k' := (-1 : ℂ) ^ m • rankPart m (B.mulMoebius * constOne)
  rw [← greenCuspidal, ← h_labelChar_eq] at hΦ_down
  have hΦ_class : IsClassFunction Φ := isClassFunction_of_mem_virtualChars hΦ
  have hΦ_res : Φ ∘ inl = C.evalGL := DescendsTo.iff_comp_inl_eq_evalGL.mp hΦ_up
  obtain ⟨N, hN⟩ : ∃ N : ℤ, classInner J β = N := hJ.exists_classInner_eq hβ
  -- The two inner products in `DescendsTo.card_mul_classInner` for `J` and `β`, over `k` and over
  -- `k'`; both use `P(1) ≠ 0`.
  have h_down : rankInner m (greenCuspidal k θ).mulMoebius (brauerLift k θ) = 1 :=
    rankInner_greenCuspidal_mulMoebius_brauerLift T hL h_not_root_one h_labelChar_eq
  have h_up : rankInner m ((-1 : ℂ) ^ m • Y'.mulMoebius) B = rankInner m Y' C :=
    rankInner_neg_one_pow_smul_mulMoebius_labelChar T hL'
      (by simpa [aeval_def] using h_not_root_one) B
  -- `DescendsTo.card_mul_classInner` for `J` and `β` determines `rankInner m Y' C` modulo `#Gal`.
  have h_pair : classInner Y'.evalGL (Φ ∘ inl) = 1 + Nat.card Gal(k'/k) * (N - 1 : ℤ) := by
    have h_split : Nat.card Gal(k'/k) * N = rankInner m Y' C + (Nat.card Gal(k'/k) - 1) := by
      have hJ_res : J ∘ inl = ((-1 : ℂ) ^ m • Y'.mulMoebius).evalGL :=
        DescendsTo.iff_comp_inl_eq_evalGL.mp hJ_up
      have hβ_res : β ∘ inl = B.evalGL := DescendsTo.iff_comp_inl_eq_evalGL.mp hβ_up
      simpa only [hJ_res, hβ_res, classInner_evalGL, Fintype.card_fin, Nat.card_fin, hN, h_down,
        h_up, mul_one] using hJ_down.card_mul_classInner hp hJ.isClassFunction
          (isClassFunction_of_mem_virtualChars hβ) hβ_down
    rw [hΦ_res, classInner_evalGL, Fintype.card_fin]
    push_cast
    linear_combination -h_split
  have h_self : Nat.card Gal(k'/k) * classInner Φ Φ =
      classInner (Φ ∘ inl) (Φ ∘ inl) + (Nat.card Gal(k'/k) - 1) := by
    have hY_norm : rankInner m Y Y = 1 := by simpa using rankInner_labelChar T hL _ hL
    simpa [hY_norm] using hΦ_down.card_mul_classInner hp hΦ_class hΦ_class hΦ_down
  let Ψ : GalSemidirect k k' (Fin m) → ℂ := fun s ↦ if s.right = 1 then Y'.evalGL s.left else Φ s
  have h_irr : IsIrreducibleChar Ψ :=
    (IsLabel.isIrreducibleChar_labelChar T (by simpa using hL')).extend_semidirect
      (labelChar_map_evalGL_galActionGL T hL') hΦ h_self _ h_pair
  -- `Ψ` is `Y'` on `GL m k'`, and `Φ`, which descends to `Y` (`hΦ_down`), over the `σ ≠ 1`.
  have h_on_cosets : DescendsTo Ψ Y := by
    simpa +contextual [Ψ, DescendsTo, DescendsOnCoset, hasFixedField_iff_ne_one hp] using hΦ_down
  exact .rankPart_of_hasCommonLift ⟨Ψ, h_irr.left.mem_virtualChars, h_on_cosets, by simp [Ψ, Y']⟩

/-- Shintani lifting: let `k'/k` be an extension of finite fields of prime degree (`hp`), `T`
injective (`IsFaithfulMulChar`) and `c` a label over `k` (`IsLabel`: monic, squarefree,
`c(0) ≠ 0`). Then `Ξ_c = labelChar T c` lifts by characters (`New.Lift ℕ`) to `Ξ_c` formed over
`k'`. -/
lemma shintani_lift_labelChar (hc : IsLabel r c) :
    Lift ℕ (labelChar T c) (labelChar T (c.map (algebraMap k k'))) := by
  classical
  -- Lifts multiply, so it is enough to treat an irreducible label `P`, with a root `x`.
  refine hc.induction_irreducible_mul (p := fun _ c ↦
      Lift ℕ (labelChar T c) (labelChar T (c.map (algebraMap k k')))) K (by simp)
    fun P _ c x hP_monic hP hP_coeff hx h_lift_c ↦ ?_
  suffices h_lift_P : Lift ℕ (labelChar T P) (labelChar T (P.map (algebraMap k k'))) by
    simpa using h_lift_P.mul h_lift_c
  by_cases h_root_one : P.IsRoot 1
  · -- For `P = X - 1` this is the lift of the trivial character in rank `1`.
    have h_det : Lift ℕ (detChar (1 : MulChar k ℂ)) (detChar (1 : MulChar k' ℂ)) :=
      lift_detChar T (by simp)
    simpa [← labelChar_X_sub_C T, minpoly.eq_of_irreducible_of_monic hP h_root_one hP_monic] using
      Lift.rankPart_of_hasCommonLift (h_det 1)
  -- Otherwise `Ξ_P` is `(-1) ^ deg P` times a rank part of `greenCuspidal k θ_x`, and
  -- `exists_isChar_descendsTo_labelChar` gives the character `J` that
  -- `lift_labelChar_of_not_isRoot_one` needs.
  have hP_deg : NeZero P.natDegree := .of_pos hP.natDegree_pos
  have hL : IsLabel P.natDegree P := ⟨hP_monic, hP.squarefree, rfl, hP_coeff⟩
  have h_labelChar_eq : labelChar T P = (-1 : ℂ) ^ P.natDegree •
      rankPart P.natDegree (greenCuspidal k (thetaChar T (Nat.card k ^ P.natDegree) x)) :=
    (labelChar_eq_greenTau T hP hP_monic).trans (greenTau_eq hP hP_coeff hx)
  obtain ⟨J, hJ, hJ_down, hJ_up⟩ :=
    exists_isChar_descendsTo_labelChar k' T hP hL hx (finrank_extension k _ P.natDegree)
  exact lift_labelChar_of_not_isRoot_one hp T hL h_root_one h_labelChar_eq hJ hJ_down hJ_up

end New

end GrhPort1

-- Lib.GaloisRep.LocalGlobal.LocalFormTypes
section GrhPort2

/-!
# Local GL_N(E_w)-action on forms, parahoric types and labels at a split place

This file relates forms on a definite hermitian space `V` to the local theory of `GL_N(E_w)` at a
split place `w`. The action of `GL n (𝒪_w)` on a function on the finite adelic group is then
described through the finite group `GL n (k_w)`, in two ways: by parahoric types and by labels.

## Main definitions and results

* `New.Patching.localFormRep`: the local representation on forms. It is smooth, and the vectors
  fixed by the pro-`p` Iwahori subgroup `New.proIwahori` in the span of the translates of one form
  (`New.cyclicSpan`) are finite-dimensional; both are instances.
* `New.hasHeckePolyAt_iff_localFormRep`: the Hecke polynomial at `w` read in the local
  representation.
* `New.HasParahoricType`: `f` has a parahoric type: the parabolic subgroup with blocks `b` acts
  through characters of the determinant on all blocks but one, and on the remaining block through a
  character of the determinant times a function `F`.
* `New.HasProductLabel`: `f` has a label: the class function of `GL n (k_w)` built from a polynomial
  and characters does not kill `f` (`New.HasLabel`).
* `New.HasParahoricType.hasProductLabel`: a type gives a label.

Notions from other files:
* `New.ofSplitPlace`: For a split place w, the homomorphism GL_n(E_w) → G_f sending g to the unitary
  element with component g at w and 1 off w, w̄; `New.offPartComap` is the open subgroup of G_f
  pulled back along the map replacing the components of an element of G_f at w and w̄ by 1.
* `New.ResField`: The residue field of the completion E_w of E at the finite place w.
* `New.labelChar`: The multiplicative map sending `c` to the parabolic-induction product of the
  class functions attached to the monic irreducible factors of `c`, with multiplicity.

## Relation to the literature

Known; see `Lib.GaloisRep.LocalGlobal.LabelCompatibility` for sources.
-/

namespace New

/-!
## The local representation on forms and its Hecke polynomials

`New.IsEigenform f P` says `f ≠ 0` and `New.HasHeckePolyAt f w hw (P w)` at almost all places of
prime norm; `New.levelSpace π K` is the space of `K`-fixed vectors.
-/

section LocalRep

variable {E n : Type _} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] (V : Space E n 1) (κ) {w : FinPlace E} (hw : star w ≠ w)

/-- For a split place w, the homomorphism GL_N(E_w) → G_f, N the cardinality of n, given by a
chosen numbering of n followed by `New.ofSplitPlace`. -/
noncomputable abbrev Patching.embedAtSplit {E : Type _} [Field E] [NumberField E]
    [NumberField.IsCMField E] {w : FinPlace E} (hw : star w ≠ w) :
    GL (Fin (Fintype.card n)) (LocField w) →* Gf E n :=
  (ofSplitPlace hw).comp (reindexGL (Fintype.equivFin n)).symm.toMonoidHom

/-- The representation of GL_N(E_w), N the cardinality of n, on forms of weight κ (a `New.Weight E`)
on V at a split place w: right translation `V.formTranslation κ` by G_f, pulled back along
`embedAtSplit`, which uses a chosen numbering of n. -/
noncomputable abbrev Patching.localFormRep :
    Rep.{0, 0, 0} ℂ (GL (Fin (Fintype.card n)) (LocField w)) :=
  Rep.of ((V.formTranslation κ).comp (embedAtSplit hw))

end LocalRep

section LocalTranslates

open Set Fintype Submodule Module End Gf Patching

variable {E n : Type _} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] {V : Space E n 1} {κ : Weight E} {w : FinPlace E} {hw : star w ≠ w}
  {x : localFormRep V κ hw}

/-- The local representation on forms is smooth: each form is fixed by an open subgroup of the
local group. -/
instance : IsSmoothRep (localFormRep V κ hw).ρ := by
  refine ⟨fun x ↦ ?_⟩
  -- The stabiliser of `x` is open, and so is its preimage in the local group.
  have h_cont : Continuous (embedAtSplit (n := n) hw) :=
    (continuous_ofSplitPlace hw).comp (.units_map _
      (continuous_id.matrix_reindex (equivFin n).symm (equivFin n).symm))
  obtain ⟨h_stab_open, -⟩ := x.prop
  have h_open : IsOpen (embedAtSplit hw ⁻¹' (rightStabilizer x.val).carrier) :=
    h_stab_open.preimage h_cont
  filter_upwards [h_open.mem_nhds (by simp)] with g hg
  exact Subtype.ext (funext hg)

/-- In the span of the translates of one form, the vectors fixed by the pro-`p` Iwahori subgroup
form a finite-dimensional space. -/
instance :
    Module.Finite ℂ
      ((cyclicSpan (localFormRep V κ hw).ρ x).submoduleOf
        (levelSpace (localFormRep V κ hw).ρ proIwahori)) := by
  -- Let `K` be the open subgroup of the `k` whose part off `w, w̄` fixes `x` and whose component at
  -- `w` lies in `proIwahori`. The space in question embeds in the finite-dimensional space of
  -- `K`-fixed forms.
  let r : GL n (LocField w) ≃* GL (Fin (card n)) (LocField w) := reindexGL (equivFin n)
  let Kloc : OpenSubgroup (GL n (LocField w)) := .comap r.toMonoidHom
    (.units_map _ (continuous_id.matrix_reindex _ _)) ⟨proIwahori, isOpen_proIwahori⟩
  obtain ⟨h_stab_open, -⟩ := x.prop
  let K : OpenSubgroup (Gf E n) :=
    offPartComap hw ⟨rightStabilizer x.val, h_stab_open⟩ ⊓
      Kloc.comap (Gf.atPlace w) (continuous_atPlace w)
  have h_fg : (levelSpace (V.formTranslation κ) K).FG :=
    Finite.iff_fg.mp (V.finite_formTranslation_levelSpace κ K.isOpen')
  refine .of_fg (fg_of_fg_map (levelSpace (localFormRep V κ hw).ρ proIwahori).subtype
    (ker_subtype _) (h_fg.of_le ?_))
  rintro _ ⟨z, hz, rfl⟩ ⟨k, hk_off, hk_at⟩
  -- On the translates of `x`, the element `k` acts as its component at `w`: its part off `w, w̄`
  -- commutes with the local group and fixes `x`.
  have h_act (g : GL (Fin (card n)) (LocField w)) :
      V.formTranslation κ k ((localFormRep V κ hw).ρ g x) =
        (localFormRep V κ hw).ρ (r (k.atPlace w)) ((localFormRep V κ hw).ρ g x) := by
    ext1
    ext1 y
    refine .trans ?_ (hk_off (y * embedAtSplit hw (r (k.atPlace w)) * embedAtSplit hw g))
    simp [r, (commute_supportedOn_trivialOn (ofSplitPlace_mem_supportedOn _ _) _).right_comm,
      ← mul_assoc]
  -- So it does on their span, and that component fixes `z`.
  exact (LinearMap.eqOn_span (eqOn_range.mpr (funext h_act)) hz).trans (z.prop ⟨_, hk_at⟩)

variable (V κ) in
/-- A positive definite sesquilinear form on the forms of weight `κ` on `V` for which right
translation by the finite adelic unitary group is unitary (`New.IsUnitary`), chosen by
`New.Space.exists_isUnitary_formTranslation`. -/
noncomputable def Space.invariantForm : V.forms κ →ₗ⋆[ℂ] V.forms κ →ₗ[ℂ] ℂ :=
  (V.exists_isUnitary_formTranslation κ).choose

variable (V κ) in
lemma Space.isUnitary_formTranslation : IsUnitary (V.formTranslation κ) (V.invariantForm κ) :=
  (V.exists_isUnitary_formTranslation κ).choose_spec

lemma isUnitary_localFormRep : IsUnitary (localFormRep V κ hw).ρ (V.invariantForm κ) := by
  obtain ⟨h_pos, h_inv⟩ := V.isUnitary_formTranslation κ
  exact ⟨h_pos, fun a ↦ h_inv (embedAtSplit hw a)⟩

/-- If a form x on V is an eigenform for the system P of Hecke polynomials, then so is every
non-zero y in the span of the translates of x under the local group GL_n(E_w) at a split
place w. -/
lemma IsEigenform.of_mem_cyclicSpan {y : localFormRep V κ hw} {P : FinPlace E → Polynomial ℂ}
    (hx_eig : IsEigenform x.val P) (hy : y ∈ cyclicSpan (localFormRep V κ hw).ρ x) (hy_ne : y ≠ 0) :
    IsEigenform y.val P := by
  -- At a place `u` other than `w` and its conjugate, translation by the local group at `w`
  -- commutes with the maximal compact subgroup and with the Hecke operators at `u`; so the
  -- translates of `x`, and with them their span, stay in the same eigenspaces.
  obtain ⟨-, hx_ev⟩ := hx_eig
  -- The exceptional places are `w` and its conjugate.
  have h_away : ∀ᶠ u : FinPlace E in Filter.cofinite, u ≠ w ∧ star u ≠ w := by
    have h_fin : ({w, star w} : Set (FinPlace E)).Finite := (finite_singleton (star w)).insert w
    filter_upwards [h_fin.compl_mem_cofinite] with u hu
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    exact ⟨hu.1, fun h ↦ hu.2 ((star_star u).symm.trans (congrArg star h))⟩
  refine ⟨by simpa using hy_ne, hx_ev.mp (h_away.mono ?_)⟩
  intro u hu hx_at hq
  obtain ⟨hu_w, hu_star⟩ := hu
  obtain ⟨hsplit, hx_hecke⟩ := hx_at hq
  obtain ⟨h_fixed, t, hP, h_hecke⟩ := (hasHeckePolyAt_iff hsplit).mp hx_hecke
  rw [mem_span] at hy
  refine ⟨hsplit, (hasHeckePolyAt_iff hsplit).mpr
    ⟨hy (sphericalAt (V.formTranslation κ) u) ?_, t, hP, fun j ↦ ?_⟩⟩
  · -- an element `k` of the compact subgroup at `u` moves past the translation and fixes `x`
    rintro _ ⟨g, rfl⟩
    refine mem_levelSpace.mpr fun k ↦ ?_
    obtain ⟨-, hk_supp⟩ := k.prop
    have h_triv : embedAtSplit hw g ∈ Gf.trivialOn n {u} := by
      refine mem_trivialOn.2 fun v hv ↦ ?_
      rw [Set.mem_singleton_iff] at hv
      subst hv
      exact atPlace_ofSplitPlace_of_ne hw ((reindexGL (equivFin n)).symm g) hu_w hu_star
    have h_comm : Commute k.val (embedAtSplit hw g) := commute_supportedOn_trivialOn hk_supp h_triv
    have h_swap :
        V.formTranslation κ k (V.formTranslation κ (embedAtSplit hw g) x) =
          V.formTranslation κ (embedAtSplit hw g) (V.formTranslation κ k x) := by
      rw [← mul_apply_eq_comp, ← map_mul, h_comm.eq, map_mul, mul_apply_eq_comp]
    simpa [mem_levelSpace.mp h_fixed k] using h_swap
  · -- the Hecke operators at `u` commute with the translations at `w`, so each translate of `x`
    -- is an eigenvector with eigenvalue `t j`
    have h_range : Set.range (fun g ↦ (localFormRep V κ hw).ρ g x) ⊆
        eigenspace (heckeSplit (V.formTranslation κ) hsplit j) (t j) := by
      simp_all [← heckeSplit_comm_of_trivialOn, range_subset_iff, atPlace_ofSplitPlace_of_ne]
    simpa using hy _ h_range

/-- At a split place w, a form x has Hecke polynomial P if and only if, in the local
representation of GL_n(E_w) on forms, GL_n(O_w) fixes x, the j-th Hecke operator scales x by
t_j, and P = Σ (−1)^j q_w^{j(j−1)/2} t_j X^{n−j}. -/
lemma hasHeckePolyAt_iff_localFormRep {P : Polynomial ℂ} :
    HasHeckePolyAt x.val w hw P ↔
      x ∈ levelSpace (localFormRep V κ hw).ρ (localIntGL (Fin (card n)) w) ∧
      ∃ t : ℕ → ℂ,
        P = heckePoly w.q (card n) t ∧ ∀ j : ℕ, heckeGL (localFormRep V κ hw).ρ j x = t j • x := by
  -- Both sides agree after transport along the isomorphism `r` that renumbers the indices.
  let r : GL n (LocField w) ≃* GL (Fin (card n)) (LocField w) := reindexGL (equivFin n)
  have h_fixed : x ∈ levelSpace ((V.formTranslation κ).comp (ofSplitPlace hw)) (localIntGL n w) ↔
      x ∈ levelSpace (localFormRep V κ hw).ρ (localIntGL (Fin (card n)) w) := by
    simp [reindex_equiv r, r, reindex_equiv (equivFin n).symm, mem_intGL]
  -- `r` matches the maximal compact subgroups and the double cosets `basicDoubleCoset`, hence the
  -- Hecke operators, which `heckeFun_comp` transports along a surjective homomorphism.
  have h_hecke (hx : x ∈ levelSpace (localFormRep V κ hw).ρ (localIntGL (Fin (card n)) w)) (j : ℕ) :
      heckeSplit (V.formTranslation κ) hw j x = heckeGL (localFormRep V κ hw).ρ j x := by
    apply heckeFun_comp r.toMonoidHom _ hx (isHeckeFunction_basicDoubleCoset j).1 r.surjective
    · simp [r, reindex_equiv (equivFin n).symm, mem_intGL]
    · simp [r]
    · simp [r, indicator, basicDoubleCoset, reindex_equiv (equivFin n).symm]
    · simp
  rw [hasHeckePolyAt_iff, mem_sphericalAt_iff hw, h_fixed]
  refine and_congr_right fun hx ↦ ?_
  simp only [h_hecke hx]

end LocalTranslates

/-! ## Parahoric types and labels at a split place -/

section ParahoricTypeLabel

open NumberField Matrix Polynomial Fintype Function Fin Set MulChar Finset

attribute [local instance low] Fintype.ofFinite

variable {E n M K ρ : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  {w : FinPlace E} [Field K] [Algebra (ResField w) K] [Fintype ρ] [DecidableEq ρ] {s : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL ρ (ResField w)) V}

/-- `f` has a parahoric type at the split place `w`. The function `b` cuts the indices into blocks
`0, …, s`, and `e` numbers block `0`. An integral matrix `k` whose reduction is block triangular,
with block `0` equal to `x`, sends `f` to `∏ l, χ l (det k_(l+1))` times `ψ (det x)` times `F x`. -/
def HasParahoricType (f : Gf E n → M → ℂ) (hw : w.IsSplit) (e : ρ ↪ n) (b : n → Fin (s + 1))
    (ψ : MulChar (ResField w) ℂ) (χ : Fin s → MulChar (ResField w) ℂ)
    (F : GL ρ (ResField w) → Gf E n → M → ℂ) : Prop :=
  -- (a) block `0` is the image of `e`
  (∀ i : n, b i = 0 ↔ i ∈ Set.range e) ∧
  -- (b) an integral `k` with block triangular reduction and block `0` equal to `x` sends `f` to
  -- `ψ (det x) • F x` times the characters of the determinants of the other blocks
  ∀ (k : intGL n Valued.v.integer) (x : GL ρ (ResField w)) (h : reduceGL k ∈ parabolic b),
    submatrix (reduceGL k) e e = x.val →
    rightRegular ℂ (Gf E n) (M → ℂ) (ofSplitPlace hw k.val) f =
      (∏ l : Fin s, χ l (blockHom b l.succ ⟨reduceGL k, h⟩).det.val) • ψ x.det.val • F x

/-- `f` has a label at `w` built from `c` and the characters `χ l`. Here `c` is a label of degree
`d` (`IsLabel`), `c * ∏ l, (X - charName T (χ l))` is separable (`charName T (χ l)`, a unit of
`ResField w`, is the name of `χ l` read through `T`), and `d + ∑ l, t l = card n`. The label is
`labelChar T c * ∏ l, (χ l ∘ det on GL (t l))`. -/
def HasProductLabel (f : Gf E n → M → ℂ) (hw : star w ≠ w) (T : MulChar K ℂ) [IsFaithfulMulChar K T]
    (d : ℕ) (c : (ResField w)[X]) (χ : Fin s → MulChar (ResField w) ℂ) (t : Fin s → ℕ) : Prop :=
  -- (a) `c` is a label of degree `d`
  IsLabel d c ∧
  -- (b) the roots of `c` are simple, and they and the names of the `χ l` are pairwise distinct
  Separable (c * ∏ l : Fin s, (X - C (charName T (χ l)).val)) ∧
  -- (c) the block sizes `d` and `t l` add up to the rank
  d + ∑ l : Fin s, t l = Fintype.card n ∧
  -- (d) `f` has the class function induced from `labelChar T c` and the `χ l ∘ det` in size `t l`
  HasLabel f hw (labelChar T c * ∏ l : Fin s, (detChar (χ l)).rankPart (t l)).evalGL

omit [IsCMField E] in
/-- Let block `0` of the blocks `b` be the image of `e` (`h_block`). Then the map from the
parabolic subgroup of `b` to `GL ρ (ResField w)` that takes block `0`, renumbered along `e`, is
onto: a matrix `x` extends by the identity matrix outside block `0`. -/
private lemma surjective_reindexGL_comp_blockHom_zero {e : ρ ↪ n} {b : n → Fin (s + 1)}
    (h_block : ∀ i : n, b i = 0 ↔ i ∈ Set.range e) :
    Surjective
      ((reindexGL ((Equiv.subtypeEquivRight h_block).trans e.toEquivRange.symm)).toMonoidHom.comp
        (blockHom b 0) : parabolic b →* GL ρ (ResField w)) := by
  intro x
  obtain ⟨h_block0, h_off⟩ := submatrix_extendGL_and_apply_of_notMem_range e x
  refine ⟨⟨extendGL e x, fun _ ↦ ?_⟩, Units.ext h_block0⟩
  grind [one_apply_ne]

/-- Over a perfect field, `a * ∏ l, (X - C (x l))` is separable when `a` is squarefree, the `x l`
are distinct and none of them is a root of `a`. -/
private lemma _root_.Polynomial.separable_mul_prod_X_sub_C_of_squarefree {F : Type*} [Field F]
    [PerfectField F] {s : ℕ} {a : F[X]} {x : Fin s → F} (ha : Squarefree a) (hx : Injective x)
    (h_root : ∀ l : Fin s, ¬a.IsRoot (x l)) : (a * ∏ l : Fin s, (X - C (x l))).Separable := by
  refine (PerfectField.separable_iff_squarefree.mpr ha).mul (separable_prod_X_sub_C_iff.mpr hx)
    (.prod_right fun l _ ↦ ?_)
  exact ((prime_X_sub_C (x l)).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp (h_root l))).symm

/-- A parahoric type gives a label. Let `σ` be a representation of `GL ρ (k_w)` on `V`, `L` an
injective linear map from `V` to functions on the finite adelic group, and `y` a vector not killed
by the idempotent `labelIdem ρ c` (a multiple of `∑ x, star ((labelChar T c).evalGL x) • x`, with
`T` as below; it is zero unless `c` is a label of degree `card ρ`). Let `f` have a parahoric type
with distinct `χ l`: `b` cuts `n` into blocks `0, …, s` and `e` numbers block `0`. An integral `k`
whose reduction is block triangular with block `0` equal to `x` sends `f` to
`∏ l, χ l (det k_(l+1))` times `ψ (det x)` times `L (σ x y)`. Let `T` be
`faithfulChar (ResField w)`, a chosen faithful character of the algebraic closure of `ResField w`
and `a` be `c` with its roots scaled by `charName T ψ`. If no `charName T (χ l)` is a root of `a`,
then `f` has the label `labelChar T a * ∏ l, (χ l ∘ det)` of degree `card ρ`, with blocks `l + 1`
(`New.HasProductLabel`). -/
lemma HasParahoricType.hasProductLabel {f : Gf E n → M → ℂ} {hw : w.IsSplit} {e : ρ ↪ n} {y : V}
    {b : n → Fin (s + 1)} {c : (ResField w)[X]} {ψ : MulChar (ResField w) ℂ}
    {χ : Fin s → MulChar (ResField w) ℂ} (L : V →ₗ[ℂ] Gf E n → M → ℂ) (hL : Injective L)
    (h_idem : σ.asAlgebraHom (labelIdem ρ c) y ≠ 0)
    (h_type : HasParahoricType f hw e b ψ χ fun x : GL ρ (ResField w) ↦ L (σ x y))
    (hχ : Injective χ) :
    let T : MulChar (AlgebraicClosure (ResField w)) ℂ := faithfulChar (ResField w)
    let a : (ResField w)[X] := c.scaleRoots (charName T ψ)
    (h_root : ∀ l : Fin s, ¬a.IsRoot (charName T (χ l)).val) →
    HasProductLabel f hw T (Fintype.card ρ) a χ fun l : Fin s ↦
      Fintype.card {i // b i = l.succ} := by
  -- Frobenius reciprocity (`sum_evalGL_prod_eq_zero_iff`) turns the sum over `GL n` against the
  -- induced character into a sum over the parabolic subgroup. There the characters `χ l` cancel and
  -- `ψ` undoes the scaling of `c`; what is left is, through `L`, the idempotent of `c` applied to
  -- `y`.
  intro T a h_root
  obtain ⟨h_block, h_act⟩ := h_type
  have hc : IsLabel (card ρ) c := by
    by_contra hc
    simp [labelIdem, hc] at h_idem
  have ha : IsLabel (card ρ) a := hc.scaleRoots _
  have ha_sqfree : Squarefree a := by
    obtain ⟨-, h_sqfree, -⟩ := ha
    exact h_sqfree
  let ε : {i // b i = 0} ≃ ρ := (Equiv.subtypeEquivRight h_block).trans e.toEquivRange.symm
  let π : parabolic b →* GL ρ (ResField w) := (reindexGL ε).toMonoidHom.comp (blockHom b 0)
  have h_par (k : intGL n Valued.v.integer) (hk : reduceGL k ∈ parabolic b) :
      rightRegular ℂ (Gf E n) (M → ℂ) (ofSplitPlace hw k.val) f =
        (∏ l, χ l (blockHom b l.succ ⟨reduceGL k, hk⟩).det.val) •
          ψ (π ⟨reduceGL k, hk⟩).det.val • L (σ (π ⟨reduceGL k, hk⟩) y) :=
    h_act k (π ⟨reduceGL k, hk⟩) hk rfl
  -- A matrix with trivial reduction acts as the identity matrix does.
  have h_ker (k : intGL n Valued.v.integer) (hk : reduceGL k = 1) :
      rightRegular ℂ (Gf E n) (M → ℂ) (ofSplitPlace hw k.val) f = f := by
    -- by `h_par`, the translate of `f` by `k` depends only on its reduction `1`, so it equals the
    -- translate by `1`, which is `f`.
    simpa [hk, h_par k (by simp [hk])] using (h_par 1 (by simp)).symm
  refine ⟨ha, ?_, ?_, h_ker, fun h_zero ↦ h_idem (hL ?_)⟩
  · -- `a` is squarefree, the `charName T (χ l)` are distinct, and none of them is a root of `a`.
    have h_inj : Injective fun l : Fin s ↦ (charName T (χ l)).val :=
      Units.val_injective.comp ((charName T).injective.comp hχ)
    exact separable_mul_prod_X_sub_C_of_squarefree ha_sqfree h_inj h_root
  · simp [← card_congr (.sigmaFiberEquiv b), sum_univ_succ, card_congr ε]
  -- On `f` the action of integral matrices factors through `GL n (ResField w)`.
  let τ : GL n (ResField w) → intGL n Valued.v.integer := surjInv reduceGL_surjective
  let A (g : GL n (ResField w)) : (Gf E n → M → ℂ) →ₗ[ℂ] Gf E n → M → ℂ :=
    rightRegular ℂ (Gf E n) (M → ℂ) (ofSplitPlace hw (τ g).val)
  have h_mul (g x : GL n (ResField w)) : A g (A x f) = A (g * x) f := by
    simpa [A, Representation.inv_apply_eq_iff] using
      h_ker ((τ (g * x))⁻¹ * τ g * τ x) (by simp [τ, surjInv_eq])
  -- `Ξ i` is the class function on block `i`.
  let Ξ : Fin (s + 1) → Hall (ResField w) := cons (labelChar T a) fun l ↦ detChar (χ l)
  -- The hypothesis `h_zero`, with the class function written block by block: block `0`, of size
  -- `card ρ`, carries `labelChar T a`, and block `l + 1` carries `detChar (χ l)`.
  have h_blocks : ∑ᶠ g : GL n (ResField w),
      star ((∏ i : Fin (s + 1), (Ξ i).rankPart (card {j // b j = i})).evalGL g) • A g f = 0 := by
    simpa [Ξ, prod_univ_succ, card_congr ε, rankPart_labelChar T ha] using h_zero
  -- Frobenius reciprocity, at the translate by `1`.
  have h_sum : ∑ᶠ p : parabolic b, star (∏ i, (Ξ i).evalGL (blockHom b i p)) • A (p * 1) f = 0 :=
    (sum_evalGL_prod_eq_zero_iff b (F := Ξ)
        (cases (lift_labelChar_self T ha) fun _ ↦ lift_detChar T rfl) A h_mul).mp h_blocks 1
  have h_A (p : parabolic b) : A p f =
      (∏ l, χ l (blockHom b l.succ p).det.val) • ψ (π p).det.val • L (σ (π p) y) := by
    simpa [τ, surjInv_eq] using h_par (τ p) (by simp [τ, surjInv_eq])
  -- Evaluate at a point `(g, m)`.
  ext g m
  let Φ (x : GL ρ (ResField w)) : ℂ := star ((labelChar T c).evalGL x) * L (σ x y) g m
  have h_ev (p : parabolic b) :
      (labelChar T c).evalGL (blockHom b 0 p) = (labelChar T c).evalGL (π p) :=
    congrArg (labelChar T c) (simClassOf_submatrix ε.symm (blockHom b 0 p).val).symm
  have h_det_ne {ι : Type} [Fintype ι] [DecidableEq ι] (φ : MulChar (ResField w) ℂ)
      (u : GL ι (ResField w)) : φ u.val.det ≠ 0 := ((isUnits_det_units u).map φ).ne_zero
  -- Term by term: by `h_A` the factors `star (χ l _) * χ l _` are `1`, and `labelChar T a` is
  -- `labelChar T c` times `ψ ∘ det` (`evalGL_labelChar_mul_det`), so `star (ψ _) * ψ _` is `1` as
  -- well.
  have h_term (p : parabolic b) :
      (star (∏ i, (Ξ i).evalGL (blockHom b i p)) • A (p * 1) f) g m = Φ (π p) := by
    simp [Φ, π, Ξ, a, h_A, h_ev, prod_univ_succ, mul_assoc, star_apply', h_det_ne,
      inv_apply_eq_inv', prod_ne_zero_iff, ← evalGL_labelChar_mul_det hc]
  have h_par_sum : ∑ᶠ p, Φ (π p) = 0 := by
    simpa [finsum_eq_sum_of_fintype, ← h_term, Finset.sum_apply] using congrFun₂ h_sum g m
  -- The projection `π` to the block `0` is onto, so the two averages agree.
  have h_mean : finMean Φ = finMean fun p : parabolic b ↦ Φ (π p) :=
    (finMean_comp_surjective π.toAdditive (surjective_reindexGL_comp_blockHom_zero h_block) Φ).symm
  have h_sum_Φ : ∑ x : GL ρ (ResField w), Φ x = 0 := by
    rw [finMean, finMean, h_par_sum] at h_mean
    simpa [finsum_eq_sum_of_fintype] using h_mean
  -- `L` of the idempotent applied to `y` is, at `(g, m)`, a multiple of the sum of `Φ`, which
  -- vanishes.
  suffices h_or : (labelChar T c).evalGL 1 = 0 ∨
      ∑ x : GL ρ (ResField w), starRingEnd ℂ ((labelChar T c).evalGL x) * L (σ x y) g m = 0 by
    simpa [T, labelIdem, hc, asAlgebraHom_eq_sum, mul_assoc, ← mul_sum] using h_or
  exact .inr h_sum_Φ

end ParahoricTypeLabel

end New

end GrhPort2

-- Lib.LocalGL.Iwahori.QuadraticRelation
section GrhPort3

/-!
# Quadratic relation and injectivity of U_t at pro-p Iwahori level

Let `ρ` be a smooth representation of `GL_N(F)`, where `F` has compact ring of integers and a
uniformiser `ϖ`. This file shows that conjugation by a monomial matrix carries one parahoric
subgroup into another. With this it proves the quadratic relation for a simple transposition.
It shows that some operator `U_t` with `t` strictly dominant is injective on the vectors fixed by
`New.proIwahori`. For an exponent, it shows that the mean over `New.proIwahori` in the defining
identity can be dropped at diagonal matrices of units and at certain monomial translates.

## Main definitions and results

* `New.quadratic_relation`: the quadratic relation for a simple transposition.
* `New.exists_iwahoriHeckeHom_injective`: some operator `U_t` with `t` strictly dominant is
  injective on the vectors fixed by `New.proIwahori`. Here `U_t = New.iwahoriHeckeHom ρ t` sends
  such a vector `x` to the mean over `New.proIwahori` of `ρ(diag t) x`.

Notions from other files:
* `New.proIwahori`: The pro-p Iwahori subgroup I₁ of GL_n(𝒪): matrices that are upper triangular
  with ones on the diagonal modulo the maximal ideal.
* `New.dominantTorus`: Dominant elements of the diagonal torus: the `t` with `v (t i) ≤ v (t j)` for
  `i ≤ j`.
* `New.IsExponent`: `l (ρ(t) (mean of x over proIwahori)) = ξ(t) l(x)` for all dominant diagonal `t`
  and all `x`.

## Relation to the literature

Known; see `Lib.LocalGL.Iwahori.SphericalExponents` for sources.
-/

/-!
## Monomial matrices and the quadratic relation

Conjugation by a monomial matrix carries one parahoric subgroup into another
(`New.conj_monomial_mem_blockParahoric`); with it the file proves the quadratic relation for a
simple transposition.
-/

namespace New

open Matrix WithZero Valued Equiv Finset IsLocalRing Function Units

attribute [local instance low] Fintype.ofFinite

variable {F W : Type*} [Field F] [Valued F ℤᵐ⁰] [AddCommGroup W] [Module ℂ W]
  {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)}
  {x : ρ} {c : ℕ → ℕ} {d : ℕ → ℕ} {g : GL (Fin N) F} {a b : Fin N} {φ : ρ →ₗ[ℂ] W}

/-- An element `g` lies in `New.blockParahoric c` iff it lies in `GL_N` of the valuation ring and
its entry `g i j` has valuation less than 1 whenever `c j < c i`. -/
@[grind]
lemma mem_blockParahoric :
    g ∈ blockParahoric c ↔
      g ∈ intGL (Fin N) 𝒪[F] ∧ ∀ i j : Fin N, c j.val < c i.val → v (g i j) < 1 := .rfl

/-- An element lies in `New.proIwahori` iff it lies in the parahoric `New.blockParahoric id` and
every diagonal entry is congruent to 1 modulo the maximal ideal. -/
lemma mem_proIwahori_iff_blockParahoric :
    g ∈ proIwahori ↔ g ∈ blockParahoric id ∧ ∀ i : Fin N, g i i ∈ {x : F | v (x - 1) < 1} :=
  and_assoc.symm

/-- Let `c` and `d` be level functions `ℕ → ℕ` (see `New.blockParahoric`), and let `g` lie in the
parahoric of level function `d`. Let `m = σ diag(t)`, with `σ` a permutation matrix. Suppose that
for all `a`, `b` either `g_{σa,σb} = 0` or
`log v(t_b) + [c(b) < c(a)] ≤ log v(t_a) + [d(σb) < d(σa)]`, where `log` gives the integer exponent
of a valuation. Then `m⁻¹ g m` lies in the parahoric of level function `c`. -/
lemma conj_monomial_mem_blockParahoric_of_mem (t : Fin N → Fˣ) (σ : Perm (Fin N))
    (hg : g ∈ blockParahoric d)
    (ht : ∀ a b : Fin N,
      g (σ a) (σ b) = 0 ∨
      log (v (t b).val) + (if c b < c a then 1 else 0) ≤
        log (v (t a).val) + if d (σ b) < d (σ a) then 1 else 0) :
    (permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) ∈ blockParahoric c := by
  set k : GL (Fin N) F := (permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t)
  have h_entry (a b : Fin N) : k a b = (t a).val⁻¹ * g (σ a) (σ b) * (t b).val := by
    simp [k, ← map_inv, Matrix.mul_apply, symm_apply_eq, diagonal, mul_assoc]
  have h_det : k.val.det = g.val.det := det_units_conj' _ _
  simp only [mem_blockParahoric, mem_intGL_iff_det, h_entry, h_det, map_mul, map_inv₀] at hg ⊢
  obtain ⟨⟨hg_int, hg_det⟩, hg_below⟩ :
      ((∀ a b : Fin N, v (g a b) ≤ 1) ∧ v g.val.det = 1) ∧
        (∀ i j : Fin N, d j.val < d i.val → v (g i j) < 1) := hg
  refine ⟨⟨fun a b ↦ ?_, hg_det⟩, fun i j hij ↦ ?_⟩
  -- For a nonzero entry of `g` take `log` of its valuation, an integer that is `≤ 0`, or `≤ -1`
  -- if `d (σ b) < d (σ a)`, and add the inequality `ht`.
  · -- the entries of `k` are integral
    grind [Units.ne_zero, =_ log_le_log, =_ log_lt_log, map_eq_zero, log_mul, log_inv, mul_eq_zero,
      one_pos]
  · -- the entries `(i, j)` of `k` with `c j < c i` lie in the maximal ideal
    grind [Units.ne_zero, =_ log_le_log, =_ log_lt_log, map_eq_zero, log_mul, log_inv, mul_eq_zero,
      one_pos]

omit [Valued F ℤᵐ⁰] in
/-- The diagonal entries of `m⁻¹ g m`, for `m = σ diag(t)`, are those of `g`, permuted by `σ`; so
they lie in every set `S` that holds the diagonal entries of `g`. -/
lemma conj_monomial_apply_self_mem (t : Fin N → Fˣ) (σ : Perm (Fin N)) {S : Set F}
    (hgS : ∀ i : Fin N, g i i ∈ S) (i : Fin N) :
    ((permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) : GL (Fin N) F) i i ∈ S := by
  have h_entry (a b : Fin N) :
      ((permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) : GL (Fin N) F) a b =
        (t a).val⁻¹ * g (σ a) (σ b) * (t b).val := by
    simp [← map_inv, Matrix.mul_apply, symm_apply_eq, diagonal, mul_assoc]
  rw [h_entry, mul_right_comm, inv_mul_cancel₀ (t i).ne_zero, one_mul]
  exact hgS (σ i)

/-- Let `g` lie in the parahoric of level function `d`, with diagonal entries in `S`, and let
`m = σ diag(t)` satisfy the condition of `New.conj_monomial_mem_blockParahoric_of_mem`. Then
`m⁻¹ g m` lies in the parahoric of level function `c`, with diagonal entries in `S`. -/
lemma conj_monomial_mem_blockParahoric (t : Fin N → Fˣ) (σ : Perm (Fin N)) (S : Set F)
    (hg : g ∈ blockParahoric d ∧ ∀ i : Fin N, g i i ∈ S)
    (ht : ∀ a b : Fin N,
      g (σ a) (σ b) = 0 ∨
      log (v (t b).val) + (if c b < c a then 1 else 0) ≤
        log (v (t a).val) + if d (σ b) < d (σ a) then 1 else 0) :
    (permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) ∈ blockParahoric c ∧
      ∀ i : Fin N, ((permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) : GL (Fin N) F) i i ∈ S :=
  ⟨conj_monomial_mem_blockParahoric_of_mem t σ hg.left ht,
    conj_monomial_apply_self_mem t σ hg.right⟩

/-- If `x` is fixed by `New.proIwahori` and `σ a < σ b`, then `ρ(σ⁻¹) x` is fixed by `1 + c E_ab`
for integral `c`. -/
lemma transvectionGL_apply_permGL_inv {h : a ≠ b} {σ : Perm (Fin N)}
    (hx : x ∈ levelSpace ρ.ρ proIwahori) (hσ : σ a < σ b) (c : F) (hc : v c ≤ 1) :
    ρ (transvectionGL h c) (ρ (permGL σ⁻¹) x) = ρ (permGL σ⁻¹) x := by
  -- Moved past the permutation, `transvectionGL h c` becomes an upper triangular element of
  -- `proIwahori`.
  have h_comm : transvectionGL h c * permGL σ⁻¹ = permGL σ⁻¹ * transvectionGL hσ.ne c := by
    simpa using (permGL_mul_transvectionGL σ⁻¹ hσ.ne c).symm
  have h_fix : ρ (transvectionGL hσ.ne c) x = x := by
    simpa using hx ⟨_, transvectionGL_mem_proIwahori hσ.ne (.inr ⟨hc, hσ⟩)⟩
  rw [← Module.End.mul_apply, ← map_mul ρ.ρ, h_comm, map_mul ρ.ρ, Module.End.mul_apply, h_fix]

/-- If `c j < c i` forces `j < i`, as it does for monotone `c`, then the pro-`p` Iwahori subgroup
lies in the parahoric subgroup for the blocks of `c`. -/
lemma proIwahori_le_blockParahoric {c : ℕ → ℕ} (hc : ∀ i j : ℕ, c j < c i → j < i) :
    (proIwahori : Subgroup (GL (Fin N) F)) ≤ blockParahoric c := by
  intro g hg
  -- The condition for the level function `id` implies the one for `c`, by `hc`.
  obtain ⟨h_int, h_below⟩ :=
    mem_blockParahoric.mp (mem_proIwahori_iff_blockParahoric.mp hg).left
  exact mem_blockParahoric.mpr ⟨h_int, fun i j hij ↦ h_below i j (hc i j hij)⟩

/-! ### The quadratic relation -/

omit [Valued F ℤᵐ⁰] in
/-- The factorisation `s (1 + u E_ab) = (1 + u⁻¹ E_ab) d (1 + u⁻¹ E_ba)`, for `s` the transposition
of `a` and `b` and `d` diagonal with `-u⁻¹` at `a`, `u` at `b` and `1` elsewhere. -/
@[local simp]
lemma swap_mul_transvectionGL (h : a ≠ b) (u : Fˣ) :
    permGL (Equiv.swap a b) * transvectionGL h u.val =
      transvectionGL h u.val⁻¹ * diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u) *
        transvectionGL h.symm u.val⁻¹ := by
  -- Compare entries: after unfolding, the entry `(i, j)` is a case split on `i, j ∈ {a, b}`.
  ext i j
  simp [PEquiv.toMatrix_mul_apply, transvection, mul_add, add_mul, single_apply,
    diagonal_apply, apply_ite Units.val, Pi.mulSingle_apply]
  by_cases hi : i = a <;> by_cases hib : i = b <;>
    by_cases hj : j = a <;> by_cases hjb : j = b <;>
    simp_all [Equiv.swap_apply_def, Matrix.one_apply, eq_comm]

/-- For adjacent indices (`h : a ⋖ b`, that is `b = a + 1`) and `g` in `New.proIwahori` there is an
integral `c` such that the transposition of `a` and `b` conjugates `g (1 + c E_ab)` into
`New.proIwahori`. -/
lemma exists_swap_conj_mem_proIwahori (h : a ⋖ b) (hg : g ∈ proIwahori) :
    ∃ c : 𝒪[F],
      MulAut.conj (permGL (Equiv.swap a b)) (g * transvectionGL h.ne c.val) ∈ proIwahori := by
  -- Choose `c` so that the column operation `transvectionGL h.ne c` clears the entry `(a, b)`. As
  -- `a` and `b` are adjacent, this is the only entry that the swap moves from above the diagonal to
  -- below it.
  let c : F := -g a b / g a a
  have hc_int : v c ≤ 1 := by simp_all [c, v_diag_eq_one_of_mem_proIwahori, mem_proIwahori]
  have h_cleared : g * transvectionGL h.ne c ∈ proIwahori :=
    mul_mem hg (transvectionGL_mem_proIwahori _ (.inr ⟨hc_int, h.lt⟩))
  have h_conj_eq : MulAut.conj (permGL (Equiv.swap a b)) (g * transvectionGL h.ne c) =
      (permGL (swap a b) * diagGL 1)⁻¹ * (g * transvectionGL h.ne c) *
        (permGL (swap a b) * diagGL 1) := by simp [MulAut.conj_apply, ← map_inv]
  refine ⟨⟨c, hc_int⟩, ?_⟩
  rw [mem_proIwahori_iff_blockParahoric] at h_cleared
  rw [h_conj_eq, mem_proIwahori_iff_blockParahoric]
  refine conj_monomial_mem_blockParahoric 1 (swap a b) _ h_cleared ?_
  -- For `t = 1` the condition of `conj_monomial_mem_blockParahoric` asks only that the entry
  -- `(a, b)` vanish.
  have h_entry_zero : (g.val * transvection a b c) a b = 0 := by
    have h_aa_ne : g a a ≠ 0 := fun h_zero ↦ by
      simpa [h_zero] using v_diag_eq_one_of_mem_proIwahori hg a
    simp [mul_transvection_apply_same, c, h_aa_ne]
  obtain ⟨h_lt, h_adj⟩ := h
  -- Only the pair `(a, b)` is exchanged across the diagonal, and there the entry is `0`.
  suffices h_pairs : ∀ i j : Fin N, (g.val * transvection a b c) (swap a b i) (swap a b j) = 0 ∨
        ((if j < i then 1 else 0 : ℤ) ≤ if swap a b j < swap a b i then 1 else 0) by
    simpa using h_pairs
  grind [one_pos]

/-- If `v u = 1`, every entry of the diagonal torus element with `-u⁻¹` at `a`, `u` at `b` and `1`
elsewhere has valuation `1`. -/
lemma v_mulSingle_neg_inv_mul_mulSingle_eq_one {u : Fˣ} (hu : v u.val = 1) (i : Fin N) :
    v ((Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u : Fin N → Fˣ) i).val = 1 := by
  aesop (add simp Pi.mulSingle_apply)

/-- The quadratic relation. Let `b = a + 1`, let `s` be the transposition of `a` and `b`, `q` the
order of the residue field, and `φ` a linear map invariant under `New.proIwahori`. Let `x` be fixed
by all `1 + r E_ba` with `r` integral. Let `φ (ρ(d) x) = c` for every diagonal `d` with `-u⁻¹` at
`a`, `u` at `b` and `1` elsewhere, where `v u = 1`. Then
`q φ (s (mean of x over New.proIwahori)) = φ (s x) + (q - 1) c`. -/
lemma quadratic_relation [CompactSpace 𝒪[F]] [IsSmoothRep ρ.ρ]
    (hab : a ⋖ b) (c : W) (hφ : ∀ k ∈ proIwahori, ∀ z : ρ, φ (ρ k z) = φ z)
    (hx : ∀ r : F, v r ≤ 1 → ρ (transvectionGL hab.ne' r) x = x)
    (hc : ∀ u : Fˣ, v u.val = 1 →
      φ (ρ (diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) x) = c) :
    Nat.card 𝓀[F] • φ (ρ (permGL (Equiv.swap a b)) (compactMean ρ.ρ proIwahori x)) =
      φ (ρ (permGL (Equiv.swap a b)) x) + (Nat.card 𝓀[F] - 1) • c := by
  classical
  -- Let `y = ∑ r, ρ (transvectionGL hab.ne (f r)) x`, with `f r` running over lifts of the residue
  -- field, and `τ` the matrix of the transposition. The mean of `y` is `q` times that of `x`, and
  -- `φ (ρ τ (ρ g y))` is the right side for every `g ∈ proIwahori`.
  choose f hf using (residue_surjective : ∀ r : 𝓀[F], ∃ f : 𝒪[F], residue 𝒪[F] f = r)
  set τ : GL (Fin N) F := permGL (swap a b) with hτ
  have h_term {w : F} (hw : v w ≤ 1) :
      φ (ρ (τ * transvectionGL hab.ne w) x) = if v w < 1 then φ (ρ τ x) else c := by
    rcases hw.lt_or_eq with hw_lt | hw_eq
    · -- Moved to the left of `τ`, `transvectionGL hab.ne w` lies in `proIwahori`.
      rw [ite_eq_left hw_lt, hτ, permGL_mul_transvectionGL, map_mul ρ.ρ, Module.End.mul_apply]
      exact hφ _ (transvectionGL_mem_proIwahori _ (.inl hw_lt)) _
    · -- Factor `τ (1 + w E_ab) = (1 + w⁻¹ E_ab) d (1 + w⁻¹ E_ba)`: the left factor lies in
      -- `proIwahori`, the right one fixes `x`, and `φ (ρ d x) = c`.
      have hw_unit : IsUnit w := isUnit_iff_ne_zero.mpr fun hw_zero ↦ by simp [hw_zero] at hw_eq
      lift w to Fˣ using hw_unit
      have hw_inv : v w.val⁻¹ ≤ 1 := by simp [hw_eq]
      rw [ite_eq_right hw_eq.not_lt, hτ, swap_mul_transvectionGL hab.ne w]
      simp only [map_mul ρ.ρ, Module.End.mul_apply, hx _ hw_inv,
        hφ _ (transvectionGL_mem_proIwahori hab.ne (.inr ⟨hw_inv, hab.lt⟩))]
      exact hc w hw_eq
  have h_tv (p q : F) :
      transvectionGL hab.ne p * transvectionGL hab.ne q = transvectionGL hab.ne (p + q) :=
    Units.ext (transvection_mul_transvection_same _ _ hab.ne p q)
  let y : ρ := ∑ r, ρ (transvectionGL hab.ne (f r)) x
  -- Each summand of `y` has the mean of `x`, as the transvections lie in `proIwahori`.
  have h_mean_term (r : 𝓀[F]) :
      compactMean ρ.ρ proIwahori (ρ (transvectionGL hab.ne (f r)) x) =
        compactMean ρ.ρ proIwahori x :=
    compactMean_apply (transvectionGL_mem_proIwahori hab.ne (.inr ⟨(f r).prop, hab.lt⟩)) x
  have h_mean : compactMean ρ.ρ proIwahori y = Nat.card 𝓀[F] • compactMean ρ.ρ proIwahori x := by
    simp [y, h_mean_term]
  have h_const (g : GL (Fin N) F) (hg : g ∈ proIwahori) :
      φ (ρ τ (ρ g y)) = φ (ρ τ x) + (Nat.card 𝓀[F] - 1) • c := by
    -- Modulo `proIwahori` on the left, `τ * g` is `τ * transvectionGL hab.ne (-z)`, which shifts
    -- `f r` to `f r - z`.
    obtain ⟨z, hk⟩ : ∃ z : 𝒪[F],
        MulAut.conj (permGL (Equiv.swap a b)) (g * transvectionGL hab.ne z.val) ∈ proIwahori :=
      exists_swap_conj_mem_proIwahori hab hg
    have h_shift (r : 𝓀[F]) :
        φ (ρ (τ * g * transvectionGL hab.ne (f r).val) x) =
          φ (ρ (τ * transvectionGL hab.ne (f r - z).val) x) := by
      have h_prod : τ * g * transvectionGL hab.ne (f r).val =
          MulAut.conj (permGL (Equiv.swap a b)) (g * transvectionGL hab.ne z.val) *
            (τ * transvectionGL hab.ne (f r - z).val) := by
        simp [τ, MulAut.conj_apply, mul_assoc, h_tv]
      rw [h_prod, map_mul ρ.ρ, Module.End.mul_apply, hφ _ hk]
    have h_lt_iff (r : 𝓀[F]) : v (f r - z).val < 1 ↔ r = residue 𝒪[F] z := by
      rw [← residue_eq_zero_iff_valuation_lt_one, map_sub, hf, sub_eq_zero]
    calc
      _ = ∑ r, φ (ρ (τ * g * transvectionGL hab.ne (f r).val) x) := by simp [y]
      _ = ∑ r, if v (f r - z).val < 1 then φ (ρ τ x) else c :=
        sum_congr rfl fun r _ ↦ (h_shift r).trans (h_term (f r - z).prop)
      -- Exactly one `r`, the residue of `z`, has `v (f r - z) < 1`.
      _ = ∑ r, if r = residue 𝒪[F] z then φ (ρ τ x) else c :=
        sum_congr rfl fun r _ ↦ if_congr (h_lt_iff r) rfl rfl
      _ = _ := by simp [sum_ite, filter_ne', card_filter]
  simpa [h_mean] using map_compactMean_of_const (φ ∘ₗ ρ τ) h_const

end New

/-!
## Injectivity of some U_t, and invariance properties of exponents

Some `U_t` with `t` strictly dominant is injective. For an exponent, the mean over `New.proIwahori`
in its defining identity can be dropped in two cases: at diagonal matrices of units
(`New.IsExponent.apply_diagGL_unit`) and at certain monomial translates
(`New.IsExponent.apply_diagGL_apply_diagGL_mul_permGL`).
-/

section IwahoriInjective

open WithZero Valued Finset Equiv OrderDual

namespace New

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰]
  {N : ℕ} {ϖ : Fˣ} (ρ : Rep ℂ (GL (Fin N) F)) [IsSmoothRep ρ.ρ] (hϖ : v ϖ.val = exp (-1))

/-- A diagonal matrix whose entries are units of the ring of integers conjugates every element of
`New.proIwahori` into `New.proIwahori`. -/
lemma diagGL_conj_mem_proIwahori_of_v_eq_one {t : Fin N → Fˣ} {k : GL (Fin N) F}
    (hk : k ∈ proIwahori) (ht : ∀ i : Fin N, v (t i).val = 1) :
    diagGL t * k * (diagGL t)⁻¹ ∈ proIwahori := by
  -- All entries of `t` have the same valuation, so every matrix is block triangular for it.
  exact diagGL_conj_mem_proIwahori hk fun i j hij ↦ by simp [ht] at hij

/-- Let `F` have a uniformiser `ϖ` (`v ϖ = exp (-1)`) and let `ρ` be a smooth representation of
`GL_N(F)`. For dominant diagonal `t`, `U_t = iwahoriHeckeHom ρ t` acts on the vectors fixed by the
pro-`p` Iwahori subgroup `New.proIwahori`: it applies `ρ (diagGL t)` and then takes the mean
`compactMean` over `proIwahori`. There is a strictly dominant `t` (the valuations `v (t i)`, written
multiplicatively, strictly increase) such that `U_t` is injective. It is a case of the Moy–Prasad
and Morris injectivity of fixed vectors into the Jacquet module. -/
lemma exists_iwahoriHeckeHom_injective [CompactSpace 𝒪[F]] (hϖ : v ϖ.val = exp (-1)) :
    ∃ t : Fin N → Fˣ, ∃ h : StrictMono fun i : Fin N ↦ v (t i).val,
      Function.Injective (iwahoriHeckeHom ρ ⟨t, h.monotone⟩) := by
  -- Take `t = ∏ a, s a`, where `s a` is `ϖ⁻¹` from the index `a` on and `1` before it.
  let s (a : Fin N) : dominantTorus (n := Fin N) (F := F) :=
    ⟨fun i ↦ if a ≤ i then ϖ⁻¹ else 1, by
      simp +decide [dominantTorus, Monotone, apply_ite, ite_apply, hϖ]
      lia⟩
  have h_strict : StrictMono fun i : Fin N ↦ v ((∏ a, s a).val i).val := by
    simp [StrictMono, prod_ite, filter_ge_eq_Iic, s, hϖ]
  -- The `U` with zero kernel form a submonoid, so it is enough that each `U (s a)` has zero kernel.
  suffices h_ker :
      ∀ (a : Fin N) (x : levelSpace ρ.ρ proIwahori), iwahoriHeckeHom ρ (s a) x = 0 → x = 0 by
    have h_mem : (∏ a, s a) ∈ (nonZeroSMulDivisors (Module.End ℂ (levelSpace ρ.ρ proIwahori))
        (levelSpace ρ.ρ proIwahori)).comap (iwahoriHeckeHom ρ) := prod_mem fun a _ ↦ h_ker a
    exact ⟨(∏ a, s a).val, h_strict, (injective_iff_map_eq_zero _).mpr h_mem⟩
  intro a x hx
  -- A cyclic permutation makes `s a` an element `n` that normalises `proIwahori`, so `proIwahori`
  -- fixes `y`.
  have hN : NeZero N := a.neZero
  let n : GL (Fin N) F := permGL (finCycle a)⁻¹ * diagGL (s a)
  let y : ρ := ρ n x
  have h_conj (k : GL (Fin N) F) (hk : k ∈ proIwahori) : n⁻¹ * k * n ∈ proIwahori := by
    refine mem_proIwahori_iff_blockParahoric.mpr
      -- The torus element, the permutation and the set are inferred from the goal.
      (conj_monomial_mem_blockParahoric _ _ _ (mem_proIwahori_iff_blockParahoric.mp hk) ?_)
    -- The valuation condition is an inequality between indicator functions on `Fin N`, which
    -- holds for every pair of indices.
    suffices h_ind : ∀ i j : Fin N,
        ((if a ≤ j then 1 else 0) + if j < i then 1 else 0 : ℤ) ≤
          (if a ≤ i then 1 else 0) + if j - a < i - a then 1 else 0 by
      simpa [s, apply_ite Units.val, apply_ite v, apply_ite log, hϖ] using
        fun i j : Fin N ↦ Or.inr (h_ind i j)
    fin_omega
  have hy : y ∈ levelSpace ρ.ρ proIwahori := by
    simpa [y, Representation.inv_apply_eq_iff] using fun k hk ↦ x.prop ⟨_, h_conj k hk⟩
  -- `U (s a) x = 0` says that `P` holds for the inverse of the cycle.
  let φ : Module.End ℂ ρ := compactMean ρ.ρ proIwahori
  let P (σ : Perm (Fin N)) : Prop := φ (ρ (permGL σ⁻¹) y) = 0
  have hx_zero : compactMean ρ.ρ proIwahori (ρ (diagGL (s a)) x) = 0 := congrArg Subtype.val hx
  have h_start : P (finCycle a)⁻¹ := by simpa [P, φ, y, n] using hx_zero
  -- The quadratic relation, with `c = 0`, carries `P` across a transposition that removes an
  -- inversion.
  have h_swap (σ : Perm (Fin N)) (i j : Fin N) (hij : i ⋖ j) (hσ : σ j < σ i) (hP : P σ) :
      P (σ * swap i j) := by
    let z : ρ := ρ (permGL σ⁻¹) y
    let w : Module.End ℂ ρ := ρ (permGL (swap i j))
    have hz : φ z = 0 := hP
    -- a diagonal matrix of units normalises `proIwahori`, so `z` may be replaced by its mean
    have h_diag (t : Fin N → Fˣ) (ht : ∀ i : Fin N, v (t i).val = 1) : φ (ρ (diagGL t) z) = 0 :=
      calc
        _ = φ (ρ (diagGL t) (φ z)) :=
          (map_compactMean_of_factor (fun _ ↦ compactMean_apply) fun k hk ↦
            ⟨k, diagGL_conj_mem_proIwahori_of_v_eq_one hk ht, by simp⟩).symm
        _ = 0 := by simp [hz]
    have h_quad : Nat.card 𝓀[F] • φ (w (φ z)) = φ (w z) + (Nat.card 𝓀[F] - 1) • 0 :=
      quadratic_relation hij 0 (fun _ ↦ compactMean_apply) (transvectionGL_apply_permGL_inv hy hσ)
        fun u hu ↦ h_diag _ (v_mulSingle_neg_inv_mul_mulSingle_eq_one hu)
    -- the left side vanishes by `hz`, so the first term on the right does
    simpa [P, w, z, hz, ← map_inv] using h_quad.symm
  -- Sorting (`exists_antitone_of_swap`) ends at the monotone permutation `σ = 1`, where `P` says
  -- `y = 0`; and `ρ n` is injective.
  obtain ⟨σ, hP, h_anti⟩ := exists_antitone_of_swap toDual P ⟨_, h_start⟩ h_swap
  have hσ_one : σ = 1 := (Perm.monotone_iff σ).mp (antitone_toDual_comp_iff.mp h_anti)
  -- `y` is fixed by `proIwahori`, so it equals its mean, which vanishes by `P 1`.
  have hy_zero : y = 0 := by simpa [P, φ, hσ_one, compactMean_eq_self _ hy] using hP
  exact Subtype.ext ((map_eq_zero_iff (ρ.ρ n) (ρ.ρ.apply_bijective n).injective).mp hy_zero)

variable [CompactSpace 𝒪[F]]

variable {ρ} {y z : ρ} {ξ : (Fin N → Fˣ) →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} {t : Fin N → Fˣ}
  {K : Subgroup (GL (Fin N) F)} {c : ℕ → ℕ}

/-! ### Exponents -/

/-- An exponent `l` (with character `ξ`) does not change under the mean over `New.proIwahori`:
this is its defining identity at `t = 1`. -/
lemma IsExponent.apply_compactMean (hl : IsExponent ρ ξ l) :
    l (compactMean ρ.ρ proIwahori z) = l z := by simpa using hl (one_mem _) z

/-- An exponent `l` (with character `ξ`) is invariant under `New.proIwahori`:
`l (ρ k z) = l z` for `k` in `New.proIwahori`. -/
lemma IsExponent.apply_proIwahori (hl : IsExponent ρ ξ l) (k : GL (Fin N) F) (hk : k ∈ proIwahori)
    (z : ρ) : l (ρ k z) = l z := by simp [← hl.apply_compactMean, hk]

/-- Let `l` be an exponent with character `ξ`, and let `t` be a diagonal element all of whose
entries are units of the ring of integers. Then `l (ρ(diag t) z) = ξ(t) · l z` for every vector `z`,
so the mean over `New.proIwahori` can be dropped. -/
lemma IsExponent.apply_diagGL_unit (hl : IsExponent ρ ξ l) (ht : ∀ a : Fin N, v (t a).val = 1)
    (z : ρ) : l (ρ (diagGL t) z) = ξ t * l z := by
  -- `t` is dominant and normalises `proIwahori`, so the mean in the eigen-equation `hl` can be
  -- dropped.
  rw [← hl (t := t) fun i j _ ↦ by simp [ht]]
  exact (map_compactMean_of_factor hl.apply_proIwahori fun k hk ↦
    ⟨k, diagGL_conj_mem_proIwahori_of_v_eq_one hk ht, by simp⟩).symm

/-- Let `ρ` be a smooth complex representation of `GL_N(F)`, and let `l` be an exponent with
character `ξ`: `l (ρ(t) (mean of z over New.proIwahori)) = ξ(t) l z` for all vectors `z` and all
dominant diagonal `t`. Let `y` be fixed by a subgroup `K` containing every `g` of
`blockParahoric c` (entries `g i j` in the maximal ideal whenever `c j < c i`) whose diagonal
entries are `≡ 1` mod the maximal ideal; let `σ` be a permutation, `s` a diagonal torus element
and `d` dominant, and suppose that for `σ b < σ a` either `v s_{σ b} ≤ v s_{σ a}`, or `c a ≤ c b`
and `v s_{σ b} ≤ v s_{σ a} · exp 1`. Then at `x = ρ(diagGL s · permGL σ) y` the mean over
`New.proIwahori` can be dropped: `l (ρ(diagGL d) x) = ξ(d) l x`. -/
lemma IsExponent.apply_diagGL_apply_diagGL_mul_permGL (hl : IsExponent ρ ξ l)
    (hy : y ∈ levelSpace ρ.ρ K)
    (hK : ∀ {g : GL (Fin N) F}, g ∈ blockParahoric c ∧ (∀ i : Fin N, v (g i i - 1) < 1) → g ∈ K)
    (σ : Perm (Fin N)) {d s : Fin N → Fˣ} (hd : d ∈ dominantTorus)
    (hs : ∀ a b : Fin N, σ b < σ a → v (s (σ b)).val ≤ v (s (σ a)).val ∨
      c a.val ≤ c b.val ∧ v (s (σ b)).val ≤ v (s (σ a)).val * exp 1) :
    l (ρ (diagGL d) (ρ (diagGL s * permGL σ) y)) = ξ d * l (ρ (diagGL s * permGL σ) y) := by
  -- Write `g ∈ proIwahori` as `u * (u⁻¹ * g)` with `u` upper unitriangular; `d` conjugates `u`
  -- into `proIwahori`, and the lower triangular `u⁻¹ * g` fixes `ρ (diagGL s * permGL σ) y`.
  rw [← hl hd]
  refine (map_compactMean_of_factor hl.apply_proIwahori fun g hg ↦ ?_).symm
  obtain ⟨u, hu, -, h_iw⟩ := exists_iwasawa_bruhat g
  obtain ⟨hu_iw, h_lower⟩ : u ∈ proIwahori ∧ ∀ i j : Fin N, i < j → (u⁻¹ * g) i j = 0 := h_iw hg
  have h_conj : (diagGL s * permGL σ)⁻¹ * (u⁻¹ * g) * (diagGL s * permGL σ) ∈ K := by
    rw [diagGL_mul_permGL]
    refine hK (conj_monomial_mem_blockParahoric _ σ _
      (mem_proIwahori_iff_blockParahoric.mp (mul_mem (inv_mem hu_iw) hg)) ?_)
    intro i j
    rcases lt_trichotomy (σ i) (σ j) with h_lt | h_eq | h_gt
    · -- above the diagonal the entry of the lower triangular `u⁻¹ * g` vanishes
      exact .inl (h_lower (σ i) (σ j) h_lt)
    · -- on the diagonal both sides of the inequality agree
      simp [σ.injective h_eq]
    · -- below the diagonal take `log` of the valuations in `hs` (they are nonzero)
      right
      rcases hs i j h_gt with h_le | ⟨h_c, h_le⟩
      · have h_log : log (v (s (σ j)).val) ≤ log (v (s (σ i)).val) :=
          (log_le_log (by simp) (by simp)).mpr h_le
        grind [id_eq]
      · have h_log : log (v (s (σ j)).val) ≤ log (v (s (σ i)).val) + 1 := by
          simpa [log_mul] using (log_le_log (by simp) (by simp)).mpr h_le
        grind [id_eq]
  have h_fix : ρ (u⁻¹ * g) (ρ (diagGL s * permGL σ) y) = ρ (diagGL s * permGL σ) y := by
    simpa [Representation.inv_apply_eq_iff] using hy ⟨_, h_conj⟩
  exact ⟨u, conj_unitriangular_mem_proIwahori hd ⟨hu, hu_iw⟩, h_fix⟩

/-- The value of an exponent `l` of character `ξ` on monomial translates. Let `y` be fixed by a
subgroup `K` that contains the elements of the parahoric of level function `c` (integral `g` with
`v (g i j) < 1` whenever `c j < c i`) with diagonal entries `≡ 1`. Suppose that for `σ b < σ a`
either `v t_{σ b} ≤ v t_{σ a}`, or `c a ≤ c b` and `v t_{σ b} ≤ v t_{σ a} · exp 1`. Then
`l (ρ(t) ρ(σ) y) = ξ(t) l (ρ(σ) y)`. Here `ϖ` is a uniformiser (`hϖ`). -/
lemma IsExponent.apply_monomial_translate (hϖ : v ϖ.val = exp (-1)) {y : ρ}
    {ξ : (Fin N → Fˣ) →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} {t : Fin N → Fˣ} {K : Subgroup (GL (Fin N) F)}
    {c : ℕ → ℕ} (hl : IsExponent ρ ξ l) (hy : y ∈ levelSpace ρ.ρ K)
    (hK : ∀ {g : GL (Fin N) F}, g ∈ blockParahoric c ∧ (∀ i : Fin N, v (g i i - 1) < 1) → g ∈ K)
    (σ : Perm (Fin N))
    (ht : ∀ a b : Fin N, σ b < σ a → v (t (σ b)).val ≤ v (t (σ a)).val ∨
      c a.val ≤ c b.val ∧ v (t (σ b)).val ≤ v (t (σ a)).val * exp 1) :
    l (ρ (diagGL t * permGL σ) y) = ξ t * l (ρ (permGL σ) y) := by
  -- Choose `k` with `t₀ ^ k * t` dominant, `t₀` strictly dominant. Drop the mean at
  -- `(d, s) = (t₀ ^ k, t)` and at `(t₀ ^ k * t, 1)`: the left sides agree; cancel `ξ (t₀ ^ k)`.
  let t₀ : Fin N → Fˣ := fun i ↦ ϖ⁻¹ ^ (i : ℕ)
  have ht₀ : StrictMono fun i : Fin N ↦ v (t₀ i).val := fun i j hij ↦ by simpa [t₀, hϖ] using hij
  obtain ⟨k, hk⟩ := (eventually_pow_mul_mem_dominantTorus ht₀ t).exists
  refine mul_left_cancel₀ (ξ (t₀ ^ k)).ne_zero ?_
  calc ξ (t₀ ^ k) * l (ρ (diagGL t * permGL σ) y)
      = l (ρ (diagGL (t₀ ^ k)) (ρ (diagGL t * permGL σ) y)) :=
        (hl.apply_diagGL_apply_diagGL_mul_permGL hy hK σ (pow_mem ht₀.monotone k) ht).symm
    _ = l (ρ (diagGL (t₀ ^ k * t)) (ρ (diagGL 1 * permGL σ) y)) := by simp
    _ = ξ (t₀ ^ k * t) * l (ρ (diagGL 1 * permGL σ) y) :=
        hl.apply_diagGL_apply_diagGL_mul_permGL hy hK σ hk fun a b _ ↦ .inl le_rfl
    _ = ξ (t₀ ^ k) * (ξ t * l (ρ (permGL σ) y)) := by simp [mul_assoc]

end New

end IwahoriInjective

end GrhPort3

-- Lib.LocalGL.Iwahori.HeckeDegrees
section GrhPort4

/-!
# Iwahori degrees, partial Hecke sums and Satake's formula

Let `F` be the completion at `w`, with ring of integers `𝒪`, uniformiser `ϖ` and residue field of
order `q`, and let `K0 = New.proIwahori` be the pro-`p` Iwahori subgroup of `GL_N(𝒪)`. An exponent
is a linear form that is an eigenform for the torus character
`New.torusChar θ = ∏ θ_i(t_i) |t_i| ^ (N - 1 - i)`. This file computes the Hecke operator of a
dominant double coset `K0 t K0` on `K0`-fixed vectors by counting its cosets. It defines partial
Hecke operators as sums over the `g` in `New.basicDoubleCoset` (`ϖ 𝒪^N ⊆ g 𝒪^N ⊆ 𝒪^N`,
colength `j`) whose lattice contains the first `r` basis vectors. A count of hyperplanes over the
residue field relates `r` and `r + 1` and gives Satake's formula for the eigenvalue on an exponent.
It also proves a duality of lattices for these operators.

## Main definitions and results

* `New.heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul`: the operator of a dominant double coset
  `K t K` (`K = proIwahori`) on `K`-fixed vectors, through the number `New.iwahoriDegree t` of its
  cosets.
* `New.partialCosets`, `New.partialHecke`: the lattices that contain the first `r` basis vectors,
  and the sum over them. It is the `j`-th Hecke operator for `r = 0`, and `0` for `r = N`, `0 < j`.
* `New.echelonRows`, `New.card_echelonRows_mem_residueKer`: the rows `(0, …, 0, 1, *, …, *)` over
  the residue field, and how many of them kill a lattice.
* `New.partialHecke_hyperplane_count`: a count of hyperplanes that relates `r` and `r + 1`.
* `New.IsExponent.apply_partialHecke`: Satake's formula for the eigenvalue on an exponent, by
  descent in `r`.

Notions from other files:
* `New.dominantTorus`: The diagonal t with `v (t i) ≤ v (t j)` for i ≤ j.
* `New.blockParahoric`: For a level function b on the indices, the g in GL_N(𝒪) with g_ij in the
  maximal ideal whenever b(j) < b(i).
* `New.IsExponent`: For a character ξ of the torus, the linear form l satisfies l(ρ(t) · mean of x
  over K0) = ξ(t) l(x) for all x and all dominant t.
* `New.heckeCoset`: The Hecke operator of the double coset KgK: the sum of ρ(h) over chosen
  representatives h of the cosets hK in KgK.
* `New.compactMean`: The mean of ρ(h)x over h in a compact subgroup H, for a smooth ρ.

## Relation to the literature

Known; see `Lib.LocalGL.Iwahori.SphericalExponents` for sources.
-/

noncomputable section

section HeckeCounts

open Matrix Module WithZero Valued Finset DoubleCoset Ideal Pi Fin Quotient Nat
  Function.HasFiniteSupport

namespace New

variable {E V : Type*} [Field E] [NumberField E] {w : FinPlace E} [AddCommGroup V] [Module ℂ V]
  {N j : ℕ} {ρ : Representation ℂ (GL (Fin N) (LocField w)) V} {ϖ : (LocField w)ˣ}
  {g k : GL (Fin N) (LocField w)} {m : ℕ} {x : V} (r : Fin N)

/-! ### Double cosets of the pro-`p` Iwahori subgroup -/

attribute [-simp] WithZero.inv_exp
attribute [local simp] WithZero.exp_neg

/-- The product of `‖t j / t i‖` over the pairs `i < j`. For dominant `t` it is the number of
cosets in `K0 t K0 / K0`, the factor in `New.heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul`. -/
@[simp]
def iwahoriDegree (t : Fin N → (LocField w)ˣ) : ℂ :=
  ∏ p : Fin N × Fin N with p.1 < p.2, ‖(t p.2 / t p.1).1‖

/-- Multiplying on the left by an upper unitriangular `u` keeps the difference of the entries
`(i, l)` of two matrices whose columns `l` agree below row `i`. -/
lemma mul_apply_sub_mul_apply_of_unitriangular {u : GL (Fin N) (LocField w)}
    (hu : u ∈ unitriangular id (LocField w)) {A B : Matrix (Fin N) (Fin N) (LocField w)}
    {i l : Fin N} (h_below : ∀ a : Fin N, i < a → A a l = B a l) :
    (u.val * A) i l - (u.val * B) i l = A i l - B i l := by
  have h_entry (a : Fin N) (ha : a ≤ i) :
      u.val i a = (1 : Matrix (Fin N) (Fin N) (LocField w)) i a :=
    mem_agreeWithOneOn.mp hu i a ha
  rw [Matrix.mul_apply, Matrix.mul_apply, ← sum_sub_distrib, sum_eq_single i _ (by simp)]
  · simp [h_entry i le_rfl]
  · intro a _ ha
    obtain ha | ha := ha.lt_or_gt
    · simp [h_entry a ha.le, ha.ne']
    · simp [h_below a ha]

/-- Let `t` be a torus element and `x` be fixed by `K = proIwahori`. If the `r c * t`, for `c` in a
finite type `C` and `r c ∈ K`, represent each coset of `K t K / K` exactly once, then the operator
of the double coset `K t K` sends `x` to `#C` times the mean over `K` of `ρ t x`. -/
private lemma heckeFun_iwahoriDoubleCoset_eq_card_smul [IsSmoothRep ρ] {t : Fin N → (LocField w)ˣ}
    {C : Type*} [Fintype C] {r : C → GL (Fin N) (LocField w)} (hr_mem : ∀ c : C, r c ∈ proIwahori)
    (h_unique : ∀ k ∈ proIwahori, ∃! c : C, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori)
    (hx : x ∈ levelSpace ρ proIwahori) :
    heckeFun ρ proIwahori ((iwahoriDoubleCoset t).indicator 1) x =
      (Fintype.card C : ℂ) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  set f : GL (Fin N) (LocField w) → ℂ := (iwahoriDoubleCoset t).indicator 1
  have hf : IsHeckeFunction proIwahori f := isHeckeFunction_doubleCoset isOpen_proIwahori (diagGL t)
  -- The `r c * t` represent the cosets of the double coset, each once.
  have h_distinct : Set.InjOn
      (fun c ↦ (↑(r c * diagGL t) : GL (Fin N) (LocField w) ⧸ proIwahori)) (univ : Finset C) :=
    fun c _ d _ hcd ↦
      (h_unique (r c) (hr_mem c)).unique (by simp [one_mem]) (QuotientGroup.eq.mp hcd)
  have h_cover (g : GL (Fin N) (LocField w)) (hg : f g ≠ 0) :
      ∃ c ∈ (univ : Finset C), (↑(r c * diagGL t) : GL (Fin N) (LocField w) ⧸ proIwahori) = g := by
    obtain ⟨k, hk, l, hl, rfl⟩ : ∃ k ∈ proIwahori, ∃ l ∈ proIwahori, g = k * diagGL t * l :=
      mem_doubleCoset.mp (Set.mem_of_indicator_ne_zero hg)
    obtain ⟨c, hc, -⟩ := h_unique k hk
    exact ⟨c, mem_univ c,
      (QuotientGroup.eq.mpr hc).symm.trans (QuotientGroup.mk_mul_of_mem _ hl).symm⟩
  have hf_one (c : C) : f (r c * diagGL t) = 1 :=
    Set.indicator_of_mem (mem_doubleCoset.mpr ⟨r c, hr_mem c, 1, one_mem _, (mul_one _).symm⟩) 1
  have h_sum : heckeFun ρ proIwahori f x = ∑ c : C, ρ (r c) (ρ (diagGL t) x) := by
    rw [(heckeFun_eq_sum (fun g k ↦ (hf.right g k.val k.prop).left) hx h_distinct h_cover).2]
    simp [hf_one]
  -- The left side is fixed by `K`, so it equals its mean.
  calc heckeFun ρ proIwahori f x
      = compactMean ρ proIwahori (heckeFun ρ proIwahori f x) :=
        (compactMean_eq_self _ (hf.heckeFun_mem hx)).symm
    _ = ∑ _c : C, compactMean ρ proIwahori (ρ (diagGL t) x) := by
        simp [h_sum, map_sum, compactMean_apply (hr_mem _)]
    _ = (Fintype.card C : ℂ) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
        simp [Nat.cast_smul_eq_nsmul]

/-- For dominant `t` and `i ≤ j`, the quotient `t i / t j` is integral. -/
private lemma coe_div_mem_integer_of_mem_dominantTorus {t : Fin N → (LocField w)ˣ}
    (ht : t ∈ dominantTorus) {i j : Fin N} (hij : i ≤ j) : (t i / t j).val ∈ 𝒪[LocField w] := by
  simp [v.mem_integer_iff, ht hij, div_le_one_of_le₀]

/-- For dominant `t`, the families `c` of classes `c (i, j)` in `𝒪 / (t i / t j)`, over the pairs
`i < j`. -/
private abbrev UnitriangularClasses (t : Fin N → (LocField w)ˣ) (ht : t ∈ dominantTorus) : Type _ :=
  ∀ p : {p : Fin N × Fin N // p.fst < p.snd}, 𝒪[LocField w] ⧸
    span {(⟨(t p.val.fst / t p.val.snd).val,
      coe_div_mem_integer_of_mem_dominantTorus ht p.property.le⟩ : 𝒪[LocField w])}

/-- The upper unitriangular integral matrix whose entries above the diagonal are representatives of
the classes `c`. -/
private def unitriangularOfClasses {t : Fin N → (LocField w)ˣ} {ht : t ∈ dominantTorus}
    (c : UnitriangularClasses t ht) : Matrix (Fin N) (Fin N) (LocField w) :=
  of fun i j ↦ (if h : i < j then (c ⟨(i, j), h⟩).out else diagonal 1 i j : 𝒪[LocField w]).val

/-- Let `t` be dominant, and let `r c ∈ K = proIwahori` have the matrix `unitriangularOfClasses c`
for each family `c` of classes. Then for each `k ∈ K` exactly one `c` has `(k t)⁻¹ (r c t) ∈ K`: the
cosets `r c * t * K` are those of the double coset `K t K`, each once. -/
private lemma existsUnique_inv_mul_mem_proIwahori {t : Fin N → (LocField w)ˣ}
    (ht : t ∈ dominantTorus) [Finite (UnitriangularClasses t ht)]
    {r : UnitriangularClasses t ht → GL (Fin N) (LocField w)}
    (hr_mem : ∀ c : UnitriangularClasses t ht, r c ∈ proIwahori)
    (hr : ∀ c : UnitriangularClasses t ht, (r c).val = unitriangularOfClasses c)
    (hr_tri : ∀ c : UnitriangularClasses t ht, r c ∈ unitriangular id (LocField w))
    {k : GL (Fin N) (LocField w)} (hk : k ∈ proIwahori) :
    ∃! c : UnitriangularClasses t ht, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori := by
  -- Replace `k` by an upper unitriangular `u` with `k t K = u t K`, and let `Ψ c` be the classes
  -- of the entries of `u⁻¹ * r c` above the diagonal.
  obtain ⟨u, ⟨hu_tri, hu_mem⟩, huk⟩ : ∃ u ∈ unitriangular id (LocField w) ⊓ proIwahori,
      (diagGL t)⁻¹ * (u⁻¹ * k) * diagGL t ∈ proIwahori :=
    exists_unipotent_conj_mem_proIwahori ht hk
  have h_entry_int (c : UnitriangularClasses t ht) (p : {p : Fin N × Fin N // p.fst < p.snd}) :
      (u⁻¹ * r c).val p.val.fst p.val.snd ∈ 𝒪[LocField w] :=
    (mem_proIwahori.mp (proIwahori.mul_mem (inv_mem hu_mem) (hr_mem c))).left _ _
  let Ψ (c : UnitriangularClasses t ht) : UnitriangularClasses t ht := fun p ↦
    Ideal.Quotient.mk _ ⟨(u⁻¹ * r c).val p.val.fst p.val.snd, h_entry_int c p⟩
  have h_iff (c : UnitriangularClasses t ht) :
      (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori ↔ Ψ c = 0 := by
    have h_conj_tri : (diagGL t)⁻¹ * (u⁻¹ * r c * diagGL t) ∈ unitriangular id (LocField w) := by
      rw [← mul_assoc]
      exact conj_mem_unitriangular (blockTriangular_diagonal _)
        (mul_mem (inv_mem hu_tri) (hr_tri c))
    rw [← mul_mem_cancel_left huk]
    -- Conjugation by `t` divides the entry `(i, j)` by `t i / t j`.
    simp only [mul_assoc, _root_.mul_inv_rev, mul_inv_cancel_left]
    rw [← mul_assoc u⁻¹, mem_proIwahori_iff_of_unitriangular h_conj_tri]
    simp [Ψ, UnitriangularClasses, funext_iff, Quotient.eq_zero_iff_dvd, diagGL, inv_mul_le_iff₀,
      le_div_iff₀, zero_lt_iff, (Valuation.integer.integers v).dvd_iff_le,
      Algebra.algebraMap_ofSubsemiring_apply]
  -- `Ψ` is injective: in each column compare the entries from the bottom up.
  have h_inj : Ψ.Injective := by
    refine fun c d hcd ↦ funext fun ⟨(i, j), hij⟩ ↦ ?_
    induction i using WellFoundedGT.induction with | ind i ih =>
    have h_below (a : Fin N) (ha : i < a) : (r c).val a j = (r d).val a j := by
      by_cases haj : a < j
      · simp [hr, unitriangularOfClasses, haj, ih a ha haj]
      · simp [hr, unitriangularOfClasses, haj]
    have h_sub : (r c).val i j - (r d).val i j = (u⁻¹ * r c).val i j - (u⁻¹ * r d).val i j :=
      (mul_apply_sub_mul_apply_of_unitriangular (inv_mem hu_tri) h_below).symm
    -- The representatives of `c` and `d` at `(i, j)` differ by the difference of the entries of
    -- `u⁻¹ * r c` and `u⁻¹ * r d`, which lies in the ideal as `Ψ c = Ψ d`.
    have h_out : (c ⟨(i, j), hij⟩).out - (d ⟨(i, j), hij⟩).out =
        ⟨(u⁻¹ * r c).val i j, h_entry_int c ⟨(i, j), hij⟩⟩ -
          ⟨(u⁻¹ * r d).val i j, h_entry_int d ⟨(i, j), hij⟩⟩ := by
      apply Subtype.ext
      simpa [hr, unitriangularOfClasses, show i < j from hij] using h_sub
    refine Quotient.out_equiv_out.mp ((Submodule.quotientRel_def _).mpr ?_)
    rw [h_out]
    exact Ideal.Quotient.eq.mp (congrFun hcd ⟨(i, j), hij⟩)
  exact (existsUnique_congr h_iff).mpr (h_inj.bijective_of_finite.existsUnique 0)

/-- Let `K = proIwahori` be the pro-`p` Iwahori subgroup (upper unitriangular modulo the maximal
ideal), `ρ` smooth, and `t` dominant (`v (t i) ≤ v (t j)` for `i ≤ j`). Then for `x` fixed by `K`,
the Hecke operator of the indicator of the double coset `K diag(t) K` sends `x` to `iwahoriDegree t`
times the mean over `K` of `ρ (diag t) x`. Here `iwahoriDegree t` is the product of `‖t j / t i‖`
over `i < j`, the number of cosets in `K t K / K`. -/
@[simp↓] lemma heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul [IsSmoothRep ρ]
    {t : Fin N → (LocField w)ˣ} (ht : t ∈ dominantTorus) (hx : x ∈ levelSpace ρ proIwahori) :
    heckeFun ρ proIwahori ((iwahoriDoubleCoset t).indicator 1) x =
      iwahoriDegree t • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  -- The cosets in `K t K / K` are those of `r c * t`, where `r c` is upper unitriangular with
  -- entries `(i, j)` running over `𝒪 / (t i / t j)`. There are `iwahoriDegree t` of them, and each
  -- contributes the same vector after the mean over `K`.
  let C : Type _ := UnitriangularClasses t ht
  have h_card : iwahoriDegree t = (Nat.card C : ℝ) := by
    -- `𝒪 / (a)` has `‖a‖⁻¹` elements.
    rw [Nat.card_pi, Nat.cast_prod]
    -- `↓` makes both rewrites fire before their subterms are simplified.
    simp [↓genIndex_eq_inv_norm, ↓← genIndex_eq_card (isOpen_integer _) (isCompact_LocInt _),
      prod_subtype _ mem_filter_univ]
  have h_card_ne : Nat.card C ≠ 0 := by
    have h_degree_ne : iwahoriDegree t ≠ 0 := by simp [prod_eq_zero_iff]
    rw [h_card] at h_degree_ne
    exact_mod_cast h_degree_ne
  have : Finite C := Nat.finite_of_card_ne_zero h_card_ne
  let : Fintype C := Fintype.ofFinite C
  -- An element `r c` of `K` with the matrix `unitriangularOfClasses c`.
  have hM_tri (c : C) : (∀ i j : Fin N, j < i → v (unitriangularOfClasses c i j) < 1) ∧
      ∀ i : Fin N, v (unitriangularOfClasses c i i - 1) < 1 := by
    simp +contextual [unitriangularOfClasses, lt_asymm, ne_of_gt]
  have h_lift (c : C) : ∃ g ∈ proIwahori, g.val = unitriangularOfClasses c :=
    exists_proIwahori_coe_eq (unitriangularOfClasses c)
      (fun i j ↦ (if h : i < j then (c ⟨(i, j), h⟩).out else diagonal 1 i j : 𝒪[LocField w]).2)
      (hM_tri c)
  choose r hr_mem hr using h_lift
  have hr_tri (c : C) : r c ∈ unitriangular id (LocField w) := by
    simp +contextual [hr, unitriangularOfClasses, not_lt_of_ge, apply_ite, Matrix.one_apply]
  have h_unique (k : GL (Fin N) (LocField w)) (hk : k ∈ proIwahori) :
      ∃! c : C, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori :=
    existsUnique_inv_mul_mem_proIwahori ht hr_mem hr hr_tri hk
  rw [heckeFun_iwahoriDoubleCoset_eq_card_smul hr_mem h_unique hx, h_card,
    Fintype.card_eq_nat_card, Complex.ofReal_natCast]

lemma coe_normAbsChar_locField (x : (LocField w)ˣ) : (normAbsChar x).val = ‖x.val‖ := by
  simp [normAbsChar, norm_locField_eq_q_zpow, ← card_ResField,
    show Nat.card 𝓀[LocField w] = Nat.card (ResField w) from rfl]

/-- For `N ≥ 1` and a uniformiser `ϖ` (`hϖ`), write `t = (ϖ, 1, …, 1)` and `K0 = proIwahori`.
Then (a) `t` is dominant; (b) on `K0`-fixed vectors the Hecke operator of `K0 t K0` is
`q ^ (N - 1)` times the mean over `K0` of `ρ t`, where `q` is the order of the residue field. -/
lemma heckeCoset_mulSingle_zero_eq (hϖ : v ϖ.val = exp (-1)) {x : V} [IsSmoothRep ρ] [NeZero N]
    (hx : x ∈ levelSpace ρ proIwahori) :
    let t : Fin N → (LocField w)ˣ := mulSingle 0 ϖ
    t ∈ dominantTorus ∧
    heckeCoset ρ proIwahori (diagGL t) x =
      (w.q : ℂ) ^ (N - 1) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  intro t
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  have h_dom : t ∈ dominantTorus := by
    simp +decide [t, dominantTorus, Monotone, hϖ, Fin.forall_fin_succ]
  -- Only the pairs `(0, j)` with `0 < j` contribute to the degree, each the factor `‖ϖ⁻¹‖ = q`.
  have h_deg : iwahoriDegree t = (w.q : ℂ) ^ n := by
    simp +decide [t, hϖ, norm_locField_eq_q_zpow, prod_filter, Fintype.prod_prod_type,
      Fin.prod_univ_succ]
  refine ⟨h_dom, ?_⟩
  rw [heckeCoset, heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul h_dom hx, h_deg,
    Nat.add_sub_cancel]

/-! ### Lattices that contain the first basis vectors -/

/-- The `g` in `New.basicDoubleCoset` (colength `j`) whose lattice `g 𝒪^N` contains the first `r`
basis vectors, that is, the first `r` columns of `g⁻¹` are integral. -/
def partialCosets (r j : ℕ) : Set (GL (Fin N) (LocField w)) :=
  {g ∈ basicDoubleCoset (Fin N) w j | ∀ b a : Fin N, b.val < r → v (g⁻¹ a b) ≤ 1}

/-- The sum of `ρ g` over the cosets `g localIntGL` in `New.partialCosets r j`, one for each such
lattice. -/
def partialHecke (ρ : Representation ℂ (GL (Fin N) (LocField w)) V) (r j : ℕ) : End ℂ V :=
  heckeFun ρ (localIntGL (Fin N) w) ((partialCosets r j).indicator 1)

/-- `partialCosets m j` is the set of `g` in the basic double coset of colength `j` whose lattice
`g 𝒪^N` contains the first `m` standard basis vectors. This set is (a) invariant under left
multiplication by the parahoric subgroup `blockParahoric (fun i ↦ i + 1 - m)`, whose first block has
size `m` and all others size `1`, and (b) invariant under right multiplication by `GL N (𝒪)`
(`localIntGL`). -/
@[simp]
lemma mul_mem_partialCosets_iff :
    -- (a)
    (k ∈ blockParahoric (fun i : ℕ ↦ i + 1 - m) →
     (k * g ∈ partialCosets m j ↔ g ∈ partialCosets m j)) ∧
    -- (b)
    (k ∈ localIntGL (Fin N) w → (g * k ∈ partialCosets m j ↔ g ∈ partialCosets m j)) := by
  -- Prove stability; for `k` and for `k⁻¹` it gives both directions of each equivalence.
  have h_mul_mul_mem (g k l : GL (Fin N) (LocField w)) (hl : l ∈ localIntGL (Fin N) w)
      (hk : k ∈ blockParahoric fun i ↦ i + 1 - m) (hg : g ∈ partialCosets m j) :
      k * g * l ∈ partialCosets m j := by
    obtain ⟨hg_basic, hg_cols⟩ := hg
    obtain ⟨hk_int, -⟩ := mem_blockParahoric.mp hk
    refine ⟨mul_mul_mem_basicDoubleCoset hg_basic hk_int hl, fun b a hb ↦ ?_⟩
    -- Every term of the entry `(i, b)` of `g⁻¹ * k⁻¹` is integral, for a column `b < m`.
    have h_term (i c : Fin N) : v (g⁻¹ i c) * v (k⁻¹ c b) ≤ 1 := by
      by_cases hc : c.val < m
      · exact mul_le_one' (hg_cols c i hc) (hk_int.isIntMatrix_inv c b)
      · -- Here `v (g⁻¹ i c) ≤ exp 1` only, but `k⁻¹ c b` lies in the maximal ideal as `b < m ≤ c`.
        have h_small : v (k⁻¹ c b) < 1 := (mem_blockParahoric.mp (inv_mem hk)).2 c b (by lia)
        obtain ⟨-, hg_inv_le, -⟩ := hg_basic
        grw [hg_inv_le]
        simpa [← lt_mul_exp_iff_le] using h_small
    -- `(k * g * l)⁻¹ = l⁻¹ * (g⁻¹ * k⁻¹)` and `l⁻¹` is integral.
    exact 𝒪[LocField w].sum_mem fun i _ ↦ mul_mem (hl.isIntMatrix_inv a i)
      (v.map_sum_le fun c _ ↦ (map_mul v _ _).trans_le (h_term i c))
  refine ⟨fun hk ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun hk ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · simpa using h_mul_mul_mem (k * g) k⁻¹ 1 (one_mem _) (inv_mem hk) h
  · simpa using h_mul_mul_mem g k 1 (one_mem _) hk h
  · simpa using h_mul_mul_mem (g * k) 1 k⁻¹ (inv_mem hk) (one_mem _) h
  · simpa using h_mul_mul_mem g 1 k hk (one_mem _) h

lemma hasFiniteCosets_partialCosets :
    HasFiniteCosets (A := ℂ) (localIntGL (Fin N) w) ((partialCosets m j).indicator 1) := by
  have h_sub : partialCosets m j ⊆ basicDoubleCoset (Fin N) w j := Set.sep_subset _ _
  refine (isHeckeFunction_basicDoubleCoset (A := ℂ) j).left.subset ?_
  -- The indicator of the smaller set vanishes wherever that of the larger one does.
  simpa using fun g hg ↦ h_sub hg

/-- For `r = 0` the condition on basis vectors is empty, and `New.partialHecke ρ 0 j` is the `j`-th
Hecke operator `New.heckeGL ρ j`. -/
lemma partialHecke_zero_eq_heckeGL : partialHecke ρ 0 j = heckeGL ρ j := by
  simp [partialHecke, partialCosets, heckeGL]

/-- No lattice of positive colength contains all `N` basis vectors, so
`New.partialHecke ρ N (j + 1)` is `0`. -/
@[simp]
lemma partialHecke_top_eq_zero : partialHecke ρ N (j + 1) = 0 := by
  -- `partialCosets N (j + 1)` is empty: `g` and `g⁻¹` integral force `v (det g) = 1`.
  have h_empty (g : GL (Fin N) (LocField w)) : g ∉ partialCosets N (j + 1) := by
    rintro ⟨⟨h_int, -, h_det⟩, h_inv⟩
    have hg : g ∈ localIntGL (Fin N) w := mem_intGL.mpr ⟨h_int, fun a b ↦ h_inv b a b.isLt⟩
    have h_exp_ne : (exp (-↑(j + 1)) : ℤᵐ⁰) ≠ 1 := fun h_eq ↦ nomatch h_eq
    exact h_exp_ne (h_det.symm.trans (mem_intGL_iff_det.mp hg).2)
  simp [partialHecke, heckeFun, h_empty]

/-- Dividing row `r` by the uniformiser `ϖ` (`hϖ`): the product lies in `partialCosets (r + 1) j`
iff `g` lies in `partialCosets r (j + 1)` and row `r` of `g` vanishes modulo `ϖ`. -/
lemma inv_mul_mem_partialCosets_iff (hϖ : v ϖ.val = exp (-1)) (r : Fin N)
    (g : GL (Fin N) (LocField w)) :
    (diagGL (mulSingle r ϖ))⁻¹ * g ∈ partialCosets (r + 1) j ↔
      g ∈ partialCosets r (j + 1) ∧ g.val.map residueOrZero r = 0 := by
  simp [partialCosets, basicDoubleCoset, diagGL, apply_ite, funext_iff, hϖ, field,
    ← @lt_mul_exp_iff_le (exp 1 * _), mulSingle_apply, ite_apply, -coe_units_inv]
  -- Row `r` of the product is row `r` of `g` divided by `ϖ`: it is integral iff row `r` of `g` lies
  -- in the maximal ideal. Column `r` of the inverse gains the factor `ϖ`, the determinant `ϖ⁻¹`.
  have h_exp : (exp 1 : ℤᵐ⁰) ≤ exp 2 := exp_le_exp.mpr (by norm_num)
  grind

/-- Let `g` lie in `basicDoubleCoset (Fin N) w j`. The lattice of `g` contains the first `m` basis
vectors iff the rows that kill `g` modulo the maximal ideal vanish at the indices below `m`. -/
lemma mem_partialCosets_iff_residueKer (hg : g ∈ basicDoubleCoset (Fin N) w j) :
    g ∈ partialCosets m j ↔
      ∀ u ∈ residueKer (transposeGL g).val, ∀ i : Fin N, i.val < m → u i = 0 := by
  -- For integral `z`, `z * (gᵀ)⁻¹` is integral iff the kernel of `gᵀ` modulo the maximal ideal lies
  -- in that of `z`; take for `z` the projection to the first `m` coordinates.
  let z : Matrix (Fin N) (Fin N) (LocField w) := diagonal fun i ↦ if i.val < m then 1 else 0
  have h_integral_iff : (∀ a b : Fin N, v ((z * (transposeGL g)⁻¹.val) a b) ≤ 1) ↔
      (∀ a b : Fin N, v (z a b) ≤ 1) ∧ residueKer (transposeGL g).val ≤ residueKer z :=
    v_mul_inv_le_one_iff (transposeGL_mem_basicDoubleCoset.mpr hg)
  simpa [z, partialCosets, hg, IsConcreteLE.le_iff, funext_iff, mulVec_diagonal, apply_ite,
    diagonal_apply, ite_apply, ← transpose_nonsing_inv] using h_integral_iff

/-- The rows `(0, …, 0, 1, *, …, *)` over the residue field, with the entry `1` at the index `r`. -/
def echelonRows : Finset (Fin N → ResField w) :=
  Fintype.piFinset fun i ↦
    if r < i then @univ (ResField w) (.ofFinite (ResField w)) else {if r = i then 1 else 0}

/-- The rows of `echelonRows r` are those with entry `1` at `r` and `0` before it. -/
lemma mem_echelonRows {u : Fin N → ResField w} :
    u ∈ echelonRows r ↔ u r = 1 ∧ ∀ i < r, u i = 0 := by
  simp only [echelonRows, Fintype.mem_piFinset]
  refine ⟨fun hu ↦ ⟨?_, fun i hi ↦ ?_⟩, fun ⟨h_one, h_zero⟩ i ↦ ?_⟩
  · simpa using hu r
  · simpa [hi.asymm, hi.ne'] using hu i
  · obtain hi | rfl | hi := lt_trichotomy i r
    · simp [hi.asymm, hi.ne', h_zero i hi]
    · simp [h_one]
    · simp [hi]

/-- There are `q ^ (N - 1 - r)` rows `(0, …, 0, 1, *, …, *)` with the entry `1` at `r`, where `q` is
the order of the residue field. -/
lemma card_echelonRows : #(echelonRows (w := w) r) = w.q ^ r.rev.val := by
  simp [echelonRows, apply_ite card, prod_ite, card_ResField, filter_lt_eq_Ioi,
    tsub_add_eq_tsub_tsub_swap, Fintype.card_eq_nat_card]

open scoped Classical in
/-- Let `g` lie in `partialCosets r (j + 1)`: it is in the basic double coset of colength `j + 1`
and its lattice `g 𝒪^N` contains the first `r` standard basis vectors. Consider the rows `u` in
`echelonRows r` over the residue field, which are `(0, …, 0, 1, *, …, *)` with the `1` at index `r`.
The number of such `u` in the kernel of the transpose of `g` reduced modulo the maximal ideal is `0`
if `g` also lies in `partialCosets (r + 1) (j + 1)`, and `q ^ j` otherwise, where `q` is the order
of the residue field. -/
lemma card_echelonRows_mem_residueKer (hg : g ∈ partialCosets r (j + 1)) :
    #{u ∈ echelonRows r | u ∈ residueKer (transposeGL g).val} =
      if g ∈ partialCosets (r + 1) (j + 1) then 0 else w.q ^ j := by
  have hg_basic : g ∈ basicDoubleCoset (Fin N) w (j + 1) := hg.left
  have h_low : ∀ u ∈ residueKer (transposeGL g).val, ∀ i : Fin N, i.val < r → u i = 0 :=
    (mem_partialCosets_iff_residueKer hg_basic).mp hg
  rw [mem_partialCosets_iff_residueKer hg_basic]
  set L : Submodule (ResField w) (Fin N → ResField w) := residueKer (transposeGL g).val
  split_ifs with hL
  · rw [Finset.card_eq_zero, filter_eq_empty_iff]
    intro u hu huL
    simpa [hL u huL r (Nat.lt_succ_self r)] using ((mem_echelonRows r).mp hu).left
  -- The coordinate `r` is a nonzero linear form on `L`, which has dimension `j + 1`.
  let p : Dual (ResField w) L := L.dualRestrict (.proj r)
  have hp_ne : p ≠ 0 := by
    refine fun hp ↦ hL fun u hu i hi ↦ ?_
    obtain hi | hi := Nat.lt_succ_iff_lt_or_eq.mp hi
    · exact h_low u hu i hi
    · rw [Fin.ext hi]
      exact LinearMap.congr_fun hp ⟨u, hu⟩
  have h_dim_L : finrank (ResField w) L = j + 1 :=
    finrank_residueKer (transposeGL_mem_basicDoubleCoset.mpr hg_basic)
  have h_dim : finrank (ResField w) p.ker = j :=
    Nat.succ_injective ((p.finrank_ker_add_one_of_ne_zero hp_ne).trans h_dim_L)
  -- The vectors counted form the fibre of `p` over `1`, a translate of the kernel.
  have h_mem (u : L) : u.val ∈ echelonRows r ↔ u.val r = 1 :=
    (mem_echelonRows r).trans (and_iff_left (h_low u u.prop))
  have h_fibre : Nat.card (p.toAddMonoidHom ⁻¹' {1}) = w.q ^ j := by
    rw [Nat.card_congr (p.toAddMonoidHom.fiberEquivKerOfSurjective (p.surjective hp_ne) 1)]
    exact (natCard_eq_pow_finrank (K := ResField w) (V := p.ker)).trans
      (by rw [card_ResField, h_dim])
  -- `erw`: the count of the filter is that of the fibre of `p` over `1` only up to unfolding
  -- `p` and the coercions of `L`.
  erw [← card_subtype, ← Nat.subtype_card _ (p := fun u ↦ u.val r = 1) (by simpa using h_mem),
    h_fibre]

/-- If `x` is fixed by `GL_N(𝒪)` (`hx`), then `partialHecke ρ m j x` is fixed by the parahoric
subgroup whose blocks are given by the level function `i ↦ i + 1 - m` (truncated subtraction). -/
lemma partialHecke_mem_levelSpace {x : V} (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) :
    partialHecke ρ m j x ∈ levelSpace ρ (blockParahoric fun i : ℕ ↦ i + 1 - m) := by
  classical
  simp_all [partialHecke, heckeFun_mem_levelSpace hasFiniteCosets_partialCosets, Set.indicator]

/-- Every lattice of colength `0` is `𝒪^N` and contains all basis vectors, so
`partialHecke ρ m 0` fixes a vector `x` fixed by `GL_N(𝒪)`. -/
lemma partialHecke_zero_right {x : V} (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) :
    partialHecke ρ m 0 x = x := by
  -- Every `g ∈ basicDoubleCoset (Fin N) w 0` is integral with unit determinant, so `g⁻¹` is
  -- integral too.
  have h_cosets : partialCosets m 0 = basicDoubleCoset (Fin N) w 0 :=
    Set.sep_eq_self_iff_mem_true.mpr fun g ⟨hg_int, _, hg_det⟩ b a _ ↦
      (mem_intGL_iff_det.mpr ⟨hg_int, hg_det⟩).isIntMatrix_inv a b
  rw [partialHecke, h_cosets]
  exact heckeGL_zero hx

/-- Let `b` be diagonal with `ϖ` at `r` and `1` elsewhere, and for each row
`u = (0, …, 0, 1, *, …, *)` let `n u ∈ proIwahori` have row `r` equal to `u` modulo the maximal
ideal. Then the sum over these `u` of the indicator of `partialCosets (r + 1) j` at
`((n u)⁻¹ * b)⁻¹ * g` is `q ^ j` times the indicator of `partialCosets r (j + 1)` minus that of
`partialCosets (r + 1) (j + 1)`, at `g`. -/
private lemma sum_echelonRows_indicator_partialCosets_eq (hϖ : v ϖ.val = exp (-1)) (r : Fin N)
    {n : (Fin N → ResField w) → GL (Fin N) (LocField w)}
    (hn_mem : ∀ u : Fin N → ResField w, n u ∈ proIwahori)
    (hn_row : ∀ u ∈ echelonRows r, (n u).val.map residueOrZero r = u)
    (g : GL (Fin N) (LocField w)) :
    ∑ u ∈ echelonRows r,
        (partialCosets (r + 1) j).indicator 1 (((n u)⁻¹ * diagGL (mulSingle r ϖ))⁻¹ * g) =
      (w.q ^ j : ℂ) * ((partialCosets r (j + 1)).indicator 1 g -
        (partialCosets (r + 1) (j + 1)).indicator 1 g) := by
  classical
  set b : GL (Fin N) (LocField w) := diagGL (mulSingle r ϖ)
  have h_shift (g' : GL (Fin N) (LocField w)) : b⁻¹ * g' ∈ partialCosets (r + 1) j ↔
      g' ∈ partialCosets r (j + 1) ∧ g'.val.map residueOrZero r = 0 :=
    inv_mul_mem_partialCosets_iff hϖ r g'
  have hn_fix (u : Fin N → ResField w) :
      n u * g ∈ partialCosets r (j + 1) ↔ g ∈ partialCosets r (j + 1) :=
    mul_mem_partialCosets_iff.left (proIwahori_le_blockParahoric (by lia) (hn_mem u))
  by_cases hg : g ∈ partialCosets r (j + 1)
  · -- `g` is integral, as a member of `basicDoubleCoset`.
    obtain ⟨hg_int, -, -⟩ : g ∈ basicDoubleCoset (Fin N) w (j + 1) := Set.sep_subset _ _ hg
    have h_kills (u : Fin N → ResField w) (hu : u ∈ echelonRows r) :
        (n u * g).val.map residueOrZero r = 0 ↔ u ∈ residueKer (transposeGL g).val := by
      simp [map_residueOrZero_mul (hn_mem u).1.isIntMatrix hg_int, mul_apply_eq_vecMul,
        transpose_map, hn_row u hu]
    simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, Set.indicator, h_shift, hn_fix, hg,
      true_and, Pi.one_apply, sum_boole, filter_congr h_kills,
      card_echelonRows_mem_residueKer r hg]
    split_ifs <;> simp
  · have hg_succ : g ∉ partialCosets (r + 1) (j + 1) := fun ⟨h_basic, h_cols⟩ ↦
      hg ⟨h_basic, fun c a hc ↦ h_cols c a (hc.trans (Nat.lt_succ_self r))⟩
    simp [mul_assoc, h_shift, hn_fix, hg, hg_succ]

/-- The count of hyperplanes. Let `ϖ` be a uniformiser (`v ϖ = exp (-1)`), `q = w.q`, `x` a vector
fixed by `GL_N(𝒪_w)` (`localIntGL`), and `T r j = partialHecke ρ r j`, the sum of `ρ g` over the
cosets in `partialCosets r j`. Let `b` be diagonal with `ϖ` at the index `r` (counted from `0`) and
`1` elsewhere, and let the linear map `ψ` be invariant under `ρ k` for every `k` in the pro-`p`
Iwahori subgroup `proIwahori` whose off-diagonal entries vanish outside row `r`. Then
`q ^ (N - 1 - r) ψ (ρ b (T (r + 1) j x)) = ψ (q ^ j (T r (j + 1) x - T (r + 1) (j + 1) x))`. -/
lemma partialHecke_hyperplane_count_of_invariant (hϖ : v ϖ.val = exp (-1)) {x : V}
    (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) (r : Fin N) {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ψ : V →ₗ[ℂ] W}
    (hψ : ∀ k ∈ proIwahori, (∀ i ≠ r, ∀ l ≠ i, k.val i l = 0) → ∀ z : V, ψ (ρ k z) = ψ z) (j : ℕ) :
    (w.q ^ r.rev.val : ℂ) • ψ (ρ (diagGL (mulSingle r ϖ)) (partialHecke ρ (r + 1) j x)) =
      ψ ((w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x)) := by
  classical
  -- Write `q ^ (N - 1 - r) • ψ ∘ ρ b` as `ψ ∘ ∑ u, ρ ((n u)⁻¹ * b)`, where `n u ∈ proIwahori` has
  -- row `r` congruent to `u = (0, …, 0, 1, *, …, *)` and the other rows of `1`. In this sum a
  -- lattice of `partialCosets r (j + 1)` occurs once for each `u` that kills it modulo `ϖ`: never
  -- if it contains the basis vector `r`, and `q ^ j` times otherwise.
  set b : GL (Fin N) (LocField w) := diagGL (mulSingle r ϖ)
  -- `M u` is the identity matrix with row `r` replaced by representatives of `u` right of `r`.
  let M (u : Fin N → ResField w) : Matrix (Fin N) (Fin N) (LocField w) :=
    of fun i k ↦ (if k ≤ i ∨ i ≠ r then diagonal 1 i k else (u k).out : LocInt w).val
  have hM_tri (u : Fin N → ResField w) :
      (∀ i k : Fin N, k < i → v (M u i k) < 1) ∧ ∀ i : Fin N, v (M u i i - 1) < 1 := by
    simp_all [M, le_of_lt, ne_of_gt]
  have h_lift (u : Fin N → ResField w) : ∃ g ∈ proIwahori, g.val = M u :=
    exists_proIwahori_coe_eq (M u)
      (fun i k ↦ (if k ≤ i ∨ i ≠ r then diagonal 1 i k else (u k).out : LocInt w).2) (hM_tri u)
  choose n hn_mem hn_val using h_lift
  have hn_row (u : Fin N → ResField w) (hu : u ∈ echelonRows r) :
      (n u).val.map residueOrZero r = u := by
    obtain ⟨h_one, h_zero⟩ := (mem_echelonRows r).mp hu
    ext i
    simp only [hn_val, M, Matrix.map_apply, of_apply, residueOrZero_coe]
    split
    · have hi : u i = if r = i then 1 else 0 := by grind
      simp [hi, apply_ite (IsLocalRing.residue _), diagonal_apply]
    · exact (u i).out_eq
  have hψ_inv (u : Fin N → ResField w) (z : V) : ψ (ρ (n u)⁻¹ z) = ψ z := by
    have h_diag : ∀ i ≠ r, ∀ l ≠ i, (n u).val i l = 0 := by
      simp +contextual [hn_val, M, eq_comm]
    simpa using (hψ (n u) (hn_mem u) h_diag (ρ (n u)⁻¹ z)).symm
  -- The coefficient of the coset of `g` on the two sides.
  have h_coeff (g : GL (Fin N) (LocField w)) :
      ∑ u ∈ echelonRows r, (partialCosets (r + 1) j).indicator 1 (((n u)⁻¹ * b)⁻¹ * g) =
        (w.q ^ j : ℂ) * ((partialCosets r (j + 1)).indicator 1 g -
          (partialCosets (r + 1) (j + 1)).indicator 1 g) :=
    sum_echelonRows_indicator_partialCosets_eq hϖ r hn_mem hn_row g
  -- `ρ y` turns the operator of a function `f` into that of `g ↦ f (y⁻¹ * g)`.
  have h_translate (y : GL (Fin N) (LocField w)) :
      heckeFun ρ (localIntGL (Fin N) w) (fun g ↦ (partialCosets (r + 1) j).indicator 1 (y⁻¹ * g)) x
        =
        ρ y (heckeFun ρ (localIntGL (Fin N) w) ((partialCosets (r + 1) j).indicator 1) x) :=
    heckeFun_comp_inv_mul hasFiniteCosets_partialCosets (by simp [Set.indicator]) hx y
  have h_finite (y : GL (Fin N) (LocField w)) : HasFiniteCosets (localIntGL (Fin N) w)
      (fun g ↦ (partialCosets (r + 1) j).indicator (1 : GL (Fin N) (LocField w) → ℂ) (y⁻¹ * g)) :=
    hasFiniteCosets_partialCosets.comp_inv_mul (by simp [Set.indicator]) y
  have h_sum : ∑ u ∈ echelonRows r, ρ ((n u)⁻¹ * b) (partialHecke ρ (r + 1) j x) =
      (w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x) := by
    -- Write both sides as sums over cosets and compare coefficients.
    unfold partialHecke
    -- Each `ρ ((n u)⁻¹ * b)` moves into the operator, as a left translate of the function.
    simp only [← h_translate]
    -- Both sides become one sum over cosets, each term a coefficient times `ρ g`.
    simp only [heckeFun, ← LinearMap.sum_apply, ← LinearMap.sub_apply,
      ← LinearMap.smul_apply, ← finsum_sum_comm, smul_finsum, ← finsum_sub_distrib,
      fun_smul_left hasFiniteCosets_partialCosets, fun_smul_left (h_finite _), implies_true,
      ← sum_smul]
    congr with g
    rw [h_coeff, mul_smul, sub_smul]
  -- `ψ` does not see `(n u)⁻¹`, and there are `q ^ (N - 1 - r)` rows `u`.
  rw [← h_sum]
  simp [hψ_inv, card_echelonRows, ← Nat.cast_smul_eq_nsmul ℂ]

/-! ### The hyperplane count, Satake's formula and the duality of lattices -/

/-- The count of hyperplanes of `partialHecke_hyperplane_count_of_invariant`, for `ψ` invariant
under `ρ k⁻¹` whenever `k⁻¹ ∈ proIwahori` and `k` has no off-diagonal entry outside row `r`. Write
`T r j` for `partialHecke ρ r j` and `b` for the diagonal matrix with `ϖ` at `r` and `1` elsewhere:
`q ^ (N - 1 - r) ψ (ρ b (T (r + 1) j x)) = ψ (q ^ j (T r (j + 1) x - T (r + 1) (j + 1) x))`. -/
lemma partialHecke_hyperplane_count (hϖ : v ϖ.val = exp (-1)) {x : V}
    (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) (r : Fin N) {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ψ : V →ₗ[ℂ] W}
    (hψ : ∀ k : GL (Fin N) (LocField w), (∀ i ≠ r, ∀ l ≠ i, k.val i l = 0) →
      k⁻¹ ∈ proIwahori → ∀ z : V, ψ (ρ k⁻¹ z) = ψ z)
    (j : ℕ) :
    (w.q ^ r.rev.val : ℂ) • ψ (ρ (diagGL (mulSingle r ϖ)) (partialHecke ρ (r + 1) j x)) =
      ψ ((w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x)) := by
  refine partialHecke_hyperplane_count_of_invariant hϖ hx r (fun k hk h_diag z ↦ ?_) j
  -- apply the invariance to `k⁻¹ ∈ proIwahori` and the vector `ρ k z`
  simpa using (hψ k h_diag (inv_mem hk) (ρ k z)).symm

open Multiset in
/-- Satake's formula, in stages. Let `ρ` be a smooth representation of `GL_N` over the completion at
`w`, `ϖ` a uniformiser (`v ϖ = exp (-1)`), `q = w.q`, `x` fixed by `GL_N(𝒪_w)` (`localIntGL`),
`r ≤ N`, and `l` an exponent (`New.IsExponent`) for the torus character `New.torusChar θ`; put
`y i = θ i ϖ`. Then `l (partialHecke ρ r j x)` (the sum of `ρ g` over the cosets in
`partialCosets r j`) is `e_j (y r, …, y (N - 1)) / q ^ (j (j - 1) / 2)` times `l x`, with `e_j` the
elementary symmetric function. The case `r = 0` is Satake's formula for the `j`-th Hecke operator of
`GL_N`. -/
lemma IsExponent.apply_partialHecke (hϖ : v ϖ.val = exp (-1)) {x : V}
    (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) [IsSmoothRep ρ] {θ : Fin N → (LocField w)ˣ →* ℂˣ}
    {l : Rep.of ρ →ₗ[ℂ] ℂ} (hl : IsExponent (Rep.of ρ) (torusChar θ) l) {r : ℕ} (hr_le : r ≤ N) :
    ∀ j : ℕ, l (partialHecke ρ r j x) =
      esymm ((List.ofFn fun i : Fin N ↦ (θ i ϖ).val).drop r) j / w.q ^ j.choose 2 * l x := by
  -- Descend in `r` from `r = N`. The count of hyperplanes for `ψ = l` becomes the
  -- recursion `e_{j+1}(y_r, …) = e_{j+1}(y_{r+1}, …) + y_r e_j(y_{r+1}, …)`.
  intro j
  induction hr_le using Nat.decreasingInduction generalizing j with
  | self => cases j <;> simp [partialHecke_zero_right hx, esymm]
  | of_succ r hr ih =>
    obtain _ | j := j
    · simp [partialHecke_zero_right hx, esymm]
    have hq : (w.q : ℂ) ≠ 0 := by grind [Nat.cast_ne_zero, w.q_bounds]
    set t : Fin N → (LocField w)ˣ := mulSingle ⟨r, hr⟩ ϖ
    -- the valuations of the entries of `t`, against the levels `i + 1 - (r + 1)` of the
    -- parahoric subgroup that fixes `partialHecke ρ (r + 1) j x`
    have h_levels : ∀ a b : Fin N, b < a → v (t b).val ≤ v (t a).val ∨
        a.val + 1 - (r + 1) ≤ b.val + 1 - (r + 1) ∧ v (t b).val ≤ v (t a).val * exp 1 := by
      simp_all +decide [t, apply_ite, mulSingle_apply, ite_apply]
      lia
    -- the eigenvalue of the diagonal matrix with `ϖ` at `r`, on a vector fixed by the parahoric
    have h_eigen : l (ρ (diagGL t) (partialHecke ρ (r + 1) j x)) =
        θ ⟨r, hr⟩ ϖ / w.q ^ (N - (r + 1)) * l (partialHecke ρ (r + 1) j x) := by
      simpa [t, coe_normAbsChar_locField, norm_locField_eq_q_zpow, hϖ, div_eq_mul_inv] using
        hl.apply_monomial_translate hϖ (partialHecke_mem_levelSpace hx (m := r + 1) (j := j))
          And.left 1 h_levels
    -- divide the count of hyperplanes by `q ^ j`; the factors `q ^ (N - (r + 1))` cancel
    have h_rec : l (partialHecke ρ r (j + 1) x) = l (partialHecke ρ (r + 1) (j + 1) x) +
        θ ⟨r, hr⟩ ϖ / w.q ^ j * l (partialHecke ρ (r + 1) j x) := by
      have h_count : (w.q ^ (N - (r + 1)) : ℂ) • l (ρ (diagGL t) (partialHecke ρ (r + 1) j x)) =
          l ((w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x)) :=
        partialHecke_hyperplane_count_of_invariant hϖ hx ⟨r, hr⟩
          (fun k hk _ ↦ hl.apply_proIwahori k hk) j
      grind [pow_ne_zero, smul_eq_mul, map_smul]
    rw [h_rec, ih, ih, List.drop_eq_getElem_cons (i := r) (by simpa using hr)]
    -- `e_{j+1}(y_r ::ₘ s) = e_{j+1}(s) + y_r e_j(s)` and `(j + 1).choose 2 = j.choose 2 + j`
    simp [esymm, sum_map_mul_left, Nat.choose, ← cons_coe, pow_add, field]

/-- Duality of lattices. Let `ϖ` be a uniformiser, `x` a vector fixed by `GL N (𝒪)`, and
`m + i + j = N`. The operator `partialHecke _ m j` of the representation `g ↦ ρ (gᵀ)⁻¹` sends `x`
to `partialHecke ρ m i x` followed by the diagonal matrix with `m` entries `1` and then `ϖ⁻¹`. -/
lemma partialHecke_dual (hϖ : v ϖ.val = exp (-1)) {m : ℕ} {x : V}
    (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) (i : ℕ) (h_sum : m + (i + j) = N) :
    partialHecke (ρ.comp invTransposeGL.toMonoidHom) m j x =
      ρ (diagGL fun a : Fin N ↦ if a.val < m then 1 else ϖ⁻¹) (partialHecke ρ m i x) := by
  classical
  set c := diagGL fun a : Fin N ↦ if a.val < m then 1 else ϖ⁻¹
  -- `g ↦ c⁻¹ * invTransposeGL g` matches the cosets of `partialCosets m j` with those of
  -- `partialCosets m i`: both conditions unfold to the same bounds on the entries of `g`, `g⁻¹` and
  -- the same valuation of `det g`.
  have dual (g : GL (Fin N) (LocField w)) :
      g ∈ partialCosets m j ↔ c⁻¹ * invTransposeGL g ∈ partialCosets m i := by
    subst h_sum
    have h_det : v g.val.det ≠ 0 := by simp [g.det_ne_zero]
    simp [c, invTransposeGL, partialCosets, basicDoubleCoset, diagGL, apply_ite, hϖ,
      Fin.prod_univ_add, field, ← g⁻¹.val_det_apply, transposeGL, ite_apply, -coe_units_inv]
    grind [le_of_lt, lt_mul_exp_iff_le one_ne_zero]
  -- The two side conditions of `heckeFun_comp` are the right invariance of the translated
  -- indicator and `dual` read on indicators.
  calc
    _ = heckeFun ρ (localIntGL (Fin N) w) (fun g ↦ (partialCosets m i).indicator 1 (c⁻¹ * g)) x :=
      heckeFun_comp _ (by simp [← mul_assoc, Set.indicator]) hx hasFiniteCosets_partialCosets
        invTransposeGL.surjective invTransposeGL_mem_intGL (fun _ ↦ rfl)
        (by simp [dual, Set.indicator_apply])
    _ = _ := heckeFun_comp_inv_mul hasFiniteCosets_partialCosets (by simp [Set.indicator]) hx c

end New

end HeckeCounts

end

end GrhPort4

-- Lib.GaloisRep.BaseChange.IwahoriEigenforms
section GrhPort5

/-!
# Hilbert 90 for the pro-p Iwahori group and base change of Iwahori eigenforms

`F` is a valued field with compact ring of integers, and `σ` is an isometric endomorphism with
`σ ^ p = 1`. `New.proIwahori` is the pro-`p` Iwahori subgroup of `GL n F`, the matrices that are
upper unitriangular modulo the maximal ideal. `New.twistedNorm τ p δ = δ * τ δ * ⋯ * τ ^ (p - 1) δ`
is the twisted norm. The file proves a Hilbert 90 statement and a matching of dominant double cosets
for this group. These local results give matching local data at a place with exactly one place above
it.

## Main definitions and results

* `New.exists_coboundary_proIwahori`: if some integer of `F` has `σ`-trace `1`, an element of
  `New.proIwahori` of norm `1` is a coboundary `t * (σ t)⁻¹` with `t` in `New.proIwahori`.
* `New.proIwahori_doubleCoset_match`: the double cosets of a strictly dominant diagonal matrix over
  `F` and of its norm over the fixed field correspond under `γ ↦ z γ` for a polynomial `z`
  (`New.IsIwahoriMatchingPolynomial`).
* `New.isLocalMatching_proIwahori`: the indicator functions of the double cosets `K N(t) K` at `w`
  and `K' t K'` at `u` are matching local data (`New.IsLocalMatching`). It globalises
  `New.proIwahori_doubleCoset_match` and `New.exists_coboundary_proIwahori`.
* `New.exists_baseChange_isIwahoriEigen`: feeding these into
  `New.exists_isWeakBaseChange_of_matching` gives a base change whose eigencharacter at `u` is that
  of `f` at `w` composed with `N`.

Notions from other files:
* `New.IsStep E' μ`: a step `E'/E`. The field `E` contains a primitive `5040`-th root of unity,
  `E'` is a CM field Galois over `E` of prime degree with an integer of trace `1`, and `μ` is the
  character of the finite ideles of `E` that goes with the extension.
* `New.locIdele`: the homomorphism that sends `x` in the units of the completion at `v` to the
  finite idele with component `x` at `v` and `1` elsewhere.
* `New.iwahoriDoubleCoset t`: the double coset `K t K` of the diagonal matrix `t`, where `K` is
  `New.proIwahori`.
* `New.diagGL t`: the diagonal matrix with the units `t i` on the diagonal, as an element of `GL`.

## Relation to the literature

Known; see `Lib.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

namespace New

/-!
## Hilbert 90 and matching of dominant double cosets

The matching uses that such a double coset is `σ`-conjugate into the torus
(`New.exists_inv_mul_mul_map_eq_diagGL_mul`) and that the eigenvalues are told apart by their
valuations.
-/

section IwahoriMatching

open Matrix WithZero Valued Polynomial GeneralLinearGroup DoubleCoset Finset Function

variable {F F' : Type*}
  {N : ℕ} [Field F] [Valued F ℤᵐ⁰] [Field F'] [Valued F' ℤᵐ⁰]
  [CompactSpace 𝒪[F']] {σ : F →+* F} {p : ℕ}

/-- Let `σ` be an endomorphism of `F` that keeps the valuation. Then `g ∈ GL N F` lies in the
pro-`p` Iwahori subgroup `New.proIwahori` exactly when `σ g`, with `σ` applied to the entries,
does. -/
lemma map_mem_proIwahori_iff_of_isometry (hv : ∀ x : F, v (σ x) = v x) {g : GL (Fin N) F} :
    g.map σ ∈ proIwahori ↔ g ∈ proIwahori :=
  map_mem_proIwahori_iff_of_isEquiv (.of_eq (Valuation.ext hv : v.comap σ = v))

lemma v_ringHom_pow_apply (hv : ∀ x : F, v (σ x) = v x) (i : ℕ) (x : F) :
    v ((σ ^ i) x) = v x := by
  rw [RingHom.coe_pow]
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', hv, ih]

/-- Hilbert 90 for the pro-`p` Iwahori subgroup `New.proIwahori` of `GL N F`. Let `σ` be an
endomorphism of `F` that keeps the valuation, with `σ ^ p = 1`, and let `c` be an integer of `F`
with trace `∑ i < p, σ ^ i c = 1`. If `s ∈ proIwahori` has twisted norm
`s * σ s * ⋯ * σ ^ (p - 1) s = 1` (`New.twistedNorm`, with `σ` acting on the entries), then
`s * σ t = t` for some `t ∈ proIwahori`. -/
lemma exists_coboundary_proIwahori (hv : ∀ x : F, v (σ x) = v x) (hσ : σ ^ p = 1) {c : F}
    (hc_int : v c ≤ 1) (hc_trace : ∑ i ∈ range p, (σ ^ i) c = 1)
    {s : GL (Fin N) F} (hs_mem : s ∈ proIwahori) (hs_norm : twistedNorm (.map σ) p s = 1) :
    ∃ t ∈ proIwahori, s * t.map σ = t := by
  -- Take `t = ∑ l < p, σ ^ l c • n l`, where `n l` is the partial twisted norm of `s` of length
  -- `l`. Every `n l` lies in `proIwahori`, which gives three conditions on its entries.
  have h_partial (l : ℕ) :
      (∀ i j : Fin N, v (twistedNorm (.map σ) l s i j) ≤ 1) ∧
      (∀ i : Fin N, ∀ j < i, v (twistedNorm (.map σ) l s i j) < 1) ∧
      ∀ i : Fin N, v (twistedNorm (.map σ) l s i i - 1) < 1 :=
    mem_proIwahori.mp <| twistedNorm_mem (GeneralLinearGroup.map σ) l
      (fun _ ↦ (map_mem_proIwahori_iff_of_isometry hv).mpr) hs_mem
  let a (l : ℕ) : Matrix (Fin N) (Fin N) F := (σ ^ l) c • (twistedNorm (.map σ) l s).val
  let M : Matrix (Fin N) (Fin N) F := ∑ l ∈ range p, a l
  choose hn_int hn_below hn_diag using h_partial
  have hc_pow (l : ℕ) : v ((σ ^ l) c) ≤ 1 := by rwa [v_ringHom_pow_apply hv]
  have h_int (i j : Fin N) : v (M i j) ≤ 1 := by
    simp only [M, a, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact v.map_sum_le fun l _ ↦ (v.map_mul _ _).trans_le (mul_le_one' (hc_pow l) (hn_int l i j))
  -- Modulo the maximal ideal `M` is upper triangular, with diagonal entries `∑ σ ^ l c = 1`.
  have h_below (i j : Fin N) (hij : j < i) : v (M i j) < 1 := by
    simp only [M, a, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact v.map_sum_lt one_ne_zero fun l _ ↦
      (v.map_mul _ _).trans_lt (mul_lt_of_le_one_of_lt (hc_pow l) (hn_below l i j hij))
  have h_diag (i : Fin N) : v (M i i - 1) < 1 := by
    have h_sub : M i i - 1 = ∑ l ∈ range p, (σ ^ l) c * (twistedNorm (.map σ) l s i i - 1) := by
      simp [M, a, Matrix.sum_apply, mul_sub_one, hc_trace, -RingHom.coe_pow]
    rw [h_sub]
    exact v.map_sum_lt one_ne_zero fun l _ ↦
      (v.map_mul _ _).trans_lt (mul_lt_of_le_one_of_lt (hc_pow l) (hn_diag l i))
  obtain ⟨t, ht, htM⟩ : ∃ t ∈ proIwahori, t.val = M :=
    exists_proIwahori_coe_eq_of_residue_unitriangular M h_int h_below h_diag
  -- The map `τ : m ↦ s * σ m` sends the term `a l` of `M` to `a (l + 1)`, and `a p = a 0` as
  -- `σ ^ p = 1` and `s` has norm `1`; so `τ` fixes the sum `M`.
  let τ : Matrix (Fin N) (Fin N) F →+ Matrix (Fin N) (Fin N) F :=
    (AddMonoidHom.mulLeft s.val).comp σ.mapMatrix.toAddMonoidHom
  have h_period : a p = a 0 := by
    simp only [a, hσ, hs_norm]
    simp [twistedNorm]
  have h_succ (l : ℕ) : a (l + 1) = τ (a l) := by
    simp [a, τ, pow_succ', twistedNorm_succ', map_smul', -RingHom.coe_pow]
  refine ⟨t, ht, Units.ext ?_⟩
  change τ t.val = t.val
  rw [htM, fixed_sum τ a h_period h_succ]

/-- Let `σ` be a continuous endomorphism of `F` that keeps the valuation, with `σ ^ p = 1` for some
`p > 0`, and let `t` be diagonal with `v (t i)` strictly increasing. Let `K` be the pro-`p` Iwahori
subgroup `New.proIwahori`. Every `δ` in the double coset `K t K` (`New.iwahoriDoubleCoset t`) is
`σ`-conjugate to `t * d` for some `d` diagonal in `K`: `k⁻¹ * δ * σ k = t * d` with `k ∈ K`. The
same `k` conjugates the twisted norm of `δ` (`New.twistedNorm`) to that of `t * d`. -/
private lemma exists_twisted_conj_diag_and_twistedNorm_conj [CompactSpace 𝒪[F]]
    (hv : ∀ x : F, v (σ x) = v x)
    (hσ : σ ^ p = 1) (hp : 0 < p) (hσ_cont : Continuous σ) {t : Fin N → Fˣ}
    (ht_mono : StrictMono fun i : Fin N ↦ v (t i).val) {δ : GL (Fin N) F}
    (hδ : δ ∈ iwahoriDoubleCoset t) :
    ∃ k ∈ proIwahori, ∃ d : Fin N → Fˣ, diagGL d ∈ proIwahori ∧
      k⁻¹ * δ * k.map σ = diagGL (t * d) ∧
      k⁻¹ * twistedNorm (.map σ) p δ * k = twistedNorm (.map σ) p (diagGL (t * d)) := by
  -- As `σ ^ p = 1` with `p > 0`, `σ` acts on `GL N F` with period `p`, hence onto.
  have h_iterate (i : ℕ) (k : GL (Fin N) F) : (map (n := Fin N) σ)^[i] k = k.map (σ ^ i) := by
    induction i generalizing k with
    | zero => rfl
    | succ i ih => exact ih (k.map σ)
  have h_period (k : GL (Fin N) F) : (map (n := Fin N) σ)^[p] k = k := by
    simp [h_iterate, hσ, RingHom.one_def]
  obtain ⟨k, hk, d, hd, h_conj⟩ := exists_inv_mul_mul_map_eq_diagGL_mul ht_mono σ hv hσ_cont
    (fun k ↦ periodicPts_subset_range ⟨p, hp, h_period k⟩) hδ
  refine ⟨k, hk, d, hd, h_conj, ?_⟩
  -- A twisted conjugation by `k`, which is fixed by `σ ^ p`, conjugates twisted norms.
  rw [← h_conj, twistedNorm_conj (GeneralLinearGroup.map σ) p (h_period k)]

/-- A point `x` of the double coset `K' s K'` over `F'` (`New.iwahoriDoubleCoset s`) is sent by `ι`
to a conjugate, by some `k ∈ New.proIwahori`, of the twisted norm (`New.twistedNorm`) of
`diagGL (t * d)` with `diagGL d ∈ New.proIwahori`. This uses that `ι s` is the twisted norm of
`diagGL t` (`hs_norm`) and that the `1`-units of `F'` are norms of `1`-units of `F` (`h_norms`). -/
private lemma exists_conj_map_eq_twistedNorm_diagGL {ι : F' →+* F} (h_val : (v.comap ι).IsEquiv v)
    (h_norms : ∀ x : F', v (ι x - 1) < 1 → ∃ y : Fˣ,
      v (y.val - 1) < 1 ∧ ∏ i ∈ range p, (σ ^ i) y = ι x)
    {t : Fin N → Fˣ} {s : Fin N → F'ˣ} (hs_mono : StrictMono fun i : Fin N ↦ v (s i).val)
    (hs_norm : (diagGL s).map ι = twistedNorm (GeneralLinearGroup.map σ) p (diagGL t))
    {x : GL (Fin N) F'} (hx : x ∈ iwahoriDoubleCoset s) :
    ∃ k ∈ proIwahori, ∃ d : Fin N → Fˣ, diagGL d ∈ proIwahori ∧
      k⁻¹ * x.map ι * k = twistedNorm (.map σ) p (diagGL (t * d)) := by
  -- With the trivial twist, `x` is conjugate to `diagGL (s * e)` with `e` diagonal in `K'`. The
  -- entries of `ι e` are norms of units `d i`, and then `ι (s * e)` is the twisted norm of
  -- `diagGL (t * d)`.
  obtain ⟨k, hk, e, he_mem, h_conj⟩ :=
    exists_inv_mul_mul_map_eq_diagGL_mul hs_mono (1 : F' →+* F') (by simp) continuous_id
      surjective_id hx
  have he_sub_one (i : Fin N) : v (ι (e i : F') - 1) < 1 := by
    simpa using h_val.lt_one_iff_lt_one.mpr (diagGL_mem_proIwahori.mp he_mem i)
  choose d hd hd_norm using fun i : Fin N ↦ h_norms (e i) (he_sub_one i)
  refine ⟨k.map ι, (map_mem_proIwahori_iff_of_isEquiv h_val).mpr hk, d,
    diagGL_mem_proIwahori.mpr hd, Units.ext ?_⟩
  -- Apply `ι` to `k⁻¹ * x * k = diagGL (s * e)` and compare the diagonal entries.
  rw [twistedNorm_diagGL]
  simpa [Units.ext_iff, hs_norm, hd_norm, prod_mul_distrib, -RingHom.coe_pow] using
    congrArg (GeneralLinearGroup.map ι) h_conj

/-- Let `σ` be an endomorphism of `F` that keeps the valuation, let `p > 0`, let `t` be diagonal
with `v (t i)` strictly increasing, and let `d`, `d'` be diagonal in the pro-`p` Iwahori subgroup
`New.proIwahori`. If the norms `∏ l < p, σ ^ l (t i * d i)` and `∏ l < p, σ ^ l (t j * d' j)` agree,
then `i = j`, since the valuation of the first is `v (t i) ^ p`. -/
private lemma eq_of_prod_ringHom_pow_apply_eq (hv : ∀ x : F, v (σ x) = v x) (hp : 0 < p)
    {t d d' : Fin N → Fˣ} (ht_mono : StrictMono fun i : Fin N ↦ v (t i).val)
    (hd : diagGL d ∈ proIwahori) (hd' : diagGL d' ∈ proIwahori) (i j : Fin N)
    (h_eq : ∏ l ∈ range p, (σ ^ l) ((t * d) i : F) = ∏ l ∈ range p, (σ ^ l) ((t * d') j : F)) :
    i = j := by
  have h_unit {e : Fin N → Fˣ} (he_mem : diagGL e ∈ proIwahori) (m : Fin N) : v (e m : F) = 1 := by
    simpa using v_diag_eq_one_of_mem_proIwahori he_mem m
  refine ht_mono.injective (show v (t i : F) = v (t j : F) from ?_)
  simpa [hp.ne', h_unit hd, h_unit hd', v_ringHom_pow_apply hv, -RingHom.coe_pow] using
    congrArg v h_eq

omit [Valued F ℤᵐ⁰] in
/-- Let `σ ^ p = 1`, and let the values `c i = ∏ l < p, σ ^ l (e i)` be distinct. If the polynomial
`z` takes the value `e i` at `c i` for every `i`, then the characteristic polynomial
`∏ i, (X - c i)` of `diagonal c` divides `N(z) - X`, where `N(z) = ∏ l < p, σ ^ l z` is the
twisted norm (`New.twistedNorm`) of `z`. -/
private lemma charpoly_diagonal_dvd_twistedNorm_sub_X (hσ : σ ^ p = 1) {c e : Fin N → F}
    (hc_inj : Injective c) (hc : ∀ i : Fin N, c i = ∏ l ∈ range p, (σ ^ l) (e i)) {z : F[X]}
    (hz : ∀ i : Fin N, z.eval (c i) = e i) :
    (diagonal c).charpoly ∣ twistedNorm (Polynomial.map σ) p z - X := by
  -- The roots `c i` are distinct, so it suffices that each is a root of `N(z) - X`. As `c i` is a
  -- norm, it is fixed by `σ`, so `(σ ^ l z) (c i) = σ ^ l (z (c i)) = σ ^ l (e i)`.
  rw [charpoly_diagonal]
  refine Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hc_inj) fun i ↦ ?_
  have h_eval_map (l : ℕ) : (z.map (σ ^ l)).eval (c i) = (σ ^ l) (e i) := by
    rw [← hz, ← eval_map_apply, σ.coe_pow, hc, (isFixedPt_prod_range_pow_apply hσ).iterate]
  have h_eval_norm : (twistedNorm (Polynomial.map σ) p z).eval (c i) = c i := by
    rw [twistedNorm_map_eq_prod, eval_prod]
    exact (prod_congr rfl fun l _ ↦ h_eval_map l).trans (hc i).symm
  rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_X, h_eval_norm, sub_self]

omit [Valued F ℤᵐ⁰] in
/-- Let `γ` have the characteristic polynomial of the diagonal matrix `diagonal c`, and let
`k⁻¹ * γ * k = diagonal c'`, where `c' i = c l` holds only for `i = l`. Then for every polynomial
`z` the matrix `z γ` is `k * diagonal (z ∘ c) * k⁻¹`. -/
private lemma aeval_eq_conj_diagonal_eval {c c' : Fin N → F} {k γ : GL (Fin N) F}
    (hγ : γ.val.charpoly = (diagonal c).charpoly) (h_conj : (k⁻¹ * γ * k).val = diagonal c')
    (h_inj : ∀ i l : Fin N, c' i = c l → i = l) (z : F[X]) :
    aeval γ.val z = k.val * diagonal (fun i : Fin N ↦ z.eval (c i)) * k⁻¹.val := by
  -- Each `c' i` is a root of the characteristic polynomial of `γ`, so it is some `c l`, and then
  -- `l = i`. So `k` intertwines `diagonal c` with `γ`, hence `z (diagonal c)` with `z γ`.
  have h_charpoly : (diagonal c').charpoly = (diagonal c).charpoly := by
    simp only [← h_conj, Units.val_mul, coe_units_inv, charpoly_units_conj', hγ]
  have h_eq : c' = c := by
    funext i
    have h_root : (diagonal c).charpoly.eval (c' i) = 0 := by
      simp [← h_charpoly, charpoly_diagonal, eval_prod, prod_eq_zero_iff, sub_eq_zero]
    obtain ⟨l, hl⟩ : ∃ l : Fin N, c' i = c l := by
      simpa [charpoly_diagonal, eval_prod, prod_eq_zero_iff, sub_eq_zero] using h_root
    rw [hl, h_inj i l hl]
  have h_semi : k.val * diagonalAlgHom F c = γ.val * k.val := by
    simp [← h_eq, ← h_conj, ← mul_assoc]
  have h_aeval_diag : aeval (diagonalAlgHom F c) z = diagonal fun i : Fin N ↦ z.eval (c i) := by
    rw [aeval_algHom_apply, diagonalAlgHom_apply, aeval_pi_apply]
    simp
  rw [← h_aeval_diag, aeval_semiconj h_semi z, mul_assoc, Units.mul_inv, mul_one]

omit [CompactSpace 𝒪[F']] in
/-- Descent for clause (a) of `New.proIwahori_doubleCoset_match`. Let `σ` preserve `v` and let the
`σ`-fixed elements of `F` lie in the range of `ι : F' →+* F`, with `v ∘ ι` equivalent to `v`. Let
`ι (diagGL s)` be the twisted norm (`New.twistedNorm`, over `σ`, `p` factors) of `diagGL t`, and let
`k, diagGL d ∈ New.proIwahori`, `a = k * diagGL (t * d₀) * k⁻¹` and
`k⁻¹ * a * σ k = diagGL (t * d)`. If `k⁻¹ * ι x * k` is the twisted norm of `diagGL (t * d)`, then
`x` lies in `I₁ diag(s) I₁` over `F'` (`New.iwahoriDoubleCoset s`). -/
private lemma mem_iwahoriDoubleCoset_of_conj_map_eq_twistedNorm (hv : ∀ x : F, v (σ x) = v x)
    {ι : F' →+* F} (h_range : ∀ x : F, σ x = x → x ∈ ι.range) (h_val : (v.comap ι).IsEquiv v)
    {t : Fin N → Fˣ} {s : Fin N → F'ˣ}
    (hs_norm : (diagGL s).map ι = twistedNorm (GeneralLinearGroup.map σ) p (diagGL t))
    {k a : GL (Fin N) F} (hk : k ∈ proIwahori) {d₀ d : Fin N → Fˣ} (hd : diagGL d ∈ proIwahori)
    (h_twist : k⁻¹ * a * k.map σ = diagGL (t * d)) (ha : k * diagGL (t * d₀) * k⁻¹ = a)
    {x : GL (Fin N) F'} (hx : k⁻¹ * x.map ι * k = twistedNorm (.map σ) p (diagGL (t * d))) :
    x ∈ iwahoriDoubleCoset s := by
  -- Let `e` be the diagonal of `k`. As `σ` multiplies each column of `k` by a scalar,
  -- `k * diagGL e⁻¹` is fixed by `σ`, so it is `ι g` for some `g` over `F'`. Then `x = g * s * r`,
  -- where `ι r = diagGL e * N(diagGL d) * k⁻¹` lies in `proIwahori`, as the twisted norm
  -- `N(t * d)` is `N(t) * N(d) = ι s * N(d)`.
  have hk_map : k.map σ = k * ((diagGL (t * d₀))⁻¹ * diagGL (t * d)) := by
    rw [← h_twist, ← ha]
    group
  have hσk (i j : Fin N) : σ (k i j) = k i j * (((t * d₀) j : F)⁻¹ * (t * d) j) := by
    simpa [← map_inv, mul_assoc] using congrArg (fun g : GL (Fin N) F ↦ g i j) hk_map
  have hk_diag (i : Fin N) : k i i ≠ 0 :=
    v.ne_zero_iff.mp (by simp [v_diag_eq_one_of_mem_proIwahori hk i])
  let e (i : Fin N) : Fˣ := .mk0 (k i i) (hk_diag i)
  obtain ⟨-, -, hk_diag_one⟩ := mem_proIwahori.mp hk
  have he_mem : diagGL e ∈ proIwahori := diagGL_mem_proIwahori.mpr hk_diag_one
  have h_fixed : (k * diagGL e⁻¹).map σ = k * diagGL e⁻¹ := by
    -- `map_inv` is left out: it would turn the diagonal of inverses into a matrix inverse.
    simp [Units.ext_iff, ← ext_iff, -map_inv, hσk, e, mul_assoc]
  obtain ⟨g, hg⟩ : ∃ g : GL (Fin N) F', g.map ι = k * diagGL e⁻¹ :=
    exists_gl_map_eq_of_fixed ι.injective h_range h_fixed
  have h_map_r : ((g * diagGL s)⁻¹ * x).map ι =
      ((diagGL s).map ι)⁻¹ * (diagGL e * (k⁻¹ * x.map ι * k)) * k⁻¹ := by
    simp only [map_mul, map_inv, hg]
    group
  -- The diagonal matrices `diagGL e`, `N(t)` and `N(d)` commute, and `N(t * d) = N(t) * N(d)`.
  have h_diag_eq : diagGL e * twistedNorm (.map σ) p (diagGL (t * d)) =
      (diagGL s).map ι * (diagGL e * twistedNorm (.map σ) p (diagGL d)) := by
    simp only [hs_norm, Units.ext_iff, Units.val_mul, twistedNorm_diagGL]
    simp [prod_mul_distrib, mul_left_comm]
  have hr : ((g * diagGL s)⁻¹ * x).map ι = diagGL e * twistedNorm (.map σ) p (diagGL d) * k⁻¹ := by
    rw [h_map_r, hx, h_diag_eq, inv_mul_cancel_left]
  have hg_mem : g ∈ proIwahori := by
    rw [← map_mem_proIwahori_iff_of_isEquiv h_val, hg, map_inv]
    exact mul_mem hk (inv_mem he_mem)
  have hr_mem : (g * diagGL s)⁻¹ * x ∈ proIwahori := by
    rw [← map_mem_proIwahori_iff_of_isEquiv h_val, hr]
    exact mul_mem (mul_mem he_mem (twistedNorm_mem (GeneralLinearGroup.map σ) p
      (fun _ ↦ (map_mem_proIwahori_iff_of_isometry hv).mpr) hd)) (inv_mem hk)
  exact mem_doubleCoset.mpr ⟨g, hg_mem, _, hr_mem, (mul_inv_cancel_left _ x).symm⟩

/-- Let `σ` be an endomorphism of `F` that keeps the valuation, let `k`, `diagGL d₀` and `diagGL d`
lie in the pro-`p` Iwahori subgroup `New.proIwahori`, and let `k⁻¹ * δ * σ k = diagGL (t * d)` and
`a = k * diagGL (t * d₀) * k⁻¹`. Then `a⁻¹ * δ = k * diagGL (d₀⁻¹ * d) * (σ k)⁻¹` lies in
`New.proIwahori`. -/
private lemma inv_mul_mem_proIwahori_of_twisted_conj (hv : ∀ x : F, v (σ x) = v x)
    {t d₀ d : Fin N → Fˣ} {k a δ : GL (Fin N) F} (hk : k ∈ proIwahori)
    (hd₀ : diagGL d₀ ∈ proIwahori) (hd : diagGL d ∈ proIwahori)
    (h_twist : k⁻¹ * δ * k.map σ = diagGL (t * d)) (ha : k * diagGL (t * d₀) * k⁻¹ = a) :
    a⁻¹ * δ ∈ proIwahori := by
  have h_quot : a⁻¹ * δ = k * ((diagGL d₀)⁻¹ * diagGL d) * (k.map σ)⁻¹ := by
    rw [← ha, ← inv_mul_cancel_left (diagGL t) (diagGL d), ← map_mul, ← h_twist, map_mul]
    group
  rw [h_quot]
  exact mul_mem (mul_mem hk (mul_mem (inv_mem hd₀) hd))
    (inv_mem ((map_mem_proIwahori_iff_of_isometry hv).mpr hk))

variable (σ p) in
/-- The polynomial `z` over `F` matches the double cosets `K' s K'` over `F'` and `K t K` over `F`
at the polynomial `P`. Here `K`, `K'` are the pro-`p` Iwahori subgroups `New.proIwahori`, the
double cosets are `New.iwahoriDoubleCoset`, twisted norms (`New.twistedNorm`) are taken with the
endomorphism `σ` of `F` and length `p`, and `ι : F' →+* F`. In the last two fields `γ` has
characteristic polynomial `P` and `a = z γ`. -/
structure IsIwahoriMatchingPolynomial (ι : F' →+* F) (s : Fin N → F'ˣ) (t : Fin N → Fˣ)
    (P z : F[X]) : Prop where
  /-- The twisted norm `z * σ z * ⋯ * σ ^ (p - 1) z` is `X` modulo `P`. -/
  dvd_twistedNorm_sub_X : P ∣ twistedNorm (Polynomial.map σ) p z - X
  /-- If `γ = ι x` and `γ` is the twisted norm of `a`, then `x ∈ K' s K'` exactly when
  `a ∈ K t K`. -/
  mem_iwahoriDoubleCoset_iff : ∀ γ a : GL (Fin N) F, γ.val.charpoly = P → a.val = aeval γ.val z →
    ∀ x : GL (Fin N) F', x.map ι = γ → twistedNorm (GeneralLinearGroup.map σ) p a = γ →
      (x ∈ iwahoriDoubleCoset s ↔ a ∈ iwahoriDoubleCoset t)
  /-- Every `δ ∈ K t K` with twisted norm `γ` has `a⁻¹ * δ ∈ K`, so it lies in the coset `a K`. -/
  inv_mul_mem_proIwahori : ∀ γ a : GL (Fin N) F, γ.val.charpoly = P → a.val = aeval γ.val z →
    ∀ δ ∈ iwahoriDoubleCoset t, twistedNorm (GeneralLinearGroup.map σ) p δ = γ →
      a⁻¹ * δ ∈ proIwahori

/-- Matching at pro-`p` Iwahori level. Let `σ` be a continuous endomorphism of `F` that keeps the
valuation, with `σ ^ p = 1` and `p > 0`. Let `ι : F' →+* F` be a map whose image holds the points
fixed by `σ` (`h_range`), along which `v` restricts to a valuation equivalent to that of `F'`
(`h_val`), and such that every `x` with `v (ι x - 1) < 1` has `ι x = ∏ i < p, σ ^ i y` for a unit
`y` with `v (y - 1) < 1` (`h_norms`). Let `t` over `F` and `s` over `F'` have strictly increasing
valuations, with `ι (diagGL s)` the twisted norm (`New.twistedNorm`) of `diagGL t`. Let `P` be the
characteristic polynomial of `ι x` for `x` in `K' s K'`, or of the twisted norm of a point of
`K t K` (`New.iwahoriDoubleCoset`, with `K`, `K'` the groups `New.proIwahori`). Then some polynomial
`z` matches the two double cosets at `P` (`New.IsIwahoriMatchingPolynomial`): its twisted norm is
`X` modulo `P`, and for `γ` with characteristic polynomial `P` and `a = z γ`, (a) if `γ = ι x` is
the twisted norm of `a`, then `x ∈ K' s K' ↔ a ∈ K t K`; (b) every `δ ∈ K t K` with twisted norm `γ`
lies in `a K`. -/
lemma proIwahori_doubleCoset_match [CompactSpace 𝒪[F]]
    (hv : ∀ x : F, v (σ x) = v x) (hσ : σ ^ p = 1) (hp : 0 < p)
    (hσ_cont : Continuous σ) {ι : F' →+* F}
    (h_range : ∀ x : F, σ x = x → x ∈ ι.range) (h_val : (v.comap ι).IsEquiv v)
    (h_norms : ∀ x : F', v (ι x - 1) < 1 → ∃ y : Fˣ,
      v (y.val - 1) < 1 ∧ ∏ i ∈ range p, (σ ^ i) y = ι x)
    {t : Fin N → Fˣ} {s : Fin N → F'ˣ} (ht_mono : StrictMono fun i : Fin N ↦ v (t i).val)
    (hs_mono : StrictMono fun i : Fin N ↦ v (s i).val)
    (hs_norm : (diagGL s).map ι = twistedNorm (GeneralLinearGroup.map σ) p (diagGL t)) (P : F[X])
    (hP : P ∈ (fun γ : GL (Fin N) F ↦ γ.val.charpoly) ''
      (GeneralLinearGroup.map ι '' iwahoriDoubleCoset s ∪
        twistedNorm (GeneralLinearGroup.map σ) p '' iwahoriDoubleCoset t)) :
    ∃ z : F[X], IsIwahoriMatchingPolynomial σ p ι s t P z := by
  -- Points of `iwahoriDoubleCoset s` and norms from `iwahoriDoubleCoset t` are conjugate under
  -- `proIwahori` to diagonal matrices `ν d`, the norms of `diagGL (t * d)` with
  -- `diagGL d ∈ proIwahori`. The entries `ρ d i` of `ν d` are told apart by their valuations, so
  -- `P` determines them, and `z` interpolates from the entries of `ν d₀` to those of `t * d₀`.
  let ν (d : Fin N → Fˣ) : GL (Fin N) F := twistedNorm (.map σ) p (diagGL (t * d))
  let ρ (d : Fin N → Fˣ) (i : Fin N) : F := ∏ l ∈ range p, (σ ^ l) ((t * d) i)
  have hν (d : Fin N → Fˣ) : ν d = diagonal (ρ d) := twistedNorm_diagGL (t * d) p
  -- A norm `γ` of `δ ∈ K t K` is conjugated to `ν d` by the `k` that twists `δ` to `t * d`.
  have h_of_norm {γ δ : GL (Fin N) F} (hδ : δ ∈ iwahoriDoubleCoset t)
      (hδ_norm : twistedNorm (.map σ) p δ = γ) : ∃ k ∈ proIwahori, ∃ d : Fin N → Fˣ,
        diagGL d ∈ proIwahori ∧ k⁻¹ * δ * k.map σ = diagGL (t * d) ∧ k⁻¹ * γ * k = ν d := by
    subst hδ_norm
    exact exists_twisted_conj_diag_and_twistedNorm_conj hv hσ hp hσ_cont ht_mono hδ
  -- Conjugation keeps the characteristic polynomial, so `P` is that of some `ν d₀`.
  obtain ⟨γ₀, hγ₀_mem, rfl⟩ := hP
  obtain ⟨k₀, -, d₀, hd₀, h_conj₀⟩ : ∃ k ∈ proIwahori, ∃ d : Fin N → Fˣ, diagGL d ∈ proIwahori ∧
      k⁻¹ * γ₀ * k = ν d := by
    rcases hγ₀_mem with ⟨x, hx, rfl⟩ | ⟨δ, hδ, rfl⟩
    · exact exists_conj_map_eq_twistedNorm_diagGL h_val h_norms hs_mono hs_norm hx
    · obtain ⟨k, hk, d, hd, -, h_norm⟩ := h_of_norm hδ rfl
      exact ⟨k, hk, d, hd, h_norm⟩
  have hP : γ₀.val.charpoly = (diagonal (ρ d₀)).charpoly := by
    simp only [← hν, ← h_conj₀, Units.val_mul, coe_units_inv, charpoly_units_conj']
  have h_inj {d : Fin N → Fˣ} (hd : diagGL d ∈ proIwahori) :
      ∀ i l : Fin N, ρ d i = ρ d₀ l → i = l :=
    eq_of_prod_ringHom_pow_apply_eq hv hp ht_mono hd hd₀
  obtain ⟨z, hz⟩ : ∃ z : F[X], ∀ i : Fin N, z.eval (ρ d₀ i) = (t * d₀) i :=
    (exists_eval_eq_iff (ρ d₀) _).mpr fun i j h_eq ↦ by rw [h_inj hd₀ i j h_eq]
  -- If `k` conjugates `γ` to `ν d`, then `k` conjugates `a = z γ` to
  -- `z (ν d₀) = diagGL (t * d₀)`.
  have h_root {γ a : GL (Fin N) F} (hγ : γ.val.charpoly = (diagonal (ρ d₀)).charpoly)
      (ha : a.val = aeval γ.val z) {d : Fin N → Fˣ} (k : GL (Fin N) F)
      (hd : diagGL d ∈ proIwahori) (h_conj : k⁻¹ * γ * k = ν d) :
      k * diagGL (t * d₀) * k⁻¹ = a := by
    have h_diag : (k⁻¹ * γ * k).val = diagonal (ρ d) := by rw [h_conj, hν]
    rw [Units.ext_iff, ha, aeval_eq_conj_diagonal_eval hγ h_diag (h_inj hd) z, funext hz,
      Units.val_mul, Units.val_mul, coe_diagGL]
  simp only [hP]
  refine ⟨z, charpoly_diagonal_dvd_twistedNorm_sub_X hσ (h_inj hd₀) (fun i ↦ rfl) hz,
    ?_, fun γ a hγ ha δ hδ hδ_norm ↦ ?_⟩
  · rintro _ a hγ ha x rfl ha_norm
    refine ⟨fun hx_mem ↦ ?_, fun ha_mem ↦ ?_⟩
    · -- (a), left to right: `a = k * diagGL t * (diagGL d₀ * k⁻¹)`.
      obtain ⟨k, hk, d, hd, h_conj⟩ :=
        exists_conj_map_eq_twistedNorm_diagGL h_val h_norms hs_mono hs_norm hx_mem
      refine mem_doubleCoset.mpr ⟨k, hk, diagGL d₀ * k⁻¹, mul_mem hd₀ (inv_mem hk), ?_⟩
      simp only [← h_root hγ ha k hd h_conj, map_mul, mul_assoc]
    · -- (a), right to left.
      obtain ⟨k, hk, d, hd, h_twist, h_norm⟩ := h_of_norm ha_mem ha_norm
      exact mem_iwahoriDoubleCoset_of_conj_map_eq_twistedNorm hv h_range h_val hs_norm hk hd
        h_twist (h_root hγ ha k hd h_norm) h_norm
  · -- (b): `δ` lies in the coset `a K`.
    obtain ⟨k, hk, d, hd, h_twist, h_norm⟩ := h_of_norm hδ hδ_norm
    exact inv_mul_mem_proIwahori_of_twisted_conj hv hk hd₀ hd h_twist (h_root hγ ha k hd h_norm)

end IwahoriMatching

/-!
## Base change of Iwahori eigenforms at a place with one place above

Base change of Iwahori eigenforms along a step `E'/E` (`New.IsStep E' μ`), at a split place `w` of
`E` where `μ` is trivial and that has exactly one place `u` of `E'` above it, also split. `N` is the
local norm from `(LocField u)ˣ` to `(LocField w)ˣ`.

`New.proIwahori` is the pro-`p` Iwahori subgroup; `New.dominantTorus` the diagonal `t` with
non-decreasing absolute values; `New.IsIwahoriEigen ρ ξ f` says that `f ≠ 0` is fixed by
`New.proIwahori` and that the average of `ρ t f` over it is `ξ t • f` for dominant `t`. For a family
`θ` of `r` characters, `New.torusChar θ` is the character `t ↦ ∏ i, θ i (t i) * |t i| ^ (r - 1 - i)`
of the diagonal torus.
-/

section BaseChangeEigenchar

open Matrix Polynomial Valued Finset Patching

variable {E E' : Type} [Field E] [CMType E] [Field E'] [Algebra E E'] [CMTypeOver E E'] {m : Type _}
  {μ : (𝔸f E)ˣ →* ℂˣ} [Fintype m] [DecidableEq m] {u : FinPlace E'} [hμ : IsStep E' μ]
  {hw : (u.below E).IsSplit} (hu : u.IsSplit)

/-- At a place `u` of `E'` fixed by `τ`, the component at `u` of the `i`-th iterate of `τ` on
finite adeles is the `i`-th iterate of the local action `locMap τ hs` of `τ` on the completion at
`u`, applied to the component at `u`. -/
lemma iterate_adeleMap_apply {τ : Gal(E'/E)} (hs : u.comap τ = u) (i : ℕ) (x : 𝔸f E') :
    (adeleMap τ)^[i] x u = (locMap (τ : E' →+* E') hs)^[i] (x u) :=
  (Function.Semiconj.iterate_right (f := fun x : 𝔸f E' ↦ x u) (adeleMap_apply _ hs) i).eq x

/-- Local norms are onto the `1`-units at a place with one place above. Let `E'/E` be a step, `u`
the only place of `E'` above `w = u.below E` (`h_unique`), and `τ ≠ 1` fix `u`. Then every `x` at
`w` with `v (x - 1) < 1` is a norm `∏ i < [E' : E], (σ ^ i) y` of a unit `y` at `u` with
`v (y - 1) < 1`, where `σ = locMap τ hs` is the action of `τ` on the completion at `u`. -/
lemma exists_local_norm_eq
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u)
    {μ : (𝔸f E)ˣ →* ℂˣ} [IsStep E' μ] {τ : Gal(E'/E)} (hτ : τ ≠ 1)
    (hs : u.comap τ = u) (x : LocField (u.below E))
    (hx : v (locMap (algebraMap E E') rfl x - 1 : LocField u) < 1) :
    ∃ y : (LocField u)ˣ,
      v (y.val - 1) < 1 ∧
      ∏ i ∈ range (Module.finrank E E'), (locMap (τ : E' →+* E') hs ^ i) y =
        locMap (algebraMap E E') rfl x := by
  -- The integral adele `a` that is `x - 1` at `u` and `0` elsewhere is fixed by `τ` and reduces to
  -- `0` at every place, so `τ` is tame at level `a`; then `1 + a` is a norm of some `z ≡ 1`.
  obtain ⟨C, -, h_tame⟩ := exists_isTameAtLevel_intAdeleMap hτ
  set ι : LocField (u.below E) →+* LocField u := locMap (algebraMap E E') rfl
  let a : Ô E' :=
    ⟨singleAdele u (ι x - 1), by simpa +contextual [mem_Ô, ← and_forall_ne u] using hx.le⟩
  have ha_red : ∀ o : FinPlace E', reduceAt o a = 0 := by
    simp +contextual [hx, a, ← and_forall_ne u]
  -- `a` comes from the adele of `E` that is `x - 1` at `w`, as `u` is the only place above `w`
  have ha_range : a.val ∈ (finAdeleIncl E E').range := by
    refine ⟨singleAdele _ (x - 1), ?_⟩
    simp +contextual [DFunLike.ext_iff, ← and_forall_ne u, a, ι, h_unique, adeleMap_apply]
  have ha_fixed : intAdeleMap (τ : E' →+* E') a = a :=
    Subtype.ext (mem_range_finAdeleIncl_iff.mp ha_range τ)
  have h_unit : IsUnit (1 + a) := by
    simp [v.map_one_add_of_lt, ← reduceAt_eq_zero, ha_red]
  obtain ⟨z, hz_one, -, hz⟩ := (h_tame a ha_fixed fun o _ _ ↦
    ha_red o).exists_prod_range_pow_apply_eq
    (.inr isProfiniteRing_intAdeles) h_unit (by simp [ha_fixed]) (by simp)
  refine ⟨z.map ((evalAt u).domRestrict (Ô E')).toMonoidHom, ?_, ?_⟩
  · -- `z ≡ 1` modulo `a`, and `a` reduces to `0` at `u`
    have h_red : reduceAt u a ∣ reduceAt u ((z : Ô E') - 1) := map_dvd (reduceAt u) hz_one
    rw [ha_red u, zero_dvd_iff, reduceAt_eq_zero] at h_red
    simpa using h_red
  · -- read the norm equation `∏ (τ ^ i) z = 1 + a` at `u`
    simpa [iterate_adeleMap_apply hs, a] using congrArg (fun b : Ô E' ↦ evalAt u (b : 𝔸f E')) hz

include hμ in
/-- At a place `u` of `E'` fixed by `τ`, the local action `locMap τ hs` of `τ` on the completion
at `u` has order dividing `[E' : E]`. -/
private lemma locMap_pow_finrank_eq_one {τ : Gal(E'/E)} (hs : u.comap τ = u) :
    locMap (τ : E' →+* E') hs ^ Module.finrank E E' = 1 := by
  -- Read `adeleMap τ ^ [E' : E] = 1` at `u` on the adele that is `x` at `u` and `0` elsewhere.
  refine RingHom.ext fun x ↦ ?_
  simpa [iterate_adeleMap_apply hs] using congrArg
    (fun φ : 𝔸f E' →+* 𝔸f E' ↦ φ (singleAdele u x) u) (adeleMap_pow_finrank_eq_one (σ := τ))

include hμ in
/-- Fixed points of the local action come from below. Let `E'/E` be a step (so Galois of prime
degree), `u` the only place of `E'` above `w = u.below E` (`h_unique`), and `τ ≠ 1` fix `u`. Then
every `x` in the completion at `u` fixed by the local action `locMap τ hs` of `τ` is the image of an
element of the completion at `w`. -/
private lemma mem_range_locMap_of_locMap_eq_self
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u) {τ : Gal(E'/E)}
    (hτ : τ ≠ 1) (hs : u.comap τ = u) {x : LocField u} (hx : locMap (τ : E' →+* E') hs x = x) :
    x ∈ (locMap (algebraMap E E') rfl : LocField (u.below E) →+* LocField u).range := by
  -- The adele that is `x` at `u` and `0` elsewhere is fixed by `τ`, as `τ` fixes `u` and moves
  -- no other place onto `u`. So it comes from a finite adele `y` of `E`, and `x` is the image of
  -- the component of `y` at `w`.
  have h_single : adeleMap (τ : E' →+* E') (singleAdele u x) = singleAdele u x := by
    ext1 o
    obtain rfl | ho := eq_or_ne o u
    · simp [hx, hs, adeleMap_apply]
    · have h_comap_ne : FinPlace.comap (τ : E' →+* E') o ≠ u := by
        rwa [Ne, ← h_unique, below_comap, h_unique]
      simp [h_comap_ne, ho, adeleMap_apply]
  obtain ⟨y, hy⟩ : singleAdele u x ∈ (finAdeleIncl E E').range :=
    mem_range_finAdeleIncl_of_adeleMap_eq hτ h_single
  exact ⟨y (u.below E), by simp_all [← adeleMap_apply]⟩

include hμ in
/-- The local norm as a product of conjugates. At a place `u` of `E'` fixed by `τ ≠ 1`, along a step
`E'/E`, the local norm of `y`, mapped into the completion at `u`, is the product of the conjugates
`(σ ^ i) y`, `i < [E' : E]`, where `σ = locMap τ hs`. -/
private lemma locMap_localNorm_eq_prod {τ : Gal(E'/E)} (hτ : τ ≠ 1) (hs : u.comap τ = u)
    (y : (LocField u)ˣ) :
    locMap (algebraMap E E') rfl (localNorm E u y : LocField (u.below E)) =
      ∏ i ∈ range (Module.finrank E E'), (locMap (τ : E' →+* E') hs ^ i) (y : LocField u) := by
  -- The local norm is the component at `w` of the adelic norm of the idele `y` at `u`, and the
  -- adelic norm is the product of the Galois conjugates, which are the powers of `τ`.
  have h_unfold : (localNorm E u y : LocField (u.below E)) =
      adeleNorm E E' (locIdele u y : 𝔸f E') (u.below E) := rfl
  rw [h_unfold, ← adeleMap_apply, finAdeleIncl_adeleNorm, ← evalAt_apply, map_prod (evalAt u),
    prod_range, ← (bijective_pow_of_ne_one_of_prime_finrank hτ).prod_comp]
  simp [← adeleMap_gal_pow, iterate_adeleMap_apply hs]

include hμ in
/-- Cocycles split at pro-`p` Iwahori level at a place `u` fixed by `τ ≠ 1`, along a step `E'/E`.
Let `ρ` be a retraction of `embedAtSplit hu` at the places above `u.below E` and its conjugate
(`New.IsLocalRetraction`) that carries `galoisGf τ` to the entrywise action of `σ = locMap τ hs`.
Then at the level of the `δ` with `ρ δ ∈ proIwahori`, every `galoisGf τ`-cocycle is a coboundary on
those places (`New.CocyclesSplit`). -/
private lemma cocyclesSplit_comap_proIwahori {τ : Gal(E'/E)} (hτ : τ ≠ 1) (hs : u.comap τ = u)
    {ρ : Gf E' m →* GL (Fin (Fintype.card m)) (LocField u)}
    (hρ_retr : IsLocalRetraction (embedAtSplit hu) ρ (placesAbove E' {u.below E}))
    (hρ_gal : ∀ δ : Gf E' m, ρ (galoisGf τ δ) = (ρ δ).map (locMap (τ : E' →+* E') hs)) :
    CocyclesSplit (Module.finrank E E') (idem (placesAbove E' {u.below E})) (proIwahori.comap ρ)
      (galoisGf τ) := by
  -- Tameness at level `0` gives an integral adele `c` of trace `1`, so the component of `c` at `u`
  -- has `σ`-trace `1`, and a cocycle at `u` is a coboundary `t` there
  -- (`exists_coboundary_proIwahori`). Then `embedAtSplit hu t` splits the cocycle.
  intro δ hδ h_cocycle
  set σ : LocField u →+* LocField u := locMap (τ : E' →+* E') hs
  obtain ⟨C, -, h_tame⟩ := exists_isTameAtLevel_intAdeleMap hτ
  obtain ⟨-, ⟨c, hc_dvd⟩, -⟩ := h_tame 0 (by simp) (by simp)
  have hc_sum : ∑ i ∈ range (Module.finrank E E'), (intAdeleMap (τ : E' →+* E') ^ i) c = 1 := by
    rwa [zero_dvd_iff, sub_eq_zero] at hc_dvd
  have h_trace : ∑ i ∈ range (Module.finrank E E'), (σ ^ i) (c.val u) = 1 := by
    simpa [iterate_adeleMap_apply hs] using congrArg (fun b : Ô E' ↦ evalAt u (b : 𝔸f E')) hc_sum
  have hδ_norm : twistedNorm (.map σ) (Module.finrank E E') (ρ δ) = 1 := by
    rw [← map_twistedNorm ρ hρ_gal, h_cocycle, map_one]
  obtain ⟨t, ht, ht_eq⟩ : ∃ t ∈ proIwahori, ρ δ * t.map σ = t :=
    exists_coboundary_proIwahori (v_locMap_eq_of_surjective _ hs τ.surjective)
      (locMap_pow_finrank_eq_one hs) (mem_Ô.mp c.prop u) h_trace hδ hδ_norm
  obtain ⟨h_supp, h_retract, h_ker⟩ := hρ_retr
  refine ⟨embedAtSplit hu t, ?_, ?_, ?_⟩
  · -- `ρ` retracts `embedAtSplit hu`, so the component at `u` is `t ∈ proIwahori`
    rwa [Subgroup.mem_comap, h_retract]
  · -- `embedAtSplit hu t` is `1` off the places above `w`
    rw [← idem_compl, idem_smul_eq_iff_mem_trivialOn]
    simpa [Gf.trivialOn, Gf.supportedOn, Subgroup.mem_iInf] using h_supp t
  · -- above `w`, being trivial means lying in the kernel of `ρ`, and `t⁻¹ * ρ δ * σ t = 1`
    rw [idem_smul_eq_iff_mem_trivialOn, ← h_ker, MonoidHom.mem_ker, map_mul, map_mul, map_inv,
      hρ_gal, h_retract, mul_assoc, ht_eq, inv_mul_cancel]

/-- At a place `u` of `E'` fixed by `τ`, the twisted norm under `τ` of the adelic polynomial
`1 + idem {u} • (y - 1)`, which is `y` at `u` and `1` elsewhere, read at `u`, is the twisted norm
under the local action `locMap τ hs` of `y` read at `u`. -/
private lemma map_evalAt_twistedNorm_one_add_idem_smul {τ : Gal(E'/E)} (hs : u.comap τ = u)
    (p : ℕ) (y : (𝔸f E')[X]) :
    (twistedNorm (.map (adeleMap (τ : E' →+* E'))) p (1 + idem {u} • (y - 1))).map (evalAt u) =
      twistedNorm (.map (locMap (τ : E' →+* E') hs)) p (y.map (evalAt u)) := by
  -- Both sides are products of conjugates; compare them factor by factor and coefficient by
  -- coefficient.
  simp only [twistedNorm_map_eq_prod, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  ext k
  simp [iterate_adeleMap_apply hs]

/-- The indicators of `K N(t) K` (through `r`) and of `K t K` (through `ρ`) are a matching pair
above `w = u.below E` (`New.IsMatchingPairAbove`), for `t` with strictly increasing `v (t i)`. Here
`K = proIwahori`, `N(t) = localNorm E u ∘ t`, and `ρ`, `r` are the components at `u` and `w` of the
adelic groups `Gf E' m` and `Gf E m` (`baseChangeGf` maps `Gf E m` into `Gf E' m`), renumbered: `ρ`
carries `galoisGf τ` to `locMap τ hs`, keeps characteristic polynomials, and sends a base change to
`r` followed by the inclusion of the completion at `w`. -/
private lemma isMatchingPairAbove_proIwahori
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u)
    (hμ_loc : ∀ x : (LocField (FinPlace.below E u))ˣ, μ (locIdele (u.below E) x) = 1)
    (hw : (u.below E).IsSplit) {τ : Gal(E'/E)} (hτ : τ ≠ 1) (hs : u.comap τ = u)
    {ρ : Gf E' m →* GL (Fin (Fintype.card m)) (LocField u)}
    {r : Gf E m →* GL (Fin (Fintype.card m)) (LocField (u.below E))}
    (hρ_gal : ∀ δ : Gf E' m, ρ (galoisGf τ δ) = (ρ δ).map (locMap (τ : E' →+* E') hs))
    (hρ_val : ∀ g : Gf E' m, (ρ g).val =
      reindexAlgEquiv (LocField u) (LocField u) (Fintype.equivFin m) (g.atPlace u).val)
    (hρ_charpoly :
      ∀ g : Gf E' m, (ρ g).val.charpoly = (↑↑g : Matrix m m (𝔸f E')).charpoly.map (evalAt u))
    (hρ_baseChange : ∀ x : Gf E m, ρ (baseChangeGf x) = (r x).map (locMap (algebraMap E E') rfl))
    {t : Fin (Fintype.card m) → (LocField u)ˣ}
    (ht : StrictMono fun i : Fin (Fintype.card m) ↦ v (t i : LocField u)) :
    IsMatchingPairAbove (n := m) τ μ {u.below E} (proIwahori.comap ρ)
      ((iwahoriDoubleCoset (localNorm E u ∘ t)).indicator 1 ∘ r)
      ((iwahoriDoubleCoset t).indicator 1 ∘ ρ) := by
  -- At `u`, `τ` acts by an isometry `σ` of order dividing `[E' : E]` whose fixed points come from
  -- the completion at `w`, and the norm of `t` is `N(t)`. So `proIwahori_doubleCoset_match` gives a
  -- local polynomial `z`; its lift `1 + idem {u} • (y - 1)` is a root (`isNormRoot_of_one_side`).
  classical
  set σ : LocField u →+* LocField u := locMap (τ : E' →+* E') hs
  set ι : LocField (u.below E) →+* LocField u := locMap (algebraMap E E') rfl
  have hσ_v (x : LocField u) : v (σ x) = v x := v_locMap_eq_of_surjective _ hs τ.surjective x
  refine ⟨?_, ?_⟩
  · -- The indicator of `iwahoriDoubleCoset t` is invariant under twisted conjugation by
    -- `proIwahori`.
    simp +contextual [hρ_gal, hσ_v, map_mem_proIwahori_iff_of_isometry,
      (isHeckeFunction_doubleCoset isOpen_proIwahori _).2]
  · rintro _ ⟨g, hg, rfl⟩ -
    have hNt_mono : StrictMono fun i ↦ v ((localNorm E u ∘ t) i : LocField (u.below E)) := by
      simpa [StrictMono, ← toNormedField.norm_lt_iff] using ht
    have h_Nm : (diagGL (localNorm E u ∘ t)).map ι =
        twistedNorm (.map σ) (Module.finrank E E') (diagGL t) :=
      Units.ext (by simp [ι, σ, locMap_localNorm_eq_prod hτ hs])
    -- At `u`, the element `g` comes from the double coset of `N(t)` or is a norm from that of `t`.
    have hg_mem : ρ g ∈ .map ι '' iwahoriDoubleCoset (localNorm E u ∘ t) ∪
        twistedNorm (.map σ) (Module.finrank E E') '' iwahoriDoubleCoset t := by
      rcases hg with ⟨x, hx, rfl⟩ | ⟨δ, hδ, rfl⟩
      · exact Or.inl ⟨r x, Set.mem_of_indicator_ne_zero hx, (hρ_baseChange x).symm⟩
      · exact Or.inr ⟨ρ δ, Set.mem_of_indicator_ne_zero hδ, (map_twistedNorm ρ hρ_gal _ δ).symm⟩
    -- So there is a polynomial `z` over `LocField u` of norm `X` modulo the characteristic
    -- polynomial of `ρ g`, such that `γ ↦ z(γ)` matches the two double cosets.
    obtain ⟨z, hz_dvd, hz_iff, hz_coset⟩ :=
      proIwahori_doubleCoset_match hσ_v (locMap_pow_finrank_eq_one hs) hμ.out.pos (by fun_prop)
        (fun x hx ↦ mem_range_locMap_of_locMap_eq_self h_unique hτ hs hx)
        (isEquiv_comap_locMap (algebraMap E E') rfl) (exists_local_norm_eq h_unique hτ hs) ht
        hNt_mono h_Nm _ ⟨ρ g, hg_mem, hρ_charpoly g⟩
    -- Lift `z` to an adelic `y`; `1 + idem {u} • (y - 1)` is `y` at `u` and `1` elsewhere.
    obtain ⟨y, rfl⟩ := map_surjective (evalAt u) (fun x ↦ ⟨singleAdele u x, by simp⟩) z
    have h_dvd : (↑↑g : Matrix m m (𝔸f E')).charpoly.map (evalAt u) ∣
        (twistedNorm (.map (adeleMap τ)) (Module.finrank E E') (1 + idem {u} • (y - 1))).map
          (evalAt u) - X := by
      rwa [map_evalAt_twistedNorm_one_add_idem_smul hs]
    have hz_off : ∀ u' : FinPlace E', u'.below E ∉ ({u.below E} : Set (FinPlace E)) →
        (1 + idem {u} • (y - 1)).map (evalAt u') = 1 := by simp_all
    -- A root at `u` alone is a root above `w` and its conjugate (`h_root`), and the unitary `a`
    -- that it attaches to `γ` has component `y(γ)` at `u` (`h_comp`).
    obtain ⟨h_root, h_comp⟩ :=
      hμ.isNormRoot_of_one_side (n := m) (T := {u.below E}) rfl (by simpa using hμ_loc)
        (by simpa using hw) hz_off (by simpa [h_unique] using h_dvd)
    refine ⟨1 + idem {u} • (y - 1), h_root, fun γ a hγ ha ↦ ?_⟩
    have ha_u : (ρ a).val = aeval (ρ γ).val (y.map (evalAt u)) := by
      rw [hρ_val a, hρ_val γ, aeval_algHom_apply, h_comp γ a ha u rfl]
      simp
    have hγ_u : (ρ γ).val.charpoly = (↑↑g : Matrix m m (𝔸f E')).charpoly.map (evalAt u) := by
      rw [hρ_charpoly, hγ]
    have h_norm_u (b : Gf E' m) (hb : twistedNorm (galoisGf τ) (Module.finrank E E') b = γ) :
        twistedNorm (.map σ) (Module.finrank E E') (ρ b) = ρ γ := by
      rw [← map_twistedNorm ρ hρ_gal, hb]
    refine ⟨fun x hx hNm ↦ ?_, fun δ hδ_norm hδ_ne ↦ ?_⟩
    · -- (a): `x` is in the double coset of `N(t)` at `w` iff `a` is in that of `t` at `u`
      exact if_congr
        (hz_iff _ _ hγ_u ha_u _ (by rw [← hx, hρ_baseChange]) (h_norm_u a hNm)) rfl rfl
    · -- (b): a point `δ` of the double coset of `t` of norm `γ` lies in `a * proIwahori`
      simpa using hz_coset _ _ hγ_u ha_u _ (Set.mem_of_indicator_ne_zero hδ_ne)
        (h_norm_u δ hδ_norm)

/-- Matching local data at a place with one place above. Let `E'/E` be a step, `w = u.below E` split
(`hw`) with `μ` trivial at `w` (`hμ_loc`), and `u` the only place above `w` (`h_unique`), split
(`hu`). Then the indicators of `K N(t) K` at `w` and `K' t K'` at `u`, with `K`, `K'` the pro-`p`
Iwahori subgroups and `N(t) = localNorm E u ∘ t`, are matching local data (`New.IsLocalMatching`)
for the dominant `t` whose valuations `v (t i)` increase strictly. -/
lemma isLocalMatching_proIwahori
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u)
    (hμ_loc : ∀ x : (LocField (FinPlace.below E u))ˣ, μ (locIdele (u.below E) x) = 1) :
    IsLocalMatching (n := m) μ {u.below E} (embedAtSplit hw) (embedAtSplit hu) proIwahori proIwahori
      {t : dominantTorus | StrictMono fun i : Fin (Fintype.card m) ↦ v (t.val i).val}
      (fun t : dominantTorus ↦ (iwahoriDoubleCoset (localNorm E u ∘ t)).indicator 1)
      fun t : dominantTorus ↦ (iwahoriDoubleCoset t.val).indicator 1 := by
  classical
  -- Everything is read at `u`, where some `τ ≠ 1` acts by an isometry of order dividing `[E' : E]`
  -- whose fixed points come from the completion at `w`. The local results
  -- `cocyclesSplit_comap_proIwahori` and `isMatchingPairAbove_proIwahori` then give the splitting
  -- of cocycles and the matching of the two double cosets.
  let ε : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  -- `ρ` and `r` are the components at `u` and at `w`, renumbered; they retract the embeddings.
  set ρ : Gf E' m →* GL (Fin (Fintype.card m)) (LocField u) :=
    (reindexGL ε).toMonoidHom.comp (Gf.atPlace u)
  set r : Gf E m →* GL (Fin (Fintype.card m)) (LocField (u.below E)) :=
    (reindexGL ε).toMonoidHom.comp (Gf.atPlace (u.below E))
  obtain ⟨h_retr_w, h_retr_u, h_level⟩ := isLocalRetraction_ofSplitPlace m h_unique hu hw
  have hρ_retr : IsLocalRetraction (embedAtSplit hu) ρ (placesAbove E' {u.below E}) := by
    simp_all [IsLocalRetraction, ρ, ε]
  have hr_retr : IsLocalRetraction (embedAtSplit hw) r {u.below E} := by
    simp_all [IsLocalRetraction, r, ε]
  obtain ⟨τ, hτ⟩ := hμ.exists_gal_ne_one (E := E) (E' := E')
  have hs : u.comap τ = u := (h_unique _).mp (below_comap τ u)
  -- `ρ` carries `galoisGf τ` to the entrywise action of `τ` at `u`, and a base change to `r`
  -- followed by the inclusion of the completion at `w`.
  have hρ_gal (δ : Gf E' m) : ρ (galoisGf τ δ) = (ρ δ).map (locMap (τ : E' →+* E') hs) :=
    congrArg (reindexGL ε) (atPlace_galoisGf τ δ hs)
  have hρ_charpoly (g : Gf E' m) :
      (ρ g).val.charpoly = (↑↑g : Matrix m m (𝔸f E')).charpoly.map (evalAt u) :=
    (charpoly_reindex ε (g.atPlace u).val).trans (charpoly_map _ (evalAt u))
  have hρ_baseChange (x : Gf E m) :
      ρ (baseChangeGf x) = (r x).map (locMap (algebraMap E E') rfl) := rfl
  have h_stable (k : Gf E' m) : ρ (galoisGf τ k) ∈ proIwahori ↔ ρ k ∈ proIwahori := by
    rw [hρ_gal]
    exact map_mem_proIwahori_iff_of_isometry (v_locMap_eq_of_surjective _ hs τ.surjective)
  -- The component at `u` of the base change of `g` is the component at `w`, mapped into the
  -- completion at `u`.
  have h_baseChange :
      (Subgroup.comap ρ proIwahori).comap baseChangeGf = Subgroup.comap r proIwahori := by
    ext g
    simp only [Subgroup.mem_comap, hρ_baseChange]
    exact map_mem_proIwahori_iff_of_isEquiv (isEquiv_comap_locMap (algebraMap E E') rfl)
  -- `ρ` is continuous, as renumbering the entries of a matrix is, and `proIwahori` is open
  have h_open : (Subgroup.comap ρ proIwahori).IsOpen := by
    have h_reindex : Continuous fun M : Matrix m m (LocField u) ↦ M.submatrix ε.symm ε.symm := by
      fun_prop
    exact isOpen_proIwahori.preimage (.comp (.units_map _ h_reindex) (by fun_prop))
  have h_le_level : Subgroup.comap ρ proIwahori ≤ localLevel m (placesAbove E' {u.below E}) := by
    rintro g ⟨hg_int, -⟩
    simpa [h_level, mem_intGL, reindex_equiv ε.symm, ρ] using hg_int
  -- Both indicators are bi-invariant, as double cosets of the open group `proIwahori`.
  exact ⟨τ, hτ, r, ρ, ⟨fun t ↦ ⟨isHeckeFunction_doubleCoset isOpen_proIwahori _,
      isHeckeFunction_doubleCoset isOpen_proIwahori _⟩, hr_retr, hρ_retr, Set.finite_singleton _,
      h_stable⟩,
    h_baseChange, h_open, Subgroup.comap ρ proIwahori, ⟨le_rfl, h_le_level⟩,
    cocyclesSplit_comap_proIwahori hu hτ hs hρ_retr hρ_gal, fun t ht ↦
      isMatchingPairAbove_proIwahori h_unique hμ_loc hw hτ hs hρ_gal (fun _ ↦ rfl) hρ_charpoly
        hρ_baseChange ht⟩

/-- The operators of dominant double cosets multiply like the torus. Let `ρ` be a smooth
representation of `GL_N` over the completion of a number field at `o`, and `s`, `t` elements of
`New.dominantTorus`. On vectors `x` fixed by `New.proIwahori`, applying the operator of the double
coset of `t` and then that of `s` is applying that of `s * t`. -/
private lemma heckeFun_iwahoriDoubleCoset_mul {F : Type} [Field F] [NumberField F] {o : FinPlace F}
    {N : ℕ} (ρ : Rep ℂ (GL (Fin N) (LocField o))) [IsSmoothRep ρ.ρ] {s t : Fin N → (LocField o)ˣ}
    (hs : s ∈ dominantTorus) (ht : t ∈ dominantTorus) (x : ρ)
    (hx : x ∈ levelSpace ρ.ρ proIwahori) :
    heckeFun ρ.ρ proIwahori ((iwahoriDoubleCoset s).indicator 1)
        (heckeFun ρ.ρ proIwahori ((iwahoriDoubleCoset t).indicator 1) x) =
      heckeFun ρ.ρ proIwahori ((iwahoriDoubleCoset (s * t)).indicator 1) x := by
  -- Each operator is `iwahoriDegree` times the mean of a translate; the means multiply by
  -- `compactMean_diagGL_compactMean_diagGL`, and the degrees multiply.
  have h_deg : iwahoriDegree t * iwahoriDegree s = iwahoriDegree (s * t) := by
    simp [prod_mul_distrib, div_mul_div_comm, mul_comm]
  simp only [hs, ht, hx, mul_mem, heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul, map_smul,
    compactMean_mem_levelSpace, compactMean_diagGL_compactMean_diagGL, smul_smul, h_deg]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
attribute [-simp] mem_levelSpace exists_const MonoidHom.coe_comp in
/-- Base change keeps an Iwahori eigencharacter. Let `E'/E` be a step with `E'` containing a
primitive `5040`-th root of unity (`HasPrimitiveRoot5040`). Let `w = u.below E` be split (`hw`) with
`μ` trivial at `w` (`hμ_loc`), and let `u` be the only place above `w` (`h_unique`), split (`hu`).
If `f`, an element of `localFormRep (stdSpace E m) κ hw` (the forms of weight `κ`, as a
representation of `GL` at `w`), is an Iwahori eigenvector at `w` (`New.IsIwahoriEigen`) with
character `torusChar θ`, some form `f'` over `E'` is (a) an eigenform, (b) a weak base change of `f`
off `w` and its conjugate, and (c) an Iwahori eigenvector at `u` with character
`torusChar (θ i ∘ N)`, `N = localNorm E u`. -/
lemma exists_baseChange_isIwahoriEigen
    (h_unique : ∀ u' : FinPlace E', FinPlace.below E u' = u.below E ↔ u' = u)
    (hμ_loc : ∀ x : (LocField (FinPlace.below E u))ˣ, μ (locIdele (u.below E) x) = 1)
    [HasPrimitiveRoot5040 E'] {κ : Weight E} {f : localFormRep (stdSpace E m) κ hw}
    {θ : Fin (Fintype.card m) → (LocField (u.below E))ˣ →* ℂˣ}
    (hf : IsIwahoriEigen (localFormRep (stdSpace E m) κ hw) (torusChar θ) f) :
    ∃ f' : (stdSpace E' m).forms κ.baseChange, ∃ P : FinPlace E' → ℂ[X],
      -- (a) `f'` is an eigenform
      IsEigenform f'.val P ∧
      -- (b) it is a weak base change of `f` away from the place below `u`
      IsWeakBaseChange μ {u.below E} f.val f'.val ∧
      -- (c) at `u` its characters are those of `f` composed with the local norm
      IsIwahoriEigen (localFormRep (stdSpace E' m) κ.baseChange hu)
        (torusChar fun i : Fin (Fintype.card m) ↦ (θ i).comp (localNorm E u)) f' := by
  -- Apply `exists_isWeakBaseChange_of_matching` to the double cosets of
  -- `isLocalMatching_proIwahori`. For dominant `t`, the operator of the double coset of `t` is
  -- `iwahoriDegree t` times the operator of `IsIwahoriEigen`
  -- (`heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul`), and the local norm keeps absolute
  -- values. Any strictly dominant `t₀` serves as the distinguished index.
  obtain ⟨hf_ne, hf_level, hf_eigen⟩ := hf
  obtain ⟨t₀, ht₀, -⟩ :=
    exists_iwahoriHeckeHom_injective (localFormRep (stdSpace E' m) κ.baseChange hu)
      (v_uniformizer u)
  have h_dom (n : ℕ) (t : Fin n → (LocField u)ˣ) :
      localNorm E u ∘ t ∈ dominantTorus ↔ t ∈ dominantTorus := by
    simp [dominantTorus, Monotone, ← toNormedField.norm_le_iff]
  refine (exists_isWeakBaseChange_of_matching f
    (isLocalMatching_proIwahori (hw := hw) hu h_unique hμ_loc) id
    (fun a ↦ iwahoriDegree a.val * torusChar θ (localNorm E u ∘ a)) ⟨t₀, ht₀.monotone⟩ ht₀
    ?comm ?stable ?trace).imp ?eigen
  case comm =>
    -- the operators of dominant elements multiply like the torus, which is commutative
    intro s t
    have hNs : localNorm E u ∘ s.val ∈ dominantTorus := (h_dom _ s.val).mpr s.prop
    have hNt : localNorm E u ∘ t.val ∈ dominantTorus := (h_dom _ t.val).mpr t.prop
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [heckeFun_iwahoriDoubleCoset_mul (localFormRep (stdSpace E m) κ hw) hNs hNt x hx,
        heckeFun_iwahoriDoubleCoset_mul (localFormRep (stdSpace E m) κ hw) hNt hNs x hx, mul_comm]
    · rw [heckeFun_iwahoriDoubleCoset_mul (localFormRep (stdSpace E' m) κ.baseChange hu) s.prop
          t.prop x hx,
        heckeFun_iwahoriDoubleCoset_mul (localFormRep (stdSpace E' m) κ.baseChange hu) t.prop
          s.prop x hx, mul_comm]
  case stable =>
    -- dominant times strictly dominant is strictly dominant
    intro s t ht
    refine ⟨s * t, ?_, fun x hx ↦ ?_,
      heckeFun_iwahoriDoubleCoset_mul (localFormRep (stdSpace E' m) κ.baseChange hu) s.prop t.prop⟩
    · simpa [Pi.mul_def] using s.prop.mul_strictMono ht (by simp [zero_lt_iff]) (by simp)
    · rw [id_eq, heckeFun_iwahoriDoubleCoset_mul (localFormRep (stdSpace E m) κ hw)
        ((h_dom _ s.val).mpr s.prop) ((h_dom _ t.val).mpr t.prop) x hx]
      simp [Function.comp_def, Pi.mul_def]
  case trace =>
    -- The space contains `f ≠ 0`, and the operator has one non-zero generalised eigenvalue on it.
    intro W hfW _ h_maps
    refine trace_restrict_ne_zero (c := iwahoriDegree t₀ * (torusChar θ (localNorm E u ∘ t₀) : ℂ))
      (by simp [prod_ne_zero_iff]) (fun h0 ↦ ?_) (fun x hx ↦ ?_) h_maps
    · -- `f` lies in the space, being fixed by `proIwahori` and an eigenvector of each operator;
      -- so the space is not `⊥`, as `f ≠ 0`
      apply hf_ne
      rw [← Submodule.mem_bot ℂ, ← h0, Submodule.mem_inf, mem_heckeGenEigenspace]
      refine ⟨⟨hf_level, fun a ↦ ?_⟩, hfW⟩
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨1, by simp [a.prop, h_dom, hf_level, hf_eigen, mul_smul]⟩
    · exact (mem_heckeGenEigenspace.mp (Submodule.mem_inf.mp hx).1).2 _
  case eigen =>
    -- Cancel `iwahoriDegree t ≠ 0`; the character `torusChar θ (localNorm E u ∘ ·)` is that of the
    -- characters `(θ i).comp (localNorm E u)`.
    rintro f' ⟨P, ⟨hf'_ne, hf'_poly⟩, h_same, ⟨h_fixed, h_val⟩, -⟩
    refine ⟨P, ⟨hf'_ne, hf'_poly⟩, h_same, ne_of_apply_ne Subtype.val hf'_ne, h_fixed, ?_⟩
    simpa [h_fixed, mul_smul, prod_eq_zero_iff, torusChar, Pi.monoidHomMulEquiv,
      MonoidHom.comp_apply, coe_normAbsChar_locField] using h_val

end BaseChangeEigenchar

end New

end GrhPort5

-- Lib.Weil.DualPair.FiniteAction
section GrhPort6

/-!
# Weil representation of unitary pairs: finite action, sums, negation and change of point

This file studies the Weil representation `New.pairWeil` S T a b of a pair of unitary groups on
data on Hom(S,T). Here S and T are hermitian spaces of ranks n and n′, Hom(S,T) is the space of
n′ × n matrices, and θ denotes the theta functional. The file describes the action of finite points
on named data. It also describes the behaviour of the action and of θ when a space is split as a
sum, when the form of one space is negated, and when a point is moved.

## Main definitions and results

* `New.pairWeil_schrodingerOp_of_mem_supportedOn`: a pair supported on `A` and its conjugate
  (`New.Gf.supportedOn`) replaces `Ψ` by `Ψ (h⁻¹ · g)`, up to an explicit scalar.
* `New.pairWeil_schrodingerOp_of_mem`: an integral pair (`New.stdLevel`) moves `Ψ` and the vector
  together.
* `New.conj_weilMultiplier_of_eq_neg`, `New.exists_theta_negSource`: negation conjugates the
  multiplier and θ, up to a factor; `New.pairWeil_negSource`: it intertwines the actions of the pair
  once the characters are changed.

Notions from other files:
* `New.pairWeil`: The representation ω_{a,b}(g, h) = a(det h) b(det g)⁻¹ ω(`onHom` (g, h)); the
  scalar is `New.pairChar a b (g, h)`.
* `New.weilMultiplier`: Δ(g) = Δ_f(g_f) ∏_τ conj(det d_τ), with d_τ the block of g_τ on the negative
  coordinates.
* `New.Space.boxProd`: the product f₁ ⊠ f₂ of data on two blocks of coordinates.
* `New.Space.ϱ`, `New.Space.ω`, `New.Space.vacElem`: The Heisenberg operators, the Weil
  representation and the vacuum vector of the space of data `New.𝒮 V`.

## Relation to the literature

Known; see `Lib.Weil.DualPair.GaloisLaw` for sources.
-/

noncomputable section

namespace New

/-!
## Action of finite points of a pair on named data

The action `New.pairWeil S T a b` of a pair `(g, h)`, finite or integral at `A`, on named data. Let
`A` be a set of finite places disjoint from its conjugate. A Schwartz–Bruhat function `Ψ` above `A`
(`New.IsSchwartzBruhat`) names the operator `(S.hom T).schrodingerOp A Ψ` on the space of data of
Hom(S, T).

* `New.pairWeil_eq_smul_of_projOn_eq`, `New.SiegelWeil.projOn_pairWeil`: the action on vectors that
  are vacua above `A` (fixed by `New.Space.projOn`).
-/

section PairFinite

open NumberField Matrix GeneralLinearGroup Kronecker Unitary Fintype Gf G Space

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {A : Set (FinPlace E)}

/-! ### Supports, integrality and determinants -/

/-- For unitary `g`, the determinant on the conjugate of `A` is `x̄⁻¹`, with `x = detOn A g` the
idele equal to `det g` on `A` and to `1` elsewhere. -/
lemma Exchange.detOn_preimage_star (g : Gf E n) :
    detOn (star ⁻¹' A) g.val = star (detOn A g.val)⁻¹ := by
  ext <;> simp [detOn, cutGL, star_idem, ← det_conjTranspose, inv_eq_left_inv g.prop]

@[simp↓]
lemma onHom_snd_inv_mulVec {p : G E s × G E s'} (x : n' × n → 𝔸f E) :
    (G.onHom p).2⁻¹.val.val *ᵥ x = matrixToVec (p.2.2⁻¹.val.val * vecToMatrix x * p.1.2.val.val) :=
  kronecker_mulVec_eq_matrixToVec ..

@[simp]
lemma G.onHom_atPlace {p : G E s × G E s'} {w : FinPlace E} :
    ((onHom p).2.atPlace w).val = (p.2.2.atPlace w).val ⊗ₖ (p.1.2⁻¹.atPlace w).valᵀ := rfl

/-- If the finite parts of both members of a pair are supported on `A` and its conjugate, so is the
finite part of their image `x ↦ h x g⁻¹` under `G.onHom`. -/
@[simp↓]
lemma G.onHom_mem_supportedOn {A : Set (FinPlace E)} {p : G E s × G E s'}
    (hg : p.1.2 ∈ supportedOn n A) (hh : p.2.2 ∈ supportedOn n' A) :
    (onHom p).2 ∈ supportedOn (n' × n) A := by
  simp only [supportedOn, Subgroup.mem_iInf, MonoidHom.mem_ker] at hg hh ⊢
  exact fun w hw ↦ Units.ext (by simp [onHom_atPlace, hg w hw, hh w hw])

/-- If both members of a pair are integral at the place `w`, that is, lie in `localIntGL`, so is
their image under `G.onHom`. -/
@[simp]
lemma G.onHom_atPlace_mem {p : G E s × G E s'} {w : FinPlace E}
    (hg : p.1.2.atPlace w ∈ localIntGL n w) (hh : p.2.2.atPlace w ∈ localIntGL n' w) :
    (onHom p).2.atPlace w ∈ localIntGL (n' × n) w := by
  simp_all [mem_intGL, ← map_inv, ← Prod.snd_inv, mul_mem]

/-! ### Scalars and the finite multiplier -/

variable (n) in
/-- The scalar matrices, as a homomorphism from the finite adeles of norm one to `Gf E n`. -/
noncomputable def scalarFin : unitary (𝔸f E) →* Gf E n :=
  MonoidHom.codRestrict (MonoidHom.comp (GeneralLinearGroup.scalar n) Unitary.toUnits) (U 1)
    (by simp [star_mul_self_of_mem, U])

/-- Scalar finite points are central in the finite adelic unitary group. -/
lemma Seesaw.commute_scalarFin {ν : unitary (𝔸f E)} (g : Gf E n) : Commute (scalarFin n ν) g :=
  Subtype.ext (scalar_commute ..)

/-- Let `A` be disjoint from its conjugate. For `g` supported on `A` and its conjugate, the
determinant `detFin s g` of the adelic point `(1, g)` is `divStar x = x / x̄` with `x = detOn A g`,
the idele equal to `det g` on `A` and to `1` elsewhere. -/
lemma G.detFin_of_mem_supportedOn {A : Set (FinPlace E)} (hA : Set.IsConjDisjoint A) {g : Gf E n}
    (hg : g ∈ supportedOn n A) : detFin s g = divStar (detOn A g.val) := by
  -- `g` is `1` outside the disjoint sets `A` and `star ⁻¹' A`, so `det g` is a product of two parts
  have h_split :
      (det (s := s) (1, g)).val = (detOn A g.val).val * (detOn (star ⁻¹' A) g.val).val := by
    ext w
    · simp [↓det_fst]
    by_cases hw : w ∈ A
    · simp [↓det_atPlace, hw, show star w ∉ A from Set.disjoint_left.1 hA hw]
    by_cases hw_star : star w ∈ A
    · simp [↓det_atPlace, hw, hw_star]
    · simp [↓det_atPlace, hw, hw_star, mem_supportedOn.1 hg w hw hw_star]
  exact Subtype.ext (by rwa [Exchange.detOn_preimage_star] at h_split)

/-- The adelic point with trivial real part and scalar finite part `ν` has matrix `(1, ν)` times the
identity. -/
lemma G.adeleMatrix_scalarFin (ν : unitary (𝔸f E)) :
    adeleMatrix (s := s) (1, scalarFin n ν) = ((1, ν.val) : 𝔸 E) • 1 := by
  aesop (add simp [scalarFin, Matrix.one_apply])

/-- Take the pair of scalar finite points `ν` in `U(S)` and `ν'` in `U(T)`, with trivial archimedean
parts. `New.G.onHom` sends it to the scalar finite point `ν' / ν` on `Hom(S, T)`. -/
lemma G.onHom_scalarFin (ν ν' : unitary (𝔸f E)) :
    (onHom ((1, scalarFin n ν), 1, scalarFin n' ν') : G E (homSigns s s')) =
      (1, scalarFin (n' × n) (ν' / ν)) := by
  apply ext_adeleMatrix
  -- both sides are the scalar matrix `(1, ν' / ν) • 1`
  have h_inv : ((1, scalarFin n ν) : G E s)⁻¹ = (1, scalarFin n ν⁻¹) := by simp [← map_inv]
  rw [adeleMatrix_onHom, h_inv, adeleMatrix_scalarFin, adeleMatrix_scalarFin, adeleMatrix_scalarFin]
  simp [smul_kronecker, kronecker_smul, smul_smul, div_eq_mul_inv, mul_comm]

end

variable {E : Type*} [Field E] [CMType E] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {A : Set (FinPlace E)} [WeilData E] {S : Space E n s}
  {T : Space E n' s'} {a b : AutChar E}

/-- The finite multiplier `finMultiplier`, written Δ_f, of the image `G.onHom (g, 1)`, which acts on
Hom(S,T) by x ↦ x g⁻¹, is Δ_f(g_f⁻¹)^(n'), where n' is the rank of the second space. -/
lemma finMultiplier_onHom_left {g : G E s} :
    finMultiplier (G.onHom (s' := s') (g, 1)).2 = finMultiplier g.2⁻¹ ^ card n' := by
  -- `finMultiplier g` is `chiFin (det u)` for `u` saturating `g` or its transpose. If `u` saturates
  -- `g⁻¹`, then `1 ⊗ₖ u` saturates `1 ⊗ₖ g⁻¹`, the transpose of `onHom (g, 1)`, and
  -- `det (1 ⊗ₖ u) = det u ^ card n'`.
  let u : GL n (𝔸f E) := (saturatingElem g.2⁻¹.val).val
  let φ : Matrix n n (𝔸f E) →+* Matrix (n' × n) (n' × n) (𝔸f E) :=
    { toFun u := (1 : Matrix n' n' (𝔸f E)) ⊗ₖ u
      map_one' := one_kronecker_one
      map_mul' u v := by simp [← mul_kronecker_mul]
      map_zero' := kronecker_zero _
      map_add' := kronecker_add _ }
  let Φ : GL n (𝔸f E) →* GL (n' × n) (𝔸f E) := Units.map φ.toMonoidHom
  have h_sat : IsSaturating (Ô E).matrix (Φ g.2⁻¹.val) (Φ u) :=
    (saturatingElem g.2⁻¹.val).prop.map_of_le_comap φ fun x hx i ↦ by
      aesop (add simp Matrix.one_apply)
  have h_transpose : (G.onHom (s' := s') (g, 1)).2.val.val = (φ g.2⁻¹.val.val)ᵀ := by
    aesop (add simp [onHom_snd, Matrix.one_apply])
  have h_det : (Φ u).det = u.det ^ card n' := by simp [Φ, φ, Units.ext_iff, det_kronecker]
  rw [finMultiplier, h_sat.glMultiplier_transpose h_transpose, h_det, map_pow]
  rfl

/-- Let `f` be a vacuum above `A`, that is, fixed by the projection `projOn A`. An integral pair
`(g, h)` of finite points supported on `A` and its conjugate acts on `f` through `pairWeil` by the
scalar a(det h) · b(det g)⁻¹, where `detFin` is the determinant of a finite point. -/
lemma pairWeil_eq_smul_of_projOn_eq {g : Gf E n} {h : Gf E n'} {f : 𝒮 (S.hom T)}
    (A : Set (FinPlace E)) (hf : (S.hom T).projOn A f = f) (hg : g ∈ stdLevel E n ⊓ supportedOn n A)
    (hh : h ∈ stdLevel E n' ⊓ supportedOn n' A) :
    pairWeil S T a b (g, h) f = (a.val (detFin s' h) * (b.val (detFin s g))⁻¹).val • f := by
  -- `ω` of the image fixes `f`, as the image is integral and supported on `A` and `star A`
  rw [pairWeil_apply, onHom_fin,
    omega_eq_self_of_mem_stdLevel _ (onHom_mem_supportedOn hg.2 hh.2) hf
      (by simp_all [mem_stdLevel_iff])]
  simp

/-- If the finite part of the image `onHom p` is integral at the places of `A` (lies in
`localIntGL`), then `pairWeil S T a b p` maps a vector fixed by the projection `projOn A` onto vacua
above `A` to a vector that is again fixed by it. -/
lemma SiegelWeil.projOn_pairWeil {f : 𝒮 (S.hom T)} (hf : (S.hom T).projOn A f = f)
    (p : G E s × G E s') (hp : ∀ w ∈ A, (onHom p).2.atPlace w ∈ localIntGL (n' × n) w) :
    (S.hom T).projOn A (pairWeil S T a b p f) = pairWeil S T a b p f := by
  rw [pairWeil_apply, map_smul, ← omega_projOn _ hp, hf]

/-! ### The action on named data -/

/-- Let `A` be disjoint from its conjugate, `Ψ` a Schwartz–Bruhat function above `A`, and `g`, `h`
finite points supported on `A` and its conjugate. Let `pairWeil` be the representation
(g, h) ↦ a(det h) b(det g)⁻¹ ω(x ↦ hxg⁻¹) on 𝒮 of `S.hom T`, the space of n' × n matrices, and let
`schrodingerOp A Ψ` be the operator Ψ⊗ on that 𝒮. Then `pairWeil` at `(g, h)` applied to
`schrodingerOp A Ψ f` equals `schrodingerOp A Ψ' f`, with Ψ'(x) = Ψ(h⁻¹ x g), times the factor
`χ_S (det h) / χ_T (det g) * |det g| ^ (n' / 2) / |det h| ^ (n / 2)`. Here determinants are on `A`
(`detOn`), `ideleAbs` is the idele norm, `χ_S = a.spaceChar n` and `χ_T = b.spaceChar n'`, with
`a.spaceChar k` the base change of `a` times `υ⁻ᵏ`. -/
lemma pairWeil_schrodingerOp_of_mem_supportedOn (hA : A.IsConjDisjoint) {Ψ : (n' × n → 𝔸f E) → ℂ}
    [hΨ : IsSchwartzBruhat A Ψ] {g : Gf E n} {h : Gf E n'} (hg : g ∈ supportedOn n A)
    (hh : h ∈ supportedOn n' A) (f : 𝒮 (S.hom T)) :
    pairWeil S T a b (g, h) ((S.hom T).schrodingerOp A Ψ f) =
      ((a.spaceChar (card n)).val (detOn A h.val) / (b.spaceChar (card n')).val (detOn A g.val) *
          √(ideleAbs (detOn A g.val)) ^ card n' / √(ideleAbs (detOn A h.val)) ^ card n : ℂ) •
        (S.hom T).schrodingerOp A (fun x : n' × n → 𝔸f E ↦
          Ψ (matrixToVec (h⁻¹.val.val * vecToMatrix x * g.val.val))) f := by
  let u : Gf E (n' × n) := (onHom ((1, g), 1, h) : G E (homSigns s s')).2
  -- the matrix of `u` is the Kronecker product `h ⊗ₖ g⁻¹ᵀ`
  have h_det : detOn A u.val = detOn A h.val ^ card n / detOn A g.val ^ card n' :=
    eq_div_of_mul_eq' (by aesop (add simp [u, det_kronecker, det_ne_zero]))
  -- `a (det h)` and `b (det g)` are values of the base changes at `detOn A h` and `detOn A g`
  have h_scalar : pairChar (s := s) (s' := s') a b ((1, g), 1, h) *
        (starRingEnd ℂ) (chiAdelic (detOn A u.val)) =
      (a.spaceChar (card n)).val (detOn A h.val) / (b.spaceChar (card n')).val (detOn A g.val) *
        √(ideleAbs (detOn A g.val)) ^ card n' / √(ideleAbs (detOn A h.val)) ^ card n := by
    rw [h_det, map_div, map_pow, map_pow]
    simp [detFin_of_mem_supportedOn hA, AutChar.spaceChar, AutChar.baseChange_apply_coe_toFun, hg,
      hh,
      chiAdelic, mul_pow, field, ← Complex.inv_eq_conj, Circle.norm_coe]
  -- `ω u` moves `Ψ` to `Ψ (u⁻¹ ·)`, with the factor `conj (chiAdelic (detOn A u))`
  rw [pairWeil_apply, onHom_fin, omega_schrodingerOp_of_mem_supportedOn hA _
    (onHom_mem_supportedOn hg hh), smul_smul, h_scalar]
  simp only [onHom_snd_inv_mulVec]

/-- Let `A` be a set of finite places disjoint from its conjugate, `Φ` a Schwartz–Bruhat function of
finite adelic vectors above `A`, and Φ⊗ = `schrodingerOp A Φ` the operator on `𝒮 S` that is the
combination of Heisenberg operators whose coefficients have `schrodingerCombination` equal to Φ. If
`g` is an adelic unitary whose finite part `g_f` lies in GL_n(O_w) at every w ∈ A, then `ω g` sends
Φ⊗ f to (Φ ∘ g_f⁻¹)⊗ (ω g f) for every f. -/
lemma Space.omega_schrodingerOp_of_mem (hA : A.IsConjDisjoint) {Φ : (n → 𝔸f E) → ℂ}
    [IsSchwartzBruhat A Φ] {g : G E s} (hg : ∀ w ∈ A, g.2.atPlace w ∈ localIntGL n w) (f : 𝒮 S) :
    S.ω g (S.schrodingerOp A Φ f) = S.schrodingerOp A (fun x : n → 𝔸f E ↦ Φ (↑g.2⁻¹ *ᵥ x))
      (S.ω g f) := by
  classical
  -- By `omega_schrodingerOp` the datum moves by `g` and the vector becomes `ω g` of the name of the
  -- moved box function. As `g` is integral on `A`, it preserves the box and commutes with
  -- `projOn A`.
  have h_box : (fun x : n → 𝔸f E ↦ boxIndicator n A (g.2 *ᵥ x)) = boxIndicator n A :=
    funext fun x ↦ by simp [mulVec_mem_integralBox g.2 hg]
  rw [(omega_schrodingerOp hA S g f).2, h_box, schrodingerOp_boxIndicator hA, omega_projOn S hg,
    schrodingerOp_projOn]

/-- Let `A` be disjoint from its conjugate and `Ψ` Schwartz–Bruhat above `A`. For an integral pair
`(g, h)` (finite parts in `stdLevel`), `pairWeil` sends `schrodingerOp A Ψ f`, the vector named by
`Ψ` on `f`, to the vector named by `x ↦ Ψ (h⁻¹ x g)` on the image of `f` under `pairWeil`. -/
lemma pairWeil_schrodingerOp_of_mem (hA : A.IsConjDisjoint) {Ψ : (n' × n → 𝔸f E) → ℂ}
    [hΨ : IsSchwartzBruhat A Ψ] {g : G E s} {h : G E s'} (hg : g.2 ∈ stdLevel E n)
    (hh : h.2 ∈ stdLevel E n') (f : 𝒮 (S.hom T)) :
    pairWeil S T a b (g, h) ((S.hom T).schrodingerOp A Ψ f) =
      (S.hom T).schrodingerOp A (fun x : n' × n → 𝔸f E ↦
          Ψ (matrixToVec ((↑h.2⁻¹ : Matrix n' n' (𝔸f E)) * vecToMatrix x *
            (g.2 : Matrix n n (𝔸f E)))))
        (pairWeil S T a b (g, h) f) := by
  rw [pairWeil_apply, pairWeil_apply, map_smul,
    omega_schrodingerOp_of_mem hA fun w _ ↦ onHom_atPlace_mem (mem_stdLevel_iff.1 hg w)
      (mem_stdLevel_iff.1 hh w)]
  simp only [onHom_snd_inv_mulVec]

end PairFinite

/-!
## Pairs under sums of spaces, negation of a form and change of point

* `New.negSource`: the change of coordinates `x ↦ (1, u⁻¹) x` from Hom(S⁻,T) to Hom(S,T), with
  u ∈ Ô of norm −1 and S⁻ = `S.neg` the space with the negated form; `negSource.map` pulls data
  on Hom(S,T) back to data on Hom(S⁻,T).
* `New.theta_boxProd_target`, `New.theta_boxProd_source`: θ of a product f ⊠ f' of data is
  θ(f)θ(f').
-/

section PairSumNegation

open NumberField Matrix WeilData Space Equiv CoordChange Fintype G Fock ComplexConjugate Weil Int

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n n' n₁ n₂ : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁]
  [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ}
  {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n} {S V : Space E n s} {V₁ : Space E n₁ s₁}
  {V₂ : Space E n₂ s₂} {T : Space E n' s'} (a b b' : AutChar E) {g : G E s} {g₁ : G E s₁}
  {g₂ : G E s₂}

omit [WeilData E] in
/-- A vector x on pairs of indices is a rational point of Hom(S,T) exactly when the matrix
x_T · x · x_S⁻¹ has rational entries, x_S = `S.x` and x_T = `T.x` being the points of S and T, their
matrices in GL(𝔸); the point of Hom(S,T) is x_T ⊗ (x_S⁻¹)ᵀ. -/
lemma Space.mem_ratVectors_hom {x : n' × n → 𝔸 E} :
    x ∈ (S.hom T).ratVectors ↔ T.x.val * vecToMatrix x * S.x⁻¹.val ∈ ratMatrices E n' n := by
  simp [mem_ratVectors_iff, hom, kronecker_mulVec_eq_matrixToVec, mem_ratVectors, mem_ratMatrices,
    matrixToVec]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁]
  [Fintype n₂] [DecidableEq n₂] in
/-- Let the bijection `e : n₁ ⊕ n₂ ≃ n` split the signs `s` into `s₁` and `s₂`. Then the induced
bijection `n₁ × n' ⊕ n₂ × n' ≃ n × n'` splits the signs `homSigns s' s` into `homSigns s' s₁` and
`homSigns s' s₂`. -/
lemma homSigns_sum_target (hs : s ∘ e = s₁ ⊕ᵥ s₂) :
    homSigns s' s ∘ (sumProdDistrib n₁ n₂ n').symm.trans (e.prodCongr (Equiv.refl n')) =
      homSigns s' s₁ ⊕ᵥ homSigns s' s₂ := by
  ext (⟨i, j⟩ | ⟨i, j⟩) : 1
  · simpa [pairSign] using congrFun hs (Sum.inl i)
  · simpa [pairSign] using congrFun hs (Sum.inr i)

omit [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] in
/-- The signs of Hom(V₁ ⊕ V₂, T), for signs `s₁`, `s₂` and `s'` of V₁, V₂ and T, split into those of
Hom(V₁, T) and Hom(V₂, T). -/
lemma homSigns_sum_source :
    homSigns (s₁ ⊕ᵥ s₂) s' ∘ (prodSumDistrib n' n₁ n₂).symm = homSigns s₁ s' ⊕ᵥ homSigns s₂ s' := by
  ext (⟨i, j⟩ | ⟨i, j⟩) <;> rfl

/-! ### Sums -/

section Sums

variable (T)

/-- Let e split the coordinates of V compatibly with the signs (s ∘ e = s₁ ⊕ s₂). Suppose the point
of V, meaning its matrix x in GL_n(𝔸) with xᴴJx = diag(s) at the infinite places and 1 at the finite
places, becomes block diagonal when reindexed along e, with blocks the points of V₁ and V₂. Then for
data f on Hom(T,V₁) and f' on Hom(T,V₂), θ on Hom(T,V) of the product f ⊠ f' is θ(f)θ(f'); the
product is taken along the splitting of the coordinates of Hom(T,V) induced by e, which keeps the
signs by `New.homSigns_sum_target`. -/
lemma theta_boxProd_target (hs : s ∘ e = s₁ ⊕ᵥ s₂) (T : Space E n' s')
    (h_block : V.x.val.submatrix e e = fromBlocks V₁.x 0 0 V₂.x)
    (f : 𝒮 (T.hom V₁)) (f' : 𝒮 (T.hom V₂)) :
    (T.hom V).θ (boxProd (homSigns_sum_target hs) f f') = (T.hom V₁).θ f * (T.hom V₂).θ f' :=
  -- The point of `Hom(T, V)` is block diagonal, as the point of `V` is.
  theta_boxProd _ (by simp_all [Space.hom, ← ext_iff]) f f'

/-- For data f on Hom(V₁,T) and f' on Hom(V₂,T), θ on Hom(V₁ ⊕ V₂, T) of the product f ⊠ f' is
θ(f)θ(f'). The product is taken along the splitting `New.homSigns_sum_source` of the coordinates. It
is induced by the identity of the index set n₁ ⊕ n₂ of V₁ ⊕ V₂. -/
lemma theta_boxProd_source (f : 𝒮 (V₁.hom T)) (f' : 𝒮 (V₂.hom T)) :
    ((V₁.sum V₂).hom T).θ (boxProd homSigns_sum_source f f') = (V₁.hom T).θ f * (V₂.hom T).θ f' :=
  theta_boxProd _ (by simp [Space.hom, Space.sum, blockGL, ← ext_iff]) f f'

/-- On Hom(V₁ ⊕ V₂, T), the block diagonal element with blocks g₁ and g₂ acts on a product f ⊠ f'
factor by factor: ω_{bb',a}(g,h)(f ⊠ f') = ω_{b,a}(g₁,h)f ⊠ ω_{b',a}(g₂,h)f' for data f, f' on
Hom(V₁,T), Hom(V₂,T). -/
lemma pairWeil_boxProd_source (h : G E s') (f : 𝒮 (V₁.hom T)) (f' : 𝒮 (V₂.hom T)) :
    pairWeil (V₁.sum V₂) T (b * b') a (G.sum (g₁, g₂), h) (boxProd homSigns_sum_source f f') =
      boxProd homSigns_sum_source (pairWeil V₁ T b a (g₁, h) f)
        (pairWeil V₂ T b' a (g₂, h) f') := by
  -- The determinant of a block matrix splits the scalar factor; `omega_boxProd` splits the action.
  have det_eq : (G.sum (g₁, g₂)).det = g₁.det * g₂.det := by simp [Subtype.ext_iff]
  have h_ω : ((V₁.sum V₂).hom T).ω (onHom (G.sum (g₁, g₂), h)) (boxProd homSigns_sum_source f f') =
      boxProd homSigns_sum_source ((V₁.hom T).ω (onHom (g₁, h)) f)
        ((V₂.hom T).ω (onHom (g₂, h)) f') :=
    omega_boxProd _ (by simp_all [adeleMatrix_inv, stdForm, ← ext_iff]) f f'
  simp [pairWeil_apply, det_eq, h_ω]
  module

/-- Let e split the coordinates of V compatibly with the signs, and let g be block diagonal along e
with blocks g₁, g₂. Then on Hom(T,V), ω_{a,bb'}(h,g)(f ⊠ f') = ω_{a,b}(h,g₁)f ⊠ ω_{a,b'}(h,g₂)f' for
data f, f' on Hom(T,V₁), Hom(T,V₂). -/
lemma pairWeil_boxProd_target (hs : s ∘ e = s₁ ⊕ᵥ s₂) (T : Space E n' s') (a b b' : AutChar E)
    (h_block : g.adeleMatrix.submatrix e e = fromBlocks g₁.adeleMatrix 0 0 g₂.adeleMatrix)
    (h : G E s') (f : 𝒮 (T.hom V₁)) (f' : 𝒮 (T.hom V₂)) :
    pairWeil T V a (b * b') (h, g) (boxProd (homSigns_sum_target hs) f f') =
      boxProd (homSigns_sum_target hs) (pairWeil T V₁ a b (h, g₁) f)
        (pairWeil T V₂ a b' (h, g₂) f') := by
  -- The determinant of a block matrix splits the scalar factor; `omega_boxProd` splits the action.
  have det_eq : g.det = g₁.det * g₂.det := by
    simpa [Subtype.ext_iff] using congrArg Matrix.det h_block
  have h_omega : (T.hom V).ω (G.onHom (h, g)) (boxProd (homSigns_sum_target hs) f f') =
      boxProd (homSigns_sum_target hs) ((T.hom V₁).ω (G.onHom (h, g₁)) f)
        ((T.hom V₂).ω (G.onHom (h, g₂)) f') :=
    omega_boxProd _ (by simp_all [← ext_iff]) f f'
  simp [pairWeil_apply, det_eq, h_omega]
  module

end Sums

/-! ### Negation of the source -/

lemma normNegOne_inv : normNegOne⁻¹.val.val = -star (normNegOne.val.val : 𝔸f E) := rfl

/-- The negation change of coordinates from Hom(S⁻,T) to Hom(S,T): x ↦ (1, u⁻¹)x, u the chosen
element of Ô of norm −1. It conjugates the bicharacter β of the Heisenberg group, so it induces an
antilinear map `negSource.map` from data on Hom(S,T) to data on Hom(S⁻,T). -/
noncomputable def negSource : CoordChange E conj (homSigns s s') (homSigns (-s) s') where
  φ := ContinuousAddEquiv.mk' (Homeomorph.smul (normNegOneIdele E)⁻¹) (by simp)
  realEquiv := ContinuousAddEquiv.refl (InfinitePlace E × n' × n → ℂ)
  finEquiv := ContinuousAddEquiv.mk' (Homeomorph.smul (normNegOne (E := E))⁻¹) (by simp)
  apply_adelicSum := by
    simp [adelicSum, Units.smul_def, Subring.smul_def, normNegOneIdele, mul_left_comm,
      ContinuousAddEquiv.mk', funext_iff]
  beta_realEquiv := by
    simp [↓Heisenberg.conj_beta, realHeisenberg, dotProduct, signMatrix, neg_add_eq_sub, pairSign,
      mulVec_diagonal]
  vac_realEquiv := by simp
  selfDualAddChar_finEquiv := by
    simp [dotProduct, Units.smul_def, Subring.smul_def, normNegOne_inv, mul_left_comm, mul_assoc,
      mul_comm normNegOne.val.val, ContinuousAddEquiv.mk', ← Complex.inv_eq_conj,
      ← AddChar.map_neg_eq_inv]
  dot_finEquiv := by
    simp [dotProduct, Units.smul_def, Subring.smul_def, normNegOne_inv, mul_left_comm, mul_assoc,
      mul_comm normNegOne.val.val, ContinuousAddEquiv.mk']
  finEquiv_mem := by
    simp [stdLattice, intVectors, mem_Ô, Units.smul_def, Subring.smul_def, isUnit_Ô.1,
      ContinuousAddEquiv.mk']

omit [WeilData E] in
lemma G.neg_snd : g.neg.2 = g.2 := by
  -- Comparing matrix entries, rather than `rfl`, keeps the kernel from unfolding the groups.
  refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
  rw [← adeleMatrix_snd, adeleMatrix_neg, adeleMatrix_snd]

/-- If g and g₁ lie in the adelic unitary groups of opposite signs s = −t and have the same
matrix, then the complex conjugate of Δ(g₁) is υ(det g₁) Δ(g), where Δ = `weilMultiplier` and υ is
the splitting character restricted to norm one ideles (`upsilonU1`). -/
lemma conj_weilMultiplier_of_eq_neg {g : G E s} {t : n → ℤˣ} {g₁ : G E t} (hs : s = -t)
    (h_mat : g.adeleMatrix = g₁.adeleMatrix) :
    conj (weilMultiplier g₁) = upsilonU1.val g₁.det * weilMultiplier g := by
  subst hs
  obtain rfl : g = g₁.neg := ext_adeleMatrix (h_mat.trans g₁.adeleMatrix_neg.symm)
  -- Split `upsilonU1 (det g₁)` into the determinants at the infinite places, which have modulus
  -- one, and the value of `υ` at the finite part. In the three `simp` calls below,
  -- `-implicitDefEqProofs` keeps the kernel from unfolding the groups.
  have υ_split : (upsilonU1.val g₁.det : ℂ) =
      (∏ w : InfinitePlace E, (g₁.1 w).val.val.det) * υ.val (finIdeleIncl g₁.2.val.det) := by
    -- `det g₁` has the valuations of its finite part, and modulus one at the infinite places
    rw [upsilonU1_apply, upsilon_eq_prod_mul_of_v_eq g₁.2.val.det
      (by simp -implicitDefEqProofs [-coe_det])]
    simp -implicitDefEqProofs [-coe_det]
  -- Negation exchanges the positive and the negative block, and at an infinite place the negative
  -- minor is `det` times the conjugate of the positive one. It keeps the finite part.
  have h_real (w : InfinitePlace E) :
      conj (realMultiplier (g₁.1 w)) = (g₁.1 w).val.val.det * realMultiplier (g₁.neg.1 w) := by
    simp -implicitDefEqProofs [G.neg, MulEquiv.prodCongr, ← units_ne_iff_eq_neg, realMultiplier,
      U.principalMinor_compl]
  have h_fin :
      conj (finMultiplier g₁.2) = υ.val (finIdeleIncl g₁.2.val.det) * finMultiplier g₁.neg.2 := by
    rw [G.neg_snd, upsilon_mul_finMultiplier]
  rw [weilMultiplier, weilMultiplier, map_mul, map_prod, υ_split, h_fin,
    Finset.prod_congr rfl fun w _ ↦ h_real w, Finset.prod_mul_distrib]
  ring

omit [WeilData E] in
@[simp]
lemma G.det_neg : g.neg.det = g.det := by simp [Subtype.ext_iff]

/-- Let S⁻ = `S.neg` be the space with signs −s and matrix −J. Let `negSource.map` be the antilinear
map from data on Hom(S,T) to data on Hom(S⁻,T) induced by the change of coordinates x ↦ (1, u⁻¹)x,
with u in Ô of norm −1. This map carries ω_{a,b}(g,h) f to ω_{a⁻¹υ^n, b⁻¹υ^(n')}(g⁻,h) applied to
the image of f; these are the characters that belong to the inverse splitting characters. Here υ is
`New.WeilData.upsilonU1`, g⁻ = `New.G.neg` g is the element of signs −s with the same matrix as g,
and n, n' are the ranks of S and T. -/
lemma pairWeil_negSource (h : G E s') (f : 𝒮 (S.hom T)) :
    pairWeil S.neg T (a⁻¹ * upsilonU1 ^ card n) (b⁻¹ * upsilonU1 ^ card n') (g.neg, h)
        (negSource.map f) =
      negSource.map (pairWeil S T a b (g, h) f) := by
  -- `negSource` is a scalar map, so it intertwines the two actions on vectors, hence on data up to
  -- the ratio of the multipliers (`CoordChange.map_omega`), which `conj_weilMultiplier_of_eq_neg`
  -- computes.
  have h_signs : homSigns (-s) s' = -homSigns s s' := by simp [funext_iff, pairSign]
  have h_mat : (onHom (g.neg, h)).adeleMatrix = (onHom (g, h)).adeleMatrix := by simp [← map_inv]
  have ω_eq : negSource.map ((S.hom T).ω (onHom (g, h)) f) =
      (upsilonU1.val (onHom (g, h)).det : ℂ) •
        (S.neg.hom T).ω (onHom (g.neg, h)) (negSource.map f) :=
    negSource.map_omega (by simp [negSource, h_mat, ContinuousAddEquiv.mk', mulVec_smul])
      (conj_weilMultiplier_of_eq_neg h_signs h_mat) f
  -- `det (onHom (g, h)) = det h ^ n * (det g)⁻¹ ^ n'`, so the powers of `upsilonU1` in the new
  -- characters give the factor in `ω_eq`; conjugation inverts the values of `a` and `b`.
  have h_char : conj (pairChar a b (g, h)) * (upsilonU1.val (onHom (g, h)).det : ℂ) =
      pairChar (a⁻¹ * upsilonU1 ^ card n) (b⁻¹ * upsilonU1 ^ card n') (g.neg, h) := by
    simp [det_onHom, Circle.norm_coe, ← Complex.inv_eq_conj, field]
  rw [pairWeil_apply, pairWeil_apply, map_smulₛₗ, ω_eq, smul_smul, h_char]

variable (S T)

/-- There is a complex number `c` of modulus one such that, for every datum `f` on `Hom(S, T)`, the
theta functional `θ` of `Hom(S⁻, T)` (with `S⁻ = S.neg`) at `c • negSource.map f` is the complex
conjugate of `θ f` for `Hom(S, T)`. Here `negSource.map` is the antilinear map from data on
`Hom(S, T)` to data on `Hom(S⁻, T)` induced by the change of coordinates x ↦ (1, u⁻¹)x, where u is
the chosen element of Ô of norm −1. -/
lemma exists_theta_negSource :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∀ f : 𝒮 (S.hom T), (S.neg.hom T).θ (c • negSource.map f) = conj ((S.hom T).θ f) := by
  -- `negSource` matches the rational points of the two spaces, so `θ f = c * conj (θ (map f))`
  -- with `‖c‖ = 1` (`CoordChange.exists_theta_omega_map` with `g = 1`).
  have h_rat (x : n' × n → 𝔸 E) (hx : (negSource (s := s) (s' := s')).φ x ∈ (S.hom T).ratVectors) :
      (1 : G E (homSigns (-s) s')) • x ∈ (S.neg.hom T).ratVectors := by
    simp [Space.neg, mem_ratVectors_hom] at hx ⊢
    rwa [← smul_mul, ← T.x.1.mul_smul]
  obtain ⟨c, hc, hθ⟩ := negSource.exists_theta_omega_map (S.hom T) (S.neg.hom T) 1 h_rat
  exact ⟨conj c, by simpa using hc, fun f ↦ by simp [hθ f]⟩

/-! ### Change of point -/

open Kronecker in
/-- Change of point for a pair. If the points of `S` and `T` are moved by `γ` and `γ'`, the theta
kernel for the characters `a` (of `det h`) and `b` (of `det g⁻¹`) at `(g, h)` becomes
`b (det γ) a (det γ')⁻¹` times the old kernel at `(γ g, γ' h)`. -/
lemma Space.pairTheta_move (S : Space E n s) (T : Space E n' s') (a b : AutChar E) (γ g : G E s)
    (γ' h : G E s') (f : 𝒮 (S.hom T)) :
    pairTheta (S.move γ) (T.move γ') a b f (g, h) =
      b.val γ.det * (a.val γ'.det : ℂ)⁻¹ * pairTheta S T a b f (γ * g, γ' * h) := by
  -- The point of the moved space is that of `Hom(S, T)` times `x ↦ γ' x γ⁻¹`. The two spaces have
  -- the same space of data, so `f` may be read on either.
  have h_point : (T.x.val * γ'.adeleMatrix) ⊗ₖ (γ⁻¹.adeleMatrix * S.x⁻¹.val)ᵀ =
      T.x.val ⊗ₖ S.x⁻¹.valᵀ * (G.onHom (γ, γ')).adeleMatrix := by
    rw [G.adeleMatrix_onHom, ← mul_kronecker_mul, transpose_mul]
  have h_hom : (S.move γ).hom (T.move γ') = (S.hom T).move (G.onHom (γ, γ')) := by
    simpa only [hom, move, Space.mk.injEq, true_and] using Units.ext h_point
  have h_theta (f' : 𝒮 (S.hom T)) : ((S.move γ).hom (T.move γ')).θ f' =
      (S.hom T).θ ((S.hom T).ω (G.onHom (γ, γ')) f') :=
    (congrArg (fun V : Space E (n' × n) (homSigns s s') ↦ V.θ f') h_hom).trans (theta_move ..)
  have h_char : pairChar a b (g, h) =
      b.val γ.det * (a.val γ'.det : ℂ)⁻¹ * pairChar a b (γ * g, γ' * h) := by simp [field]
  calc pairTheta (S.move γ) (T.move γ') a b f (g, h)
      = (S.hom T).θ ((S.hom T).ω (G.onHom (γ, γ')) (pairWeil S T a b (g, h) f)) := h_theta _
    _ = pairChar a b (g, h) * (S.hom T).θ ((S.hom T).ω (G.onHom (γ * g, γ' * h)) f) := by
        rw [pairWeil_apply, map_smul, map_smul, rep_apply_apply, ← map_mul, Prod.mk_mul_mk,
          smul_eq_mul]
    _ = b.val γ.det * (a.val γ'.det : ℂ)⁻¹ * pairTheta S T a b f (γ * g, γ' * h) := by
        rw [h_char, pairTheta, pairWeil_apply, map_smul, smul_eq_mul, mul_assoc]

end PairSumNegation

end New

end

end GrhPort6

-- Lib.GaloisRep.Main.AttachedRepresentations
section GrhPort7

/-!
# Attached Galois representations: traces, characteristic polynomials and rank one

This file sets up the statement that eigenforms on a definite unitary group have attached Galois
representations. Here `ιℓ` identifies `ℂ` with an algebraic closure of `ℚ_ℓ`, and `P` is a system of
complex polynomials, one for each finite place. A continuous representation `ρ` with non-degenerate
trace form, with an open map `j` to the Galois group, is attached to `P` when, along most Frobenius
elements (the filter `New.mostFrobenii`), its characteristic polynomials approach `ιℓ (P w)`. The
file shows that the characteristic polynomials are then determined by `P`, so two attached
representations have the same traces. It also shows that the representation attached to an
eigenform on the definite unitary group of rank one is the avatar of an algebraic Hecke character.

## Main definitions and results

* `New.GaloisRep.Attached`: a representation `ρ` of a topological group `H`, together with a map `j`
  from `H` to the Galois group (by default the identity), is attached to `P`. This means that `ρ` is
  continuous, has a non-degenerate trace form (`New.IsTraceNondeg`), `j` is open, and along most
  Frobenius elements the characteristic polynomials of `ρ` approach `ιℓ (P w)`.
* `New.GaloisRep.SphericalCompat`: the statement that an attached representation exists, and that
  every attached representation satisfies `New.GaloisRep.IsCompatibleAt` (unramified or crystalline,
  Hodge–Tate jumps, Hecke polynomial) at a place `w` where the form is spherical.
* `New.GaloisRep.Attached.tendsto_charpoly_coeff`: `ιℓ (P w)` tends to `det (X - ρ x)` as the
  Frobenius element at `w` tends to `j x`.
* `New.GaloisRep.Attached.trace_eq`: two representations attached to `P` have the same traces.
* `New.IsRankOneCharacter`: the infinity type of an algebraic Hecke character `θ` and its values at
  split places are read off from a form on `U(1)` and its weight.
* `New.GaloisRep.Attached.exists_det_eq_avatar`: in rank one, an attached representation is the
  avatar of such a character `θ`.

Notions from other files:
* `New.Ω`: an algebraic closure of `ℚ`.
* `New.Gf E n`: the finite adelic points of the definite unitary group of the CM field `E`.
* `New.IsEigenform f P`: `f ≠ 0`, and at almost all `w` of prime norm, `w` is split and `f` is
  spherical with Hecke polynomial `P w` (`New.HasHeckePolyAt`).
* `New.mostFrobenii E`: a filter on triples `(w, A, s)` of a place `w` of prime norm, a place `A` of
  `Ω` over `w` and a geometric Frobenius element `s` at `A` (`New.FrobeniusDatum`). "Most" means:
  every non-empty open set of the Galois group has a non-empty open part `O` such that, for almost
  all `w`, the property holds for every triple with `s` in `O`.
* `New.mostFrobeniiAt E g`: the same filter, refined by the condition that `s` lies near `g`.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` for sources.
-/

/-! ## Attached representations and the existence statement -/

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Field E] [NumberField E] [Algebra E Ω]
  [Fintype n] [DecidableEq n]

/-- The representation `ρ` of `H`, read in the Galois group through a map `j`, is attached to the
system `P` of complex polynomials indexed by the finite places of `E`: `ρ` is continuous with
non-degenerate trace form, `j` is open, and for every `η > 0` the coefficients of
`det (X - ρ x) - ιℓ (P w)` have norm at most `η` for most Frobenius data `(w, A, s)` and all `x`
with `j x = s`. When `j` is omitted, `H` is the Galois group itself and `j` is the identity. -/
structure Attached (P : FinPlace E → Polynomial ℂ) {H : Type} [Group H] [TopologicalSpace H]
    (ρ : H →* GL n (PadicAlgCl ℓ)) (j : H → Gal(Ω/E) := by exact id) : Prop where
  /-- The representation is continuous. -/
  continuous : Continuous ρ
  /-- The trace form of the representation is non-degenerate. -/
  isTraceNondeg : IsTraceNondeg ρ
  /-- The map to the Galois group is open. -/
  isOpenMap : IsOpenMap j
  /-- Let `η > 0`. For most Frobenius data, with place `w` and Frobenius element `s`, and all `x`
  with `j x = s`, all coefficients of `det (X - ρ x) - ιℓ (P w)` have norm at most `η`. -/
  eventually_norm_coeff_le ⦃η : ℝ⦄ (hη : 0 < η) :
    ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, ∀ x : H, j x = y.frob →
      ∀ i : ℕ, ‖((ρ x).val.charpoly - (P y.place).map ιℓ.toRingHom).coeff i‖ ≤ η

variable {E : Type} [Field E] [CMType E] [Algebra E Ω] in
/-- The local conditions on the Galois representation `r` at a place `A` of `Ω` over `w`, for a
function `f` of weight `κ` on the unitary group, with values in the space `WeylIndex n κ.1 → ℂ` of
the weight-`κ` representation, and the rank `N`: `r` is unramified or crystalline at `A`; it has the
Hodge–Tate jumps of `κ` in rank `N`; and if `w` is split and `f` has Hecke polynomial `Q` at `w`,
then `ιℓ Q` kills the action through `r` of every geometric Frobenius element `s` at `A`
(`PolyKillsAt`). -/
def IsCompatibleAt {κ : Weight E} (f : Gf E n → WeylIndex n κ.1 → ℂ) (N : ℕ)
    (w : FinPlace E) (r : GalRep ℓ E n) (A : ValuationSubring Ω) : Prop :=
  IsGoodAt r A ∧ HasJumpsAt r A (jumps κ N) ∧
  ∀ (hw : star w ≠ w) (Q : Polynomial ℂ), HasHeckePolyAt f w hw Q →
    ∀ s : Gal(Ω/E), IsFrob A w.q s⁻¹ → PolyKillsAt r A s (Q.map ιℓ.toRingHom)

variable (E n : Type) [Field E] [CMType E] [Algebra E Ω] [Fintype n] [DecidableEq n] in
/-- Every eigenform `f` of any weight `κ` on the standard definite unitary group
(`f ∈ (stdSpace E n).forms κ`: the right stabiliser of `f` is open, and `f (γ g)` is the weight-`κ`
action of a global `γ` on `f g`), with system of Hecke polynomials `P`, has an attached Galois
representation; and if `f` is spherical at `w`, every representation attached to `P` satisfies the
local conditions `IsCompatibleAt` in rank `N` at every place of `Ω` over `w`. -/
def SphericalCompat (N : ℕ) (w : FinPlace E) : Prop :=
  ∀ ⦃P : FinPlace E → Polynomial ℂ⦄ ⦃κ : Weight E⦄ ⦃f : Gf E n → WeylIndex n κ.1 → ℂ⦄,
    f ∈ (stdSpace E n).forms κ → IsEigenform f P →
      (∃ r : GalRep ℓ E n, Attached P r) ∧
      ∀ ⦃r : GalRep ℓ E n⦄, Attached P r →
        f ∈ sphericalAt (rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)) w →
        ∀ A : ValuationSubring Ω, IsPlaceOver A w → IsCompatibleAt f N w r A

section
variable {E : Type} [Field E] [CMType E] [Algebra E Ω]

/-- Let `E` be a CM field, `f` a function of weight `κ` on the finite adelic unitary group, `r` an
`ℓ`-adic representation of `Gal(Ω/E)` and `A` a place of `Ω`. If `r` satisfies the local conditions
`IsCompatibleAt` for `f` at `A`, then `r` is good at `A` (`IsGoodAt`): it is trivial on the inertia
group of `A` if `ℓ` is a unit at `A`, and its restriction to the decomposition group of `A` is
crystalline along every embedding of `Ω` in the algebraic closure of `ℚ_ℓ` that induces `A`
(`PadicPlaceEmbedding`). The rank `N` and the finite place `w` of `E` play no role here. -/
lemma IsCompatibleAt.isGoodAt {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ} {N : ℕ}
    {w : FinPlace E} {r : GalRep ℓ E n} {A : ValuationSubring Ω}
    (h_compat : IsCompatibleAt f N w r A) : IsGoodAt r A :=
  h_compat.1

/-- Let `E` be a CM field with a chosen CM type, and let `r` be an `ℓ`-adic representation of
`Gal(Ω/E)` satisfying `IsCompatibleAt f N w r A`, the local conditions at the place `A` of `Ω` for a
function `f` of weight `κ` on the unitary group `Gf E n`, in rank `N`. Then `r` has Hodge–Tate jumps
`jumps κ N` at `A`: for each local datum at `A` with embedding `e` and each `g ∈ Gal(ℚ̄_ℓ/ℚ_ℓ)`, the
jumps of `r` at `g`, with multiplicity, are given by the embedding `σ = ιℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in
`ℂ`. They are {j − 1 − λ_j} if `σ` is in the CM type and {λ_j + N − j} otherwise (1 ≤ j ≤ N), where
λ is the highest weight of `κ` at the place of `σ`. -/
lemma IsCompatibleAt.hasJumpsAt {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ} {N : ℕ}
    {w : FinPlace E} {r : GalRep ℓ E n} {A : ValuationSubring Ω}
    (h_compat : IsCompatibleAt f N w r A) : HasJumpsAt r A (jumps κ N) := by
  obtain ⟨-, h_jumps, -⟩ := h_compat
  exact h_jumps

/-- Suppose `r` satisfies `IsCompatibleAt f N w r A`, the local conditions at the place `A` of `Ω`
for the function `f` of weight `κ` on the unitary group in rank `N`. Suppose also that `w` is split
(`star w ≠ w`), that `f` has Hecke polynomial `Q` at `w`, and that `s⁻¹` is an arithmetic Frobenius
at `A` for the norm `w.q` of `w`, so that `s` is a geometric Frobenius. Then `ιℓ Q`, the image of
`Q` under the fixed isomorphism `ιℓ : ℂ ≃ ℚ̄_ℓ`, kills `s` at `A` for `r` (`PolyKillsAt`):
`(ιℓ Q)(r s) = 0` if `ℓ` is a unit at `A`, and otherwise the corresponding condition on Weil pairs
holds. -/
lemma IsCompatibleAt.polyKillsAt {κ : Weight E} {f : Gf E n → WeylIndex n κ.1 → ℂ} {N : ℕ}
    {w : FinPlace E} {r : GalRep ℓ E n} {A : ValuationSubring Ω}
    (h_compat : IsCompatibleAt f N w r A) {hw : star w ≠ w} {Q : Polynomial ℂ}
    (hQ : HasHeckePolyAt f w hw Q) {s : Gal(Ω/E)} (hs : IsFrob A w.q s⁻¹) :
    PolyKillsAt r A s (Q.map ιℓ.toRingHom) := by
  obtain ⟨-, -, h_kills⟩ := h_compat
  exact h_kills hw Q hQ s hs

/-- Assume `SphericalCompat E n N w`: every eigenform of any weight on the standard definite unitary
group has an attached Galois representation, and local conditions hold in rank `N` at places over
`w` where the form is spherical. Then an eigenform `f` of weight `κ` with Hecke polynomials `P` has
an attached `ℓ`-adic Galois representation. -/
lemma SphericalCompat.exists_attached {P : FinPlace E → Polynomial ℂ} {κ : Weight E}
    {f : Gf E n → WeylIndex n κ.1 → ℂ} {N : ℕ} {w : FinPlace E}
    (h : SphericalCompat (ℓ := ℓ) E n N w) (hf : f ∈ (stdSpace E n).forms κ)
    (h_eig : IsEigenform f P) : ∃ r : GalRep ℓ E n, Attached P r :=
  (h hf h_eig).1

/-- Assume `SphericalCompat E n N w`, and let `f` be an algebraic modular form of weight `κ` on
`stdSpace E n` that is an eigenform with Hecke polynomials `P` and is spherical at `w` for the right
regular action. Then every `r : GalRep ℓ E n` attached to `P` satisfies `IsCompatibleAt f N w r A`
at every place `A` of `Ω` over `w`. These local conditions say that `r` is unramified or crystalline
at `A`, has the Hodge–Tate jumps of `κ` in rank `N`, and, if `w` is split, `ιℓ Q` kills every
geometric Frobenius at `A` for the Hecke polynomial `Q` of `f` at `w`. -/
lemma SphericalCompat.isCompatibleAt {P : FinPlace E → Polynomial ℂ} {κ : Weight E}
    {f : Gf E n → WeylIndex n κ.1 → ℂ} {N : ℕ} {w : FinPlace E} {r : GalRep ℓ E n}
    {A : ValuationSubring Ω} (h : SphericalCompat (ℓ := ℓ) E n N w)
    (hf : f ∈ (stdSpace E n).forms κ) (h_eig : IsEigenform f P) (hr : Attached P r)
    (h_sph : f ∈ sphericalAt (rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)) w)
    (hA : IsPlaceOver A w) : IsCompatibleAt f N w r A :=
  (h hf h_eig).2 hr h_sph A hA

end

/-- If the polynomial `P` kills the square matrix `M`, then every root of the characteristic
polynomial of `M` is a root of `P`. -/
lemma isRoot_of_isRoot_charpoly {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    {M : Matrix m m K} {P : Polynomial K} {x : K} (hP : Polynomial.aeval M P = 0)
    (hx : M.charpoly.IsRoot x) : P.IsRoot x := by
  -- The characteristic polynomial of `aeval M P = 0` is a power of `X`, so that of `M` divides a
  -- power of `P`.
  have h_dvd : M.charpoly ∣ P ^ Fintype.card m := by
    simpa [hP] using charpoly_dvd_charpoly_aeval_comp (Y := M) P
  exact eq_zero_of_pow_eq_zero (by simpa using hx.dvd h_dvd : P.eval x ^ Fintype.card m = 0)

end New.GaloisRep

/-! ## Characteristic polynomials and traces of attached representations -/

namespace New

open Matrix Polynomial Filter Topology Metric IsUltrametricDist Units
variable {ℓ : ℕ} [ThePrime ℓ] {E n H : Type} [Field E] [EmbeddedNumberField E] [Fintype n]
  [DecidableEq n] [Group H] [TopologicalSpace H] {P : FinPlace E → ℂ[X]} {j : H → Gal(Ω/E)}
  {ρ : H →* GL n (PadicAlgCl ℓ)}

/-- A continuous character of a compact group with values in the algebraic closure of `ℚ_ℓ` has
values of absolute value `1`. -/
lemma norm_eq_one_of_continuous {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {ψ : G →* (PadicAlgCl ℓ)ˣ} (hψ : Continuous ψ) (g : G) : ‖(ψ g).val‖ = 1 := by
  -- the norm has a maximum at some `a`; compare it with the values at `a * g` and `a / g`
  obtain ⟨a, ha⟩ : ∃ a : G, ∀ b : G, ‖(ψ b).val‖ ≤ ‖(ψ a).val‖ :=
    (continuous_val.comp hψ).norm.exists_forall_ge (by simp)
  apply le_antisymm
  · simpa [field] using ha (a * g)
  · simpa [field] using ha (a / g)

/-- For polynomials `D`, `R` over the algebraic closure of `ℚ_ℓ` with `R` monic, if all coefficients
of `D * R` have absolute value at most `η`, then so do all coefficients of `D`. -/
lemma norm_coeff_le_of_mul_monic {D R : (PadicAlgCl ℓ)[X]} {η : ℝ} (hR : R.Monic)
    (h_le : ∀ i : ℕ, ‖(D * R).coeff i‖ ≤ η) (i : ℕ) : ‖D.coeff i‖ ≤ η :=
  -- Gauss's lemma: the sup norm of the coefficients is multiplicative; `R` has a coefficient `1`
  calc ‖D.coeff i‖ = ‖D.coeff i‖ * ‖R.coeff R.natDegree‖ := by simp [hR]
    _ ≤ D.supNorm * R.supNorm :=
      mul_le_mul (D.le_supNorm i) (R.le_supNorm _) (norm_nonneg _) D.supNorm_nonneg
    _ = (D * R).supNorm := (D.gaussNorm_mul (v := NormedField.toAbsoluteValue (PadicAlgCl ℓ))
      isNonarchimedean_norm one_pos R).symm
    _ ≤ η := (supNorm_eq_iSup _).trans_le (ciSup_le h_le)

/-- The coefficients of the characteristic polynomial depend continuously on the matrix. -/
lemma continuous_coeff_charpoly (i : ℕ) :
    Continuous fun M : Matrix n n (PadicAlgCl ℓ) ↦ M.charpoly.coeff i := by
  -- it is a polynomial in the entries: a coefficient of the universal characteristic polynomial
  have h_eval : Continuous fun M : Matrix n n (PadicAlgCl ℓ) ↦
      MvPolynomial.eval M.uncurry ((charpoly.univ (PadicAlgCl ℓ) n).coeff i) :=
    (MvPolynomial.continuous_eval _).comp (by fun_prop)
  exact h_eval.congr fun M ↦ charpoly.univ_coeff_eval₂Hom n (RingHom.id _) M.uncurry i

/-- Here `E` is a number field embedded in `Ω` (`EmbeddedNumberField`). Let `ρ` be attached through
an open map `j` to the system of polynomials `P` (`GaloisRep.Attached`). As the Frobenius element at
`w` tends to `j x` (along most Frobenius data `(w, A, s)`, `New.mostFrobeniiAt`), the `i`-th
coefficient of `P w`, transported by `ιℓ`, tends to that of the characteristic polynomial of
`ρ x`. -/
lemma GaloisRep.Attached.tendsto_charpoly_coeff [PadicIso ℓ] (hρ : Attached P ρ j) (x : H) (i : ℕ) :
    Tendsto (fun y : FrobeniusDatum E ↦ ιℓ ((P y.place).coeff i)) (mostFrobeniiAt E (j x))
      (𝓝 ((ρ x).val.charpoly.coeff i)) := by
  -- Near `j x` a Frobenius element is `j z` with the coefficient at `z` within `η` of that at `x`,
  -- and `P` is within `η` of the polynomial at `z`; the distance is ultrametric.
  let c (z : H) : PadicAlgCl ℓ := (ρ z).val.charpoly.coeff i
  have hc : Continuous c := (continuous_coeff_charpoly i).comp (continuous_val.comp hρ.continuous)
  refine nhds_basis_closedBall.tendsto_right_iff.2 fun η hη ↦ ?_
  have h_nhds : j '' {z : H | c z ∈ closedBall (c x) η} ∈ 𝓝 (j x) :=
    hρ.isOpenMap.image_mem_nhds (hc.continuousAt (closedBall_mem_nhds _ hη))
  filter_upwards [mem_inf_of_left (hρ.eventually_norm_coeff_le hη),
    mem_inf_of_right (map_comap_le h_nhds)] with y h_close ⟨z, hz, hzy⟩
  have h_dist : ‖c z - ιℓ ((P y.place).coeff i)‖ ≤ η := by simpa [c] using h_close z hzy i
  -- every point of an ultrametric ball is a centre of it
  rwa [closedBall_eq_of_mem hz, mem_closedBall_iff_norm']

/-- If `ρ` on `H` and `σ` on `G`, of the same rank, are attached to the same system `P` through maps
`j`, `j'` to `Gal(Ω/E)`, then `ρ x` and `σ y` have the same trace whenever `j x = j' y`. -/
lemma GaloisRep.Attached.trace_eq [PadicIso ℓ] {G : Type} [Group G] [TopologicalSpace G]
    {j' : G → Gal(Ω/E)} {σ : G →* GL n (PadicAlgCl ℓ)} (hρ : Attached P ρ j) (hσ : Attached P σ j')
    (x : H) {y : G} (hxy : j x = j' y) : (ρ x).val.trace = (σ y).val.trace := by
  -- both characteristic polynomials are the limit of `ιℓ (P w)` as the Frobenius tends to `j x`
  have h_char : (ρ x).val.charpoly = (σ y).val.charpoly :=
    Polynomial.ext fun i ↦ tendsto_nhds_unique (hρ.tendsto_charpoly_coeff x i)
      (by simpa only [hxy] using hσ.tendsto_charpoly_coeff y i)
  simp [h_char, trace_eq_sum_roots_charpoly]

end New

/-!
## Rank one: the avatar of an algebraic Hecke character

The Galois representation attached to an eigenform on the definite unitary group of rank one is
computed from a character extending the scalars by which elements act on the form. This is used
to prove local-global compatibility for algebraic Hecke characters
(`New.GaloisRep.avatarCompatAt_of_hasPrimitiveRoot5040`).

`New.AlgHeckeChar E` consists of pairs of a character of the finite ideles with open kernel and an
infinity type that gives its values on principal ideles;
`New.AlgHeckeChar.avatar` is its `ℓ`-adic avatar. `New.ofSplitPlace hw g` is the element of the
finite adelic unitary group with component `g` at the split place `w`, and `New.rightRegular` is
right translation. `New.scalarFin (Fin 1) (New.divStar x)` is the element `x / star x` of `U(1)`.
-/

open Finset Matrix Fintype Filter Representation New
open NumberField (InfinitePlace)

/-- The scalars by which elements of a commutative group act on a non-zero vector `f` extend to a
character of the whole group. -/
lemma New.exists_character_of_eigenvalues {A V : Type*} [CommGroup A] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ A V) {f : V} (hf : f ≠ 0) :
    ∃ χ : A →* ℂˣ, ∀ (x : A) (c : ℂ), ρ x f = c • f → χ x = c := by
  -- On the subgroup `H` of pairs `(x, c)` with `ρ x f = c • f`, `c` is determined by `x`; since
  -- `ℂˣ` is divisible, the second projection extends to a character of `A`.
  let H : Subgroup (A × ℂˣ) :=
    { carrier := {p | ρ p.1 f = p.2 • f}
      mul_mem' := fun {p q} (hp : ρ p.1 f = p.2 • f) (hq : ρ q.1 f = q.2 • f) ↦ by
        simp [hp, hq, smul_smul, mul_comm]
      one_mem' := by simp
      inv_mem' := fun {p} (hp : ρ p.1 f = p.2 • f) ↦ by
        simp [inv_apply_eq_iff, hp, smul_smul] }
  have h_ker (a : H) (ha : a.val.1 = 1) : a.val.2 = 1 := by
    have h_act : ρ a.val.1 f = (a.val.2 : ℂ) • f := a.prop
    exact Units.ext ((smul_left_inj hf).mp (by simp [← h_act, ha]))
  obtain ⟨χ, -, hχ⟩ : ∃ χ : A →* ℂˣ, ⊥ ≤ χ.ker ∧ ∀ a : H, χ a.val.1 = a.val.2 :=
    exists_monoidHom_extend (.domRestrict (.fst A ℂˣ) H) (.domRestrict (.snd A ℂˣ) H) ⊥ h_ker
  refine ⟨χ, fun x c hc ↦ ?_⟩
  have hc_ne : c ≠ 0 := fun h ↦ hf (by simpa [h, hc] using (ρ.inv_self_apply x f).symm)
  exact congrArg Units.val (hχ ⟨(x, .mk0 c hc_ne), hc⟩)

variable {E : Type} [Field E] [CMType E]

/-- The map `x ↦ x / star x` (`divStar`) from the finite ideles of `E` to the norm-one adeles, read
as scalar matrices in `U(1)` (`scalarFin`), is continuous. -/
lemma New.continuous_scalarFin_divStar :
    Continuous fun x : (𝔸f E)ˣ ↦ scalarFin (Fin 1) (divStar x) :=
  (U.isClosedEmbedding_coe isUnit_one).continuous_iff.2 <|
    .matrix_diagonal (continuous_pi fun _ ↦ continuous_subtype_val.comp divStar.continuous)

/-- At a split place `w`, the element `x / star x` of `U(1)` for the idele with component `x` at `w`
and `1` elsewhere is the scalar matrix `x` embedded at `w`. -/
lemma New.scalarFin_divStar_locIdele {w : FinPlace E} (hw : w.IsSplit) (x : (LocField w)ˣ) :
    scalarFin (Fin 1) (divStar (locIdele w x)) = ofSplitPlace hw (.scalar (Fin 1) x) := by
  refine Subtype.ext (Units.ext ?_)
  change Matrix.diagonal (fun _ ↦ (locIdele w x).val * star (locIdele w x)⁻¹.val) = _
  simp [ofSplitPlace, ← map_inv, singleGL, locIdele, ← diagonal_one, star_eq_conjTranspose]

/-- Let `f` be a form on `U(1)` whose weight is the power `κ` of the determinant. For `x` in `Eˣ`,
right translation by `x / star x` multiplies `f` by `∏ v, (star (Φ v x) / Φ v x) ^ κ v`, where
`Φ v` is the embedding of the CM type at the infinite place `v`. -/
lemma New.apply_mul_scalarFin_divStar_principalIdele {κ : InfinitePlace E → ℤ}
    {f : Gf E (Fin 1) → WeylIndex (Fin 1) (0 : InfinitePlace E → ℕ → ℕ) → ℂ}
    (hf : f ∈ (stdSpace E (Fin 1)).forms (0, κ)) (x : Eˣ) :
    (fun g : Gf E (Fin 1) ↦ f (g * scalarFin (Fin 1) (divStar (principalIdele x)))) =
      (∏ v : InfinitePlace E, (star (Φ v x.val) / Φ v x.val) ^ κ v) • f := by
  let γ : U (stdSpace E (Fin 1)).J :=
    U.of (by simp) ((x.val / star x.val) • 1) (by simp [smul_smul, field])
  funext g
  have h_comm : g * scalarFin (Fin 1) (divStar (principalIdele x)) = stdEmbFin γ * g := by
    refine Subtype.ext (Units.ext ?_)
    ext
    simp [γ, scalarFin, coe_divStar, Matrix.map_smul', mul_comm, div_eq_mul_inv]
  have h_law : f (stdEmbFin γ * g) = (stdSpace E (Fin 1)).weightRep 0 κ γ (f g) := hf.2 γ g
  rw [h_comm, h_law]
  -- compute the scalar by which `γ` acts on the representation of weight `κ`
  simp [γ, stdSpace_weightRep_apply, weylRep, Units.smul_def, schur_smul,
    starRingEnd_apply (R := E), Matrix.map_smul', smul_mulVec]

/-- If a function `f` on `U(1)` is spherical with Hecke polynomial `Q` at the split place `w`
(`HasHeckePolyAt`), then right translation by a uniformiser `ϖ` of `E_w`, embedded at `w`
(`ofSplitPlace`), multiplies `f` by the scalar `-Q(0)`. -/
lemma New.HasHeckePolyAt.rightRegular_ofSplitPlace_scalar {M : Type} {f : Gf E (Fin 1) → M → ℂ}
    {w : FinPlace E} {hw : w.IsSplit} {Q : Polynomial ℂ} (hQ : HasHeckePolyAt f w hw Q)
    {ϖ : (LocField w)ˣ} (hϖ : Valued.v ϖ.val = WithZero.exp (-1)) :
    rightRegular ℂ (Gf E (Fin 1)) (M → ℂ) (ofSplitPlace hw (.scalar (Fin 1) ϖ)) f = -Q.coeff 0 •
      f := by
  obtain ⟨h_sph, t, rfl, ht⟩ := hQ -- `t j` is the scalar of the `j`-th Hecke operator on `f`
  set π := rightRegular ℂ (Gf E (Fin 1)) (M → ℂ)
  -- `T_{w̄,0}` fixes `f`, which is spherical at `w̄` too
  have h_bar : f ∈ sphericalAt π (star w) := by rwa [sphericalAt, maxCompactAt, Gf.supportedOn_star]
  -- in rank one the scalar matrix `ϖ` carries `T_{w̄,0}`, the identity on `f`, to `T_{w,1}`
  calc π (ofSplitPlace hw (.scalar (Fin 1) ϖ)) f
      = π (ofSplitPlace hw (.scalar (Fin 1) ϖ)) (heckeSplit π hw.star 0 f) :=
        congrArg _ (heckeGL_zero ((mem_sphericalAt_iff hw.star).1 h_bar)).symm
    _ = heckeSplit π hw 1 f := heckeSplit_dual hw 0 1 h_sph hϖ (by simp)
    _ = -(heckePoly w.q (card (Fin 1)) t).coeff 0 • f := by simp [ht, coeff_heckePoly]

open scoped Classical in
/-- The algebraic Hecke character `θ` (character `θ.val.1` of the finite ideles, infinity type
`θ.val.2`) matches a function `f` on `U(1)` whose weight is the power `κ` of the determinant: its
infinity type is `± κ`, and at a split place `w` its value at `locIdele w x`, the idele with
component `x` at `w` and `1` elsewhere, is the scalar by which `x` acts on `f`, when there is
one. -/
structure New.IsRankOneCharacter (κ : InfinitePlace E → ℤ)
    (f : Gf E (Fin 1) → WeylIndex (Fin 1) (0 : InfinitePlace E → ℕ → ℕ) → ℂ)
    (θ : AlgHeckeChar E) : Prop where
  /-- The exponent at `σ` is `± κ v` for the place `v` of `σ`, with `+` when `σ` is the embedding
  `Φ v` of the CM type. -/
  type_eq (σ : E →+* ℂ) : θ.val.2.toAdd σ = (if σ = Φ (.mk σ) then 1 else -1) * κ (.mk σ)
  /-- If right translation by `x`, embedded at the split place `w`, multiplies `f` by `c`, then
  `θ_w(x) = c`. -/
  apply_locIdele {w : FinPlace E} (hw : w.IsSplit) (x : (LocField w)ˣ) {c : ℂ}
    (hc : (fun g : Gf E (Fin 1) ↦ f (g * ofSplitPlace hw (.scalar (Fin 1) x))) = c • f) :
    θ.val.1 (locIdele w x) = c
  /-- If `f` has the Hecke polynomial `Q` at the split place `w`, then `θ_w(x) = -Q(0)` for every
  uniformiser `x`. -/
  apply_uniformizer {w : FinPlace E} (hw : w.IsSplit) (x : (LocField w)ˣ)
    (hx : Valued.v x.val = WithZero.exp (-1)) {Q : Polynomial ℂ} (hQ : HasHeckePolyAt f w hw Q) :
    θ.val.1 (locIdele w x) = -Q.coeff 0

/-- Let `r` be attached to the Hecke polynomials `P` of an eigenform `f` on `U(1)` whose weight is
the power `κ` of the determinant (`Attached`: their characteristic polynomials approximate `ιℓ P`
at most Frobenius elements). Then `det r` is the `ℓ`-adic avatar (the associated Galois character)
of an algebraic Hecke character `θ` whose infinity type and values at split places are read off from
`κ` and `f` (`New.IsRankOneCharacter`). -/
lemma New.GaloisRep.Attached.exists_det_eq_avatar {E : Type} [Field E] [CMType E]
    {κ : InfinitePlace E → ℤ} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] [Algebra E Ω]
    {f : Gf E (Fin 1) → WeylIndex (Fin 1) (0 : InfinitePlace E → ℕ → ℕ) → ℂ}
    {P : FinPlace E → Polynomial ℂ} {r : GalRep ℓ E (Fin 1)} (hr : Attached P r)
    (hf : f ∈ (stdSpace E (Fin 1)).forms (0, κ)) (hf_eig : IsEigenform f P) :
    ∃ θ : AlgHeckeChar E, IsRankOneCharacter κ f θ ∧
      ∀ g : Gal(Ω/E), (r g).val.det = θ.avatar g := by
  classical
  -- Let `χ` extend the scalars by which the elements `z x = x / star x` of `U(1)` act on `f`; it is
  -- the character of `θ`. On most Frobenius elements the avatar of `θ` is `-ιℓ ((P w)(0))`, which
  -- approximates the determinant.
  -- `h_hecke`: at almost all `w` of prime norm, `w` is split with Hecke polynomial `P w`
  obtain ⟨hf_ne, h_hecke⟩ := hf_eig
  let π := rightRegular ℂ (Gf E (Fin 1)) (WeylIndex (Fin 1) (0 : InfinitePlace E → ℕ → ℕ) → ℂ)
  let z : (𝔸f E)ˣ →* Gf E (Fin 1) := (scalarFin (E := E) (Fin 1)).comp divStar.toMonoidHom
  obtain ⟨χ, hχ⟩ : ∃ χ : (𝔸f E)ˣ →* ℂˣ, ∀ (x : (𝔸f E)ˣ) (c : ℂ), π (z x) f = c • f → χ x = c :=
    exists_character_of_eigenvalues (π.comp z) hf_ne
  -- The kernel of `χ` contains the open group of `x` for which `z x` fixes `f`.
  have h_ker : (rightStabilizer f).comap z ≤ χ.ker := fun x hx ↦
    Units.ext (hχ x 1 ((funext hx).trans (one_smul ℂ f).symm))
  have h_open : IsOpen (χ.ker : Set (𝔸f E)ˣ) :=
    Subgroup.isOpen_mono h_ker (hf.1.preimage continuous_scalarFin_divStar)
  let m (σ : E →+* ℂ) : ℤ := (if σ = Φ (.mk σ) then 1 else -1) * κ (.mk σ)
  have h_type (x : Eˣ) : χ (principalIdele x) = ∏ σ : E →+* ℂ, σ x.val ^ (-m σ) := by
    rw [hχ _ _ (apply_mul_scalarFin_divStar_principalIdele hf x),
      Variety.prod_embeddings_eq_prod_pairs]
    exact prod_congr rfl fun v _ ↦ by simp [m, div_eq_inv_mul, mul_zpow]
  let θ : AlgHeckeChar E := ⟨(χ, .ofAdd m), h_open, h_type⟩
  have h_loc {w : FinPlace E} (hw : w.IsSplit) (x : (LocField w)ˣ) {c : ℂ}
      (hc : π (ofSplitPlace hw (.scalar (Fin 1) x)) f = c • f) : χ (locIdele w x) = c :=
    hχ _ c (by rwa [← scalarFin_divStar_locIdele hw] at hc)
  have hθ : IsRankOneCharacter κ f θ :=
    ⟨fun _ ↦ rfl, h_loc, fun hw x hx _ hQ ↦ h_loc hw x (hQ.rightRegular_ofSplitPlace_scalar hx)⟩
  refine ⟨θ, hθ, fun g ↦ ?_⟩
  -- Along Frobenius elements tending to `g`, `-ιℓ ((P w)(0))` tends to both sides.
  have h_frob : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (θ.avatar y.frob).val = -ιℓ ((P y.place).coeff 0) := by
    filter_upwards [eventually_mostFrobenii h_hecke fun y h ↦ h y.prime_q,
      θ.eventually_avatar_frob] with y ⟨hw, hQ⟩ h_av
    have h_coeff : heckeCoeff χ ∅ y.place = -(P y.place).coeff 0 := by
      simpa [heckeCoeff] using hθ.apply_uniformizer hw _ (v_uniformizer y.place) hQ
    rw [h_av, h_coeff, map_neg]
  have h_det : (r g).val.det = -(r g).val.charpoly.coeff 0 := by
    simpa using det_eq_sign_charpoly_coeff (r g).val
  have h_lim : Tendsto (fun y : FrobeniusDatum E ↦ -ιℓ ((P y.place).coeff 0)) (mostFrobeniiAt E g)
      (nhds (θ.avatar g).val) :=
    (tendsto_mostFrobeniiAt fun s ↦ (θ.avatar s).val).congr' (h_frob.filter_mono inf_le_left)
  rw [h_det]
  exact tendsto_nhds_unique (hr.tendsto_charpoly_coeff g 0).neg h_lim

end GrhPort7
