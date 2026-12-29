module

public import Lib.Adelic.AutomorphicForms.RealConvolution
public import Lib.GLn.SchurModule.SchurNorm
public import Lib.Weil.DualPair.WeilAction
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import GrhPort.G351_7
public import GrhPort.G364_8
public import GrhPort.G339_9
public import GrhPort.G222_8

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
section GrhPort0

/-!
# Automorphic forms on standard definite spaces as algebraic forms

On a standard definite space (`New.Space.IsStd`: all signs `1` and point `x = 1`), this file
identifies automorphic forms with smooth algebraic forms. Let `ρ = New.conjWeylRep κ e` be the
representation of the compact group `G_∞` of weight `(κ, e)`, `d` its dimension, and
`v⁺ = New.highestVector` its highest unit vector when `l` matches the weight. An algebraic form
`φ` (`New.AlgForm`, vector valued on `G_f`) gives `φ♮ = New.ofAlgForm l s φ` with
`φ♮ (x, g) = ⟨v⁺, ρ(x⁻¹) φ(g)⟩`. The inverse map sends a form `y` to
`y♭ g = d ∫ y(x, g) ρ(x) v⁺ dx`. This file also writes integrals over `Γ \ G` as class sums over
`Γ \ G_f`.

## Main definitions and results

* `New.Space.toAlgForm`: the two maps are inverse between forms of type `New.typeKernel l` (fixed by
  `realConv k y (x, g) = ∫ k(z) y(xz, g) dz` for `k = typeKernel l 1`, which is
  `z ↦ d ⟨v⁺, ρ(z) v⁺⟩`) and smooth algebraic forms, by Schur orthogonality, when `l` matches the
  weight (`New.IsHCParam`).
* `New.Space.toAlgForm_formRep`, `New.Space.algFormEquiv`, `New.hasHeckePolynomial_toAlgForm_iff`:
  the equivalence commutes with `G_f`, so it respects levels and Hecke eigenvalues.
* `New.Space.integral_eq_classIntegral_of_isLevel`,
  `New.Space.integral_mul_eq_classIntegral_toAlgFormFun`, `New.Space.integral_mul_eq_classIntegral`:
  integrals over `Γ \ G`, in particular against `φ♮`, as class sums `New.classIntegral` over
  `Γ \ G_f`.
* `New.Space.classSum_gramForm_eq_mul_petersson`: for two algebraic forms that transform under a
  level by one character with values of finite order, the class sum of their Gram pairings is a
  multiple of the Petersson product of the associated functions.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to diag(s), for the signs s, at the infinite places and 1 at the finite places.
* `New.Space.IsAutomorphic`: a function on `G = G_∞ × G_f` that is continuous, left invariant under
  rational points and right invariant under an open subgroup of `G_f`.
* `New.algFormCoeff s L φ`: the function `(x, g) ↦ L (ρ(x⁻¹) φ(g))`; it is `New.ofAlgForm l s φ` for
  `L = ⟨v⁺, ·⟩`, where `⟨·, ·⟩ = New.gramForm`.
* `New.stdLevelIndex K`: the index `[stdLevel : K ∩ stdLevel]` in the standard level
  `stdLevel = New.stdLevel E n`; a level (`New.IsLevel K`) is an open subgroup `K ≤ stdLevel`.
* `New.classIntegral Γ K f`: the integral of `f` over `Γ \ G_f` for `vol K = 1`, as a finite sum; in
  this file `Γ = New.stdRatPoints`, the rational points of the standard space.

## Relation to the literature

Known result: algebraic modular forms as functions on the adelic group. For the source see
`Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms`.
-/

noncomputable section

namespace New

open NumberField MeasureTheory Fintype Subgroup DiscreteSeries

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ} {s : n → ℤˣ}
  {V : Space E n s} {φ : AlgForm n κ e}

lemma isStd_signedSpace [HasPrimitiveRoot5040 E] (hs : s = 1) : (signedSpace E s).IsStd where
  signs_eq_one := hs
  point_eq_one := by aesop

/-- The matrix `conjWeylMatrix κ e x` depends continuously on the archimedean point `x`. -/
lemma continuous_conjWeylMatrix (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ)
    (s : n → ℤˣ) : Continuous fun x : GInf E s ↦ conjWeylMatrix κ e x := by
  -- Column `b` is the image of the `b`-th basis vector under `conjWeylRep κ e x`.
  refine continuous_matrix fun a b ↦ ?_
  have h_entry (x : GInf E s) :
      conjWeylMatrix κ e x a b = conjWeylRep κ e x (Pi.single b 1) a :=
    (congrFun (Matrix.mulVec_single_one (conjWeylMatrix κ e x) b) a).symm
  simp only [h_entry]
  exact (continuous_apply a).comp (continuous_conjWeylRep (Pi.single b 1))

namespace Space

/-! ### The maps `φ ↦ φ♮` and `y ↦ y♭` -/

/-- The coefficient of a translated algebraic form is the translated coefficient:
`algFormCoeff` turns `algFormRep κ e a` into right translation by `(1, a)`. -/
lemma algFormCoeff_algFormRep (L : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ) (a : Gf E n) (g : G E s) :
    algFormCoeff s L (algFormRep κ e a φ) g = algFormCoeff s L φ (g * (1, a)) := by
  -- The archimedean component is unchanged, and `algFormRep` translates `φ` on the right by `a`.
  simp [algFormCoeff_apply]

variable (φ) in
/-- Let V be standard and φ an algebraic form of weight (κ, e) (so its stabiliser under right
translation is open). For every linear functional L, the function g ↦ L(ρ(g_∞⁻¹) φ(g_f)) on G
(`New.algFormCoeff`) is automorphic. -/
lemma isAutomorphic_algFormCoeff [hV : V.IsStd] {L : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ} :
    V.IsAutomorphic (algFormCoeff s L φ) := by
  induction hV
  obtain ⟨φ_open, φ_rat⟩ := φ.property
  let K : OpenSubgroup (Gf E n) := ⟨rightStabilizer φ.val, φ_open⟩
  -- `φ` is fixed by the right translations in a neighbourhood of `1`, so it is locally constant
  have φ_cont : Continuous φ.val := (isLocallyConstant_of_eventually_mul K.mem_nhds_one).continuous
  refine ⟨?_, ?_, K, fun k hk ↦ by simp [hk _, algFormCoeff_apply]⟩
  · -- `(x, g) ↦ ρ(x⁻¹) φ(g)` is a continuous matrix applied to a continuous vector
    exact L.continuous_on_pi.comp
      (((continuous_conjWeylMatrix κ e 1).comp continuous_fst.inv).matrix_mulVec φ_cont.snd')
  · -- a rational `γ` moves `φ` by its archimedean component, which cancels against `ρ(x⁻¹)`
    rintro _ ⟨γ, rfl⟩ g
    have h_rat : φ.val (((stdSpace E n).ratEmbed γ).2 * g.2) =
        weightRep κ e (stdSpace E n) γ (φ.val g.2) := φ_rat γ g.2
    simp [algFormCoeff_apply, weightRep, h_rat]

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {κ : InfinitePlace E → ℕ → ℕ}
  {e : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ} in
variable (κ e l) in
/-- The function `y♭` on `G_f` attached to a function `y` on the definite group:
`y♭ g = d ∫ y (x, g) • x v` over `G_∞`, where `d` is the dimension of the Weyl module, `x` acts by
`conjWeylRep` and `v` is the highest vector. -/
def toAlgFormFun (y : G E (1 : n → ℤˣ) → ℂ) (g : Gf E n) : WeylIndex n κ → ℂ :=
  ∫ x : GInf E (1 : n → ℤˣ),
    (card (WeylIndex n κ) * y (x, g)) • conjWeylRep κ e (s := 1) x (highestVector κ l)

/-- If `y` is automorphic on the standard space, then `y♭ = toAlgFormFun κ e l y` is an algebraic
form: its stabiliser is open and it is equivariant under rational points. -/
lemma toAlgFormFun_mem_algForm {y : G E (1 : n → ℤˣ) → ℂ}
    (hy : (stdSpace E n).IsAutomorphic y) : toAlgFormFun κ e l y ∈ AlgForm n κ e := by
  obtain ⟨hy_cont, hy_rat, K, hK⟩ := hy
  refine ⟨?_, fun γ g ↦ ?_⟩
  · -- An open subgroup `K` fixing `y` lies in the stabiliser of `y♭`, which is therefore open.
    exact isOpen_mono (H₁ := K.1) (fun k hk g ↦ by simp [toAlgFormFun, ← hK k hk ⟨_, g⟩]) K.2
  · -- Translate the integral over `G_∞` by `γ` and use the invariance of `y` under `γ`.
    calc toAlgFormFun κ e l y ((stdSpace E n).embFin γ * g)
      _ = ∫ x, (card (WeylIndex n κ) * y ((stdSpace E n).ratEmbed γ * (x, g))) •
            conjWeylRep κ e (((stdSpace E n).ratEmbed γ).1 * x) (highestVector κ l) :=
        (integral_mul_left_eq_self _ ((stdSpace E n).ratEmbed γ).1).symm
      _ = ∫ x, weightRep κ e (stdSpace E n) γ
            ((card (WeylIndex n κ) * y (x, g)) • conjWeylRep κ e x (highestVector κ l)) := by
        simp [hy_rat _ ⟨γ, rfl⟩, weightRep]
      _ = weightRep κ e (stdSpace E n) γ (toAlgFormFun κ e l y g) :=
        (weightRep κ e (stdSpace E n) γ).toContinuousLinearMap.integral_comp_comm
          integrable_of_compactSpace

/-- Let `l` be twice the Harish-Chandra parameter of the weight `(κ, e)`. The convolution over
`G_∞` of a continuous `y` with `typeKernel l 1` is `(x, g) ↦ ⟨v, x⁻¹ y♭(g)⟩`, where `v` is the
highest vector and `y♭ = toAlgFormFun κ e l y`. -/
lemma realConv_typeKernel (h : IsHCParam (n := n) κ e l) {y : G E (1 : n → ℤˣ) → ℂ}
    (hy : Continuous y) (g : G E (1 : n → ℤˣ)) :
    realConv (typeKernel l 1) y g =
      gramForm (highestVector κ l) (conjWeylRep κ e g.1⁻¹ (toAlgFormFun κ e l y g.2)) := by
  obtain ⟨x, g⟩ := g
  -- `typeKernel l 1` is the dimension times the matrix coefficient at `v`.
  have h_kernel (z : GInf E (1 : n → ℤˣ)) : typeKernel l 1 z = card (WeylIndex n κ) *
      gramForm (highestVector κ l) (conjWeylRep κ e z (highestVector κ l)) := by
    simp [h.prod_formalDegree, h.gramForm_conjWeylRep_eq_dsCoeff, ← Complex.ofReal_prod,
      typeKernel, dsKernel, Finset.prod_mul_distrib, -card_pi]
  let L : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ := gramForm (highestVector κ l) ∘ₗ conjWeylRep κ e x⁻¹
  symm
  calc L (toAlgFormFun κ e l y g)
      = ∫ z, L ((card (WeylIndex n κ) * y (z, g)) • conjWeylRep κ e z (highestVector κ l)) :=
        (L.toContinuousLinearMap.integral_comp_comm integrable_of_compactSpace).symm
    _ = ∫ z, L ((card (WeylIndex n κ) * y (x * z, g)) •
          conjWeylRep κ e (x * z) (highestVector κ l)) :=
        (integral_mul_left_eq_self _ x).symm
    _ = realConv (typeKernel l 1) y (x, g) := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp [L, h_kernel, mul_assoc, mul_comm (y (x * z, g))]

/-- Let `l` be twice the Harish-Chandra parameter of `(κ, e)` and `ψ` an algebraic form of weight
`(κ, e)`. Then `(ψ♮)♭ = ψ`. Here `ψ♮ = ofAlgForm l 1 ψ` is the function `g ↦ ⟨v⁺, ρ(g_∞⁻¹) ψ(g_f)⟩`
on the group of the standard space, with `v⁺` the highest vector for `l`. For a function `y` on that
group, `y♭ = toAlgFormFun κ e l y` is `g ↦ d ∫_{G_∞} y(x, g) ρ(x) v⁺ dx`, with `d` the dimension of
the Weyl module and `ρ = conjWeylRep`. -/
lemma toAlgFormFun_ofAlgForm (h : IsHCParam (n := n) κ e l) (ψ : AlgForm n κ e) :
    toAlgFormFun κ e l (ofAlgForm l 1 ψ) = ψ.val := by
  -- Schur orthogonality at the unit vector `v = highestVector κ l`, one coordinate at a time.
  funext g a
  let v : WeylIndex n κ → ℂ := highestVector κ l
  have h_cont : Continuous (ofAlgForm l 1 ψ) :=
    ((stdSpace E n).isAutomorphic_algFormCoeff ψ).continuous
  have h_int (b : WeylIndex n κ) : Integrable fun x : GInf E (1 : n → ℤˣ) ↦
      ((card (WeylIndex n κ) * ofAlgForm (κ := κ) l 1 ψ (x, g)) • conjWeylRep κ e x v) b :=
    integrable_of_compactSpace (by fun_prop (disch := simp))
  calc toAlgFormFun κ e l (ofAlgForm l 1 ψ) g a
    _ = card (WeylIndex n κ) * ∫ x, LinearMap.proj (R := ℂ) a (conjWeylRep κ e (s := 1) x v) *
          gramForm v (conjWeylRep κ e x⁻¹ (ψ.1 g)) := by
      rw [toAlgFormFun, eval_integral h_int, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [v, algFormCoeff_apply, Pi.smul_apply, smul_eq_mul, LinearMap.proj_apply]
      ring
    _ = ψ.1 g a := by
      rw [schur_orthogonality, gramForm_highestVector_self fun w ↦ (h w).1, mul_one,
        LinearMap.proj_apply, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 card_ne_zero)]

/-- Let `V` be standard (all its signs `s` are +1 and its point is the identity matrix) and `l`
twice the Harish-Chandra parameter of `(κ, e)`. For every algebraic form `ψ`, the function
`ofAlgForm l s ψ`, g ↦ ⟨v⁺, ρ(g_∞⁻¹) ψ(g_f)⟩, is a form of type `typeKernel l s`. That kernel is the
product over the infinite places of the formal degree times the conjugate discrete series
coefficient. That is, this function is automorphic, bounded and fixed by convolution with that
kernel over `G_∞`. -/
lemma isForm_ofAlgForm [hV : V.IsStd] (h : IsHCParam (n := n) κ e l) (ψ : AlgForm n κ e) :
    V.IsForm (typeKernel l s) (ofAlgForm l s ψ) := by
  -- `V.IsStd` leaves only the standard space: `s = 1` and the point is the identity.
  induction hV
  have h_aut : (stdSpace E n).IsAutomorphic (ofAlgForm l 1 ψ) :=
    (stdSpace E n).isAutomorphic_algFormCoeff ψ
  refine ⟨h_aut, (h_aut.mem_rapidFunctions fun _ _ ↦ rfl).2.bounded, fun _ ↦ funext fun g ↦ ?_⟩
  rw [realConv_typeKernel h h_aut.continuous, toAlgFormFun_ofAlgForm h, algFormCoeff_apply]

/-! ### The equivalence and its equivariance -/

variable (V) in
/-- On a standard space, for `l` twice the Harish-Chandra parameter of `(κ, e)`, the forms of type
`typeKernel l s` are the smooth algebraic forms of weight `(κ, e)`. This is the inverse `y ↦ y♭` of
`φ ↦ φ♮ = ofAlgForm l s φ`, which is injective as `(φ♮)♭ = φ`, and surjective as `y = (y♭)♮`. -/
def toAlgForm [hV : V.IsStd] (h : IsHCParam (n := n) κ e l) :
    V.Form (typeKernel l s) ≃ₗ[ℂ] AlgForm n κ e :=
  .symm <| .ofBijective ((ofAlgForm l s).codRestrict _ (isForm_ofAlgForm h)) <| by
    induction hV
    refine ⟨fun φ ψ h_eq ↦ Subtype.ext ?_, ?_⟩
    · rw [← toAlgFormFun_ofAlgForm h φ, ← toAlgFormFun_ofAlgForm h ψ]
      exact congrArg (toAlgFormFun κ e l) (congrArg Subtype.val h_eq)
    rintro ⟨y, hy⟩
    let φ : AlgForm n κ e := ⟨toAlgFormFun κ e l y, toAlgFormFun_mem_algForm hy.toIsAutomorphic⟩
    refine ⟨φ, Subtype.ext ?_⟩
    calc ofAlgForm l 1 φ = realConv (typeKernel l 1) y :=
          funext fun g ↦ (realConv_typeKernel h hy.continuous g).symm
      _ = y := hy.realConv_eq integrable_of_compactSpace

/-- Let `V` be a standard space and `l` twice the Harish-Chandra parameter of `(κ, e)`. Let `y` be a
form of type `typeKernel l s` on `V`, and let `φ = V.toAlgForm h y` be its algebraic form of weight
`(κ, e)`. Then `ofAlgForm l s φ` gives `y` back: `y(g) = ⟨v⁺, ρ(g_∞⁻¹) φ(g_f)⟩`, with `v⁺` the
highest vector for `l`. -/
lemma ofAlgForm_toAlgForm [V.IsStd] (h : IsHCParam (n := n) κ e l)
    (y : V.Form (typeKernel l s)) :
    ofAlgForm l s (V.toAlgForm h y) = y :=
  congrArg Subtype.val ((V.toAlgForm h).left_inv y)

/-- Let `l` be twice the Harish-Chandra parameter of `(κ, e)` and `y` a form of type
`typeKernel l 1` on the standard space. The algebraic form `toAlgForm h y` corresponds to `y` under
the inverse of `φ ↦ ofAlgForm l 1 φ`. Its underlying function is `y♭ = toAlgFormFun κ e l y`, i.e.
`g ↦ d ∫_{G_∞} y(x, g) ρ(x) v⁺ dx`, with `d` the dimension of the Weyl module, `ρ = conjWeylRep` and
`v⁺` the highest vector for `l`. -/
theorem toAlgForm_eq_toAlgFormFun (h : IsHCParam (n := n) κ e l)
    (y : (stdSpace E n).Form (typeKernel l 1)) :
    ((stdSpace E n).toAlgForm h y).val = toAlgFormFun κ e l y.val := by
  rw [← toAlgFormFun_ofAlgForm h, ofAlgForm_toAlgForm]

/-- For `l` twice the Harish-Chandra parameter of `(κ, e)`, the isomorphism `New.Space.toAlgForm`
from forms of type `typeKernel l s` on a standard space to smooth algebraic forms of weight
`(κ, e)` commutes with right translation by `G_f`. -/
@[local simp]
lemma toAlgForm_formRep [V.IsStd] (h : IsHCParam (n := n) κ e l) (a : Gf E n)
    (y : V.Form (typeKernel l s)) :
    V.toAlgForm h (V.formRep (typeKernel l s) a y) = algFormRep κ e a (V.toAlgForm h y) := by
  -- Apply the inverse `ofAlgForm`, which commutes with right translation.
  apply (V.toAlgForm h).symm.injective
  refine (LinearEquiv.symm_apply_apply _ _).trans (Subtype.ext (funext fun g ↦ ?_))
  calc y.1 (g * (1, a)) = ofAlgForm l s (V.toAlgForm h y) (g * (1, a)) :=
      (congrFun (ofAlgForm_toAlgForm h y) _).symm
    _ = ofAlgForm l s (algFormRep κ e a (V.toAlgForm h y)) g :=
      (algFormCoeff_algFormRep _ a g).symm

variable (V) in
/-- For V standard and l twice the Harish-Chandra parameter of (κ, e), the isomorphism
φ ↦ `ofAlgForm l s φ` from K-fixed algebraic forms to K-fixed forms of type `typeKernel l s`. No
hypothesis is put on K. -/
def algFormEquiv [V.IsStd] (h : IsHCParam (n := n) κ e l) (K : Subgroup (Gf E n)) :
    levelSpace (algFormRep κ e) K ≃ₗ[ℂ] levelSpace (V.formRep (typeKernel l s)) K :=
  -- `V.toAlgForm h` is equivariant, so it matches the vectors fixed by `K`.
  (V.toAlgForm h).symm.ofSubmodules (levelSpace (algFormRep κ e) K)
    (levelSpace (V.formRep (typeKernel l s)) K) <| by
    ext
    simp [-toAlgForm_formRep, ← toAlgForm_formRep]

variable (V) in
/-- For V standard and l twice the Harish-Chandra parameter of (κ, e), a form y of type
`typeKernel l s` has Hecke polynomial p at the place w (with `star w ≠ w`) if and only if its
algebraic form, as a function on G_f, does. (`HasHeckePolynomial`: fixed by the standard group at w
and an eigenvector of the Hecke operators there, as prescribed by p; `WeilData E`: the auxiliary
element, idele and splitting character fixed on E.) -/
lemma _root_.New.hasHeckePolynomial_toAlgForm_iff [V.IsStd] (h : IsHCParam (n := n) κ e l)
    [WeilData E] {y : V.Form (typeKernel l s)} {w : FinPlace E} {p : ℂ → ℂ} {hw : star w ≠ w} :
    HasHeckePolynomial (rightRegular ℂ (Gf E n) (WeylIndex n κ → ℂ)) hw p (V.toAlgForm h y).val ↔
      HasHeckePolynomial (V.formRep (typeKernel l s)) hw p y := by
  -- `L` sends a form to its algebraic form, as a function; it is injective and equivariant.
  let L : V.Form (typeKernel l s) →ₗ[ℂ] Gf E n → WeylIndex n κ → ℂ :=
    (AlgForm n κ e).subtype ∘ₗ (V.toAlgForm h).toLinearMap
  have L_inj : Function.Injective L := Subtype.val_injective.comp (V.toAlgForm h).injective
  have L_hecke (X : ℂ) : L (heckePolyOp (V.formRep _) hw X y) =
      heckePolyOp (rightRegular ℂ (Gf E n) (WeylIndex n κ → ℂ)) hw X (L y) :=
    map_heckePolyOp L X (by simp [L])
  simp [HasHeckePolynomial, ← L_inj.eq_iff, L_hecke, L]

/-! ### Integrals over the quotient as class sums -/

/-- On a standard definite space `V` let `F` be automorphic and `K` a level (an open subgroup of the
standard level `stdLevel`). The integral of `F` over `Γ \ G` is `[stdLevel : K]⁻¹` times the class
integral at level `K` (normalised by `vol K = 1`) of `g ↦ ∫ F(x, g) dx` over `x ∈ G_∞`. -/
lemma integral_eq_classIntegral_of_isLevel [hV : V.IsStd] {F : G E s → ℂ}
    (hF : V.IsAutomorphic F) {K : Subgroup (Gf E n)} (hK : IsLevel K) :
    ∫ g : G E s, F g ∂V.quotMeasure =
      (stdLevelIndex K : ℂ)⁻¹ *
        classIntegral stdRatPoints K fun g : Gf E n ↦ ∫ x : GInf E s, F (x, g) := by
  obtain ⟨h_cont, h_left, K', h_right⟩ := hF
  induction hV -- now `s = 1` and `V` is the standard space
  -- For the level `S = Stab f ∩ K`, the integral is `[stdLevel : S]⁻¹` times the class sum of `f`
  -- at `S`, and `[stdLevel : S] = [K : S] [stdLevel : K]`; the factor `[K : S]⁻¹` is the one in
  -- `classIntegral`.
  set f : Gf E n → ℂ := fun g ↦ ∫ x, F (x, g)
  set S : Subgroup (Gf E n) := rightStabilizer f ⊓ K
  have hK' : (K' : Subgroup (Gf E n)) ≤ rightStabilizer f := fun k hk g ↦ by
    simp [f, ← h_right k hk ⟨_, g⟩]
  have : IsLevel S :=
    ⟨inf_le_of_right_le hK.le, (isOpen_mono hK' K'.isOpen).inter hK.isOpen⟩
  have h_index : (stdLevelIndex S : ℂ) = (rightStabilizer f).relIndex K * stdLevelIndex K := by
    rw [← inf_relIndex_right, ← Nat.cast_mul, relIndex_mul_relIndex _ _ _ inf_le_right hK.le]
  calc ∫ g, F g ∂(stdSpace E n).quotMeasure
    _ = (stdLevelIndex S : ℂ)⁻¹ * classSum stdRatPoints S f :=
      integral_quotMeasure_eq_classSum h_left (fun _ ↦ rfl) S inf_le_left h_cont
    _ = (stdLevelIndex K : ℂ)⁻¹ *
        (((rightStabilizer f).relIndex K : ℂ)⁻¹ * classSum stdRatPoints S f) := by
      rw [h_index, mul_inv_rev, mul_assoc]
    _ = _ := by rw [classIntegral, inv_natCast_smul_eq ℚ ℂ, smul_eq_mul]

/-- Let `K` be a level. Let `y`, `y'` be automorphic functions on the group `G` of the standard
space: continuous, left `Γ`-invariant, and right invariant under an open subgroup of `G_f`. Suppose
`y'(x, g) = L g (ρ(x) v⁺)` for linear functionals `L g`, where `ρ = conjWeylRep` and `v⁺` is the
highest vector for `l`. Then `d ∫_{Γ\G} y' y` (for `quotMeasure`, with `d` the dimension of the Weyl
module) equals `(stdLevelIndex K)⁻¹ = [stdLevel : K]⁻¹` times the `classIntegral` at `K` of
`g ↦ L g (y♭ g)`, i.e. the integral over `Γ \ G_f` for `vol K = 1`, where
`y♭ g = d ∫_{G_∞} y(x, g) ρ(x) v⁺ dx` is `toAlgFormFun κ e l y`. -/
theorem integral_mul_eq_classIntegral_toAlgFormFun (K : Subgroup (Gf E n)) [hK : IsLevel K]
    {y y' : G E (1 : n → ℤˣ) → ℂ} (hy : (stdSpace E n).IsAutomorphic y)
    (hy' : (stdSpace E n).IsAutomorphic y')
    (L : Gf E n → (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ)
    (hy'_eq : ∀ (x : GInf E (1 : n → ℤˣ)) (g : Gf E n),
      y' (x, g) = L g (conjWeylRep κ e x (highestVector κ l))) :
    (card (WeylIndex n κ) : ℂ) * ∫ g : G E (1 : n → ℤˣ), y' g * y g ∂(stdSpace E n).quotMeasure =
      (stdLevelIndex K : ℂ)⁻¹ *
        classIntegral stdRatPoints K fun g : Gf E n ↦ L g (toAlgFormFun κ e l y g) := by
  set d : ℂ := ((card (WeylIndex n κ) : ℕ) : ℂ)
  have h_cont : Continuous y := hy.continuous
  -- Integrate over `G_∞` first.
  have h_infinite (g : Gf E n) :
      ∫ x, d * (y' (x, g) * y (x, g)) = L g (toAlgFormFun κ e l y g) := by
    calc ∫ x, d * (y' (x, g) * y (x, g))
      _ = ∫ x, L g ((d * y (x, g)) • conjWeylRep κ e (s := 1) x (highestVector κ l)) := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp [hy'_eq, mul_comm, mul_assoc]
      _ = L g (toAlgFormFun κ e l y g) :=
        (L g).toContinuousLinearMap.integral_comp_comm integrable_of_compactSpace
  rw [← integral_const_mul, integral_eq_classIntegral_of_isLevel
    (hy'.map₂ hy fun a b ↦ d * (a * b)) hK]
  simp only [h_infinite]

/-- Let `V` be standard, `l` twice the Harish-Chandra parameter of `(κ, e)`, `φ` an algebraic form,
`K` a level and `Φ` automorphic. If `Φ (x, g) = L g (ρ(x) v⁺)` with each `L g` linear,
`ρ = conjWeylRep κ e`, `v⁺ = highestVector κ l`, then the integral of `Φ` times `ofAlgForm l s φ`
over `Γ \ G` is `(dim ρ * stdLevelIndex K)⁻¹` times the integral of `g ↦ L g (φ g)` over `Γ \ G_f`,
normalised by `vol K = 1`. -/
lemma integral_mul_eq_classIntegral [hV : V.IsStd] (h_param : IsHCParam (n := n) κ e l)
    (K : Subgroup (Gf E n)) [IsLevel K] {Φ : G E s → ℂ} (hΦ : V.IsAutomorphic Φ)
    (L : Gf E n → (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ)
    (hΦ_eq : ∀ (x : GInf E s) (g : Gf E n),
      Φ (x, g) = L g (conjWeylRep κ e x (highestVector κ l))) :
    ∫ g : G E s, Φ g * ofAlgForm l s φ g ∂V.quotMeasure =
      (card (WeylIndex n κ) * stdLevelIndex K : ℂ)⁻¹ *
        classIntegral stdRatPoints K fun g : Gf E n ↦ L g (φ.val g) := by
  -- `V.IsStd` leaves only the standard space, where `(φ♮)♭ = φ` for `φ♮ = ofAlgForm l 1 φ`.
  induction hV
  rw [mul_inv, mul_assoc, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 card_ne_zero),
    ← toAlgFormFun_ofAlgForm h_param φ]
  exact integral_mul_eq_classIntegral_toAlgFormFun K (isAutomorphic_algFormCoeff φ) hΦ L hΦ_eq

/-- When all signs are `1`, the conjugate of `ofAlgForm l s φ (x, g) = ⟨v⁺, ρ(x⁻¹) φ(g)⟩` is
`⟨φ(g), ρ(x) v⁺⟩`, where `⟨·, ·⟩ = gramForm`, `ρ = conjWeylRep κ e` and
`v⁺ = highestVector κ l`. -/
lemma star_ofAlgForm (h : s = 1) (x : GInf E s) (g : Gf E n) :
    star (ofAlgForm l s φ (x, g)) = gramForm (φ.val g) (conjWeylRep κ e x (highestVector κ l)) := by
  subst h
  simp [← gramForm_conjWeylRep (e := e) x⁻¹ (φ.1 _), conj_gramForm, algFormCoeff_apply]

variable (V) in
/-- Let `V` be standard (all signs `+1`, point the identity), `l` twice the Harish-Chandra parameter
of `(κ, e)`, `K` a level and `χ` a character of `K` whose values have finite order. For algebraic
forms `φ`, `φ'` on which `K` acts by `χ`, the class sum at `K` (over `Γ\G_f/K`, the term at `g`
weighted by `1/#(Γ ∩ gKg⁻¹)`) of the Gram pairings `⟨φ(g), φ'(g)⟩` is the index
`stdLevelIndex K = [stdLevel : K]`, times the dimension of the weight, times the Petersson product
`∫_{Γ\G} conj(F_φ) F_φ'`, where `F_φ = ofAlgForm l s φ` is the function
`F_φ(g) = ⟨v⁺, ρ(g_∞⁻¹) φ(g_f)⟩` on the group. -/
theorem classSum_gramForm_eq_mul_petersson [hV : V.IsStd] (h : IsHCParam (n := n) κ e l)
    (K : Subgroup (Gf E n)) [IsLevel K] (χ : K →* ℂ) (hχ : ∀ k : K, IsOfFinOrder (χ k))
    {φ φ' : AlgForm n κ e}
    (hφ : φ ∈ levelSpace (algFormRep κ e) K χ) (hφ' : φ' ∈ levelSpace (algFormRep κ e) K χ) :
    classSum stdRatPoints K (fun g : Gf E n ↦ gramForm (φ.val g) (φ'.val g)) =
      (stdLevelIndex K : ℂ) * (card (WeylIndex n κ) : ℂ) *
        V.petersson (ofAlgForm l s φ) (ofAlgForm l s φ') := by
  -- The Petersson product is an integral over `Γ \ G`, hence a multiple of the class integral of
  -- the Gram pairings. As `χ` has values of norm `1`, these are fixed by `K`: it is the class sum.
  have h_pet :
      V.petersson (ofAlgForm l s φ) (ofAlgForm l s φ') =
        (card (WeylIndex n κ) * stdLevelIndex K : ℂ)⁻¹ *
          classIntegral stdRatPoints K fun g : Gf E n ↦ gramForm (φ.val g) (φ'.val g) :=
    integral_mul_eq_classIntegral h K (isForm_ofAlgForm h φ).conj.toIsAutomorphic
      (fun g : Gf E n ↦ gramForm (φ.val g)) (star_ofAlgForm hV.signs_eq_one)
  have h_fix : K ≤ rightStabilizer fun g : Gf E n ↦ gramForm (φ.val g) (φ'.val g) := by
    intro k hk g
    have h_left : φ.val (g * k) = χ ⟨k, hk⟩ • φ.val g :=
      congrFun (congrArg Subtype.val (hφ ⟨k, hk⟩)) g
    have h_right : φ'.val (g * k) = χ ⟨k, hk⟩ • φ'.val g :=
      congrFun (congrArg Subtype.val (hφ' ⟨k, hk⟩)) g
    simp [h_left, h_right, ← mul_assoc, RCLike.mul_conj, (hχ ⟨k, hk⟩).norm_eq_one]
  have h_card : (card (WeylIndex n κ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr card_ne_zero
  have h_index : (stdLevelIndex K : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (isCompact_stdLevel.relIndex_ne_zero IsLevel.isOpen)
  rw [h_pet, ← classIntegral_eq_classSum h_fix]
  field_simp

end Space

end New

end

end GrhPort0

-- Lib.Weil.CompactLift.ThetaKernelDefs
section GrhPort1

/-!
# The jet matrix of a definite pair is a kernel for algebraic forms

An abstract theta kernel is an action of `G × G'` on a space of data, with a jet matrix for each
datum that is equivariant for the rational points. Such a kernel lifts algebraic forms from rank `n`
to rank `n'`.

* `New.IsLiftWeight`: the condition on ranks and weights under which the lift exists.
* `New.Kernel`: the abstract theta kernel.
* `New.Kernel.lift`, `New.Kernel.lift_equivariant`: the theta lift of a kernel and its equivariance
  under `G × G'`.
* `New.schurCoeffPoly`: the polynomial `Aᵀ S(z) ξ`, with `S = schur κ`.
  `New.dotProduct_schurJet_mulVec` writes the entries of the jet matrix as jets along it.
  `New.realPairWeil_schurCoeffPoly` gives the action of the real points on it, and
  `New.theta_pairWeil_schurCoeffPoly` its theta function as a coefficient of the jet matrix.
* `New.thetaKernel`: the kernel of the definite pair, which sends `f` to
  `schurJet κ (jetSeries _ c f)`.

Notions from other files:
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.finitePart`: The finite part 𝒮_f: the subspace of 𝒮(V) spanned by the translates of the
  vacuum under the finite Heisenberg operators `New.Space.finHeisenbergOp`.
* `New.rightStabilizer`: The subgroup of k in G with f(gk) = f(g) for all g.
* `New.AlgForm`: Smooth algebraic forms of weight (κ, e): functions φ on G_f with values in vectors
  indexed by `New.WeylIndex n κ`, with φ(γg) = ρ(γ)φ(g) for rational γ and an open stabiliser.
* `New.schurJet`: The matrix of jets of a power series along the entries of `schur κ`.

## Relation to the literature

Known; see `Lib.Weil.CompactLift.DefiniteThetaLift` for sources.
-/

noncomputable section

namespace New

open NumberField Matrix MvPolynomial Space Fock Finset GeneralLinearGroup G Fintype Subgroup

/-- Scaling the variables of a complex polynomial by `t` scales the coefficient of a monomial
by `t` to the power of its degree. -/
lemma coeff_aeval_smul_X {σ : Type*} (Q : MvPolynomial σ ℂ) (t : ℂ) (m : σ →₀ ℕ) :
    (Q.aeval fun x : σ ↦ t • X x : MvPolynomial σ ℂ).coeff m = t ^ m.degree * Q.coeff m := by
  induction Q using MvPolynomial.induction_on' with
  | monomial u r =>
    have h_mon : (monomial u r).aeval (fun x ↦ t • X x) = t ^ u.degree • monomial u r := by
      rw [aeval_monomial, monomial_eq]
      simp [Finsupp.prod, smul_pow, prod_smul, prod_pow_eq_pow_sum, Finsupp.degree_apply,
        -prod_X_pow_eq_monomial]
    classical
    rw [h_mon]
    by_cases h : u = m <;> simp [h]
  | add p q hp hq => simp [hp, hq, mul_add, -aeval_eq_bind₁]

/-- A complex polynomial is homogeneous of degree `d` exactly when multiplying the variables by
any `t ≠ 0` multiplies it by `t ^ d`. -/
lemma isHomogeneous_iff_aeval_smul_X {σ : Type*} {Q : MvPolynomial σ ℂ} {d : ℕ} :
    Q.IsHomogeneous d ↔ ∀ t : ℂ, t ≠ 0 → Q.aeval (fun x : σ ↦ t • X x) = t ^ d • Q := by
  refine ⟨fun hQ t _ ↦ ?_, fun hQ m hm ↦ ?_⟩
  · ext m
    rw [coeff_aeval_smul_X, coeff_smul, smul_eq_mul]
    by_cases h : m.degree = d
    · rw [h]
    · simp [hQ.coeff_eq_zero h]
  · -- Compare the coefficients at `m` for `t = 2`.
    have h_pow : (2 : ℂ) ^ m.degree = 2 ^ d := mul_right_cancel₀ hm <| by
      rw [← coeff_aeval_smul_X, hQ 2 two_ne_zero, coeff_smul, smul_eq_mul]
    rw [Finsupp.degree_eq_weight_one] at h_pow
    exact Nat.pow_right_injective le_rfl (mod_cast h_pow)

/-- The weight `(κ, e)` of rank `n` goes up to rank `n'` along the exponent `eb`. Here `κ τ h` is
the number of columns of height `h` at the place `τ`. There are three conditions: no column has
height strictly between `card n` and `card n'`, and `card n ≤ card n'` (`New.FitsRanks`); the
rank grows, `card n < card n'`; and `e τ = eb τ + κ τ (card n)`, since in rank `n` the columns of
height `card n` give a power of the determinant, whose exponent is added to `eb τ`. -/
def IsLiftWeight {Φ : Type} (n n' : Type) [Fintype n] [Fintype n'] (κ : Φ → ℕ → ℕ) (eb e : Φ → ℤ) :
    Prop :=
  -- `FitsRanks`: no column has a height strictly between the two ranks, and `card n ≤ card n'`.
  FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ ∧
  Fintype.card n < Fintype.card n' ∧
  -- The columns of height `card n` are added to the exponent of the determinant.
  e = fun τ ↦ eb τ + κ τ (Fintype.card n)

section

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {κ : InfinitePlace E → ℕ → ℕ} {eb e : InfinitePlace E → ℤ}
  (V : Space E n s) (T : Space E n' s') (a b : AutChar E) (ea : InfinitePlace E → ℤ)
  (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ)

/-! ### The Fock polynomial and the finite Weil representation -/

/-- For a covector A and a vector ξ, the polynomial Aᵀ S_κ(z) ξ in the entries of the n′ × n
matrices z_τ, one for each infinite place τ, where S_κ = `schur κ`. S_κ(z) has rows indexed by
`WeylIndex n' κ` and columns by `WeylIndex n κ`, and its entries are polynomials in the z_τ. -/
def schurCoeffPoly {E : Type} [Field E] [NumberField E] {κ : InfinitePlace E → ℕ → ℕ}
    (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ) : MvPolynomial (InfinitePlace E × n' × n) ℂ :=
  C ∘ A ⬝ᵥ schur κ (fun τ : InfinitePlace E ↦ of fun (b : n') (c : n) ↦ X (τ, b, c)) *ᵥ C ∘ ξ

/-- The finite Heisenberg operator `New.Space.finHeisenbergOp` of a vector x over the finite adeles,
restricted to the finite part 𝒮_f of 𝒮(V). -/
@[simps! apply_coe]
def Space.heisenbergFinPart (x : n → 𝔸f E) : Module.End ℂ V.finitePart :=
  LinearMap.restrict (V.finHeisenbergOp x) fun _ ↦ finHeisenbergOp_mem_finitePart x

/-- The Weil representation `pairWeil V T a b` at the finite points, restricted to the finite part
of 𝒮(Hom(V, T)). -/
@[simps! apply_apply_coe]
def pairWeilFinite : Gf E n × Gf E n' →* Module.End ℂ (V.hom T).finitePart where
  toFun p :=
    LinearMap.restrict (pairWeil V T a b ((1, p.1), 1, p.2)).1 fun f hf ↦ by
      -- Up to a scalar, `pairWeil` is `ω` at a point whose infinite part is trivial (`onHom_fin`).
      refine (finitePart _).smul_mem _ ?_
      erw [onHom_fin]
      exact omega_mem_finitePart _ hf
  map_one' := by
    ext
    simp [Prod.mk_one_one]
  map_mul' p q := by
    ext f : 2
    change _ = pairWeil V T a b _ (pairWeil V T a b _ f)
    simp [rep_apply_apply]

variable (n n' κ e) in
/-- An abstract theta kernel with data in S. It consists of a representation ω of G_f × G'_f on S,
and a linear map `jetMap` from S to linear maps from functions on `WeylIndex n κ` to functions on
`WeylIndex n' κ`, equivariant for the rational points Γ × Γ' in weight e on the source and ea on
the target; every datum has an open stabiliser. The subgroup K does not enter the fields: it is the
level at which `New.Kernel.lift` integrates. -/
structure Kernel (K : Subgroup (Gf E n)) (S : Type*) [AddCommGroup S] [Module ℂ S] where
  /-- The action of the finite points `G_f × G'_f` on the data. -/
  ω : Representation ℂ (Gf E n × Gf E n') S
  /-- The jet map of a datum, a linear map from vectors of rank `n` to vectors of rank `n'`. -/
  jetMap : S →ₗ[ℂ] (WeylIndex n κ → ℂ) →ₗ[ℂ] WeylIndex n' κ → ℂ
  /-- The jet map is equivariant for the rational points `Γ × Γ'`:
  `jetMap (ω (γ, δ) Φ) (weightRep κ e γ v) = weightRep κ ea δ (jetMap Φ v)`. -/
  equivariant (γ : U (stdSpace E n).J) (δ : U (stdSpace E n').J) (Φ : S) (v : WeylIndex n κ → ℂ) :
      jetMap (ω (stdEmbFin γ, stdEmbFin δ) Φ) ((stdSpace E n).weightRep κ e γ v) =
        (stdSpace E n').weightRep κ ea δ (jetMap Φ v)
  /-- Every datum Φ has an open stabiliser: `g ↦ ω g Φ` is invariant under an open subgroup. -/
  isOpen_stabilizer (Φ : S) : (rightStabilizer (ω · Φ)).IsOpen

end

variable {E n n' : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {κ : InfinitePlace E → ℕ → ℕ}
  {eb e ea : InfinitePlace E → ℤ} {K : Subgroup (Gf E n)} {S : Type*} [AddCommGroup S] [Module ℂ S]
  (k : Kernel n n' κ e ea K S)

@[local simp]
lemma Kernel.omega_omega (p q : Gf E n × Gf E n') (Φ : S) : k.ω p (k.ω q Φ) = k.ω (p * q) Φ := by
  simp

/-- Let `k` be an abstract theta kernel (`New.Kernel`) over a CM field `E`, with a representation
`ω` of `G_f × G'_f` on the data `S` and a jet map `jetMap` from data to linear maps from functions
on `WeylIndex n κ` to functions on `WeylIndex n' κ`. For a datum `Φ`, an algebraic form `φ` of
weight `(κ, e)` and `h ∈ G'_f`, the integrand `g ↦ jetMap(ω(g, h)Φ)(φ(g))` of the theta lift lies in
`New.smoothInvariants stdRatPoints`. In words, it is left invariant under the rational points
`U_n(E)`, and its stabiliser under right translation is open. -/
@[simp]
lemma Kernel.integrand_mem_smoothInvariants (Φ : S) (φ : AlgForm n κ e) (h : Gf E n') :
    (fun g : Gf E n ↦ k.jetMap (k.ω (g, h) Φ) (φ.val g)) ∈ smoothInvariants stdRatPoints := by
  obtain ⟨hφ_smooth, hφ_equiv⟩ := φ.property
  constructor
  · -- Left invariance: `φ` is equivariant, and `equivariant` at `(γ, 1)` absorbs `γ`.
    rintro _ ⟨γ, rfl⟩ g
    simpa [hφ_equiv γ] using k.equivariant γ 1 (k.ω (g, h) Φ) (φ.val g)
  · -- The stabiliser contains the open subgroup of the `a` that fix `φ` and for which `(a, 1)`
    -- fixes `Φ`.
    let L : Subgroup (Gf E n) :=
      rightStabilizer φ.val ⊓ comap (.inl _ _) (rightStabilizer fun g ↦ k.ω g Φ)
    have hL_open : IsOpen (L : Set (Gf E n)) :=
      .inter hφ_smooth ((k.isOpen_stabilizer Φ).preimage (.prodMk_left 1))
    refine L.isOpen_mono (fun a ha ↦ ?_) hL_open
    obtain ⟨ha_φ, ha_Φ⟩ := Subgroup.mem_inf.1 ha
    refine mem_rightStabilizer.2 fun g ↦ ?_
    have h_ω_eq : k.ω (g * a, h) Φ = k.ω (g, h) Φ := by
      simpa using mem_rightStabilizer.1 (Subgroup.mem_comap.1 ha_Φ) (g, h)
    rw [h_ω_eq, mem_rightStabilizer.1 ha_φ g]

variable [IsLevel K]

/-- The theta lift with datum Φ. An algebraic form φ of weight (κ, e) goes to the algebraic form
h ↦ ∫ jetMap(ω(g,h)Φ)(φ(g)) dg of weight (κ, ea). The integral is over Γ\G_f, Γ the rational
points, for the Haar measure with vol K = 1 (`New.classIntegral`). -/
def Kernel.lift : S →ₗ[ℂ] AlgForm n κ e →ₗ[ℂ] AlgForm n' κ ea := by
  refine LinearMap.mk₂ ℂ
    (fun Φ φ ↦
      ⟨fun h ↦ classIntegral stdRatPoints K fun g ↦ k.jetMap (k.ω (g, h) Φ) (φ.1 g), ?_,
        fun γ h ↦ ?_⟩)
    (fun Φ Φ' φ ↦ ?_) (fun c Φ φ ↦ ?_) (fun Φ φ φ' ↦ ?_) fun c Φ φ ↦ ?_
  · -- Smoothness: the lift is fixed by the open subgroup of the `a` with `(1, a)` fixing `Φ`.
    refine (comap (.inr _ _) (rightStabilizer fun g ↦ k.ω g Φ)).isOpen_mono (fun a ha h ↦ ?_)
      ((k.isOpen_stabilizer Φ).preimage (.prodMk_right 1))
    simp [← (ha ⟨·, h⟩)]
  · -- Equivariance: the action of `γ` commutes with the integral, and `equivariant` at `(1, γ)`
    -- moves it into `k.ω`.
    exact classIntegral_map_mul_right (weightRep κ ea _ γ).toAddMonoidHom 1
      (k.integrand_mem_smoothInvariants Φ φ h) (by simp [← k.equivariant 1])
  -- Bilinearity: the integral is additive and commutes with scalars.
  · ext : 2
    simp [classIntegral_add, ← Pi.add_def]
  · ext h : 2
    exact classIntegral_map_mul_right (DistribSMul.toAddMonoidHom _ c) 1
      (k.integrand_mem_smoothInvariants Φ φ h) (by simp)
  · ext : 2
    simp [classIntegral_add, ← Pi.add_def]
  · ext h : 2
    exact classIntegral_map_mul_right (DistribSMul.toAddMonoidHom _ c) 1
      (k.integrand_mem_smoothInvariants Φ φ h) (by simp)

/-- Equivariance of the theta lift: the lift with datum ω(a,b)Φ of the right translate of φ by a
is the right translate by b of the lift of φ with datum Φ. -/
lemma Kernel.lift_equivariant (a : Gf E n) (b : Gf E n') (Φ : S) (φ : AlgForm n κ e) :
    k.lift (k.ω (a, b) Φ) (algFormRep κ e a φ) = algFormRep κ ea b (k.lift Φ φ) := by
  -- The integral over `g` is invariant under the right translation `g ↦ g * a`.
  ext h : 2
  have h_shift (g : Gf E n) : k.jetMap (k.ω (g, h) (k.ω (a, b) Φ))
      ((algFormRep κ e a φ).val g) = k.jetMap (k.ω (g * a, h * b) Φ) (φ.val (g * a)) := by simp
  exact classIntegral_map_mul_right (.id _) a (k.integrand_mem_smoothInvariants Φ φ (h * b)) h_shift

lemma coe_map_conj_inv_eq_transpose (u : USign (1 : n → ℤˣ)) :
    (u.val⁻¹.map (starRingEnd ℂ)).val = uᵀ := by
  -- For the identity form the inverse of `u` is its conjugate transpose.
  have h_inv : ((u.val⁻¹ : GL n ℂ) : Matrix n n ℂ) = ((u.val : GL n ℂ) : Matrix n n ℂ)ᴴ := by
    simpa [signMatrix_one] using U.coe_inv (signMatrix_mul_self (ε := (1 : n → ℤˣ))) u
  change ((u.val⁻¹ : GL n ℂ) : Matrix n n ℂ).map (starRingEnd ℂ) = uᵀ
  ext i j
  simp [h_inv]

/-- For a covector A, a vector ξ and a power series F, A paired with the Schur jet matrix of F
applied to ξ is the jet of F along the polynomial Aᵀ S_κ(z) ξ. -/
lemma dotProduct_schurJet_mulVec (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ)
    (F : MvPowerSeries (InfinitePlace E × n' × n) ℂ) :
    A ⬝ᵥ schurJet κ F *ᵥ ξ = jet ℂ (schurCoeffPoly A ξ) F := by
  simp [schurCoeffPoly, schurJet, dotProduct, mulVec, C_mul', mul_comm]

/-- Assume `IsLiftWeight n n' κ eb e`, i.e. the weight `(κ, e)` of rank `n` goes up to rank `n'`
along `eb`. Then applying a ring homomorphism `φ` to an entry of the Schur jet matrix of a power
series `F` gives the same entry of the Schur jet matrix of the power series obtained by applying `φ`
to the coefficients of `F`. -/
lemma map_schurJet (hκ : IsLiftWeight n n' κ eb e) {R S : Type} [CommRing R] [CommRing S]
    (i' : WeylIndex n' κ) (i : WeylIndex n κ) (φ : R →+* S)
    (F : MvPowerSeries (InfinitePlace E × n' × n) R) :
    φ (schurJet κ F i' i) = schurJet κ (F.map φ) i' i := by
  simp [schurJet, map_jet, map_schur hκ.1]

/-- Under `IsLiftWeight n n' κ eb e`, evaluating `schurCoeffPoly A ξ` at z gives Aᵀ S_κ(z) ξ, for
the matrices z_τ with entries z(τ, b, c). -/
lemma eval_schurCoeffPoly (hκ : IsLiftWeight n n' κ eb e) (z : InfinitePlace E × n' × n → ℂ)
    (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ) :
    eval z (schurCoeffPoly A ξ) =
      A ⬝ᵥ schur κ (fun τ : InfinitePlace E ↦ of fun (b : n') (c : n) ↦ z ⟨τ, b, c⟩) *ᵥ ξ := by
  simp [schurCoeffPoly, dotProduct, mulVec, map_schur hκ.1]

/-- Let `E` be a CM field, and assume `IsLiftWeight n n' κ eb e`: `card n < card n'`,
no column has height strictly between them, and `e τ = eb τ + κ τ (card n)`. For real points `x` of
U(n) and `y` of U(n') (signs `1`), the real Weil representation `realPairWeil ea eb` acts by
`∏_w (det y_w)^{ea_w} (det x_w)^{−eb_w}` times the Fock operator of `z ↦ y z x⁻¹`, and it sends
`schurCoeffPoly A ξ = Aᵀ S_κ(z) ξ` to `schurCoeffPoly (A ᵥ* conjWeylMatrix κ ea y⁻¹) (conjWeylRep κ
e x ξ)`. That is, `y⁻¹` acts on the covector `A` and `x` acts on the vector `ξ` by the conjugate
Weyl representations of weights `(κ, ea)` and `(κ, e)`. -/
lemma realPairWeil_schurCoeffPoly (hκ : IsLiftWeight n n' κ eb e) {ea : InfinitePlace E → ℤ}
    (x : GInf E (1 : n → ℤˣ)) (y : GInf E (1 : n' → ℤˣ)) (A : WeylIndex n' κ → ℂ)
    (ξ : WeylIndex n κ → ℂ) :
    realPairWeil (s := 1) (s' := 1) ea eb (x, y) (schurCoeffPoly A ξ) =
      schurCoeffPoly (A ᵥ* conjWeylMatrix κ ea y⁻¹) (conjWeylRep κ e x ξ) := by
  -- By `realPairWeil_polyVector`, `(x⁻¹, y)` substitutes `yᵀ z xᵀ` for `z`, times powers of `det x`
  -- and `det y`; `schur κ` turns this product into the actions on `A` and on `ξ`.
  obtain ⟨x, rfl⟩ := inv_surjective x
  have h_parts : FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ ∧ card n < card n' ∧
      e = fun τ ↦ eb τ + κ τ (card n) := hκ
  obtain ⟨h_fits, h_lt, rfl⟩ := h_parts
  -- `schur_mul_right`, with its exponent of `det (g τ)` computed from `card n < card n'`.
  have h_schur_mul (z : InfinitePlace E → Matrix n' n ℂ) (g : InfinitePlace E → Matrix n n ℂ) :
      schur κ (fun τ ↦ z τ * g τ) = (∏ τ, (g τ).det ^ κ τ (card n)) • (schur κ z * schur κ g) := by
    simpa [schurDetExp, h_lt] using schur_mul_right h_fits z g
  -- The double sums that the substitution produces are the entries of `yᵀ w xᵀ`.
  have h_entry (w : InfinitePlace E × n' × n → ℂ) (τ : InfinitePlace E) :
      (of fun (b : n') (c : n) ↦ ∑ i : n', ∑ j : n, ((y τ : GL n' ℂ) : Matrix n' n' ℂ) i b *
          (((x τ : GL n ℂ) : Matrix n n ℂ) c j * w (τ, i, j))) =
        ((y τ : GL n' ℂ) : Matrix n' n' ℂ)ᵀ *
          ((of fun (b : n') (c : n) ↦ w (τ, b, c)) * ((x τ : GL n ℂ) : Matrix n n ℂ)ᵀ) := by
    ext b c
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  ext w
  -- Evaluate both polynomials at `w` and collect the Schur matrices on the right into one;
  -- determinants of transposes are left for the next step. `aeval_def` must act first (`↓`):
  -- otherwise the substitution stays unexpanded. Without `-map_inv` and `-val_map_apply` the
  -- conjugated inverses leave the form that `coe_map_conj_inv_eq_transpose` rewrites.
  simp [realPairWeil_polyVector, ↓aeval_def, ← eval_assoc, eval_schurCoeffPoly hκ,
    conjWeylRep, weylRep, -map_inv, mul_smul, coe_map_conj_inv_eq_transpose, Units.smul_def,
    -val_map_apply, _root_.zpow_add, -det_transpose, -map_smul, dotProduct_mulVec,
    ← h_schur_mul, prod_mul_distrib, principalMinor_of_forall,
    DiscreteSeries.principalMinor_of_forall_not]
  -- Both sides are now the same multiple of `Aᵀ S_κ(yᵀ w xᵀ) ξ`.
  simp [h_entry, vecMul_smul, field, ← schur_mul_left h_fits, mul_right_comm]

variable [WeilData E]

/-- If the ranks fit `κ` (`New.FitsRanks`), scaling the entries of the variable matrices `z τ` by
`c` multiplies each entry of `schur κ z` by `c` to the number of boxes in the columns of height
below `card n'`. -/
lemma aeval_smul_X_schur {Φ : Type} [Fintype Φ] [DecidableEq Φ] {κ : Φ → ℕ → ℕ}
    (h_fits : FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ) (c : ℂ) (i' : WeylIndex n' κ)
    (i : WeylIndex n κ) :
    aeval (R := ℂ) (fun x : Φ × n' × n ↦ c • X (R := ℂ) x)
        (schur κ (fun τ : Φ ↦ of fun (b : n') (a : n) ↦ X (τ, b, a)) i' i) =
      c ^ boxes κ (card n') •
        schur κ (fun τ : Φ ↦ of fun (b : n') (a : n) ↦ X (τ, b, a)) i' i := by
  let R : Type := MvPolynomial (Φ × n' × n) ℂ
  have h_smul : schur κ (fun τ ↦ (C c : R) • of fun (b : n') (a : n) ↦ (X (τ, b, a) : R)) =
      (C c : R) ^ boxes κ (card n') • schur κ fun τ ↦ of fun b a ↦ (X (τ, b, a) : R) := by
    rw [schur_smul h_fits, prod_pow_eq_pow_sum]
  simpa [map_schur h_fits, ← C_mul', smul_of, Pi.smul_def] using congrFun₂ h_smul i' i

/-- If the ranks fit `κ` (`New.FitsRanks`), the entries of `schur κ z` are homogeneous polynomials
in the entries of the variable matrices `z τ`. The degree is the number of boxes in the columns of
height below `card n'`. -/
lemma isHomogeneous_schur {Φ : Type} [Fintype Φ] [DecidableEq Φ] {κ : Φ → ℕ → ℕ}
    (h_fits : FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    (schur κ (fun τ : Φ ↦ of fun (b : n') (a : n) ↦ X (τ, b, a)) i' i :
      MvPolynomial (Φ × n' × n) ℂ).IsHomogeneous (boxes κ (card n')) :=
  isHomogeneous_iff_aeval_smul_X.2 fun c _ ↦ aeval_smul_X_schur h_fits c i' i

/-- Assume `IsLiftWeight n n' κ eb e`. Scaling the variables of the Taylor series of f by `c`
multiplies its Schur jet matrix by `c` to the number of boxes in the columns of height below
`card n'`. -/
lemma schurJet_jetSeries_eq_smul (hκ : IsLiftWeight n n' κ eb e) (c : ℂ)
    (f : 𝒮 ((stdSpace E n).hom (stdSpace E n'))) :
    schurJet κ (jetSeries ((stdSpace E n).hom (stdSpace E n')) c f) =
      c ^ boxes κ (Fintype.card n') •
        schurJet κ (jetSeries ((stdSpace E n).hom (stdSpace E n')) 1 f) := by
  -- An entry of the jet matrix is the theta functional at the Fock vector of an entry of
  -- `schur κ (c • z)`, and `c` comes out of that entry.
  ext i' i
  simp [schurJet, -aeval_eq_bind₁, aeval_smul_X_schur hκ.1 c, aeval_X_left_apply]

/-- The theta function of a Schur coefficient is a matrix coefficient of the jet matrix. Assume
`IsLiftWeight n n' κ eb e`, and let the characters `a`, `b` have weights `ea`, `eb`, with ψ, ψ' the
attached characters of the residue fields at the finite places. Let `v` be the Fock vector of
`schurCoeffPoly A ξ`, and move `v ⊗ f` by the adelic points `(x, g)` and `(y, h)`. The theta
functional of the result, times `c` to the number of boxes, is `Aᵀ y⁻¹ k x ξ`. Here `k` is the jet
matrix at the scale `c` of the translate of `f` by the finite parts `(g, h)`, and the real parts
`x`, `y` act in the weights `(κ, e)`, `(κ, ea)`. -/
lemma theta_pairWeil_schurCoeffPoly (hκ : IsLiftWeight n n' κ eb e) (c : ℂ) {a b : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ') (x : GInf E (1 : n → ℤˣ)) (g : Gf E n) (y : GInf E (1 : n' → ℤˣ))
    (h : Gf E n') (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ)
    (f : 𝒮 ((stdSpace E n).hom (stdSpace E n'))) :
    c ^ boxes κ (card n') * ((stdSpace E n).hom (stdSpace E n')).θ
        (pairWeil (stdSpace E n) (stdSpace E n') a b ((x, g), y, h)
          (integrated ((stdSpace E n).hom (stdSpace E n'))
            (polyVector (realSigns E (homSigns 1 1)) (schurCoeffPoly A ξ)) f)) =
      A ⬝ᵥ conjWeylRep κ ea y⁻¹
        (schurJet κ (jetSeries ((stdSpace E n).hom (stdSpace E n')) c
          (pairWeil (stdSpace E n) (stdSpace E n') a b ((1, g), 1, h) f)) *ᵥ
            conjWeylRep κ e x ξ) := by
  -- The real parts act on the polynomial through `A` and `ξ`, the finite parts act on `f`, and the
  -- theta functional of a polynomial tensored with a datum is a jet of its Taylor series.
  rw [pairWeil_integrated_all, realPairWeil_schurCoeffPoly hκ, schurJet_jetSeries_eq_smul hκ c]
  simp [conjWeylRep, dotProduct_mulVec, ↓dotProduct_schurJet_mulVec, -mulVec_mulVec, smul_mulVec]

/-- The theta kernel of the definite pair `stdSpace E n`, `stdSpace E n'`, for characters `a`, `b`
of weights `ea`, `eb` and a subgroup `K` of the finite points. The data are the finite part of
𝒮(Hom), with the action `pairWeilFinite (stdSpace E n) (stdSpace E n') a b` of the finite points. A
datum `f` gives a linear map from vectors of weight `(κ, e)` in rank `n` to those of weight
`(κ, ea)` in rank `n'`. Its matrix is `schurJet κ (jetSeries _ c f)`: the jets along `schur κ` of
the Taylor series of the theta function of `f`, with derivatives scaled by `c`. -/
def thetaKernel (hκ : IsLiftWeight n n' κ eb e) (c : ℂ) {a b : AutChar E} {ea : InfinitePlace E → ℤ}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ') (K : Subgroup (Gf E n)) :
    Kernel n n' κ e ea K ((stdSpace E n).hom (stdSpace E n')).finitePart where
  ω := pairWeilFinite (stdSpace E n) (stdSpace E n') a b
  jetMap := Matrix.toLin'.1 ∘ₗ schurJet κ ∘ₗ jetSeries ((stdSpace E n).hom (stdSpace E n')) c ∘ₗ
    (finitePart ((stdSpace E n).hom (stdSpace E n'))).subtype
  equivariant γ γ' f v := by
    -- Pair both sides with a covector `A`. By `theta_pairWeil_schurCoeffPoly` the theta function
    -- of `schurCoeffPoly A v` tensored with `f` is a coefficient of the jet matrix at `(γ, γ')`
    -- and at `(1, 1)`, and the two values agree because `γ` and `γ'` are rational.
    let V : Space E (n' × n) (homSigns 1 1) := (stdSpace E n).hom (stdSpace E n')
    have h_inv (F : 𝒮 V) :
        V.θ (pairWeil (stdSpace E n) (stdSpace E n') a b
          ((stdSpace E n).ratEmbed γ, (stdSpace E n').ratEmbed γ') F) = V.θ F := by
      simpa using pairWeil_of_mem_Gamma _ _ a b ⟨γ, rfl⟩ ⟨γ', rfl⟩ F 0
    let x : GInf E (1 : n → ℤˣ) := ((stdSpace E n).ratEmbed γ).1
    let y : GInf E (1 : n' → ℤˣ) := ((stdSpace E n').ratEmbed γ').1
    let f' : 𝒮 V :=
      pairWeil (stdSpace E n) (stdSpace E n') a b ((1, stdEmbFin γ), 1, stdEmbFin γ') f.val
    have h_coeff (A : WeylIndex n' κ → ℂ) :
        A ⬝ᵥ conjWeylRep κ ea y⁻¹ (schurJet κ (V.jetSeries c f') *ᵥ conjWeylRep κ e x v) =
          A ⬝ᵥ schurJet κ (V.jetSeries c f.val) *ᵥ v := by
      let F : 𝒮 V := V.integrated (polyVector (realSigns E (homSigns 1 1)) (schurCoeffPoly A v)) f
      calc
        _ = c ^ boxes κ (card n') * V.θ (pairWeil (stdSpace E n) (stdSpace E n') a b
              ((stdSpace E n).ratEmbed γ, (stdSpace E n').ratEmbed γ') F) :=
          (theta_pairWeil_schurCoeffPoly hκ c ha hb x (stdEmbFin γ) y (stdEmbFin γ') A v f).symm
        _ = c ^ boxes κ (card n') * V.θ F := by rw [h_inv]
        _ = _ := by
          simpa only [Prod.mk_one_one, map_one, inv_one, Module.End.one_apply,
            one_apply_eq_self]
            using theta_pairWeil_schurCoeffPoly hκ c ha hb 1 1 1 1 A v f
    change schurJet κ (V.jetSeries c f') *ᵥ conjWeylRep κ e x v =
      conjWeylRep κ ea y (schurJet κ (V.jetSeries c f.val) *ᵥ v)
    have h_eq : conjWeylRep κ ea y⁻¹ (schurJet κ (V.jetSeries c f') *ᵥ conjWeylRep κ e x v) =
        schurJet κ (V.jetSeries c f.val) *ᵥ v :=
      dotProduct_eq _ _ fun A ↦ by rw [dotProduct_comm, h_coeff, dotProduct_comm]
    rw [← h_eq, Representation.self_inv_apply]
  isOpen_stabilizer f := by
    -- The stabiliser of `f` contains an open subgroup `L × L'`.
    obtain ⟨L, L', h_fix⟩ := exists_level_pairWeil a b f.2
    refine isOpen_mono ?_ (L.prod L').2
    simp_all [LE.le, mem_prod, Subtype.ext_iff]

end New

end

end GrhPort1

-- Lib.Weil.CompactLift.DefiniteThetaLift
section GrhPort2

/-!
# Theta lifts between definite unitary groups and algebraic lifts by jets

This file studies the theta correspondence from the definite space `I_n` to `I_n'` (`New.stdSpace`),
for a weight that goes up from rank `n` to the larger rank `n'` (`New.IsLiftWeight`). There are two
lifts between these groups. The theta lift is an integral of a theta kernel over `[U(n)]`, and the
algebraic lift is a class sum with the matrix of jets `New.thetaKernel`.

## Main definitions and results

* `New.IsHCParam.paramsCorrespond_iff`: the parameter `l` of the weight in rank `n` corresponds to
  `l'` (`New.ParamsCorrespond`) exactly when `l'` is the parameter of the weight `(κ, ea)` in rank
  `n'`, with the same columns `κ`.
* `New.exists_lift_ofAlgForm_eq_smul`: the analytic theta lift `New.Space.lift` with the joint
  harmonic `New.jointHarmonic` as real datum is a constant (possibly zero), divided by the index of
  the level, times the lift `New.Kernel.lift` of algebraic forms by `New.thetaKernel`.
* `New.isThetaLift_thetaKernel`: the lifts of the kernels of jets are theta lifts in the sense of
  `New.Space.IsThetaLift`.

Notions from other files:
* `New.IsLiftWeight`: `n < n'`, no column of `κ` has height strictly between the two ranks, and the
  exponent in rank `n` is `eb` plus the number `κ w (card n)` of columns of height `n`.
* `New.thetaKernel`: the kernel whose matrix at a finite datum is made of the Taylor coefficients
  (jets) of its theta series, paired with Schur polynomials.
* `New.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order: at each place `w` the numbers `l w i` are distinct, and each of them is
  `hcParameter κ e (card n) w p` for some position `p < card n`.
* `New.stdSpace`: the definite space `I_n`, the sum of `n` norms with its standard lattice.

## Relation to the literature

Known result: Theta lift for a definite unitary pair as a class sum on algebraic modular forms. The
pair is U(n)×U(n′) over a CM field with `New.WeilData`, n < n′, and the kernel is the matrix of
Taylor coefficients of the theta function against Schur polynomials. The constant is left
unspecified. Source: B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999); Kashiwara–Vergne
1978; R. Howe, Transcending classical invariant theory, JAMS 2 (1989).
-/

/-! ## The harmonic theta lift of definite spaces as a multiple of the algebraic lift -/

section DefiniteLift

open NumberField Matrix Finset MvPolynomial Fintype New.Space

variable {E n n' : Type} [Field E] [NumberField E] [Fintype n] [Fintype n']
  {κ : InfinitePlace E → ℕ → ℕ} {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
  {ea eb ec : InfinitePlace E → ℤ}

/-- The image of `l w` under a map `f`, for `l` twice the Harish-Chandra parameter of `(κ, ec)`
(`New.IsHCParam`), is the image of the first `card n` values of `hcParameter`. -/
lemma New.IsHCParam.image_comp_eq (h : IsHCParam κ ec l) (w : InfinitePlace E) (f : ℤ → ℤ) :
    univ.image (fun i : n ↦ f (l w i)) =
      (range (card n)).image (fun p : ℕ ↦ f (hcParameter κ ec (card n) w p)) := by
  classical
  simpa [image_image, Function.comp_def] using congrArg (image f) (h.image_eq w)

/-- Theta correspondence of definite spaces of ranks `n < n'`. Let `E` be a number field, let
`κ τ h` be the number of columns of height `h` at the infinite place `τ`, and let the weight
`(κ, ec)` go up from rank `n` to rank `n'` along `eb` (`New.IsLiftWeight`): `card n < card n'`, no
column has height strictly between `card n` and `card n'`, and `ec τ = eb τ + κ τ (card n)`. Let `l`
be the parameter of `(κ, ec)`, that is, twice its Harish-Chandra parameter in some order; then `l`
and `l'` correspond (`New.ParamsCorrespond`: the block rule `New.IsBlockRule` (for `n ≤ n'`, among
its conditions: the entries `l' w - 2 ea w + card n` are those of `l w - 2 eb w + card n'` plus
`doubledBlock (card n' - card n)`) holds at every infinite place, for the signs `1` and characters
of U(1) of weights `ea`, `eb`) exactly when `l'` is the parameter of `(κ, ea)`. -/
lemma New.IsHCParam.paramsCorrespond_iff (hl : IsHCParam κ ec l) (hκ : IsLiftWeight n n' κ eb ec) :
    ParamsCorrespond (n := n) (n' := n') ea eb l l' 1 1 ↔ IsHCParam κ ea l' := by
  classical
  obtain ⟨fits, h_lt, rfl⟩ := hκ
  -- No column has height strictly between the two ranks.
  have sum_eq (w : InfinitePlace E) (p : ℕ) :
      ∑ x ∈ Ioo p (card n'), κ w x = ∑ x ∈ Ioc p (card n), κ w x :=
    (sum_subset (Ioc_subset_Ioo_right h_lt) (by grind [FitsRanks])).symm
  -- The shifted entries of the parameter of `(κ, ea)` in rank `n'`, in decreasing order.
  let entry (w : InfinitePlace E) (p : ℕ) : ℤ :=
    hcParameter κ ea (card n') w p - 2 * ea w + card n
  -- The first `card n` of them are positive, and they are the shifted entries of `l`.
  have h_low (w : InfinitePlace E) (p : ℕ) (hp : p < card n) :
      hcParameter κ (fun τ ↦ eb τ + κ τ (card n)) (card n) w p - 2 * eb w + card n' = entry w p ∧
        0 < entry w p := by
    have h_split : (Ioo p (card n)).sum (κ w) + κ w (card n) = ∑ x ∈ Ioc p (card n), κ w x :=
      sum_Ioo_add_eq_sum_Ioc hp
    simp only [entry, hcParameter, diagramWeight_apply, sum_eq]
    omega
  -- The others form the block `[n' - n]`.
  have h_high (w : InfinitePlace E) (p : ℕ) (hp : card n ≤ p) :
      entry w p = card n' + card n - 1 - 2 * p := by
    simp only [entry, hcParameter, diagramWeight_apply, sum_eq, Ioc_eq_empty hp.not_gt,
      Finset.sum_empty]
    omega
  have h_entries (w : InfinitePlace E) :
      univ.image (shiftedEntry (eb w) (card n') (l w)) ∪ doubledBlock (card n' - card n) =
        (range (card n')).image (entry w) := by
    have h_small : univ.image (shiftedEntry (eb w) (card n') (l w)) =
        (range (card n)).image (entry w) :=
      (hl.image_comp_eq w fun y : ℤ ↦ y - 2 * eb w + card n').trans
        (image_congr fun p hp ↦ (h_low w p (by simpa using hp)).1)
    have h_block : doubledBlock (card n' - card n) = (Ico (card n) (card n')).image (entry w) := by
      ext y
      simp only [doubledBlock, mem_image, mem_range, mem_Ico]
      refine ⟨fun ⟨b, hb, hy⟩ ↦ ⟨card n + b, ?_⟩, fun ⟨p, hp, hy⟩ ↦ ⟨p - card n, ?_⟩⟩
      · grind [h_high w (card n + b) (by omega)]
      · grind [h_high w p hp.1]
    rw [h_small, h_block, ← image_union, range_eq_Ico, range_eq_Ico,
      Ico_union_Ico_eq_Ico (Nat.zero_le _) h_lt.le]
  constructor
  · intro h_rule w
    refine ⟨(h_rule w).hasGap_right.injective, fun r ↦ ?_⟩
    obtain ⟨p, hp, h_eq⟩ :
        ∃ p ∈ range (card n'), entry w p = shiftedEntry (ea w) (card n) (l' w) r :=
      mem_image.1 (by simp [← h_entries, ← (h_rule w).entries_of_le h_lt.le])
    exact ⟨p, mem_range.1 hp, by simpa [entry, shiftedEntry] using h_eq.symm⟩
  · intro hl' w
    refine ⟨hl.hasGap w _, hl'.hasGap w _, fun _ ↦ ?_, fun h_ge ↦ absurd h_lt h_ge.not_gt,
      -- The signs are all `1`; the last condition concerns negative shifted entries of `l`.
      fun _ _ _ _ ↦ rfl, fun c _ _ h_neg ↦ ?_⟩
    · exact (hl'.image_comp_eq w fun y : ℤ ↦ y - 2 * ea w + card n).trans (h_entries w).symm
    · -- A shifted entry of `l` is positive, so it is not negative.
      obtain ⟨p, hp, hc⟩ : ∃ p < card n, l w c = hcParameter κ _ (card n) w p := (hl w).2 c
      grind [shiftedEntry, h_low w p hp]

/-- The joint harmonic is a multiple of the Fock polynomial of two highest vectors. Let `E` be a CM
field with Weil data, let the weight `(κ, ec)` of rank `n` go up to rank `n'` along `eb`, and let
`l`, `l'` be parameters of `(κ, ec)` and `(κ, ea)`. Then `jointHarmonic ea eb l l' 1 1` is a
multiple of `schurCoeffPoly` at the highest vectors of `l` and of `l'`, the latter paired by the
Gram matrix `weylGramOver` of the weight. `jointHarmonic ea eb l l' 1 1` is the product over the
infinite places `w` of the chosen polynomials `jointHarmonicAt`, each in the variables of `w` and,
by `isJointHarmonic_jointHarmonicAt`, a joint highest vector for the match of `l' w` with `-l w`.
Here a parameter is twice the Harish-Chandra parameter, and `schurCoeffPoly A ξ` is the polynomial
`z ↦ Aᵀ S_κ(z) ξ` for the Schur matrix `S_κ`. -/
lemma New.exists_smul_schurCoeffPoly_eq_jointHarmonic {E : Type} [Field E] [CMType E]
    {κ : InfinitePlace E → ℕ → ℕ} {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
    {ea eb ec : InfinitePlace E → ℤ} [DecidableEq n'] [DecidableEq n]
    [WeilData E] (hl : IsHCParam κ ec l) (hl' : IsHCParam κ ea l')
    (hκ : IsLiftWeight n n' κ eb ec) :
    ∃ β : ℂ, β • schurCoeffPoly (highestVector κ l' ᵥ* weylGramOver) (highestVector κ l) =
      jointHarmonic ea eb l l' 1 1 := by
  have h_match : ∀ w : InfinitePlace E, IsMatch (.std 1 1 (ea w) (-eb w)) (l' w) (-l w) :=
    ((hl.paramsCorrespond_iff hκ).2 hl').isMatch
  -- The exponents `κ w i` vanish for `card n < i < card n'`; for the sign `-1` all are zero.
  have h_cols (w : InfinitePlace E) (η : ℤˣ) : ∀ i : ℕ, card {j : n // (1 : n → ℤˣ) j = η} < i →
      i < card n' → (Pi.single 1 (κ w) : ℤˣ → ℕ → ℕ) η i = 0 := by
    intro i h_low h_high
    fin_cases η
    · simpa using (hκ.1 w).2 i (mem_Ioo.2 ⟨by simpa using h_low, h_high⟩)
    · simp
  -- `M w p` is the block of variables on the first `p` rows and columns, ordered by decreasing
  -- `l' w` and `l w`.
  let M (w : InfinitePlace E) (p : ℕ) : Matrix (Fin p) (Fin p) (MvPolynomial (n' × n) ℂ) :=
    of fun i j ↦ ∑ a : n', ∑ c : n,
      if decreasingPosition (l' w) a = i ∧ decreasingPosition (l w) c = j then X (a, c) else 0
  -- The staircase product of the minors is a joint harmonic, so by uniqueness the chosen joint
  -- harmonic at `w` is a multiple of it.
  have h_stair (w : InfinitePlace E) : ∃ u : ℂ, jointHarmonicAt ea eb l l' 1 1 w =
      u • ∏ p : Fin (card n'), (M w p).det ^ κ w p := by
    have h_highest := isJointHighest_prod_det_pow_staircaseWeight (s := 1) (γ := ea w) (γ' := -eb w)
      (ν := HCParam.lowestKType (ε := 1) (l' w)) (o := decreasingPosition (l w))
      (hl w).1 (hl' w).1 (by simp [decreasingPosition]) _ (h_cols w) (by simp)
      (by simp [hl'.lowestKType_eq, diagramWeight_apply, vacuumWeight])
    simpa [M, staircaseBlock] using (h_match w).unique
      (isJointHarmonic_jointHarmonicAt (h_match w)).isJointHighest.isPreJointHarmonic
      h_highest.isPreJointHarmonic
  choose u hu using h_stair
  -- The Schur matrix of `x`, times the scalar `d`, maps the evaluation vector at the array `y` to
  -- the evaluation vector at the product `x y` (`schur_mulVec_weylEval`).
  let y : ((_ : InfinitePlace E) × n) × ℕ → ℂ := permArray fun w ↦ decreasingPosition (l w)
  let d : ℂ := (detPow ℂ (fun _ ↦ n) (schurDetExp (fun _ ↦ n) (fun _ ↦ n') κ)).eval y
  refine ⟨(∏ w : InfinitePlace E, u w) * d, funext fun x ↦ ?_⟩
  have h_schur : d * eval x (schurCoeffPoly (highestVector κ l' ᵥ* weylGramOver) (weylEval _ κ y)) =
      ∏ w : InfinitePlace E, ∏ p : Fin (card n'),
        eval (fun v : n' × n ↦ x (w, v)) (M w p)ᵀ.det ^ κ w p := by
    rw [eval_schurCoeffPoly hκ, ← smul_eq_mul, ← dotProduct_smul, schur_mulVec_weylEval hκ.1,
      highestVector, ← dotProduct_mulVec, ← GL.eval_toPoly, toPoly_weylEval]
    simp [M, y, RingHom.map_det, AlgHom.map_det, Matrix.map, permArray, highestPoly, tableauPoly,
      ite_and, apply_ite, weylKernel, rowSubst, minor, Matrix.transpose]
  rw [smul_eval, mul_assoc, highestVector.eq_def κ l, h_schur]
  simp [jointHarmonic, hu, det_transpose, prod_mul_distrib, eval_rename, Function.comp_def]

/-- The harmonic theta lift is a multiple of the algebraic lift. Let the weight `(κ, ec)` of rank
`n` go up to rank `n'` along `eb`, let `l`, `l'` be the parameters (twice the Harish-Chandra
parameters) of `(κ, ec)` and `(κ, ea)`, and let `c ≠ 0` be the scale of the jets, the Taylor
coefficients of theta series. There is a number `β` (possibly zero) with the following property for
all characters `a`, `b` of weights `ea`, `eb` (with characters `ψ`, `ψ'` of the residue fields at
the finite places, as in `HasWeight`), every level `K`, every finite datum `f` and every algebraic
form `φ`. The theta lift of the function `F_φ = ofAlgForm l 1 φ` with datum (joint harmonic) ⊗ `f`
is `β / [K₀ : K ∩ K₀]` times `F_φ'`. Here `K₀ = stdLevel E n`, and `φ'` is the lift of `φ` at `f` by
the kernel `New.thetaKernel hκ c ha hb K`, for the measure that gives `K` volume `1`. -/
lemma New.exists_lift_ofAlgForm_eq_smul {E : Type} [Field E] [CMType E]
    {κ : InfinitePlace E → ℕ → ℕ} {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
    {ea eb ec : InfinitePlace E → ℤ} [DecidableEq n'] [DecidableEq n] [WeilData E]
    (hl : IsHCParam κ ec l) (hl' : IsHCParam κ ea l') (hκ : IsLiftWeight n n' κ eb ec)
    {c : ℂ} (hc : c ≠ 0) :
    ∃ β : ℂ, ∀ {a b : AutChar E} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
        (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ') (K : Subgroup (Gf E n)) [IsLevel K]
        (f : ((stdSpace E n).hom (stdSpace E n')).finitePart) (φ : AlgForm n κ ec),
      lift (pairThetaKer (stdSpace E n) (stdSpace E n') a b)
          (integrated ((stdSpace E n).hom (stdSpace E n')) (jointHarmonic ea eb l l' 1 1) f)
          (ofAlgForm l 1 φ) =
        (β / stdLevelIndex K) • ofAlgForm l' 1 ((thetaKernel hκ c ha hb K).lift f φ) := by
  -- As the joint harmonic is a multiple of the Fock polynomial of the two highest vectors, the
  -- theta function is a matrix coefficient in the real variable, and
  -- `integral_mul_eq_classIntegral` turns the integral into a mean over the finite points.
  obtain ⟨β, hβ⟩ := exists_smul_schurCoeffPoly_eq_jointHarmonic hl hl' hκ
  let d : ℂ := β / c ^ boxes κ (card n')
  -- The factor `(card (WeylIndex n κ))⁻¹` comes from `integral_mul_eq_classIntegral`.
  refine ⟨d / card (WeylIndex n κ), fun {a b ψ ψ'} ha hb K _ f φ ↦ ?_⟩
  set k : Kernel n n' κ ec ea K ((stdSpace E n).hom (stdSpace E n')).finitePart :=
    thetaKernel hκ c ha hb K with hk
  ext ⟨y, z⟩
  -- The theta function `Θ` of the first variable is automorphic, as `f` has a level `J`.
  let Φ := integrated ((stdSpace E n).hom (stdSpace E n')) (jointHarmonic ea eb l l' 1 1) f
  let Θ (g : G E 1) : ℂ := θ _ (pairWeil (stdSpace E n) (stdSpace E n') a b (g, y, z) Φ)
  obtain ⟨J, J', hJ⟩ : ∃ (J : OpenSubgroup (Gf E n)) (J' : OpenSubgroup (Gf E n')),
      ∀ g ∈ J, ∀ g' ∈ J', pairWeil (stdSpace E n) (stdSpace E n') a b ((1, g), 1, g') f = f :=
    exists_level_pairWeil a b f.property
  -- An element of `J` acts on the finite part only, and fixes `f`.
  have Φ_fixed (g : Gf E n) (hg : g ∈ J) :
      pairWeil (stdSpace E n) (stdSpace E n') a b ((1, g), 1, 1) Φ = Φ := by
    rw [pairWeil_integrated_fin, hJ g hg 1 (one_mem J')]
  have Θ_aut : (stdSpace E n).IsAutomorphic Θ :=
    (pairThetaKer (stdSpace E n) (stdSpace E n') a b).isAutomorphic J Φ_fixed (y, z)
  -- In the real variable, `Θ` is a coefficient at the highest vector
  -- (`theta_pairWeil_schurCoeffPoly`); rescaling the jets by `c` gives the power of `c` in `d`.
  let L : (WeylIndex n' κ → ℂ) →ₗ[ℂ] ℂ :=
    d • gramForm (highestVector κ l') ∘ₗ conjWeylRep κ ea y⁻¹
  have Θ_coef (x : GInf E 1) (g : Gf E n) :
      Θ (x, g) = (L ∘ₗ k.jetMap (k.ω (g, z) f)) (conjWeylRep κ ec x (highestVector κ l)) := by
    simp [Θ, Φ, L, d, ← hβ, hk, thetaKernel, gramForm_apply, star_highestVector, dotProduct_mulVec,
      ← theta_pairWeil_schurCoeffPoly hκ c ha hb x g y z
        (highestVector κ l' ᵥ* weylGramOver) (highestVector κ l) f, field]
  -- `L` commutes with the mean, which is the value of the algebraic lift at `z`.
  refine (integral_mul_eq_classIntegral hl K Θ_aut _ Θ_coef).trans ?_
  rw [classIntegral_map_mul_right L 1 (k.integrand_mem_smoothInvariants f φ z) (by simp)]
  simp [L, algFormCoeff, Kernel.lift, field]

end DefiniteLift

/-! ## The algebraic lift by jets as a theta lift -/

namespace New

open MeasureTheory Space ThetaKernel FiniteDimensional

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n']
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e ea eb : NumberField.InfinitePlace E → ℤ}
/-- The theta integral over `[U(n)]` (for `quotMeasure`) against the coefficient of an algebraic
form `φ` at a linear form is additive in the linear form. Here `θ` is the theta functional,
`pairWeil` the Weil action of the pair twisted by `a`, `b`, and `v` any test function. -/
lemma integral_theta_mul_algFormCoeff_add [DecidableEq n'] [DecidableEq n] (a b : AutChar E)
    (v : 𝒮 ((stdSpace E n).hom (stdSpace E n'))) (φ : AlgForm n κ e) (h : G E (1 : n' → ℤˣ))
    (s t : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ) :
    ∫ g : G E 1, θ ((stdSpace E n).hom (stdSpace E n'))
      (pairWeil (stdSpace E n) (stdSpace E n') a b (g, h) v) *
        algFormCoeff 1 (s + t) φ g ∂(stdSpace E n).quotMeasure =
      (∫ g : G E 1, θ ((stdSpace E n).hom (stdSpace E n'))
        (pairWeil (stdSpace E n) (stdSpace E n') a b (g, h) v) *
        algFormCoeff 1 s φ g ∂(stdSpace E n).quotMeasure) +
      ∫ g : G E 1, θ ((stdSpace E n).hom (stdSpace E n'))
        (pairWeil (stdSpace E n) (stdSpace E n') a b (g, h) v) *
        algFormCoeff 1 t φ g ∂(stdSpace E n).quotMeasure := by
  have h_rapid (L : (WeylIndex n κ → ℂ) →ₗ[ℂ] ℂ) :
      algFormCoeff 1 L φ ∈ (stdSpace E n).rapidFunctions :=
    (isAutomorphic_algFormCoeff φ).mem_rapidFunctions fun _ _ ↦ rfl
  rw [← integral_add ((pairThetaKer _ _ a b).integrable_theta_mul (h_rapid s) v h)
    ((pairThetaKer _ _ a b).integrable_theta_mul (h_rapid t) v h)]
  simp [algFormCoeff, mul_add]
 
/-- Let `(κ, e)` go up from rank `n > 0` to rank `n' > 0` along `eb`, let `a o n` and `a o n'` be
characters at the ranks `n` and `n'` of weights `ea` and `eb` (with residue-field characters `ψ o`,
`ψ' o` at the finite places), let `c ≠ 0` and let `K` be a level. Then the lifts of the kernels of
jets `New.thetaKernel` at the scale `c` compute theta lifts (`New.Space.IsThetaLift`): for every
polynomial `P` and linear form `t` there is one linear form `t'` such that, for every index `o`,
finite datum `Φ` and form `φ`, the coefficient at `t'` of the lift of `φ` is the theta integral,
with datum `P ⊗ Φ`, of the coefficient of `φ` at `t`.

The existence of `t'` for every `P` and `t` is the consequence for theta lifts of Howe's (GL n', GL
n)-duality on polynomials on matrices; the multiplicity formula of the duality is not stated
here. -/
lemma isThetaLift_thetaKernel [Nonempty n] [Nonempty n'] [DecidableEq n'] [DecidableEq n]
    {O : Type*} {a : O → (n : Type) → [Fintype n] → AutChar E} {c : ℂ} {K : Subgroup (Gf E n)}
    [IsLevel K] {hκ : IsLiftWeight n n' κ eb e} (hc : c ≠ 0)
    {ψ ψ' : O → (w : FinPlace E) → MulChar (ResField w) ℂ}
    {ha : ∀ o : O, (a o n).HasWeight ea (ψ o)} {hb : ∀ o : O, (a o n').HasWeight eb (ψ' o)} :
    IsThetaLift κ e ea a fun o : O ↦ (thetaKernel hκ c (ha o) (hb o) K).lift := by
  -- The translates of the highest coefficient span all linear forms `t`, and the claim is linear
  -- in `t`. For a translate, the lift with datum `P` is a convolution over the real points of the
  -- lift with the harmonic datum, and that lift is a multiple of the algebraic one.
  intro P t
  let l (w : NumberField.InfinitePlace E) : HCParam (1 : n → ℤˣ) :=
    fun i ↦ hcParameter κ e (Fintype.card n) w (Fintype.equivFin n i)
  let l' (w : NumberField.InfinitePlace E) : HCParam (1 : n' → ℤˣ) :=
    fun i ↦ hcParameter κ ea (Fintype.card n') w (Fintype.equivFin n' i)
  have hl : IsHCParam κ e l := isHCParam_hcParameter n κ e
  have hl' : IsHCParam κ ea l' := isHCParam_hcParameter n' κ ea
  -- By `New.IsEdge`, the lift with any Fock polynomial is a convolution over the real points of
  -- the lift with the joint harmonic.
  have h_edge : IsEdge (realPairWeil ea eb) (typeKernel l 1) (typeKernel l' 1)
      (jointHarmonic ea eb l l' 1 1) :=
    ((hl.paramsCorrespond_iff hκ).2 hl').isEdge_jointHarmonic
  obtain ⟨β, hβ⟩ := exists_lift_ofAlgForm_eq_smul hl hl' hκ hc
  have h_span : t ∈ Submodule.span ℂ
      (.range fun x ↦ gramForm (highestVector κ l) ∘ₗ conjWeylRep κ e (s := 1) x) := by
    simp [span_gramForm_highestVector_comp_eq_top hl.injective e]
  induction h_span using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, rfl⟩ := ht
    -- The translate of `P` by the compact group element `x` is a Fock polynomial, so its lift is a
    -- convolution with some `α`. The linear form asked for is the integral of `T`, where `T u` is
    -- the multiple by `α u * (β / stdLevelIndex K)` of the highest coefficient moved by `u⁻¹`.
    obtain ⟨α, hα⟩ := h_edge.exists_lift_eq_realConv
      (realPairWeil ea eb (x, 1) (Fock.polyVector _ P))
      (by simp [realPairWeil_polyVector, ← map_smul])
    let T (u : GInf E (1 : n' → ℤˣ)) : (WeylIndex n' κ → ℂ) →L[ℂ] ℂ :=
      .mk ((α u * (β / stdLevelIndex K)) •
          gramForm (highestVector κ l') ∘ₗ conjWeylRep κ ea (s := 1) u⁻¹)
        (LinearMap.continuous_of_finiteDimensional _)
    refine ⟨(strongIntegral volume T).toLinearMap, fun o Φ φ h ↦ ?_⟩
    have h_realPart : HasRealPart (pairThetaKer (stdSpace E n) (stdSpace E n') (a o n) (a o n'))
        (realPairWeil ea eb) := pairWeil_integrated _ _ (a o n) (a o n')
    -- The lift with the real datum `P` translated by `x` is the convolution `realConv α` of the
    -- lift with the harmonic datum.
    have h_mean : lift (pairThetaKer (stdSpace E n) (stdSpace E n') (a o n) (a o n'))
          (integrated _ (realPairWeil ea eb (x, 1) (Fock.polyVector _ P)) Φ) (ofAlgForm l 1 φ) =
        realConv α (lift (pairThetaKer (stdSpace E n) (stdSpace E n') (a o n) (a o n'))
          (integrated _ (jointHarmonic ea eb l l' 1 1) Φ) (ofAlgForm l 1 φ)) :=
      hα _ h_realPart (isForm_ofAlgForm hl φ)
    -- On the left, move `x` onto the form; on the right, use `hβ`.
    rw [← h_realPart, Prod.mk_one_one, lift_omega_left _ (isAutomorphic_algFormCoeff φ),
      hβ (ha o) (hb o) K] at h_mean
    have T_int (v : WeylIndex n' κ → ℂ) : Integrable fun u : GInf E (1 : n' → ℤˣ) ↦ T u v := by
      simpa [T] using DiscreteSeries.integrable_of_compactSpace
    simpa [strongIntegral_apply volume T T_int, T, realConv, algFormCoeff, ← mul_assoc, lift]
      using congrFun h_mean h
  | zero => exact ⟨0, by simp [algFormCoeff]⟩
  | add s t _ _ hs ht =>
    obtain ⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩ := hs, ht
    refine ⟨s' + t', fun o Φ φ h ↦ ?_⟩
    rw [integral_theta_mul_algFormCoeff_add, hs' o Φ φ h, ht' o Φ φ h]
    simp [algFormCoeff]
  | smul r t _ ht =>
    obtain ⟨t', ht'⟩ := ht
    -- The integral is linear in `t` and the coefficient of the lift is linear in `t'`.
    refine ⟨r • t', fun o Φ φ h ↦ ?_⟩
    simpa [algFormCoeff, mul_left_comm _ r, integral_const_mul] using
      congrArg (r * ·) (ht' o Φ φ h)

end New

end GrhPort2

-- Lib.GaloisRep.Main.ThetaLift
section GrhPort3

/-!
# Theta lift of an algebraic form to a larger definite unitary group and its Hecke polynomials

This file constructs the theta lift from the definite unitary group of rank n to that of rank n + s.
The lift is used to separate the Galois representation of a form from those of its lifts. The file
also records how the monic and the reciprocal normalisations of the Hecke polynomial are related.

## Main definitions and results

* `New.exists_theta_lift_heckePoly`: the theta lift of a nonzero form is a nonzero form whose Hecke
  polynomial at split places is the twisted old one times a string of linear factors.

Notions from other files:
* `New.AutChar.HasWeight`: `b.HasWeight c 1` says that `b u = ∏_v u_v ^ c v` whenever `u` has
  integral finite part.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known result: Theta lift to larger rank, the step that reduces even rank to odd rank. Here a
non-zero theta lift in the convergent range from definite U(n) to U(n+s), with s > n, replaces
endoscopic transfer. It keeps spherical places, and its Hecke polynomials are twisted and gain the
string of a character of U(1). Source: Blasius, Rogawski, Motives for Hilbert modular forms, Invent.
Math. 114 (1993) and Shin, Ann. of Math. 173 (2011) for the idea (endoscopic transfer to odd rank);
Harris, Soudry, Taylor, Invent. Math. 112 (1993) for theta lifts with a varying character.
-/

/-!
## The monic Hecke polynomial and the reciprocal one

The two normalisations of the Hecke polynomial at a place `w` agree: `New.heckePoly` (monic of
degree `n` if `t 0 = 1`) at `x ≠ 0` is `x ^ n` times the reciprocal one, `New.heckePolyEval`, at
`x⁻¹`.
-/

/-- At `x ≠ 0` the monic Hecke polynomial at the place `w`, with coefficients built from `t`, is
`x ^ n` times the reciprocal one, `heckePolyEval`, at `x⁻¹`, where `n = card n`:
`∑ (-1)^j q^(j choose 2) t j x^(n - j) = x^n ∑ (-x⁻¹)^j q^(j choose 2) t j`, with `q` the norm of
`w` and `j` running from `0` to `n`. -/
lemma New.eval_heckePoly {E n : Type*} [Field E] [NumberField E] [Fintype n] (w : FinPlace E)
    (t : ℕ → ℂ) {x : ℂ} (hx_ne : x ≠ 0) :
    (heckePoly w.q (Fintype.card n) t).eval x = x ^ Fintype.card n * heckePolyEval n w t x⁻¹ := by
  -- Term by term, `x ^ (n - j) = x ^ n * x⁻¹ ^ j` for `j ≤ n`.
  rw [heckePoly, heckePolyEval, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp [pow_sub₀ x hx_ne (Finset.mem_range_succ_iff.mp hj), neg_pow x⁻¹]
  ring

/-!
## Theta lift to a larger definite group and Hecke polynomials

`New.stdSpace E n` is the sum of `n` norm forms. `New.AlgForm n κ e` and `New.Space.forms` are
smooth algebraic forms of a given weight. `New.maxCompactAt n w` is the maximal compact subgroup at
`w` and `w̄`. `New.HasHeckePolyAt f w hw P` says that `f` is a spherical Hecke eigenform at the
split place `w` with Hecke polynomial `P`. For a character `b` of `U(1)`, `hb.toAlgebraic k j`
(`New.AutChar.HasWeight.toAlgebraic`) is the algebraic Hecke character
`b (x / x̄) υ ^ (-k) |x| ^ (j - k / 2)`. `New.heckeCoeff ψ ∅ w` is `ψ` at a uniformiser.
-/

namespace New

open NumberField Space SiegelWeil Fintype

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]

open Matrix Algebra Valued G Gf Polynomial AutChar Set Filter

/-- Let `x` be an integral matrix with `xᴴ * x = 0`, let `B` be a finite set of places with
`stdLevel E n ⊓ trivialOn n B ≤ H`, and let `N ≠ 0` have its principal level inside `H`. Let
`z = N⁻¹ • idem B'`, with `B'` the closure of `B` under conjugation, and let `b` be a character
of `U(1)` of weight `c`. Then an integral `g` such that `z * D i j` is integral for
`D = g⁻¹ - 1` lies in `H` and fixes, under the Weil representation, the vacuum translated by
`z • x`. -/
private lemma mem_inf_stabilizer_of_integral {m : Type} [Fintype m] [DecidableEq m]
    {H : Subgroup (Gf E n)} {b : AutChar E} {c : InfinitePlace E → ℤ} (hb : b.HasWeight c 1)
    {x : Matrix m n (𝔸f E)} (hx_int : ∀ (i : m) (j : n), x i j ∈ Ô E) (hx_iso : xᴴ * x = 0)
    {B : Finset (FinPlace E)} (hB_off : stdLevel E n ⊓ trivialOn n (B : Set (FinPlace E)) ≤ H)
    {N : ℕ} (hN : N ≠ 0) (hN_cong : (principalLevel n (N : 𝓞 E) : Set (Gf E n)) ⊆ H.carrier)
    (z : 𝔸f E) (hz : z = (N : E)⁻¹ • idem (SetLike.coe B).conjClosure)
    {g : Gf E n} {D : Matrix n n (𝔸f E)} (hD : (g.val.val)⁻¹ = D + 1) (hg : g ∈ stdLevel E n)
    (hzD : ∀ i j : n, z * D i j ∈ Ô E) :
    g ∈ H ⊓ (MulAction.stabilizer _
      (finHeisenbergOp ((stdSpace E n).hom (stdSpace E m)) (matrixToVec (z • x))
        (vacElem ((stdSpace E n).hom (stdSpace E m))) :
        𝒮 ((stdSpace E n).hom (stdSpace E m)))).comap
        ((pairWeil (stdSpace E n) (stdSpace E m) 1 b).comp
          (.prod (.inr (GInf E 1) (Gf E n)) 1)).toHomUnits := by
  constructor
  · -- The part of `g⁻¹` above `B` is congruent to `1` modulo `N`; it cancels that of `g`.
    have h_cut : componentOn n B g⁻¹ ∈ H := by
      refine hN_cong ⟨componentOn_mem_stdLevel (inv_mem hg), fun i j ↦ ⟨z * D i j, hzD i j, ?_⟩⟩
      -- `N` acts on the adeles through `E`; in that form `simp` computes the entry.
      change _ = (N : E) • (z * D i j)
      simp [hz, hN, hD, componentOn, U.cutAt, cutGL, sub_smul]
    refine (mul_mem_cancel_left h_cut).mp (hB_off ?_)
    simp_all [componentOn_mem_stdLevel, mul_mem]
  · -- `g` moves the translation by the integral `x * z • D`, with trivial phase as `xᴴ * x = 0`.
    have h_vac : finHeisenbergOp ((stdSpace E n).hom (stdSpace E m)) (matrixToVec (x * z • D))
        (vacElem _) = vacElem _ :=
      finHeisenbergOp_vacElem fun _ ↦ sum_mem (by simp [hx_int, hzD, mul_mem])
    refine (pairWeil_apply ..).trans (.trans ?_
      (congrArg (finHeisenbergOp _ (matrixToVec (z • x))) h_vac))
    -- The point `g` of the product group is `((1, g), 1, 1)`.
    have h_pt : ((MonoidHom.inr (GInf E (1 : n → ℤˣ)) (Gf E n)).prod 1) g =
        (((1, g), 1, 1) : G E (1 : n → ℤˣ) × G E (1 : m → ℤˣ)) := rfl
    -- The finite part of `onHom` acts on the translation as a Kronecker product (`G.onHom_snd`).
    rw [omega_finHeisenbergOp, ← map_smul, G.onHom_snd, kronecker_mulVec_eq_matrixToVec,
      vecToMatrix_matrixToVec,
      ← pairWeil_apply, h_pt, pairWeil_eq_smul_of_projOn_eq ⊤]
    · simp [hb.apply_det_eq_one, hg, hD, hx_iso, x.mul_add, Dᴴ.mul_assoc, add_comm,
        finHeisenbergOp_finHeisenbergOp]
    -- the three side conditions of `pairWeil_eq_smul_of_projOn_eq`
    all_goals simp [hg]

omit [WeilData E] in
/-- Let `z` be a finite adele, let `g` be integral at every place where `z` is integral (the places
off `{w | 1 < v (z w)}`), and let `D = g⁻¹ - 1`. If for an integral matrix `u` every entry
`z * D p j + ∑ k, u p k * D k j` is integral, then every entry of `D` is integral: at a place `w`,
a largest entry of a column of `D` that is not integral would force `z` to be integral at `w`. -/
private lemma mem_Ô_of_mul_add_sum_mem_Ô {z : 𝔸f E} {g : Gf E n}
    (hg : g ∈ localLevel n {w : FinPlace E | 1 < v (z w)}ᶜ) {D : Matrix n n (𝔸f E)}
    (hD_def : D = g⁻¹.val.val - 1) {u : n → n → 𝔸f E} (hu : ∀ p k : n, u p k ∈ Ô E)
    (h_int : ∀ p j : n, z * D p j + ∑ k : n, u p k * D k j ∈ Ô E) (i j : n) : D i j ∈ Ô E := by
  refine mem_Ô.mpr fun w ↦ ?_
  have h_nonempty : Nonempty n := ⟨i⟩
  obtain ⟨p, hp⟩ := Finite.exists_max fun i' : n ↦ v (D i' j w)
  refine (hp i).trans (le_of_not_gt fun h_big ↦ ?_)
  -- `O` is the set of adeles whose valuation at `w` is at most that of `D p j`.
  let O : AddSubgroup (𝔸f E) := (v.comap (evalAt w)).leAddSubgroup (v (D p j w))
  have h_sum : ∑ k : n, u p k * D k j ∈ O :=
    sum_mem fun k _ ↦ by simp [O, mul_le_of_le_one_of_le, mem_Ô.mp, hu, hp]
  have h_all : z * D p j + ∑ k : n, u p k * D k j ∈ O := (mem_Ô.mp (h_int p j) w).trans h_big.le
  have hzD_mem : z * D p j ∈ O := (O.add_mem_cancel_right h_sum).mp h_all
  -- so `z` is integral at `w`, where `g⁻¹` is then integral, and `D p j` too
  have hw : w ∈ {w : FinPlace E | 1 < v (z w)}ᶜ := by simpa [O, h_big.pos] using hzD_mem
  have h_one : (1 : Matrix n n (𝔸f E)) p j ∈ Ô E := by simp [Matrix.one_apply, ite_mem]
  have hD_le : v (D p j w) ≤ 1 := by
    rw [hD_def]
    exact v.map_sub_le ((hg w hw).isIntMatrix_inv p j) (mem_Ô.mp h_one w)
  exact h_big.not_ge hD_le

/-- Let the row `ρ p` of `x` be the unit vector at `p`, let `g` be integral at every place where
the finite adele `z` is integral, and let `D = g⁻¹ - 1`. Unless `g` is integral with every
entry `z * D i j` integral, the Weil matrix coefficient at `g` of `F`, the vacuum translated by
`z • x`, is `0`. -/
private lemma weilMatrixCoeff_finHeisenbergOp_eq_zero {m : Type} [Fintype m] [DecidableEq m]
    {b : AutChar E} {x : Matrix m n (𝔸f E)} {ρ : n ↪ m} (hρ : ∀ i : n, x (ρ i) = Pi.single i 1)
    {z : 𝔸f E} {g : Gf E n} (hg : g ∈ localLevel n {w : FinPlace E | 1 < v (z w)}ᶜ)
    {F : 𝒮 ((stdSpace E n).hom (stdSpace E m))}
    (hF_def : F = finHeisenbergOp ((stdSpace E n).hom (stdSpace E m)) (matrixToVec (z • x))
      (vacElem ((stdSpace E n).hom (stdSpace E m))))
    {D : Matrix n n (𝔸f E)} (hD_def : D = g⁻¹.val.val - 1)
    (hg_not : ¬(g ∈ stdLevel E n ∧ ∀ i j : n, z * D i j ∈ Ô E)) :
    weilMatrixCoeff b F F g = 0 := by
  -- The coefficient at `g` is an average over integral `u` of terms that vanish unless
  -- `z • x * (g⁻¹ - 1) + u * g⁻¹` is integral, and that forces `g` and `z • D` to be integral.
  subst hF_def
  have hD : (g.val.val)⁻¹ = D + 1 := by simp [hD_def]
  -- Write `ω(g) vacElem` through the projection on vacua (`omega_vacElem`) and translate both
  -- vectors by `-z • x`, so that the left one is the vacuum.
  -- The point of the product group is `((1, g), 1, 1)`, the form that `onHom_fin` takes.
  have h_pt : (((1, g), 1) : G E (1 : n → ℤˣ) × G E (1 : m → ℤˣ)) = ((1, g), 1, 1) := rfl
  rw [weilMatrixCoeff, pairWeil_apply, h_pt, onHom_fin, omega_finHeisenbergOp, omega_vacElem,
    ← dataInner_finHeisenbergOp _ (-matrixToVec (z • x))]
  simp [finHeisenbergOp_finHeisenbergOp, Prod.mk_one_one, onHom_snd, mulVec_smul]
  -- `simp` leaves a product of scalars and an inner product; it is enough that the last vanishes:
  -- the inner product of the vacuum with a translate of `ω(g) P ω(g⁻¹)` of the vacuum.
  refine .inr (.inr (.inr ?_))
  show dataInner _ (vacElem _)
      (finHeisenbergOp _ (-(z • matrixToVec x) + _) (ω _ _ (projOn _ univ (ω _ _ (vacElem _))))) = 0
  -- The inner projection is a mean over integral `u`, so it is enough that each term vanishes
  -- (`map_projOn_eq_const`). The projection that fixes the left vacuum, moved to the right, kills
  -- translates of the vacuum by vectors that are not integral.
  rw [← projOn_vacElem (S := ⊤), dataInner_projOn]
  -- The three operators applied in turn are one composite `L`, the form of `map_projOn_eq_const`.
  rw [← ContinuousLinearMap.comp_apply (finHeisenbergOp _ _),
    ← ContinuousLinearMap.comp_apply (projOn _ ⊤),
    map_projOn_eq_const _ (projOn _ ⊤ ∘L finHeisenbergOp _ _ ∘L _) (c := 0), map_zero]
  simp [rep_apply_apply, stdLattice.mem_stdLattice, onHom_snd, Prod.mk_one_one, Set.conjClosure,
    finHeisenbergOp_finHeisenbergOp, matrixToVec, projOn_finHeisenbergOp, mem_integralBox]
  show ∀ u : m × n → 𝔸f E, (∀ (a : m) (b : n), u (a, b) ∈ Ô E) →
    (∀ (a : m) (b : n),
      -(z * x a b) +
          z * (kroneckerMap (fun y₁ y₂ ↦ y₁ * y₂) 1 (g.val.val)⁻¹ᵀ *ᵥ matrixToVec x) (a, b) +
        (kroneckerMap (fun y₁ y₂ ↦ y₁ * y₂) 1 (g.val.val)⁻¹ᵀ *ᵥ u) (a, b) ∈ Ô E) → _
  intro u hu h_int
  -- The condition at row `ρ p`, where `x` has the unit vector at `p`.
  replace h_int (p j : n) : z * D p j + ∑ k : n, u (ρ p, k) * D k j ∈ Ô E := by
    simpa [hρ, hD, hu, mulVec_eq_sum, sum_prod_type, mul_add, ← add_assoc, Pi.single_apply,
      matrixToVec, Matrix.one_apply, Finset.sum_add_distrib,
        add_mem_cancel_right] using h_int (ρ p) j
  -- `D` is integral, since `g⁻¹` is integral wherever `z` is
  have hD_int (i j : n) : D i j ∈ Ô E :=
    mem_Ô_of_mul_add_sum_mem_Ô (u := fun p k ↦ u (ρ p, k)) hg hD_def (fun p k ↦ hu (ρ p) k)
      h_int i j
  have hzD (i j : n) : z * D i j ∈ Ô E := by
    simpa (disch := simp [hu, hD_int, mul_mem, sum_mem]) [add_mem_cancel_right] using h_int i j
  have hg_int : g ∈ stdLevel E n := inv_mem_iff.mp <| mem_stdLevel.mpr <| by
    simp [hD, hD_int, Matrix.one_apply, ite_mem, add_mem_cancel_right]
  exact absurd ⟨hg_int, hzD⟩ hg_not

/-- Let `H` be an open subgroup of `Gf E n`, let `b` be a character of `U(1)` of weight `c` with
trivial tame part, and let `2 * card n ≤ card m`. Then there exist a set `S` of finite places
avoiding every `w` with `maxCompactAt n w ≤ H`, a Schwartz datum `F` on
`Hom(stdSpace E n, stdSpace E m)`, a level `J ≤ H` and a number `mass` such that `F` is sharp for
`b`, `S` and `J` (`IsSharp`). Sharpness means: `⟨F, F⟩ ≠ 0`; `F` lies in the finite part and is a
vacuum off `S` (fixed by the projection `projOn` on vacua at every set of places disjoint from `S`)
and clean (true here as all signs of the standard spaces are `1`); at finite points `g` integral off
`S`, the coefficient `⟨F, ω(g) F⟩` of the Weil action `ω` (built from `b`) is `⟨F, F⟩` on
`J ⊓ stdLevel E n` and zero elsewhere, where `stdLevel E n` is the stabiliser `K₀` of `Ô ^ n`; and
`mass` is the quotient of `⟨F, F⟩` by the index `[K₀ : J ⊓ K₀]`. -/
lemma exists_isSharp_of_two_mul_card_le {m : Type} [Fintype m] [DecidableEq m]
    {H : Subgroup (Gf E n)}
    (hH : IsOpen H.carrier) {b : AutChar E} {c : InfinitePlace E → ℤ} (hb : b.HasWeight c 1)
    (h_rank : 2 * card n ≤ card m) :
    ∃ S : Set (FinPlace E),
      (∀ w : FinPlace E, maxCompactAt n w ≤ H → w ∉ S) ∧
      ∃ F : 𝒮 ((stdSpace E n).hom (stdSpace E m)), ∃ J ≤ H, ∃ mass : ℂ,
        IsSharp (S := stdSpace E n) (T := stdSpace E m) b S F J mass := by
  classical
  -- The datum is the vacuum translated by `z • x`, with `x` an integral isotropic frame and `z`
  -- the inverse of a level `N` at the bad places `B` of `H` and their conjugates, zero elsewhere.
  -- `J` is its stabiliser in `H`, and `S` the set of places where `z` is not integral.
  -- The rows `ρ i` of `x` form the identity matrix.
  obtain ⟨x, hx_int, hx_iso, ρ, hρ⟩ := exists_integral_isotropic_frame (E := E) h_rank
  -- `H` contains the integral elements that are trivial at `B`, and those congruent to `1` mod `N`.
  obtain ⟨B, hB, hB_off⟩ := exists_inf_trivialOn_le hH
  obtain ⟨N, hN, hN_cong⟩ := exists_principalLevel_subset (hH.mem_nhds H.one_mem)
  let z : 𝔸f E := (N : E)⁻¹ • idem (SetLike.coe B).conjClosure
  let S : Set (FinPlace E) := {w | 1 < v (z w)}
  let F : 𝒮 ((stdSpace E n).hom (stdSpace E m)) :=
    finHeisenbergOp _ (matrixToVec (z • x)) (vacElem _)
  let J : Subgroup (Gf E n) := H ⊓ (MulAction.stabilizer _ F).comap
    ((pairWeil (stdSpace E n) (stdSpace E m) 1 b).comp
      (.prod (.inr (GInf E 1) (Gf E n)) 1)).toHomUnits
  -- Only the fields `vacuum_off` and `weilMatrixCoeff_eq` of `IsSharp` need an argument. Where
  -- `H` contains the maximal compact subgroup, `w` is not in `B`, so `z` is `0` there.
  refine ⟨S, fun w hw ↦ by simp [hB w hw, S, z, smul_def], F, J, inf_le_left,
    dataInner _ F F / stdLevelIndex J,
    { self_ne_zero := by simp [F, dataInner_finHeisenbergOp]
      mem_finitePart := finHeisenbergOp_mem_finitePart _ vacElem_mem_finitePart
      vacuum_off := fun A _ hA ↦ ?_
      weilMatrixCoeff_eq := fun g hg ↦ ?_
      mass_eq := rfl
      -- all signs of the standard spaces are `1`, so `F` is clean
      clean := fun _ ↦ by simp [IsClean] }⟩
  · -- Off `S` the translation is integral, so `F` is the vacuum there. The closure of `A` under
    -- conjugation is `A` together with its conjugate, and both are disjoint from `S`.
    have hz : idem A.conjClosure * z ∈ Ô E := by
      refine idem_mul_mem_Ô.mpr ?_
      rintro _ (h | h) <;> simpa [← v_star_apply, S, z] using hA.le_compl_left h
    simp [F, ← mul_assoc, hz, hx_int, matrixToVec, projOn_finHeisenbergOp, mem_integralBox, mul_mem]
  -- On `J`, which fixes `F`, the coefficient is constant.
  refine .symm (ite_eq_iff'.mpr ⟨fun hg_mem ↦ ?_, fun hg_not ↦ ?_⟩)
  · obtain ⟨⟨-, hg_fix⟩, -⟩ := hg_mem
    exact congrArg _ hg_fix.symm
  -- Off `J ⊓ stdLevel E n` it vanishes, since an integral `g` with `z • D` integral lies in `J`.
  let D : Matrix n n (𝔸f E) := g⁻¹.val.val - 1
  have hD : (g.val.val)⁻¹ = D + 1 := by simp [D]
  refine .symm (weilMatrixCoeff_finHeisenbergOp_eq_zero hρ hg rfl rfl fun ⟨hg_int, hzD⟩ ↦ ?_)
  exact hg_not
    ⟨mem_inf_stabilizer_of_integral hb hx_int hx_iso hB_off hN hN_cong z rfl hD hg_int hzD, hg_int⟩

omit [WeilData E] [DecidableEq n] in
/-- Let `t` and `t'` give the Hecke polynomials at `w` of ranks `card n` and `card n + s`, the
second of degree `card n + s`. Suppose that for all `X` their reciprocal polynomials `heckePolyEval`
satisfy `R' X = R (μ * X) * qPochhammer w.q s (ν * X)` (`qPochhammer w.q s Y` is a product over
`l < s` of factors linear in `q_w ^ l * Y`), where `R` is built from `t` and `R'` from `t'`, and let
`μ * a = 1` and `θ l = q_w ^ l * ν * a` for `l < s`. Then the second Hecke polynomial, with its
roots multiplied by `a`, is the first one times `∏ l < s, (X - θ l)`. -/
private lemma scaleRoots_heckePoly_eq (w : FinPlace E) {s : ℕ} {t t' : ℕ → ℂ} {μ ν a : ℂ}
    (θ : Fin s → ℂ)
    (h_deg : (heckePoly w.q (card (Fin (card n + s))) t').natDegree = card (Fin (card n + s)))
    (h_eigval : ∀ X : ℂ, heckePolyEval (Fin (card n + s)) w t' X =
      heckePolyEval n w t (μ * X) * qPochhammer w.q s (ν * X))
    (h_scale : μ * a = 1) (h_root : ∀ l : Fin s, θ l = w.q ^ (l : ℕ) * ν * a) :
    (heckePoly w.q (card (Fin (card n + s))) t').scaleRoots a =
      heckePoly w.q (card n) t * ∏ l : Fin s, (X - C (θ l)) := by
  have ha_ne : a ≠ 0 := right_ne_zero_of_mul_eq_one h_scale
  -- Compare the two polynomials at every `x ≠ 0`: there a Hecke polynomial is `x ^ n` times
  -- `heckePolyEval` at `x⁻¹`, and `h_eigval` at `a / x` splits the left side into the two factors.
  refine eq_of_infinite_eval_eq _ _ <|
    infinite_of_finite_compl ((eventually_cofinite_ne 0).mono fun x hx ↦ ?_)
  rw [eval_mul, eval_heckePoly w t hx, ← mul_div_cancel₀ x ha_ne, scaleRoots_eval_mul,
    eval_heckePoly w t' (div_ne_zero hx ha_ne), h_deg, ← mul_assoc,
    ← mul_pow, h_eigval, eval_prod, card_fin, pow_add, ← Fin.prod_const s, mul_mul_mul_comm,
    qPochhammer, Finset.prod_range, ← Finset.prod_mul_distrib, mul_div_cancel₀ x ha_ne, inv_div,
    mul_div_assoc', h_scale, one_div]
  -- What is left is one linear factor for each `l < s`.
  exact congrArg _ (Finset.prod_congr rfl fun l _ ↦ by simp [h_root, field])

omit [WeilData E] [DecidableEq n] in
/-- Let `c ≤ e`, `card n < s`, and let `κ'` agree with `κ` below `card n`, be `e - c` at `card n`
and `0` above. Then in rank `card n` the weight `(κ, e)` is also `(κ', c + κ' (card n))`, so a
parameter `l` of `(κ, e)` in rank `card n` and a parameter `l'` of `(κ', 0)` in rank `card n + s`
correspond. -/
private lemma paramsCorrespond_of_isHCParam {κ κ' : InfinitePlace E → ℕ → ℕ}
    {e c : InfinitePlace E → ℤ} {s : ℕ} (hc : c ≤ e)
    (hκ : κ' = fun (v : InfinitePlace E) (h : ℕ) ↦
      if h < card n then κ v h else if h = card n then (e v - c v).toNat else 0)
    (hs : card n < s) {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → Fin (card n + s) → ℤ}
    (hl : IsHCParam (n := n) κ e l) (hl' : IsHCParam (n := Fin (card n + s)) κ' 0 l') :
    ParamsCorrespond 0 c l l' 1 1 := by
  -- `hcParameter` reads `κ'` only at heights below `card n`, where it is `κ`, and
  -- `c + κ' (card n) = c + (e - c) = e`; so `l` is also a parameter of `(κ', c + κ' (card n))`.
  have h_hcParameter_eq (w : InfinitePlace E) (p : ℕ) :
      hcParameter κ' (fun τ ↦ c τ + (κ' τ (card n) : ℤ)) (card n) w p =
        hcParameter κ e (card n) w p := by
    have h_sum : (Finset.Ioo p (card n)).sum (κ' w) = (Finset.Ioo p (card n)).sum (κ w) :=
      Finset.sum_congr rfl fun h hh ↦ by grind
    have h_top : c w + (κ' w (card n) : ℤ) = e w := by grind [Pi.le_def]
    simp only [hcParameter, diagramWeight_apply, h_sum, h_top]
  have hl_weight : IsHCParam (n := n) κ' (fun τ ↦ c τ + (κ' τ (card n) : ℤ)) l := by
    simpa only [IsHCParam, h_hcParameter_eq] using hl
  have h_lift_weight : IsLiftWeight n (Fin (card n + s)) κ' c (fun τ ↦ c τ + (κ' τ (card n) : ℤ)) :=
    ⟨by grind [card_fin], by simp [hs.pos], rfl⟩
  exact (hl_weight.paramsCorrespond_iff h_lift_weight).mpr hl'

omit [DecidableEq n] in
/-- The scalars of the theta lift at the place `w` cancel: `q_w ^ s * frobValue 1 n w`, divided by
`b.frobValue (Fin (card n + s)) w` (scalars at `w` built from powers of `√q_w` and values at a
uniformiser) and multiplied by the value at `w` of the algebraic Hecke character
`hb.toAlgebraic s s`, is `1`. Here `b` is a character of `U(1)` of weight `c`. -/
private lemma frobValue_div_mul_heckeCoeff_eq_one {b : AutChar E} {c : InfinitePlace E → ℤ}
    (hb : b.HasWeight c 1) (s : ℕ) (w : FinPlace E) :
    w.q ^ s * frobValue 1 n w / b.frobValue (Fin (card n + s)) w *
      heckeCoeff (hb.toAlgebraic s s).val.fst ∅ w = 1 := by
  simp [HasWeight.toAlgebraic, frobValue, w.coe_q_eq_sq_sqrt, HeckeChar.atUniformizer, heckeCoeff,
    AutChar.spaceChar, zpow_sub₀, zpow_mul (_ : ℂ), field]
  -- What is left is a rearrangement of powers of `√q_w` and of `υ` at a uniformiser.
  have ha : (↑√↑w.q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.mpr w.q_pos)).ne'
  set υw : ℂ := ↑((HeckeChar.finPart SplittingChar.υ) ((locIdele w) (uniformizer w)))
  have hX : ((↑√↑w.q : ℂ) ^ 2) ^ s * ↑√↑w.q ^ card n *
      ↑√↑w.q ^ ((↑s - 2 * ↑s : ℤ)) = ↑√↑w.q ^ (card n + s) := by
    simp only [← zpow_natCast]
    rw [← _root_.zpow_mul, ← zpow_add₀ ha, ← zpow_add₀ ha]
    congr 1
    push_cast
    omega
  rw [div_eq_iff (pow_ne_zero _ ha), pow_add υw (card n) s, ← hX]
  ring

omit [DecidableEq n] in
/-- For `l < s`, the value at `w` of the algebraic Hecke character `hb.toAlgebraic (card n + s)
(s - l)` is `q_w ^ l * frobValue 1 n w` times that of `hb.toAlgebraic s s`. Here `b` is a character
of `U(1)` of weight `c`. -/
private lemma heckeCoeff_toAlgebraic_eq {b : AutChar E} {c : InfinitePlace E → ℤ}
    (hb : b.HasWeight c 1) {s : ℕ} (w : FinPlace E) (l : Fin s) :
    heckeCoeff (hb.toAlgebraic (card n + s) (s - l)).val.fst ∅ w =
      w.q ^ (l : ℕ) * frobValue 1 n w * heckeCoeff (hb.toAlgebraic s s).val.fst ∅ w := by
  simp [HasWeight.toAlgebraic, frobValue, w.coe_q_eq_sq_sqrt, HeckeChar.atUniformizer, heckeCoeff,
    AutChar.spaceChar, zpow_add₀, zpow_sub₀, zpow_mul (_ : ℂ), field]
  have ha : (↑√↑w.q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.mpr w.q_pos)).ne'
  simp only [← zpow_natCast]
  rw [← _root_.zpow_mul, ← zpow_add₀ ha, ← zpow_add₀ ha]
  congr 1
  push_cast
  omega

/-- Rallis' inner product formula makes the theta lift injective on forms of level `J`. Let `b` be
a character of `U(1)` of weight `c`, `v` an edge from type `l` to type `l'` (`IsEdge`), `Ψ` sharp
for `b` and a level `J` (`IsSharp`), and `2 * card n < card n + s`. If the algebraic form of `y`
is not zero and is fixed by `J`, then the algebraic form of the lift of `y` by `v ⊗ Ψ` is not
zero. -/
private lemma toAlgForm_formLift_ne_zero {κ κ' : InfinitePlace E → ℕ → ℕ}
    {e c : InfinitePlace E → ℤ} {s : ℕ} {b : AutChar E} (hb : b.HasWeight c 1)
    {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → Fin (card n + s) → ℤ}
    (hl : IsHCParam (n := n) κ e l) (hl' : IsHCParam (n := Fin (card n + s)) κ' 0 l')
    {v : Fock.fockSpace (realSigns E (homSigns 1 1))}
    (h_edge : IsEdge (realPairWeil 0 c) (typeKernel l 1) (typeKernel l' 1) v)
    (h_rank : 2 * card n < card (Fin (card n + s)))
    {S : Set (FinPlace E)} {Ψ : 𝒮 ((stdSpace E n).hom (stdSpace E (Fin (card n + s))))}
    {J : Subgroup (Gf E n)} {mass : ℂ} (h_sharp : IsSharp b S Ψ J mass)
    {y : (stdSpace E n).Form (typeKernel l 1)}
    (hJ : J ≤ rightStabilizer (toAlgForm (stdSpace E n) hl y).val)
    (hy_ne : (toAlgForm (stdSpace E n) hl y).val ≠ 0) :
    (toAlgForm (stdSpace E (Fin (card n + s))) hl'
      (formLift (pairThetaKer (stdSpace E n) (stdSpace E (Fin (card n + s))) 1 b)
        (typeKernel l 1) (typeKernel l' 1) (integrated _ v Ψ) y)).val ≠ 0 := by
  intro h_zero
  have hy_level : HasLevel y J := fun k hk ↦ by
    simp [← ofAlgForm_toAlgForm hl, algFormCoeff, hJ hk _]
  obtain ⟨A, -, h_rallis⟩ := rallis_inner_product_cosetTerm h_edge h_rank
  have hy : y = 0 := (h_rallis 1 b h_sharp y hy_level).1
    ((toAlgForm _ hl').map_eq_zero_iff.mp (Submodule.coe_eq_zero.mp h_zero))
  simp [hy] at hy_ne

omit [DecidableEq n] in
/-- Let `F ≠ 0` be a form of rank `card n + s` that is spherical at the split place `w`
(`star w ≠ w`), and on which the Hecke polynomial operator at `X` acts by `qPochhammer w.q s
(frobValue 1 n w * X) * heckePolyEval n w t (r * X)`, with `qPochhammer w.q s Y` a product over
`l < s` of factors linear in `q_w ^ l * Y`, where `r = q_w ^ s * frobValue 1 n w / b.frobValue (Fin
(card n + s)) w` and `b` is a character of `U(1)` of weight `c`. Then `F` has a Hecke polynomial `Q`
at `w` (`HasHeckePolyAt`), and `Q` with its roots multiplied by the value at `w` of
`hb.toAlgebraic s s` is `heckePoly w.q (card n) t` times `∏ l < s, (X - θ l)`, where `θ l` is the
value at `w` of `hb.toAlgebraic (card n + s) (s - l)`. -/
private lemma exists_hasHeckePolyAt_scaleRoots_eq {κ' : InfinitePlace E → ℕ → ℕ} {s : ℕ}
    {b : AutChar E} {c : InfinitePlace E → ℤ} (hb : b.HasWeight c 1) {w : FinPlace E}
    (hw : star w ≠ w) {t : ℕ → ℂ}
    {F : Gf E (Fin (card n + s)) → WeylIndex (Fin (card n + s)) κ' → ℂ} (hF_ne : F ≠ 0)
    (hF_sph : HasHeckePolynomial
      (rightRegular ℂ (Gf E (Fin (card n + s))) (WeylIndex (Fin (card n + s)) κ' → ℂ)) hw
      (fun X : ℂ ↦ qPochhammer w.q s (frobValue 1 n w * X) *
        heckePolyEval n w t (w.q ^ s * frobValue 1 n w / b.frobValue (Fin (card n + s)) w * X))
      F) :
    ∃ Q : ℂ[X],
      HasHeckePolyAt F w hw Q ∧
      Q.scaleRoots (heckeCoeff (hb.toAlgebraic s s).val.fst ∅ w) =
        heckePoly w.q (card n) t *
          ∏ l : Fin s, (X - C (heckeCoeff (hb.toAlgebraic (card n + s) (s - l)).val.fst ∅ w)) := by
  -- The operators `T_i` act on `F` by scalars `t' i`; these give its Hecke polynomial `Q`.
  obtain ⟨t', ht'⟩ : ∃ t' : ℕ → ℂ, ∀ i,
      heckeSplit (rightRegular ℂ (Gf E (Fin (card n + s))) (WeylIndex (Fin (card n + s)) κ' → ℂ))
        hw i F = t' i • F :=
    (exists_heckeSplit_eq_smul _).imp fun _ h_all ↦ h_all F hF_sph
  obtain ⟨hF_spherical, hF_eigval⟩ := hF_sph
  have hF_eig : HasHeckePolyAt F w hw (heckePoly w.q (card (Fin (card n + s))) t') :=
    ⟨hF_spherical, t', rfl, ht'⟩
  -- Two expressions for the eigenvalue of the Hecke polynomial on `F ≠ 0`.
  have h_eigval (X : ℂ) : heckePolyEval (Fin (card n + s)) w t' X =
      heckePolyEval n w t (w.q ^ s * frobValue 1 n w / b.frobValue (Fin (card n + s)) w * X) *
        qPochhammer w.q s (frobValue 1 n w * X) := by
    obtain ⟨-, hF_eigval'⟩ := hasHeckePolynomial_of_heckeSplit hF_spherical ht'
    rw [mul_comm, ← smul_left_inj hF_ne, ← hF_eigval X]
    exact (hF_eigval' X).symm
  refine ⟨_, hF_eig, ?_⟩
  -- The constants of `hasHeckePolynomial_formLift` are values of the algebraic characters.
  exact scaleRoots_heckePoly_eq w
    (fun l ↦ heckeCoeff (hb.toAlgebraic (card n + s) (s - l)).val.fst ∅ w)
    (hF_eig.isMonicOfDegree hF_ne).natDegree_eq h_eigval
    (frobValue_div_mul_heckeCoeff_eq_one hb s w) (heckeCoeff_toAlgebraic_eq hb w)

/-- Theta lift by `s > n` steps. Let `f ≠ 0` be a form of rank `n ≥ 1` and weight `(κ, e)`, and let
`b` be a character of `U(1)` of weight `c ≤ e` with trivial tame part (`b u = ∏ u_v^{c v}` for `u`
with integral finite part). Let `κ' v h` be `κ v h` for `h < n`, `e v - c v` for `h = n` and `0` for
`h > n`. There is a form `F` of rank `n + s` and weight `(κ', 0)` such that (a) `F ≠ 0`; (b) `F` is
fixed by `K_w` wherever `f` is; (c) at such a split `w`, if `f` has Hecke polynomial `P`, then `F`
has a Hecke polynomial `Q`, and `Q` with its roots multiplied by the value of `hb.toAlgebraic s s`
at `w` equals `P * ∏ l < s, (X - θ l)`, where `θ l` is the value of `hb.toAlgebraic (n + s) (s - l)`
at `w`. Here `hb.toAlgebraic` gives the algebraic Hecke characters `b(x/x̄) υ(x)^{−k} |x|^{j−k/2}`,
evaluated at a uniformiser at `w` (`heckeCoeff`). -/
lemma exists_theta_lift_heckePoly [Nonempty n] {κ κ' : InfinitePlace E → ℕ → ℕ}
    {e : InfinitePlace E → ℤ} {s : ℕ} {c : InfinitePlace E → ℤ} {b : AutChar E}
    (hb : b.HasWeight c 1) (hc : c ≤ e)
    (hκ : κ' = fun (v : InfinitePlace E) (h : ℕ) ↦
      if h < card n then κ v h else if h = card n then (e v - c v).toNat else 0)
    (f : AlgForm n κ e) (hf_ne : f.val ≠ 0) (hs : card n < s) :
    ∃ F ∈ (stdSpace E (Fin (card n + s))).forms (κ', 0),
      F ≠ 0 ∧
      ∀ {w : FinPlace E},
        f.val ∈ sphericalAt (rightRegular ℂ (Gf E n) (WeylIndex n κ → ℂ)) w →
        F ∈ sphericalAt
          (rightRegular ℂ (Gf E (Fin (card n + s))) (WeylIndex (Fin (card n + s)) κ' → ℂ)) w ∧
        ∀ {hw : star w ≠ w} {P : ℂ[X]},
          HasHeckePolyAt f.val w hw P →
          ∃ Q : ℂ[X],
            HasHeckePolyAt F w hw Q ∧
            Q.scaleRoots (heckeCoeff (hb.toAlgebraic s s).val.fst ∅ w) =
              P * ∏ l : Fin s,
                (X - C (heckeCoeff (hb.toAlgebraic (card n + s) (s - l)).val.fst ∅ w)) := by
  -- `F` is the theta lift of `f` by the datum made of joint harmonics at infinity and a sharp
  -- finite datum. Rallis' formula shows `F ≠ 0`, and `hasHeckePolynomial_formLift` transfers the
  -- Hecke eigenvalues.
  obtain ⟨l, hl⟩ : ∃ l, IsHCParam (n := n) κ e l := ⟨_, isHCParam_hcParameter n κ e⟩
  obtain ⟨l', hl'⟩ : ∃ l', IsHCParam (n := Fin (card n + s)) κ' 0 l' :=
    ⟨_, isHCParam_hcParameter (Fin (card n + s)) κ' 0⟩
  have h_rank : 2 * card n < card (Fin (card n + s)) := by grind [card_fin]
  -- In rank `n` the weight `(κ, e)` is also `(κ', c + κ' (card n))`: the columns below `card n`
  -- agree, and `c + (e - c) = e`. So `l` and `l'` correspond (`paramsCorrespond_of_isHCParam`),
  -- which gives the datum at infinity: a Fock vector `v`, an edge from type `l` to type `l'`.
  obtain ⟨v, h_edge⟩ : ∃ v, IsEdge (realPairWeil 0 c) (typeKernel l 1) (typeKernel l' 1) v :=
    ⟨_, (paramsCorrespond_of_isHCParam hc hκ hs hl hl').isEdge_jointHarmonic⟩
  -- The finite datum `Ψ`: sharp for a level `J` that fixes `f` (a smooth form has an open
  -- stabiliser), with bad set `S` avoiding the places where `f` is spherical.
  obtain ⟨S, hS, Ψ, J, hJ, mass, h_sharp⟩ :=
    exists_isSharp_of_two_mul_card_le (H := rightStabilizer f.val)
      (Submodule.mem_inf.mp f.property).left hb h_rank.le
  -- `v ⊗ Ψ` is an arrow: it lifts forms of type `l` to forms of type `l'`.
  have h_arr : IsArrow (pairThetaKer (stdSpace E n) (stdSpace E (Fin (card n + s))) 1 b)
      (typeKernel l 1) (typeKernel l' 1) (integrated _ v Ψ) :=
    (h_edge.isArrow 1 b h_sharp.mem_finitePart).left
  -- Write `f` as the algebraic form attached to an adelic form `y`, and lift `y`.
  obtain ⟨y, rfl⟩ := (toAlgForm (stdSpace E n) hl).surjective f
  let y' : (stdSpace E (Fin (card n + s))).Form (typeKernel l' 1) :=
    formLift (pairThetaKer (stdSpace E n) (stdSpace E (Fin (card n + s))) 1 b) (typeKernel l 1)
      (typeKernel l' 1) (integrated _ v Ψ) y
  let F : Gf E (Fin (card n + s)) → WeylIndex (Fin (card n + s)) κ' → ℂ := (toAlgForm _ hl' y').val
  -- By Rallis' formula the lift is injective on forms of level `J`, as `2 * n < n + s`.
  have hF : F ≠ 0 := toAlgForm_formLift_ne_zero hb hl hl' h_edge h_rank h_sharp hJ hf_ne
  refine ⟨F, (toAlgForm _ hl' y').property, hF, fun {w} h_sph ↦ ?_⟩
  -- Where `f` is spherical, the datum is the vacuum.
  have h_le : maxCompactAt n w ≤ rightStabilizer ((stdSpace E n).toAlgForm hl y).val := by
    simpa [funext_iff, LE.le] using h_sph
  have h_vac : projOn _ {w} (integrated _ v Ψ) = integrated _ v Ψ :=
    h_sharp.vacuum_off {w} v (Set.disjoint_singleton_right.mpr (hS w h_le))
  refine ⟨fun k ↦ ?_, ?_⟩
  · -- `k` acts on the lift through the datum, and it fixes the vacuum at `w`.
    have h_transl :
        rightRegular ℂ (Gf E (Fin (card n + s))) (WeylIndex (Fin (card n + s)) κ' → ℂ)
            (k : Gf E (Fin (card n + s))) F =
          (toAlgForm _ hl' ((stdSpace E (Fin (card n + s))).formRep (typeKernel l' 1) k y')).val :=
      congrArg Subtype.val (toAlgForm_formRep hl' k y').symm
    rw [h_transl, h_arr.formRep_formLift 1, pairWeil_eq_smul_of_projOn_eq _ h_vac]
    · simp [F, y', Prod.mk_one_one]
    -- the two side conditions of `pairWeil_eq_smul_of_projOn_eq`
    all_goals simp
  rintro hw P ⟨-, t, rfl, ht⟩
  -- The eigenvalue of the Hecke polynomial on `y` comes from the `t j`; on the lift it is
  -- rescaled and multiplied by `qPochhammer`, the factor of the `s` new steps.
  have hy_sph :
      HasHeckePolynomial ((stdSpace E n).formRep (typeKernel l 1)) hw (heckePolyEval n w t) y :=
    (hasHeckePolynomial_toAlgForm_iff _ hl).mp (hasHeckePolynomial_of_heckeSplit h_sph ht)
  have hF_sph : HasHeckePolynomial
      (rightRegular ℂ (Gf E (Fin (card n + s))) (WeylIndex (Fin (card n + s)) κ' → ℂ)) hw
      (fun X ↦ qPochhammer w.q s (frobValue 1 n w * X) *
        heckePolyEval n w t (w.q ^ s * frobValue 1 n w / b.frobValue (Fin (card n + s)) w * X))
      F :=
    (hasHeckePolynomial_toAlgForm_iff _ hl').mpr <| hasHeckePolynomial_formLift (card_fin _)
      (by simp [CharUnramifiedAt]) (hb.charUnramifiedAt rfl rfl) hw h_vac h_arr hy_sph
  exact exists_hasHeckePolyAt_scaleRoots_eq hb hw hF hF_sph

end New

end GrhPort3

-- Lib.GaloisRep.Main.AllRanks
section GrhPort4

/-!
# Isotypic spaces of eigenforms and attached Galois representations in every positive rank

This file treats algebraic modular forms on a definite unitary group and their attached Galois
representations. The statement `New.GaloisRep.SphericalCompat` asserts the existence of an attached
Galois representation and local–global compatibility at a place where the form is spherical.

## Overview of this theory

Let `ℓ` be a prime and `ι : ℂ ≃ ℚ̄_ℓ` a fixed isomorphism. Let `E` be a CM field with `New.WeilData`
(auxiliary adelic data). Let `f` be an eigenform of weight `κ`, with Hecke polynomials `P w` at
finite places `w`, on the unitary group of the standard definite hermitian space of rank `n ≥ 1`. A
continuous `r : Gal(Ω/E) → GL_n(ℚ̄_ℓ)` with non-degenerate trace form is `New.GaloisRep.Attached` to
`P` if, for each `ε > 0`, `det (X - r s)` is coefficientwise within `ε` of `ι(P w)` for most
Frobenii `s` at places `w` (`New.mostFrobenii`).

* `New.GaloisRep.sphericalCompat_std`: such an `r` exists. If `f` has maximal level at `w`, every
  such `r` is unramified or crystalline above `w`, with the Hodge–Tate jumps of `κ`; for split `w`
  the Hecke polynomial kills geometric Frobenius. `New.GaloisRep.Attached.trace_eq`: `P` determines
  `tr r`.
* `New.GaloisRep.Attached.local_global_of_eigencharacter`: let `w` be split (`w̄ ≠ w`) and `A` a
  place above it. Let `f` be a pro-`p` Iwahori eigenvector (`p` below `w`) with character
  `ξ = (ξᵢ)`, where `‖ξᵢ(ϖ)‖` is non-increasing for the uniformiser `ϖ`. Then `r` is of finite type
  at `A` (`New.GaloisRep.IsFiniteTypeAt`) and has the jumps of `κ`. Also `∏ (X - ι ξᵢ(x))` kills, in
  the sense of `New.GaloisRep.PolyKillsAt`, each `s` in the decomposition group with `s⁻¹` the
  `q^k`-th power on the residue field (`q` the residue cardinality, `k ≥ 0`). Here `x ∈ E_wˣ` has
  order `k` and local Artin symbol the class of `s`.
* `New.GaloisRep.Attached.isLabelledAt`: the first two conclusions also hold if `f` has a
  `New.HasProductLabel` at `w`. Then a polynomial built from the values of the label's tame
  characters kills each element of inertia, in the same sense.

These replace base change to `GL_n` (Labesse), Galois representations with local–global
compatibility (Shin, Chenevier–Harris, Barnet-Lamb–Gee–Geraghty–Taylor) and the local Langlands
correspondence. Local polynomials kill but need not be characteristic. No Weil–Deligne
representation is built.

Plan. `Lib.Shimura`: models of signature `(1, n - 1)`, the congruence relation and, for odd `n`,
eigenvalues of forms with a cuspidal type in cohomology. `Lib.Cohomology`: base change, fixed point
formula. `Lib.PadicComparison`: cohomology above `ℓ` is crystalline; Hodge classes give jumps.
`Main.SeedRepresentation` cuts it to rank `n` by `KillingPolynomials`. `Main.OddRank`: all forms by
`ℓ`-adic limits (`WeightCongruence`, `Pseudocharacter`, `Lib.PadicHodge.Limit`), then fields with
Weil data by `Main.QuadraticStep` and `BaseChange`. `Main.ThetaLift`, `Main.AllRanks`: two lifts to
rank `2n + 1`, then cancel characters. `LocalGlobal`: tame base change down to the spherical case.

## Main definitions and results

* `New.GaloisRep.sphericalCompat_std`: `New.GaloisRep.SphericalCompat` holds in every positive rank
  n. The proof lifts the eigenform to the odd rank 2n + 1 along two different characters and cancels
  the n + 1 extra characters from each of the two representations.
* `New.Patching.eigenformsAt`: forms spherical at `w` with given eigenvalues (no condition if `w` is
  not split).
* `New.Patching.Isotypic`: the isotypic spaces, each the `liminf` of the `New.Patching.eigenformsAt`
  over the places. They are kept by operators supported at one place
  (`New.Patching.Isotypic.map_mem`).
* `New.Patching.Isotypic.iSupIndep_val`: the isotypic spaces are independent.
* `New.Patching.Isotypic.galRep`, `New.Patching.Isotypic.attached_galRep`: a chosen Galois
  representation of an isotypic space, attached to its Hecke polynomials when the space is nonzero
  (`New.Patching.Isotypic.exists_attached`, `New.Patching.Isotypic.attached_galRep_of_exists`).

Notions from other files:
* `New.WeilData`: Weil data on a stably unramified E: ȷ in E with ȷ = −ȷ̄, Im τȷ > 0 for every τ in
  the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed integers Ô are
  self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at uniformisers of
  the places w with w = w̄.
* `New.AutChar.HasWeight μ e ψ`: the character μ of U(1)(𝔸) has weight e and tame part ψ, that is
  μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) when u has integral finite part. From it,
  `HasWeight.toAlgebraic k j` is the algebraic Hecke character μ(x/x̄) υ(x)^{−k} |x|^{j−k/2}, and
  `New.heckeCoeff χ ∅ w` is the value of a Hecke character χ at the chosen uniformiser of w.
* `New.IsTraceNondeg r`: the trace form on the span of the image of r is non-degenerate.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank`, `Lib.ClassField.Global.CMSplittingCharacters` and
`Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms` for sources.
-/

noncomputable section

/-!
## Attached Galois representations in every positive rank

The local clauses are `New.GaloisRep.IsGoodAt` (unramified or crystalline),
`New.GaloisRep.HasJumpsAt` (Hodge–Tate jumps) and `New.GaloisRep.PolyKillsAt` (a polynomial kills a
Weil element: `P(r s) = 0` if ℓ is a unit at `A`, else `P` kills the Weil pairs of `s` along each
local datum at `A`). `New.mostFrobenii` is the filter of most Frobenii of degree one; a
`FrobeniusDatum` `y` gives a place `y.place` and a Frobenius element `y.frob` at it, and
`mostFrobeniiAt E g` also lets `y.frob` tend to `g`.
-/

section SphericalAllRanks

open New NumberField Matrix Polynomial Filter Fintype Finset AlgHeckeChar AutChar Metric
  Units
open scoped Classical

/-- The character of the finite ideles of an algebraic Hecke character `ω = (θ, n)`: its first
component `θ`. -/
abbrev New.AlgHeckeChar.heckeChar {E : Type} [Field E] [NumberField E] (ω : AlgHeckeChar E) :
    (𝔸f E)ˣ →* ℂˣ :=
  ω.val.1

/-- Let `E` be a CM field with Weil data, including a splitting character `υ`, and let `e` assign an
integer to each infinite place. Then there are two characters `μ 0`, `μ 1` of `U(1)(𝔸)` (norm-one
adeles, trivial on `E`) with trivial tame part and weights `c 0`, `c 1` such that: (a) `c i ≤ e` at
every infinite place; and (b) for all integers `k`, `j`, `j'` and every split finite place `w`, the
algebraic Hecke characters `toAlgebraic k j` from `μ 0` and `toAlgebraic k j'` from `μ 1` take
different values at the uniformiser of `w`. Here `toAlgebraic k j` from `μ` is
`x ↦ μ(x/x̄) υ(x)^{−k} |x|^{j−k/2}`. -/
lemma New.AutChar.exists_pair_heckeCoeff_ne {E : Type} [Field E] [CMType E] [WeilData E]
    (e : InfinitePlace E → ℤ) :
    ∃ (μ : Fin 2 → AutChar E) (c : Fin 2 → InfinitePlace E → ℤ)
        (h : ∀ i : Fin 2, (μ i).HasWeight (c i) 1),
      -- (a)
      (∀ {i : Fin 2} (v : InfinitePlace E), c i v ≤ e v) ∧
      -- (b)
      ∀ {w : FinPlace E} {k j j' : ℤ}, w.IsSplit →
        heckeCoeff ((h 0).toAlgebraic k j).heckeChar ∅ w ≠
          heckeCoeff ((h 1).toAlgebraic k j').heckeChar ∅ w := by
  -- The weights are multiples of the number of roots of unity, so that the characters exist; they
  -- differ by this number at one infinite place.
  let c (i : Fin 2) (v : InfinitePlace E) : ℤ :=
    -torsionOrder E * ((-e v).toNat + (if v = Classical.ofNonempty then i.val else 0))
  -- An integral `u` with `u ū = 1` is a root of unity, so `u ^ torsionOrder E = 1`.
  have h_exists (i : Fin 2) : ∃ μ : AutChar E, μ.HasWeight (c i) fun _ : FinPlace E ↦ 1 := by
    refine exists_hasWeight_of_prod_eq_one (S := ∅) (fun _ _ ↦ rfl) fun u hu ↦ ?_
    have hu_root : (u : E) ^ torsionOrder E = 1 := by simp_all [pow_torsionOrder_eq_one]
    simp [c, _root_.zpow_mul, ← map_pow, hu_root]
  choose μ hμ using h_exists
  refine ⟨μ, c, hμ, fun {i} v ↦ ?_, fun {w k j j'} hw h_val ↦ ?_⟩
  · simp only [c]
    nlinarith [(-e v).self_le_toNat, torsionOrder_pos E]
  -- Comparing arguments in `h_val`, the quotient `μ 0 / μ 1` is trivial at `u = ϖ / star ϖ`.
  let u : unitary (𝔸 E) := divStar (locFullIdele w (uniformizer w))
  -- The value of the base change of `μ i` at `ϖ` is the value of `μ i` at `u`.
  have h_base (i : Fin 2) :
      (AutChar.baseChange (μ i)).val (finIdeleIncl (locIdele w (uniformizer w))) = (μ i).val u :=
    rfl
  have h_val_u : ((μ 0).val u : ℂ) = (μ 1).val u := by
    have ha : (↑√↑w.q : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.mpr w.q_pos)).ne'
    simpa [h_base, heckeCoeff, HasWeight.toAlgebraic, HeckeChar.finPart, abs_of_nonneg,
      Real.sqrt_eq_zero', Circle.norm_coe, zpow_ne_zero, ha] using
      congrArg (fun a : ℂ ↦ a / ‖a‖) h_val
  have h_triv : (μ 0 * (μ 1)⁻¹).val u = 1 := mul_inv_eq_one.mpr (Circle.ext h_val_u)
  -- There are `n > 0` and `γ` with `u ^ n * γ` a unit at all finite places; the `n`-th power of the
  -- value at `u` is `∏ v, Φ v γ ^ (c 0 v - c 1 v)`, which is `Φ ofNonempty γ ^ torsionOrder E`.
  -- The archimedean part of `u` is `1 * star 1`.
  have hu_arch : u.val.1 = 1 := Unitary.coe_mul_star_self 1
  obtain ⟨n, hn_pos, γ, h_unit, h_pow⟩ : ∃ n > 0, ∃ γ : unitary E,
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 E), Valued.v ((u.val.2 ^ n * ↑γ) v) = 1) ∧
      (μ 0 * (μ 1)⁻¹).val u ^ n = ∏ v : InfinitePlace E, Φ v (γ : E) ^ (c 0 + -c 1) v :=
    ((hμ 0).mul (hμ 1).inv).exists_pow_eq_prod u hu_arch
  have hγ : (γ : E) ^ torsionOrder E = 1 := by
    rw [h_triv] at h_pow
    exact (Φ Classical.ofNonempty).injective (by simpa [c, mul_add] using h_pow.symm)
  -- So `γ` is a unit at `w`, whereas `u` has the valuation of a uniformiser there, `w` being split.
  have hγ_val : w.valuation E (γ : E) = 1 := by
    simpa [NeZero.ne] using congrArg (w.valuation E) hγ
  simpa [u, coe_divStar, locFullIdele, hw, ← map_inv, hγ_val, hn_pos.ne'] using h_unit w

/-- Let `r` be continuous with non-degenerate trace form, and let its trace be that of `ρ` minus the
traces of the one-dimensional representations `χ l`. Let `ρ` and every `χ l` be continuous and
unramified or crystalline at `A`, with jumps `J + ∑ l, j l` for `ρ` and `j l` for `χ l`. Then `r` is
unramified or crystalline at `A` and has the jumps `J`. Moreover, every polynomial `P` that kills
`s` at `A` for `ρ` and for every `χ l` kills it for `r` (`PolyKillsAt`: `P(r s) = 0` if ℓ is a unit
at `A`, and otherwise `P` kills the Weil pairs of `s` along each local datum at `A`). -/
lemma New.GaloisRep.isGoodAt_hasJumpsAt_of_trace_eq_sub {ℓ : ℕ} {E n m T : Type} [ThePrime ℓ]
    [PadicIso ℓ]
    [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype T] {r : GalRep ℓ E n} {ρ : GalRep ℓ E m} {χ : T → GalRep ℓ E (Fin 1)}
    {A : ClosurePlace} {J : (E →+* ℂ) → Multiset ℤ} {j : T → (E →+* ℂ) → Multiset ℤ}
    (hr : Continuous r) (hr_nondeg : IsTraceNondeg r)
    (htr : ∀ g : Gal(Ω/E), (r g).val.trace = (ρ g).val.trace - ∑ l : T, (χ l g).val.trace)
    (hρ_cont : Continuous ρ) (hρ_good : IsGoodAt ρ A) (hρ_jumps : HasJumpsAt ρ A (J + ∑ l : T, j l))
    (hχ_cont : ∀ l : T, Continuous (χ l)) (hχ_good : ∀ l : T, IsGoodAt (χ l) A)
    (hχ_jumps : ∀ l : T, HasJumpsAt (χ l) A (j l)) :
    IsGoodAt r A ∧ HasJumpsAt r A J ∧
    ∀ (s : Gal(Ω/E)) (P : (PadicAlgCl ℓ)[X]), PolyKillsAt ρ A s P →
      (∀ l : T, PolyKillsAt (χ l) A s P) → PolyKillsAt r A s P := by
  -- `r` is the trace limit (`IsTraceLimit`) of the constant family `σ` of `ρ` and the `χ l`, with
  -- coefficients `a` equal to `1` and `-1`. The index type is `Option T`, with `none` for `ρ`; the
  -- filter `pure ()` makes the limits equalities.
  let a : Option T → PadicAlgCl ℓ := Option.elim' 1 (-1)
  let σ : Option T → Period.PadicRep Gal(Ω/E) ℓ := Option.elim' ⟨ρ⟩ fun l ↦ ⟨χ l⟩
  have hσ_jumps : ∀ i : Option T, HasJumpsAt (σ i).rep A (Option.elim' (J + ∑ l : T, j l) j i) :=
    Option.forall.mpr ⟨hρ_jumps, hχ_jumps⟩
  have h_limit : IsTraceLimit r A (pure ()) (fun _ ↦ a) fun _ ↦ σ :=
    { continuous_limit := hr
      isTraceNondeg := hr_nondeg
      continuous_approx := fun _ ↦ Option.forall.mpr ⟨hρ_cont, hχ_cont⟩
      isGoodAt_approx := fun _ ↦ Option.forall.mpr ⟨hρ_good, hχ_good⟩
      finite_or_hasJumpsAt := .inl inferInstance
      tendstoUniformly_trace := by simp +instances [tendstoUniformly_iff, htr, a, σ] }
  refine ⟨h_limit.isGoodAt, h_limit.jumpsRelAt (fun _ ↦ hσ_jumps) ?_, fun s P hρ_kill hχ_kill ↦ ?_⟩
  · -- The count of a jump in `J` is its count in `J + ∑ l, j l` minus its counts in the `j l`.
    simp +contextual [eq_comm, Multiset.count_sum', a]
  · -- All members of the family are killed by the same polynomial `P`.
    refine h_limit.polyKillsAt (n := P.natDegree + 1) (Q := fun _ _ ↦ P) (Nat.lt_add_one _)
      (fun _ _ ↦ Nat.lt_add_one _) (fun _ ↦ Option.forall.mpr ⟨hρ_kill, hχ_kill⟩) fun d ↦ ?_
    simp +instances [tendstoUniformly_iff, htr, mul_sub, mul_sum, a, σ]

/-- If `P` and `Q` kill `s` for `r` at `A`, so does `P + Q`. -/
private lemma New.GaloisRep.PolyKillsAt.add {ℓ : ℕ} {E n : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [Fintype n] [DecidableEq n] {r : GalRep ℓ E n} {A : ClosurePlace}
    {s : Gal(Ω/E)} {P Q : (PadicAlgCl ℓ)[X]} (hP : PolyKillsAt r A s P) (hQ : PolyKillsAt r A s Q) :
    PolyKillsAt r A s (P + Q) := by
  grind [PolyKillsAt, Period.IsKilledBy, eval₂_add]

/-- If `P * a` and `P * b` kill `s` for `r` at `A`, and `a` and `b` are coprime, then `P` kills
`s`. -/
lemma New.GaloisRep.PolyKillsAt.of_mul_of_isCoprime {ℓ : ℕ} {E n : Type} [ThePrime ℓ] [Field E]
    [EmbeddedNumberField E] [Fintype n] [DecidableEq n] {r : GalRep ℓ E n} {A : ClosurePlace}
    {s : Gal(Ω/E)} {P a b : (PadicAlgCl ℓ)[X]} (ha : PolyKillsAt r A s (P * a))
    (hb : PolyKillsAt r A s (P * b)) (hab : IsCoprime a b) :
    PolyKillsAt r A s P := by
  obtain ⟨u, v, huv⟩ := hab
  -- A sum of two killing polynomials kills, and so does a multiple of one.
  have hP_eq : P = P * a * u + P * b * v := by linear_combination -P * huv
  rw [hP_eq]
  exact (ha.of_dvd (dvd_mul_right _ u)).add (hb.of_dvd (dvd_mul_right _ v))

/-- Let `ρ`, of rank `card n + card T`, be attached to the polynomials `P w * ∏ l, (X - c l w)`.
Suppose that at most Frobenii `P w` is monic of degree `card n` (`hP_monic`) and `ιℓ (c l w)` is the
value of the continuous character `ψ l` at the Frobenius element (`hψ_val`). Along Frobenii
tending to `g`, minus the coefficient of degree `card n - 1` of `P w` (the sum of its roots) tends
to `tr ρ g - ∑ l, ψ l g`. -/
lemma New.GaloisRep.Attached.tendsto_trace_sub {ℓ : ℕ} {E n m T : Type} [ThePrime ℓ] [PadicIso ℓ]
    [Field E] [EmbeddedNumberField E] [Fintype n] [Nonempty n] [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype T] {P : FinPlace E → ℂ[X]} {c : T → FinPlace E → ℂ} {ρ : GalRep ℓ E m}
    {ψ : T → Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}
    (hρ : Attached (P * fun w : FinPlace E ↦ ∏ l : T, (X - C (c l w))) ρ)
    (hcard : Fintype.card m = Fintype.card n + Fintype.card T) (hψ : ∀ l : T, Continuous (ψ l))
    (hP_monic : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (P y.place).IsMonicOfDegree (Fintype.card n))
    (hψ_val : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, ∀ l : T,
      (ψ l y.frob).val = ιℓ (c l y.place))
    (g : Gal(Ω/E)) :
    Tendsto (fun y : FrobeniusDatum E ↦ -ιℓ ((P y.place).coeff (Fintype.card n - 1)))
      (mostFrobeniiAt E g) (nhds ((ρ g).val.trace - ∑ l : T, (ψ l g).val)) := by
  -- `tr ρ g` is minus the coefficient of degree `card m - 1` of `det (X - ρ g)`, the limit of that
  -- coefficient of `P w * ∏ l, (X - c l w)`; this coefficient is additive for monic products.
  rw [trace_eq_neg_charpoly_coeff]
  let R (w : FinPlace E) : ℂ[X] := ∏ l : T, (X - C (c l w))
  have h_charpoly : Tendsto
      (fun y : FrobeniusDatum E ↦ ιℓ ((P y.place * R y.place).coeff (card m - 1)))
      (mostFrobeniiAt E g) (nhds ((ρ g).val.charpoly.coeff (card m - 1))) :=
    hρ.tendsto_charpoly_coeff g (card m - 1)
  have h_chars : Tendsto (fun y : FrobeniusDatum E ↦ ∑ l : T, (ψ l y.frob).val)
      (mostFrobeniiAt E g) (nhds (∑ l : T, (ψ l g).val)) :=
    tendsto_mostFrobeniiAt fun g : Gal(Ω/E) ↦ ∑ l : T, (ψ l g).val
  have h_coeff : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      -ιℓ ((P y.place * R y.place).coeff (card m - 1)) - ∑ l : T, (ψ l y.frob).val =
        -ιℓ ((P y.place).coeff (card n - 1)) := by
    filter_upwards [hP_monic, hψ_val] with y hy_monic hy_val
    have h_next : (P y.place * R y.place).nextCoeff =
        (P y.place).nextCoeff + (R y.place).nextCoeff :=
      hy_monic.monic.nextCoeff_mul (monic_prod_X_sub_C (fun l ↦ c l y.place) univ)
    -- `↓`: `prod_X_sub_C_nextCoeff` must act before `nextCoeff` is unfolded.
    simpa [R, hy_val, ↓prod_X_sub_C_nextCoeff, nextCoeff, hy_monic.monic.natDegree_mul,
      hy_monic.natDegree_eq, hcard, monic_prod_X_sub_C, sub_eq_iff_eq_add'] using
      congrArg (fun z : ℂ ↦ -ιℓ z) h_next
  exact (h_charpoly.neg.sub h_chars).congr' (mem_inf_of_left h_coeff)

/-- Let `ρ` be attached to `P * R`, where at most Frobenii `ιℓ (R w)` is `∏ l, (X - ψ l s)`, with
`s` the Frobenius element and `ψ l` continuous characters. A representation `r` with
non-degenerate trace form and trace `tr ρ - ∑ l, ψ l` is attached to `P`. -/
lemma New.GaloisRep.Attached.of_trace_sub {ℓ : ℕ} {E n m T : Type} [ThePrime ℓ] [PadicIso ℓ]
    [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype T] {P R : FinPlace E → ℂ[X]} {ρ : GalRep ℓ E m} {r : GalRep ℓ E n}
    {ψ : T → Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ} (hρ : Attached (P * R) ρ) (hψ : ∀ l : T, Continuous (ψ l))
    (hr_nondeg : IsTraceNondeg r)
    (htr : ∀ g : Gal(Ω/E), (ρ g).val.trace - ∑ l : T, (ψ l g).val = (r g).val.trace)
    (hR : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (R y.place).map ιℓ.toRingHom = ∏ l : T, (X - C (ψ l y.frob).val)) :
    Attached P r := by
  -- `r` is continuous because its trace is.
  have hρ_cont : Continuous ρ := hρ.continuous
  have h_diff_cont : Continuous fun g : Gal(Ω/E) ↦ (ρ g).val.trace - ∑ l : T, (ψ l g).val := by
    fun_prop
  refine ⟨hr_nondeg.continuous_of_trace (h_diff_cont.congr htr), hr_nondeg, IsOpenMap.id,
    fun η hη ↦ ?_⟩
  filter_upwards [hρ.eventually_norm_coeff_le hη, hR] with y hy hRy
  -- Comparing traces of powers factors the characteristic polynomial of `ρ`.
  have h_trace_pow (k : ℕ) : ((ρ y.frob).val ^ k).trace =
      ((r y.frob).val ^ k).trace + ∑ l : T, (ψ l y.frob).val ^ k := by
    simpa [sub_eq_iff_eq_add] using htr (y.frob ^ k)
  have hchar :
      (ρ y.frob).val.charpoly = (r y.frob).val.charpoly * ∏ l : T, (X - C (ψ l y.frob).val) :=
    charpoly_eq_mul_of_trace_pow_add (ρ y.frob).val univ (fun l ↦ (ψ l y.frob).val) h_trace_pow
  -- Cancel the monic factor from the approximation for `ρ`.
  refine forall_eq.mpr
    (norm_coeff_le_of_mul_monic (monic_prod_X_sub_C (fun l ↦ (ψ l y.frob).val) univ) ?_)
  simpa [sub_mul, hchar, ← hRy] using hy

/-- Let `ρ 0`, `ρ 1` be attached to the polynomials `P w * ∏ l, (X - c i l w)`. Suppose that at most
Frobenii `P w` is monic of degree `card n` (`hP_monic`) and `ιℓ (c i l w)` is the value of the
continuous character `ψ i l` at the Frobenius element (`hψ_val`), and that no `ψ 0 l` equals a
`ψ 1 l'`. Then some representation of rank `card n` is attached to `P`, and every representation
`r` attached to `P` has trace `tr ρ i - ∑ l, ψ i l` for both `i`. -/
lemma New.GaloisRep.Attached.exists_attached_of_mul_prod {ℓ : ℕ} {E n m T : Type} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [EmbeddedNumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
    [Nonempty n] [Fintype m] [DecidableEq m] [Nonempty m] [Fintype T] {P : FinPlace E → ℂ[X]}
    {c : Fin 2 → T → FinPlace E → ℂ} {ρ : Fin 2 → GalRep ℓ E m}
    {ψ : Fin 2 → T → Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ}
    (hρ : ∀ i : Fin 2, Attached (P * fun w : FinPlace E ↦ ∏ l : T, (X - C (c i l w))) (ρ i))
    (hcard : Fintype.card m = Fintype.card n + Fintype.card T)
    (hψ : ∀ (i : Fin 2) (l : T), Continuous (ψ i l)) (hne : ∀ l l' : T, ψ 0 l ≠ ψ 1 l')
    (hP_monic : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (P y.place).IsMonicOfDegree (Fintype.card n))
    (hψ_val : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      ∀ (i : Fin 2) (l : T), (ψ i l y.frob).val = ιℓ (c i l y.place)) :
    (∃ r : GalRep ℓ E n, Attached P r) ∧
    ∀ r : GalRep ℓ E n, Attached P r → ∀ (i : Fin 2) (g : Gal(Ω/E)),
      (r g).val.trace = (ρ i g).val.trace - ∑ l : T, (ψ i l g).val := by
  -- Both `tr ρ i - ∑ l, ψ i l` are the limit of minus a coefficient of `P w`, so they agree, and
  -- cancelling the characters gives a representation with this trace.
  have htrace (g : Gal(Ω/E)) (i : Fin 2) :
      Tendsto (fun y : FrobeniusDatum E ↦ -ιℓ ((P y.place).coeff (Fintype.card n - 1)))
        (mostFrobeniiAt E g) (nhds ((ρ i g).val.trace - ∑ l : T, (ψ i l g).val)) :=
    (hρ i).tendsto_trace_sub hcard (hψ i) hP_monic (hψ_val.mono fun _ hy_val ↦ hy_val i) g
  obtain ⟨r₀, hnd, hr₀⟩ : ∃ r₀ : GalRep ℓ E n, IsTraceNondeg r₀ ∧
      ∀ g : Gal(Ω/E), (ρ 0 g).val.trace - ∑ l : T, (ψ 0 l g).val = (r₀ g).val.trace :=
    IsTraceNondeg.exists_cancel_chars hcard (fun i ↦ (hρ i).isTraceNondeg) hne
      fun i g ↦ eq_add_of_sub_eq (tendsto_nhds_unique (htrace g i) (htrace g 0))
  refine ⟨⟨r₀, (hρ 0).of_trace_sub (hψ 0) hnd hr₀ ?_⟩, fun r hr i g ↦ ?_⟩
  · filter_upwards [hψ_val] with y hy_val
    simp [hy_val, Polynomial.map_prod]
  · -- The trace of `r` is the same limit.
    rw [trace_eq_neg_charpoly_coeff]
    exact tendsto_nhds_unique (hr.tendsto_charpoly_coeff g (Fintype.card n - 1)).neg (htrace g i)

/-- Let `σ` be attached to `Q` and let `ν` be a continuous character. Suppose that at most Frobenii
`ν` takes the value `ιℓ (z w)`, `Q w` is monic of degree `card m`, and `Q w` with its roots
multiplied by `z w` is `P w`. Then the twist of `σ` by `ν` is attached to `P`. -/
lemma New.GaloisRep.Attached.twistByChar_of_scaleRoots_eq {ℓ : ℕ} {E m : Type} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [EmbeddedNumberField E] [IsCMField E] [Fintype m] [DecidableEq m]
    {P Q : FinPlace E → ℂ[X]} {z : FinPlace E → ℂ} {σ : GalRep ℓ E m}
    {ν : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ} (hσ : Attached Q σ) (hν : Continuous ν)
    (hev : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, (ν y.frob).val = ιℓ (z y.place) ∧
      (Q y.place).IsMonicOfDegree (Fintype.card m) ∧
      (Q y.place).scaleRoots (z y.place) = P y.place) :
    Attached P (twistByChar ν σ) := by
  have hσ_cont : Continuous σ := hσ.continuous
  refine ⟨.of_coeHom_comp (.smul (by fun_prop) (by fun_prop)), hσ.isTraceNondeg.twist ν,
    IsOpenMap.id, fun η hη ↦ ?_⟩
  filter_upwards [hσ.eventually_norm_coeff_le hη, hev] with y hy ⟨hν_val, hQ_monic, hQ_scale⟩
  -- Twisting scales the roots by the value of `ν`, of norm one, so each coefficient of the
  -- difference keeps its norm.
  have hν_norm : ‖(ν y.frob).val‖ = 1 := norm_eq_one_of_continuous hν y.frob
  have hy_frob (i : ℕ) : ‖(σ y.frob).val.charpoly.coeff i - ιℓ ((Q y.place).coeff i)‖ ≤ η := by
    simpa [coeff_sub, coeff_map] using hy y.frob rfl i
  simpa [← hQ_scale, Units.smul_def, charpoly_smul_coeff, hQ_monic.natDegree_eq, ← hν_val,
    mul_comm (ιℓ _), ← mul_sub, hν_norm] using hy_frob

/-- Let `μ` be a character of `U(1)(𝔸)` with trivial tame part and weight `c ≤ κ.2`, and let `f` be
an eigenform of weight `κ` on the standard definite space of rank `card n`, with Hecke polynomials
`P`. Let `t > card n` with `card n + t` odd, and let `R v` be the product of the `X - z`, where `z`
runs over the values at the uniformiser of `v` of the `t` characters
`toAlgebraic (card n + t) (t - l)` made from `μ`. Some `ρ` of rank `card n + t` is attached to
`P * R`; and if `f` is spherical at `w`, then at every place `A` of `Ω` over `w`, `ρ` is unramified
or crystalline, has the jumps of `κ` in rank `card n` together with those of the `t` characters,
and for split `w`, where `f` has Hecke polynomial `Pw`, `ιℓ (Pw * R w)` kills every geometric
Frobenius element. -/
private lemma New.GaloisRep.exists_attached_mul_prod_X_sub_C {ℓ : ℕ} {E n : Type} [ThePrime ℓ]
    [PadicIso ℓ] [Field E] [EmbeddedNumberField E] [CMType E] [Fintype n]
    [DecidableEq n] [Nonempty n] [WeilData E] {μ : AutChar E} {c : InfinitePlace E → ℤ}
    (hμ : μ.HasWeight c 1) {P : FinPlace E → ℂ[X]} {κ : Weight E}
    {f : Gf E n → WeylIndex n κ.1 → ℂ} (hc : c ≤ κ.2) (hf : f ∈ (stdSpace E n).forms κ)
    (hP : IsEigenform f P) (w : FinPlace E) (t : ℕ) (ht : card n < t) (ht_odd : Odd (card n + t)) :
    ∃ ρ : GalRep ℓ E (Fin (card n + t)),
      Attached (P * fun v : FinPlace E ↦ ∏ l : Fin t,
        (X - C (heckeCoeff (hμ.toAlgebraic (card n + t) (t - l)).val.1 ∅ v))) ρ ∧
      (f ∈ sphericalAt (rightRegular ℂ (Gf E n) (WeylIndex n κ.1 → ℂ)) w →
        ∀ A : ValuationSubring Ω, IsPlaceOver A w →
          IsGoodAt ρ A ∧
          HasJumpsAt ρ A (jumps κ (card n) +
            ∑ l : Fin t, fun τ : E →+* ℂ ↦ {-(hμ.toAlgebraic (card n + t) (t - l)).val.2.toAdd τ}) ∧
          ∀ (hw : star w ≠ w) (Pw : ℂ[X]), HasHeckePolyAt f w hw Pw →
            ∀ s : Gal(Ω/E), IsFrob A w.q s⁻¹ →
              PolyKillsAt ρ A s ((Pw * ∏ l : Fin t,
                (X - C (heckeCoeff (hμ.toAlgebraic (card n + t) (t - l)).val.1 ∅ w))).map
                  ιℓ.toRingHom)) := by
  -- Lift `f` to rank `card n + t`; the lift has an attached representation `σ` since the rank is
  -- odd, and `ρ` is its twist by the avatar of `ν`.
  obtain ⟨hf_ne, hf_hecke⟩ := hP
  -- `ν` is the twisting character and `θ l` are the `t` extra characters.
  let ν : AlgHeckeChar E := hμ.toAlgebraic t t
  let θ (l : Fin t) : AlgHeckeChar E := hμ.toAlgebraic (card n + t) (t - l)
  let R (v : FinPlace E) : ℂ[X] := ∏ l : Fin t, (X - C (heckeCoeff (θ l).val.1 ∅ v))
  -- The theta lift `F ≠ 0` of rank `n + t`, spherical where `f` is (`hF_sph`). Its Hecke
  -- polynomials `Q` (`hQ`), with roots scaled by the value of `ν`, are `P * R` (`hQR`).
  choose! F hF hF₀ hF_sph Q hQ hQR using exists_theta_lift_heckePoly hμ hc rfl ⟨f, hf⟩ hf_ne ht
  have h_compat_odd : SphericalCompat (ℓ := ℓ) E (Fin (card n + t)) (card n + t) w :=
    sphericalCompat_of_odd ht_odd w
  have hF_eig : IsEigenform F fun v ↦ Q (w := v) (P := P v) :=
    ⟨hF₀, hf_hecke.mono fun v hv hv_prime ↦ (hv hv_prime).imp fun _ hv_poly ↦
      hQ hv_poly.left hv_poly⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : GalRep ℓ E (Fin (card n + t)),
      Attached (fun v ↦ Q (w := v) (P := P v)) σ :=
    h_compat_odd.exists_attached hF hF_eig
  let ρ : GalRep ℓ E (Fin (card n + t)) := twistByChar ν.avatar σ
  -- Twisting by `ν` scales the roots of `Q` by the value `z` of `ν`, which gives `P * R`.
  let z (v : FinPlace E) : ℂ := heckeCoeff ν.val.1 ∅ v
  have h_twist_data : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      (ν.avatar y.frob).val = ιℓ (z y.place) ∧
      (Q (w := y.place) (P := P y.place)).IsMonicOfDegree (card (Fin (card n + t))) ∧
      (Q (w := y.place) (P := P y.place)).scaleRoots (z y.place) = (P * R) y.place := by
    filter_upwards [eventually_mostFrobenii hf_hecke fun y hy ↦ hy y.prime_q,
      eventually_avatar_frob (θ := ν)] with y ⟨_, hy_poly⟩ hy_avatar
    refine ⟨hy_avatar, ?_, hQR hy_poly.left hy_poly⟩
    simpa using (hQ hy_poly.left hy_poly).isMonicOfDegree hF₀
  refine ⟨ρ, hσ.twistByChar_of_scaleRoots_eq (continuous_avatar _) h_twist_data, fun hfK A hA ↦ ?_⟩
  -- The local clauses for `σ`, for the avatars of the characters made from `μ` (unramified at
  -- `w`), and for twists.
  have hσ_loc : IsCompatibleAt F (card n + t) w σ A :=
    h_compat_odd.isCompatibleAt hF hF_eig hσ (hF_sph hfK) hA
  choose hχ_good hχ_jumps hχ_kill using fun {a l : ℤ} ↦
    (avatarCompatAt_of_hasPrimitiveRoot5040 (ℓ := ℓ) _).isSphericalAbove_of_unramified
      (hμ.charUnramifiedAt_toAlgebraic rfl rfl a l) hA
  have h_twist_val (g : Gal(Ω/E)) : (ρ g).val = (ν.avatar g).val • (σ g).val := rfl
  obtain ⟨-, hρ_good, hρ_jumps, hρ_kill⟩ := localConditions_twist A h_twist_val
  have hc_le (v : InfinitePlace E) : c v ≤ κ.2 v := hc v
  refine ⟨hρ_good hσ_loc.isGoodAt hχ_good, ?_, fun hw Pw hPw s hs ↦ ?_⟩
  · -- The first `n` jumps of the lift, of weight `κ'`, shifted by the twist, are those of `κ`, the
    -- last `t` those of the characters `θ l`.
    let κ' : Weight E := (fun (v : InfinitePlace E) (h : ℕ) ↦ if h < card n then κ.1 v h
      else if h = card n then (κ.2 v - c v).toNat else 0, 0)
    have h_jumps_eq : (jumps κ (card n) + ∑ l : Fin t, fun τ : E →+* ℂ ↦
        ({-(θ l).val.2.toAdd τ} : Multiset ℤ)) = fun τ : E →+* ℂ ↦
        (jumps κ' (card n + t) τ).map fun v : ℤ ↦ v + -ν.val.2.toAdd τ := by
      funext τ
      simp [κ', θ, ν, jumps, HasWeight.toAlgebraic, IsHeckeOfType.toAlgebraic, sum_ite, hc_le,
        ← range_val, ← sum_multiset_singleton, ← Multiset.coe_mapAddMonoidHom, sum_range,
        Fin.sum_univ_add]
      -- Both sides are now a sum over `Fin (card n)` plus a sum over `Fin t`; compare each.
      refine congrArg₂ (· + ·) (by grind) ?_
      -- The last `t` jumps match in the same order if `τ` is in the CM type, reversed otherwise.
      split
      · ring_nf
      · exact sum_equiv Fin.revPerm _ _ (by simp +arith)
    rw [h_jumps_eq]
    exact hρ_jumps hσ_loc.hasJumpsAt hχ_jumps
  · refine hρ_kill ((hσ_loc.polyKillsAt (hQ hPw.left hPw) hs).of_dvd ?_) (hχ_kill s hs)
    -- By `hQR`, `(Pw * R w)(z X)` is a power of `z` times `Q`, `z` the value of `ν`.
    have h_scale : (Q (w := w) (P := Pw)).scaleRoots (z w) = Pw * R w := hQR hPw.left hPw
    change (Q (w := w) (P := Pw)).map ιℓ.toRingHom ∣
      ((Pw * R w).map ιℓ.toRingHom).comp ((C.comp ιℓ.toRingHom) (z w) * X)
    rw [← h_scale, Polynomial.comp, eval₂_map, scaleRoots_eval₂_mul]
    exact dvd_mul_left _ _

/-- Let `E` be a CM field with Weil data (a primitive 5040th root of unity, an element ȷ, an idele α
and a splitting character υ), and let `n` be nonempty. Then `SphericalCompat E n (card n) w` holds:
for every eigenform `f` of weight `κ` on the standard definite unitary space of rank `card n`, with
Hecke polynomials `P`, some representation is attached to `P`. If `f` is spherical at `w` (fixed by
`K_w`), every representation attached to `P` satisfies `IsCompatibleAt` at each place of `Ω` over
`w`: it is unramified or crystalline there, has the jumps of `κ` in rank `card n`, and, if `w` is
split, `ιℓ` of the Hecke polynomial kills every geometric Frobenius.

A weak analogue of the Galois representations attached to conjugate self-dual cohomological cuspidal
representations of GL_n (Shin, Chenevier–Harris, Barnet-Lamb–Gee–Geraghty–Taylor): forms on definite
U(n), given Weil data, with local compatibility only at spherical places. -/
lemma New.GaloisRep.sphericalCompat_std {ℓ : ℕ} {E n : Type} [ThePrime ℓ] [PadicIso ℓ] [Field E]
    [EmbeddedNumberField E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    [WeilData E] (w : FinPlace E) : SphericalCompat (ℓ := ℓ) E n (card n) w := by
  -- Lift `f` to the odd rank `n + t`, `t = n + 1`, along two characters `μ 0`, `μ 1`. After a twist
  -- the representation `ρ i` of the lift belongs to `P * R i`, `R i` the polynomial of `t`
  -- characters `ψ i l`. The two strings of characters are disjoint, so they can be cancelled.
  intro P κ f hf hP
  let t : ℕ := card n + 1
  obtain ⟨μ, c, hμ, hc_le, h_split_ne⟩ := exists_pair_heckeCoeff_ne κ.2
  -- `θ i l` are the `t` extra characters made from `μ i`, and `ψ i l` their `ℓ`-adic avatars.
  let θ (i : Fin 2) (l : Fin t) : AlgHeckeChar E := (hμ i).toAlgebraic (card n + t) (t - l)
  let ψ (i : Fin 2) (l : Fin t) : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ := (θ i l).avatar
  let R (i : Fin 2) (w : FinPlace E) : ℂ[X] := ∏ l : Fin t, (X - C (heckeCoeff (θ i l).val.1 ∅ w))
  choose ρ hρ hρ_loc using fun i : Fin 2 ↦
    exists_attached_mul_prod_X_sub_C (ℓ := ℓ) (hμ i) hc_le hf hP w t (Nat.lt_add_one _)
      ⟨card n, by omega⟩
  obtain ⟨hf_ne, hf_hecke⟩ := hP
  -- Most Frobenii lie at split places where `f` has the polynomial `P`, and there the avatars of
  -- the characters take the Hecke values.
  have hev_hecke : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E,
      ∃ hw : star y.place ≠ y.place, HasHeckePolyAt f y.place hw (P y.place) :=
    eventually_mostFrobenii hf_hecke fun y hy ↦ hy y.prime_q
  have hev_avatar : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, ∀ (i : Fin 2) (l : Fin t),
      (ψ i l y.frob).val = ιℓ (heckeCoeff (θ i l).val.1 ∅ y.place) := by
    simp [ψ, eventually_avatar_frob]
  -- By `h_split_ne` the two strings differ at most Frobenii, and these Frobenii are dense, so no
  -- `ψ 0 l` equals a `ψ 1 l'` and both strings can be cancelled.
  have hne (l l' : Fin t) : ψ 0 l ≠ ψ 1 l' := by
    have h_differ : ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, ψ 0 l y.frob ≠ ψ 1 l' y.frob := by
      filter_upwards [hev_hecke, hev_avatar] with y ⟨hw, _⟩ hy_avatar
      simpa [Units.ext_iff, hy_avatar] using h_split_ne hw
    exact DFunLike.ne_iff.mpr (dense_of_mostFrobenii h_differ).nonempty
  obtain ⟨h_exists, h_trace_r⟩ := Attached.exists_attached_of_mul_prod hρ (by simp)
    (fun _ _ ↦ continuous_avatar _) hne
    (hev_hecke.mono fun y ⟨_, hy_poly⟩ ↦ hy_poly.isMonicOfDegree hf_ne) hev_avatar
  refine ⟨h_exists, fun r hr hfK A hA ↦ ?_⟩
  -- The local clauses for the avatars of the characters made from `μ i`, unramified at `w`.
  choose hχ_good hχ_jumps hχ_kill using fun {i : Fin 2} {a l : ℤ} ↦
    (avatarCompatAt_of_hasPrimitiveRoot5040 (ℓ := ℓ) _).isSphericalAbove_of_unramified
      ((hμ i).charUnramifiedAt_toAlgebraic rfl rfl a l) hA
  let χ (i : Fin 2) (l : Fin t) : GalRep ℓ E (Fin 1) :=
    (GeneralLinearGroup.scalar (Fin 1)).comp (ψ i l)
  have hχ_cont (i : Fin 2) (l : Fin t) : Continuous (χ i l) := by
    refine .of_coeHom_comp (.matrix_diagonal ?_)
    simp
    fun_prop
  choose hρ_good hρ_jumps hρ_kill using fun i : Fin 2 ↦ hρ_loc i hfK A hA
  -- The trace of `r` is `tr ρ i - ∑ l, ψ i l`, so the local clauses pass from `ρ i` to `r`.
  have h_trace_scalar (i : Fin 2) (g : Gal(Ω/E)) :
      (r g).val.trace = (ρ i g).val.trace - ∑ l : Fin t, (χ i l g).val.trace := by
    simp [h_trace_r r hr i g, χ, ψ]
  choose hr_good hr_jumps hr_kill using fun i : Fin 2 ↦
    isGoodAt_hasJumpsAt_of_trace_eq_sub (χ := χ i)
    hr.continuous hr.isTraceNondeg (h_trace_scalar i) (hρ i).continuous (hρ_good i) (hρ_jumps i)
    (hχ_cont i) (fun _ ↦ hχ_good) fun _ ↦ hχ_jumps
  refine ⟨hr_good 0, hr_jumps 0, fun hw Pw hPw s hs ↦ ?_⟩
  -- `Pw * R i` kills `s` for both `i`, and `R 0`, `R 1` are coprime at the split place `w`.
  have hkill (i : Fin 2) : PolyKillsAt r A s ((Pw * R i w).map ιℓ.toRingHom) := by
    refine hr_kill i s _ (hρ_kill i hw Pw hPw s hs) fun l ↦ (hχ_kill s hs).of_dvd ?_
    -- The value of `θ i l` is a root of `R i w`.
    simp [dvd_iff_isRoot, R, θ, eval_map, eval₂_finsetProd, prod_eq_zero (mem_univ l)]
  have hcop : IsCoprime (R 0 w) (R 1 w) := .prod_left fun l _ ↦ .prod_right fun l' _ ↦
    pairwise_coprime_X_sub_C Function.injective_id (h_split_ne hw)
  simp only [Polynomial.map_mul] at hkill
  exact (hkill 0).of_mul_of_isCoprime (hkill 1) (hcop.map (mapRingHom ιℓ.toRingHom))

end SphericalAllRanks

/-!
## Isotypic spaces of eigenforms and their Galois representations

Decomposition of algebraic modular forms on a definite unitary group by their Hecke eigenvalues at
almost all places. `V.forms κ` is the space of forms of weight `κ`, `V.formTranslation κ` the action
of the finite adelic group on it by right translation, and `New.heckeSplit` the Hecke operator
`T_{w,j}` at a split place `w`.
-/

namespace New.Patching

open NumberField Filter Submodule Set Gf GaloisRep Algebra Fintype
open scoped Classical

section

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]

/-- The valuation ring of `ℚ̄_ℓ`, as a new type. -/
def EllAdicIntegers : Type := intQpBar ℓ
  deriving CommRing, Algebra _ (PadicAlgCl ℓ)

/-- `EllAdicIntegers` maps to `ℂ` by the inverse of the fixed isomorphism `ιℓ : ℂ ≃ ℚ̄_ℓ`. -/
instance : Algebra EllAdicIntegers ℂ := (ιℓ.symm.toRingHom.domRestrict _).toAlgebra

/-- The isomorphism `ιℓ` takes the image in `ℂ` of an element of `EllAdicIntegers` to its image in
`ℚ̄_ℓ`. -/
lemma iota_ell_algebraMap (a : EllAdicIntegers) :
    ιℓ (algebraMap EllAdicIntegers ℂ a) = algebraMap EllAdicIntegers (PadicAlgCl ℓ) a :=
  ιℓ.right_inv _

/-- The `New.Patching.EllAdicIntegers`-algebra of complex-linear endomorphisms of W that map the
submodule M into itself. -/
def endPreserving {W : Type*} [AddCommGroup W] [Module ℂ W] [Module EllAdicIntegers W]
    [IsScalarTower EllAdicIntegers ℂ W] (M : Submodule EllAdicIntegers W) :
    Subalgebra EllAdicIntegers (Module.End ℂ W) where
  carrier := {T : Module.End ℂ W | ∀ f ∈ M, T f ∈ M}
  mul_mem' := by aesop
  add_mem' := by aesop
  algebraMap_mem' := by aesop

variable {E n : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] {V : Space E n 1} {κ : Weight E}

/-! ### Local eigenspaces and isotypic spaces -/

/-- The `New.Patching.EllAdicIntegers`-algebra of operators on forms generated by the right
translations by elements of G_f supported at w and w̄. -/
def localGroupAlgebra (w : FinPlace E) : Subalgebra EllAdicIntegers (V.forms κ →ₗ[ℂ] V.forms κ) :=
  adjoin EllAdicIntegers (V.formTranslation κ '' supportedOn n {w})

variable (V κ)

/-- The forms that, if `w` is split, are fixed by `maxCompactAt n w` and have `T_{w,j} f = t j • f`
for all `j`; all forms if `w` is not split. -/
def eigenformsAt (w : FinPlace E) (t : ℕ → ℂ) : Submodule ℂ (V.forms κ) :=
  ⨅ hw : w.IsSplit,
    sphericalAt (V.formTranslation κ) w ⊓
      ⨅ j : ℕ, (heckeSplit (V.formTranslation κ) hw j).eqLocus (t j • .id)

/-- Isotypic spaces. For a system `t` of eigenvalues at all places, take the space (possibly zero)
of forms that lie in `eigenformsAt V κ w (t w)` for all but finitely many `w`; `Isotypic V κ` is
the type of all these spaces. For `x : Isotypic V κ`, `x.val` is the space and
`x.heckeEigenvalues` a system that defines it. -/
def Isotypic : Type :=
  {x : Submodule ℂ (V.forms κ) //
    ∃ t : FinPlace E → ℕ → ℂ, ∀ f : V.forms κ,
      f ∈ x ↔ ∀ᶠ w : FinPlace E in cofinite, f ∈ eigenformsAt V κ w (t w)}

variable {V κ} {S : Finset (FinPlace E)} {a : V.forms κ →ₗ[ℂ] V.forms κ} {f : V.forms κ}
  {v w : FinPlace E} {t : ℕ → ℂ} (x : Isotypic V κ)

/-- An isotypic space `x` is cut out by some system `t` of Hecke eigenvalues: a form lies in `x`
exactly when it lies in `eigenformsAt V κ w (t w)` at all but finitely many places `w`. -/
lemma Isotypic.exists_heckeEigenvalues :
    ∃ t : FinPlace E → ℕ → ℂ, ∀ f : V.forms κ,
      f ∈ x.val ↔ ∀ᶠ w : FinPlace E in cofinite, f ∈ eigenformsAt V κ w (t w) :=
  x.prop

/-- A chosen system of Hecke eigenvalues, one sequence for each finite place, whose isotypic
space is x (`Isotypic.exists_heckeEigenvalues`). -/
abbrev Isotypic.heckeEigenvalues : FinPlace E → ℕ → ℂ := x.exists_heckeEigenvalues.choose

/-- The Hecke polynomial `heckePoly w.q (card n)` of the chosen eigenvalues of the isotypic space x
at w. -/
abbrev Isotypic.heckePolyAt (w : FinPlace E) : Polynomial ℂ :=
  heckePoly w.q (card n) (x.heckeEigenvalues w)

/-- A chosen representation `Gal(Ω/E) → GL_n(ℚ̄_ℓ)` attached to the Hecke polynomials of the
isotypic space x; arbitrary if none exists. -/
def Isotypic.galRep [Algebra E Ω] : Gal(Ω/E) →* GL n (PadicAlgCl ℓ) :=
  Classical.epsilon (Attached (n := n) x.heckePolyAt)

end

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] {V : Space E n 1} {κ : Weight E}
  {S : Finset (FinPlace E)} {a : V.forms κ →ₗ[ℂ] V.forms κ} {f : V.forms κ} {v w : FinPlace E}
  {t : ℕ → ℂ} {x : Isotypic V κ}

/-- The translation by an element `y` of `G_f` that is trivial at `w` commutes with every operator
`a` in the algebra generated by the translations supported at `w` and `w̄`. -/
lemma commute_of_mem_localGroupAlgebra (ha : a ∈ localGroupAlgebra w) {y : Gf E n}
    (hy : y ∈ trivialOn n {w}) :
    Commute (V.formTranslation κ y) a := by
  -- It suffices to check the generators, the translations by elements supported at `w` and `w̄`.
  refine commute_of_mem_adjoin_of_forall_mem_commute ha ?_
  rintro _ ⟨g, hg, rfl⟩
  exact (commute_supportedOn_trivialOn hg hy).symm.map (V.formTranslation κ)

/-- Let `w` be split and let `θ` map a group `G` to `GL_n` of the local field at `w`. For a
subgroup `K` and a set `s` of `G`, the Hecke operator of the indicator of `s`, for the translations
through `θ` and `ofSplitPlace hw`, lies in the algebra `localGroupAlgebra w`. -/
lemma heckeFun_mem_localGroupAlgebra {G : Type*} [Group G] (hw : w.IsSplit)
    (θ : G →* GL n (LocField w)) {K : Subgroup G} {s : Set G} :
    heckeFun (((V.formTranslation κ).comp (ofSplitPlace hw)).comp θ) K (indicator s 1) ∈
      localGroupAlgebra w := by
  -- The Hecke operator is a sum of translations by elements of the range of `ofSplitPlace hw`,
  -- which is `supportedOn n {w}`.
  refine finsum_induction _ (zero_mem _) (fun _ _ ↦ add_mem) fun q ↦ ?_
  by_cases hq : q.out ∈ s
  · -- the term is the translation by an element of the range of `ofSplitPlace hw`, a generator
    have h_gen : V.formTranslation κ (ofSplitPlace hw (θ q.out)) ∈ localGroupAlgebra w :=
      subset_adjoin ⟨_, ofSplitPlace_mem_supportedOn hw (θ q.out), rfl⟩
    simpa [hq] using h_gen
  · simp [hq]

private lemma mem_eigenformsAt_iff : f ∈ eigenformsAt V κ w t ↔ ∀ hw : w.IsSplit,
    f ∈ sphericalAt (V.formTranslation κ) w ∧
      ∀ j : ℕ, heckeSplit (V.formTranslation κ) hw j f = t j • f := by
  simp only [eigenformsAt, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_eqLocus,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- A form in `eigenformsAt V κ w t`, for a split place `w`, has the Hecke polynomial
`heckePoly w.q (card n) t` at `w`. -/
lemma hasHeckePolyAt_of_mem_eigenformsAt (hf_mem : f ∈ eigenformsAt V κ w t) (hw : star w ≠ w) :
    HasHeckePolyAt f.val w hw (heckePoly w.q (card n) t) := by
  -- At the split place `w`, `hf_mem` says that `f` is spherical and that `T_{w,j} f = t j • f`.
  obtain ⟨hf_sph, hf_eig⟩ := mem_eigenformsAt_iff.mp hf_mem hw
  exact (hasHeckePolyAt_iff hw).mpr ⟨hf_sph, t, rfl, hf_eig⟩

/-- A form lies in the isotypic space `x` exactly when, at all but finitely many places `w`, it lies
in `eigenformsAt V κ w` for the chosen eigenvalues `x.heckeEigenvalues w`. -/
lemma Isotypic.mem_iff_eventually :
    f ∈ x.val ↔ ∀ᶠ w : FinPlace E in cofinite, f ∈ eigenformsAt V κ w (x.heckeEigenvalues w) :=
  x.exists_heckeEigenvalues.choose_spec f

/-- An operator `a` in `localGroupAlgebra v`, the algebra generated by the translations supported at
one place `v` and its conjugate, maps the isotypic space `x` into itself. -/
lemma Isotypic.map_mem (ha : a ∈ localGroupAlgebra v) (hf : f ∈ x.val) : a f ∈ x.val := by
  rw [mem_iff_eventually] at hf ⊢
  -- at a place `w` away from `v`, the operator `a` commutes with the translations supported at `w`
  filter_upwards [eventually_notMem_star_notMem 1 {v}, hf] with w hw hfw
  have h_comm (g : Gf E n) (hg : g ∈ supportedOn n {w}) :
      a (V.formTranslation κ g f) = V.formTranslation κ g (a f) := by
    have hg_off : g ∈ trivialOn n {v} := by grind [mem_supportedOn, mem_trivialOn, star_star]
    exact (LinearMap.congr_fun (commute_of_mem_localGroupAlgebra ha hg_off).eq f).symm
  -- hence it keeps the vectors fixed by `maxCompactAt n w` and the eigenspaces of the `T_{w,j}`
  refine mem_eigenformsAt_iff.mpr fun hw_split ↦ ?_
  obtain ⟨hf_sph, hf_eig⟩ := mem_eigenformsAt_iff.mp hfw hw_split
  refine ⟨?_, fun j ↦ ?_⟩
  · -- `maxCompactAt n w` is supported at `w`, so its elements commute with `a` on `f`
    simp_all [← h_comm]
  · rw [← map_heckeSplit _ _ a h_comm, hf_eig j, map_smul]

/-- A nonzero form `f` in the isotypic space `x` is an eigenform for the Hecke polynomials
`x.heckePolyAt`. The hypothesis `HasPrimitiveRoot5040 E` (`E` contains a primitive 5040th root of
unity) makes every place of prime norm split. -/
lemma Isotypic.isEigenform [HasPrimitiveRoot5040 E] (hf : f ∈ x.val) (hf_ne : f ≠ 0) :
    IsEigenform f.val x.heckePolyAt := by
  exact ⟨by simpa using hf_ne, (mem_iff_eventually.mp hf).mono fun w hf_w hq_prime ↦
    ⟨isSplit_of_q_prime hq_prime, hasHeckePolyAt_of_mem_eigenformsAt hf_w _⟩⟩

/-- A nonzero form of maximal level off `S` that has Hecke polynomial `P w` at every split `w` with
`w, w̄ ∉ S` lies in some isotypic space. -/
lemma exists_isotypic_of_isSphericalOff {P : FinPlace E → Polynomial ℂ}
    (hf_sph : IsSphericalOff S f.val P) :
    ∃ x : Isotypic V κ, f ∈ x.val ∧ f ≠ 0 := by
  obtain ⟨hf_ne, -, h_eig⟩ := hf_sph
  -- `t w j` is the eigenvalue of `T_{w,j}` on `f`
  have h_sph_eig : ∀ (w : FinPlace E) (hw : star w ≠ w), w ∉ S → star w ∉ S →
      f ∈ sphericalAt (V.formTranslation κ) w ∧ ∃ t : ℕ → ℂ, P w = heckePoly w.q (card n) t ∧
        ∀ j : ℕ, heckeSplit (V.formTranslation κ) hw j f = t j • f :=
    fun w hw hwS hwS' ↦ (hasHeckePolyAt_iff hw).mp (h_eig w hw hwS hwS')
  choose! h_sph t h_poly h_val using h_sph_eig
  have h_ev : ∀ᶠ w in cofinite, f ∈ eigenformsAt V κ w (t w) := by
    filter_upwards [eventually_notMem_star_notMem 1 S] with w ⟨hwS, hwS', _⟩
    exact mem_eigenformsAt_iff.mpr fun hw_split ↦
      ⟨h_sph w hw_split hwS hwS', h_val w hw_split hwS hwS'⟩
  -- the forms with the eigenvalues `t w` at almost all `w` make up a subspace
  let U : Submodule ℂ (V.forms κ) :=
    .ofLinearComb {g : V.forms κ | ∀ᶠ w in cofinite, g ∈ eigenformsAt V κ w (t w)} ⟨0, by simp⟩
      fun g₁ hg₁ g₂ hg₂ c₁ c₂ ↦ (hg₁.out.and hg₂.out).mono fun _ ⟨hw₁, hw₂⟩ ↦
        add_mem (smul_mem _ c₁ hw₁) (smul_mem _ c₂ hw₂)
  exact ⟨⟨U, t, fun _ ↦ .rfl⟩, h_ev, by simpa using hf_ne⟩

/-! ### Independence and the attached Galois representation -/

/-- Let `s` be a set of isotypic subspaces of `V.forms κ`, where an isotypic subspace is one given
by a system of Hecke eigenvalues at all finite places: it consists of the forms that are eigenforms
with those eigenvalues at all but finitely many places. Then these subspaces are independent, so
their sum is direct. -/
lemma Isotypic.iSupIndep_val {s : Set (Isotypic V κ)} : iSupIndep fun x : s ↦ x.val.val := by
  -- Let a finite sum of forms `φ x ∈ x` vanish. At almost all places every `φ x` is an eigenform
  -- with the eigenvalues chosen for `x`. The joint eigenspaces of the Hecke operators at these
  -- places are independent, and the eigenvalues at these places determine `x`.
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr fun s' φ hφ_mem ↦ ?_
  let Good (w : FinPlace E) : Prop :=
    ∀ x ∈ s', φ x ∈ eigenformsAt V κ w (x.val.heckeEigenvalues w)
  have good_ev : ∀ᶠ w in cofinite, Good w :=
    s'.eventually_all.mpr fun x hx ↦ mem_iff_eventually.mp (hφ_mem x hx)
  -- `W`: the split places where every `φ x` lies in the chosen eigenspaces of `x`
  let W : Type := {w : FinPlace E // star w ≠ w ∧ Good w}
  let T (w : W) (j : ℕ) : Module.End ℂ (V.forms κ) :=
    heckeSplit (V.formTranslation κ) w.prop.left j
  have joint_indep : iSupIndep fun t : W → ℕ → ℂ ↦ ⨅ w, ⨅ j, (T w j).eigenspace (t w j) :=
    .iInf (fun (w : W) (t : ℕ → ℂ) ↦ ⨅ j, (T w j).eigenspace (t j)) fun w ↦
      .iInf (fun j ↦ (T w j).eigenspace) fun j ↦ (T w j).eigenspaces_iSupIndep
  let eigenvalues (x : s) (w : W) : ℕ → ℂ := x.val.heckeEigenvalues w.val
  -- the eigenvalues at the places of `W`, that is at almost all split places, determine `x`
  have h_inj : eigenvalues.Injective := by
    intro x y hxy
    have h_ev : ∀ᶠ w in cofinite,
        eigenformsAt V κ w (x.val.heckeEigenvalues w) =
          eigenformsAt V κ w (y.val.heckeEigenvalues w) := by
      refine good_ev.mono fun w hw ↦ iInf_congr fun hw_split ↦ ?_
      have h_eq : x.val.heckeEigenvalues w = y.val.heckeEigenvalues w :=
        congrFun hxy ⟨w, hw_split, hw⟩
      rw [h_eq]
    refine Subtype.ext (Subtype.ext (Submodule.ext fun g ↦ ?_))
    simp only [mem_iff_eventually]
    exact eventually_congr (h_ev.mono fun w hw ↦ by rw [hw])
  refine (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (joint_indep.comp h_inj) s' φ ?_
  -- each `φ x` lies in the joint eigenspace of the `T_{w,j}` for the eigenvalues of `x`
  intro x hx
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Function.comp_apply]
  rintro ⟨w, hw_split, hw_good⟩
  exact (mem_eigenformsAt_iff.mp (hw_good x hx) hw_split).right

/-- If some representation is attached to the Hecke polynomials of the isotypic space `x`, then
the chosen `x.galRep` is attached to them. -/
lemma Isotypic.attached_galRep_of_exists [Algebra E Ω]
    (h_exists : ∃ r : GalRep ℓ E n, Attached x.heckePolyAt r) :
    Attached x.heckePolyAt x.galRep :=
  Classical.epsilon_spec h_exists

/-- If the isotypic space `x` on the standard definite space `V` holds a form `f ≠ 0`, then some
Galois representation is attached to the Hecke polynomials of `x`. Here `Ω` is the algebraic
closure of `ℚ`, an `E`-algebra, and a representation is a homomorphism `Gal(Ω/E) → GL_n(ℚ̄_ℓ)`. -/
lemma Isotypic.exists_attached [Algebra E Ω] [Nonempty n] [V.IsStd] [WeilData E] (hf : f ∈ x.val)
    (hf_ne : f ≠ 0) : ∃ r : GalRep ℓ E n, Attached x.heckePolyAt r := by
  -- `V` is the standard space and `f` an eigenform on it, so `sphericalCompat_std` gives an
  -- attached representation; its existence clause does not depend on the place, so any place
  -- will do
  exact (sphericalCompat_std Classical.ofNonempty).exists_attached
    (by simpa only [← Space.IsStd.eq_stdSpace V] using f.prop) (isEigenform hf hf_ne)

/-- If the isotypic space `x` on the standard definite space `V` holds a form `f ≠ 0`, then
`x.galRep` is attached to its Hecke polynomials. -/
lemma Isotypic.attached_galRep [Algebra E Ω] [Nonempty n] [V.IsStd] [WeilData E] (hf : f ∈ x.val)
    (hf_ne : f ≠ 0) : Attached x.heckePolyAt x.galRep :=
  attached_galRep_of_exists (Isotypic.exists_attached hf hf_ne)

end New.Patching

end

end GrhPort4

-- Lib.LocalGL.Iwahori.SortedExponents
section GrhPort5

/-!
# Sorted exponents at pro-p Iwahori level

Let `ρ` be a smooth representation of `GL_N(F)`, where `F` has compact ring of integers and a
uniformiser `ϖ` with `v ϖ = exp (-1)`. An exponent is sorted when the absolute values `‖θ i ϖ‖` of
its characters do not increase. This file shows that the characters of an exponent that is nonzero
on a suitable pro-p Iwahori fixed vector (see `New.IsExponent.exists_sorted`) can be reordered so
that it is sorted, and that for unitary `ρ` an eigenvector in a span of translates with
finite-dimensional pro-p Iwahori fixed part gives an exponent. Let `ρ` be unitary, and let the
vectors fixed by `New.proIwahori` in the span of the translates of any vector form a
finite-dimensional space. For such `ρ`, this file constructs eigenvectors with sorted characters. It
does so from a vector of parahoric type and from a vector with a nonzero projection along characters
of determinants.

## Main definitions and results

* `New.IsExponent.exists_sorted`: the characters of an exponent nonzero on a pro-p Iwahori fixed
  `τ`-eigenvector `x` of the integral torus, which permutations preserving `τ` scale, can be
  reordered so that the absolute values `‖θ i ϖ‖` do not increase.
* `New.IsIwahoriEigen.exists_isExponent`: in the unitary case an eigenvector in a span of translates
  with finite-dimensional pro-p Iwahori fixed part gives an exponent.
* `New.exists_sorted_isIwahoriEigen_of_diagGL_smul`, `New.exists_sorted_of_detChar`: eigenvectors
  with sorted characters, from a vector of parahoric type and from a vector with a nonzero
  projection along characters of determinants.

Notions from other files:
* `New.proIwahori`: The pro-p Iwahori subgroup I₁ of GL_n(𝒪): matrices that are upper triangular
  with ones on the diagonal modulo the maximal ideal.
* `New.dominantTorus`: Dominant elements of the diagonal torus: the `t` with `v (t i) ≤ v (t j)` for
  `i ≤ j`.
* `New.IsExponent`: `l (ρ(t) (mean of x over proIwahori)) = ξ(t) l(x)` for all dominant diagonal `t`
  and all `x`.
* `New.IsIwahoriEigen`: x is a nonzero vector fixed by the pro-p Iwahori subgroup I₁ with
  `U_t x = ξ(t) x` for all dominant t, where `U_t` is `ρ(t)` followed by the mean over I₁.
* `New.torusChar`: For characters θ_i of Fˣ, the character t ↦ ∏ θ_i(t_i) |t_i|^(N-1-i) of the
  diagonal torus.

## Relation to the literature

Known; see `Lib.LocalGL.Iwahori.SphericalExponents` for sources.
-/

/-!
## Sorting exponents, and sorted exponents from a parahoric type

The vector `x` is fixed by `New.proIwahori`, and the integral torus acts on it by `τ`. Every
permutation matrix whose permutation preserves the values of `τ` on units at each index acts on `x`
by a scalar. By the roots of an exponent for `torusChar θ` we mean the values `θ i ϖ`.

* `New.IsExponent.exists_sorted`: an exponent that is nonzero at `x` can be moved, along a
  permutation, to one whose roots `θ i ϖ` do not increase in absolute value.
* `New.IsIwahoriEigen.exists_isExponent`: for unitary `ρ`, an eigenvector of the operators
  `iwahoriHeckeHom ρ t` gives an exponent.
* `New.exists_sorted_isIwahoriEigen_of_diagGL_smul`: let `ρ` be unitary, and let the
  `New.proIwahori`-invariants in the span of the translates of `x` have finite dimension. Then a
  nonzero such `x` gives an exponent, and an eigenvector for a reordering of its characters sorted
  by the absolute values `‖θ i ϖ‖`.
-/

section SortedExponents

open Matrix WithZero Valued Equiv Module Units Pi Submodule ComplexOrder Submonoid.LocalizationMap
  Filter.Germ

namespace New

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ}
  {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ]
  {ϖ : Fˣ} {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} {x : ρ} {τ : (Fin N → Fˣ) → ℂ}

/-- If `j` is the successor of `i` in `Fin n`, then `i.rev` is the successor of `j.rev`. -/
theorem _root_.Fin.rev_val_eq_rev_val_add_one_of_covBy {n : ℕ} {i j : Fin n} (h : i ⋖ j) :
    i.rev.val = j.rev.val + 1 := by
  have h_succ : i.val + 1 = j.val := Nat.covBy_iff_add_one_eq.mp (Fin.covBy_iff.mp h)
  rw [Fin.val_rev, Fin.val_rev]
  omega

/-- Exchanging two neighbouring components of `θ` in `torusChar θ` amounts to exchanging the entries
of the argument, up to the factor `normAbsChar (t i / t j)`. Here `normAbsChar` is the absolute
value `|·|` whose powers occur in `torusChar θ t = ∏ i, θ i (t i) * |t i| ^ (N - 1 - i)`. -/
lemma torusChar_comp_swap [CompactSpace 𝒪[F]]
    (θ : Fin N → Fˣ →* ℂˣ) {i j : Fin N} (hcov : i ⋖ j) (t : Fin N → Fˣ) :
    torusChar (θ ∘ Equiv.swap i j) t =
      torusChar θ (t ∘ Equiv.swap i j) * normAbsChar (t i / t j) := by
  have hrev : i.rev.val = j.rev.val + 1 := Fin.rev_val_eq_rev_val_add_one_of_covBy hcov
  -- Both sides are characters of `t`, so it is enough to compare them on each `mulSingle a u`.
  -- The powers of `normAbsChar` in `torusChar` at `i` and `j` differ by one (`hrev`).
  ext
  induction t using mulSingle_induction with
  | one => simp
  | mul f g hf hg => simp [mul_comp, field, hf, hg]
  | mulSingle a u =>
    simp [field, mulSingle_comp_equiv, mulSingle_apply]
    grind [val_one, hcov.ne]

/-- A transvection moves past a diagonal matrix with its entry rescaled; if the rescaled
transvection lies in `proIwahori`, it is absorbed by the mean. -/
lemma transvectionGL_apply_diagGL_compactMean [CompactSpace 𝒪[F]]
    {a b : Fin N} {t : Fin N → Fˣ} {c : F} {z : ρ} {h : a ≠ b}
    (hc : transvectionGL h ((t b).val / (t a).val * c) ∈ proIwahori) :
    ρ (transvectionGL h c) (ρ (diagGL t) (compactMean ρ.ρ proIwahori z)) =
      ρ (diagGL t) (compactMean ρ.ρ proIwahori z) := by
  have h_comm : transvectionGL h c * diagGL t = diagGL t * transvectionGL h (t b / t a * c) := by
    ext
    simp [transvection, Matrix.one_apply]
    grind [ne_zero]
  rw [← Module.End.mul_apply, ← map_mul ρ.ρ, h_comm]
  simp [hc]

/-- After the exchange of two neighbours `i`, `j`, an exponent still satisfies its defining
identity, for the exchanged character, at the dominant `t` with `t i / t j` of order at most `1`. -/
lemma IsExponent.apply_permGL_swap_diagGL_compactMean [CompactSpace 𝒪[F]] {ξ : (Fin N → Fˣ) →* ℂˣ}
    (hl : IsExponent ρ ξ l)
    (hϖ : v ϖ.val = exp (-1)) {i j : Fin N} (hcov : i ⋖ j) {t : Fin N → Fˣ} (ht : t ∈ dominantTorus)
    (ht₁ : log (v (t j / t i).val) ≤ 1) (z : ρ) :
    l (ρ (permGL (Equiv.swap i j)) (ρ (diagGL t) (compactMean ρ.ρ proIwahori z))) =
      ξ (t ∘ Equiv.swap i j) * l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori z)) := by
  refine .trans ?_ (hl.apply_monomial_translate hϖ (compactMean_mem_levelSpace z)
    mem_proIwahori_iff_blockParahoric.mpr (swap i j) ?_)
  · -- `ρ (swap i j) ρ (diagGL t)` is `ρ (diagGL (t ∘ swap i j)) ρ (swap i j)`
    simp [diagGL_mul_permGL, Function.comp_def]
  · -- the order condition of `IsExponent.apply_monomial_translate` for `σ = swap i j`: only the
    -- pair `(i, j)` is reversed, and there the orders differ by at most one (`ht₁`)
    simp_all [dominantTorus, log_le_iff_le_exp, Monotone]
    grind

/-- The torus element with `ϖ` at the indices before `j` and `1` from `j` on. -/
private def stepTorus (ϖ : Fˣ) (j : Fin N) : Fin N → Fˣ := fun a ↦ if a < j then ϖ else 1

/-- For a uniformiser `ϖ`, `stepTorus ϖ j` is dominant: the order of its entries drops by one
from `j - 1` to `j` and nowhere else. -/
private lemma stepTorus_mem_dominantTorus (hϖ : v ϖ.val = exp (-1)) (j : Fin N) :
    stepTorus ϖ j ∈ dominantTorus := by
  simp +decide [dominantTorus, stepTorus, apply_ite, ite_apply, hϖ, Monotone]
  omega

omit [Valued F ℤᵐ⁰] in
/-- For `i < j`, exchanging the entries `i` and `j` of `stepTorus ϖ j` moves one factor `ϖ`
from the index `i` to the index `j`. -/
private lemma stepTorus_comp_swap {i j : Fin N} (hij : i < j) :
    stepTorus ϖ j ∘ Equiv.swap i j = stepTorus ϖ j * mulSingle j ϖ * mulSingle i ϖ⁻¹ := by
  ext
  simp [stepTorus, mulSingle_apply]
  grind

/-- Let `ϖ` be a uniformiser, `j = i + 1`, and `t` dominant with `v (t i) < v (t j)`. Then
`t / stepTorus ϖ j` is still dominant. -/
private lemma div_stepTorus_mem_dominantTorus (hϖ : v ϖ.val = exp (-1)) {i j : Fin N}
    (hcov : i ⋖ j) {t : Fin N → Fˣ} (ht : t ∈ dominantTorus) (h_lt : v (t i).val < v (t j).val) :
    t / stepTorus ϖ j ∈ dominantTorus := by
  -- In terms of the integers `log (v (t a))`: adding `1` to the entries before `j` keeps them
  -- monotone.
  simp [dominantTorus, stepTorus, ← log_le_log, ← log_lt_log, apply_ite, hϖ, Monotone]
    at ht h_lt hcov ⊢
  have h_from_j (b : Fin N) (hb : j ≤ b) : (v (t j).val).log ≤ (v (t b).val).log := ht hb
  have h_to_i (a : Fin N) (ha : a ≤ i) : (v (t a).val).log ≤ (v (t i).val).log := ht ha
  grind

variable [CompactSpace 𝒪[F]]

/-- Let `l` be an exponent and `j = i + 1`. On a vector `z` fixed by the transvections `1 + a E_ij`
with `a` integral, the form `l ∘ ρ (swap i j)` does not see the mean over `New.proIwahori`. -/
private lemma IsExponent.apply_permGL_swap_compactMean_of_forall_transvectionGL
    {ξ : (Fin N → Fˣ) →* ℂˣ} (hl : IsExponent ρ ξ l) {i j : Fin N} (hcov : i ⋖ j) {z : ρ}
    (hz : ∀ a : F, v a ≤ 1 → ρ (transvectionGL hcov.ne a) z = z) :
    l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori z)) =
      l (ρ (permGL (Equiv.swap i j)) z) := by
  -- Each `k ∈ proIwahori` is, up to a transvection that fixes `z`, conjugated into
  -- `proIwahori` by the swap.
  refine map_compactMean_of_factor hl.apply_proIwahori fun k hk ↦ ?_
  obtain ⟨c, hc⟩ : ∃ c : 𝒪[F], MulAut.conj (permGL (Equiv.swap i j))
      (k * transvectionGL hcov.ne c.val) ∈ proIwahori := exists_swap_conj_mem_proIwahori hcov hk
  have h_fix : ρ ((k * transvectionGL hcov.ne c.val)⁻¹ * k) z = z := by
    simp [hz _ c.prop, Representation.inv_apply_eq_iff]
  exact ⟨_, hc, h_fix⟩

/-- The quadratic relation at the vector `U_w z`, for `w = stepTorus ϖ j` and `j = i + 1`. Here
`U_w` is the mean over `New.proIwahori` followed by `ρ (diagGL w)`, and `q` is the order of the
residue field. Let `l` be an exponent for `ξ` that takes the value `κ` at the translates of `U_w z`
by the diagonal `d` with `-u⁻¹` at `i`, `u` at `j` and `1` elsewhere, for units `u`. Then
`q l (s (mean of U_w z)) = ξ (w ∘ swap i j) l (s (mean of z)) + (q - 1) κ`, with `s = ρ (swap i j)`.
-/
private lemma IsExponent.quadratic_relation_stepTorus {ξ : (Fin N → Fˣ) →* ℂˣ}
    (hl : IsExponent ρ ξ l) (hϖ : v ϖ.val = exp (-1)) {i j : Fin N} (hcov : i ⋖ j) (z : ρ) (κ : ℂ)
    (hκ : ∀ u : Fˣ, v u.val = 1 → letI d := mulSingle i (-u⁻¹) * mulSingle j u
      (∀ a : Fin N, v (d a).val = 1) →
        l (ρ (diagGL d) (ρ (diagGL (stepTorus ϖ j)) (compactMean ρ.ρ proIwahori z))) = κ) :
    Nat.card 𝓀[F] • l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori
        (ρ (diagGL (stepTorus ϖ j)) (compactMean ρ.ρ proIwahori z)))) =
      ξ (stepTorus ϖ j ∘ Equiv.swap i j) *
          l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori z)) +
        (Nat.card 𝓀[F] - 1) • κ := by
  have hij : i < j := hcov.lt
  -- The order of `w i / w j` is `1`, so `IsExponent.apply_permGL_swap_diagGL_compactMean` turns the
  -- first term on the right into `l (s (U_w z))`.
  have h_order : log (v (stepTorus ϖ j j / stepTorus ϖ j i).val) ≤ 1 := by
    simp [stepTorus, hij, hϖ]
  rw [← hl.apply_permGL_swap_diagGL_compactMean hϖ hcov (stepTorus_mem_dominantTorus hϖ j) h_order
    z]
  -- The transvections `1 + c E_ji` with `c` integral fix `U_w z`.
  have h_fix (c : F) (hc : v c ≤ 1) :
      ρ (transvectionGL hcov.ne' c) (ρ (diagGL (stepTorus ϖ j)) (compactMean ρ.ρ proIwahori z)) =
        ρ (diagGL (stepTorus ϖ j)) (compactMean ρ.ρ proIwahori z) := by
    -- the rescaled entry is `ϖ c`, of valuation less than `1`
    have h_small : v ((stepTorus ϖ j i).val / (stepTorus ϖ j j).val * c) < 1 := by
      have h_lt : exp (-1 : ℤ) * v c < 1 :=
        (mul_le_of_le_one_right' hc).trans_lt (exp_lt_exp.2 neg_one_lt_zero)
      simpa [stepTorus, hij, hϖ] using h_lt
    exact transvectionGL_apply_diagGL_compactMean
      (transvectionGL_mem_proIwahori hcov.ne' (.inl h_small))
  exact quadratic_relation hcov κ hl.apply_proIwahori h_fix fun u hu ↦
    hκ u hu (v_mulSingle_neg_inv_mul_mulSingle_eq_one hu)

/-- Let `l` be an exponent for `torusChar θ`, let `j = i + 1` and let `z` lie in the kernel of
`l`. Then the form `l ∘ ρ (swap i j) ∘ (mean over New.proIwahori)` is an eigenform at `z` of
the operator `U_t` (the mean followed by `ρ (diagGL t)`) for dominant `t`, with the exchanged
character `torusChar (θ ∘ swap i j)`. -/
private lemma IsExponent.swap_compactMean_apply_diagGL_of_apply_eq_zero
    (hl : IsExponent ρ (torusChar θ) l) (hϖ : v ϖ.val = exp (-1)) {i j : Fin N} (hcov : i ⋖ j)
    {t : Fin N → Fˣ} (ht : t ∈ dominantTorus) {z : ρ} (hz : l z = 0) :
    l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori
        (ρ (diagGL t) (compactMean ρ.ρ proIwahori z)))) =
      torusChar (θ ∘ Equiv.swap i j) t *
        l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori z)) := by
  -- Induction on the order of `t i / t j`. At order `0` the mean drops out; each step splits off
  -- one factor `w = stepTorus ϖ j`, for which the quadratic relation gives the eigenvalue.
  have hij : i < j := hcov.lt
  let l_mean : ρ →ₗ[ℂ] ℂ := l ∘ₗ ρ (permGL (Equiv.swap i j)) ∘ₗ compactMean ρ.ρ proIwahori
  let U (t : Fin N → Fˣ) : Module.End ℂ ρ := ρ (diagGL t) * compactMean ρ.ρ proIwahori
  let w : Fin N → Fˣ := stepTorus ϖ j
  have hw : w ∈ dominantTorus := stepTorus_mem_dominantTorus hϖ j
  show l_mean (U t z) = torusChar (θ ∘ Equiv.swap i j) t * l_mean z
  induction h_gap : (v (t j / t i).val).log.toNat generalizing t z with
  | zero =>
    -- Order `0`: `t i` and `t j` have the same valuation, so the transvections at `(i, j)` fix
    -- `U_t z` and the mean drops out.
    have h_v_eq : v (t i).val = v (t j).val := by simpa [(ht hij.le).ge_iff_eq] using h_gap
    have h_fix (c : F) (hc : v c ≤ 1) : ρ (transvectionGL hcov.ne c) (U t z) = U t z :=
      transvectionGL_apply_diagGL_compactMean
        (by simp [h_v_eq, hc, hij, transvectionGL_mem_proIwahori])
    calc l_mean (U t z) = l (ρ (permGL (Equiv.swap i j)) (U t z)) :=
          hl.apply_permGL_swap_compactMean_of_forall_transvectionGL hcov h_fix
      _ = torusChar θ (t ∘ Equiv.swap i j) * l_mean z :=
          hl.apply_permGL_swap_diagGL_compactMean hϖ hcov ht (by simp [h_v_eq]) z
      _ = _ := by simp [torusChar_comp_swap θ hcov t, normAbsChar, h_v_eq]
  | succ m ih =>
    -- Split off one factor `w`: `t / w` is still dominant, and the order drops by one.
    have h_log : log (v (t j).val) - log (v (t i).val) = m + 1 := by
      rw [← log_div (by simp) (by simp), ← map_div₀, ← val_div_eq_div_val]
      omega
    have htw : t / w ∈ dominantTorus := div_stepTorus_mem_dominantTorus hϖ hcov ht <|
      (log_lt_log (by simp) (by simp)).mp (by omega)
    have h_gap' : (v ((t / w) j / (t / w) i).val).log.toNat = m := by
      simp [w, stepTorus, hϖ, hij]
      omega
    have hl_Uw : l (U w z) = 0 := by simp [U, hl hw, hz]
    have h_eig_w : l_mean (U w z) = torusChar (θ ∘ Equiv.swap i j) w * l_mean z := by
      -- the quadratic relation with `κ = 0`: `l` vanishes at the diagonal translates of `U_w z`
      have h_quad : Nat.card 𝓀[F] • l_mean (U w z) =
          torusChar θ (w ∘ Equiv.swap i j) * l_mean z + (Nat.card 𝓀[F] - 1) • 0 :=
        hl.quadratic_relation_stepTorus hϖ hcov z 0 fun u _ hd ↦
          (hl.apply_diagGL_unit hd (U w z)).trans (by rw [hl_Uw, mul_zero])
      simpa [torusChar_comp_swap θ hcov w, w, stepTorus, field, hϖ, hij, eq_div_iff, NeZero.ne,
        mul_comm, normAbsChar] using h_quad
    -- `U_t` is `U_{t / w}` after `U_w`
    calc l_mean (U t z) = l_mean (U (t / w) (U w z)) := by
          simp only [l_mean, U, LinearMap.comp_apply, Module.End.mul_apply, div_mul_cancel,
            compactMean_diagGL_compactMean_diagGL htw hw (compactMean_mem_levelSpace z)]
      _ = torusChar (θ ∘ Equiv.swap i j) (t / w) * l_mean (U w z) := ih htw hl_Uw h_gap'
      _ = torusChar (θ ∘ Equiv.swap i j) t * l_mean z := by simp [h_eig_w, field]

/-- Let `l` be an exponent for `ξ`, and let each integral diagonal matrix `diagGL t` act on `x` by
the scalar `τ t`. For an index `b`, a unit `ε` and a permutation `σ'`, either `ξ` at `mulSingle b ε`
equals `τ` at `mulSingle (σ' b) ε`, or `l` vanishes at `ρ (permGL σ'⁻¹) x`. -/
private lemma IsExponent.apply_mulSingle_eq_or_apply_permGL_inv_eq_zero
    {ξ : (Fin N → Fˣ) →* ℂˣ} (hl : IsExponent ρ ξ l)
    (hτ : ∀ t : Fin N → Fˣ, diagGL t ∈ intGL (Fin N) 𝒪[F] → ρ (diagGL t) x = τ t • x)
    (b : Fin N) {ε : Fˣ} (hε : v ε.val = 1) (σ' : Perm (Fin N)) :
    (ξ (mulSingle b ε) : ℂ) = τ (mulSingle (σ' b) ε) ∨ l (ρ (permGL σ'⁻¹) x) = 0 := by
  -- Move the diagonal unit past `permGL σ'⁻¹`; compare `IsExponent.apply_diagGL_unit` with `hτ`.
  have h_comm : l (ρ (diagGL (mulSingle b ε) * permGL σ'⁻¹) x) =
      l (ρ (permGL σ'⁻¹ * diagGL (mulSingle b ε ∘ ⇑σ'⁻¹)) x) := by rw [diagGL_mul_permGL]
  simpa [apply_ite, hl.apply_diagGL_unit, hε, hτ, mulSingle_apply, mulSingle_comp_equiv,
    diagGL_mem_intGL] using h_comm

/-- Let `l` be an exponent for `ξ`, let `j = i + 1`, let `x` be fixed by `New.proIwahori`, and put
`y = ρ (permGL (σ * swap i j)⁻¹) x`. If `l` vanishes at `y` but not at `ρ (swap i j) y`, then
`l ∘ ρ (swap i j)` does not vanish at the mean of `y` over `New.proIwahori`. -/
private lemma IsExponent.apply_permGL_swap_compactMean_ne_zero {ξ : (Fin N → Fˣ) →* ℂˣ}
    (hl : IsExponent ρ ξ l) (hx : x ∈ levelSpace ρ.ρ proIwahori) {σ : Perm (Fin N)}
    {i j : Fin N} (hcov : i ⋖ j) (hl_y : l (ρ (permGL (σ * Equiv.swap i j)⁻¹) x) = 0)
    (hl_swap_y : l (ρ (permGL (Equiv.swap i j)) (ρ (permGL (σ * Equiv.swap i j)⁻¹) x)) ≠ 0) :
    l (ρ (permGL (Equiv.swap i j))
      (compactMean ρ.ρ proIwahori (ρ (permGL (σ * Equiv.swap i j)⁻¹) x))) ≠ 0 := by
  -- If `σ * swap i j` keeps `i` before `j`, the transvections at `(i, j)` fix `y` and the mean
  -- drops out. Otherwise the quadratic relation, with `κ = 0` by `hl_y`, gives
  -- `q l (s (mean of y)) = l (s y)` with `s = ρ (swap i j)`.
  set y : ρ := ρ (permGL (σ * Equiv.swap i j)⁻¹) x
  obtain h_lt | h_gt := ((σ * Equiv.swap i j).injective.ne hcov.ne).lt_or_gt
  · rwa [hl.apply_permGL_swap_compactMean_of_forall_transvectionGL hcov
      (transvectionGL_apply_permGL_inv hx h_lt)]
  · have h_diag (u : Fˣ) (hu : v u.val = 1) :
        l (ρ (diagGL (mulSingle i (-u⁻¹) * mulSingle j u)) y) = 0 := by
      rw [hl.apply_diagGL_unit (v_mulSingle_neg_inv_mul_mulSingle_eq_one hu), hl_y, mul_zero]
    have h_quad : Nat.card 𝓀[F] • l (ρ (permGL (Equiv.swap i j)) (compactMean ρ.ρ proIwahori y)) =
        l (ρ (permGL (Equiv.swap i j)) y) + (Nat.card 𝓀[F] - 1) • (0 : ℂ) :=
      quadratic_relation hcov 0 hl.apply_proIwahori (transvectionGL_apply_permGL_inv hx h_gt) h_diag
    have h_rhs_ne : l (ρ (permGL (Equiv.swap i j)) y) + (Nat.card 𝓀[F] - 1) • (0 : ℂ) ≠ 0 := by
      simpa using hl_swap_y
    exact right_ne_zero_of_smul (h_quad.trans_ne h_rhs_ne)

attribute [-simp] WithZero.inv_exp
attribute [local simp] WithZero.exp_neg

/-- Sorting an exponent. Let `ϖ` be a uniformiser, let `x` be fixed by `New.proIwahori` (`hx`), let
the integral torus act on `x` by `τ` (`hτ`), and let every permutation matrix whose permutation
preserves `τ` on units act on `x` by a scalar (`hP`). Let `l` be an exponent for `torusChar θ` with
`l x ≠ 0`. Here an exponent (`IsExponent`) for `ξ` is a form with
`l (ρ t (mean of y over I₁)) = ξ t * l y` for dominant diagonal `t`, and `torusChar θ t = ∏ i, θ i
(t i) * |t i| ^ (N - 1 - i)`. Then there is a permutation `σ` such that (a) some exponent for
`torusChar (θ ∘ σ)` is nonzero at `ρ (permGL σ⁻¹) x`, and (b) `‖θ (σ i) ϖ‖` does not increase in
`i`.

A special case of the Bernstein–Zelevinsky results on cuspidal exponents: a torus exponent nonzero
on a pro-p-Iwahori-fixed vector with a type can be permuted so that |θ_i(ϖ)| is non-increasing. -/
lemma IsExponent.exists_sorted (hϖ : v ϖ.val = exp (-1)) (hx : x ∈ levelSpace ρ.ρ proIwahori)
    (hτ : ∀ t : Fin N → Fˣ, diagGL t ∈ intGL (Fin N) 𝒪[F] → ρ (diagGL t) x = τ t • x)
    (hP : ∀ σ : Perm (Fin N),
      (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → τ (mulSingle i ε) = τ (mulSingle (σ i) ε)) →
      ∃ c : ℂ, ρ (permGL σ) x = c • x)
    (hl : IsExponent ρ (torusChar θ) l) (hlx : l x ≠ 0) :
    ∃ σ : Perm (Fin N),
      (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar (θ ∘ σ)) l ∧ l (ρ (permGL σ⁻¹) x) ≠ 0) ∧
      Antitone ((fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∘ σ) := by
  -- By bubble sort (`exists_antitone_of_swap`) it is enough to exchange two neighbours `i` and
  -- `j = i + 1` whose roots are out of order. Let `s` be `l` after the exchange and `S` its mean.
  -- On the kernel of `l`, `S` is an eigenform for the exchanged character, so `S ∘ (U w - ξ w)`
  -- is an exponent for it; were it zero at the permuted vector `y`, the roots would be in order.
  refine exists_antitone_of_swap _ _ ⟨1, l, hl, by simpa⟩ ?_
  rintro σ i j hcov hf ⟨l, hl, hl_ne⟩
  have hij : i < j := hcov.lt
  have hne : i ≠ j := hcov.ne
  have hrev : i.rev.val = j.rev.val + 1 := Fin.rev_val_eq_rev_val_add_one_of_covBy hcov
  let π : Perm (Fin N) := σ * swap i j
  set y : ρ := ρ (permGL π⁻¹) x
  set ξ : (Fin N → Fˣ) →* ℂˣ := torusChar (θ ∘ σ)
  have χ_eq (t : Fin N → Fˣ) : torusChar (θ ∘ π) t = ξ (t ∘ swap i j) * normAbsChar (t i / t j) :=
    torusChar_comp_swap (θ ∘ σ) hcov t
  let s : ρ →ₗ[ℂ] ℂ := l ∘ₗ ρ (permGL (swap i j))
  -- (`swap_inv` is kept out so that `(swap i j)⁻¹` cancels against `swap i j`)
  have hsy : s y ≠ 0 := by simpa [y, π, s, -swap_inv]
  let S : ρ →ₗ[ℂ] ℂ := s ∘ₗ compactMean ρ.ρ proIwahori
  -- `U t` takes the mean first and then applies `ρ (diagGL t)`, as in `IsExponent`
  let U (t : Fin N → Fˣ) : Module.End ℂ ρ := ρ (diagGL t) * compactMean ρ.ρ proIwahori
  -- the dominant element whose order drops by one from `i` to `j` and nowhere else
  let w : Fin N → Fˣ := stepTorus ϖ j
  have hw : w ∈ dominantTorus := stepTorus_mem_dominantTorus hϖ j
  have w_swap : w ∘ swap i j = w * mulSingle j ϖ * mulSingle i ϖ⁻¹ := stepTorus_comp_swap hij
  -- The mean drops out on vectors fixed by the transvections at `(i, j)`.
  have S_eq {z : ρ} (hz : ∀ a : F, v a ≤ 1 → ρ (transvectionGL hne a) z = z) : S z = s z :=
    hl.apply_permGL_swap_compactMean_of_forall_transvectionGL hcov hz
  -- On the kernel of `l`, `S` is an eigenform for `torusChar (θ ∘ π)`.
  have S_U (t : Fin N → Fˣ) (ht : t ∈ dominantTorus) (z : ρ) (hz : l z = 0) :
      S (U t z) = torusChar (θ ∘ π) t * S z :=
    hl.swap_compactMean_apply_diagGL_of_apply_eq_zero hϖ hcov ht hz
  let q : ℕ := Nat.card 𝓀[F]
  refine ⟨S ∘ₗ (U w - (ξ w : ℂ) • 1), fun d hd z ↦ ?_, fun h_zero ↦ ?_⟩
  · -- `U w - ξ w` maps every vector into the kernel of `l`
    have h_ker : l ((U w - (ξ w : ℂ) • 1) z) = 0 := by simp [U, hl hw]
    refine .trans ?_ (S_U d hd _ h_ker)
    simp [S, U, compactMean_diagGL_compactMean_diagGL, mul_comm, hd, hw]
  replace h_zero : S (U w y) = ξ w * S y := by simpa [sub_eq_zero] using h_zero
  -- The exchange of `σ i` and `σ j` preserves `τ` on units, so it acts on `x` by a scalar (`hP`):
  -- otherwise `l y = 0`, and the two roots would be equal.
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ρ (permGL (swap (σ i) (σ j))) x = c • x := by
    refine hP _ fun a ε hε ↦ by_contra fun hτ_ne ↦ ?_
    -- `ξ` agrees with `τ` moved along `σ`, as `l` is nonzero there, hence not along `π`
    have hξ : ξ (mulSingle (σ⁻¹ a) ε) = τ (mulSingle a ε) := by
      simpa using
        (hl.apply_mulSingle_eq_or_apply_permGL_inv_eq_zero hτ (σ⁻¹ a) hε σ).resolve_right hl_ne
    have hly : l y = 0 :=
      (hl.apply_mulSingle_eq_or_apply_permGL_inv_eq_zero hτ (σ⁻¹ a) hε π).resolve_left <| by
        rw [hξ]
        simpa [π, mul_swap_eq_swap_mul] using hτ_ne
    have hSy : S y ≠ 0 := hl.apply_permGL_swap_compactMean_ne_zero hx hcov hly hsy
    -- `S_U` and `h_zero` both evaluate `S (U w y)`
    have h_eq : (θ (σ j) ϖ : ℂ) = θ (σ i) ϖ := by
      -- (`Fin.val_rev` is kept out so that `hrev` applies to `i.rev`)
      simpa [χ_eq, ξ, w, w_swap, stepTorus, hϖ, hij, hrev, hSy, field, pow_succ, mul_assoc,
        NeZero.ne, -Fin.val_rev] using (S_U w hw y hly).symm.trans h_zero
    simp [h_eq] at hf
  -- Hence `y` is also a multiple of `ρ (permGL σ⁻¹) x`, so both transvections at `i`, `j` fix it.
  have tv_y {a b : Fin N} (hab : σ a < σ b ∨ π a < π b) (h : a ≠ b) (d : F) (hd : v d ≤ 1) :
      ρ (transvectionGL h d) y = y := by
    obtain hab | hab := hab
    · -- (`map_inv` is kept out so that `ρ (permGL σ⁻¹)` stays in the form of the lemma)
      simp [y, π, mul_swap_eq_swap_mul σ, -map_inv, transvectionGL_apply_permGL_inv hx hab, hc, hd]
    · exact transvectionGL_apply_permGL_inv hx hab d hd
  -- By `swap_mul_transvectionGL`, `l (ρ d (U w y)) = ξ w * s y` for the torus elements `d` of the
  -- quadratic relation.
  have hκ : ∀ u : Fˣ, v u.val = 1 → letI d := mulSingle i (-u⁻¹) * mulSingle j u
      (∀ a : Fin N, v (d a).val = 1) → l (ρ (diagGL d) (U w y)) = ξ w * s y := fun u hu hd ↦ by
    have h_fact : l (ρ (permGL (swap i j) * transvectionGL hne u.val) y) =
        l (ρ (transvectionGL hne u.val⁻¹ * diagGL (mulSingle i (-u⁻¹) * mulSingle j u) *
          transvectionGL hne.symm u.val⁻¹) y) := by rw [swap_mul_transvectionGL]
    simpa [hl.apply_diagGL_unit, apply_ite, U, s, hl hw, field, π, hne.symm, hl.apply_proIwahori,
      hu, hd, tv_y, hij, hne, mulSingle_apply, transvectionGL_mem_proIwahori] using h_fact.symm
  have h_quad : q • S (U w y) = ξ (w ∘ swap i j) * S y + (q - 1) • (ξ w * s y) :=
    hl.quadratic_relation_stepTorus hϖ hcov y (ξ w * s y) hκ
  -- With `h_zero` this reads `q * a = q * b + (q - 1) * a` for the roots `a` at `i` and `b` at `j`
  -- up to a common factor, so `a = q * b`, against `‖a‖ < ‖b‖`.
  have h_root : (θ (σ i) ϖ : ℂ) = q * θ (σ j) ϖ := by
    -- (`Fin.val_rev` is kept out so that `hrev` applies to `i.rev`)
    simpa [S_eq (tv_y _ hne), hne, h_zero, χ_eq, w_swap, w, stepTorus, hij, hrev, hsy, π, ξ, q, hϖ,
      field, pow_succ, ← sub_eq_iff_eq_add, -Fin.val_rev, normAbsChar] using h_quad
  simp [NeZero.ne, h_root, q] at hf

/-- Let `x` be fixed by `New.proIwahori`, let `l` be an exponent for `torusChar θ` that vanishes at
every permuted vector `ρ (permGL σ) x`, and let `s` be strictly dominant. Then for every `z` in the
span of the translates of `x`, `l` vanishes at `ρ (diagGL (s ^ n)) z` for all large `n`. -/
private lemma IsExponent.eventually_apply_diagGL_pow_eq_zero (hl : IsExponent ρ (torusChar θ) l)
    (hϖ : v ϖ.val = exp (-1)) (hx : x ∈ levelSpace ρ.ρ proIwahori) {s : Fin N → Fˣ}
    (hs : StrictMono fun i : Fin N ↦ v (s i).val)
    (h_perm : ∀ σ : Perm (Fin N), l (ρ (permGL σ) x) = 0) {z : ρ} (hz : z ∈ cyclicSpan ρ.ρ x) :
    ∀ᶠ n : ℕ in Filter.atTop, l (ρ (diagGL (s ^ n)) z) = 0 := by
  induction hz using span_induction with
  | zero => simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    filter_upwards [h₁, h₂] with n h₁n h₂n using by rw [map_add, map_add, h₁n, h₂n, add_zero]
  | smul a z _ h => filter_upwards [h] with n hn using by rw [map_smul, map_smul, hn, smul_zero]
  | mem z hz_mem =>
    -- Write `g = u t σ k` with `u` unitriangular and `k ∈ proIwahori`. For large `n`, `s ^ n`
    -- conjugates `u` into `proIwahori` and `s ^ n * t` is dominant.
    obtain ⟨g, rfl⟩ := hz_mem
    obtain ⟨u, hu, ⟨t, σ, hk⟩, -⟩ := exists_iwasawa_bruhat g
    have iwasawa : ρ g x = ρ u (ρ (diagGL t) (ρ (permGL σ) x)) := by
      simpa [Representation.inv_apply_eq_iff] using hx ⟨_, hk⟩
    filter_upwards [eventually_v_mul_pow_le_one hs u,
      eventually_pow_mul_mem_dominantTorus hs t] with n h_small h_dom
    have conj_mem : MulAut.conj (diagGL (s ^ n)) u ∈ proIwahori := by
      -- (`map_pow` is kept out here and below: it would turn `diagGL (s ^ n)` into a power of
      -- operators, a form that the lemmas used are not stated for)
      simp_all [mem_proIwahori_iff_of_unitriangular, diagGL, field, -map_pow, Matrix.one_apply]
    calc l (ρ (diagGL (s ^ n)) (ρ g x))
        = l (ρ (MulAut.conj (diagGL (s ^ n)) u) (ρ (diagGL (s ^ n * t) * permGL σ) x)) := by
          simp [iwasawa, -map_pow]
      _ = l (ρ (diagGL (s ^ n * t) * permGL σ) x) := hl.apply_proIwahori _ conj_mem _
      _ = torusChar θ (s ^ n * t) * l (ρ (permGL σ) x) :=
        hl.apply_monomial_translate hϖ hx mem_proIwahori_iff_blockParahoric.2 σ
          fun a b hab ↦ .inl (h_dom hab.le)
      _ = 0 := by rw [h_perm, mul_zero]

omit [CompactSpace 𝒪[F]] in
/-- Let `s` be strictly dominant. Every torus element `t` becomes dominant when multiplied by a
power of `s`: `t * s ^ k` is dominant for some `k`, in the form that
`MonoidHom.toLocalizationMap` asks for. -/
private lemma exists_mul_powers_eq_of_strictMono {s : Fin N → Fˣ}
    (hs : StrictMono fun i : Fin N ↦ v (s i).val) (t : Fin N → Fˣ) :
    ∃ p : dominantTorus (n := Fin N) (F := F) ×
        Submonoid.powers (⟨s, hs.monotone⟩ : dominantTorus),
      t * (p.2.val : Fin N → Fˣ) = (p.1 : Fin N → Fˣ) := by
  obtain ⟨k, hk⟩ := (eventually_pow_mul_mem_dominantTorus hs t).exists
  exact ⟨(⟨s ^ k * t, hk⟩, ⟨⟨s, hs.monotone⟩ ^ k, k, rfl⟩), mul_comm t (s ^ k)⟩

/-- An eigenvector gives an exponent. Let `ρ` be a smooth representation of `GL_N(F)` with a
positive definite invariant form `B` (`hB`), and suppose the I₁-invariants (`New.proIwahori`) in the
span of the translates of `x` are finite-dimensional. If this span contains a non-zero I₁-fixed `y`
with `U_t y = ξ(t) y` for all dominant `t` (`U_t` = mean over I₁ after `ρ (diagGL t)`), then it
contains a `w` with `B w w ≠ 0` such that `B w` is an exponent for `ξ`, i.e.
`B w (ρ(t) (mean of z over I₁)) = ξ(t) B w z` for all `z` and dominant `t`; as `B` is positive
definite, `B w w ≠ 0` says `w ≠ 0`. -/
lemma IsIwahoriEigen.exists_isExponent {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} (hB : IsUnitary ρ.ρ B)
    [Module.Finite ℂ ((cyclicSpan ρ.ρ x).submoduleOf (levelSpace ρ.ρ proIwahori))]
    {ξ : (Fin N → Fˣ) →* ℂˣ} {y : ρ} (h_eig : IsIwahoriEigen ρ ξ y) (hy : y ∈ cyclicSpan ρ.ρ x) :
    ∃ w ∈ cyclicSpan ρ.ρ x, B w w ≠ 0 ∧ IsExponent ρ ξ (B w) := by
  -- The forms `B w`, `w` a fixed vector in `cyclicSpan ρ.ρ x`, make a finite-dimensional space `S`
  -- of forms on the fixed vectors, stable under the duals of the commuting `iwahoriHeckeHom ρ t`.
  -- Evaluation at `y` is a nonzero `ξ`-eigenfunctional on `S`, so `S` contains a `ξ`-eigenform
  -- (`exists_eigenvector_of_functional`).
  obtain ⟨hy₀, hy_fix, hy_eig⟩ := h_eig
  have hB_pos : ∀ z : ρ, z ≠ 0 → 0 < B z z := hB.1
  let W : Submodule ℂ ρ := levelSpace ρ.ρ proIwahori
  let S : Submodule ℂ (Dual ℂ W) := ((cyclicSpan ρ.ρ x).submoduleOf W).map (B.domRestrict₁₂ W W)
  have h_stable (t : dominantTorus) : ∀ φ ∈ S, (iwahoriHeckeHom ρ t).dualMap φ ∈ S := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨⟨_, compactMean_mem_levelSpace _⟩, compactMean_mem_cyclicSpan (diagGL t)⁻¹ hw, ?_⟩
    ext
    simp [hB.adjoint_eq_inv, hB.compactMean_adjoint, ← hB.compactMean_adjoint w, iwahoriHeckeHom,
      LinearMap.domRestrict₁₂_apply]
  let ev : Dual ℂ W →ₗ[ℂ] ℂ := .applyₗ ⟨y, hy_fix⟩
  have ev_ne : ¬S ≤ ev.ker := fun h ↦ (hB_pos y hy₀).ne' (h ⟨⟨y, hy_fix⟩, hy, rfl⟩)
  have ev_eig (t : dominantTorus) (φ : Dual ℂ W) :
      ev ((iwahoriHeckeHom ρ t).dualMap φ) = ξ t * ev φ := by
    have h_U : iwahoriHeckeHom ρ t ⟨y, hy_fix⟩ = (ξ t : ℂ) • ⟨y, hy_fix⟩ :=
      Subtype.ext (hy_eig _ t.prop)
    show φ (iwahoriHeckeHom ρ t ⟨y, hy_fix⟩) = ξ t * φ ⟨y, hy_fix⟩
    rw [h_U, map_smul, _root_.smul_eq_mul]
  -- the operators `iwahoriHeckeHom ρ t` commute, and so do their duals
  have h_comm (s t : dominantTorus) (φ : Dual ℂ W) (_ : φ ∈ S) :
      (iwahoriHeckeHom ρ s).dualMap ((iwahoriHeckeHom ρ t).dualMap φ) =
        (iwahoriHeckeHom ρ t).dualMap ((iwahoriHeckeHom ρ s).dualMap φ) := by
    ext z
    simp only [LinearMap.dualMap_apply]
    simp only [← End.mul_apply, ← map_mul, mul_comm]
  obtain ⟨_, ⟨w, hw, rfl⟩, hw₀, hw_eig⟩ :=
    exists_eigenvector_of_functional _ h_stable h_comm ev ev_ne ev_eig
  have hw_ne : (w : ρ) ≠ 0 := fun h ↦ by simp_all
  refine ⟨w, hw, (hB_pos w hw_ne).ne', fun t ht z ↦ ?_⟩
  simpa [← hB.compactMean_adjoint, iwahoriHeckeHom, LinearMap.domRestrict₁₂_apply] using
    LinearMap.congr_fun (hw_eig ⟨t, ht⟩) ⟨_, compactMean_mem_levelSpace z⟩

/-- Let `ρ` be unitary (`hB`), `ϖ` a uniformiser, and `x ≠ 0` fixed by `New.proIwahori`, where the
span of the translates of `x` has finite-dimensional `proIwahori`-invariants. Let the integral torus
act on `x` by `τ` (`hτ`), and let each permutation matrix whose permutation preserves `τ` on units
act on `x` by a scalar (`hP`). Then some `θ` has (a) an exponent for `torusChar θ` nonzero at `x`,
that is, a form `l` with `l (ρ t (mean of y over I₁)) = torusChar θ t * l y` for dominant diagonal
`t`; (b) `θ i ε = τ (mulSingle i ε)` for units `ε`; (c) a `σ` with `‖θ (σ i) ϖ‖` not increasing, and
a nonzero `I₁`-fixed `y` in the span of translates of `x` with
`(mean over I₁) (ρ t y) = torusChar (θ ∘ σ) t • y` for dominant `t`. -/
lemma exists_sorted_isIwahoriEigen_of_diagGL_smul (hϖ : v ϖ.val = exp (-1))
    (hx : x ∈ levelSpace ρ.ρ proIwahori)
    (hτ : ∀ t : Fin N → Fˣ, diagGL t ∈ intGL (Fin N) 𝒪[F] → ρ (diagGL t) x = τ t • x)
    (hP : ∀ σ : Perm (Fin N),
      (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → τ (mulSingle i ε) = τ (mulSingle (σ i) ε)) →
      ∃ c : ℂ, ρ (permGL σ) x = c • x)
    {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} (hB : IsUnitary ρ.ρ B)
    [Module.Finite ℂ ((cyclicSpan ρ.ρ x).submoduleOf (levelSpace ρ.ρ proIwahori))] (hx_ne : x ≠ 0) :
    ∃ θ : Fin N → Fˣ →* ℂˣ,
      (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar θ) l ∧ l x ≠ 0) ∧
      (∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → θ i ε = τ (mulSingle i ε)) ∧
      ∃ σ : Perm (Fin N), Antitone ((fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∘ σ) ∧
        ∃ y ∈ cyclicSpan ρ.ρ x, IsIwahoriEigen ρ (torusChar (θ ∘ σ)) y := by
  -- A common eigenvector of the `U_t` in `cyclicSpan ρ.ρ x` on which diagonal units act through `τ`
  -- gives a character `torusChar θ` and an exponent `B w`, which is not zero at `x`. Sort it by
  -- `IsExponent.exists_sorted`; the sorted eigenform gives an eigenvector for the sorted character.
  -- `s` is strictly dominant and `iwahoriHeckeHom ρ s` is injective
  obtain ⟨s, hs, hs_inj⟩ := exists_iwahoriHeckeHom_injective ρ hϖ
  let C : Submodule ℂ (levelSpace ρ.ρ proIwahori) :=
    (cyclicSpan ρ.ρ x).submoduleOf (levelSpace ρ.ρ proIwahori)
  have stable (t : dominantTorus) : C ∈ (iwahoriHeckeHom ρ t).invtSubmodule :=
    fun _ ↦ compactMean_mem_cyclicSpan _
  -- the fixed vectors on which each `mulSingle i ε`, `ε` a unit, acts by its value under `τ`
  have h_dom (i : Fin N) (ε : Fˣ) (h : v ε.val = 1) : mulSingle i ε ∈ dominantTorus := by
    simp [dominantTorus, apply_ite, h, Monotone, mulSingle_apply]
  let E : Submodule ℂ (levelSpace ρ.ρ proIwahori) := ⨅ (i : Fin N) (ε : Fˣ) (h : v ε.val = 1),
    (iwahoriHeckeHom ρ ⟨mulSingle i ε, h_dom i ε h⟩).eigenspace (τ (mulSingle i ε))
  have hxE : ⟨x, hx⟩ ∈ E := by
    aesop (add simp [iwahoriHeckeHom, apply_ite]) (add simp [mulSingle_apply, diagGL_mem_intGL])
  have stable_E (t : dominantTorus) (y : levelSpace ρ.ρ proIwahori) (hy : y ∈ E) :
      iwahoriHeckeHom ρ t y ∈ E := by
    simp only [E, Submodule.mem_iInf, End.mem_eigenspace_iff] at hy ⊢
    intro i ε hε
    rw [← End.mul_apply, ← map_mul, mul_comm, map_mul, End.mul_apply, hy i ε hε, map_smul]
  have hx_mem : (⟨x, hx⟩ : levelSpace ρ.ρ proIwahori) ∈ C ⊓ E := ⟨self_mem_cyclicSpan, hxE⟩
  obtain ⟨χ, y, ⟨hy, hyE⟩, y_ne, hy_eigen⟩ := exists_eigencharacter (S := C ⊓ E) (iwahoriHeckeHom ρ)
    (fun t y ⟨hy_C, hy_E⟩ ↦ ⟨stable t hy_C, stable_E t y hy_E⟩)
    fun h ↦ hx_ne (congrArg Subtype.val (h hx_mem))
  -- the torus is the localisation of `dominantTorus` away from `s`, and `χ s ≠ 0`, so `χ` extends
  -- to it
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin N → Fˣ →* ℂˣ,
      ∀ t : dominantTorus, χ t = torusChar θ (t : Fin N → Fˣ) := by
    let loc : AwayMap (⟨s, hs.monotone⟩ : dominantTorus) (Fin N → Fˣ) :=
      dominantTorus.subtype.toLocalizationMap (fun _ ↦ Group.isUnit _)
        (exists_mul_powers_eq_of_strictMono hs) (by simp)
    have hχs : IsUnit (χ ⟨s, hs.monotone⟩) := by simpa [hy_eigen, y_ne] using hs_inj.ne y_ne
    refine ⟨torusChar.symm (AwayMap.lift _ loc hχs).toHomUnits, fun t ↦ ?_⟩
    rw [apply_symm_apply]
    exact (AwayMap.lift_eq _ loc hχs t).symm
  have hθτ (i : Fin N) (ε : Fˣ) (hε : v ε.val = 1) : θ i ε = τ (mulSingle i ε) := by
    simp +contextual [E, smul_left_inj, hy_eigen, hθ, y_ne, normAbsChar] at hyE
    exact hyE i ε hε
  have y_eig : IsIwahoriEigen ρ (torusChar θ) (y : ρ) := by
    refine ⟨by simpa using y_ne, y.prop, fun t ht ↦ ?_⟩
    rw [← hθ ⟨t, ht⟩]
    exact congrArg Subtype.val (hy_eigen ⟨t, ht⟩)
  obtain ⟨w, hw, w_ne, hl⟩ := y_eig.exists_isExponent hB hy
  have hwx : B w x ≠ 0 := by
    intro hwx_zero
    -- Then `B w` kills all permuted vectors: where it does not, the permutation preserves `τ` on
    -- units, so it acts on `x` by a scalar (`hP`).
    have h_perm_zero (σ : Perm (Fin N)) : B w (ρ (permGL σ) x) = 0 := by
      by_contra h
      -- move the diagonal unit past `permGL σ` and compare `IsExponent.apply_diagGL_unit`, `hθτ`
      -- and `hτ`
      have h_type : ∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 →
          τ (mulSingle i ε) = τ (mulSingle (σ i) ε) := by
        intro i ε hε
        have h_comm : B w (ρ (diagGL (mulSingle (σ i) ε) * permGL σ) x) =
            B w (ρ (permGL σ * diagGL (mulSingle (σ i) ε ∘ ⇑σ)) x) := by rw [diagGL_mul_permGL]
        simpa [hτ, hε, h, hθτ, hl.apply_diagGL_unit, apply_ite, mulSingle_comp_equiv,
          mulSingle_apply, diagGL_mem_intGL, normAbsChar] using h_comm.symm
      obtain ⟨c, hc⟩ := hP σ h_type
      simp [hc, hwx_zero] at h
    -- So `B w` kills `ρ (diagGL (s ^ n)) z` for `z` in `cyclicSpan ρ.ρ x` and large `n`.
    have h_vanish (z : ρ) (hz : z ∈ cyclicSpan ρ.ρ x) :
        ∀ᶠ n in Filter.atTop, B w (ρ (diagGL (s ^ n)) z) = 0 :=
      hl.eventually_apply_diagGL_pow_eq_zero hϖ hx hs h_perm_zero hz
    -- for the mean of `w` the value is `torusChar θ (s ^ n) * B w w ≠ 0`
    obtain ⟨n, hn⟩ := (h_vanish _ (compactMean_mem_cyclicSpan (K := proIwahori) 1 hw)).exists
    -- (`map_pow` is kept out so that `hl` applies to `diagGL (s ^ n)`)
    simp [hl (pow_mem hs.monotone n), w_ne, -map_pow] at hn
  obtain ⟨σ, ⟨l, exp_l, l_ne⟩, anti⟩ := hl.exists_sorted hϖ hx hτ hP hwx
  -- `l` is an eigenfunctional that is nonzero on the fixed vectors of `cyclicSpan ρ.ρ x`
  let l' : levelSpace ρ.ρ proIwahori →ₗ[ℂ] ℂ := l.domRestrict (levelSpace ρ.ρ proIwahori)
  -- the mean of `ρ (permGL σ⁻¹) x` lies in `C`, and `l'` does not vanish there
  have h_mean_mem : (⟨_, compactMean_mem_levelSpace (ρ (permGL σ⁻¹) x)⟩ :
      levelSpace ρ.ρ proIwahori) ∈ C := compactMean_mem_cyclicSpan (permGL σ⁻¹) self_mem_cyclicSpan
  have l'_ne : ¬C ≤ l'.ker := fun h ↦ l_ne (exp_l.apply_compactMean.symm.trans (h h_mean_mem))
  have l'_eig (t : dominantTorus) (z : levelSpace ρ.ρ proIwahori) :
      l' (iwahoriHeckeHom ρ t z) = torusChar (θ ∘ σ) t * l' z := by
    simpa [l', iwahoriHeckeHom, exp_l.apply_compactMean] using exp_l t.prop z
  have h_comm (s t : dominantTorus) (z : levelSpace ρ.ρ proIwahori) (_ : z ∈ C) :
      iwahoriHeckeHom ρ s (iwahoriHeckeHom ρ t z) =
        iwahoriHeckeHom ρ t (iwahoriHeckeHom ρ s z) := by
    simp only [← End.mul_apply, ← map_mul, mul_comm]
  obtain ⟨y', hy', y'_ne, hy'_eigen⟩ :=
    exists_eigenvector_of_functional (iwahoriHeckeHom ρ) stable h_comm l' l'_ne l'_eig
  exact ⟨θ, ⟨_, hl, hwx⟩, hθτ, σ, anti, y', hy', by simpa, y'.prop,
    fun t ht ↦ congrArg Subtype.val (hy'_eigen ⟨t, ht⟩)⟩

end New

end SortedExponents

/-!
## Sorted exponents from distinct characters of determinants

Let `x` be a vector of a smooth unitary representation of `GL_N(F)` that is fixed by the principal
congruence subgroup, so that `GL_N` of the residue field acts on the span of its translates by
`GL_N` of the valuation ring. If `x` has a nonzero projection along a product, in the sense of
parabolic induction (`New.Hall`), of distinct characters of determinants (`New.detChar`), then the
span of its translates contains a sorted eigenvector for the pro-`p` Iwahori operators, provided
that the pro-`p` Iwahori invariants of every cyclic subrepresentation have finite dimension
(`New.exists_sorted_of_detChar`). The proof passes to a vector on which a parahoric subgroup acts by
a character and applies `New.exists_sorted_isIwahoriEigen_of_diagGL_smul`.
-/

section ExponentOfLabel

open Matrix Valued IsLocalRing MulChar Fintype Submodule Pi Function Polynomial
open scoped WithZero

attribute [local instance low] Fintype.ofFinite

/-- An index set ordered by `e` can be cut into consecutive blocks of prescribed sizes `m a`: there
is a map `b` to the blocks that grows with `e` (`Monovary e b`) and whose fibre over `a` has `m a`
elements. -/
lemma New.exists_monovary_card_fiber {n : Type*} {N r : ℕ} [Fintype n] (e : n ≃ Fin N)
    {m : Fin r → ℕ} (hm : ∑ a : Fin r, m a = N) :
    ∃ b : n → Fin r, Monovary e b ∧ (fun a : Fin r ↦ card {i // b i = a}) = m := by
  -- Sort a map `Fin N → Fin r` whose fibres have the sizes `m a`.
  let u : Fin N ≃ Σ a : Fin r, Fin (m a) := equivOfCardEq (by simp [hm])
  let τ : Equiv.Perm (Fin N) := Tuple.sort (Sigma.fst ∘ u)
  have h_mono : Monovary e (Sigma.fst ∘ u ∘ τ ∘ e) :=
    (monotone_id.monovary (Tuple.monotone_sort (Sigma.fst ∘ u))).comp_right e
  refine ⟨Sigma.fst ∘ u ∘ τ ∘ e, h_mono, funext fun a ↦ ?_⟩
  -- The fibre over `a` corresponds to the summand `Fin (m a)`.
  have h_fiber : {i // (Sigma.fst ∘ u ∘ τ ∘ e) i = a} ≃ Fin (m a) :=
    (Equiv.subtypeEquivOfSubtype (e.trans (τ.trans u))).trans (.sigmaSubtype a)
  simpa using card_congr h_fiber

/-- Reading a matrix of `GL (Fin N)` of the valuation ring along `e : n ≃ Fin N` gives a matrix of
`GL n` of the valuation ring. -/
private lemma New.reindexGL_symm_mem_intGL {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ}
    {n : Type*} [Fintype n] [DecidableEq n] (e : n ≃ Fin N) {g : GL (Fin N) F}
    (hg : g ∈ intGL (Fin N) 𝒪[F]) : (reindexGL e).symm g ∈ intGL n 𝒪[F] := by
  obtain ⟨k, rfl⟩ := hg
  exact ⟨(reindexGL e).symm k, rfl⟩

/-- Let `x` be fixed by the integral matrices that reduce to `1`, and `s` a lift of `GL n` of the
residue field to the valuation ring. Let the sum in `h_sum_ne`, against the product of the
characters `χ a ∘ det` in the sizes of the fibres of `b` (`rankPart k` takes the part on `GL_k`,
`evalGL g` the value at `g`), be nonzero. Then the span of the translates of `x` contains a nonzero
`y` on which each integral `g` whose reduction lies in `parabolic b` acts by the product of the
`χ a` of the determinants of its diagonal blocks. -/
private lemma New.exists_reindexGL_apply_eq_smul_of_finsum_ne_zero {F : Type*} [Field F]
    [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} {x : ρ}
    {n : Type*} [Fintype n] [DecidableEq n] (e : n ≃ Fin N) {r : ℕ}
    {χ : Fin r → MulChar (IsLocalRing.ResidueField 𝒪[F]) ℂ} (b : n → Fin r)
    (hx : ∀ k : intGL n 𝒪[F], intGL.map (residue 𝒪[F]) k = 1 → ρ (reindexGL e k.val) x = x)
    {s : GL n (IsLocalRing.ResidueField 𝒪[F]) → intGL n 𝒪[F]}
    (h_lift : ∀ g : GL n (IsLocalRing.ResidueField 𝒪[F]), intGL.map (residue 𝒪[F]) (s g) = g)
    (h_sum_ne : ∑ᶠ g : GL n (IsLocalRing.ResidueField 𝒪[F]),
        star ((∏ a : Fin r, (detChar (χ a)).rankPart (card {i // b i = a})).evalGL g) •
          ρ (reindexGL e (s g).val) x ≠ 0) :
    ∃ y ∈ cyclicSpan ρ.ρ x, y ≠ 0 ∧
      ∀ (g : intGL n 𝒪[F]) (hg : intGL.map (residue 𝒪[F]) g ∈ parabolic b),
        ρ (reindexGL e g) y =
          (∏ a : Fin r, χ a (blockHom b a ⟨intGL.map (residue 𝒪[F]) g, hg⟩).val.det) • y := by
  -- By Frobenius reciprocity (`sum_evalGL_prod_eq_zero_iff`) the sum `y` over some coset of
  -- `parabolic b` is nonzero; translating `y` by `g` permutes the coset and brings out the
  -- character.
  -- The action on `x` depends only on the reduction modulo the maximal ideal.
  have h_act (g z : intGL n 𝒪[F]) (w : GL n (IsLocalRing.ResidueField 𝒪[F]))
      (hw : w = intGL.map (residue 𝒪[F]) g * intGL.map (residue 𝒪[F]) z) :
      ρ (reindexGL e g.val) (ρ (reindexGL e z.val) x) = ρ (reindexGL e (s w).val) x := by
    simpa [inv_mul_eq_one, h_lift, hw, Representation.inv_apply_eq_iff] using
      hx ((s w)⁻¹ * (g * z))
  obtain ⟨g₀, hy_ne⟩ :
      ∃ g₀ : GL n (IsLocalRing.ResidueField 𝒪[F]),
        ∑ p : parabolic b, (∏ a : Fin r, star ((detChar (χ a)).evalGL (blockHom b a p))) •
          ρ (reindexGL e (s (p * g₀)).val) x ≠ 0 := by
    simpa [finsum_eq_sum_of_fintype] using
      (sum_evalGL_prod_eq_zero_iff b (fun a ↦ lift_detChar (χ := χ a) (faithfulChar 𝓀[F]) rfl)
        (fun g ↦ ρ (reindexGL e (s g).val))
        fun g z ↦ h_act (s g) (s z) (g * z) (by rw [h_lift, h_lift])).not.mp h_sum_ne
  set y : ρ := ∑ p : parabolic b, (∏ a : Fin r, star ((detChar (χ a)).evalGL (blockHom b a p))) •
    ρ (reindexGL e (s (p * g₀)).val) x
  refine ⟨y, ?_, hy_ne, fun g hg ↦ ?_⟩
  · -- each summand is a multiple of a translate of `x`
    exact _root_.sum_mem fun p _ ↦ smul_mem _ _ (subset_span ⟨_, rfl⟩)
  · -- reindex the sum over the coset by `p ↦ ḡ⁻¹ * p`, `ḡ` the reduction of `g`
    simp only [y, Finset.smul_sum, smul_smul, map_sum, map_smul]
    refine .symm (sum_equiv (.mulLeft ⟨intGL.map (residue 𝒪[F]) g, hg⟩⁻¹) _ _ fun p ↦ ?_)
    rw [h_act _ _ (p * g₀) (by simp [h_lift, mul_assoc])]
    simp [inv_apply', evalGL_detChar, star_apply', Finset.prod_mul_distrib]

/-- Let `g` be a matrix of `GL (Fin N)` of the valuation ring whose entry `(i, j)` has valuation
less than `1` whenever `c (e⁻¹ j) < c (e⁻¹ i)`. Then `g`, read as a matrix indexed by `n` and
reduced modulo the maximal ideal, is block upper triangular for `c`. -/
private lemma New.blockTriangular_intGL_map_reindexGL_symm_of_valuation_lt_one {F : Type*}
    [Field F] [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]] {N : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (e : n ≃ Fin N) {k : ℕ} (c : n → Fin k) (g : GL (Fin N) F) (hg : g ∈ intGL (Fin N) 𝒪[F])
    (h_low : ∀ i j : Fin N, c (e.symm j) < c (e.symm i) → v (g i j) < 1) :
    BlockTriangular (intGL.map (residue 𝒪[F])
      (⟨(reindexGL e).symm g, reindexGL_symm_mem_intGL e hg⟩ : intGL n 𝒪[F])).val c := by
  -- Entries of valuation less than `1` reduce to `0`. (`residue_eq_zero_iff` is left out so that
  -- `residue_eq_zero_iff_valuation_lt_one` gives the form with the valuation.)
  simpa [reindexGL, BlockTriangular, intGL.map_apply, residue_eq_zero_iff_valuation_lt_one,
    -residue_eq_zero_iff, e.forall_congr_left] using h_low

/-- Let `b` grow with the order `e` (`Monovary e b`), and let each integral `g` whose reduction
lies in `parabolic b` act on `y` by the product of the `χ a` of the determinants of its diagonal
blocks. Then each integral `g` whose reduction is upper triangular for the order `e` acts on `y` by
the product of the `χ (b i)` of the diagonal entries of its reduction. -/
private lemma New.reindexGL_apply_eq_prod_smul_of_blockTriangular {F : Type*} [Field F]
    [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} {y : ρ}
    {n : Type*} [Fintype n] [DecidableEq n] (e : n ≃ Fin N) {r : ℕ}
    {χ : Fin r → MulChar (IsLocalRing.ResidueField 𝒪[F]) ℂ} {b : n → Fin r} (hb : Monovary e b)
    (h_block : ∀ (g : intGL n 𝒪[F]) (hg : intGL.map (residue 𝒪[F]) g ∈ parabolic b),
      ρ (reindexGL e g) y =
        (∏ a : Fin r, χ a (blockHom b a ⟨intGL.map (residue 𝒪[F]) g, hg⟩).val.det) • y)
    (g : intGL n 𝒪[F]) (hg : BlockTriangular (intGL.map (residue 𝒪[F]) g).val e) :
    ρ (reindexGL e g) y = (∏ i : n, χ (b i) (intGL.map (residue 𝒪[F]) g i i)) • y := by
  -- Blocks of smaller level come first in the order `e`, so the reduction lies in `parabolic b`.
  have h_lt (i j : n) (h_lt_b : b j < b i) : e j < e i := by grind [hb h_lt_b, e.injective]
  have hg_par : intGL.map (residue 𝒪[F]) g ∈ parabolic b := fun i j h ↦ hg (h_lt i j h)
  rw [h_block g hg_par, ← prod_fiberwise b]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  -- The block of level `a` is upper triangular for the order of `n` read from `e` (the order that
  -- `det_of_isUpperTriangular` uses), so its determinant is the product of its diagonal entries.
  let order_e : LinearOrder n := e.linearOrder
  rw [det_of_isUpperTriangular hg.submatrix, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  -- an index `i` of the block of level `a` has `b i = a`, and the block's entries are those of `g`
  rw [i.prop]
  rfl

/-- Let every integral `g` that is upper triangular modulo the maximal ideal act on `y` by the
product of the `f i` of the residues of its diagonal entries, where `R : F → 𝓀[F]` extends the
residue map. Then `y` is fixed by `New.proIwahori`. -/
private lemma New.mem_levelSpace_proIwahori_of_forall_apply_eq_prod_smul {F : Type*} [Field F]
    [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} {y : ρ}
    {R : F → 𝓀[F]} (hR : ∀ a : 𝒪[F], R a = residue 𝒪[F] a)
    (f : Fin N → MulChar (IsLocalRing.ResidueField 𝒪[F]) ℂ)
    (h_upper : ∀ g : GL (Fin N) F, g ∈ intGL (Fin N) 𝒪[F] → (∀ i j : Fin N, j < i → v (g i j) < 1) →
      ρ g y = (∏ i : Fin N, f i (R (g i i))) • y) :
    y ∈ levelSpace ρ.ρ proIwahori := by
  -- An element of `New.proIwahori` is integral and upper triangular modulo the maximal ideal, with
  -- diagonal entries congruent to `1`.
  rintro ⟨g, hg⟩
  obtain ⟨hg_par, hg_diag⟩ := mem_proIwahori_iff_blockParahoric.mp hg
  obtain ⟨hg_int, hg_low⟩ := mem_blockParahoric.mp hg_par
  have h_diag (i : Fin N) : R (g i i) = 1 :=
    (hR ⟨g i i, (mem_intGL.mp hg_int).1 i i⟩).trans
      (residue_eq_one_iff_valuation_sub_one_lt_one.mpr (hg_diag i))
  simp [h_upper g hg_int hg_low, h_diag]

/-- Let `R : F → 𝓀[F]` extend the residue map, let `b` grow with the order `e`, and let each
integral `g : intGL n 𝒪[F]` whose reduction lies in `parabolic b` act on `y` by the product of the
`χ a` of the determinants of its diagonal blocks. Then each `g` in `GL (Fin N)` of the valuation
ring that is upper triangular modulo the maximal ideal acts on `y` by the product of the
`χ (b (e⁻¹ i))` of the residues `R (g i i)` of its diagonal entries. -/
private lemma New.apply_eq_prod_smul_of_valuation_lt_one {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} {y : ρ}
    {n : Type*} [Fintype n] [DecidableEq n] (e : n ≃ Fin N) {r : ℕ}
    {χ : Fin r → MulChar (IsLocalRing.ResidueField 𝒪[F]) ℂ} {b : n → Fin r} (hb : Monovary e b)
    {R : F → 𝓀[F]} (hR : ∀ a : 𝒪[F], R a = residue 𝒪[F] a)
    (h_block : ∀ (g : intGL n 𝒪[F]) (hg : intGL.map (residue 𝒪[F]) g ∈ parabolic b),
      ρ (reindexGL e g) y =
        (∏ a : Fin r, χ a (blockHom b a ⟨intGL.map (residue 𝒪[F]) g, hg⟩).val.det) • y)
    (g : GL (Fin N) F) (hg : g ∈ intGL (Fin N) 𝒪[F])
    (h_low : ∀ i j : Fin N, j < i → v (g i j) < 1) :
    ρ g y = (∏ i : Fin N, χ (b (e.symm i)) (R (g i i))) • y := by
  -- Read as a matrix indexed by `n`, `g` is upper triangular modulo the maximal ideal for the order
  -- `e`.
  have h_low_e : ∀ i j : Fin N, e (e.symm j) < e (e.symm i) → v (g i j) < 1 := by simpa using h_low
  have h_act : ρ (reindexGL e ((reindexGL e).symm g)) y =
      (∏ i : n, χ (b i) (intGL.map (residue 𝒪[F])
        (⟨(reindexGL e).symm g, reindexGL_symm_mem_intGL e hg⟩ : intGL n 𝒪[F]) i i)) • y :=
    reindexGL_apply_eq_prod_smul_of_blockTriangular e hb h_block _
      (blockTriangular_intGL_map_reindexGL_symm_of_valuation_lt_one e e g hg h_low_e)
  rw [(reindexGL e).apply_symm_apply] at h_act
  -- Reindex the product along `e` and write the residues through `R`.
  simpa [← e.symm.prod_comp, reindexGL, intGL.map_apply, ← hR] using h_act

/-- If `χ` is injective and the characters `χ a` and `χ a'` of the residue field agree at the
residue of every unit of the valuation ring, then `a = a'`. -/
private lemma New.eq_of_forall_mulChar_residue_eq {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {r : ℕ} {χ : Fin r → MulChar (IsLocalRing.ResidueField 𝒪[F]) ℂ}
    (hχ : Injective χ) {a a' : Fin r}
    (h_eq : ∀ u : 𝒪[F]ˣ, χ a (residue 𝒪[F] u) = χ a' (residue 𝒪[F] u)) : a = a' := by
  refine hχ (ext fun w ↦ ?_)
  -- Every unit of the residue field is the residue of a unit of the valuation ring.
  obtain ⟨u, rfl⟩ : ∃ u : 𝒪[F]ˣ, Units.map (residue 𝒪[F] : 𝒪[F] →* 𝓀[F]) u = w :=
    surjective_units_map_of_local_ringHom _ residue_surjective inferInstance w
  exact h_eq u

/-- If `f i = g (c i)` for every `i` and the fibre of `c` over `a` has `m a` elements, then the
monic polynomial with the roots `f i` is `∏ a, (X - g a) ^ m a`. -/
lemma Polynomial.prod_X_sub_C_eq_prod_pow_of_card_fiber {A ι κ : Type*} [CommRing A] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {f : ι → A} {g : κ → A} {c : ι → κ} {m : κ → ℕ}
    (h_card : ∀ a : κ, card {i : ι // c i = a} = m a) (h_val : ∀ i : ι, f i = g (c i)) :
    ∏ i : ι, (X - C (f i)) = ∏ a : κ, (X - C (g a)) ^ m a := by
  simp_rw [h_val, ← h_card]
  simpa using (prod_fiberwise' c fun a ↦ X - C (g a)).symm

/-- Let `ρ` be smooth and unitary (`B` is an invariant scalar product), with finite-dimensional
`New.proIwahori`-invariants in each cyclic subrepresentation, and let `ϖ` be a uniformiser. Let the
characters `χ a` of the residue field be distinct and `∑ m a = N`, and let `Y` be the Hall-algebra
(`New.Hall`) product of the class functions `χ a ∘ det` on matrices of size `m a`. Let `x` be fixed
by the integral matrices that reduce to `1`, let `s` be a section of the reduction map, and suppose
`∑ conj (Y g) • ρ (s g) x ≠ 0`; here matrices are indexed by `n` and moved to `Fin N` along `e`.
Then the span of the translates of `x` contains a nonzero `New.proIwahori`-fixed `y` with
`(mean over I₁) (ρ t y) = torusChar θ t • y` for all dominant diagonal `t` (`New.IsIwahoriEigen`),
where `torusChar θ t = ∏ i, θ i (t i) * |t i| ^ (N - 1 - i)`, and `‖θ i ϖ‖` does not increase with
`i`. There is also a labelling `c` of the indices, taking each label `a` exactly `m a` times, such
that `θ i t` is `χ (c i)` of the residue of `t` for every unit `t`. -/
lemma New.exists_sorted_of_detChar {F : Type*} [Field F] [Valued F ℤᵐ⁰] [CompactSpace 𝒪[F]]
    {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ : Fˣ} {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} {x : ρ}
    (hϖ : v ϖ.val = WithZero.exp (-1))
    [∀ z : ρ, Module.Finite ℂ ((cyclicSpan ρ.ρ z).submoduleOf (levelSpace ρ.ρ proIwahori 1))]
    (hB : IsUnitary ρ.ρ B) {n : Type*} {r : ℕ} {χ : Fin r → MulChar 𝓀[F] ℂ} [Fintype n]
    [DecidableEq n] (e : n ≃ Fin N) (hχ : Injective χ) {m : Fin r → ℕ} (hm : ∑ a : Fin r, m a = N)
    (hx : ∀ k : intGL n 𝒪[F], intGL.map (residue 𝒪[F]) k = 1 → ρ (reindexGL e k.val) x = x)
    {s : GL n 𝓀[F] → intGL n 𝒪[F]} (h_lift : ∀ g : GL n 𝓀[F], intGL.map (residue 𝒪[F]) (s g) = g)
    (h_sum_ne : ∑ᶠ g : GL n 𝓀[F],
        star ((∏ a : Fin r, (detChar (χ a)).rankPart (m a)).evalGL g) •
          ρ (reindexGL e (s g).val) x ≠ 0) :
    ∃ y ∈ cyclicSpan ρ.ρ x, ∃ (θ : Fin N → Fˣ →* ℂˣ) (c : Fin N → Fin r),
      IsIwahoriEigen ρ (torusChar θ) y ∧
      (Antitone fun i : Fin N ↦ ‖(θ i ϖ : ℂ)‖) ∧
      (∀ a : Fin r, card {i : Fin N // c i = a} = m a) ∧
      ∀ (t : Fˣ) (ht_unit : v t.val = 1) (i : Fin N),
        (θ i t : ℂ) = χ (c i) (residue 𝒪[F] ⟨t, ht_unit.le⟩) := by
  -- Cut the indices into blocks `b` of sizes `m a` and pass to a nonzero vector `y` in the span of
  -- the translates of `x` on which the preimage of `parabolic b` in `GL(𝒪)` acts by
  -- `∏ χ_a(det g_a)`. Then `exists_sorted_isIwahoriEigen_of_diagGL_smul` applies to `y`.
  obtain ⟨b, hb, rfl⟩ := exists_monovary_card_fiber e hm
  obtain ⟨y, hy_mem, hy_ne, h_block⟩ :=
    exists_reindexGL_apply_eq_smul_of_finsum_ne_zero e b hx h_lift h_sum_ne
  -- Transfer the action to `GL (Fin N) F`, with `R` an extension of the residue map to `F`.
  obtain ⟨R, hR_apply⟩ : ∃ R : F → 𝓀[F], ∀ a : 𝒪[F], R a = residue 𝒪[F] a :=
    ⟨extend Subtype.val (residue 𝒪[F]) 0, Subtype.val_injective.extend_apply _ _⟩
  -- An integral `g` that is upper triangular modulo the maximal ideal acts on `y` by the product of
  -- the `χ (b (e.symm i))` of the residues of its diagonal entries.
  have h_upper (g : GL (Fin N) F) (hg : g ∈ intGL (Fin N) 𝒪[F])
      (h_low : ∀ i j : Fin N, j < i → v (g i j) < 1) :
      ρ g y = (∏ i : Fin N, χ (b (e.symm i)) (R (g i i))) • y :=
    apply_eq_prod_smul_of_valuation_lt_one e hb hR_apply h_block g hg h_low
  -- An integral `g` that is block triangular for `b` modulo the maximal ideal scales `y`.
  have h_scalar (g : GL (Fin N) F) (hg : g ∈ intGL (Fin N) 𝒪[F])
      (h_low : ∀ i j : Fin N, b (e.symm j) < b (e.symm i) → v (g i j) < 1) :
      ∃ c : ℂ, ρ g y = c • y := by
    have h_par : intGL.map (residue 𝒪[F])
        (⟨(reindexGL e).symm g, reindexGL_symm_mem_intGL e hg⟩ : intGL n 𝒪[F]) ∈ parabolic b :=
      blockTriangular_intGL_map_reindexGL_symm_of_valuation_lt_one e b g hg h_low
    exact ⟨_, by simpa using h_block _ h_par⟩
  have hy_fixed : y ∈ levelSpace ρ.ρ proIwahori :=
    mem_levelSpace_proIwahori_of_forall_apply_eq_prod_smul hR_apply _ h_upper
  -- The integral torus acts on `y` by `τ`.
  let τ (t : Fin N → Fˣ) : ℂ := ∏ i : Fin N, χ (b (e.symm i)) (R (diagGL t i i))
  have hτ (t : Fin N → Fˣ) (ht : diagGL t ∈ intGL (Fin N) 𝒪[F]) : ρ (diagGL t) y = τ t • y :=
    h_upper _ ht (by simp +contextual [ne_of_gt])
  have hτ_single (i : Fin N) (ε : Fˣ) : τ (mulSingle i ε) = χ (b (e.symm i)) (R ε) := by
    have h_R_one : R 1 = 1 := by simpa using hR_apply 1
    simp [τ, mulSingle_apply, apply_ite, h_R_one]
  -- As the `χ a` are distinct, `τ` separates the blocks.
  have h_sep (i j : Fin N) (hij : ∀ ε : Fˣ, v ε.val = 1 → τ (mulSingle i ε) = τ (mulSingle j ε)) :
      b (e.symm i) = b (e.symm j) := by
    refine eq_of_forall_mulChar_residue_eq hχ fun a ↦ ?_
    let u : Fˣ := Units.map (𝒪[F].subtype : 𝒪[F] →+* F).toMonoidHom a
    have hu : v u.val = 1 := (Valuation.integer.integers _).valuation_unit a
    simpa [hτ_single, ← hR_apply, u] using hij u hu
  -- So a permutation that preserves `τ` on units preserves the blocks, and acts on `y` by a scalar.
  have h_perm (σ : Equiv.Perm (Fin N))
      (hσ : ∀ (i : Fin N) (ε : Fˣ), v ε.val = 1 → τ (mulSingle i ε) = τ (mulSingle (σ i) ε)) :
      ∃ c : ℂ, ρ (permGL σ) y = c • y := by
    refine h_scalar _ (permGL_mem_intGL σ) fun i j hij ↦ ?_
    -- the entry `(i, j)` of the permutation matrix is `0`: `j` and `σ j` lie in one block
    have h_ne : σ.symm i ≠ j := by grind [h_sep j (σ j) (hσ j)]
    simp [h_ne]
  -- `exists_sorted_isIwahoriEigen_of_diagGL_smul` gives `θ`, a permutation `σ` sorting it, an
  -- eigenvector for `θ ∘ σ`.
  obtain ⟨θ, -, hθ, σ, h_anti, z, hz, hz_eig⟩ :=
    exists_sorted_isIwahoriEigen_of_diagGL_smul hϖ hy_fixed hτ h_perm hB hy_ne
  refine ⟨z, span_le.mpr (Set.range_subset_iff.mpr fun g ↦ apply_mem_cyclicSpan g y hy_mem) hz,
    θ ∘ σ, b ∘ e.symm ∘ σ, hz_eig, h_anti, fun a ↦ ?_, fun t ht i ↦ ?_⟩
  · -- `σ` followed by `e⁻¹` carries the fibres of `b ∘ e.symm ∘ σ` onto those of `b`
    exact card_congr ((σ.trans e.symm).subtypeEquiv fun _ ↦ Iff.rfl)
  · rw [← hR_apply ⟨t, ht.le⟩]
    simp [hθ _ t ht, hτ_single]

end ExponentOfLabel

end GrhPort5

-- Lib.LocalGL.Iwahori.SphericalExponents
section GrhPort6

/-!
# Exponents that survive on spherical vectors, and a Hecke operator on parahoric eigenvectors

Let `F` be a field with a valuation in `ℤᵐ⁰` and compact ring of integers `𝒪`, with maximal ideal
`𝔭`, uniformiser `ϖ` and residue field of order `q`, and let `K0 = New.proIwahori` be the pro-`p`
Iwahori subgroup of `GL_N(𝒪)`. An exponent is a linear form that is an eigenform for the torus
character `New.torusChar θ = ∏ θ_i(t_i) |t_i| ^ (N - 1 - i)`. This file proves that a non-zero
exponent for `New.torusChar θ` with unramified `θ_i` and non-increasing `|θ_i(ϖ)|` is non-zero on
the vectors fixed by `GL_N(𝒪)`. The proof uses orbit sums for the parahoric subgroups
`P = New.blockParahoric (min m)`, whose columns before `m` lie in `𝔭` below the diagonal, and the
permutation matrices `New.permGL`. For `F` the completion of a number field at a finite place, it
also shows that the Hecke operator of `diag (ϖ, 1, …, 1)` keeps the `New.proIwahori`-fixed
eigenvectors, with eigenvalue depending only on the top left entry, of the stabiliser of a line,
`New.blockParahoric (min 1)`, the matrices in `GL_N(𝒪)` whose first column is in `𝔭` below the
corner.

## Main definitions and results

* `New.Patching.parahoricEigenspace`: for a level function `f` and a function `c` on the group, the
  vectors fixed by `New.proIwahori` on which each `k` in the parahoric subgroup of `f` acts by the
  scalar `c k`.
* `New.Patching.parahoricEigenspace_mem_invtSubmodule`: the Hecke operator of `diag (ϖ, 1, …, 1)`
  keeps this space when `f = min 1` and `c` is a function of the top left entry.
* `New.IsExponent.eq_zero_of_eq_zero_on_spherical`: if `l ≠ 0`, the `θ_i` are unramified and
  `|θ_i(ϖ)|` is non-increasing in `i`, then `l` is non-zero on the vectors fixed by `GL_N(𝒪)`.

Notions from other files:
* `New.blockParahoric`: For a level function b on the indices, the g in GL_N(𝒪) with g_ij in the
  maximal ideal whenever b(j) < b(i).
* `New.IsExponent`: For a character ξ of the torus, the linear form l satisfies l(ρ(t) · mean of x
  over K0) = ξ(t) l(x) for all x and all dominant t.
* `New.heckeCoset`: The Hecke operator of the double coset KgK: the sum of ρ(h) over chosen
  representatives h of the cosets hK in KgK.
* `New.compactMean`: The mean of ρ(h)x over h in a compact subgroup H, for a smooth ρ.

## Relation to the literature

Known result: exponents, U-operators and spherical vectors at pro-p Iwahori level. Here the group is
GL_n at pro-p Iwahori level with tame characters, and eigenforms of the operators U_t on fixed
vectors replace Jacquet modules. No regularity is assumed and ties between roots are allowed.
Source: Casselman, The unramified principal series of p-adic groups I, Compositio 40 (1980), Prop.
2.4, 2.5, 3.6; Haines–Kottwitz–Prasad, Iwahori–Hecke algebras (arXiv math/0309168) §1.
-/

noncomputable section

/-!
## Orbit sums for a parahoric subgroup

* `New.exists_v_entry_eq_one_of_mem_intGL`: a matrix of `GL_N(𝒪)` and its inverse have unit entries
  in matching positions of a column and a row.
* `New.sum_by_last_nonzero_coord`: the count of residue vectors by their last non-zero coordinate.
* `New.exists_compactMean_and_swap_eq_sum`: vectors whose values under an Iwahori-invariant form are
  explicit sums over the translates of `x` by the swaps `(m j)`.
-/

namespace New

open Matrix Valued Finset Equiv IsLocalRing WithZero Function

attribute [local instance low] Fintype.ofFinite

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)}
  {m : Fin N} {x : ρ} {φ : ρ →ₗ[ℂ] ℂ}

/-- For `k` in `GL_N(𝒪)` there is an index `r` such that the entries `k r m` and `k⁻¹ m r` are both
units. -/
lemma exists_v_entry_eq_one_of_mem_intGL {k : GL (Fin N) F} (hk : k ∈ intGL (Fin N) 𝒪[F])
    (m : Fin N) :
    ∃ r : Fin N, v (k⁻¹ m r) = 1 ∧ v (k r m) = 1 := by
  -- The diagonal entry `∑ r, k⁻¹ m r * k r m` of `k⁻¹ * k` is 1, so not all of its terms, products
  -- of two integral elements, lie in the maximal ideal; one outside it has unit factors.
  by_contra h
  have h_term_lt (r : Fin N) : v (k⁻¹ m r * k r m) < 1 := by
    grind [mem_intGL, mul_lt_of_lt_of_le_one, v.mem_integer_iff]
  have h_lt : v (∑ r, k⁻¹ m r * k r m) < 1 := v.map_sum_lt' one_pos fun r _ ↦ h_term_lt r
  have h_sum : ∑ r, k⁻¹ m r * k r m = 1 := by rw [← Matrix.mul_apply, k.inv_mul, one_apply_eq]
  rw [h_sum, map_one] at h_lt
  exact lt_irrefl 1 h_lt

open scoped Classical in
/-- Let `q` be the order of `𝓀[F]`, let indices run over `0, …, N−1`, and let `j(c)` be the last
non-zero coordinate of `c`. The sum of `a (j(c))` over the `c ∈ 𝓀[F]^N` that are non-zero on `I`
with `j(c) ≥ m` equals `∑ q^{j+1} (1 − 1/q)^{|I ∪ {j}|} a j` over the `j ≥ m` that bound `I` from
above. -/
lemma sum_by_last_nonzero_coord [CompactSpace 𝒪[F]] (a : Fin N → ℂ) (I : Finset (Fin N)) :
    letI q : ℂ := Nat.card 𝓀[F]
    ∑ c : Fin N → 𝓀[F] with ∀ s ∈ I, c s ≠ 0, ∑ j ≥ m with c j ≠ 0 ∧ ∀ r > j, c r = 0, a j =
      ∑ j : Fin N with m ≤ j ∧ I ⊆ Iic j,
        q ^ N * ((1 - q⁻¹) ^ #(insert j I) / q ^ #(Ioi j)) * a j := by
  -- Sum first over `j`. The vectors `c` with last non-zero coordinate `j` and non-zero on `I` form
  -- the box `∏ r, allowed j r` if `j` bounds `I`, and there are none otherwise.
  set q : ℂ := ↑(Nat.card 𝓀[F])
  let allowed (j r : Fin N) : Finset 𝓀[F] := {a | (r ∈ insert j I → a ≠ 0) ∧ (r ∈ Ioi j → a = 0)}
  refine (sum_comm' (s' := fun j ↦ Fintype.piFinset (allowed j)) (by grind)).trans
    (sum_congr rfl fun j hj ↦ ?_)
  -- a coordinate has `q - 1` values on `insert j I`, one value after `j`, and `q` values elsewhere
  have card_allowed (r : Fin N) : (#(allowed j r) : ℂ) =
      q * ((if r ∈ insert j I then 1 - q⁻¹ else 1) / if r ∈ Ioi j then q else 1) := by
    split_ifs with h_insert h_Ioi h_Ioi
    · grind
    · simp_all [q, allowed, mul_sub, ← card_subtype, NeZero.one_le, -mem_Ioi]
    · simp_all [q, allowed, ← card_subtype, -mem_Ioi]
    · simp_all [q, allowed, -mem_Ioi]
  simp only [sum_const, nsmul_eq_mul, Fintype.card_piFinset, Nat.cast_prod,
    card_allowed, prod_mul_distrib, prod_div_distrib, prod_ite_mem_eq, prod_const, card_fin]

/-- For `m ≤ j` the permutation matrix of the swap `(m j)` lies in `blockParahoric (min m)`: it
only moves indices from `m` on, which all have the level `m`. -/
private lemma permGL_swap_mem_blockParahoric_min {j : Fin N} (hj : m ≤ j) :
    permGL (swap m j) ∈ blockParahoric (F := F) (min m) := by
  refine ⟨permGL_mem_intGL _, ?_⟩
  simp
  grind [one_pos]

/-- The group of level `update (min m) m N` lies in `blockParahoric (min m)`. -/
private lemma mem_blockParahoric_min_of_mem_update {k : GL (Fin N) F}
    (hk : k ∈ blockParahoric (update (min m) m N)) : k ∈ blockParahoric (min m) := by
  grind

/-- An element of the group of level `update (min m) m N` has row `m` in `𝔭` off the diagonal. -/
private lemma v_apply_lt_one_of_mem_blockParahoric_update {k : GL (Fin N) F}
    (hk : k ∈ blockParahoric (update (min m) m N)) {r : Fin N} (hr : r ≠ m) : v (k m r) < 1 := by
  grind

/-- Reduction modulo `𝔭` on `blockParahoric (min m)`, a homomorphism to `GL_N(𝓀[F])`. -/
private def reduceParahoric (m : Fin N) :
    blockParahoric (F := F) (N := N) (min m) →* GL (Fin N) 𝓀[F] :=
  (intGL.map (residue _)).comp ((blockParahoric (F := F) (N := N) (min m)).inclusion fun _ h ↦ h.1)

/-- Column `m` of the reduction modulo `𝔭` of an element of `blockParahoric (min m)`. -/
private def residueCol (m : Fin N) (p : blockParahoric (F := F) (N := N) (min m)) : Fin N → 𝓀[F] :=
  (reduceParahoric m p).val.col m

/-- Column `m` of a product: the reduction of `k` times column `m` of the reduction of `p` is column
`m` of the reduction of `k * p`. -/
private lemma reduceParahoric_mulVec_residueCol (k p : blockParahoric (F := F) (N := N) (min m)) :
    reduceParahoric m k *ᵥ residueCol m p = residueCol m (k * p) := by
  ext i
  simp [residueCol, map_mul, mulVec, dotProduct, Matrix.mul_apply]

/-- Let `x` be fixed by the `p ∈ blockParahoric (min m)` with column `m` in `𝔭` off the diagonal.
Then `ρ u x` depends only on column `m` of `u` modulo `𝔭`. -/
private lemma apply_eq_of_residueCol_eq
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    {u t : blockParahoric (F := F) (N := N) (min m)} (h_eq : residueCol m u = residueCol m t) :
    ρ u x = ρ t x := by
  -- `t⁻¹ * u` has column `m` congruent to that of `1`, so it fixes `x`.
  have h_col_eq : residueCol m (t⁻¹ * u) = residueCol m 1 := by
    rw [← reduceParahoric_mulVec_residueCol, h_eq, reduceParahoric_mulVec_residueCol,
      inv_mul_cancel]
  have h_col (r : Fin N) (hr : r ≠ m) : v ((t⁻¹ * u).val r m) < 1 := by
    simpa [residueCol, reduceParahoric, hr, ← ZeroMemClass.zero_def, Subgroup.inclusion] using
      congrFun h_col_eq r
  have h_fix : ρ (t⁻¹ * u).val x = x := hx _ (t⁻¹ * u).property h_col
  simpa [Representation.inv_apply_eq_iff] using h_fix

/-- The vector `ρ p x` at `c = residueCol m p`, and `0` at the `c` that are not of this form. -/
private def colVector (m : Fin N) (x : ρ) : (Fin N → 𝓀[F]) → ρ :=
  (residueCol m).extend (fun p ↦ ρ p x) 0

/-- At column `m` of the reduction of `p`, `colVector m x` is `ρ p x`. -/
private lemma colVector_residueCol
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (p : blockParahoric (F := F) (N := N) (min m)) :
    colVector m x (residueCol m p) = ρ p x :=
  Function.FactorsThrough.extend_apply (fun _ _ h_eq ↦ apply_eq_of_residueCol_eq hx h_eq) _ p

private lemma colVector_eq_zero_of_not_exists {c : Fin N → 𝓀[F]}
    (hc : ¬∃ p : blockParahoric (F := F) (N := N) (min m), residueCol m p = c) :
    colVector m x c = 0 :=
  Function.extend_apply' _ _ c hc

/-- Let `c` be a column of integers whose entry `c j` is a unit and whose entries below `j` lie in
`𝔭`. The identity matrix with column `j` replaced by `c` lies in the Iwahori subgroup
`blockParahoric (min N)`. -/
private lemma exists_mem_blockParahoric_updateCol {c : Fin N → 𝒪[F]} {j : Fin N}
    (hc_unit : 1 ≤ v (c j : F)) (hc_below : ∀ r > j, v (c r : F) < 1) :
    ∃ u : GL (Fin N) F, u ∈ blockParahoric (min N) ∧
      u.val = updateCol (1 : Matrix (Fin N) (Fin N) F) j (fun r : Fin N ↦ (c r : F)) := by
  refine ⟨.mk'' (updateCol (1 : Matrix (Fin N) (Fin N) F) j (fun r ↦ (c r : F))) ?_, ?_, rfl⟩
  · -- the determinant is `c j`, which is not `0`
    simpa [← cramer_apply, Matrix.one_apply] using
      show c j ≠ 0 from fun h_zero ↦ by simp [h_zero] at hc_unit
  · -- the entries below the diagonal are `0`, or entries of `c` below `j`
    simp [mem_blockParahoric, mem_intGL_iff_det, -ZeroMemClass.coe_eq_zero, ← cramer_apply,
      updateCol_apply, Matrix.one_apply]
    grind [one_pos, v.mem_integer_iff]

open scoped Classical in
/-- Suppose `x` is fixed by every `p` in `blockParahoric (min m)` (entries `p i j` with
`j < min i m` in the maximal ideal) whose column `m` off the diagonal lies in the maximal ideal
(`hx`), and `φ` is invariant under the Iwahori subgroup `blockParahoric (min N)` (`hφ`). For a
residue-field column `c`, `colVector m x c` is `ρ p x` when `c = residueCol m p`, and `0` when `c`
has no such form. Then `φ (colVector m x c)` depends only on the last non-zero coordinate `j` of
`c`: it is `φ (ρ (permGL (swap m j)) x)` if `j ≥ m`, and `0` if `c` vanishes from `m` on. -/
private lemma map_colVector_eq_sum
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (hφ : ∀ k ∈ blockParahoric (min N), ∀ z : ρ, φ (ρ k z) = φ z) (c : Fin N → 𝓀[F]) :
    φ (colVector m x c) =
      ∑ j ≥ m with c j ≠ 0 ∧ ∀ r > j, c r = 0, φ (ρ (permGL (swap m j)) x) := by
  classical
  by_cases! h_vanish : ∀ r ≥ m, c r = 0
  · -- Column `m` of `p ∈ blockParahoric (min m)` has a unit entry in a row `r ≥ m`: take `r`
    -- with `p⁻¹ m r` and `p r m` units; `r < m` is excluded as `p⁻¹ ∈ blockParahoric (min m)`.
    have not_column : ¬∃ p, residueCol m p = c := fun ⟨p, hp⟩ ↦ by
      simp [← hp, residueCol, reduceParahoric, Subgroup.inclusion] at h_vanish
      grind [exists_v_entry_eq_one_of_mem_intGL (mem_blockParahoric.mp p.property).left m,
        mem_blockParahoric.mp (inv_mem p.property)]
    grind [colVector_eq_zero_of_not_exists, sum_eq_zero]
  obtain ⟨c, rfl⟩ : ∃ c' : Fin N → 𝒪[F], residue _ ∘ c' = c := residue_surjective.comp_left c
  obtain ⟨j, hj, j_max⟩ := exists_maximal_of_wellFoundedGT _ h_vanish
  -- In terms of `v`: `c j` is a unit, and `j` is the last index `≥ m` with this property.
  simp only [Function.comp_apply, ne_eq, residue_eq_zero_iff_valuation_lt_one, not_lt] at hj j_max ⊢
  obtain ⟨hj_ge, hj_unit⟩ := hj
  have h_below : ∀ r > j, v (c r : F) < 1 := by grind
  -- `c` is column `m` of `u * swap m j`, where `u` is the unit matrix with column `j` replaced
  -- by `c`, an element of the Iwahori group.
  obtain ⟨u, hu_mem, hu_val⟩ := exists_mem_blockParahoric_updateCol hj_unit h_below
  have column : residue _ ∘ c = residueCol m
      (⟨u, by grind⟩ * ⟨_, permGL_swap_mem_blockParahoric_min hj_ge⟩) := by
    simp [funext_iff, residueCol, reduceParahoric, hu_val, PEquiv.mul_toMatrix_toPEquiv]
  rw [column, colVector_residueCol hx, sum_eq_single j (by grind) (by grind)]
  simpa using hφ u hu_mem (ρ (permGL (swap m j)) x)

/-- `blockParahoric (min m)` permutes the vectors `colVector m x c` through its action on the
columns `c`. -/
private lemma apply_colVector
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (k : blockParahoric (F := F) (N := N) (min m)) (c : Fin N → 𝓀[F]) :
    ρ k (colVector m x c) = colVector m x (reduceParahoric m k *ᵥ c) := by
  obtain ⟨p, rfl⟩ | h_none := _root_.em (∃ p, residueCol m p = c)
  · simp [reduceParahoric_mulVec_residueCol, colVector_residueCol hx]
  · -- no column is `reduceParahoric m k *ᵥ c` either: else the column of `k⁻¹ * p` would be `c`
    have h_not : ¬∃ p, residueCol m p = reduceParahoric m k *ᵥ c := fun ⟨p, hp⟩ ↦
      h_none ⟨k⁻¹ * p, by simp [← reduceParahoric_mulVec_residueCol, hp]⟩
    rw [colVector_eq_zero_of_not_exists h_none, colVector_eq_zero_of_not_exists h_not, map_zero]

variable [CompactSpace 𝒪[F]]

open scoped Classical in
/-- Let row `i` of the reduction of `k` be supported in column `a`, for every `a ∈ I`. Then `ρ k`
carries the sum of the `colVector m x c` (`ρ p x` if `c` is column `m` mod `𝔭` of
`p ∈ blockParahoric (min m)`, else `0`) over the `c` that are non-zero on `I` to the sum over the
`c` that are non-zero at `i` (over all `c` if `I` is empty). -/
private lemma apply_sum_colVector
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (k : blockParahoric (F := F) (N := N) (min m)) (I : Finset (Fin N)) (i : Fin N)
    (h_row : ∀ a ∈ I, ∀ r ≠ a, reduceParahoric m k i r = 0) :
    ρ k (∑ c : Fin N → 𝓀[F] with ∀ s ∈ I, c s ≠ 0, colVector m x c) =
      ∑ c : Fin N → 𝓀[F] with ∀ s ∈ I.image (fun _ ↦ i), c s ≠ 0, colVector m x c := by
  -- Write `κ k` for the reduction of `k`. If row `i` of `κ k` is supported in column `a`, then
  -- `(κ k *ᵥ c) i ≠ 0 ↔ c a ≠ 0`; the entry at `a` is not `0` since `κ k` is invertible.
  have entry (a : Fin N) (ha : a ∈ I) (c : Fin N → 𝓀[F]) :
      (reduceParahoric m k *ᵥ c) i = 0 ↔ c a = 0 := by
    have h_entry_ne : reduceParahoric m k i a ≠ 0 := by
      grind [(reduceParahoric m k).det_ne_zero, det_eq_zero_of_row_eq_zero i]
    rw [mulVec, dotProduct, sum_eq_single a] <;> grind
  simp only [map_sum, apply_colVector hx]
  refine sum_equiv (reduceParahoric m k).toLin.toLinearEquiv ?_ fun _ _ ↦ rfl
  simp
  grind

/-- Let `F` be a field valued in `ℤᵐ⁰` with compact `𝒪[F]`, `ρ` a smooth representation of
`GL_N(F)`, `φ : ρ →ₗ[ℂ] ℂ`, `m : Fin N`, `P = blockParahoric (min m)` (the `p` in `GL_N(𝒪)` with
`p i j ∈ 𝔭` whenever `j < i` and `j < m`), and `x : ρ` fixed by the `p ∈ P` with column `m` in `𝔭`
off the diagonal, and `φ` invariant under the Iwahori group `blockParahoric (min N)`. For `q` the
order of `𝓀[F]` and `a j = (q - 1) q ^ j φ (ρ (permGL (swap m j)) x)` there are `y` and `z`, `z`
fixed by the `p ∈ P` with row `m` in `𝔭` off the diagonal, with (a) `φ` of the mean of `y` over `P`
equal to `∑_{j ≥ m} a j`; (b) `φ (ρ (permGL (swap m i)) z) = a i + (1 - 1 / q) ∑_{j > i} a j` for
`i ≥ m`. -/
lemma exists_compactMean_and_swap_eq_sum [IsSmoothRep ρ.ρ]
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (hφ : ∀ k ∈ blockParahoric (min N), ∀ z : ρ, φ (ρ k z) = φ z) :
    let q : ℂ := Nat.card 𝓀[F]
    let a (j : Fin N) : ℂ :=
      q ^ N * ((1 - q⁻¹) / q ^ j.rev.val) * φ (ρ (permGL (Equiv.swap m j)) x)
    ∃ y : ρ, ∃ z ∈ levelSpace ρ.ρ (blockParahoric (update (min m) m N)),
      -- (a) the value of the mean of `y`
      φ (compactMean ρ.ρ (blockParahoric (min m)) y) = ∑ j ≥ m, a j ∧
      -- (b) the values of the swapped vectors `z`
      ∀ i ≥ m, φ (ρ (permGL (Equiv.swap m i)) z) = (1 - q⁻¹) * ∑ j > i, a j + a i := by
  classical
  -- For `p` in `P` the vector `ρ p x` depends only on column `m` of `p` modulo `𝔭`
  -- (`colVector`). Take for `y` the sum of all `colVector m x c`, and for `z` the sum over the `c`
  -- with `c m ≠ 0`; count them by their last non-zero coordinate.
  let Y (I : Finset (Fin N)) : ρ := ∑ c with ∀ s ∈ I, c s ≠ 0, colVector m x c
  let q : ℂ := Nat.card 𝓀[F]
  have φ_Y (I : Finset (Fin N)) : φ (Y I) = ∑ j with m ≤ j ∧ I ⊆ Iic j,
      q ^ N * ((1 - q⁻¹) ^ #(insert j I) / q ^ #(Ioi j)) * φ (ρ (permGL (swap m j)) x) := by
    simpa only [Y, map_sum, map_colVector_eq_sum hx hφ] using sum_by_last_nonzero_coord _ I
  refine ⟨Y ∅, Y {m}, mem_levelSpace.mpr fun k ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · -- the group of level `update (min m) m N` lies in `P` and fixes `Y {m}`
    have hk_mem : k.val ∈ blockParahoric (min m) := mem_blockParahoric_min_of_mem_update k.property
    have h_row (r : Fin N) (hr : r ≠ m) : reduceParahoric m ⟨k.val, hk_mem⟩ m r = 0 := by
      simpa [reduceParahoric] using v_apply_lt_one_of_mem_blockParahoric_update k.property hr
    simpa [Y] using apply_sum_colVector hx ⟨k.val, hk_mem⟩ {m} m (by simpa using h_row)
  · -- `Y ∅` is fixed by `P`, so the mean over `P` does not change it.
    have fixed : Y ∅ ∈ levelSpace ρ.ρ (blockParahoric (min m)) :=
      mem_levelSpace.mpr fun k ↦ by simpa [Y] using apply_sum_colVector hx k ∅ m (by simp)
    simp [compactMean_eq_self _ fixed, φ_Y, q, tsub_tsub, add_comm, filter_le_eq_Ici]
  · -- The swap carries `Y {m}` to `Y {i}`; split off the term `j = i` of the count.
    let s : blockParahoric (F := F) (N := N) (min m) :=
      ⟨permGL (swap m i), permGL_swap_mem_blockParahoric_min hi⟩
    have h_row (r : Fin N) (hr : r ≠ m) : reduceParahoric m s i r = 0 := by
      simp [s, reduceParahoric, hr.symm]
    have swap_Y : ρ (permGL (swap m i)) (Y {m}) = Y {i} := by
      simpa [Y, s] using apply_sum_colVector hx s {m} i (by simpa using h_row)
    have indices : ({j | m ≤ j ∧ {i} ⊆ Iic j} : Finset (Fin N)) = Ici i := by grind
    rw [swap_Y, φ_Y, indices, ← sum_Ioi_add_eq_sum_Ici, mul_sum]
    -- For `j > i` the set `{j, i}` has two elements, which gives one more factor `1 - q⁻¹`.
    congr! 2 with j hj
    · rw [show #(insert j {i}) = 2 from card_pair (mem_Ioi.mp hj).ne']
      simp [q, tsub_tsub, add_comm]
      ring
    · simp [q, tsub_tsub, add_comm]

end New

/-!
## A Hecke operator on eigenvectors of the stabiliser of a line

* `New.Patching.exists_clear_first_row`: one element of `New.proIwahori` clears the first row of a
  matrix in this stabiliser.
* `New.Patching.conj_diagGL_mulSingle_zero_mem_blockParahoric`: if the first row of a matrix of this
  stabiliser is cleared, its conjugate by `diag (ϖ, 1, …, 1)` lies in the stabiliser.
* `New.Patching.parahoricEigenspace_mem_invtSubmodule`: the Hecke operator of `diag (ϖ, 1, …, 1)`
  keeps the `proIwahori`-fixed vectors on which the stabiliser acts through a function of the top
  left entry.
-/

section HeckeOnLineStabiliser

open Valued WithZero Matrix Subgroup Pi

namespace New.Patching

variable {E : Type*} [Field E] [NumberField E] {w : FinPlace E} {N : ℕ} [NeZero N]
  {g : GL (Fin N) (LocField w)} (ρ : Rep ℂ (GL (Fin N) (LocField w))) [IsSmoothRep ρ.ρ]

/-- One row operation clears the first row: if `g` lies in `blockParahoric (min 1)`, some `u` in
`proIwahori` makes the first row of `u * g` vanish off the corner. -/
lemma exists_clear_first_row (hg : g ∈ blockParahoric (min 1)) :
    ∃ u ∈ proIwahori, ∀ j ≠ (0 : Fin N), (u * g :) 0 j = 0 := by
  obtain ⟨hg_int, hg_below_small⟩ := mem_blockParahoric.mp hg
  have h_int (j : Fin N) : v (g⁻¹ 0 j) ≤ 1 := (v.mem_integer_iff _).mp (hg_int.isIntMatrix_inv 0 j)
  -- some `g⁻¹ 0 r` and `g r 0` are both units, and `g r 0` is not a unit for `r ≠ 0`
  have h_unit : v (g⁻¹ 0 0) = 1 := by grind [exists_v_entry_eq_one_of_mem_intGL hg_int 0]
  have h_ne : g⁻¹ 0 0 ≠ 0 := by grind [one_ne_zero]
  -- `u` is the identity with first row replaced by that of `g⁻¹`, scaled to have corner entry `1`
  let u : Matrix (Fin N) (Fin N) (LocField w) := updateRow 1 0 ((g⁻¹ 0 0)⁻¹ • g⁻¹ 0)
  have hu : IsUnit u.det := by simpa [u, ← cramer_transpose_apply] using h_ne
  refine ⟨.mk'' u hu, ?_, fun j hj ↦ ?_⟩
  · -- `-coe_units_inv` keeps the entries of `g⁻¹` in the form of `h_unit` and `h_int`
    simp [u, mem_proIwahori, h_unit, Matrix.one_apply, apply_ite v, updateRow_apply, -coe_units_inv]
    grind [one_pos, sub_self]
  · -- the first row of `u g` is a multiple of the first row of `g⁻¹ g = 1`
    simp [u, updateRow_mul, smul_vecMul, ← mul_apply_eq_vecMul, hj.symm]

/-- The vectors fixed by the pro-p Iwahori group on which each `k` in the parahoric subgroup of the
level function `f` acts by the scalar `c k`. -/
noncomputable def parahoricEigenspace (f : ℕ → ℕ) (c : GL (Fin N) (LocField w) → ℂ) :
    Submodule ℂ ρ :=
  levelSpace ρ.ρ proIwahori ⊓
    { carrier := {z : ρ | ∀ k ∈ blockParahoric f, ρ k z = c k • z}
      add_mem' := by simp_all
      zero_mem' := by simp
      smul_mem' := by simp_all [smul_comm (c _)] }

/-- For a uniformiser `ϖ` and `t = diag (ϖ, 1, …, 1)`: if `m` lies in `blockParahoric (min 1)` and
its first row vanishes off the corner, then `t⁻¹ * m * t` lies in `blockParahoric (min 1)`. -/
lemma conj_diagGL_mulSingle_zero_mem_blockParahoric {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = exp (-1))
    {m : GL (Fin N) (LocField w)} (hm : m ∈ blockParahoric (min 1)) (h_row : ∀ j ≠ 0, m 0 j = 0) :
    (diagGL (mulSingle 0 ϖ))⁻¹ * m * diagGL (mulSingle 0 ϖ) ∈ blockParahoric (min 1) := by
  -- conjugation by `t` only scales row `0` and column `0`, and row `0` of `m` is cleared
  set d : Fin N → (LocField w)ˣ := mulSingle 0 ϖ
  have h_log_le (a b : Fin N) : m a b = 0 ∨
      (v (d b).val).log + (if min 1 (b : ℕ) < min 1 (a : ℕ) then 1 else 0) ≤
        (v (d a).val).log + if min 1 (b : ℕ) < min 1 (a : ℕ) then 1 else 0 := by
    grind [Units.val_one, log_one, log_exp]
  simpa using (conj_monomial_mem_blockParahoric d 1 ⊤ ⟨hm, fun _ ↦ trivial⟩ h_log_le).left

/-- For a uniformiser `ϖ` (`v ϖ = exp (-1)`) and `t = diag (ϖ, 1, …, 1)`, the Hecke operator of the
double coset of `t` under `proIwahori` keeps `parahoricEigenspace ρ (min 1) (χ ∘ (· 0 0))`. This
space consists of the `proIwahori`-fixed vectors on which each `k` in the parahoric subgroup of the
level function `min 1` acts by the scalar `χ (k 0 0)`. That parahoric is the `k` in `GL_N(𝒪)` with
`k i 0` in the maximal ideal for `i ≠ 0`. -/
lemma parahoricEigenspace_mem_invtSubmodule {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = exp (-1))
    {χ : LocField w → ℂ} :
    let t : GL (Fin N) (LocField w) := diagGL (mulSingle 0 ϖ)
    parahoricEigenspace ρ (min 1) (χ ∘ fun k : GL (Fin N) (LocField w) ↦ k 0 0) ∈
      (heckeCoset ρ.ρ proIwahori t).invtSubmodule := by
  -- Up to a scalar, `heckeCoset ρ.ρ proIwahori t y` is the mean of `ρ t y` over `proIwahori`. This
  -- is also the mean over the stabiliser `S` of `y` in the parahoric subgroup
  -- `blockParahoric (min 1)`, and we compute the action of the parahoric subgroup on that mean.
  intro t y ⟨hy_fixed, (hy : ∀ k ∈ blockParahoric (min 1), ρ k y = χ (k 0 0) • y)⟩
  have h_fix : ∀ u ∈ proIwahori, ρ u y = y := fun u hu ↦ by simpa using hy_fixed ⟨u, hu⟩
  set P : Subgroup (GL (Fin N) (LocField w)) := blockParahoric (min 1)
  have h_le : proIwahori ≤ P := proIwahori_le_blockParahoric (by omega)
  let Stab : Subgroup (GL (Fin N) (LocField w)) := (MulAction.stabilizer _ y).comap ρ.ρ.toHomUnits
  let S : Subgroup (GL (Fin N) (LocField w)) := P ⊓ Stab
  -- the stabiliser of `y` is open, so closed, and the parahoric subgroup is compact
  have hS_compact : CompactSpace S :=
    isCompact_iff_compactSpace.mp <| isCompact_residuePreimage.inter_right <|
      isClosed_of_isOpen Stab (isOpen_of_mem_nhds Stab (IsSmoothRep.eventually_fixed y))
  -- the parahoric subgroup acts on `y` by scalars, so it conjugates `proIwahori` into `S`
  have h_conj (k g : GL (Fin N) (LocField w)) (hk : k ∈ P) (hg : g ∈ proIwahori) :
      k⁻¹ * g * k ∈ S := by
    have h_eq : ρ g (ρ k y) = ρ k y := by simp [hy k hk, h_fix g hg]
    have h_stab : ρ (k⁻¹ * g * k) y = y := by simp [h_eq]
    exact ⟨P.mul_mem (P.mul_mem (P.inv_mem hk) (h_le hg)) hk, h_stab⟩
  -- if the first row of `m` is cleared, then `t⁻¹ * m * t` is again parahoric, with the same
  -- first entry; so both act on `y` by the same scalar
  have h_comm (m : GL (Fin N) (LocField w)) (hm : m ∈ P) (h_row : ∀ j ≠ 0, m 0 j = 0) :
      ρ m (ρ t y) = ρ t (ρ m y) := by
    have h_conj_mem : t⁻¹ * m * t ∈ P := conj_diagGL_mulSingle_zero_mem_blockParahoric hϖ hm h_row
    have h_entry : (t⁻¹ * m * t) 0 0 = m 0 0 := by simp [t, ← map_inv, mul_comm]
    calc ρ m (ρ t y) = ρ t (ρ (t⁻¹ * m * t) y) := by simp
      _ = ρ t (ρ m y) := by rw [hy _ h_conj_mem, hy _ hm, h_entry]
  have h_apply_mean (k : GL (Fin N) (LocField w)) (hk : k ∈ P) :
      ρ k (compactMean ρ.ρ S (ρ t y)) = compactMean ρ.ρ proIwahori (ρ t (ρ k y)) :=
    calc _ = compactMean ρ.ρ proIwahori (ρ k (compactMean ρ.ρ S (ρ t y))) := by
          -- the vector is fixed by `proIwahori`, since `k⁻¹ * g * k ∈ S` for `g ∈ proIwahori`
          refine (compactMean_eq_self _ fun g ↦ ?_).symm
          simpa [Representation.inv_apply_eq_iff] using
            apply_compactMean (ρ := ρ.ρ) (h_conj k g hk g.prop) (ρ t y)
      _ = compactMean ρ.ρ proIwahori (ρ t (ρ k y)) := by
          -- for `g ∈ S`, clear the first row of `k * g` by a `u ∈ proIwahori` and move it past `t`
          refine map_compactMean_of_const (compactMean ρ.ρ proIwahori ∘ₗ ρ.ρ k)
            fun g ⟨hg, (hgy : ρ g y = y)⟩ ↦ ?_
          obtain ⟨u, hu, h_row⟩ := exists_clear_first_row (mul_mem hk hg)
          have h_move : ρ (u * (k * g)) (ρ t y) = ρ t (ρ (u * (k * g)) y) :=
            h_comm _ (mul_mem (h_le hu) (mul_mem hk hg)) h_row
          simpa [hu, hgy, hy k hk, h_fix u hu] using congrArg (compactMean ρ.ρ proIwahori) h_move
  have h_avg : compactMean ρ.ρ S (ρ t y) = compactMean ρ.ρ proIwahori (ρ t y) := by
    simpa using h_apply_mean 1 (one_mem _)
  -- so a parahoric `k` multiplies the mean over `proIwahori` by `χ (k 0 0)`
  have h_eigen (k : GL (Fin N) (LocField w)) (hk : k ∈ P) :
      ρ k (compactMean ρ.ρ proIwahori (ρ t y)) =
        χ (k 0 0) • compactMean ρ.ρ proIwahori (ρ t y) := by
    simpa [h_avg, hy k hk] using h_apply_mean k hk
  -- `proIwahori` fixes the mean, and the Hecke operator is `w.q ^ (N - 1)` times it
  rw [Submodule.mem_comap, (heckeCoset_mulSingle_zero_eq (ρ := ρ.ρ) hϖ hy_fixed).right]
  exact Submodule.smul_mem _ _ ⟨compactMean_mem_levelSpace _, h_eigen⟩

end New.Patching

end HeckeOnLineStabiliser

/-!
## Unramified sorted exponents on spherical vectors

The proof descends from `GL_N(𝒪)` to the Iwahori group through the parahoric groups
`New.blockParahoric (min m)`, using the vectors built in `New.exists_compactMean_and_swap_eq_sum`.
-/

section SphericalExponent

open WithZero Valued Finset Equiv Pi Function

/-- Let `p` lie in the parahoric subgroup `blockParahoric (min m)`, with column `m` in `𝔭` off the
diagonal, and let `b = diag (1, …, ϖ⁻¹, …, 1)` with `ϖ⁻¹` at `m`, for a uniformiser `ϖ`. Then
`b⁻¹ p b` lies in the parahoric subgroup `blockParahoric (update (min m) m N)`, whose row `m` lies
in `𝔭` off the diagonal. -/
lemma New.conj_diagGL_mulSingle_mem_blockParahoric {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {N : ℕ} {m : Fin N} {ϖ : Fˣ} (hϖ : v ϖ.val = exp (-1))
    {p : GL (Fin N) F} (hp : p ∈ blockParahoric (min (m : ℕ)))
    (hp_col : ∀ r ≠ m, v (p r m) < 1) :
    (diagGL (mulSingle m ϖ⁻¹))⁻¹ * p * diagGL (mulSingle m ϖ⁻¹) ∈
      blockParahoric (update (min (m : ℕ)) m N) := by
  -- `p` lies in the parahoric of the level function that is `min i m + 1` off `m` and `0` at `m`;
  -- conjugation by `b` multiplies row `m` by `ϖ` and divides column `m` by `ϖ`.
  let c : ℕ → ℕ := update (min (m : ℕ)) m N
  let c' : ℕ → ℕ := update (fun i : ℕ ↦ min i m + 1) m 0
  set d : Fin N → Fˣ := mulSingle m ϖ⁻¹ with hd
  have hp_level : p ∈ blockParahoric c' := by grind
  have h_log_le (a b : Fin N) : p a b = 0 ∨
      log (v (d b).val) + (if c b < c a then 1 else 0) ≤
        log (v (d a).val) + if c' b < c' a then 1 else 0 := by
    simp [c, c', hd, apply_ite (α := Fˣ), apply_ite v, apply_ite log, hϖ, mulSingle_apply,
      update_apply]
    lia
  simpa using (conj_monomial_mem_blockParahoric d 1 ⊤ ⟨hp_level, fun _ ↦ trivial⟩ h_log_le).left

/-- For an exponent `l` of character `torusChar θ`, a vector `z` fixed by the parahoric subgroup
`blockParahoric (update (min m) m N)` and `b = diag (1, …, ϖ⁻¹, …, 1)` with `ϖ⁻¹` at `m`, one has
`l ((m i) b z) = θ_i(ϖ)⁻¹ q ^ (N - 1 - i) l ((m i) z)`. Here `(m i)` is the permutation matrix
`permGL (Equiv.swap m i)` and `q` is the order of the residue field. -/
lemma New.IsExponent.apply_swap_diagGL_mulSingle {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ : Fˣ}
    {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} (hl : IsExponent ρ (torusChar θ) l)
    (hϖ : v ϖ.val = exp (-1)) {m : Fin N} {z : ρ}
    (hz : z ∈ levelSpace ρ.ρ (blockParahoric (update (min (m : ℕ)) m N))) (i : Fin N) :
    l (ρ (permGL (Equiv.swap m i)) (ρ (diagGL (mulSingle m ϖ⁻¹)) z)) =
      (θ i ϖ).val⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ i.rev.val * l (ρ (permGL (Equiv.swap m i)) z) := by
  -- `(m i) b = diag (mulSingle i ϖ⁻¹) (m i)`, which `apply_monomial_translate` evaluates.
  set t : Fin N → Fˣ := mulSingle i ϖ⁻¹
  set σ : Perm (Fin N) := Equiv.swap m i
  have h_val_le (a b : Fin N) (h_lt : σ b < σ a) : v (t (σ b)).val ≤ v (t (σ a)).val ∨
      update (min (m : ℕ)) m N a ≤ update (min (m : ℕ)) m N b ∧
        v (t (σ b)).val ≤ v (t (σ a)).val * exp 1 := by
    simp +decide [t, σ, apply_ite, ite_apply, hϖ, mulSingle_apply, update_apply]
    grind
  have h_prod : permGL σ * diagGL (mulSingle m ϖ⁻¹) = diagGL t * permGL σ := by
    simp [t, σ, diagGL_mul_permGL, mulSingle_comp_equiv]
  have h_char : (torusChar θ t : ℂ) = (θ i ϖ).val⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ i.rev.val := by
    simp [t, hϖ, normAbsChar]
  rw [← Module.End.mul_apply, ← map_mul, h_prod, ← h_char]
  exact hl.apply_monomial_translate hϖ hz And.left σ h_val_le

/-- The descent step, for an exponent `(torusChar θ, l)` with `‖θ_i(ϖ)‖` non-increasing in `i`. Let
`l` be Iwahori-invariant and vanish on the averages over the parahoric `P = blockParahoric (min m)`,
and let `x` be fixed by the `p ∈ P` whose column `m` lies in `𝔭` off the diagonal. Write `(m i)` for
the permutation matrix `permGL (Equiv.swap m i)`. If `l ((m i) x) = 0` for all `i ≥ j` (where
`j : Fin (N + 1)`, so that `j = N` asks nothing), then `l x = 0`. -/
lemma New.IsExponent.eq_zero_of_apply_permGL_swap_eq_zero {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ : Fˣ}
    {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} (hl : IsExponent ρ (torusChar θ) l)
    (hϖ : v ϖ.val = exp (-1)) (hθ_anti : Antitone fun i : Fin N ↦ ‖(θ i ϖ).val‖)
    (h_invariant : ∀ k ∈ blockParahoric (min N), ∀ z : ρ, l (ρ k z) = l z) {m : Fin N}
    (h_mean_eq_zero : ∀ y : ρ, l (compactMean ρ.ρ (blockParahoric (min m)) y) = 0)
    (j : Fin (N + 1)) (x : ρ)
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (h_swap : ∀ i : Fin N, j ≤ i.castSucc → l (ρ (permGL (Equiv.swap m i)) x) = 0) :
    l x = 0 := by
  -- Induction on `j`. Write `l_i = l ∘ (m i)`. From `x` one builds `x'` of the same kind, killed
  -- by one more `l_i`; then `l x' = 0` and `l x ≠ 0` force `θ_j(ϖ) = q θ_m(ϖ)`, against `hθ_anti`.
  induction j using Fin.induction generalizing x with
  | zero => simpa [← Perm.one_def] using h_swap m bot_le
  | succ j ih =>
    by_contra h_ne
    have hmj : m ≤ j :=
      le_of_not_gt fun h_lt ↦ h_ne (by simpa [← Perm.one_def] using h_swap m (by grind))
    -- Put `a i = (q - 1) q ^ i l_i x`. There are an average over `P` on which `l` is
    -- `∑_{i ≥ m} a i`, and a vector `z` fixed by the `p ∈ P` with row `m` in `𝔭` off the diagonal,
    -- with `l_i z = a i + (1 - 1 / q) ∑_{i' > i} a i'` for `i ≥ m`.
    set q : ℂ := ↑(Nat.card 𝓀[F]) with hq
    let a (i : Fin N) : ℂ := q ^ N * ((1 - q⁻¹) / q ^ i.rev.val) * l (ρ (permGL (Equiv.swap m i)) x)
    obtain ⟨y, z, hz, hy_sum, hz_sum⟩ :
        ∃ y : ρ, ∃ z ∈ levelSpace ρ.ρ (blockParahoric (update (min m) m N)),
          l (compactMean ρ.ρ (blockParahoric (min m)) y) = ∑ i ≥ m, a i ∧
          ∀ i ≥ m, l (ρ (permGL (Equiv.swap m i)) z) = (1 - q⁻¹) * ∑ i' > i, a i' + a i :=
      exists_compactMean_and_swap_eq_sum hx h_invariant
    have hq_lt : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
    have hq_zero : q ≠ 0 := Nat.cast_ne_zero.mpr hq_lt.ne_bot
    have hq_one : q - 1 ≠ 0 := by simpa [hq, sub_eq_zero] using hq_lt.ne'
    let b : GL (Fin N) F := diagGL (mulSingle m ϖ⁻¹)
    have h_shift (i : Fin N) : l (ρ (permGL (Equiv.swap m i)) (ρ b z)) =
        (θ i ϖ).val⁻¹ * q ^ i.rev.val * l (ρ (permGL (Equiv.swap m i)) z) :=
      hl.apply_swap_diagGL_mulSingle hϖ hz i
    let x' : ρ := (θ j ϖ).val • ρ b z - q ^ N • (1 - q⁻¹) • x
    -- Conjugation by `b⁻¹` carries the group fixing `x` into the group fixing `z`.
    have hx' (p : GL (Fin N) F) (hp : p ∈ blockParahoric (min m))
        (hp_col : ∀ r ≠ m, v (p r m) < 1) : ρ p x' = x' := by
      simpa [x', b, hx p hp hp_col, Representation.inv_apply_eq_iff] using
        hz ⟨b⁻¹ * p * b, New.conj_diagGL_mulSingle_mem_blockParahoric hϖ hp hp_col⟩
    -- For `i ≥ j` the terms beyond `i` vanish; the two parts of `l_i x'` cancel if `i = j` and are
    -- both zero if `i > j`.
    have h_swap' (i : Fin N) (hi : j.castSucc ≤ i.castSucc) :
        l (ρ (permGL (Equiv.swap m i)) x') = 0 := by
      have h_beyond : ∑ i' > i, a i' = 0 :=
        sum_eq_zero fun i' hi' ↦ by simp [a, h_swap i' (by grind)]
      have hz_i : l (ρ (permGL (Equiv.swap m i)) z) = a i := by
        rw [hz_sum i (hmj.trans hi), h_beyond, mul_zero, zero_add]
      obtain rfl | h_lt : j = i ∨ j < i := j.eq_or_lt_of_le hi
      · simp [x', h_shift, hz_i, a, field]
      · simp [x', h_shift, hz_i, a, h_swap i h_lt]
    have hx'_zero :
        (θ j ϖ).val * l (ρ (permGL (Equiv.swap m m)) (ρ b z)) = q ^ N * ((1 - q⁻¹) * l x) := by
      simpa [x', sub_eq_zero, ← Perm.one_def] using ih x' hx' h_swap'
    -- By `h_mean_eq_zero` the terms beyond `m` add up to `-a m`, so `l z = a m / q`.
    have hz_m : l (ρ (permGL (Equiv.swap m m)) z) = a m / q := by
      rw [h_mean_eq_zero y, ← sum_Ioi_add_eq_sum_Ici, eq_comm, add_eq_zero_iff_eq_neg] at hy_sum
      rw [hz_sum m le_rfl, hy_sum]
      ring
    -- Both sides of `hx'_zero` are now multiples of `q ^ N * (1 - 1 / q) * l x ≠ 0`.
    have h_root : θ j ϖ = q * θ m ϖ := by
      rw [h_shift, hz_m] at hx'_zero
      simp only [a, swap_self, ← Perm.one_def, map_one, Module.End.one_apply] at hx'_zero
      field_simp at hx'_zero
      grind
    simpa [h_root, hq, hq_lt.not_ge] using hθ_anti hmj

/-- Let `l` be an exponent of the smooth representation `ρ` with character `torusChar θ`. That is,
`l` is `proIwahori`-invariant and `l (ρ t x) = ∏ i, θ i (t i) |t i| ^ (N - 1 - i) · l x` for
`proIwahori`-fixed `x` and dominant diagonal `t`. Assume all `θ i` are trivial on the units of `𝒪`
and `‖θ i ϖ‖` is non-increasing in `i` for the uniformiser `ϖ`. If `l` vanishes on the vectors fixed
by `GL_N(𝒪)`, then `l` is zero: a converse to the fact that spherical representations have a sorted
exponent of unramified characters.

This is a form, in terms of exponents, of one direction of the description of spherical
representations of `GL_N` in the Langlands–Zelevinsky classification: a nonzero sorted unramified
exponent forces a spherical vector. -/
lemma New.IsExponent.eq_zero_of_eq_zero_on_spherical {F : Type*} [Field F] [Valued F ℤᵐ⁰]
    [CompactSpace 𝒪[F]] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {ϖ : Fˣ}
    {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} {x : ρ} (hϖ : v ϖ.val = exp (-1))
    (hl : IsExponent ρ (torusChar θ) l)
    (hθ_unit : ∀ y : Fˣ, v y.val = 1 → ∀ i : Fin N, (θ i y).val = 1)
    (hθ_anti : Antitone fun i : Fin N ↦ ‖(θ i ϖ).val‖)
    (h_sph : ∀ y ∈ levelSpace ρ.ρ (intGL (Fin N) 𝒪[F]), l y = 0) :
    l x = 0 := by
  -- `l` is invariant under the Iwahori group `blockParahoric (min N)`: an element of it is a
  -- diagonal matrix of units times a pro-`p` Iwahori element, and `θ` is trivial on units.
  have h_invariant (k : GL (Fin N) F) (hk : k ∈ blockParahoric (min N)) (z : ρ) :
      l (ρ k z) = l z := by
    have hk_int : k ∈ intGL (Fin N) 𝒪[F] := (mem_blockParahoric.mp hk).left
    have h_val_diag (i : Fin N) : v (k i i) = 1 := by
      grind [exists_v_entry_eq_one_of_mem_intGL hk_int i, inv_mem hk, one_pos]
    have h_diag_ne (i : Fin N) : k i i ≠ 0 := fun h_zero ↦ by simpa [h_zero] using h_val_diag i
    let d (i : Fin N) : Fˣ := (Units.mk0 (k i i) (h_diag_ne i))⁻¹
    have h_dk_mem : diagGL d * k ∈ proIwahori := by
      simp_all [d, mem_intGL_iff_det, mem_proIwahori_iff_blockParahoric, mem_blockParahoric]
    -- `θ` is trivial on the unit entries of `d`, so `diagGL d` does not change the values of `l`
    have h_char_d : (torusChar θ d : ℂ) = 1 := by
      simp [d, torusChar, monoidHomMulEquiv, hθ_unit, h_val_diag, normAbsChar]
    calc l (ρ k z) = l (ρ (diagGL d) (ρ k z)) := by
          rw [hl.apply_diagGL_unit (by simp [d, h_val_diag]), h_char_d, one_mul]
      _ = l (ρ (diagGL d * k) z) := by rw [map_mul, Module.End.mul_apply]
      _ = l z := hl.apply_proIwahori _ h_dk_mem z
  -- By induction on `m`, `l` vanishes on the averages over each parahoric `blockParahoric (min m)`.
  have h_mean_eq_zero (m : Fin (N + 1)) (y : ρ) :
      l (compactMean ρ.ρ (blockParahoric (min m)) y) = 0 := by
    induction m using Fin.induction generalizing y with
    | zero => simp_all [mem_blockParahoric]
    | succ m ih =>
      -- There is no `i ≥ N`, so at `j = N` the descent step assumes no vanishing. The `p` in
      -- `blockParahoric (min m)` with column `m` in `𝔭` off the diagonal lie in
      -- `blockParahoric (min (m + 1))`, so they fix the mean.
      refine hl.eq_zero_of_apply_permGL_swap_eq_zero hϖ hθ_anti h_invariant ih (.last N) _ ?_
        (by simp)
      grind [New.apply_compactMean]
  rw [← map_compactMean_of_const l fun k hk ↦ h_invariant k hk x]
  exact h_mean_eq_zero (Fin.last N) x

end SphericalExponent

end

end GrhPort6

-- Lib.GaloisRep.LocalGlobal.IwahoriCompatibility
section GrhPort7

/-!
# Local-global compatibility at split places for Iwahori eigencharacters and parahoric types

Let `r` be an `ℓ`-adic Galois representation attached to an eigenform on a definite unitary group
over a CM field `E`, and let `w` be a split place. Level information on the form at `w` gives
polynomials that kill geometric Frobenius and inertia elements under `r`, in the sense of
`New.GaloisRep.PolyKillsAt`. At pro-`p` Iwahori level, with eigencharacter `New.torusChar ξ`, the
characters `ξ i` are tamely ramified and, when sorted, give the roots of such polynomials. For `w`
not above `ℓ`, when a parahoric subgroup acts by scalars there are analogous polynomials for the
Frobenius and inertia matrices. For the stabiliser in `GL_N(𝒪_w)` of a line modulo `w`, the Hecke
operator of `diag (ϖ, 1, …, 1)` acts like Frobenius on the image of `T - 1`, for the matrix `T` of
an inertia element, in the sense of an identity between traces. Here `p` is the residue
characteristic of `w`.

## Main definitions and results

* `New.GaloisRep.Attached.local_global_of_eigencharacter`: the main result, for `ξ i` sorted by size
  at a uniformiser.
* `New.Patching.IsParahoricCompatible`: commuting matrices `F`, `T` are killed by polynomials read
  off given scalars and an exponent that is not zero on a given vector.
* `New.Patching.isParahoricCompatible_galRep`: the Frobenius and inertia matrices have this property
  for a non-zero pro-`p` Iwahori fixed form on which a parahoric subgroup acts by scalars that tell
  its blocks apart.
* `New.Patching.hecke_eq_frob_on_parahoricEigenspace`: for the stabiliser in `GL_N(𝒪_w)` of a line
  modulo `w`, acting by a scalar character that is not of order dividing `N !` at the unit, the
  Hecke operator of `diag (ϖ, 1, …, 1)` acts like Frobenius on the image of `T - 1`, with `T` the
  inertia matrix, in the sense of an identity between traces.

Notions from other files:
* `New.GaloisRep.PolyKillsAt r A s P`: `P (r s) = 0` if `ℓ` is a unit at `A`; above `ℓ`, for every
  Weil pair `(s, k)`, `r` is potentially crystalline and `P` kills `New.Period.linearFrob`.
* `New.IsFrob A q σ`: `σ` stabilises `A` and acts as `x ↦ x ^ q` on its residue field.
* `New.Patching.localFormRep V κ hw`: the representation of `GL_N(E_w)`, with `N` the cardinality
  of `n`, on the forms of weight `κ` on `V` at the split place `w`.
* `New.IsIwahoriEigen ρ ξ x`: `x ≠ 0` is fixed by the pro-`p` Iwahori subgroup, and
  `U_t x = ξ t • x` for dominant diagonal `t`.
* `New.torusChar θ`: the character `t ↦ ∏ i, θ i (t i) * |t i| ^ (N - 1 - i)` of the diagonal torus
  of `GL_N`.

## Relation to the literature

Known; see `Lib.GaloisRep.LocalGlobal.LabelCompatibility` for sources.
-/

/-!
## Compatibility for a sorted Iwahori eigencharacter

Let `f` be an eigenform on the standard definite unitary group over the CM field `E`, `r` an
`ℓ`-adic Galois representation attached to it (`New.GaloisRep.Attached`), `w` a split place and `A`
a place of `Ω` above `w`. Suppose that at `w` the form is an eigenvector at the pro-`p` Iwahori
level (`New.IsIwahoriEigen`) for the torus character `New.torusChar ξ`, that is
`t ↦ ∏ i, ξ i (t i) * |t i| ^ (N - 1 - i)` with `N` the cardinality of `n`.
-/

namespace New

open Polynomial Valued Subgroup WithZero QuotientGroup Period Patching Fintype ComplexOrder Ideal
  MonoidHom Set Finite Algebra QZChar Int

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Field E] [CMType E]
  {w : FinPlace E} [Fintype n] [DecidableEq n]
  {κ : Weight E} {P : FinPlace E → ℂ[X]} {ξ : Fin (card n) → (LocField w)ˣ →* ℂˣ}
  {hw : Star.star w ≠ w} {f : (stdSpace E n).forms κ}

/-- Let `f` be a pro-`p` Iwahori eigenvector at `w` with eigencharacter `torusChar ξ`. Then the
absolute value and the characters `ξ i` are trivial on the `y` congruent to `1` modulo `w`. -/
lemma IsIwahoriEigen.apply_eq_one_of_principal_unit
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    {y : (LocField w)ˣ} (hy : v (y.val - 1) < 1) :
    normAbsChar.prod (MonoidHom.pi ξ) y = 1 := by
  obtain ⟨hf_ne, hf_fixed, hU⟩ := hf_iwahori
  have hy_val : v y.val = 1 := by simpa using v.map_one_add_of_lt hy
  -- The diagonal matrix `t` with `y` at `i` is dominant and lies in the pro-`p` Iwahori subgroup,
  -- so `U_t` is the identity on `f` and its eigenvalue is `1`.
  have h_torus_one (i : Fin (card n)) : (torusChar ξ (Pi.mulSingle i y)).val = 1 := by
    have h_dom : Pi.mulSingle i y ∈ dominantTorus := by
      simp [dominantTorus, Monotone, apply_ite, hy_val, Pi.mulSingle_apply]
    have h_mem : diagGL (Pi.mulSingle i y) ∈ proIwahori :=
      diagGL_mem_proIwahori.2 fun j ↦ by rcases eq_or_ne j i with rfl | hj <;> simp [*]
    have h_smul : (torusChar ξ (Pi.mulSingle i y)).val • f = f := by
      rw [← hU _ h_dom, compactMean_apply h_mem, compactMean_eq_self _ hf_fixed]
    exact smul_left_injective ℂ hf_ne (h_smul.trans (one_smul ℂ f).symm)
  simpa [normAbsChar, hy_val, funext_iff] using h_torus_one

/-- Let `f` be a pro-`p` Iwahori eigenvector at `w` with eigencharacter `torusChar ξ`. Then the
absolute value and the characters `ξ i` kill the `(q - 1)`-th power of every local unit, where
`q = w.q` is the size of the residue field. -/
lemma IsIwahoriEigen.char_pow_q_sub_one_eq_one
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    (y : (LocField w)ˣ) (hy : v y.val = 1) :
    normAbsChar.prod (MonoidHom.pi ξ) (y ^ (w.q - 1)) = 1 := by
  -- Fermat's little theorem in the residue field: `y ^ (w.q - 1)` is `1` modulo `w`,
  -- so `IsIwahoriEigen.apply_eq_one_of_principal_unit` applies to it.
  let a : (ResField w)ˣ :=
    .mk0 ⟦⟨y.val, hy.le⟩⟧ (mt residue_eq_iff_valuation_sub_lt_one.1 (by simp [hy]))
  have h_pow : (a : ResField w) ^ (w.q - 1) = 1 := by
    rw [← card_ResField]
    exact algebraMap_pow_card_pred_eq_one a
  exact hf_iwahori.apply_eq_one_of_principal_unit (residue_eq_iff_valuation_sub_lt_one.1 h_pow)

omit [PadicIso ℓ] [CMType E] in
/-- Let `s`, `φ` lie in the decomposition group of a place `A` above `w`, with `φ` a Frobenius. If
`∏ (X - a i)` kills `φ⁻¹`, with `a i ≠ 0`, and `∏ (X - α i * a i ^ m)` kills `s * φ⁻¹ ^ m` for all
`m > 0`, then `∏ (X - α i)` kills `s`. Here "kills" is `New.GaloisRep.PolyKillsAt` for `r`:
vanishing at the matrix away from `ℓ`, at the linear Frobenius above `ℓ`. -/
lemma GaloisRep.PolyKillsAt.of_mul_frob_pow [EmbeddedNumberField E] {r : GalRep ℓ E n}
    {A : ClosurePlace} {N : ℕ} {α a : Fin N → PadicAlgCl ℓ}
    {s φ : decompGroup Gal(Ω/E) A} (hA : IsPlaceOver A w) (hφ : IsFrob A w.q φ.val)
    (ha : ∀ i : Fin N, a i ≠ 0) (hφa : PolyKillsAt r A (φ⁻¹).val (∏ i : Fin N, (X - C (a i))))
    (hpow : ∀ m > (0 : ℕ),
      PolyKillsAt r A (s * φ⁻¹ ^ m).val (∏ i : Fin N, (X - C (α i * a i ^ m)))) :
    PolyKillsAt r A s.val (∏ i : Fin N, (X - C (α i))) := by
  -- Both clauses are `eval₂_prod_eq_zero_of_mul_pow`, the same statement for two elements of a
  -- ring: for the matrices `r s` and `r φ⁻¹` away from `ℓ`, and for `linearFrob` at `s` and at
  -- `φ⁻¹` above `ℓ`.
  refine ⟨fun hℓ ↦ ?_, ?_⟩
  · refine eval₂_prod_eq_zero_of_mul_pow (Algebra.commutes · (r s).val)
      (Algebra.commutes · (r φ⁻¹.val).val) (hφa.1 hℓ) ha fun m hm ↦ ?_
    change aeval ((r s).val * (r φ⁻¹.val).val ^ m) (∏ i : Fin N, (X - C (α i * a i ^ m))) = 0
    simpa using (hpow m hm).1 hℓ
  intro L _ d hs
  -- Above `ℓ` we have `w.q = ℓ ^ deg`, and `φ⁻¹` is a Weil element of degree `deg`.
  have hℓ_lt : A.valuation ℓ < 1 := by
    rw [show A = (intQpBar ℓ).comap L.e from L.inducesPlace.1.1.symm]
    exact valuation_comap_intQpBar_lt_one L.e
  obtain ⟨deg, hq, -⟩ := w.exists_q_eq_pow (hA.valuation_natCast_lt_one_iff.mp hℓ_lt)
  have hφW : IsWeilPair (L.toGp φ⁻¹) deg := by simpa [IsWeilPair, L.isFrob_iff, ← hq]
  obtain ⟨hpcr, hφ_kill⟩ := hφa.2 hφW
  refine ⟨hpcr, eval₂_prod_eq_zero_of_mul_pow (commute_coeffEnd_linearFrob hpcr hs)
    (commute_coeffEnd_linearFrob hpcr hφW) hφ_kill ha fun m hm ↦ ?_⟩
  -- `linearFrob` is multiplicative on Weil pairs.
  rw [← linearFrob_pow hpcr hφW, ← linearFrob_mul hpcr hs (hφW.pow m)]
  exact ((hpow m hm).2 (hs.mul (hφW.pow m))).2

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let the eigenform `f` for the system `P` of Hecke polynomials be a pro-`p` Iwahori eigenvector
at `w` with eigencharacter `torusChar ξ`. If the `ξ i` are unramified and `‖ξ i ϖ‖` is antitone in
`i` for a uniformiser `ϖ`, then some eigenform for the same system `P` is spherical at `w` with
Hecke roots `ξ i ϖ` (`New.HasHeckePolyAt`). -/
lemma IsIwahoriEigen.exists_hasHeckePolyAt
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {ϖ : (LocField w)ˣ} (he : IsEigenform f.val P)
    (hϖ : v ϖ.val = WithZero.exp (-1))
    (hunr : ∀ y : (LocField w)ˣ, v y.val = 1 → ∀ i : Fin (card n), (ξ i y).val = 1)
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i ϖ).val‖) :
    ∃ g : (stdSpace E n).forms κ,
      IsEigenform g.val P ∧
      HasHeckePolyAt g.val w hw (∏ i : Fin (card n), (X - C (ξ i ϖ).val)) := by
  -- `f` gives an exponent `(torusChar ξ, B u)` with `u` in the span of the translates of `f`, for
  -- an invariant scalar product `B`. The form is the mean `g` of `u` over `K = GL_N(𝒪_w)`: it is
  -- not zero by `IsExponent.eq_zero_of_eq_zero_on_spherical`, and Satake's formula
  -- `IsExponent.apply_partialHecke` gives its Hecke eigenvalues.
  let ρ : Rep.{0, 0, 0} ℂ (GL (Fin (card n)) (LocField w)) := localFormRep (stdSpace E n) κ hw
  obtain ⟨B, hB⟩ : ∃ B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ, IsUnitary ρ.ρ B := ⟨_, isUnitary_localFormRep⟩
  obtain ⟨u, hu_mem, hu_ne, hexp⟩ := hf_iwahori.exists_isExponent hB self_mem_cyclicSpan
  let K : Subgroup (GL (Fin (card n)) (LocField w)) := localIntGL (Fin (card n)) w
  let S : Submodule ℂ ρ := levelSpace ρ.ρ K
  let g : (stdSpace E n).forms κ := compactMean ρ.ρ K u
  have hg : g ∈ S := compactMean_mem_levelSpace u
  have B_g (y : ρ) (hy : y ∈ S) : B g y = B u y := by
    rw [hB.compactMean_adjoint, compactMean_eq_self y hy]
  have hg_ne : g ≠ 0 := fun hzero ↦ hu_ne <|
    hexp.eq_zero_of_eq_zero_on_spherical hϖ hunr hξ_antitone fun y hy ↦ by
      simp [← B_g y hy, hzero]
  -- The Hecke eigenvalues are `e_j (ξ i ϖ) / q ^ (j (j - 1) / 2)`, with `e_j` elementary symmetric.
  let roots : Multiset ℂ := List.ofFn fun i : Fin (card n) ↦ (ξ i ϖ).val
  let t (j : ℕ) : ℂ := roots.esymm j / w.q ^ j.choose 2
  refine ⟨g, he.of_mem_cyclicSpan (by simpa using compactMean_mem_cyclicSpan 1 hu_mem) hg_ne,
    hasHeckePolyAt_iff_localFormRep.mpr ⟨hg, t, ?_, fun j ↦ ?_⟩⟩
  · -- Vieta's formula
    rw [show ∏ i : Fin (card n), (X - C (ξ i ϖ).val) = (roots.map (X - C ·)).prod by
      simp [roots, List.map_ofFn, Fin.prod_ofFn, Function.comp_def],
      Multiset.prod_X_sub_X_eq_sum_esymm]
    have hq : ∀ (c : ℕ) (a : ℂ), (w.q : ℂ) ^ c * (a / (w.q : ℂ) ^ c) = a :=
      fun c a ↦ mul_div_cancel₀ a (pow_ne_zero c (Nat.cast_ne_zero.mpr w.q_ne_zero))
    simp [roots, t, heckePoly, mul_assoc, hq]
  -- Let `T` be the `j`-th Hecke operator and `T'` its adjoint, which commutes with `T` on spherical
  -- vectors. Satake's formula says that `B g (T y) = t j * B g y` for spherical `y`.
  let T : Module.End ℂ ρ := heckeGL ρ.ρ j
  let c : GL (Fin (card n)) (LocField w) → ℂ := (basicDoubleCoset (Fin (card n)) w j).indicator 1
  let T' : Module.End ℂ ρ := heckeFun ρ.ρ K fun a ↦ starRingEnd ℂ (c a⁻¹)
  have hbi : IsHeckeFunction K c := isHeckeFunction_basicDoubleCoset j
  have hbi' : IsHeckeFunction K _ := (hbi.heckeFun_adjoint B hg hB.2 hg).1
  have adjoint (y : ρ) (hy : y ∈ S) : B (T g) y = B g (T' y) :=
    (hbi.heckeFun_adjoint B hg hB.2 hy).2
  have satake (y : ρ) (hy : y ∈ S) : B g (T y) = t j * B g y := by
    rw [B_g (T y) (hbi.heckeFun_mem hy), B_g y hy,
      show T = partialHecke ρ.ρ 0 j from partialHecke_zero_eq_heckeGL.symm]
    exact hexp.apply_partialHecke hϖ hy bot_le j
  have normal : B (T g) (T g) = t j * B (T g) g := by
    rw [adjoint (T g) (hbi.heckeFun_mem hg), adjoint _ hg, ← satake (T' g) (hbi'.heckeFun_mem hg)]
    exact congrArg _ (hbi.heckeFun_comm hbi' hg).symm
  -- Hence `T g - t j • g` is orthogonal to `T g` and to `g`, so to itself.
  by_contra hne
  refine (hB.1 _ (sub_ne_zero.mpr hne)).ne' ?_
  change B (T g - t j • g) (T g - t j • g) = 0
  simp [normal, satake g hg]

/-- Let `f` be a pro-`p` Iwahori eigenvector at `w` with eigencharacter `torusChar ξ`. If
`‖ξ i (uniformizer w)‖` is antitone in `i`, so is `‖ξ i x‖` for `x` of order `k ≥ 0`. -/
lemma IsIwahoriEigen.antitone_norm
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E]
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i (uniformizer w)).val‖)
    {x : (LocField w)ˣ} {k : ℕ} (hx_val : v x.val = WithZero.exp (-k : ℤ)) :
    Antitone fun i : Fin (card n) ↦ ‖(ξ i x).val‖ := by
  intro i j hij
  -- `x / uniformizer w ^ k` is a unit, so `ξ i` kills its `(q - 1)`-th power.
  have h_unit : v (x / uniformizer w ^ k).val = 1 := by simp [hx_val]
  have h_killed : MonoidHom.pi ξ ((x / uniformizer w ^ k) ^ (w.q - 1)) = 1 :=
    congrArg Prod.snd (hf_iwahori.char_pow_q_sub_one_eq_one _ h_unit)
  have pow_eq : ∀ i : Fin (card n),
      (ξ i x).val ^ (w.q - 1) = (ξ i (uniformizer w)).val ^ (k * (w.q - 1)) := by
    simpa [div_pow, div_eq_iff, ← pow_mul, funext_iff, Units.ext_iff] using h_killed
  refine le_of_pow_le_pow_left₀ w.q_sub_one_pos.ne' (norm_nonneg _) ?_
  simpa [← norm_pow, pow_eq] using pow_le_pow_left₀ (norm_nonneg _) (hξ_antitone hij) _

/-- Let `f` be a pro-`p` Iwahori eigenvector at `w` with eigencharacter `torusChar ξ`. If `x` has
order `k > 0`, the `y` with `(|y|, ξ y)` a power of `(|x|, ξ x)` form a subgroup of finite index. -/
lemma IsIwahoriEigen.finiteIndex_comap_zpowers
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {x : (LocField w)ˣ} {k : ℕ}
    (hx_val : v x.val = WithZero.exp (-k : ℤ)) (hk : 0 < k) :
    ((zpowers (normAbsChar.prod (MonoidHom.pi ξ) x)).comap
      (normAbsChar.prod (MonoidHom.pi ξ))).FiniteIndex := by
  -- The subgroup contains the `k * (q - 1)`-th powers, which have finite index.
  have : NeZero (k * (w.q - 1)) := ⟨(mul_pos hk w.q_sub_one_pos).ne'⟩
  have : (powMonoidHom (α := (LocField w)ˣ) (k * (w.q - 1))).range.FiniteIndex :=
    ⟨(index_pow_local_le _ w).1⟩
  refine finiteIndex_of_le (H := (powMonoidHom (k * (w.q - 1))).range)
    (range_subset_iff.mpr fun y ↦ ⟨-(v y.val).log * (w.q - 1), ?_⟩)
  -- `x ^ (v y).log * y ^ k` is a unit, so its `(q - 1)`-th power is killed.
  have hunit : v (x ^ (v y.val).log * y ^ k).val = 1 := by
    rw [← exp_log (x := v (x ^ (v y.val).log * y ^ k).val) (v.ne_zero_iff.2 (Units.ne_zero _))]
    simp [hx_val, mul_comm]
  simpa [mul_zpow, zpow_mul, ← zpow_natCast, inv_eq_iff_mul_eq_one] using
    hf_iwahori.char_pow_q_sub_one_eq_one _ hunit

/-- Let `f` be a pro-`p` Iwahori eigenvector at `w` with eigencharacter `torusChar ξ`, and let `A`
be a place above `w`. If `y / x` is a unit and `x`, `y` have the same local Artin symbol at `A`,
then the absolute value and the `ξ i` agree at `x` and `y`. -/
lemma IsIwahoriEigen.eq_of_localArtin_eq
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {A : ClosurePlace} (hA : IsPlaceOver A w) {x y : (LocField w)ˣ}
    (hunit : v (y / x).val = 1) (hart : localArtin Gal(Ω/E) A w y = localArtin Gal(Ω/E) A w x) :
    normAbsChar.prod (MonoidHom.pi ξ) y = normAbsChar.prod (MonoidHom.pi ξ) x := by
  -- Take a uniformiser `π` in `E` and `z` with `z ^ (q - 1) = π`. The symbol of the unit `y / x` is
  -- trivial, so by the tame symbol `y / x` is congruent to `z / z = 1`.
  obtain ⟨π, hπ, -⟩ := hA.exists_uniformiser Gal(Ω/E)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E Ω π) w.q_sub_one_pos
  have hz_ne : z ≠ 0 := ne_zero_pow w.q_sub_one_pos.ne' (by simp [hz])
  have h_symb : localArtin Gal(Ω/E) A w (y / x) = 1 := (div_mem_ker_iff _).mpr hart
  have h_one : v ((y / x).val - 1) < 1 := by
    simpa [hz_ne] using
      hA.valuation_sub_lt_one_iff_of_localArtin_eq (s := 1) (x := 1) (hA.isUniformiser_iff.mpr hπ)
        hunit h_symb hz
  exact (div_mem_ker_iff _).mp (hf_iwahori.apply_eq_one_of_principal_unit h_one)

omit [DecidableEq n] in
/-- Let `ξ i` be characters of the completion at `w` and let `x` have order `k`. If `(|y|, ξ y)` is
a power of `(|x|, ξ x)` for every `y`, then `x` is a uniformiser and the `ξ i` are unramified. -/
lemma IsIwahoriEigen.order_eq_one_and_unramified [EmbeddedNumberField E] {x : (LocField w)ˣ}
    {k : ℕ} (hx_val : v x.val = WithZero.exp (-k : ℤ))
    (hgen : ∀ y : (LocField w)ˣ,
      normAbsChar.prod (MonoidHom.pi ξ) y ∈ zpowers (normAbsChar.prod (MonoidHom.pi ξ) x)) :
    k = 1 ∧
    ∀ y : (LocField w)ˣ, v y.val = 1 → ∀ i : Fin (card n), (ξ i y).val = 1 := by
  -- Compare absolute values through the injectivity of `a ↦ q ^ a`.
  have hq_inj {a b : ℤ} : (w.q : ℂ) ^ a = w.q ^ b ↔ a = b :=
    (zpow_right_strictMono₀ (by simp : (1 : ℂ) < w.q)).injective.eq_iff
  have hpow (y : (LocField w)ˣ) :
      ∃ a : ℤ, -(k * a) = (v y.val).log ∧ ∀ i : Fin (card n), (ξ i x).val ^ a = ξ i y := by
    -- `zpow_neg` would move the sign out of the exponent that `hq_inj` compares.
    simpa [hx_val, -zpow_neg, hq_inj, mem_zpowers_iff, ← zpow_mul, Units.ext_iff,
      coe_normAbsChar_locField, norm_locField_eq_q_zpow, funext_iff] using hgen y
  obtain rfl : k = 1 := by
    obtain ⟨a, ha, -⟩ := hpow (uniformizer w)
    exact_mod_cast eq_one_of_dvd_one k.cast_nonneg ⟨a, by simpa [eq_comm] using ha⟩
  refine ⟨rfl, fun y hy i ↦ ?_⟩
  obtain ⟨a, ha, hξa⟩ := hpow y
  obtain rfl : a = 0 := by simpa [hy] using ha
  simp [← hξa]

variable [Nonempty n] [WeilData E]

/-- If a prime `p` divides the finite index of a subgroup `D` of a commutative group `G`, there is a
non-trivial character `χ` of `G` with values in `ℚ/ℤ` that is killed by `p` and trivial on `D`. -/
lemma exists_char_trivial_of_prime_dvd_index {G : Type} [CommGroup G] (D : Subgroup G)
    [D.FiniteIndex] {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ D.index) :
    ∃ (χ : G →* Multiplicative QZ) (x₀ : G),
      χ x₀ ≠ 1 ∧ (∀ y : G, χ y ^ p = 1) ∧ ∀ y ∈ D, χ y = 1 := by
  -- The dual of `G ⧸ D` has as many elements as `G ⧸ D`, so it has an element `ψ` of order `p`.
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ψ, hψ⟩ :=
    exists_prime_addOrderOf_dvd_card' (G := Additive (G ⧸ D) →+ QZ) p (by rwa [card_hom_QZ])
  obtain ⟨hψp, ⟨x₀⟩, hψ₀⟩ : (∀ a : G ⧸ D, p • ψ (Additive.ofMul a) = 0) ∧
      ∃ a : G ⧸ D, ψ (Additive.ofMul a) ≠ 0 := by
    simpa [addOrderOf_eq_prime_iff, DFunLike.ext_iff] using hψ
  refine ⟨ψ.toMultiplicativeRight.comp (mk' D), x₀, hψ₀, fun y ↦ hψp y, fun y hy ↦ ?_⟩
  rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (eq_one_iff y).mpr hy, map_one]

/-- If a character `χ` of `G` is trivial on the subgroup `D` of finite index and on the image of
`N : G' →* G` but not at `x₀`, then the preimage of `D` under `N` has smaller index than `D`. -/
lemma index_comap_lt_of_char_ne_one {G G' M : Type*} [CommGroup G] [Group G'] [Group M]
    {D : Subgroup G} [D.FiniteIndex] {N : G' →* G} {χ : G →* M} {x₀ : G} (hχ₀ : χ x₀ ≠ 1)
    (hχD : ∀ y ∈ D, χ y = 1) (hχN : ∀ z : G', χ (N z) = 1) :
    (D.comap N).index < D.index := by
  -- The class of `x₀` modulo `D` is not in the image of `G'`.
  rw [← ker_mk' D, comap_ker, index_ker, ker_mk']
  refine card_subtype_lt (x := (x₀ : G ⧸ D)) fun ⟨z, hz⟩ ↦ hχ₀ ?_
  have h_mem : (N z)⁻¹ * x₀ ∈ D := QuotientGroup.eq.1 hz
  simpa [hχN] using hχD _ h_mem

/-- The unramified case of `New.GaloisRep.Attached.local_global_of_eigencharacter`. Let `r` be
attached to the Hecke polynomials `P` of the eigenform `f` on the standard space over the CM field
`E`, where `f` is a pro-`p` Iwahori eigenvector at the split place `w` for `torusChar ξ`, each `ξ i`
is trivial on units, and `‖ξ i ϖ‖` is antitone in `i` for a uniformiser `ϖ`. If `A` lies above `w`
and `s⁻¹` is a Frobenius at `A`, then `r` is of finite type at `A` (trivial on inertia near `1` if
`ℓ` is a unit at `A`, and potentially crystalline), its Hodge–Tate jumps at `A` are
`jumps κ (card n)`, and `∏ i, (X - ιℓ (ξ i ϖ))` kills `r(s)` at `A` in the sense of
`New.GaloisRep.PolyKillsAt`. -/
lemma GaloisRep.Attached.local_global_of_eigencharacter_of_unramified
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {r : GalRep ℓ E n} {A : ClosurePlace} (he : IsEigenform f.val P)
    (hr : Attached P r) (hA : IsPlaceOver A w) {s : Gal(Ω/E)} (hs_frob : IsFrob A w.q s⁻¹)
    {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = WithZero.exp (-1))
    (hunr : ∀ y : (LocField w)ˣ, v y.val = 1 → ∀ i : Fin (card n), (ξ i y).val = 1)
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i ϖ).val‖) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (card n)) ∧
    PolyKillsAt r A s (∏ i : Fin (card n), (X - C (ιℓ (ξ i ϖ)))) := by
  -- By `sphericalCompat_std` at a spherical form `g` for `P`, `r` is unramified or crystalline at
  -- `A`, has the jumps of `κ`, and the Hecke polynomial kills `s`.
  obtain ⟨g, hg, hgw⟩ : ∃ g : (stdSpace E n).forms κ, IsEigenform g.val P ∧
      HasHeckePolyAt g.val w hw (∏ i : Fin (card n), (X - C (ξ i ϖ).val)) :=
    hf_iwahori.exists_hasHeckePolyAt he hϖ hunr hξ_antitone
  obtain ⟨hgood, hjump, hpoly⟩ : IsCompatibleAt g.val (card n) w r A :=
    (sphericalCompat_std w g.2 hg).2 hr hgw.1 A hA
  refine ⟨(isGoodAt_iff.1 hgood).1, hjump, ?_⟩
  simpa [Polynomial.map_prod] using hpoly hw _ hgw s hs_frob

/-- The case `k > 0` of `New.GaloisRep.Attached.local_global_of_eigencharacter`, with the `ξ i`
sorted at `x`. Let `r` be attached to the eigenform `f`, a pro-`p` Iwahori eigenvector for
`torusChar ξ` at the split place `w` (`star w ≠ w`). Let `A` lie above `w`, let `s⁻¹` act as the
`q ^ k`-th power map on the residue field of `A`, and let `x`, of order `k`, have the class of `s`
as local Artin symbol. Then `r` is of finite type at `A`: it is trivial on inertia near `1` if `ℓ`
is a unit at `A`, and it is potentially crystalline along every embedding inducing `A`. It also has
the jumps of `κ`, and `∏ i, (X - ιℓ (ξ i x))` kills `s` (that is, kills `r s` if `ℓ` is a unit at
`A`). -/
lemma GaloisRep.Attached.local_global_of_eigencharacter_of_pos
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {r : GalRep ℓ E n} {A : ClosurePlace} (he : IsEigenform f.val P)
    (hr : Attached P r) (hA : IsPlaceOver A w) (s : decompGroup Gal(Ω/E) A)
    (x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)ˣ) (k : ℕ)
    (hs_frob : IsFrob A (w.q ^ k) s.val⁻¹) (hx_artin : localArtin Gal(Ω/E) A w x = s)
    (hx_val : v x.val = WithZero.exp (-k : ℤ)) (hk_pos : 0 < k)
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i x).val‖) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (card n)) ∧
    PolyKillsAt r A s.val (∏ i : Fin (card n), (X - C (ιℓ (ξ i x)))) := by
  -- Induct on the index of the group `D` of the `y` with `(|y|, ξ y)` a power of `(|x|, ξ x)`.
  -- Index one forces `k = 1` and `ξ` unramified: the spherical case. Otherwise base change to a
  -- cyclic extension of prime degree in which `x` is a norm lowers the index.
  let D : Subgroup (LocField w)ˣ :=
    (zpowers (normAbsChar.prod (.pi ξ) x)).comap (normAbsChar.prod (.pi ξ))
  induction hidx : D.index using Nat.strong_induction_on generalizing E k with
  | _ idx ih => ?_
  have : D.FiniteIndex := hf_iwahori.finiteIndex_comap_zpowers hx_val hk_pos
  by_cases h_index : D.index = 1
  · obtain ⟨rfl, hunr⟩ := IsIwahoriEigen.order_eq_one_and_unramified hx_val
      ((eq_top_iff' D).1 (index_eq_one.1 h_index))
    rw [pow_one] at hs_frob
    exact hr.local_global_of_eigencharacter_of_unramified hf_iwahori he hA hs_frob hx_val hunr
      hξ_antitone
  -- Duality for the finite group `(LocField w)ˣ ⧸ D` gives `χ` of prime order that is trivial on
  -- `D`.
  obtain ⟨p, hp, hp_dvd⟩ := D.index.exists_prime_and_dvd h_index
  obtain ⟨χ, x₀, hχ₀, hχp, hχD⟩ := exists_char_trivial_of_prime_dvd_index D hp hp_dvd
  have h_tame (y : (LocField w)ˣ) (hy : v y.val = 1) : χ (y ^ (w.q - 1)) = 1 :=
    hχD _ (by simp [D, Subgroup.mem_comap, hf_iwahori.char_pow_q_sub_one_eq_one y hy, one_mem])
  -- As `χ` is tame, Grunwald's theorem gives a Galois character `μ` such that the field
  -- `stepField μ` cut out by `symmetrise μ` has degree `p` and one place `u` above `w`. Under the
  -- Artin map at `w`, `μ` is trivial (`hμw`) and `symmetrise μ` is `χ` (`hμχ`).
  obtain ⟨μ, u, ⟨_inst⟩, _hstep, -, hu, hbelow, hAu, hμw, hμχ⟩ :=
    exists_step_of_local_char hw hA hp χ hχ₀ hχp h_tame
  obtain rfl : u.below E = w := (hbelow u).2 rfl
  -- Base change `f` to `f'`, with eigencharacter `ξ i ∘ N` for the local norm `N`. What holds at
  -- `A` for its representation `r'` descends to `r`.
  let N : (LocField u)ˣ →* (LocField (u.below E))ˣ := localNorm E u
  obtain ⟨f', P', he', hsame, hf'_iwahori⟩ :=
    exists_baseChange_isIwahoriEigen hu hbelow (by simp [*]) hf_iwahori
  obtain ⟨r', hr'⟩ := (sphericalCompat_std u f'.2 he').1
  have h_down : DescendsAt μ r' r A := hsame.descendsAt hr' he' he hr A
  -- As `χ x = 1`, `x` is a norm: the residue degree `e` divides `k`, and `s` fixes the step.
  have hx_ker : abelianLift (symmetrise μ) (artinAt Gal(Ω/E) (u.below E) x) = 1 :=
    (hμχ x).trans (hχD x (mem_zpowers _))
  let e : ℕ := u.asIdeal.inertiaDeg (NumberField.RingOfIntegers E)
  have hq : (u.below E).q ^ e = u.q := absNorm_pow_inertiaDeg ..
  have v_norm (z : (LocField u)ˣ) : v (N z).val = v z.val ^ e := v_localNorm hq z
  obtain ⟨k', rfl⟩ : e ∣ k := by
    obtain ⟨z, rfl⟩ := exists_localNorm_of_abelianLift_artinAt hx_ker
    have h_val : WithZero.exp (-k : ℤ) = v z.val ^ e := hx_val.symm.trans (v_norm z)
    exact ofNat_dvd.1 (dvd_neg.1 ⟨(v z.val).log, by simpa using congrArg WithZero.log h_val⟩)
  rw [pow_mul, hq] at hs_frob
  have h_artin : artinAt Gal(Ω/E) (u.below E) x = s.val :=
    hA.artinAt_eq_of_localArtin_eq hx_artin
  have hs_sym : s.val ∈ ker (symmetrise μ) := (h_artin ▸ hx_ker :)
  have hs_μ : s.val ∈ ker μ := (h_artin ▸ hμw x :)
  let s' : Gal(Ω/stepField μ) := (stepField μ).fixingSubgroupEquiv ⟨s, fun z ↦ z.2 ⟨s, hs_sym⟩⟩
  have hs'_frob : IsFrob A (u.q ^ k') s'⁻¹ := hs_frob
  -- Take `y` in the completion at `u` of order `k'` with symbol `s'`. Then `N y` and `x` have the
  -- same symbol and the same order.
  obtain ⟨y, hy_val, hy_artin⟩ := hAu.exists_localArtin_eq hs'_frob k'
  have hart : localArtin Gal(Ω/E) A (u.below E) (N y) = s :=
    (hAu.localArtin_localNorm (Γ := Gal(Ω/stepField μ))
      (AlgEquiv.restrictScalarsHom E)).1 hy_artin
  have hNy : normAbsChar.prod (.pi ξ) (N y) = normAbsChar.prod (.pi ξ) x :=
    hf_iwahori.eq_of_localArtin_eq hA (by simp [v_norm, hx_val, hy_val]) (hart.trans hx_artin.symm)
  have hξy (i : Fin (card n)) : ξ i (N y) = ξ i x := congrFun (congrArg Prod.snd hNy) i
  simp_rw [← hξy] at hξ_antitone ⊢
  -- The group for `(f', y)` is `D.comap N`, as `N` keeps the absolute value. Its index is smaller:
  -- `χ` kills norms and `D` but not `x₀`.
  have hpull : normAbsChar.prod (.pi fun i ↦ (ξ i).comp N) = (normAbsChar.prod (.pi ξ)).comp N :=
    MonoidHom.ext fun z ↦ Prod.ext (by ext; simp [N, coe_normAbsChar_locField, norm_localNorm]) rfl
  have hχN (z : (LocField u)ˣ) : χ (N z) = 1 :=
    (hμχ _).symm.trans
      (abelianLift_artinAt_eq_one_of_mem_closure (L := stepField μ) adeleNorm_mem_closure)
  have hlt : (D.comap N).index < idx := (index_comap_lt_of_char_ne_one hχ₀ hχD hχN).trans_eq hidx
  obtain ⟨hfin, hjump, hpoly⟩ :
      IsFiniteTypeAt r' A ∧ HasJumpsAt r' A (jumps κ.baseChange (card n)) ∧
        PolyKillsAt r' A s' (∏ i : Fin (card n), (X - C (ιℓ (ξ i (N y))))) := by
    refine ih _ hlt hf'_iwahori he' hr' hAu ⟨s', _⟩ y k' hs'_frob hy_artin hy_val
      (Nat.pos_of_mul_pos_left hk_pos) hξ_antitone ?_
    rw [hpull, MonoidHom.comp_apply, hNy, ← Subgroup.comap_comap]
  exact ⟨h_down.isFiniteTypeAt hfin, h_down.hasJumpsAt _ hjump,
    h_down.polyKillsAt ⟨s, hs_sym, hs_μ⟩ _ hpoly⟩

/-- Local-global compatibility at a split place with a sorted pro-`p` Iwahori eigencharacter. Let
`r` be attached to the eigenform `f`, which at the split place `w` is a pro-`p` Iwahori eigenvector
for `New.torusChar ξ`, with `‖ξ i ϖ‖` antitone in `i` for the uniformiser `ϖ = New.uniformizer w`.
Let `A` lie above `w`, let `s⁻¹` act as the `q ^ k`-th power map on the residue field of `A`, and
let `x`, of order `k`, have the class of `s` as local Artin symbol. Then (a) `r` is of finite type
at `A` (`New.GaloisRep.IsFiniteTypeAt`: trivial on inertia near `1` away from `ℓ`, potentially
crystalline above `ℓ`), (b) it has the Hodge–Tate jumps of `κ`, and (c)
`∏ i, (X - ιℓ (ξ i x))` kills `s` (`New.GaloisRep.PolyKillsAt`). Parts (a) and (b) do not involve
`s`, `x`, `k`; they stand here because one induction proves all three. Here `q = w.q` is the size
of the residue field at `w` and `ιℓ` is the fixed isomorphism of `ℂ` with `ℚ̄_ℓ`. -/
lemma GaloisRep.Attached.local_global_of_eigencharacter
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {r : GalRep ℓ E n} {A : ClosurePlace} (he : IsEigenform f.val P)
    (hr : Attached P r) (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i (uniformizer w)).val‖)
    (hA : IsPlaceOver A w) (s : decompGroup Gal(Ω/E) A)
    (x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)ˣ) (k : ℕ)
    (hs_frob : IsFrob A (w.q ^ k) s.val⁻¹) (hx_artin : localArtin Gal(Ω/E) A w x = s)
    (hx_val : v x.val = WithZero.exp (-k : ℤ)) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (card n)) ∧
    PolyKillsAt r A s.val (∏ i : Fin (card n), (X - C (ιℓ (ξ i x)))) := by
  obtain hk_pos | rfl : 0 < k ∨ k = 0 := k.eq_zero_or_pos.symm
  · exact hr.local_global_of_eigencharacter_of_pos hf_iwahori he hA s x k hs_frob hx_artin hx_val
      hk_pos (hf_iwahori.antitone_norm hξ_antitone hx_val)
  -- For `k = 0`, multiply `s` by positive powers of the symbol `φ⁻¹` of the uniformiser.
  obtain ⟨φ, hφ, hϖ⟩ : ∃ φ : decompGroup Gal(Ω/E) A,
      IsFrob A w.q φ.val ∧ localArtin Gal(Ω/E) A w (uniformizer w) = ↑φ⁻¹ :=
    hA.exists_isFrob_localArtin_eq_inv (Γ := Gal(Ω/E)) (v_uniformizer w)
  obtain ⟨hfin, hjump, hφ_kill⟩ : IsFiniteTypeAt r A ∧ HasJumpsAt r A (jumps κ (card n)) ∧
      PolyKillsAt r A (φ⁻¹).val (∏ i : Fin (card n), (X - C (ιℓ (ξ i (uniformizer w))))) :=
    hr.local_global_of_eigencharacter_of_pos hf_iwahori he hA φ⁻¹ (uniformizer w) 1 (by simpa) hϖ
      (by simp) one_pos hξ_antitone
  refine ⟨hfin, hjump, .of_mul_frob_pow hA hφ (by simp) hφ_kill fun m hm ↦ ?_⟩
  have h_frob : IsFrob A (w.q ^ m) (s * φ⁻¹ ^ m).val⁻¹ := by
    simpa using (hφ.pow m).mul_iff.2 hs_frob
  have h_art : localArtin Gal(Ω/E) A w (x * uniformizer w ^ m) = ↑(s * φ⁻¹ ^ m) := by
    simp [hx_artin, hϖ]
  have h_val : v (x * uniformizer w ^ m).val = WithZero.exp (-m : ℤ) := by simp [hx_val]
  obtain ⟨-, -, h_kill⟩ := hr.local_global_of_eigencharacter_of_pos hf_iwahori he hA _ _ m h_frob
    h_art h_val hm (hf_iwahori.antitone_norm hξ_antitone h_val)
  simpa using h_kill

end New

/-!
## Frobenius and inertia for parahoric types

At a finite place `w ≠ w̄` of `E` not above `ℓ`, the action of `GL_N(E_w)`, with `N` the cardinality
of `n`, on a form `y` of an isotypic space `x` (`New.Patching.localFormRep`) is compared with the
Galois representation `x.galRep` attached to `x`. A place `A` of the algebraic closure above `w` is
fixed. `New.proIwahori` is the pro-`p` Iwahori subgroup and `ιℓ : ℂ ≃+* ℚ̄_ℓ`.
-/

section TypeFrobenius

open NumberField Matrix Polynomial Finset Valued Pi Nat Algebra Fintype

namespace New.Patching

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E n : Type} [Field E] [CMType E] [Algebra E Ω] [Fintype n] [DecidableEq n] [Nonempty n]
  {V : Space E n 1} {κ : Weight E} [V.IsStd] [WeilData E]
  {w : FinPlace E} {hw : star w ≠ w} {A : ClosurePlace}
  {ϖ u : (LocField w)ˣ} {s τ : decompGroup Gal(Ω/E) A} {x : Isotypic V κ} {y : V.forms κ}

/-- `IsParahoricCompatible ρ z ϖ d F T` says that the matrices `F`, `T` behave as those of a
geometric Frobenius that comes from `ϖ` and of an inertia element, as seen by the vector `z` of `ρ`:
they commute, `T` is killed by every polynomial that vanishes at all `ιℓ (d i)`, and there are
characters `θ i`, with an exponent functional that is not zero on `z`, such that
`∏ i, (X - ιℓ (θ i ϖ * d i ^ b))` kills `F * T ^ b` for every natural number `b`. -/
structure IsParahoricCompatible {E : Type} [Field E] [NumberField E] {w : FinPlace E}
    {N : ℕ} (ρ : Rep ℂ (GL (Fin N) (LocField w))) [IsSmoothRep ρ.ρ]
    (z : ρ) (ϖ : (LocField w)ˣ) (d : Fin N → ℂ) (F T : Matrix n n (PadicAlgCl ℓ)) : Prop where
  /-- Every polynomial that vanishes at all `ιℓ (d i)` kills `T`. -/
  aeval_inertia_eq_zero :
    ∀ p : (PadicAlgCl ℓ)[X], (∀ i : Fin N, p.IsRoot (ιℓ (d i))) → aeval T p = 0
  /-- `F` and `T` commute. -/
  commute : Commute F T
  /-- There are characters `θ i` such that some exponent `l` for the torus character of `θ`
  (`New.IsExponent`) is not zero on `z`, and `∏ i, (X - ιℓ (θ i ϖ * d i ^ b))` kills `F * T ^ b`
  for all `b`. -/
  exists_characters : ∃ θ : Fin N → (LocField w)ˣ →* ℂˣ,
    (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar θ) l ∧ l z ≠ 0) ∧
    ∀ b : ℕ, aeval (F * T ^ b) (∏ i : Fin N, (X - C (ιℓ (θ i ϖ * d i ^ b)))) = 0

/-- Let `A` lie above `w ∤ ℓ`. Let the local Artin map send the uniformiser `ϖ` to `s`, the inverse
of a Frobenius element, and the unit `u` to the inertia element `τ`. Let `y ≠ 0` in the isotypic
space `x` be fixed by the pro-`p` Iwahori subgroup at `w`, let the parahoric subgroup with blocks
`f` act on `y` by scalars `c`, and write `d i` for the scalar of the diagonal matrix with `u` in
slot `i` and `1` elsewhere. Assume that slots with the same `d` lie in one block. Then the matrices
`F` of `s` and `T` of `τ` commute, and `T` is killed by every polynomial that vanishes at all
`ιℓ (d i)`. Also, there are characters `θ i` and an exponent for `New.torusChar θ` (a linear
functional as in `New.IsExponent`) that is not zero on `y`, such that
`∏ i, (X - ιℓ (θ i ϖ * d i ^ b))` kills `F * T ^ b` for every natural number `b`
(`New.Patching.IsParahoricCompatible`). -/
lemma isParahoricCompatible_galRep (hA : IsPlaceOver A w) (hϖ : v ϖ.val = WithZero.exp (-1))
    (hϖ_artin : localArtin Gal(Ω/E) A w ϖ = s) (hs_frob : IsFrob A w.q s.val⁻¹)
    (hu : v u.val = 1) (hu_artin : localArtin Gal(Ω/E) A w u = τ)
    (hτ : τ.val ∈ inertiaGroup Gal(Ω/E) A) (hℓ : (ℓ : 𝓞 E) ∉ w.asIdeal) (hy : y ∈ x.val)
    (hy_ne : y ≠ 0) (f : ℕ → ℕ) {c : GL (Fin (card n)) (LocField w) → ℂ}
    (hy_type : y ∈ parahoricEigenspace (localFormRep V κ hw) f c)
    (h_blocks : ∀ i k : Fin (card n),
      c (diagGL (mulSingle i u)) = c (diagGL (mulSingle k u)) → f i = f k) :
    IsParahoricCompatible (localFormRep V κ hw) y ϖ
      (fun i : Fin (Fintype.card n) ↦ c (diagGL (mulSingle i u))) (x.galRep s).val
      (x.galRep τ).val := by
  -- `exists_sorted_isIwahoriEigen_of_diagGL_smul` gives characters `θ` with an exponent and, for a
  -- sorted rearrangement of them, an eigenvector `z` in the system `x`; local-global compatibility
  -- at `z` gives the polynomials.
  cases Space.IsStd.eq_stdSpace V
  let ρ := localFormRep (stdSpace E n) κ hw
  obtain ⟨y_fixed, h_par⟩ := hy_type
  have hℓ_unit : A.valuation ℓ = 1 := hA.valuation_natCast_eq_one_iff.2 hℓ
  -- a permutation that keeps the `d i` keeps the blocks, so its matrix is in the parahoric group
  have h_perm (σ : Equiv.Perm (Fin (card n)))
      (hσ : ∀ i, c (diagGL (mulSingle i u)) = c (diagGL (mulSingle (σ i) u))) :
      permGL σ ∈ blockParahoric (F := LocField w) f := by
    refine ⟨permGL_mem_intGL σ, fun i j hij ↦ ?_⟩
    rw [h_blocks j (σ j) (hσ j)] at hij
    simp [σ.symm_apply_eq, Fin.ext_iff, ne_of_apply_ne f hij.ne']
  obtain ⟨θ, h_exp, hθ, σ, h_anti, z, z_mem, z_eig⟩ :
      ∃ θ : Fin (card n) → (LocField w)ˣ →* ℂˣ,
        (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar θ) l ∧ l y ≠ 0) ∧
        (∀ i (ε : (LocField w)ˣ), v ε.val = 1 → θ i ε = c (diagGL (mulSingle i ε))) ∧
        ∃ σ : Equiv.Perm (Fin (card n)), Antitone ((fun i ↦ ‖(θ i (uniformizer w) : ℂ)‖) ∘ σ) ∧
          ∃ z ∈ cyclicSpan ρ.ρ y, IsIwahoriEigen ρ (torusChar (θ ∘ σ)) z :=
    exists_sorted_isIwahoriEigen_of_diagGL_smul (v_uniformizer w) y_fixed
      (fun t ht ↦ h_par _ ⟨ht, fun i j hij ↦ by simp [Fin.ext_iff, ne_of_apply_ne f hij.ne']⟩)
      (fun σ hσ ↦ ⟨c (permGL σ), h_par _ (h_perm σ fun i ↦ hσ i u hu)⟩) isUnitary_localFormRep hy_ne
  have z_form : IsEigenform z.val x.heckePolyAt :=
    (x.isEigenform hy hy_ne).of_mem_cyclicSpan z_mem z_eig.1
  -- if `g⁻¹` acts as the `w.q ^ k`-th power on the residue field and `g` is the local Artin symbol
  -- of `ε`, of order `k`, then `∏ i, (X - ιℓ (θ (σ i) ε))` kills `g`
  have h_poly (g : decompGroup Gal(Ω/E) A) (ε : (LocField w)ˣ) (k : ℕ)
      (hg : IsFrob A (w.q ^ k) g.val⁻¹) (h_art : localArtin Gal(Ω/E) A w ε = g)
      (hε : v ε.val = WithZero.exp (-(k : ℤ))) : GaloisRep.IsFiniteTypeAt x.galRep A ∧
      GaloisRep.PolyKillsAt x.galRep A g.val (∏ i, (X - C (ιℓ (θ (σ i) ε)))) :=
    ((x.attached_galRep hy hy_ne).local_global_of_eigencharacter z_eig z_form h_anti hA g ε k
      hg h_art hε).imp_right And.right
  -- inertia has finite image, so an inertial `g` that comes from a unit `ε` is semisimple, with
  -- eigenvalues among the `ιℓ (θ i ε)`
  have h_inertia (g : decompGroup Gal(Ω/E) A) (ε : (LocField w)ˣ)
      (hg : g.val ∈ inertiaGroup Gal(Ω/E) A) (h_art : localArtin Gal(Ω/E) A w ε = g)
      (hε : v ε.val = 1) (p : (PadicAlgCl ℓ)[X]) (hp : ∀ i, p.IsRoot (ιℓ (θ (σ i) ε))) :
      aeval (x.galRep g).val p = 0 := by
    obtain ⟨h_fin, h_kill⟩ := h_poly g ε 0 (inv_mem hg) h_art hε
    exact h_fin.aeval_eq_zero_of_roots hℓ_unit hg h_kill p
      (by simpa [eval_prod, prod_eq_zero_iff, sub_eq_zero] using hp)
  refine ⟨fun p hp ↦ ?_, ?_, θ, h_exp, fun b ↦ ?_⟩
  · exact h_inertia τ u hτ hu_artin hu p fun i ↦ by simpa only [hθ _ u hu] using hp (σ i)
  · -- the commutator of `s` and `τ` is inertial and comes from the unit `1`
    have h_conj : IsFrob A 1 (s.val * τ.val * s.val⁻¹) := by
      convert IsFrob.conj hτ s.val
      exact s.prop.symm
    have h_comm : aeval (x.galRep (s * τ / s / τ)).val (X - 1 : (PadicAlgCl ℓ)[X]) = 0 :=
      h_inertia (s * τ / s / τ) 1 (div_mem h_conj hτ) (by simp) (by simp) (X - 1) (by simp)
    simpa [commute_iff_eq, div_eq_iff_eq_mul, Units.ext_iff, sub_eq_zero] using h_comm
  · -- `s * τ ^ b` is a geometric Frobenius that comes from `ϖ * u ^ b`
    have h_frob : IsFrob A (w.q ^ 1) (s * τ ^ b).val⁻¹ := by
      simpa using (zpow_mem hτ (-b)).mul_iff.2 hs_frob
    obtain ⟨-, h_kill, -⟩ :=
      h_poly (s * τ ^ b) (ϖ * u ^ b) 1 h_frob (by simp [hϖ_artin, hu_artin]) (by simp [hϖ, hu])
    rw [← Equiv.prod_comp σ]
    simpa [hθ _ u hu] using h_kill hℓ_unit

omit [Nonempty n] in
/-- Let `F` and `T` commute, let `T` be semisimple with eigenvalues among `d 0, 1, …, 1`, where
`d 0 ≠ 0` and `d 0 ^ N ! ≠ 1`, and let `∏ i, (X - α i * d i ^ b)` kill `F * T ^ b` for every `b`,
with all `α i ≠ 0`. Then `F * (T - 1) = α 0 • (T - 1)`: `F` is the scalar `α 0` on the image of
`T - 1`. -/
lemma mul_sub_one_eq_smul_sub_one {k : Type*} {N : ℕ} [Field k] [NeZero N] {F T : Matrix n n k}
    {α d : Fin N → k} (hd : ∀ i : Fin N, i ≠ 0 → d i = 1) (hd_ne : d 0 ≠ 0) (hζ : d 0 ^ N ! ≠ 1)
    (hα : ∀ i : Fin N, α i ≠ 0) (hFT : Commute F T)
    (hT : ∀ p : k[X], (∀ i : Fin N, p.IsRoot (d i)) → aeval T p = 0)
    (hF : ∀ b : ℕ, aeval (F * T ^ b) (∏ i : Fin N, (X - C (α i * d i ^ b))) = 0) :
    F * (T - 1) = α 0 • (T - 1) := by
  -- Put `ζ = d 0` and `q = ∏_{i ≠ 0} (X - α i)`. On the image of `T - 1` the matrix `T` acts as
  -- `ζ`, so `hF` gives `∑ i, (ζ ^ b) ^ i • (q.coeff i • F ^ i * (F - α 0) * (T - 1)) = 0`. The
  -- `ζ ^ b` are distinct, so every coefficient is zero (Vandermonde); `i = 0` is the claim.
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  let q : k[X] := ∏ i : Fin N, (X - C (α i.succ))
  have hq_zero : q.coeff 0 ≠ 0 := by simp [q, hα, coeff_zero_prod, prod_eq_zero_iff]
  -- `(T - 1) * T = ζ • (T - 1)`, because `(X - 1) * (X - ζ)` vanishes at every `d i`
  have hT_semi : SemiconjBy (T - 1) T (d 0 • 1) := by
    have h_roots (i : Fin (N + 1)) : ((X - 1) * (X - C (d 0))).IsRoot (d i) := by
      by_cases hi : i = 0 <;> simp [hi, hd]
    simpa [SemiconjBy, mul_sub (T - 1), sub_eq_zero, algebraMap_eq_smul_one] using hT _ h_roots
  have h_semi (b : ℕ) : SemiconjBy (T - 1) (F * T ^ b) (d 0 ^ b • F) := by
    simpa [_root_.smul_pow] using
      (hFT.sub_right (.one_right F)).symm.semiconjBy.mul_right (hT_semi.pow_right b)
  -- moving `T - 1` across `hF b` replaces `F * T ^ b` by `ζ ^ b • F`; the factor for `i = 0` is
  -- `ζ ^ b • (F - α 0)`, and `ζ ^ b ≠ 0` cancels
  have h_sum (b : ℕ) : ∑ i : Fin (N + 1),
      (d 0 ^ b) ^ i.val • (q.coeff i • F ^ i.val * (F - α 0 • 1) * (T - 1)) = 0 := by
    have h_prod : ∏ i, (X - C (α i * d i ^ b)) = q * (X - C (α 0 * d 0 ^ b)) := by
      simp [Fin.prod_univ_succ, hd, q, mul_comm]
    have h_move : aeval (d 0 ^ b • F) q * (d 0 ^ b • (F - α 0 • 1)) * (T - 1) = 0 := by
      rw [← mul_zero (T - 1), ← hF b, aeval_semiconj (h_semi b), h_prod, map_mul]
      simp [smul_sub, _root_.smul_pow, smul_smul, mul_comm, algebraMap_eq_smul_one]
    rw [aeval_eq_sum_range, show q.natDegree = N by simp [q], sum_range] at h_move
    simpa [hd_ne, sum_mul, _root_.smul_pow, ← smul_sum, smul_comm (q.coeff _)] using h_move
  -- `ζ ^ i = ζ ^ j` with `i < j ≤ N` gives `ζ ^ (j - i) = 1`, and `j - i` divides `(N + 1)!`
  have h_inj : Function.Injective fun b : Fin (N + 1) ↦ d 0 ^ b.val := by
    refine .of_lt_imp_ne fun i j hij (h_eq : d 0 ^ i.val = d 0 ^ j.val) ↦ hζ ?_
    have h_pow : d 0 ^ (j.val - i.val) = 1 := by simp [pow_sub₀ _ hd_ne hij.le, ← h_eq, hd_ne]
    exact orderOf_dvd_iff_pow_eq_one.1
      ((orderOf_dvd_of_pow_eq_one h_pow).trans (dvd_factorial (by lia) (by lia)))
  have h_zero : q.coeff 0 • F ^ 0 * (F - α 0 • 1) * (T - 1) = 0 := by
    ext r c
    refine congrFun (eq_zero_of_forall_index_sum_pow_mul_eq_zero h_inj (v := fun i ↦
      (q.coeff i • F ^ i.val * (F - α 0 • 1) * (T - 1)) r c) fun b ↦ ?_) 0
    simpa [Matrix.sum_apply] using congrFun₂ (h_sum b) r c
  simpa [hq_zero, sub_mul, sub_eq_zero] using h_zero

/-- Let `A` lie above `w ∤ ℓ`. Let the local Artin map send the uniformiser `ϖ` to `s`, the inverse
of a Frobenius element, and the unit `u` to the inertia element `τ`. Let `y` in the isotypic space
`x` be fixed by the pro-`p` Iwahori subgroup at `w`, and let the stabiliser in `GL_N(𝒪_w)` of the
first coordinate line modulo `w` act on `y` by `χ` of the top left entry
(`New.Patching.parahoricEigenspace`), where `χ u ≠ 0` and `χ u ^ (card n)! ≠ 1`. Let `U` be the
Hecke operator of `diag (ϖ, 1, …, 1)`, `F` the matrix of `s` and `T` that of `τ` minus `1`. Then
`tr (T M) • G(U) y = tr (G(F) T M) • y` through `ιℓ`, for every complex polynomial `G` and every
matrix `M`: `U` acts like `F` on the image of `T`. -/
lemma hecke_eq_frob_on_parahoricEigenspace (hA : IsPlaceOver A w)
    (hϖ : v ϖ.val = WithZero.exp (-1)) (hϖ_artin : localArtin Gal(Ω/E) A w ϖ = s)
    (hs_frob : IsFrob A w.q s.val⁻¹) (hu : v u.val = 1)
    (hu_artin : localArtin Gal(Ω/E) A w u = τ) (hτ : τ.val ∈ inertiaGroup Gal(Ω/E) A)
    (hℓ : (ℓ : 𝓞 E) ∉ w.asIdeal) (hy : y ∈ x.val) (χ : LocField w → ℂ) (hχ : χ u ≠ 0)
    (hζ : χ u ^ (card n)! ≠ 1) (G : ℂ[X]) {M : Matrix n n (PadicAlgCl ℓ)}
    (hy_type : y ∈ parahoricEigenspace (localFormRep V κ hw) (min 1)
      (χ ∘ fun g : GL (Fin (card n)) (LocField w) ↦ g 0 0)) :
    let U := heckeCoset (localFormRep V κ hw).ρ proIwahori (diagGL (mulSingle 0 ϖ))
    let F := (x.galRep s).val
    let T := (x.galRep τ).val - 1
    ιℓ.symm (T * M).trace • aeval U G y =
      ιℓ.symm (aeval F (G.map ιℓ.toRingHom) * T * M).trace • y := by
  intro U F T
  let ρ := localFormRep V κ hw
  let S : Submodule ℂ (V.forms κ) := x.val ⊓ parahoricEigenspace ρ (min 1) (χ ∘ fun g ↦ g 0 0)
  -- Degree one. If the difference `z` of the two sides is not zero, `isParahoricCompatible_galRep`
  -- gives it an exponent `l` with characters `θ` and `l z ≠ 0`. But both `U` (seen by `l`) and `F`
  -- (on the image of `T`) act by `θ 0 ϖ`, so `l z = 0`.
  have degree_one (B : Matrix n n (PadicAlgCl ℓ)) :
      ιℓ.symm (B * T * M).trace • U y = ιℓ.symm (B * F * T * M).trace • y := by
    let z := ιℓ.symm (B * T * M).trace • U y - ιℓ.symm (B * F * T * M).trace • y
    refine eq_of_sub_eq_zero (by_contra fun z_ne : z ≠ 0 ↦ ?_)
    have Uy_mem : U y ∈ S := ⟨x.map_mem (heckeFun_mem_localGroupAlgebra hw _) hy,
      parahoricEigenspace_mem_invtSubmodule ρ hϖ hy_type⟩
    obtain ⟨hz, z_type⟩ : z ∈ S := sub_mem (S.smul_mem _ Uy_mem) (S.smul_mem _ ⟨hy, hy_type⟩)
    have χ_one : χ 1 = 1 :=
      smul_left_injective ℂ z_ne (by simpa using (z_type.2 1 (one_mem _)).symm)
    -- the unit `u` gives `χ u ≠ 1` in slot `0` and `1` in the others: it separates the two blocks
    have χ_ne : χ u ≠ 1 := fun h ↦ hζ (by rw [h, one_pow])
    have χ_slot (i : Fin (card n)) : χ (diagGL (mulSingle i u) 0 0) = 1 ↔ i ≠ 0 := by
      by_cases hi : i = 0 <;> simp [hi, χ_ne, χ_one, eq_comm]
    have blocks (i k : Fin (card n))
        (h_eq : χ (diagGL (mulSingle i u) 0 0) = χ (diagGL (mulSingle k u) 0 0)) :
        min 1 i.val = min 1 k.val := by
      have h_iff : i ≠ 0 ↔ k ≠ 0 := by rw [← χ_slot, ← χ_slot, h_eq]
      grind [Fin.val_ne_zero_iff]
    obtain ⟨τ_roots, comm, θ, ⟨l, hl, lz_ne⟩, sτ_roots⟩ :
        IsParahoricCompatible ρ z ϖ (fun i ↦ χ (diagGL (mulSingle i u) 0 0)) F (x.galRep τ).val :=
      isParahoricCompatible_galRep hA hϖ hϖ_artin hs_frob hu hu_artin hτ hℓ hz z_ne _ z_type blocks
    have l_U : l (U y) = θ 0 ϖ * l y := by
      -- `U y` is `w.q ^ (card n - 1)` times the mean over `proIwahori` of
      -- `ρ (diag (ϖ, 1, …, 1)) y`, and this degree cancels the modulus factor in `torusChar`
      obtain ⟨dominant, U_eq⟩ : mulSingle 0 ϖ ∈ dominantTorus ∧ U y = (w.q : ℂ) ^ (card n - 1) •
          compactMean ρ.ρ proIwahori (ρ.ρ (diagGL (mulSingle 0 ϖ)) y) :=
        heckeCoset_mulSingle_zero_eq hϖ hy_type.1
      have l_diag : l (ρ.ρ (diagGL (mulSingle 0 ϖ)) y) = torusChar θ (mulSingle 0 ϖ) * l y := by
        simpa only [compactMean_eq_self (ρ := ρ.ρ) y hy_type.1] using hl dominant y
      rw [U_eq, map_smul, hl.apply_compactMean, l_diag]
      simp [coe_normAbsChar_locField, norm_locField_eq_q_zpow, hϖ, field]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr w.q_ne_zero))
    have F_mul_T : F * T = ιℓ (θ 0 ϖ) • T :=
      mul_sub_one_eq_smul_sub_one (α := fun i ↦ ιℓ (θ i ϖ))
        (fun i hi ↦ by simp only [(χ_slot i).2 hi, map_one])
        (by simpa using hχ) (by simpa using (ιℓ.injective.ne_iff' (map_one ιℓ)).2 hζ) (by simp)
        comm τ_roots (by simpa only [map_mul, map_pow] using sτ_roots)
    exact lz_ne (by simp [z, l_U, mul_assoc B F T, F_mul_T, mul_left_comm, mul_assoc])
  -- Horner induction on `G`: the step from `p` to `p * X` applies `U` and uses degree one
  induction G using recOnHorner with
  | M0 => simp
  | MC p a _ _ ih => simp [ih, add_mul, add_smul, smul_smul, mul_comm, algebraMap_eq_smul_one]
  | MX p _ ih =>
    nth_rw 1 [← X_mul]
    simpa [degree_one] using congrArg U ih

end New.Patching

end TypeFrobenius

end GrhPort7
