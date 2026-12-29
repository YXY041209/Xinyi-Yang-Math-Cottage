module

public import GrhPort.G430_11
public import GrhPort.G364_8
public import Lib.General.NumberTheory.PadicLimitsValuation
public import GrhPort.G389_6
public import GrhPort.G404_7
public import GrhPort.G418_11
public import Lib.GaloisRep.Main.Defs
public import Lib.PadicComparison.Descent.TestCategory
public import Lib.PadicHodge.BlochKato
public import Lib.PadicHodge.Crystalline.Regularity

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- New.Determinant.Norms.AdjointThetaLift
section GrhPort0

/-!
# The lift Θ_W, its adjoint and its norm

For a descent pair (`New.DescentPair`, a descent datum) with spaces W and V, the lift Θ_W is the
theta lift from forms on W to algebraic forms on V. The descent `New.DescentPair.normalizedDescent`
maps forms on V to functions on the adelic group of W; it is defined as a class sum and shown here
to be the adjoint of Θ_W. Both commute with the finite group of the chosen places. The finite datum
of the lift is the block datum modulo `π_M Q` times the vacuum, and the block datum is sharp for the
level `J_M`. For the pair `New.Data.descentPair D ϑ j`, which is `(W_j, V_j)` with a tame character
ξ = `ϑ`, the lift Θ_{j,ξ} = `New.Data.singleLift` goes from the forms of level `J_M` on W_j to the
definite space V_j.

## Main definitions and results

* `New.DescentPair.thetaLift`: the lift Θ_W from forms on W to forms on V. It is the lift
  `New.formLift` by the datum `New.DescentPair.fockDatum` of the highest vector, read as an
  algebraic form.
* `New.Data.singleLift`: the lift Θ_{j,ξ} on `New.Data.principalForms` on W_j. It is Θ_W for the
  pair `New.Data.descentPair` when 1 ≤ j ≤ m and 0 otherwise.
* `New.DescentPair.inner_thetaLift`: `New.DescentPair.normalizedDescent` is adjoint to
  `New.DescentPair.thetaLift`, for the Petersson product on `W` and the class sum product on `V`.
* `New.Data.coe_adjoint_singleLift`, `New.Data.normalizedDescent_eq_zero_iff`: the adjoint of
  Θ_{j,ξ} is the descent θ, so θ kills exactly the forms orthogonal to the lifts.
* `New.Data.singleLift_injective`, `New.Data.exists_hasSum_rallisTerm_inner_singleLift`: Θ_{j,ξ} is
  injective, and its Gram form is a constant `A` times the factor `New.DescentPair.gramFactor` of
  the pair times the sum of the terms `New.Data.rallisTerm`.
* `New.Data.exists_hasSum_inner_singleLift`: the same Gram form as a constant `c` times
  `New.DescentPair.twistFactor` times the sum of the terms `cosetTerm`.

Notions from other files:
* `New.Data.descentPair`: the pair of W_j, of rank r, and the definite space V_j, of rank r + t,
  with the character χ_j ξ = `New.Data.liftChar` of weight −κ_j and the places
  `New.Data.levelPlaces`.
* `New.Data.principalForms`: the forms of parameter λ^Y (twice it is `New.Data.paramW`) and level
  `J_M`, which is principal at the chosen places and maximal elsewhere.

## Relation to the literature

For every tame twist, the theta lift from U(W_j) to a definite unitary group of much larger rank is
injective, and its Gram form is a non-zero twist-free constant times an explicit count at the level
and the twist's conductor times a sum of Hecke operators. The Rallis inner product in the convergent
range, with small-support data giving injectivity at a level, is known in the literature. Related
work: J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic quotients, 1992;
Cossutta–Marshall, Theta lifting and cohomology growth in p-adic towers, arXiv 1106.2765, 2011;
Rallis, Injectivity properties of liftings associated to Weil representations, 1984; Rallis,
L-functions and the oscillator representation, 1987.
-/

noncomputable section

namespace New

/-!
## The theta lift of a descent pair as an equivariant map of forms

* `New.DescentPair.normalizedDescent_mul_eq_normalizedDescent_formAction`: the descent θ turns the
  action `New.DescentPair.formAction` into right translation by the stabiliser of the standard
  lattice.
* `New.DescentPair.thetaLift`, `New.Data.singleLift`: the lifts, with their equivariance.
-/

section ThetaLift

open Set MulChar Space stdLevel DescentPair

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

/-- The pair `(k, k')` scales the datum. Let `k` lie in the stabiliser of the standard lattice in
the finite adelic group of `W`, let `s` be its reduction at the chosen places of the pair, and let
`k'` be the lift to the finite adelic group of `V` of the family `diag(s_w, 1)`. The representation
`O.pairThetaKernel.ω` is the Weil representation of `U(W) × U(V)` on the Schwartz space of
`Hom(W, V)`, and `O.fockDatum ξ` is the vector of that space made of the Fock polynomial of `ξ` at
the real places and the block datum at the finite places. Here `ξ` is any vector of the
representation of weight `O.columnCount`, in coordinates indexed by `WeylIndex n O.columnCount`.
Then `(k, k')` multiplies `O.fockDatum ξ` by `χ(s)⁻¹`, where `χ(s) = ∏_w ψ_w(det s_w)` and
`ψ = O.tamePart` is the tame part of the character of the pair. -/
lemma DescentPair.omega_fockDatum_eq_inv_prod_smul (k : stdLevel E r) {s : O.ChosenGL r}
    (hk : reduceFamily O.chosenPlace k = s) (ξ : WeylIndex n O.columnCount → ℂ) :
    O.pairThetaKernel.ω
        ((1, k.val), 1, (liftResidue (firstBlockHom O.toLevelPlaces O.incl s) : stdLevel E n).val)
        (O.fockDatum ξ) =
      (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (s i).val.det)⁻¹ • O.fockDatum ξ := by
  let k' : stdLevel E n := liftResidue (firstBlockHom O.toLevelPlaces O.incl s)
  have h_fin : pairWeil O.W (stdSpace E n) O.charW O.charV ((1, k.val), 1, k'.val) O.blockDatum.val
    =
      (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (s i).val.det)⁻¹ • O.blockDatum.val := by
    simpa only [hk, map_one, mul_one] using
      O.omega_blockDatum_eq_smul k k' 1 (by simp [k', hk, reduceFamily_liftResidue])
  -- Finite points act only on the finite part `O.blockDatum` of the datum.
  change pairWeil O.W (stdSpace E n) O.charW O.charV ((1, k.val), 1, k'.val) (O.fockDatum ξ) = _
  rw [pairWeil_integrated_fin, h_fin, map_smul]

omit [WeilData E] in
/-- An element `s` of the finite group of the chosen places acts on a form on `V` as
`∏_w ψ_w(det s_w)` times translation by the lift of the family `diag(s_w, 1)`, whose block `s_w`
sits on the rows `O.incl`, the embedding of the indices of `W` into those of `V`. Translation is the
representation `algFormRep` on algebraic forms of weight `O.columnCount`, twisted by the power
`O.detExp` of the determinant. -/
lemma DescentPair.coe_formAction (s : O.ChosenGL r) (Ξ : O.FormV) :
    (O.formAction s Ξ).val =
      (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (s i).val.det) • algFormRep O.columnCount
        O.detExp
        (liftResidue (firstBlockHom O.toLevelPlaces O.incl s) : stdLevel E n).val Ξ.val :=
  rfl

/-- Equivariance of the descent θ = `O.normalizedDescent`, which maps forms on V to functions on the
adelic group of W. Let k lie in the stabiliser of the standard lattice in the finite adelic group of
W, and let s be its reduction at the chosen places of the pair. Then (θΞ)(gk) = θ(ρ(s)Ξ)(g) for
ρ = `O.formAction`, every form Ξ on V and every adelic point g. -/
lemma DescentPair.normalizedDescent_mul_eq_normalizedDescent_formAction (k : stdLevel E r)
    {s : O.ChosenGL r} (hk : reduceFamily O.chosenPlace k = s) (Ξ : O.FormV) (g : G E O.signs) :
    O.normalizedDescent Ξ (g * (1, k.val)) = O.normalizedDescent (O.formAction s Ξ) g := by
  -- Both sides are multiples of conjugates of transposed lifts. Move `k` into the datum together
  -- with a lift `k'` of `diag(s, 1)`: the pair `(k, k')` scales the datum by `c⁻¹`, while
  -- `O.formAction s` is `c` times translation by `k'`, where `c = ∏ ψ_w(det s_w)`.
  let k' : stdLevel E n := liftResidue (firstBlockHom O.toLevelPlaces O.incl s)
  let c : ℂ := ∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (s i).val.det
  have h_datum : O.pairThetaKernel.swap.ω ((1, k'.val), 1, k.val)
      (O.fockDatum (highestVector O.columnCount O.paramV)) =
        c⁻¹ • O.fockDatum (highestVector O.columnCount O.paramV) :=
    O.omega_fockDatum_eq_inv_prod_smul k hk _
  have h_form : (O.formAction s Ξ).val = c • algFormRep O.columnCount O.detExp k'.val Ξ.val :=
    O.coe_formAction s Ξ
  have h_conj : starRingEnd ℂ c = c⁻¹ := by
    simp [c, ← Finset.prod_inv_distrib, ← inv_apply_eq_inv', ← star_apply']
  simp only [normalizedDescent_eq_smul_star_lift_swap, Pi.smul_apply, Pi.star_apply]
  -- The transposed lift is equivariant under the pair `(k', k)`.
  rw [h_form, O.pairThetaKernel.swap.lift_equivariant
    (isAutomorphic_algFormCoeff Ξ.val).conj _ (1, k'.val), h_datum]
  -- The scalar `c⁻¹` from the datum matches the conjugate of `c` from the conjugated form.
  simp [lift, ← algFormCoeff_algFormRep, h_conj, mul_assoc, mul_left_comm c⁻¹]

/-- If the parameter `l` on `W` fits the pair, the datum of the highest vector is an arrow from `W`
to `V`: the theta lift by it takes forms of parameter `l` to forms of parameter `O.paramV`. -/
lemma DescentPair.FitsParams.isArrow_fockDatum [Nonempty r] {O : DescentPair E r n}
    {l : NumberField.InfinitePlace E → r → ℤ} (hfit : O.FitsParams l) :
    IsArrow O.pairThetaKernel (typeKernel l O.signs) (typeKernel O.paramV 1)
      (O.fockDatum (highestVector O.columnCount O.paramV)) :=
  (hfit.isEdge.isArrow O.charW O.charV O.blockDatum.property).left

/-- If the parameter `l` on `W` fits the pair, the datum of the highest vector is an arrow from `V`
to `W` between the conjugate types, for the transposed theta kernel. -/
lemma DescentPair.FitsParams.isArrow_swap_fockDatum [Nonempty r] {O : DescentPair E r n}
    {l : NumberField.InfinitePlace E → r → ℤ} (hfit : O.FitsParams l) :
    IsArrow O.pairThetaKernel.swap (star (typeKernel O.paramV 1)) (star (typeKernel l O.signs))
      (O.fockDatum (highestVector O.columnCount O.paramV)) :=
  (hfit.isEdge.isArrow O.charW O.charV O.blockDatum.property).right

/-- The lift `Θ_W` from forms on `W`, of any level and of a parameter `l` that fits the pair, to
algebraic forms on `V`: the theta lift by the datum `O.fockDatum` of the highest vector, read as an
algebraic form. That `l` fits the pair (`New.DescentPair.FitsParams`) means that it corresponds to
the parameter `O.paramV` on `V` and to the numbering and column multiplicities of the pair;
`O.signs` are the signs of `W` and `typeKernel l O.signs` is the type of parameter `l` there. -/
noncomputable def DescentPair.thetaLift [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) : O.W.Form (typeKernel l O.signs) →ₗ[ℂ] O.FormV :=
  (((stdSpace E n).toAlgForm O.isHCParam_paramV).toLinearMap ∘ₗ formLift O.pairThetaKernel
    (typeKernel l O.signs) (typeKernel O.paramV 1)
    (O.fockDatum (highestVector O.columnCount O.paramV))).codRestrict _ fun y ↦ by
    -- The level on `V` acts on the datum through the character of `O.FormV`.
    refine mem_levelSpace.2 fun k ↦ ?_
    have h_datum := O.omega_fockDatum_star 1 k (highestVector O.columnCount O.paramV)
    simp only [map_one, Module.End.one_apply, star_highestVector] at h_datum
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← toAlgForm_formRep,
      hfit.isArrow_fockDatum.formRep_formLift_of_eq_smul h_datum, map_one, Module.End.one_apply,
      map_smul]

/-- The function on the adelic group of `V` attached to the algebraic form `Θ_W y` is the theta lift
of `y` by the datum of the highest vector. -/
lemma DescentPair.ofAlgForm_thetaLift [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) (y : O.W.Form (typeKernel l O.signs)) :
    ofAlgForm O.paramV 1 (O.thetaLift hfit y).val =
      formLift O.pairThetaKernel (typeKernel l O.signs) (typeKernel O.paramV 1)
        (O.fockDatum (highestVector O.columnCount O.paramV)) y :=
  ofAlgForm_toAlgForm O.isHCParam_paramV _

/-- The algebraic form underlying `Θ_W y` is the image under `New.Space.toAlgForm` of the theta
lift of `y` by the datum of the highest vector. -/
lemma DescentPair.coe_thetaLift [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) (y : O.W.Form (typeKernel l O.signs)) :
    (O.thetaLift hfit y).val = (stdSpace E n).toAlgForm O.isHCParam_paramV
      (formLift O.pairThetaKernel (typeKernel l O.signs) (typeKernel O.paramV 1)
        (O.fockDatum (highestVector O.columnCount O.paramV)) y) :=
  rfl

/-- Let `y` be a form on `W` of a parameter `l` that fits the pair (`O.FitsParams l`). Let `k` lie
in the stabiliser of the standard lattice in the finite adelic group of `W`, with reduction `s` at
the chosen places. Then the lift `Θ_W` of the translate of `y` by `k` is `O.formAction s` applied to
`Θ_W y`. -/
lemma DescentPair.thetaLift_formRep [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) (k : stdLevel E r) {s : O.ChosenGL r}
    (hk : reduceFamily O.chosenPlace k = s) (y : O.W.Form (typeKernel l O.signs)) :
    O.thetaLift hfit (O.W.formRep (typeKernel l O.signs) k y) =
      O.formAction s (O.thetaLift hfit y) := by
  -- With `k'` a lift of `diag(s, 1)` and `c = ∏ ψ_w(det s_w)`, the pair `(k, k')` scales the datum
  -- by `c⁻¹`, and `O.formAction s` is `c` times translation by `k'`.
  let k' : stdLevel E n := liftResidue (firstBlockHom O.toLevelPlaces O.incl s)
  let c : ℂ := ∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (s i).val.det
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦
    apply_ne_zero_iff.2 (s i).det_ne_zero.isUnit
  have h_datum : O.pairThetaKernel.ω ((1, k.val), 1, k'.val)
      (O.fockDatum (highestVector O.columnCount O.paramV)) = c⁻¹ • O.fockDatum
        (highestVector O.columnCount O.paramV) :=
    O.omega_fockDatum_eq_inv_prod_smul k hk _
  apply Subtype.ext
  rw [coe_formAction, coe_thetaLift, coe_thetaLift, ← toAlgForm_formRep,
    hfit.isArrow_fockDatum.formRep_formLift_of_eq_smul h_datum, map_smul, smul_inv_smul₀ hc]

/-- Let `w` be a split place such that neither `w` nor `w̄` is a chosen place or a place of the
twist, and let `y` be a form on `W` of a parameter `l` that fits the pair (`O.FitsParams l`). If `y`
is spherical at `w` and the Hecke polynomial at `X` acts on it by `p(X)`, then its lift `Θ_W y` is
spherical at `w` and the Hecke polynomial at `X` acts on it by
`∏_{i<t}(1 − q^i α X) · p(q^t α β⁻¹ X)`. Here `q` is the norm of `w`, `t` is the rank of `V` minus
the rank of `W`, and `α`, `β` are the values `New.AutChar.frobValue` at `w` of the characters
`O.charW` of `W` and `O.charV` of `V`, respectively. -/
lemma DescentPair.hasHeckePolynomial_thetaLift [Nonempty r]
    {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) {w : FinPlace E} (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) {p : ℂ → ℂ} {y : O.W.Form (typeKernel l O.signs)}
    (hy : HasHeckePolynomial (O.W.formRep (typeKernel l O.signs)) hw p y) :
    HasHeckePolynomial (rightRegular ℂ (Gf E n) (WeylIndex n O.columnCount → ℂ)) hw
      (fun X : ℂ ↦
        SiegelWeil.qPochhammer w.q O.rankDiff (O.charW.frobValue r w * X) *
          p (w.q ^ O.rankDiff * O.charW.frobValue r w / O.charV.frobValue n w * X))
      ((O.thetaLift hfit y : O.FormV) : Gf E n → WeylIndex n O.columnCount → ℂ) := by
  -- At `w` both characters are unramified and the datum is the vacuum, so
  -- `SiegelWeil.hasHeckePolynomial_formLift` transfers the Hecke polynomial.
  obtain ⟨h_self_off, h_star_off⟩ : w ∉ O.places ∧ star w ∉ O.places := by
    simpa [conjClosure, not_or] using hw_off
  have hW_unram : CharUnramifiedAt O.charW.baseChange.finPart w :=
    AutChar.HasWeight.charUnramifiedAt rfl rfl
  have hV_unram : CharUnramifiedAt O.charV.baseChange.finPart w :=
    AutChar.HasWeight.charUnramifiedAt (O.tame_eq_one w h_self_off)
      (O.tame_eq_one (star w) h_star_off)
  have h_disjoint : Disjoint (O.levelModulus 2).places.conjClosure {w} := by
    simpa [Rows.places_levelModulus] using hw_off
  have h_vac : (O.W.hom (stdSpace E n)).projOn {w}
    (O.fockDatum (highestVector O.columnCount O.paramV)) =
      O.fockDatum (highestVector O.columnCount O.paramV) := by
    simp [blockDatum, projOn_schrodingerOp_vacElem _ h_disjoint]
  exact (hasHeckePolynomial_toAlgForm_iff _ O.isHCParam_paramV).mpr
    (SiegelWeil.hasHeckePolynomial_formLift (Nat.add_sub_cancel' O.rank_lt.le).symm hW_unram
      hV_unram hw h_vac
      hfit.isArrow_fockDatum hy)

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar)

/-- The lift `Θ_{j,ξ}`, for the tame character `ξ = ϑ`, from the forms of level `J_M` on `W_j` to
the forms on `V_j`. It is the restriction of the lift `Θ_W` of the pair `D.descentPair ϑ j`, and `0`
for `j` outside `1, …, m`. -/
noncomputable def Data.singleLift (j : ℕ) :
    D.principalForms (D.spaceW j) →ₗ[ℂ] (D.descentPair ϑ j).FormV :=
  if hj : j ∈ D.LiftIndex then
    ((D.descentPair ϑ j).thetaLift (D.fitsParams_descentPair ϑ ⟨j, hj⟩)).domRestrict
      (D.principalForms (D.spaceW j))
  else 0

/-- For `1 ≤ j ≤ m`, the lift `D.singleLift ϑ j` is the theta lift of the pair
`D.descentPair ϑ j`. -/
lemma Data.singleLift_apply (j : D.LiftIndex) (y : D.principalForms (D.spaceW j)) :
    D.singleLift ϑ j y = (D.descentPair ϑ j).thetaLift (D.fitsParams_descentPair ϑ j) y.val :=
  LinearMap.congr_fun (dite_eq_left j.property) y

end ThetaLift

/-!
## Formulas for lift and descent, and the block datum

`M` is the family `chosenPlace` of chosen places and `Q` the family `twistPlace` of the places of
the twist.

* `New.DescentPair.blockFn`: the block datum as a function modulo `π_M Q`.
* `New.DescentPair.blockDatum_eq_vacuumDatum`: `New.DescentPair.blockDatum` is the vacuum datum of
  `New.DescentPair.blockFn`.
* `New.DescentPair.isSharpFn_blockFn`, `New.DescentPair.gramFactor_div_card`: the block datum is
  sharp, and the index of the level on `V` times its mass `New.DescentPair.blockMass` is `c_Q` times
  a factor of the chosen places.
-/

section AdjointOfClassSum

open Matrix Finset Fintype SiegelWeil Rows Space DescentPair LevelPlaces Fin Function Sum AutChar

attribute [local instance low] Fintype.ofFinite

variable {E r n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  (O : DescentPair E r n)

/-- The descent `O.normalizedDescent` is adjoint to the lift `Θ_W = O.thetaLift hfit`: for a form
`y` on `W` whose parameter fits the pair `O` and a form `Ξ` on `V`, the inner product of `Θ_W y` and
`Ξ` on `V` equals the Petersson product of `y` and `O.normalizedDescent Ξ` on `W`. -/
lemma DescentPair.inner_thetaLift [WeilData E]
    [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) (y : O.W.Form (typeKernel l O.signs)) (Ξ : O.FormV) :
    inner ℂ (O.thetaLift hfit y) Ξ = O.W.petersson y (O.normalizedDescent Ξ) := by
  -- Pass to the Petersson product on `V` (a factor `c` = index · dimension appears), then move the
  -- lift to the other side, where it becomes the conjugate `adjointLift` of the transposed lift.
  let Φ : 𝒮 (O.W.hom (stdSpace E n)) := O.fockDatum (highestVector O.columnCount O.paramV)
  let x : (stdSpace E n).Form (typeKernel O.paramV 1) :=
    ⟨ofAlgForm O.paramV 1 Ξ.val, isForm_ofAlgForm O.isHCParam_paramV Ξ.val⟩
  let c : ℂ := stdLevelIndex O.levelGroup * card (WeylIndex n O.columnCount)
  have h_star : typeKernel l O.signs = star (star (typeKernel l O.signs)) := (star_star _).symm
  let adjointLift : O.W.Form (typeKernel l O.signs) := conjForm h_star
    (formLift O.pairThetaKernel.swap (star (typeKernel O.paramV 1)) (star (typeKernel l O.signs)) Φ
      (conjForm rfl x))
  have h_adjointLift : adjointLift.val = star (lift O.pairThetaKernel.swap Φ (star x.val)) :=
    congrArg star (hfit.isArrow_swap_fockDatum.coe_formLift _)
  have h_descent : c • adjointLift.val = O.normalizedDescent Ξ := by
    rw [h_adjointLift, O.normalizedDescent_eq_smul_star_lift_swap, mul_comm]
  calc inner ℂ (O.thetaLift hfit y) Ξ
      = c * (stdSpace E n).petersson (ofAlgForm O.paramV 1 (O.thetaLift hfit y).val) x :=
        LevelForm.inner_eq_petersson (stdSpace E n) O.isHCParam_paramV _ Ξ
    _ = c * inner ℂ
          (formLift O.pairThetaKernel (typeKernel l O.signs) (typeKernel O.paramV 1) Φ y) x := by
        rw [ofAlgForm_thetaLift, inner_eq_petersson]
    _ = c * inner ℂ y adjointLift := by
        rw [hfit.isArrow_fockDatum.inner_formLift_adjoint hfit.isArrow_swap_fockDatum rfl h_star]
    _ = O.W.petersson y (O.normalizedDescent Ξ) := by
        rw [← inner_smul_right, inner_eq_petersson, ← h_descent]
        rfl

/-- If the parameter `l` on `W` fits the pair (`New.DescentPair.FitsParams`), the descent
`O.normalizedDescent Ξ` of a form `Ξ` on `V` is a form of parameter `l` on `W`. -/
lemma DescentPair.isForm_normalizedDescent [WeilData E]
    [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ} (hfit : O.FitsParams l) (Ξ : O.FormV) :
      O.W.IsForm (typeKernel l O.signs) (O.normalizedDescent Ξ) := by
  -- `O.normalizedDescent Ξ` is a multiple of the descent from `V` to `W` of the form of `Ξ`.
  let x : (stdSpace E n).Form (typeKernel O.paramV 1) :=
    ⟨ofAlgForm O.paramV 1 Ξ.val, isForm_ofAlgForm O.isHCParam_paramV Ξ.val⟩
  have h_descent : O.W.IsForm (typeKernel l O.signs) (star
      (lift O.pairThetaKernel.swap (O.fockDatum (highestVector O.columnCount O.paramV))
        (star x.val))) :=
    hfit.isEdge.isForm_star_lift_swap O.charW O.charV O.blockDatum.property x
  simpa [normalizedDescent_eq_smul_star_lift_swap] using
    h_descent.smul_add_smul O.W _ h_descent _ 0

/-- For a form `y` on `W` whose parameter fits the pair, the function `g ↦ y(g) θ_W(g, ·)` with
values in the forms on `V` is integrable on `[U(W)]`. Here `θ_W(g, ·) = O.vectorKernelForm g`. -/
lemma DescentPair.integrable_smul_vectorKernelForm [WeilData E] [Nonempty r]
    {l : NumberField.InfinitePlace E → r → ℤ} (hfit : O.FitsParams l)
    (y : O.W.Form (typeKernel l O.signs)) :
    MeasureTheory.Integrable (fun g : G E O.signs ↦ y g • O.vectorKernelForm g)
      O.W.quotMeasure := by
  -- A coordinate in an orthonormal basis is `y` times the conjugate of a form, and forms are
  -- square integrable.
  let b := stdOrthonormalBasis ℂ O.FormV
  have h_coord (i : Fin _) : MeasureTheory.Integrable
      (fun g : G E O.signs ↦ (y g * starRingEnd ℂ (O.normalizedDescent (b i) g)) • b i)
        O.W.quotMeasure :=
    (y.property.memLp.integrable_mul (O.isForm_normalizedDescent hfit (b i)).memLp.star).smul_const
      (b i)
  refine (MeasureTheory.integrable_finsetSum univ fun i _ ↦ h_coord i).congr
    (.of_forall fun g ↦ ?_)
  simp only [normalizedDescent_eq_inner_vectorKernelForm, inner_conj_symm, ← inner_smul_right,
    b.sum_repr']

/-- For the descent pair `O` and a point `g` of `U(W)(𝔸)`, `O.vectorKernelForm g` = `θ_W(g, ·)` is
an algebraic form on the definite space `V = stdSpace E n`, and `ofAlgForm O.paramV 1` turns it
into a function on `U(V)(𝔸)` (all signs `1`). This function is the theta kernel
`h ↦ θ(ω(g, h) φ_W)` of the pair, with the characters `O.charW` of `W` and `O.charV` of `V`, where
`φ_W` is the datum `O.fockDatum` of the highest weight vector of weight `O.columnCount`. -/
lemma DescentPair.ofAlgForm_vectorKernelForm [WeilData E] (g : G E O.signs) (h : G E (1 : n → ℤˣ)) :
    ofAlgForm O.paramV 1 (O.vectorKernelForm g).val h =
      pairTheta O.W (stdSpace E n) O.charW O.charV
        (O.fockDatum (highestVector O.columnCount O.paramV)) (g, h) := by
  -- The real part `x` of `h` moves the highest vector `ζ`, which is real, on both sides.
  obtain ⟨x, k⟩ := h
  let ζ : WeylIndex n O.columnCount → ℂ := highestVector O.columnCount O.paramV
  have h_move : pairWeil O.W (stdSpace E n) O.charW O.charV (1, x, 1) (O.fockDatum ζ) =
      O.fockDatum (star (conjWeylRep O.columnCount O.detExp x ζ)) := by
    simpa only [ζ, star_highestVector, map_one, one_smul, OneMemClass.coe_one] using
      O.omega_fockDatum_star x 1 ζ
  calc ofAlgForm O.paramV 1 (O.vectorKernelForm g).val (x, k)
      = gramForm ζ (conjWeylRep O.columnCount O.detExp x⁻¹ (O.vectorKernel g k)) := rfl
    _ = gramForm (conjWeylRep O.columnCount O.detExp x ζ) (O.vectorKernel g k) := by
        rw [← gramForm_conjWeylRep x, Representation.self_inv_apply]
    _ = pairTheta O.W (stdSpace E n) O.charW O.charV (O.fockDatum ζ) ((g, 1, k) * (1, x, 1)) := by
        rw [gramForm_vectorKernel, pairTheta_mul, h_move]
    _ = _ := by simp [ζ]

/-- Let the parameter `l` on `W` fit the descent pair `O`, and let `y` be a form on `W` of the type
`typeKernel l O.signs` of parameter `l` at the real places. Then the theta lift
`Θ_W y = O.thetaLift hfit y` is `∫ y(g) θ_W(g, ·) dg` over `[U(W)]`. Here
`θ_W(g, ·) = O.vectorKernelForm g`, the measure is that of the Petersson product, and the integral
has values in the forms on `V`. -/
lemma DescentPair.thetaLift_eq_integral [WeilData E]
    [Nonempty r] {l : NumberField.InfinitePlace E → r → ℤ}
    (hfit : O.FitsParams l) (y : O.W.Form (typeKernel l O.signs)) :
    O.thetaLift hfit y = ∫ g : G E O.signs, y g • O.vectorKernelForm g ∂O.W.quotMeasure := by
  -- Both sides have the same image under the injective map `ofAlgForm`.
  refine Subtype.ext (((stdSpace E n).toAlgForm O.isHCParam_paramV).symm.injective
    (Subtype.ext (funext fun h ↦ ?_)))
  let ev : O.FormV →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (LinearMap.proj h ∘ₗ ofAlgForm O.paramV 1 ∘ₗ Submodule.subtype _)
  have h_kernel (g : G E O.signs) : ev (O.vectorKernelForm g) =
      pairTheta O.W (stdSpace E n) O.charW O.charV
        (O.fockDatum (highestVector O.columnCount O.paramV)) (g, h) :=
    O.ofAlgForm_vectorKernelForm g h
  change ofAlgForm O.paramV 1 (O.thetaLift hfit y).val h = ev _
  -- Evaluation of the image at `h` is continuous and linear, so it commutes with the integral.
  rw [ofAlgForm_thetaLift, hfit.isArrow_fockDatum.coe_formLift,
    ← ev.integral_comp_comm (O.integrable_smul_vectorKernelForm hfit y)]
  simp only [map_smul, h_kernel, smul_eq_mul, lift, pairTheta, mul_comm (y.val _)]

/-! ### The block datum and the constant in the Gram form -/

/-- Over a finite commutative ring `R`, the number of `n × r` matrices whose square block on the
rows `ι` is invertible is `card (GL r R) · (card R) ^ ((card n − card r) · card r)`: the block is an
element of `GL r R`, and the other rows are free. -/
lemma card_isUnit_submatrix {R : Type} [CommRing R] [Finite R] (ι : r ↪ n) :
    Nat.card {x : Matrix n r R // IsUnit (x.submatrix ι id)} =
      Nat.card (GL r R) * Nat.card R ^ ((card n - card r) * card r) := by
  let rows : r ⊕ {a : n // a ∉ Set.range ι} ≃ n :=
    (ι.toEquivRange.sumCongr (.refl _)).trans (Equiv.sumCompl fun a : n ↦ a ∈ Set.range ι)
  let blocks : Matrix n r R ≃ Matrix r r R × ({a : n // a ∉ Set.range ι} → r → R) :=
    (rows.symm.arrowCongr (.refl (r → R))).trans (Equiv.sumArrowEquivProdArrow r _ (r → R))
  have card_rows : Nat.card {a : n // a ∉ Set.range ι} = card n - card r := by
    have h_sum := Nat.card_congr rows
    rw [Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := n)] at h_sum
    lia
  calc Nat.card {x : Matrix n r R // IsUnit (x.submatrix ι id)}
      = Nat.card ({x' : Matrix r r R // IsUnit x'} × ({a : n // a ∉ Set.range ι} → r → R)) :=
        Nat.card_congr ((blocks.subtypeEquiv fun _ ↦ Iff.rfl).trans
          Equiv.prodSubtypeFstEquivSubtypeProd)
    _ = Nat.card {x' : Matrix r r R // IsUnit x'} * Nat.card R ^ ((card n - card r) * card r) := by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, card_rows, ← pow_mul, mul_comm (Nat.card r),
          Nat.card_eq_fintype_card (α := r)]
    _ = _ := congrArg (· * _)
        (Nat.card_congr Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv).symm

/-- The block datum as a function of `n × r` matrices `x` modulo `π_M Q = O.levelModulus 1`: with
`x_w` the reduction of `x` at `w` (`levelResidueAt`), it is `0` unless at every chosen place `x_w`
is the inclusion matrix of `O.incl`, the embedding of the indices of `W` into those of `V`, and then
it is `∏ ψ_w (det x'_w)` over the places `w` of the twist, with `x'_w` the block on the rows
`O.incl` (`New.DescentPair.residueBlockDatum`). -/
def DescentPair.blockFn (x : Matrix n r (O.levelModulus 1).ResidueRing) : ℂ :=
  O.residueBlockDatum fun i : O.ChosenIndex ⊕ O.TwistIndex ↦ x.map (levelResidueAt i)

/-- The finite datum `O.blockDatum` of the theta kernel, defined modulo `π_M² Q`, is also the datum
given by the function `O.blockFn` modulo `π_M Q = O.levelModulus 1` and the vacuum elsewhere. -/
lemma DescentPair.blockDatum_eq_vacuumDatum [WeilData E] :
    O.blockDatum = vacuumDatum O.W (stdSpace E n) (O.levelModulus 1) O.blockFn := by
  -- The two moduli have the same places, and both functions factor through the reductions there.
  refine Subtype.ext ?_
  unfold blockDatum vacuumDatum blockFn
  simp only [liftFn_eq_residueDatum places_levelModulus O.residueBlockDatum, places_levelModulus]

/-- For a complex multiplicative character `χ` of a finite field and a square matrix `X` over that
field, the squared modulus of `χ(det X)` is `1` if `X` is invertible and `0` otherwise. -/
lemma star_mulChar_det_mul_self {F : Type} [Field F] [Finite F] (χ : MulChar F ℂ)
    (X : Matrix r r F) [Decidable (IsUnit X)] :
    star (χ X.det) * χ X.det = if IsUnit X then 1 else 0 := by
  rw [MulChar.star_apply', ← MulChar.mul_apply, inv_mul_cancel]
  split_ifs with hX
  · exact MulChar.one_apply ((isUnit_iff_isUnit_det X).1 hX)
  · exact MulChar.map_nonunit _ (mt (isUnit_iff_isUnit_det X).2 hX)

omit [DecidableEq n] in
/-- Chinese remainder theorem for matrices: a matrix modulo `π_M Q = O.levelModulus 1` is the same
as the family of its reductions at the chosen places and the places of `Q`. -/
lemma DescentPair.bijective_map_levelResidueAt :
    Bijective fun (x : Matrix n r (O.levelModulus 1).ResidueRing)
      (i : O.ChosenIndex ⊕ O.TwistIndex) ↦
      (x.map (levelResidueAt i) : Matrix n r (ResField (O.placeAt i))) := by
  have h_card : Nat.card (∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt i))) ≤
      Nat.card (Matrix n r (O.levelModulus 1).ResidueRing) := by
    simp only [Matrix, Nat.card_pi, card_ResField, Finset.prod_const, card_univ]
    simp [O.card_levelModulus_residueRing, prod_pow]
  exact Injective.bijective_of_nat_card_le (fun x y h ↦ (Modulus.matrix_eq_iff_map_modulusResidue_eq
    O.apart.injective O.ideal_levelModulus_one).2 (congrFun h)) h_card

/-- The squared norm of the block datum `O.blockFn`: the sum of `|O.blockFn x|²` over the `n × r`
matrices `x` modulo the product `π_M Q = O.levelModulus 1` of the chosen places `M` and the places
`Q` of the twist, two finite families of places that come with the pair. The function is `0` unless
`x` is the inclusion matrix of `O.incl` at every chosen place, and is then a product over `w ∈ Q` of
characters of the determinant of the block on the rows `O.incl`. So it counts one matrix at each
chosen place; at `w ∈ Q`, of norm `q_w`, it counts the matrices whose block on those rows is
invertible, the other `O.rankDiff` rows being free. The sum is thus the order of
`O.TwistGL r = ∏_w GL_r(k_w)` times `(∏_w q_w) ^ (O.rankDiff * r)`. -/
lemma DescentPair.blockFn_normSq : star O.blockFn ⬝ᵥ O.blockFn =
    Nat.card (O.TwistGL r) * (∏ i : O.TwistIndex, (O.twistPlace i).q) ^ (O.rankDiff * card r) := by
  classical
  let e : Matrix n r (O.levelModulus 1).ResidueRing ≃ ∀ i, Matrix n r (ResField (O.placeAt i)) :=
    Equiv.ofBijective _ O.bijective_map_levelResidueAt
  -- The squared modulus of `O.blockFn` is a product of local indicators.
  let ind : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt i)) → ℂ
    | .inl _ => fun X ↦ if X = inclMatrix _ O.incl then 1 else 0
    | .inr _ => fun X ↦ if IsUnit (X.submatrix O.incl id) then 1 else 0
  have h_sq (x : Matrix n r (O.levelModulus 1).ResidueRing) :
      star (O.blockFn x) * O.blockFn x = ∏ i, ind i (e x i) := by
    rw [blockFn, residueBlockDatum, prod_sum_type]
    split_ifs with h_chosen
    · have h_one : ∏ i, ind (.inl i) (e x (.inl i)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ ite_eq_left (h_chosen i)
      rw [h_one, one_mul, star_prod, ← prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ star_mulChar_det_mul_self _ _
    · obtain ⟨i, hi⟩ : ∃ i : O.ChosenIndex, e x (.inl i) ≠ inclMatrix _ O.incl :=
        not_forall.1 h_chosen
      have h_zero : ∏ i, ind (.inl i) (e x (.inl i)) = 0 :=
        prod_eq_zero (mem_univ i) (ite_eq_right hi)
      rw [mul_zero, h_zero, zero_mul]
  have h_chosen (i : O.ChosenIndex) : ∑ X, ind (.inl i) X = 1 := Fintype.sum_ite_eq' _ fun _ ↦ 1
  have h_twist (i : O.TwistIndex) : ∑ X, ind (.inr i) X =
      Nat.card (GL r (ResField (O.twistPlace i))) * (O.twistPlace i).q ^ (O.rankDiff * card r) := by
    rw [← card_ResField, ← Nat.cast_pow, ← Nat.cast_mul, DescentPair.rankDiff,
      ← card_isUnit_submatrix O.incl, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact sum_boole _ _
  calc star O.blockFn ⬝ᵥ O.blockFn
      = ∑ x : Matrix n r (O.levelModulus 1).ResidueRing, ∏ i, ind i (e x i) :=
        Finset.sum_congr rfl fun x _ ↦ h_sq x
    _ = ∑ X : ∀ i, Matrix n r (ResField (O.placeAt i)), ∏ i, ind i (X i) :=
        e.sum_comp fun X ↦ ∏ i, ind i (X i)
    _ = ∏ i, ∑ X, ind i X := (Fintype.prod_sum ind).symm
    _ = ∏ i : O.TwistIndex, (Nat.card (GL r (ResField (O.twistPlace i))) *
          (O.twistPlace i).q ^ (O.rankDiff * card r) : ℂ) := by
        simp only [prod_sum_type, h_chosen, h_twist, prod_const_one, one_mul]
    _ = Nat.card (O.TwistGL r) * (∏ i, (O.twistPlace i).q) ^ (O.rankDiff * card r) := by
        simp only [prod_mul_distrib, prod_pow, TwistGL, Nat.card_pi, Nat.cast_prod]
        rfl

/-- Let `x` be an `n × r` matrix modulo the product `π_M Q = O.levelModulus 1` of the chosen places
`M` and the places `Q` of the twist, and suppose that the block datum `O.blockFn` does not vanish at
`x`: at each chosen place `x` is the inclusion matrix of `O.incl : r ↪ n`, and at each place of the
twist its block on those rows is invertible. Then this block is the reduction modulo `π_M Q`
(`reductionGL`) of an integral point `k` of the finite adelic group of `W` that lies in the level
`J_M = levelOf O.chosenPlace ⊥` of the integral points that reduce to `1` at every chosen place. -/
lemma DescentPair.exists_reductionGL_eq_submatrix_of_blockFn_ne_zero
    {x : Matrix n r (O.levelModulus 1).ResidueRing} (hx : O.blockFn x ≠ 0) :
    ∃ k : stdLevel E r, k.val ∈ levelOf O.chosenPlace ⊥ ∧
      ((O.levelModulus 1).reductionGL k).val = x.submatrix O.incl id := by
  -- The block is `1` at the chosen places and invertible at the places of `Q`; lift this family.
  classical
  let block (i : O.ChosenIndex ⊕ O.TwistIndex) : Matrix r r (ResField (O.placeAt i)) :=
    (x.map (levelResidueAt i)).submatrix O.incl id
  rw [blockFn, residueBlockDatum, ite_ne_right_iff, prod_ne_zero_iff] at hx
  obtain ⟨hx_chosen, hx_twist⟩ := hx
  have h_chosen (i : O.ChosenIndex) : block (.inl i) = 1 :=
    calc block (.inl i) = (inclMatrix _ O.incl).submatrix O.incl id :=
          congrArg (submatrix · O.incl id) (hx_chosen i)
      _ = 1 := by rw [← inclMatrix_transpose_mul, inclMatrix_transpose_mul_self]
  have h_unit : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, IsUnit (block i)
    | .inl i => by simp only [h_chosen, isUnit_one]
    | .inr i =>
      (isUnit_iff_isUnit_det _).2 (MulChar.apply_ne_zero_iff.1 (hx_twist i (mem_univ i)))
  obtain ⟨k, hk⟩ : ∃ k : stdLevel E r, stdLevel.reduceFamily O.placeAt k = fun i ↦
    (h_unit i).unit :=
    (exists_reduceFamily_eq _).imp fun _ ↦ And.right
  have h_reduce (i : O.ChosenIndex ⊕ O.TwistIndex) :
      (stdLevel.reduceAt (O.placeAt i) k).val = block i := congrArg Units.val (congrFun hk i)
  have h_one : stdLevel.reduceFamily O.chosenPlace k = 1 :=
    funext fun i ↦ Units.ext ((h_reduce (.inl i)).trans (h_chosen i))
  refine ⟨k, mem_levelOf.2 ⟨k.property, h_one⟩, (Modulus.matrix_eq_iff_map_modulusResidue_eq
    O.apart.injective O.ideal_levelModulus_one).2 fun i ↦ ?_⟩
  rw [reductionGL_map_modulusResidue, ← submatrix_map]
  exact h_reduce i

/-- Let `π_M Q = O.levelModulus 1` be the product of the chosen places and the places of the twist.
The block datum `O.blockFn`, which on matrices modulo `π_M Q` is the indicator of the inclusion
matrix at the chosen places times characters of the determinant of the block on the rows `O.incl` at
the places of the twist, is sharp for the level `J_M = levelOf O.chosenPlace ⊥`, principal at the
chosen places and maximal elsewhere. -/
lemma DescentPair.isSharpFn_blockFn [WeilData E] :
    IsSharpFn O.W (stdSpace E n) O.charV (O.levelModulus 1)
    (levelOf O.chosenPlace ⊥) O.blockFn where
  principal_le := by
    rintro _ ⟨k, hk, rfl⟩
    have h_all : stdLevel.reduceFamily O.placeAt k = 1 := O.ker_reductionGL_eq.le hk
    exact mem_levelOf.2 ⟨k.property, funext fun i ↦ congrFun h_all (.inl i)⟩
  le_stdLevel := levelOf_le_stdLevel
  ne_zero h := by
    have h_normSq : star O.blockFn ⬝ᵥ O.blockFn ≠ 0 := by
      rw [O.blockFn_normSq]
      refine mul_ne_zero (Nat.cast_ne_zero.mpr ?_) ?_
      · rw [Nat.card_eq_fintype_card]
        exact ((Fintype.card_pos_iff (α := O.TwistGL r)).mpr ⟨1⟩).ne'
      · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr
          (prod_ne_zero_iff.mpr fun i _ ↦ (O.twistPlace i).q_ne_zero))
    simp [h] at h_normSq
  fixes k hk := by
    -- This is the transformation law of the datum for the pair `(k, 1)`.
    obtain ⟨hk_int, hk_one⟩ : ∃ hk_int : k ∈ stdLevel E r,
        stdLevel.reduceFamily O.chosenPlace ⟨k, hk_int⟩ = 1 := mem_levelOf.1 hk
    have h_law : O.pairThetaKernel.ω ((1, k), 1, 1) O.blockDatum.val = O.blockDatum.val := by
      simpa [hk_one] using O.omega_blockDatum_eq_smul ⟨k, hk_int⟩ 1 1 (by simp [hk_one])
    simpa [← blockDatum_eq_vacuumDatum, pairWeil_apply, Prod.mk_one_one] using h_law
  exists_mul_eq := ⟨(inclMatrix (O.levelModulus 1).ResidueRing O.incl)ᵀ, fun x hx ↦ by
    simpa only [inclMatrix_transpose_mul] using
      O.exists_reductionGL_eq_submatrix_of_blockFn_ne_zero hx⟩

/-- The mass `c_Ψ` of the block datum: the sum of `|O.blockFn x|²` over the `n × r` matrices `x`
modulo `π_M Q` (`New.DescentPair.blockFn_normSq`), divided by the number of these matrices and by
the index `∏_{w ∈ M} |GL_r(k_w)|` of the level `J_M`. -/
def DescentPair.blockMass : ℂ :=
  Nat.card (O.TwistGL r) * (∏ i : O.TwistIndex, (O.twistPlace i).q) ^ (O.rankDiff * card r) /
    card (n × r → (O.levelModulus 1).ResidueRing) / Nat.card (O.ChosenGL r)

/-- Suppose that the signs of `W` agree or that `π_M Q ≠ (1)`. Then the finite datum `O.blockDatum`
is sharp (`New.SiegelWeil.IsSharp`) for the level `J_M = levelOf O.chosenPlace ⊥`, off the places of
`π_M Q` and their conjugates, and its mass is `c_Ψ = O.blockMass`. -/
lemma DescentPair.isSharp_blockDatum [WeilData E]
    (hW : (∀ i j : r, O.signs i = O.signs j) ∨ Nonempty (O.levelModulus 1).places) :
    IsSharp O.charV (O.levelModulus 1).places.conjClosure O.blockDatum.val (levelOf O.chosenPlace ⊥)
      O.blockMass := by
  have h_index : stdLevelIndex (levelOf (n := r) O.chosenPlace ⊥) = Nat.card (O.ChosenGL r) :=
    relIndex_levelOf.trans Subgroup.index_bot
  simpa only [blockMass, ← O.blockFn_normSq, ← h_index, blockDatum_eq_vacuumDatum] using
    O.isSharpFn_blockFn.isSharp hW

/-- The index of the level on `V`, times the sum of `|O.blockFn x|²` over the matrices `x` modulo
`π_M Q` (`New.DescentPair.blockFn_normSq`), over the index of the level `J_M` on `W`. Divided by the
number of these matrices, it is the index of the level on `V` times the mass `c_Ψ` of the block
datum (`New.DescentPair.stdLevelIndex_mul_blockMass`), and this is `c_Q` times a factor of the
chosen places (`New.DescentPair.gramFactor_div_card`). -/
def DescentPair.gramFactor : ℂ :=
  stdLevelIndex O.levelGroup * Nat.card (O.TwistGL r) *
    (∏ w : O.TwistIndex, (O.twistPlace w).q : ℕ) ^ (O.rankDiff * card r) / Nat.card (O.ChosenGL r)

lemma DescentPair.stdLevelIndex_mul_blockMass : stdLevelIndex O.levelGroup * O.blockMass =
    O.gramFactor / card (n × r → (O.levelModulus 1).ResidueRing) := by
  rw [blockMass, gramFactor]
  ring

/-- The constant `c_Q = (Nm Q) ^ (r t) ∏_{w ∈ Q} ∏_{i = t + 1}^{t + r} (1 - q_w ^ (-i))`. Here `r`
is the rank of `W`, `t = O.rankDiff`, so that `V` has rank `r + t`, `q_w` is the norm of `w`, and
`Nm Q` is the product of the `q_w` over `w ∈ Q`. -/
def DescentPair.twistFactor : ℂ :=
  (∏ w : O.TwistIndex, ((O.twistPlace w).q : ℂ)) ^ (card r * O.rankDiff) *
    ∏ w : O.TwistIndex, ∏ i ∈ Icc (O.rankDiff + 1) (O.rankDiff + card r),
      (1 - ((O.twistPlace w).q : ℂ)⁻¹ ^ i)

/-- The contribution of the chosen places to the norm of one lift: the product over the chosen
places `w` of `∏_{i = t + 1}^{t + r} (1 - q_w ^ (-i))` divided by the order of `GL_r(k_w)`, with
`r` the rank of `W` and `t = O.rankDiff`. -/
def DescentPair.chosenFactor : ℂ :=
  ∏ w : O.ChosenIndex,
    (∏ i ∈ Icc (O.rankDiff + 1) (O.rankDiff + card r), (1 - ((O.chosenPlace w).q : ℂ)⁻¹ ^ i)) /
      Nat.card (GL r (ResField (O.chosenPlace w)))

omit [DecidableEq n] in
/-- The factor of the chosen places is not zero, since `q_w ^ i ≠ 1` for `i ≥ 1`. -/
lemma DescentPair.chosenFactor_ne_zero : O.chosenFactor ≠ 0 := by
  refine prod_ne_zero_iff.2 fun w _ ↦
    div_ne_zero (prod_ne_zero_iff.2 fun i hi ↦ ?_) (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  rw [sub_ne_zero, inv_pow, ne_comm, Ne, inv_eq_one]
  exact_mod_cast (one_lt_pow₀ (O.chosenPlace w).one_lt_q (by grind : i ≠ 0)).ne'

/-- The index of the level on `V`, times the order of `∏_{w ∈ Q} GL_r(k_w)`, is the product over all
places `w` of `M` and `Q` of the index in `GL_n(k_w)` of the group that fixes the basis vectors
indexed by `O.incl`. -/
lemma DescentPair.stdLevelIndex_levelGroup_mul_card :
    stdLevelIndex O.levelGroup * Nat.card (O.TwistGL r) =
      ∏ i : O.ChosenIndex ⊕ O.TwistIndex, (MulAction.stabilizer (GL n (ResField (O.placeAt i)))
        (inclMatrix (ResField (O.placeAt i)) O.incl).col).index := by
  -- The component of the level is this group at a place of `M` and a parabolic at a place of `Q`.
  rw [stdLevelIndex, relIndex_levelOf, descentResidueLevel, Seesaw.index_pi_univ, Nat.card_pi,
    prod_sum_type,
    prod_sum_type, mul_assoc, ← prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun w _ ↦ index_rangeParabolic_mul_card_GL O.incl)

/-- The constant `O.gramFactor` of the Gram form of the lift for the descent pair `O`, divided by
the number of `n × r` matrices modulo `π_M Q = O.levelModulus 1`, the product of the chosen places
`M` and the places `Q` of the twist, is `O.chosenFactor * O.twistFactor`. With
`t = O.rankDiff = n - r` and `f(q) = ∏_{i = t + 1}^{t + r} (1 - q ^ (-i))`, the first is
`∏_{w ∈ M} f(q_w) / |GL_r(k_w)|` and the second is `c_Q = (Nm Q) ^ (r t) ∏_{w ∈ Q} f(q_w)`, where
`q_w` is the norm of `w` and `k_w` its residue field. -/
lemma DescentPair.gramFactor_div_card :
    O.gramFactor / card (n × r → (O.levelModulus 1).ResidueRing) = O.chosenFactor *
      O.twistFactor := by
  -- At `w ∈ Q` the index of the parabolic times the order of `GL_r(k_w)` is the index of the group
  -- that fixes `r` basis vectors. This is the number of `n × r` matrices of rank `r` over `k_w`,
  -- and `fullRankProportion w` is their proportion among all `n × r` matrices.
  let fullRankProportion (w : FinPlace E) : ℂ :=
    ∏ i ∈ Icc (O.rankDiff + 1) (O.rankDiff + card r), (1 - (w.q : ℂ)⁻¹ ^ i)
  have h_count (w : FinPlace E) :
      ((MulAction.stabilizer (GL n (ResField w)) (inclMatrix (ResField w) O.incl).col).index : ℂ) =
        w.q ^ (card n * card r) * fullRankProportion w := by
    simp only [cast_index_stabilizer_inclMatrix, card_ResField, fullRankProportion, rankDiff,
      Nat.sub_add_cancel O.rank_lt.le]
  have h_card : card (n × r → (O.levelModulus 1).ResidueRing) =
      ∏ i : O.ChosenIndex ⊕ O.TwistIndex, (O.placeAt i).q ^ (card n * card r) := by
    simp [O.card_levelModulus_residueRing, prod_pow, prod_sum_type, placeAt]
  have h_card_ne :
      (∏ i : O.ChosenIndex ⊕ O.TwistIndex, ((O.placeAt i).q : ℂ) ^ (card n * card r)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.2 (O.placeAt i).one_lt_q.ne_bot)
  calc O.gramFactor / card (n × r → (O.levelModulus 1).ResidueRing)
      = (∏ i : O.ChosenIndex ⊕ O.TwistIndex, fullRankProportion (O.placeAt i)) *
          (∏ w : O.TwistIndex, (O.twistPlace w).q : ℕ) ^ (O.rankDiff * card r) /
          Nat.card (O.ChosenGL r) := by
        rw [gramFactor, ← Nat.cast_mul, stdLevelIndex_levelGroup_mul_card, h_card]
        push_cast [h_count, prod_mul_distrib]
        field_simp [h_card_ne]
    _ = O.chosenFactor * O.twistFactor := by
        rw [chosenFactor, twistFactor, prod_sum_type, prod_div_distrib, Nat.card_pi,
          mul_comm O.rankDiff]
        push_cast [fullRankProportion, placeAt, elim_inl, elim_inr]
        ring

end AdjointOfClassSum

/-!
## The lift from W_j, adjoint to the descent

`Θ_{j,ξ}` with `ξ = ϑ`, or `Θ_j` for short, is the lift `D.singleLift ϑ j`, and
`J_M = levelOf D.chosenPlace ⊥` is the level of the forms `D.principalForms`.
-/

section AdjointLift

open Matrix Finset Fintype SiegelWeil Rows Space DescentPair LevelPlaces Fin Function Sum AutChar

attribute [local instance low] Fintype.ofFinite

namespace Data

variable {P : Parameters} (D : Data P)

section FixedTwist

variable (ϑ : D.TameChar)

/-- The term of a coset `γ` in Rallis' formula for two forms `y'`, `y` of principal level on a space
`V` of rank `r`, such as `W_j`. It is `mc(γ)⟨y', R(γ)y⟩` (`New.SiegelWeil.cosetTerm`), with the
vacuum coefficient `mc` (the matrix coefficient of the vacuum vector of the Weil representation) for
the rank `r + t = card (D.Y 1)` of `V_j` and the second character `(D.descentPair ϑ j).charV` of the
pair, divided by the number of `(r + t) × r` matrices modulo `π_M Q = D.twistModulus ϑ 1`. Here
`γ` is a coset of finite points modulo those that are integral away from the places of `π_M Q` and
their conjugates. -/
abbrev rallisTerm {s : D.RowIndex → ℤˣ} (j : ℕ) (V : Space D.E D.RowIndex s)
    (y' y : D.principalForms V)
    (γ : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ) : ℂ :=
  cosetTerm (card (D.Y 1)) (D.descentPair ϑ j).charV (D.twistModulus ϑ 1).places.conjClosureᶜ y'.val
    y.val γ /
    card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing)

/-- The series `∑_γ mc(γ) γ` of Rallis' formula for the `j`-th lift with the tame character `ϑ`, on
functions on the adelic points of a unitary group of rank `r` with signs `s`. It is
`New.SiegelWeil.rallisSeries` for the rank `r + t = card (D.Y 1)` of `V_j`, the character
`(D.descentPair ϑ j).charV`, and the places off `π_M Q = D.twistModulus ϑ 1` and its conjugate. -/
abbrev liftSeries {s : D.RowIndex → ℤˣ} (j : ℕ) : (New.G D.E s → ℂ) → New.G D.E s → ℂ :=
  rallisSeries (card (D.Y 1)) (D.descentPair ϑ j).charV (D.twistModulus ϑ 1).places.conjClosureᶜ

/-- The rank `r + t` of `V_j` exceeds twice the rank `r` of `W_j`. -/
lemma two_mul_card_rowIndex_lt : 2 * card D.RowIndex < card (D.RowIndex ⊕ Fin D.t) := by
  grind [card_rowIndex, card_rowIndex_sum_fin]

/-- The series `D.liftSeries ϑ j` of a form of level `J_M` on a space `V` of rank `r` is a form of
level `J_M` on `V`. -/
lemma exists_principalForms_eq_liftSeries {s : D.RowIndex → ℤˣ} (j : ℕ)
    {V : Space D.E D.RowIndex s} (y : D.principalForms V) :
    ∃ z : D.principalForms V, ⇑z.val = D.liftSeries ϑ j ⇑y.val := by
  -- The block datum is sharp for `J_M`. So off `π_M Q` the character is unramified, and `J_M`
  -- contains the integral points.
  have h_sharp := (D.descentPair ϑ j).isSharp_blockDatum (.inr nonempty_modulus_places)
  obtain ⟨z, hz_level, hz⟩ := exists_form_eq_rallisSeries D.two_mul_card_rowIndex_lt
    h_sharp.isUnramifiedOn h_sharp.inf_supportedOn_le
      (levelOf_le_stdLevel.trans stdLevel_le_localLevel)
    (mem_levelSpace_formRep_iff.1 y.property)
  exact ⟨⟨z, mem_levelSpace_formRep_iff.2 hz_level⟩, hz⟩

/-- Fix a tame character `ϑ`, a lift index `j` and a space `V` of rank `r` with signs `s`. The forms
`D.principalForms V` are those on `V` of the fixed parameter of `D` and of the level `J_M`,
principal at the chosen places and maximal elsewhere. Let `x`, `y`, `z` be such forms, with `z` the
series `D.liftSeries ϑ j y = ∑_γ mc(γ) γ y`. Here `γ` runs over the finite points of `U(V)` modulo
those integral away from `D.twistModulus ϑ 1` (the product of the chosen places and the places of
`ϑ`) and its conjugate, taken at representatives supported away from these places, and
`mc(γ) = vacuumCoeff (r + t) charV γ = (charV(det γ) · finMultiplier(γ) ^ (r + t))⁻¹`, for the rank
`r + t = card (D.Y 1)` of `V_j` and the character `charV` on that side of the `j`-th pair. Then
`⟨x, z⟩` is the sum of the terms `mc(γ) ⟨x, γ y⟩` (`New.SiegelWeil.cosetTerm`). -/
lemma hasSum_cosetTerm_of_eq_liftSeries {s : D.RowIndex → ℤˣ} {j : ℕ}
    {V : Space D.E D.RowIndex s} (x : D.principalForms V) {y z : D.principalForms V}
    (hz : ⇑z.val = D.liftSeries ϑ j ⇑y.val) :
    HasSum (cosetTerm (card (D.Y 1)) (D.descentPair ϑ j).charV
      (D.twistModulus ϑ 1).places.conjClosureᶜ x.val y.val)
      (inner ℂ x z) := by
  have h_inner : inner ℂ x z = V.petersson x.val (D.liftSeries ϑ j y.val) :=
    congrArg (V.petersson x.val) hz
  -- The Petersson product with the series may be taken term by term.
  have h_series := hasSum_petersson_rallisSeries (S := V) D.two_mul_card_rowIndex_lt
    (D.descentPair ϑ j).charV (D.twistModulus ϑ 1).places.conjClosureᶜ
      y.val.property.isBoundedMeasurable
    (x.val.property.memLp.integrable one_le_two) 1
  simp only [mul_one] at h_series
  rwa [h_inner]

/-- For every `j`, every tame character `ϑ` and every space `W` of rank `r` with signs `s` there is
a linear endomorphism `R` of the forms of level `J_M` on `W` that sends every form `y` to the series
`D.liftSeries ϑ j y = ∑_γ mc(γ) γ y` of the formula for the inner product of two theta lifts
(Rallis' formula). The sum is over the finite points of `U(W)` modulo those integral away from the
chosen places, the places of `ϑ` and their conjugates; `γ` acts by right translation, and
`mc(γ) = (charV(det γ) · finMultiplier(γ) ^ (r + t))⁻¹`, for the rank `r + t` of `V_j` and the
character `charV` on that side of the `j`-th pair. -/
lemma exists_end_eq_liftSeries {s : D.RowIndex → ℤˣ} (j : ℕ) (W : Space D.E D.RowIndex s) :
    ∃ R : Module.End ℂ (D.principalForms W),
      ∀ y : D.principalForms W, ⇑(R y).val = D.liftSeries ϑ j ⇑y.val := by
  choose seriesForm h_seriesForm using D.exists_principalForms_eq_liftSeries ϑ j (V := W)
  -- The form `seriesForm y` is determined by its inner products, which are sums of terms linear
  -- in `y`.
  have h_sum (x y : D.principalForms W) : HasSum
      (cosetTerm (card (D.Y 1)) (D.descentPair ϑ j).charV (D.twistModulus ϑ 1).places.conjClosureᶜ
        x.val y.val)
      (inner ℂ x (seriesForm y)) :=
    D.hasSum_cosetTerm_of_eq_liftSeries ϑ x (h_seriesForm y)
  have h_add (y y' : D.principalForms W) : seriesForm (y + y') = seriesForm y + seriesForm y' :=
    ext_inner_left ℂ fun x ↦ by
      rw [inner_add_right]
      refine (h_sum x (y + y')).unique (((h_sum x y).add (h_sum x y')).congr_fun fun γ ↦ ?_)
      rw [Submodule.coe_add, cosetTerm, cosetTerm, cosetTerm, map_add, inner_add_right, mul_add]
  have h_smul (a : ℂ) (y : D.principalForms W) : seriesForm (a • y) = a • seriesForm y :=
    ext_inner_left ℂ fun x ↦ by
      rw [inner_smul_right]
      refine (h_sum x (a • y)).unique (((h_sum x y).mul_left a).congr_fun fun γ ↦ ?_)
      rw [Submodule.coe_smul, cosetTerm, cosetTerm, map_smul, inner_smul_right, mul_left_comm]
  exact ⟨{ toFun := seriesForm, map_add' := h_add, map_smul' := h_smul }, h_seriesForm⟩

/-- The operator `Ral_{j,ξ}` on the forms of level `J_M` on a space `V` of rank `r`: it sends a form
to its series `D.liftSeries ϑ j` (`New.Data.coe_rallisOperator_apply`). -/
def rallisOperator {s : D.RowIndex → ℤˣ} (j : ℕ) (V : Space D.E D.RowIndex s) :
    Module.End ℂ (D.principalForms V) :=
  (D.exists_end_eq_liftSeries ϑ j V).choose

lemma coe_rallisOperator_apply {s : D.RowIndex → ℤˣ} (j : ℕ) (V : Space D.E D.RowIndex s)
    (y : D.principalForms V) :
    ⇑(D.rallisOperator ϑ j V y).val = D.liftSeries ϑ j ⇑y.val :=
  (D.exists_end_eq_liftSeries ϑ j V).choose_spec y

/-- The matrix coefficient `⟨x, R y⟩` of `R = D.rallisOperator ϑ j V` is the sum of the terms
`mc(γ) ⟨x, γ y⟩` (`New.SiegelWeil.cosetTerm`). -/
lemma hasSum_inner_rallisOperator {s : D.RowIndex → ℤˣ} (j : ℕ) (V : Space D.E D.RowIndex s)
    (x y : D.principalForms V) :
    HasSum (cosetTerm (card (D.Y 1)) (D.descentPair ϑ j).charV
      (D.twistModulus ϑ 1).places.conjClosureᶜ x.val y.val)
      (inner ℂ x (D.rallisOperator ϑ j V y)) :=
  D.hasSum_cosetTerm_of_eq_liftSeries ϑ x (D.coe_rallisOperator_apply ϑ j V y)

/-- Adjointness for 1 ≤ j ≤ m: the class sum inner product of the lift `D.singleLift ϑ j y` with a
form Ξ on V_j equals the Petersson product on W_j of y with the descent θΞ, the class sum
`(D.descentPair ϑ j).normalizedDescent Ξ` for the pair (W_j, V_j). -/
theorem inner_singleLift {j : D.LiftIndex} (y : D.principalForms (D.spaceW j))
    (Ξ : (D.descentPair ϑ j).FormV) :
    inner ℂ (D.singleLift ϑ j y) Ξ = (D.spaceW j).petersson y.val
      ((D.descentPair ϑ j).normalizedDescent Ξ) := by
  rw [D.singleLift_apply]
  exact (D.descentPair ϑ j).inner_thetaLift (D.fitsParams_descentPair ϑ j) y.val Ξ

/-- The adjoint of the theta lift `D.singleLift ϑ j` sends a form `Ξ` on `V_j` to the form on `W_j`
whose function on the adelic group `U(W_j)(𝔸)` is `θ Ξ`: at `g` it is the sum, over the classes `h`
of `U(V_j)` at the level of `Ξ`, of the conjugate theta kernel at `(g, h)` applied to `Ξ(h)`, each
class divided by the order of its automorphism group. -/
theorem coe_adjoint_singleLift {j : D.LiftIndex} (Ξ : (D.descentPair ϑ j).FormV) :
    (((D.singleLift ϑ j).adjoint Ξ).val : New.G D.E (D.signsW j) → ℂ) =
      (D.descentPair ϑ j).normalizedDescent Ξ := by
  let O : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) := D.descentPair ϑ j
  -- The form `θ Ξ` has level `J_M`: integral points with trivial reduction fix it.
  have h_level : HasLevel (O.normalizedDescent Ξ) (levelOf D.chosenPlace ⊥) := by
    rintro _ ⟨k, hk : stdLevel.reduceFamily O.chosenPlace k = 1, rfl⟩ g
    change O.normalizedDescent Ξ (g * (1, k.val)) = O.normalizedDescent Ξ g
    simpa using O.normalizedDescent_mul_eq_normalizedDescent_formAction k hk Ξ g
  let descentForm : D.principalForms (D.spaceW j) :=
    ⟨⟨O.normalizedDescent Ξ, O.isForm_normalizedDescent (D.fitsParams_descentPair ϑ j) Ξ⟩,
      mem_levelSpace_formRep_iff.2 h_level⟩
  have h_eq : (D.singleLift ϑ j).adjoint Ξ = descentForm := ext_inner_left ℂ fun y ↦ by
    rw [LinearMap.adjoint_inner_right, inner_singleLift, Submodule.coe_inner, inner_eq_petersson]
  rw [h_eq]

/-- The descent is the inner product with the kernel: for a form `φ` on `V_j` and `g` in
`U(W_j)(𝔸)`, the value at `g` of the adjoint of the lift applied to `φ` is the inner product of the
form `New.DescentPair.vectorKernelForm` at `g` with `φ`. -/
theorem adjoint_singleLift_apply {j : D.LiftIndex} (φ : (D.descentPair ϑ j).FormV)
    (g : New.G D.E (D.signsW j)) :
    ((D.singleLift ϑ j).adjoint φ).val g = inner ℂ ((D.descentPair ϑ j).vectorKernelForm g) φ := by
  rw [coe_adjoint_singleLift]
  exact (D.descentPair ϑ j).normalizedDescent_eq_inner_vectorKernelForm φ g

/-- The lift is integration against the kernel: the lift of a form `y` of level `J_M` on `W_j` is
the integral over `g` in `[U(W_j)]` of `y(g)` times the form `New.DescentPair.vectorKernelForm` at
`g`. -/
theorem singleLift_eq_integral {j : D.LiftIndex} (y : D.principalForms (D.spaceW j)) :
    D.singleLift ϑ j y = ∫ g : New.G D.E (D.signsW j),
      y.val g • (D.descentPair ϑ j).vectorKernelForm g ∂(D.spaceW j).quotMeasure :=
  (D.singleLift_apply ϑ j y).trans
    ((D.descentPair ϑ j).thetaLift_eq_integral (D.fitsParams_descentPair ϑ j) y.val)

/-- For `1 ≤ j ≤ m`, a form `Ξ` on `V_j` has descent `θ Ξ = 0` exactly when it is orthogonal to the
lifts of all forms of level `J_M` on `W_j`. -/
theorem normalizedDescent_eq_zero_iff {j : D.LiftIndex} (Ξ : (D.descentPair ϑ j).FormV) :
    (D.descentPair ϑ j).normalizedDescent Ξ = 0 ↔
      ∀ y : D.principalForms (D.spaceW j), inner ℂ (D.singleLift ϑ j y) Ξ = 0 := by
  have h_descent : (D.descentPair ϑ j).normalizedDescent Ξ = 0 ↔ (D.singleLift ϑ j).adjoint Ξ =
    0 := by
    rw [← D.coe_adjoint_singleLift]
    exact ⟨fun h ↦ Subtype.ext (Subtype.ext h), fun h ↦ by rw [h]; rfl⟩
  simp only [h_descent, ← LinearMap.adjoint_inner_right]
  exact ⟨fun h y ↦ by simp [h], fun h ↦ ext_inner_left ℂ (by simpa using h)⟩

/-- The function `ofAlgForm` on the adelic group of `V_j`, applied to the algebraic form
`D.singleLift ϑ j y`, is the theta lift `formLift` of `y`. -/
lemma ofAlgForm_singleLift {j : D.LiftIndex} (y : D.principalForms (D.spaceW j)) :
    ofAlgForm (D.descentPair ϑ j).paramV 1 (D.singleLift ϑ j y).val =
      formLift (D.descentPair ϑ j).pairThetaKernel (typeKernel D.paramW (D.signsW j))
        (typeKernel (D.descentPair ϑ j).paramV 1)
        ((D.descentPair ϑ j).fockDatum (highestVector (D.descentPair ϑ j).columnCount
          (D.descentPair ϑ j).paramV))
        y.val := by
  rw [D.singleLift_apply]
  exact (D.descentPair ϑ j).ofAlgForm_thetaLift (D.fitsParams_descentPair ϑ j) y.val

end FixedTwist

/-- Let `ϑ` be a tame character, that is a weight `0` character of `U(1)(𝔸)` that is at most tamely
ramified, at a finite set of places, and let `j` lie in `D.LiftIndex`, the integers `1, …, m` for
the number `m = D.m` of lifts of the data. Then the theta lift `D.singleLift ϑ j` by the `j`-th pair
twisted by `ϑ` is injective. -/
theorem singleLift_injective (ϑ : D.TameChar) {j : D.LiftIndex} :
    Injective (D.singleLift ϑ j) := by
  -- The block datum is sharp for `J_M`, so Rallis' formula gives the injectivity of the lift `L`.
  let O : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) := D.descentPair ϑ j
  let L : O.W.Form (typeKernel D.paramW O.signs) →ₗ[ℂ]
      (stdSpace D.E (D.RowIndex ⊕ Fin D.t)).Form (typeKernel O.paramV 1) :=
    formLift O.pairThetaKernel (typeKernel D.paramW O.signs) (typeKernel O.paramV 1)
      (O.fockDatum (highestVector O.columnCount O.paramV))
  obtain ⟨C, -, h_rallis⟩ := rallis_inner_product_cosetTerm (S := D.spaceW j)
    (T := stdSpace D.E (D.RowIndex ⊕ Fin D.t)) (D.fitsParams_descentPair ϑ j).isEdge
    D.two_mul_card_rowIndex_lt
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  have h_inj : L y.val = 0 → y.val = 0 :=
    (h_rallis O.charW O.charV (O.isSharp_blockDatum (.inr nonempty_modulus_places)) y.val
      (mem_levelSpace_formRep_iff.1 y.property)).left
  have h_up : ofAlgForm O.paramV 1 (D.singleLift ϑ j y).val = L y.val := D.ofAlgForm_singleLift ϑ y
  have h_zero : L y.val = 0 := Subtype.ext (by rw [← h_up, hy]; exact map_zero _)
  exact Subtype.ext (h_inj h_zero)

/-- For `1 ≤ j ≤ m` there is a constant `A ≠ 0` such that for every tame character `ϑ` the Gram form
`⟨Θ_j x, Θ_j y⟩` of the theta lift `Θ_j = D.singleLift ϑ j` on the forms of level `J_M` on `W_j` is
`A` times `gramFactor` times the sum over `γ` of `mc(γ)⟨x, γ y⟩ / #matrices`. Here
`π_M Q = D.twistModulus ϑ 1` is the product of the chosen places and the places of `ϑ`. The index
`γ` runs over the finite points (`Gf`) of `U(W_j)` modulo the subgroup `localLevel` of those that
are integral away from the places of `π_M Q` and their conjugates. The coefficient is
`mc(γ) = (charV(det γ) · finMultiplier(γ) ^ (r + t))⁻¹`, with `r + t` the rank of `V_j` and
`#matrices` the number of `(r + t) × r` matrices modulo `π_M Q`. -/
theorem exists_hasSum_rallisTerm_inner_singleLift (j : D.LiftIndex) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ (ϑ : D.TameChar) (x y : D.principalForms (D.spaceW j)),
      HasSum (fun γ : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex
        (D.twistModulus ϑ 1).places.conjClosureᶜ ↦
          A * (D.descentPair ϑ j).gramFactor * D.rallisTerm ϑ j (D.spaceW j) x y γ)
        (inner ℂ (D.singleLift ϑ j x) (D.singleLift ϑ j y)) := by
  -- The block datum is sharp for `J_M`, so Rallis' formula gives the Gram form of the lift `L`.
  -- The constant `C` depends only on the real data, which do not involve `ϑ`, as `ϑ` has weight
  -- `0`; they are written for the trivial character.
  obtain ⟨C, hC, h_rallis⟩ := rallis_inner_product_cosetTerm (S := D.spaceW j)
    (T := stdSpace D.E (D.RowIndex ⊕ Fin D.t)) (D.fitsParams_descentPair .one j).isEdge
    D.two_mul_card_rowIndex_lt
  let dim : ℂ := card (WeylIndex (D.Y 1) (D.descentPair .one j).columnCount)
  refine ⟨C * dim, mul_ne_zero hC NeZero.out, fun ϑ x y ↦ ?_⟩
  let O : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) := D.descentPair ϑ j
  let V : Space D.E (D.RowIndex ⊕ Fin D.t) 1 := stdSpace D.E (D.RowIndex ⊕ Fin D.t)
  let L : O.W.Form (typeKernel D.paramW O.signs) →ₗ[ℂ] V.Form (typeKernel O.paramV 1) :=
    formLift O.pairThetaKernel (typeKernel D.paramW O.signs) (typeKernel O.paramV 1)
      (O.fockDatum (highestVector O.columnCount O.paramV))
  let term : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ →
    ℂ :=
    cosetTerm (card (D.Y 1)) O.charV (D.twistModulus ϑ 1).places.conjClosureᶜ x.val y.val
  have h_gram : HasSum (fun γ ↦ C * O.blockMass * term γ) (V.petersson (L x.val) (L y.val)) :=
    (h_rallis O.charW O.charV (O.isSharp_blockDatum (.inr nonempty_modulus_places)) y.val
      (mem_levelSpace_formRep_iff.1 y.property)).right x.val
  -- The class sum product is index · dimension · `⟨L x, L y⟩`.
  have h_inner : inner ℂ (D.singleLift ϑ j x) (D.singleLift ϑ j y) =
      stdLevelIndex O.levelGroup * dim * V.petersson (L x.val) (L y.val) := by
    rw [LevelForm.inner_eq_petersson V O.isHCParam_paramV (D.singleLift ϑ j x),
      D.ofAlgForm_singleLift ϑ x, D.ofAlgForm_singleLift ϑ y]
    rfl
  have h_mass : stdLevelIndex O.levelGroup * O.blockMass =
      O.gramFactor / card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing) :=
        O.stdLevelIndex_mul_blockMass
  rw [h_inner]
  refine (h_gram.mul_left _).congr_fun fun γ ↦ ?_
  calc C * dim * O.gramFactor * D.rallisTerm ϑ j (D.spaceW j) x y γ
      = C * dim * (O.gramFactor / card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing)) *
        term γ := by
        rw [rallisTerm]; ring
    _ = stdLevelIndex O.levelGroup * dim * (C * O.blockMass * term γ) := by rw [← h_mass]; ring

/-- The Gram form of one lift, term by term: for `1 ≤ j ≤ m`, on the forms of level `J_M` on the
rank `r` space `W_j` of the data `D`, `⟨Θ_j x, Θ_j y⟩ = ∑_γ c_j c_Q mc(γ) ⟨x, γ y⟩`, with
`Θ_j = D.singleLift ϑ j` the theta lift to the definite space `V_j` of rank `r + t`. The constant
`c_j ≠ 0` does not depend on the tame character `ϑ`. With `Q` the places of `ϑ`, `c_Q` is
`New.DescentPair.twistFactor`. The sum runs over the finite points of `U(W_j)` modulo those that are
integral away from the places of `π_M Q = D.twistModulus ϑ 1` and their conjugates. As in
`New.SiegelWeil.cosetTerm`, a coset is represented by a point `γ` supported away from these places,
which acts by right translation. Its coefficient `mc(γ) = (charV(det γ) · finMultiplier(γ) ^
(r + t))⁻¹` (`New.SiegelWeil.vacuumCoeff`) is that by which `γ` changes the matrix coefficient of
the unramified vector of the Weil representation, for the character
`charV = (D.descentPair ϑ j).charV` on the side of `V_j`. -/
theorem exists_hasSum_inner_singleLift (j : D.LiftIndex) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (ϑ : D.TameChar) (x y : D.principalForms (D.spaceW j)),
      HasSum (fun γ : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex
        (D.twistModulus ϑ 1).places.conjClosureᶜ ↦
          c * (D.descentPair ϑ j).twistFactor *
            cosetTerm (card (D.Y 1)) (D.descentPair ϑ j).charV
              (D.twistModulus ϑ 1).places.conjClosureᶜ x.val y.val γ)
        (inner ℂ (D.singleLift ϑ j x) (D.singleLift ϑ j y)) := by
  obtain ⟨A, hA, h_gram⟩ := D.exists_hasSum_rallisTerm_inner_singleLift j
  refine ⟨A * (D.descentPair .one j).chosenFactor, mul_ne_zero hA (chosenFactor_ne_zero _),
    fun ϑ x y ↦ (h_gram ϑ x y).congr_fun fun γ ↦ ?_⟩
  -- The chosen places and the ranks do not depend on `ϑ`.
  have h_factor : (D.descentPair ϑ j).gramFactor / card
    (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing) =
      (D.descentPair .one j).chosenFactor * (D.descentPair ϑ j).twistFactor :=
    (D.descentPair ϑ j).gramFactor_div_card
  rw [mul_assoc A, ← h_factor, rallisTerm]
  ring

/-- **Norm of one lift.** For `1 ≤ j ≤ m` there is a constant `c_j ≠ 0` such that for every tame
character `ϑ` the lift `Θ_j = D.singleLift ϑ j` satisfies `Θ_j^* Θ_j = c_j c_Q R` on the forms of
level `J_M` on `W_j`. Here `c_Q` is `New.DescentPair.twistFactor` and `R` is the series of Rallis'
formula (`New.Data.rallisOperator`). -/
theorem exists_adjoint_singleLift_comp_eq (j : D.LiftIndex) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ ϑ : D.TameChar,
      (D.singleLift ϑ j).adjoint ∘ₗ D.singleLift ϑ j =
        (c * (D.descentPair ϑ j).twistFactor) • D.rallisOperator ϑ j (D.spaceW j) := by
  obtain ⟨c, hc, h_gram⟩ := D.exists_hasSum_inner_singleLift j
  refine ⟨c, hc, fun ϑ ↦ LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_⟩
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.smul_apply, inner_smul_right]
  exact (h_gram ϑ x y).unique ((D.hasSum_inner_rallisOperator ϑ j (D.spaceW j) x y).mul_left _)

/-- Let `ϑ` be a tame character, let `1 ≤ j ≤ m`, and let `y` be a form of level `J_M` on `W_j` in
`D.eigenPart (D.spaceW j) p`: each `D.heckeOperator (w, i)`, which is `T_{w,i}` at a split place `w`
not above `M` and `0` elsewhere, acts on `y` by `p (w, i)`. Then at each split `w` with `w`, `w̄`
off the chosen places and those of the twist, the lift `D.singleLift ϑ j y` is spherical. Its Hecke
polynomial is the q-Pochhammer polynomial of rank `t` times the rank `r` polynomial of the
eigenvalues `p (w, ·)`, both at rescaled variables. -/
theorem hasLiftHeckePolynomial_singleLift (ϑ : D.TameChar) {j : D.LiftIndex}
    {p : FinPlace D.E × ℕ → ℂ} {y : D.principalForms (D.spaceW j)}
    (hy : y ∈ D.eigenPart (D.spaceW j) p) :
    (D.descentPair ϑ j).HasLiftHeckePolynomial (D.singleLift ϑ j y) fun (w : FinPlace D.E) (i : ℕ) ↦
      p (w, i) := by
  intro w hw hw_off
  -- The chosen places are among the places of the pair.
  have h_off : w ∉ (Set.range D.chosenPlace).conjClosure := by simp_all [descentPair, levelPlaces]
  rw [D.singleLift_apply]
  exact (D.descentPair ϑ j).hasHeckePolynomial_thetaLift (D.fitsParams_descentPair ϑ j) hw hw_off
    (D.hasHeckePolynomial_of_mem_eigenPart _ hy ⟨hw, h_off⟩)

/-- Let `ϑ` be a tame character, let `1 ≤ j ≤ m`, and let `w` be a split place such that `w` and
`w̄` are neither chosen places nor places of the twist. The Hecke polynomial operator
`H_w(X) = ∑_i (−X)^i q^{i(i−1)/2} T_{w,i}` on the forms on `V_j`, at the value `X = (α q^{t−1})⁻¹`,
kills the lift `D.singleLift ϑ j y` of every form `y` of level `J_M` on `W_j`. Here `q` is the norm
of `w` and `α` is the Frobenius value at `w` of the character `(D.descentPair ϑ j).charW`, the
character of the pair on the side of `W_j`. -/
theorem heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero (ϑ : D.TameChar) {j : D.LiftIndex}
    {w : FinPlace D.E} (hw : star w ≠ w) (hw_off : w ∉ (D.descentPair ϑ j).places.conjClosure)
    (y : D.principalForms (D.spaceW j)) :
    (D.descentPair ϑ j).heckePolyOnForms hw hw_off ((D.descentPair ϑ j).liftHeckeRoot w)
      (D.singleLift ϑ j y) = 0 := by
  -- The forms with an eigensystem span, and the lift of such a form is killed.
  let heckeCompLift : D.principalForms (D.spaceW j) →ₗ[ℂ] (D.descentPair ϑ j).FormV :=
    (D.descentPair ϑ j).heckePolyOnForms hw hw_off ((D.descentPair ϑ j).liftHeckeRoot w) ∘ₗ
      D.singleLift ϑ j
  have h_eigen (p : FinPlace D.E × ℕ → ℂ) :
      D.eigenPart (D.spaceW j) p ≤ LinearMap.ker heckeCompLift :=
    fun x hx ↦ heckePolyOnForms_liftHeckeRoot_eq_zero hw hw_off
      (D.hasLiftHeckePolynomial_singleLift ϑ hx)
  exact (D.iSup_eigenPart_eq_top (D.spaceW j)).ge.trans (iSup_le h_eigen) Submodule.mem_top

/-- The lift `D.singleLift ϑ j` commutes with the finite group `D.chosenGL = ∏ GL_r(k_w)` of the
chosen places, which acts on the forms on `W_j` by `New.Data.principalRep` and on the forms on `V_j`
by `New.DescentPair.formAction`. -/
theorem singleLift_principalRep (ϑ : D.TameChar) {j : D.LiftIndex} (s : D.chosenGL)
    (y : D.principalForms (D.spaceW j)) :
    D.singleLift ϑ j (D.principalRep (D.spaceW j) s y) =
      (D.descentPair ϑ j).formAction s (D.singleLift ϑ j y) := by
  rw [D.singleLift_apply, D.singleLift_apply]
  exact (D.descentPair ϑ j).thetaLift_formRep (D.fitsParams_descentPair ϑ j) _
    (reduceFamily_liftResidue (w := D.chosenPlace) s) y.val

end Data

end AdjointLift

end New

end

end GrhPort0

-- New.OneLift.HeckeValues.CharacterLiftNorm
section GrhPort1

/-!
# The lift of a character and its squared norm as a Hecke L-value

Let `p = (ν, z)` be a critical pair (`New.Data.CriticalPair`) with `z ≥ 2` and `ϑ` a tame character
with set of places `Q`. The first section defines the lift `φ` of `ν ϑ` from `U(1)` to the definite
`U(2 z)`, a denominator for its values, and its normalized squared norm. The second section works
with any lift data `X` (`New.LValueData`) and the lift `X.trivialLift`, which differs from `φ` by
the scales of the vacuum and of the derivatives. For even rank `2 k ≥ 4` its squared norm is an
explicit multiple of the value at `k` of the partial Hecke `L`-function of `X.u1Char⁻¹`, where
`X.u1Char` is the character of the data.

## Main definitions and results

* `New.Data.CriticalPair.trivialLift`: the lift `φ` of `ν ϑ`, which is the lift for these data times
  `vacuumScale ^ card n` and `(π̄ * jetScale) ^ rowLengthSum`, where `π = D.piMBar`.
* `New.Data.CriticalPair.denomBound`: a denominator `n_ν` for the values of `φ`.
* `New.Data.CriticalPair.algPart`: the squared norm of `φ` divided by `N(Q) ^ (2 z - 1)`;
  `New.Data.CriticalPair.integralAlgebraicPart` is its multiple by
  `n_L = chosenGroupOrder * denomBound ^ 2`.
* `New.LValueData.trivialLift_eq_smul_thetaLift`: `X.trivialLift` is the theta lift of the constant
  function `1` times the index of the level of `U(1)`.
* `New.LValueData.hasLiftHeckePolynomial_trivialLift`: at split places off the level,
  `X.trivialLift` is spherical, with the Hecke polynomials of a lift of the trivial system
  (`New.DescentPair.HasLiftHeckePolynomial`).
* `New.LValueData.inner_thetaLift_constForm_self`: Rallis' inner product formula
  `New.SiegelWeil.IsSharp.petersson_lift_eq_integral` for the constant `1`. It gives the squared
  norm of the theta lift of `1` as a multiple of the sum of the coefficients of the vacuum.

Notions from other files:
* `New.Data.TameChar`: a character of `U(1)(𝔸)` of weight `0` whose tame part is supported on a
  finite set `Q` of places of norm prime to `D.M * D.N`, with `Q` disjoint from its conjugate.
* `New.LValueData`: two families of split places (`chosenPlace`, and `twistPlace` for `Q`), row
  lengths `rowLength`, and a character `u1Char` of `U(1)(𝔸)` whose tame part is trivial off these
  places.
* `New.LValueData.descentPair`: the descent datum (`New.DescentPair`) attached to the data. Its
  source is the definite line, and its weight has one row of length `rowLength τ` at each infinite
  place `τ`.
* `New.Parameters.vacuumScale`, `New.Parameters.jetScale`: the scaling factor of the vacuum, and the
  scale at which Taylor series of theta functions are taken.
* `New.Data.chosenGroupOrder`: a common multiple of the orders of the stabilisers in the class sums.
* `New.placeSign`: signs on the places of `E` whose Euler product at `k` is the value at `2 k` of
  the zeta function `ζ_F` of the maximal real subfield `F`, over which `E` is unramified.

## Relation to the literature

See `Lib.SiegelWeil.RallisInner.SharpData` for sources.
-/

noncomputable section

/-! ## The lift of a pair, its denominator and the algebraic part -/

section AlgebraicPartDefs

open Fintype

namespace New.Data.CriticalPair

variable {P : Parameters} {D : Data P} (p : D.CriticalPair) (n : Type) [Fintype n] [DecidableEq n]

/-- For the pair `p = (ν, z)`, the index set `n` has `2 z` elements, and `z ≥ 2`. -/
abbrev HasLiftRank : Prop := card n = 2 * p.z ∧ 2 ≤ p.z

/-- The pair `p = (ν, z)`, with `ν` of weight `-c`, has empty row: `c τ = z` at every infinite place
`τ`. Moreover the index set `n` has `2 z` elements, and `z ≥ 2`. -/
abbrev HasEmptyRow : Prop := (∀ τ : D.Φ, p.negWeight τ = p.z) ∧ p.HasLiftRank n

/-- The sum `∑ τ, (c τ - z)` of the row lengths of the pair `p = (ν, z)` with `ν` of weight `-c`. It
is the total order of the derivatives in the lift. -/
@[simp] abbrev rowLengthSum : ℕ := ∑ τ : D.Φ, (p.negWeight τ - p.z)

/-- A denominator for the values of the lift: the number `n_ν = M ^ (4 f z) * (M d) ^ j`, where
`M = D.M`, `f = D.f` is the number of infinite places, `d = P.d`, and `j = p.rowLengthSum` is the
sum of the row lengths. -/
def denomBound : ℕ := D.M ^ (2 * D.f * (2 * p.z)) * (D.M * P.d) ^ p.rowLengthSum

variable {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n] (H : p.HasLiftRank n)
  (ϑ : D.TameChar)

/-- The lift data `New.LValueData` for the pair `p = (ν, z)` twisted by the tame character `ϑ`, when
`n` has `2 z ≥ 4` elements: the chosen places together with the set `Q` of `ϑ`, the row lengths
`c τ - z` and the character `ν ϑ`. -/
abbrev lValueData : LValueData D.E n where
  toLevelPlaces := D.levelPlaces ϑ
  rowLength := fun τ ↦ p.negWeight τ - p.z
  u1Char := p.character * ϑ.toAutChar
  tamePart := p.tamePart * ϑ.tamePart
  hasWeight := by simpa [H, le_negWeight] using p.hasWeight.mul ϑ.hasWeight
  one_lt_card := by lia
  unramified := by simp_all [levelPlaces, ϑ.tamePart_eq_one, tamePart_eq_one, range_chosenPlace]

/-- The lift `φ` of `ν ϑ`, an algebraic form on the definite `U(n)` with the weight, level and level
character of the descent datum `(lValueData H ϑ).descentPair` (the space `New.DescentPair.FormV`).
It is the lift for the data `lValueData H ϑ`, multiplied by `vacuumScale ^ card n`, which makes the
vacuum integral, and by the power `rowLengthSum` of the scale `star piMBar * jetScale` of the
derivatives. Both scales are taken at `towerExp = D.towerExp`, the exponent that selects the field
`D.E = P.E towerExp`. -/
def trivialLift : (lValueData H ϑ).descentPair.FormV :=
  (P.vacuumScale D.towerExp ^ card n *
      (star (D.piMBar : ℂ) * P.jetScale D.towerExp) ^ p.rowLengthSum) •
    (lValueData H ϑ).trivialLift

/-- The algebraic part `L^alg(z, ν ϑ) = ‖φ‖ ^ 2 / N(Q) ^ (2 z - 1)`, viewed in `ℂ`: the squared norm
of the lift `φ = trivialLift H ϑ`, divided by a power of the product `N(Q)` of the norms of the
places in the set `Q` of `ϑ`. -/
@[simp] def algPart : ℂ := ‖trivialLift H ϑ‖ ^ 2 / ϑ.normQ ^ (card n - 1)

/-- The multiple `n_L L^alg(z, ν ϑ)` of `algPart H ϑ` by the natural number
`n_L = chosenGroupOrder * denomBound ^ 2`. -/
def integralAlgebraicPart : ℂ := (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) * algPart H ϑ

end New.Data.CriticalPair

end AlgebraicPartDefs

/-!
## The lift of the constant function and the squared norm

This section concerns the unscaled lift `New.LValueData.trivialLift` from `U(1)` to the definite
`U(n)`, for lift data `X`. Here `New.AutChar.L μ S` is the `L`-function of `x ↦ μ(x / x̄)` without
the factors at `S` and its conjugates, and `New.hookNumber` is the squared Fock norm of the highest
vector of a weight.
-/

namespace New

open Matrix Fintype ComplexConjugate MeasureTheory Fock Complex SiegelWeil Rows Finset MulAction
  Space Subgroup

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] (X : LValueData E n)

/-! ### The lift is a multiple of the theta lift of `1` -/

omit [DecidableEq n] in
/-- For lift data `X` let `W = X.descentPair.W` be the source of the theta lift: the standard
positive definite hermitian space of rank one over the CM field `E`, with adelic unitary group
`U(1) = G E X.descentPair.signs`. The constant function `1` on this group is a form of parameter
`0`: it is automorphic, bounded, and fixed by right convolution over the real points with
`typeKernel 0 X.descentPair.signs` if this kernel is integrable (`New.Space.IsForm`). -/
lemma LValueData.isForm_const_one :
    X.descentPair.W.IsForm (typeKernel 0 X.descentPair.signs) fun _ : G E X.descentPair.signs ↦
      1 := by
  -- It is the function attached to the constant algebraic form whose value is a unit vector.
  let ψ : AlgForm Unit X.descentPair.columnCount (0 : NumberField.InfinitePlace E → ℤ) :=
    ⟨fun _ ↦ highestVector X.descentPair.columnCount 0, by simp [smoothFunctions, rightStabilizer],
      fun γ g ↦ by simp [weightRep]⟩
  have h_one : ofAlgForm 0 1 ψ = fun _ : G E (1 : Unit → ℤˣ) ↦ 1 := funext fun g ↦ by
    simpa [algFormCoeff_apply, ψ] using gramForm_highestVector_self fun w ↦ (X.isHCParam_zero w).1
  rw [← h_one]
  exact isForm_ofAlgForm X.isHCParam_zero ψ

/-- The constant function `1` as a form of parameter `0` on the source line of `X.descentPair`. -/
def LValueData.constForm : X.descentPair.W.Form (typeKernel 0 X.descentPair.signs) :=
  ⟨fun _ ↦ 1, X.isForm_const_one⟩

/-- The lift `X.trivialLift` is the theta lift `Θ_W 1` of the constant function `1` on `U(1)`, times
the index of the principal level at the chosen places. -/
theorem LValueData.trivialLift_eq_smul_thetaLift [WeilData E] :
    X.trivialLift = (stdLevelIndex X.chosenLevel : ℂ) •
      X.descentPair.thetaLift X.fitsParams_descentPair X.constForm := by
  -- Pair both sides with a form `y`. As `Θ_W 1 = ∫ θ_W(g, ·) dg`, the product with `Θ_W 1` is the
  -- integral of the descent `⟨θ_W(g, ·), y⟩` of `y`, which depends only on the class of `g` at
  -- the level; so the integral is a class sum.
  refine ext_inner_right ℂ fun y ↦ ?_
  have h_descent := X.descentPair.isForm_normalizedDescent X.fitsParams_descentPair y
  let f (g : Gf E Unit) : ℂ := inner ℂ (X.kernelForm g) y
  have h_avg (g : Gf E Unit) : ∫ x : GInf E (1 : Unit → ℤˣ),
    X.descentPair.normalizedDescent y (x, g) = f g := by
    simp [f, X.normalizedDescent_eq_inner_kernelForm]
  have h_level : X.chosenLevel ≤ rightStabilizer f :=
    X.kernelForm_invariant.2.trans fun k hk g ↦ congrArg (inner ℂ · y) (hk g)
  have h_sum : inner ℂ X.trivialLift y = stdClassSum X.chosenLevel f := by
    simp [f, X.inner_trivialLift 1, X.normalizedDescent_eq_inner_kernelForm]
  have h_lift : inner ℂ (X.descentPair.thetaLift X.fitsParams_descentPair X.constForm) y =
      (stdLevelIndex X.chosenLevel : ℂ)⁻¹ * stdClassSum X.chosenLevel f :=
    calc _ = ∫ g, X.descentPair.normalizedDescent y g ∂X.descentPair.W.quotMeasure := by
          rw [DescentPair.thetaLift_eq_integral, ← inner_conj_symm, ← integral_inner
            (X.descentPair.integrable_smul_vectorKernelForm X.fitsParams_descentPair X.constForm),
            ← integral_conj]
          simp [constForm, DescentPair.normalizedDescent_eq_inner_vectorKernelForm]
      _ = _ := integral_quotMeasure_eq_classSum h_descent.rat_mul h_avg _ h_level
        h_descent.continuous
  rw [inner_smul_left, map_natCast, h_lift, h_sum, mul_inv_cancel_left₀ (by simp)]

/-- For lift data `X` the target of the theta lift is the definite `U(n)`, with forms of weight
`mixedWeight n colsPlus colsMinus`: as `colsMinus = 0` and `colsPlus τ` has `X.rowLength τ` columns
of height `1`, it has the single row `X.rowLength τ` at each infinite place `τ`. Let `paramV` be the
doubled Harish-Chandra parameter of this weight and `highestVector` its highest weight vector in the
order that `paramV` gives to the basis.

The lift of the constant function `1` on adelic `U(1)` by the theta kernel `pairThetaKernel` of the
two spaces, at the datum `fockDatum` of the highest vector, is the function `ofAlgForm` on adelic
`U(n)` attached to the algebraic form `X.trivialLift`, divided by the index of the level
`X.chosenLevel` in the integral points of `U(1)`. -/
lemma LValueData.lift_fockDatum_const_one [WeilData E] :
    lift X.descentPair.pairThetaKernel (X.descentPair.fockDatum
        (highestVector (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus)
          X.descentPair.paramV))
        (fun _ : G E X.descentPair.signs ↦ 1) =
      (stdLevelIndex X.chosenLevel : ℂ)⁻¹ • ofAlgForm X.descentPair.paramV 1 X.trivialLift.val := by
  have h_val : X.trivialLift.val = (stdLevelIndex X.chosenLevel : ℂ) •
      (X.descentPair.thetaLift X.fitsParams_descentPair X.constForm).val :=
    congrArg Subtype.val X.trivialLift_eq_smul_thetaLift
  rw [h_val, map_smul, inv_smul_smul₀ (by simp), X.descentPair.ofAlgForm_thetaLift,
    X.fitsParams_descentPair.isArrow_fockDatum.coe_formLift]
  rfl

/-- The lift `X.trivialLift` has the Hecke polynomials of a lift of the trivial system of
eigenvalues. That is, at a split place `w` of norm `q` with neither `w` nor `w̄` among the places of
`X`, it is spherical with Hecke polynomial `∏_{l < N - 1} (1 - q ^ l α T) * (1 - q ^ (N - 1) α β⁻¹
T)`. Here `N = card n`, and `α`, `β` are the values `New.AutChar.frobValue` at `w` of the characters
`charW`, `charV` of the descent datum `X.descentPair`, for the spaces of ranks `1` and `N`. -/
lemma LValueData.hasLiftHeckePolynomial_trivialLift [WeilData E] :
    X.descentPair.HasLiftHeckePolynomial X.trivialLift 1 := by
  intro w hw hw_off
  -- The constant `1` on `U(1)` has the polynomial `1 - Y`; transfer it along the theta lift.
  have h_one : HasHeckePolynomial (X.descentPair.W.formRep (typeKernel 0 X.descentPair.signs)) hw
      (qPochhammer w.q (card Unit)) X.constForm :=
    hasHeckePolynomial_qPochhammer hw fun _ ↦ rfl
  have h_poly (Y : ℂ) :
      heckePolyEval Unit w ((1 : FinPlace E → ℕ → ℂ) w) Y = qPochhammer w.q (card Unit) Y := by
    simp [heckePolyEval, sub_eq_add_neg, sum_range_succ]
  obtain ⟨h_fixed, h_hecke⟩ :=
    X.descentPair.hasHeckePolynomial_thetaLift X.fitsParams_descentPair hw hw_off h_one
  have h_val : X.trivialLift.val.val = (stdLevelIndex X.chosenLevel : ℂ) •
      (X.descentPair.thetaLift X.fitsParams_descentPair X.constForm).val.val :=
    congrArg (·.val.val) X.trivialLift_eq_smul_thetaLift
  rw [h_val]
  refine ⟨Submodule.smul_mem _ _ h_fixed, fun T ↦ ?_⟩
  simp only [map_smul, h_poly]
  rw [h_hecke, smul_comm]

/-! ### Indices, masses and the real integral -/

/-- Let `F` be the residue field at `w` and `i : n` the index given by the embedding
`X.descentPair.incl : Unit ↪ n`. The subgroup `rangeParabolic` of `GL n F`, the stabiliser of the
hyperplane spanned by the basis vectors other than the `i`-th, has index
`1 + q + ⋯ + q ^ (card n - 1)`, where `q = #F`. -/
lemma LValueData.index_rangeParabolic_incl (w : FinPlace E) :
    (rangeParabolic (R := ResField w) X.descentPair.incl).index =
      ∑ j ∈ range (card n), Nat.card (ResField w) ^ j := by
  -- The inverse transpose takes it to the block triangular group, the stabiliser of a line.
  rw [index_rangeParabolic]
  refine index_stabilizer_line (X.descentPair.incl ()) fun g ↦ forall_congr' fun j ↦ ?_
  -- `False < True` in `Prop`, so the block condition concerns the entries in column `incl ()`.
  have h_lt (k : n) : (k ∉ Set.range X.descentPair.incl) < (j ∉ Set.range X.descentPair.incl) ↔
      k = X.descentPair.incl () ∧ j ≠ X.descentPair.incl () := by
    simp only [Set.mem_range, lt_iff_le_not_ge, le_Prop_eq]
    grind
  simp only [h_lt, and_imp, forall_eq]

/-- Let `F` be the residue field at `w`. The matrix `inclMatrix F X.descentPair.incl` has one
column, a standard basis vector of `F ^ n`. The index of its stabiliser in `GL n F` is the number
`#F ^ card n - 1` of non-zero vectors. -/
lemma LValueData.index_stabilizer_inclMatrix_col (w : FinPlace E) :
    (stabilizer (GL n (ResField w)) (inclMatrix (ResField w) X.descentPair.incl).col).index =
      Nat.card (ResField w) ^ Fintype.card n - 1 := by
  set A : Matrix n Unit (ResField w) := inclMatrix (ResField w) X.descentPair.incl
  have h_stab : stabilizer (GL n (ResField w)) A.col = stabilizer (GL n (ResField w)) (A.col ()) :=
    ext fun _ ↦ funext_iff.trans Unique.forall_iff
  rw [h_stab, index_stabilizer_GL_vector (by simp [A, inclMatrix, funext_iff, Matrix.one_apply])]

/-- The pairing `fockPairing ℂ P Q = P(∂) Q (0)` of two polynomials is unchanged when the variables
are renamed along an injective map. -/
lemma fockPairing_rename_rename {σ τ : Type} (e : σ ↪ τ) (P Q : MvPolynomial σ ℂ) :
    fockPairing ℂ (P.rename e) (Q.rename e) = fockPairing ℂ P Q := by
  change jet ℂ (P.rename e) (Q.rename e : MvPolynomial τ ℂ) = jet ℂ P Q
  rw [← MvPowerSeries.rename_coe, jet_rename e rfl]

/-- Let `X` be lift data and `κ = X.descentPair.columnCount` the weight with one row of length
`X.rowLength τ` at each infinite place `τ`. Let `η` be its highest weight vector, for the order of
the basis given by `paramV`, the doubled Harish-Chandra parameter of this weight, and let
`P = fockPoly η` be the polynomial in the coordinates of `Hom(W, V)` at the infinite places that
corresponds to `η`, with `W`, `V` the definite spaces of ranks `1` and `card n`. Then the squared
Fock norm `⟨P̄, P⟩` is the hook number, where `⟨P, Q⟩ = fockPairing ℂ P Q = P(∂) Q (0)`. -/
lemma LValueData.fockPairing_fockPoly_highestVector [WeilData E] :
    fockPairing ℂ ((X.descentPair.fockPoly
      (highestVector X.descentPair.columnCount X.descentPair.paramV)).map conj)
        (X.descentPair.fockPoly (highestVector X.descentPair.columnCount X.descentPair.paramV)) =
      hookNumber X.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) := by
  -- The pairing of the polynomials `toPoly` is the hook number times the Gram form, which is `1`
  -- on the highest vector; `toPoly` is the harmonic polynomial with its variables renamed.
  let η : WeylIndex n X.descentPair.columnCount → ℂ :=
    highestVector X.descentPair.columnCount X.descentPair.paramV
  have h_unit : gramForm η η = 1 :=
    gramForm_highestVector_self fun w ↦ (X.descentPair.isHCParam_paramV w).1
  have h_gram :
      fockPairing ℂ (toPoly (fun _ ↦ n) X.descentPair.columnCount (conj ∘ η))
        (toPoly (fun _ ↦ n) X.descentPair.columnCount η) =
        hookNumber X.descentPair.columnCount (rankAt fun _ ↦ n) * gramForm η η :=
    fockPairing_toPoly_toPoly ..
  let e : NumberField.InfinitePlace E × n × Unit ↪ (Σ _ : NumberField.InfinitePlace E, n) × ℕ :=
    ⟨fun c ↦ (⟨c.1, c.2.1⟩, 0), by simp_intro _ [Prod.ext_iff]⟩
  have h_rename : toPoly (fun _ ↦ n) X.descentPair.columnCount η = (X.descentPair.fockPoly η).rename
    e :=
    X.toPoly_eq_rename_fockPoly η
  rwa [h_unit, mul_one, ← map_toPoly, h_rename, MvPolynomial.map_rename,
    fockPairing_rename_rename] at h_gram
/-- The group `GL Unit (ResField w)` of invertible 1×1 matrices over the residue field `ResField w`
at `w` has as many elements as the unit group `(ResField w)ˣ` of this field. -/

lemma natCard_GL_unit_resField (w : FinPlace E) :
    Nat.card (GL Unit (ResField w)) = Nat.card (ResField w)ˣ :=
  Nat.card_congr (Units.mapEquiv uniqueRingEquiv.toMulEquiv).toEquiv

omit [DecidableEq n] in
/-- The index of the level `X.chosenLevel` in the integral points of `U(1)` is the product of the
numbers `q - 1` of units of the residue fields at the places `X.chosenPlace`. -/
lemma LValueData.stdLevelIndex_chosenLevel :
    (stdLevelIndex X.chosenLevel : ℂ) = ∏ i : X.ChosenIndex, (((X.chosenPlace i).q : ℂ) - 1) := by
  simp [stdLevelIndex, relIndex_levelOf, natCard_GL_unit_resField,
    Nat.card_units, Nat.card_pi, card_ResField]

/-- For lift data `X` let `i` be the index that the embedding `X.descentPair.incl : Unit ↪ n` picks.
The group `descentResidueLevel` consists of the families in the `GL n k_w`, over the places `w` of
the data (`toLevelPlaces`), that fix the `i`-th basis vector at each `X.chosenPlace` and preserve
the span of the other basis vectors at each `X.twistPlace`. Its preimage `levelOf` under reduction
is the level of the forms on `U(n)`. Its index (`relIndex`) in the group `stdLevel E n` of integral
points has a factor `q ^ N - 1` at each place `X.chosenPlace`, where a vector is fixed, and
`1 + q + ⋯ + q ^ (N - 1)` at each place `X.twistPlace`, where a hyperplane is preserved. Here
`N = card n` and `q` is the norm of the place. -/
lemma LValueData.relIndex_descentResidueLevel :
    ((levelOf X.descentPair.placeAt (descentResidueLevel X.descentPair.toLevelPlaces
      X.descentPair.incl)).relIndex
        (stdLevel E n) : ℂ) =
      (∏ i : X.ChosenIndex, (((X.chosenPlace i).q : ℂ) ^ card n - 1)) *
        ∏ i : X.TwistIndex, ∑ j ∈ range (card n), ((X.twistPlace i).q : ℂ) ^ j := by
  simp +instances [descentResidueLevel, ↓relIndex_levelOf, Seesaw.index_pi_univ,
    X.index_rangeParabolic_incl,
    X.index_stabilizer_inclMatrix_col, card_ResField]

/-- The mean of `|Ψ|²` for the block datum `Ψ = X.descentPair.blockFn`, that is the proportion of
the columns in its support, written as an explicit product (see `blockMass_eq_blockMeanSquare_div`):
a factor `q ^ (-card n)` at each place `X.chosenPlace` and `(q - 1) / q` at each place
`X.twistPlace`, where `q` is the norm of the place. -/
def LValueData.blockMeanSquare : ℂ :=
  (∏ i : X.ChosenIndex, (((X.chosenPlace i).q : ℂ) ^ Fintype.card n)⁻¹) *
    ∏ i : X.TwistIndex, (((X.twistPlace i).q : ℂ) - 1) / (X.twistPlace i).q

/-- For lift data `X` the block datum `Ψ = X.descentPair.blockFn` is a function of the columns `x`
of length `card n` modulo the places of `X`: it is zero unless `x` reduces at each `X.chosenPlace`
to one fixed basis vector, and then it is the product over the `X.twistPlace` of the tame characters
at one fixed entry of `x`. The mass `X.descentPair.blockMass` is defined as the sum of `|Ψ x|²` over
these columns, divided by the number of columns and by the order of the product of the groups
`GL Unit k_w` at the places `X.chosenPlace`. It equals the product `X.blockMeanSquare` of `q ^ (-N)`
over the chosen places and `(q - 1) / q` over the twist places (`q` the norm of the place,
`N = card n`), divided by the index of `X.chosenLevel` in the integral points of `U(1)`. -/
lemma LValueData.blockMass_eq_blockMeanSquare_div :
    X.descentPair.blockMass = X.blockMeanSquare / stdLevelIndex X.chosenLevel := by
  have h_twist (w : FinPlace E) :
      ((w.q : ℂ) - 1) / w.q = (w.q - 1) * w.q ^ (card n - 1) / w.q ^ card n := by
    have hq : (w.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr w.q_ne_zero
    rw [div_eq_div_iff hq (pow_ne_zero _ hq), ← mul_pow_sub_one X.one_lt_card.ne_bot (w.q : ℂ)]
    ring
  calc X.descentPair.blockMass
      = (∏ i, (((X.twistPlace i).q : ℂ) - 1) * ((X.twistPlace i).q : ℂ) ^ (card n - 1)) /
          ((∏ i, ((X.chosenPlace i).q : ℂ) ^ card n) * ∏ i, ((X.twistPlace i).q : ℂ) ^ card n) /
          ∏ i, (((X.chosenPlace i).q : ℂ) - 1) := by
        -- `Nat.card` is kept, so that `Nat.card_pi` splits the products of groups.
        simp +instances [DescentPair.blockMass, X.card_levelModulus_residueRing, Nat.card_pi,
          natCard_GL_unit_resField, Nat.card_units, mul_pow, prod_mul_distrib, prod_pow,
          card_ResField, DescentPair.rankDiff, -Nat.card_eq_fintype_card]
    _ = X.blockMeanSquare / stdLevelIndex X.chosenLevel := by
        simp only [X.stdLevelIndex_chosenLevel, blockMeanSquare, h_twist, prod_div_distrib,
          prod_inv_distrib]
        ring

/-- Let `F = X.descentPair.blockDatum` be the finite datum given by the function
`X.descentPair.blockFn` of columns modulo the places of `X` and by the vacuum at the other finite
places. Let `S₀` be the set of the places of `X` and their conjugates, and `J = X.chosenLevel`. Then
`F` is sharp for the action `ω` of `U(1)` with character `X.descentPair.charV`: it is a vacuum off
`S₀`, and at the finite points `g` integral off `S₀` the coefficient `⟨F, ω(g) F⟩` is `⟨F, F⟩ ≠ 0`
for `g ∈ J` and `0` otherwise. Its mass, `⟨F, F⟩` over the index of `J`, is the mean square
`X.blockMeanSquare` of the block datum over this index. -/
lemma LValueData.isSharp_blockDatum [WeilData E] :
    IsSharp X.descentPair.charV X.places.conjClosure X.descentPair.blockDatum.val X.chosenLevel
      (X.blockMeanSquare / stdLevelIndex X.chosenLevel) := by
  have h_places : (X.descentPair.levelModulus 1).places = X.places := places_levelModulus
  rw [← X.blockMass_eq_blockMeanSquare_div, ← h_places]
  exact X.descentPair.isSharp_blockDatum (.inl fun _ _ ↦ rfl)

/-- A place of the lift data `X` of norm `q` enters the norm of the lift, besides the index of
`X.chosenLevel` at a chosen place, through three factors:
* its factor in `blockMeanSquare`, the mean square of the block datum: `q ^ (-N)` at a place
`X.chosenPlace` and `(q - 1) / q` at a place `X.twistPlace`, where `N = card n`;
* its factor in the index (`relIndex`) of the level of the forms on `U(n)` in the integral points
`stdLevel E n`.
* the factor `(1 - q ^ (-N))⁻¹` of `ζ_F(N)`, with `F` the real subfield.

So the product over all places of `X` is `N(Q) ^ (N - 1)`, with `N(Q)` the product of the norms of
the twist places. -/
lemma LValueData.blockMeanSquare_mul_relIndex_mul_prod_eq_pow :
    X.blockMeanSquare *
        (levelOf X.descentPair.placeAt (descentResidueLevel X.descentPair.toLevelPlaces
          X.descentPair.incl)).relIndex
          (stdLevel E n) *
        ∏ i : X.ChosenIndex ⊕ X.TwistIndex, (1 - (((X.placeAt i).q : ℂ) ^ Fintype.card n)⁻¹)⁻¹ =
      (∏ i : X.TwistIndex, (X.twistPlace i).q : ℕ) ^ (Fintype.card n - 1) := by
  have h_card : card n ≠ 0 := X.one_lt_card.ne_bot
  have h_ne (w : FinPlace E) : (w.q : ℂ) ^ card n - 1 ≠ 0 :=
    sub_ne_zero.2 (mod_cast (one_lt_pow₀ w.one_lt_q h_card).ne')
  have h_chosen (w : FinPlace E) :
      ((w.q : ℂ) ^ card n)⁻¹ * (w.q ^ card n - 1) * (1 - ((w.q : ℂ) ^ card n)⁻¹)⁻¹ = 1 := by
    have hqN : (w.q : ℂ) ^ card n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr w.q_ne_zero)
    have h1 : 1 - ((w.q : ℂ) ^ card n)⁻¹ ≠ 0 := by
      refine sub_ne_zero.2 fun h ↦ h_ne w ?_
      rw [inv_eq_one.mp h.symm]; ring
    field_simp [hqN, h1]
    exact div_self (h_ne w)
  have h_twist (w : FinPlace E) : ((w.q : ℂ) - 1) / w.q * (∑ j ∈ range (card n), (w.q : ℂ) ^ j) *
      (1 - ((w.q : ℂ) ^ card n)⁻¹)⁻¹ = w.q ^ (card n - 1) := by
    have hq : (w.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr w.q_ne_zero
    have hqN : (w.q : ℂ) ^ card n ≠ 0 := pow_ne_zero _ hq
    have h1 : 1 - ((w.q : ℂ) ^ card n)⁻¹ ≠ 0 := by
      refine sub_ne_zero.2 fun h ↦ h_ne w ?_
      rw [inv_eq_one.mp h.symm]; ring
    rw [div_mul_eq_mul_div, mul_geom_sum]
    field_simp [hq, hqN, h1]
    rw [mul_div_assoc, div_self (h_ne w), mul_one, mul_pow_sub_one h_card (w.q : ℂ)]
  calc _ = (∏ i, ((X.chosenPlace i).q ^ card n : ℂ)⁻¹ * ((X.chosenPlace i).q ^ card n - 1) *
          (1 - ((X.chosenPlace i).q ^ card n : ℂ)⁻¹)⁻¹) *
        ∏ i, (((X.twistPlace i).q : ℂ) - 1) / (X.twistPlace i).q *
          (∑ j ∈ range (card n), ((X.twistPlace i).q : ℂ) ^ j) *
          (1 - ((X.twistPlace i).q ^ card n : ℂ)⁻¹)⁻¹ := by
        simp only [blockMeanSquare, X.relIndex_descentResidueLevel, prod_sum_type, prod_mul_distrib,
          Sum.elim_inl, Sum.elim_inr]
        ring
    _ = _ := by simp [h_chosen, h_twist, prod_pow]

/-- For lift data `X` let `v` be the Fock vector (`polyVector`) of the polynomial `fockPoly η` of
the highest weight vector `η` of the weight `X.descentPair.columnCount`, which has one row of length
`X.rowLength τ` at each infinite place `τ`; the basis is ordered by `paramV`, the doubled
Harish-Chandra parameter of this weight. Both hermitian spaces, `W` of rank `1` and that of rank
`card n`, are definite, so the signs `realSigns E (homSigns 1 1)` of the coordinates of the Fock
space are all `1`, and the real points `GInf E X.descentPair.signs` of `U(1)` are one circle for
each infinite place. Let `ω` be the real Weil representation `realPairWeil γ γ'` of `U(1) × U(n)`,
in which `(x, y)` acts by the Fock operator times `∏ τ, det (y τ) ^ γ τ * det (x τ) ^ (-γ' τ)`. Here
`γ = X.descentPair.detExp` is the power of the determinant in the weight of the forms on `U(n)`, and
`γ' τ = -X.rowLength τ`, so that `ω(x, 1)` fixes `v`. Then the integral over the real points `x` of
`U(1)` of `⟨v, ω(x, 1) v⟩` times the Petersson product `⟨1, 1⟩` on `W` is the hook number times the
volume of the adelic quotient `[U(1)]`, the total mass of `quotMeasure` of `stdSpace E Unit`. -/
lemma LValueData.integral_fockInner_realPairWeil [WeilData E] :
    ∫ x : GInf E X.descentPair.signs,
        fockInner (polyVector (realSigns E (homSigns 1 1))
            (X.descentPair.fockPoly (highestVector X.descentPair.columnCount X.descentPair.paramV)))
          (realPairWeil X.descentPair.detExp
            (fun τ : NumberField.InfinitePlace E ↦ -(X.rowLength τ : ℤ)) (x, 1)
            (polyVector (realSigns E (homSigns 1 1))
              (X.descentPair.fockPoly (highestVector X.descentPair.columnCount
                X.descentPair.paramV)))) *
          X.descentPair.W.petersson 1 1 =
      hookNumber X.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) *
        ((stdSpace E Unit).quotMeasure.real .univ : ℂ) := by
  -- The real points of `U(1)` fix `v`, so `⟨v, ω(x, 1) v⟩` is the squared norm of `v`.
  set v := polyVector (realSigns E (homSigns (1 : Unit → ℤˣ) (1 : n → ℤˣ)))
    (X.descentPair.fockPoly (highestVector X.descentPair.columnCount X.descentPair.paramV))
  have h_norm (x : GInf E X.descentPair.signs) :
      fockInner v (realPairWeil X.descentPair.detExp (fun τ ↦ -(X.rowLength τ : ℤ)) (x, 1) v) =
        hookNumber X.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) := by
    simp +instances [← X.fockPairing_fockPoly_highestVector, v, fockInner_polyVector,
      fockPoly_eq_schurCoeffPoly, realPairWeil_schurCoeffPoly X.isLiftWeight]
  simp [h_norm, petersson]

/-! ### The inner product formula, the Euler product and the norm -/

/-- The inner product formula for the constant function `1` on `U(1)`. Let `X` be lift data of rank
`N = card n > 2`. The squared norm of the lift of `1` is a product of six factors:
* the volumes of `[U(1)]` and `[U(n)]` divided by the index of `X.chosenLevel`;
* the dimension of the weight, the cardinality of the index set `WeylIndex` of a basis;
* its hook number, the squared Fock norm of its highest vector;
* the index of the level `levelOf descentResidueLevel` of `U(n)` in the integral points;
* `X.blockMeanSquare`, the product of `q ^ (-N)` over the chosen places and `(q - 1) / q` over the
  twist places, with `q` the norm of the place;
* the sum `vacuumSum` of the coefficients `(b(det g) * finMultiplier g ^ N)⁻¹` of the vacuum, with
  `b = charV = X.u1Char * upsilonU1 ^ (N / 2)` and `finMultiplier` the multiplier of the Weil
  representation. Here `g` runs over representatives of the finite points of `U(1)` modulo those
  integral at every place other than the places of `X` and their conjugates. -/
theorem LValueData.inner_thetaLift_constForm_self [WeilData E] (h_rank : 2 < Fintype.card n) :
    inner ℂ (X.descentPair.thetaLift X.fitsParams_descentPair X.constForm)
        (X.descentPair.thetaLift X.fitsParams_descentPair X.constForm) =
      (stdSpace E Unit).quotMeasure.real .univ * (stdSpace E n).quotMeasure.real .univ /
          stdLevelIndex X.chosenLevel *
        card (WeylIndex n X.descentPair.columnCount) *
        hookNumber X.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) *
        (levelOf X.descentPair.placeAt (descentResidueLevel X.descentPair.toLevelPlaces
          X.descentPair.incl)).relIndex
          (stdLevel E n) *
        X.blockMeanSquare * vacuumSum Unit (Fintype.card n) X.descentPair.charV
          X.places.conjClosureᶜ := by
  let O : DescentPair E Unit n := X.descentPair
  let σ : ℂ := vacuumSum Unit (card n) O.charV X.places.conjClosureᶜ
  let v : PairFock E O.signs (1 : n → ℤˣ) :=
    polyVector (realSigns E (homSigns 1 1)) (O.fockPoly (highestVector O.columnCount O.paramV))
  let θ₁ : G E (1 : n → ℤˣ) → ℂ :=
    lift O.pairThetaKernel (O.fockDatum (highestVector O.columnCount O.paramV)) fun _ ↦ 1
  have h_lift : ofAlgForm O.paramV 1 (O.thetaLift X.fitsParams_descentPair X.constForm).val =
    θ₁ := by
    rw [O.ofAlgForm_thetaLift, X.fitsParams_descentPair.isArrow_fockDatum.coe_formLift]
    rfl
  have h_one : (fun _ : G E O.signs ↦ (1 : ℂ)) ∈ (stdSpace E Unit).rapidFunctions :=
    ((stdSpace E Unit).isAutomorphic_const 1).mem_rapidFunctions fun _ _ ↦ rfl

  have h_rallis : (stdSpace E n).petersson θ₁ θ₁ =
      (stdSpace E n).quotMeasure.real .univ * (X.blockMeanSquare / stdLevelIndex X.chosenLevel) *
        ∫ x : GInf E O.signs,
          fockInner v (realPairWeil O.detExp (fun τ ↦ -(X.rowLength τ : ℤ)) (x, 1) v) *
            O.W.petersson (fun _ ↦ 1) fun g : G E O.signs ↦
              rallisSeries (card n) O.charV X.places.conjClosureᶜ (fun _ ↦ 1) (g * (x, 1)) :=
    (X.isSharp_blockDatum.petersson_lift_eq_integral (by simpa) O.charW O.detExp v h_one h_one
      fun _ _ _ ↦ rfl).right
  -- Translations fix `1`, so its series is the constant `σ`; the real points fix `v`.
  have h_series (x : GInf E O.signs) : O.W.petersson (fun _ ↦ 1) (fun g : G E O.signs ↦
      rallisSeries (card n) O.charV X.places.conjClosureᶜ (fun _ ↦ 1) (g * (x, 1))) =
        O.W.petersson 1 1 * σ := by
    simp [rallisSeries_const, petersson, σ]
  have h_real : ∫ x : GInf E O.signs,
        fockInner v (realPairWeil O.detExp (fun τ ↦ -(X.rowLength τ : ℤ)) (x, 1) v) *
          O.W.petersson 1 1 =
      hookNumber O.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) *
        ((stdSpace E Unit).quotMeasure.real .univ : ℂ) :=
    X.integral_fockInner_realPairWeil
  simp only [h_series, ← mul_assoc, integral_mul_const, h_real] at h_rallis
  rw [LevelPlaces.LevelForm.inner_eq_petersson (stdSpace E n) O.isHCParam_paramV, h_lift, h_rallis]
  ring

/-- The Euler product `eulerProd placeSign` over the finite places of `E`, with the signs
`placeSign`, does not vanish at `k` for natural `k > 1`. If `E` is unramified over its maximal real
subfield `F` at the finite places, this product at `k` is `ζ_F(2 k)`. -/
lemma eulerProd_placeSign_ne_zero {k : ℕ} (hk : 1 < k) :
    eulerProd (K := E) placeSign k ≠ 0 := by
  simp [eulerProd_eq_exp_neg_tsum_log_of_norm_le_one norm_placeSign_le (Nat.one_lt_cast.2 hk)]

omit [DecidableEq n] in
/-- For lift data `X` let the rank be `card n = 2 * k` with `1 < k`. The function `placeSign` gives
`1` at a place fixed by complex conjugation and the two signs to the two places of a split pair, so
its Euler product `eulerProd placeSign k`, of the factors `(1 - placeSign w * q_w ^ (-k))⁻¹` over
the places `w` of `E`, is `ζ_F(2 k)` for the maximal real subfield `F` when `E` is unramified over
`F` at the finite places, which this lemma does not assume. Setting the signs to zero on
`X.places.conjClosure`, the places of `X` and their conjugates, omits these factors, and so
multiplies the product by `1 - q ^ (-card n)` for each place of `X` of norm `q`. -/
lemma LValueData.eulerProd_indicator_placeSign {k : ℕ} (h_rank : 2 * k = card n) (hk : 1 < k) :
    eulerProd (X.places.conjClosureᶜ.indicator placeSign) k =
      eulerProd (K := E) placeSign k *
        ∏ i : X.ChosenIndex ⊕ X.TwistIndex, (1 - (((X.placeAt i).q : ℂ) ^ Fintype.card n)⁻¹) := by
  -- `S` is the finite set of the places of `X` and their conjugates. These places are split, so
  -- each pair contributes `1 - q ^ (-2 k)`.
  let S : Finset (FinPlace E) := univ.map ⟨star ∘ X.placeAt ⊕ᵥ X.placeAt,
    (star_injective.comp X.apart.injective).sumElim X.apart.injective X.apart.star_ne⟩
  have hS_eq : (S : Set (FinPlace E)) = X.places.conjClosure := by
    ext w
    have h_mem : w ∈ S ↔ (∃ i, star (X.placeAt i) = w) ∨ ∃ i, X.placeAt i = w := by
      simp only [S, mem_map, mem_univ, true_and, Sum.exists, Function.Embedding.coeFn_mk,
        Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    grind [star_star]
  have h_erase : eulerProd ((S : Set (FinPlace E))ᶜ.indicator placeSign) k =
      eulerProd (K := E) placeSign k *
        ∏ w ∈ S, (1 - placeSign w * (w.q : ℂ) ^ (-((k : ℝ) : ℂ))) := by
    obtain ⟨-, -, h_eq⟩ := eulerProd_erase norm_placeSign_le S
    exact h_eq k (mod_cast hk)
  rw [← hS_eq, h_erase, prod_map, prod_sum_type, ← prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  simp [cpow_neg, placeSign_factor_mul (X.apart.star_ne i i), ← pow_mul', h_rank]

/-- The squared norm of the lift `X.trivialLift`. Here `X` consists of chosen and twist places, row
lengths, and a character `μ = X.u1Char` of `U(1)(𝔸)` of weight `-(X.rowLength τ + k)` at each
infinite place `τ`, whose tame part is trivial off these places; `X.trivialLift` is the theta lift
to the definite `U(n)` of the constant `1` on `U(1)` for these data, times the index of
`X.chosenLevel`.

Let the rank be `2 * k` with `1 < k`. Let `C` be the product of the volumes of `[U(n)]` and
`[U(1)]`, divided by `ζ_F(2 k)`, the Euler product at `k` of the signs `placeSign` (`F` is the
maximal real subfield of `E`). Then `C ≠ 0`, and the squared norm is a product of six factors: `C`,
the product of the numbers `q - 1` of the places `X.chosenPlace`, the hook number of the weight
`X.descentPair.columnCount`, its dimension, the value `L(k)` and `N(Q) ^ (card n - 1)`. Here
`L = X.u1Char⁻¹.L X.places` is the `L`-function of the character `x ↦ μ(x / x̄)⁻¹` of `E`, without
the factors at the places of `X` and their conjugates, and `N(Q)` is the product of the norms of the
places `X.twistPlace`. -/
lemma LValueData.inner_trivialLift_self_eq_L [WeilData E]
    {k : ℕ} (h_rank : 2 * k = card n) (hk : 1 < k) :
    let C : ℂ := (stdSpace E n).quotMeasure.real ⊤ * (stdSpace E Unit).quotMeasure.real ⊤ /
      eulerProd (K := E) placeSign (card n / 2 : ℕ)
    C ≠ 0 ∧
    inner ℂ X.trivialLift X.trivialLift =
      C * (∏ i : X.ChosenIndex, ((X.chosenPlace i).q - 1) : ℕ) *
        hookNumber X.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) *
        card (WeylIndex n X.descentPair.columnCount) * X.u1Char⁻¹.L X.places k *
        (∏ i : X.TwistIndex, (X.twistPlace i).q : ℕ) ^ (card n - 1) := by
  -- The inner product formula gives the squared norm of `Θ_W 1` by the sum of the coefficients of
  -- the vacuum. This sum is the Euler product `L(k) / ζ_F(2 k)` without the places of `X`. The
  -- omitted factors of `ζ_F(2 k)` combine with the index and the mean square at the level.
  obtain rfl : k = card n / 2 := by lia
  have h_index : (∏ i, ((X.chosenPlace i).q - 1) : ℕ) = (stdLevelIndex X.chosenLevel : ℂ) := by
    simp [X.stdLevelIndex_chosenLevel]
  have h_euler : vacuumSum Unit (card n) X.descentPair.charV X.places.conjClosureᶜ =
      X.u1Char⁻¹.L X.places (card n / 2 : ℕ) / eulerProd (K := E) placeSign (card n / 2 : ℕ) *
        ∏ i, (1 - (((X.placeAt i).q : ℂ) ^ card n)⁻¹)⁻¹ := by
    rw [show X.descentPair.charV = X.u1Char * WeilData.upsilonU1 ^ (card n / 2) from rfl,
      vacuumSum_eq_L_div_eulerProd X.hasWeight X.unramified h_rank.symm hk,
      X.eulerProd_indicator_placeSign h_rank hk, prod_inv_distrib, ← div_div, div_eq_mul_inv]
  refine ⟨by simp [measureReal_univ_ne_zero, eulerProd_placeSign_ne_zero hk], ?_⟩
  -- The mean square, the index and the omitted factors are collected into `N(Q) ^ (2 k - 1)`.
  rw [X.trivialLift_eq_smul_thetaLift, inner_smul_left, inner_smul_right, map_natCast,
    X.inner_thetaLift_constForm_self (by lia), h_euler, h_index,
    ← X.blockMeanSquare_mul_relIndex_mul_prod_eq_pow, Set.top_eq_univ, Set.top_eq_univ]
  field_simp

end New

end

end GrhPort1

-- New.Reduction.Lattices.Heights
section GrhPort2

/-!
# The height of a family over all places: products, monotonicity and the product formula

A height for families of complex numbers indexed by the pairs `ι` of a prime `l` and an isomorphism
`ℂ ≃+* ℚ̄_l` (`New.PrimePadicIso`).

* `New.HeightLe c y`: for some multiplier `H ≠ 0` and some `h l ≥ 0`, the conjugates of `H` are
  bounded by `exp α`, the numbers `H * y ι` are bounded `l`-adically by `l ^ h l`, and
  `α + ∑ h l * log l ≤ c` over every finite set of primes.
* `New.HeightLe.of_mul_le`, `New.HeightLe.of_le`, `New.HeightLe.mono`, `New.HeightLe.mul`,
  `New.HeightLe.prod`, `New.HeightLe.pow`: the calculus of heights.
* `New.HeightLe.nonneg_of_one`: the constant family `1` has height at least `0`, by the product
  formula (`New.log_product_formula`) for the norm of `H`. `New.HeightLe.neg_le_of_norm_map_le` is
  the form for a number `z ≠ 0`.

## Relation to the literature

The multiplier H, and so the bound at infinity, does not depend on ι, while y ι may; so each prime
may use its own twist. Related work: Gaudron, Pentes des fibrés vectoriels adéliques sur un corps
global, 2006; Bombieri–Gubler, Heights in Diophantine Geometry, ch. 1, 2006.
-/

open Algebra Module Real Finset Filter IntermediateField AdjoinSimple Padic PadicAlgCl

namespace New

/-- A prime `l` together with an isomorphism of `ℂ` with the algebraic closure `ℚ̄_l` of `ℚ_l`. -/
structure PrimePadicIso : Type where
  /-- The prime `l`. -/
  prime : Nat.Primes
  /-- The isomorphism `ℂ ≃+* ℚ̄_l`. -/
  iso : ℂ ≃+* PadicAlgCl prime

variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

/-- The family `y`, with one complex number for each pair `ι` of a prime `l` and an isomorphism
`ℂ ≃+* ℚ̄_l`, has height at most `c`: there are a multiplier `H ≠ 0` and real numbers `h_∞ = α` and
`h_l = h l ≥ 0` with the three properties below. -/
def HeightLe (c : ℝ) (y : PrimePadicIso → ℂ) : Prop :=
  ∃ (H : ℂ) (α : ℝ) (h : ℕ → ℝ), H ≠ 0 ∧ (∀ l : ℕ, 0 ≤ h l) ∧
    -- `log |σ H| ≤ h_∞` for all `σ`
    (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α) ∧
    -- `v_ι(H y_ι) ≥ -h_l` for all `ι`, with `l = ι.prime`
    (∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ ((ι.prime : ℕ) : ℝ) ^ h ι.prime) ∧
    -- `h_∞ + ∑ h_l log l ≤ c`, for the sum over every finite set of primes
    ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, h l * log l ≤ c

/-- The product formula for `ℚ`, in logarithms: `log |q| + ∑ log |q|_p = 0` (`log q` is `log |q|`
and `log 0 = 0`), the sum taken over the primes below any bound `M` that exceeds the absolute value
of the numerator of `q` and the denominator of `q`. -/
lemma log_product_formula {M : ℕ} {q : ℚ} (h_num_lt : q.num.natAbs < M) (h_den_lt : q.den < M) :
    log q + ∑ p ∈ range M with p.Prime, log (padicNorm p q) = 0 := by
  -- Factor the numerator and the denominator into primes and take logarithms; the term of `p`
  -- in `log |q|` is `v_p(q) * log p`, which cancels `log |q|_p = -v_p(q) * log p`.
  obtain rfl | hq := eq_or_ne q 0
  · simp
  have log_nat {n : ℕ} (hn : n ≠ 0) (hnM : n < M) :
      log n = ∑ p ∈ range M with p.Prime, padicValNat p n * log p := by
    conv_lhs => rw [← Nat.prod_pow_prime_padicValNat n hn M hnM]
    simp +contextual [log_prod, Nat.Prime.ne_zero, Nat.padicValNat_def]
  have log_q : log q = log q.num.natAbs - log q.den := by simp [q.cast_def, log_div, hq]
  have log_norm (p : ℕ) :
      log (padicNorm p q) = (padicValNat p q.den - padicValNat p q.num.natAbs) * log p := by
    simp [padicNorm.eq_zpow_of_ne_zero hq, padicValRat, padicValInt, Nat.padicValNat_def]
  rw [log_q, log_nat (by simpa using hq) h_num_lt, log_nat q.den_nz h_den_lt]
  simp [log_norm, sub_mul]

namespace HeightLe

/-! ### The calculus of heights -/

/-- Let `y`, `y'` be families of complex numbers indexed by the pairs `ι` of a prime `l` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`. If `y` has height at most `c ≤ c'`, and `y' ι` is `l`-adically no
larger than `y ι` under each `ι.iso`, then `y'` has height at most `c'`. -/
lemma mono (hy : HeightLe c y) (hc : c ≤ c')
    (h_le : ∀ ι : PrimePadicIso, ‖ι.iso (y' ι)‖ ≤ ‖ι.iso (y ι)‖) : HeightLe c' y' := by
  obtain ⟨H, α, e, hH, he_nonneg, hα, he, h_sum⟩ := hy
  refine ⟨H, α, e, hH, he_nonneg, hα, fun ι ↦ ?_, fun T hT ↦ (h_sum T hT).trans hc⟩
  calc ‖ι.iso (H * y' ι)‖ ≤ ‖ι.iso (H * y ι)‖ := by
        simpa only [map_mul, norm_mul] using mul_le_mul_of_nonneg_left (h_le ι) (norm_nonneg _)
    _ ≤ ((ι.prime : ℕ) : ℝ) ^ e ι.prime := he ι

/-- Let `y` be a family of complex numbers indexed by the pairs `ι` of a prime `l` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`, of height at most `c ≤ c'`. Multiplying `y ι` by a rational power
`N ι ^ e ι` of a natural number `N ι` prime to `l` gives a family of height at most `c'`. -/
lemma rpow_mul (hy : HeightLe c y) (hc : c ≤ c') {N : PrimePadicIso → ℕ}
    (hN : ∀ ι : PrimePadicIso, Nat.Coprime ι.prime (N ι)) (e : PrimePadicIso → ℚ) :
    HeightLe c' fun ι : PrimePadicIso ↦ ((N ι : ℝ) ^ (e ι : ℝ) : ℝ) * y ι := by
  -- The positive integral power `(N ι ^ e ι) ^ (e ι).den` is an integral power of `N ι`, which is
  -- a unit at the prime of `ι`; so `N ι ^ e ι` has norm `1` under `ι.iso`.
  refine hy.mono hc fun ι ↦ ?_
  have h_exp : (e ι : ℝ) * (e ι).den = (e ι).num := mod_cast (e ι).mul_den_eq_num
  have h_pow : (((N ι : ℝ) ^ (e ι : ℝ) : ℝ) : ℂ) ^ (e ι).den = (N ι : ℂ) ^ (e ι).num := by
    simp [← Complex.ofReal_pow, ← rpow_mul_natCast, h_exp]
  have h_unit : ‖ι.iso ((N ι : ℝ) ^ (e ι : ℝ) : ℝ)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (e ι).den_nz, ← norm_pow, ← map_pow, h_pow]
    simp [(hN ι).norm_natCast_eq_one]
  rw [map_mul, norm_mul, h_unit, one_mul]

/-- Let `y` be a family of complex numbers indexed by the pairs `ι` of a prime `l` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`. Suppose `H ≠ 0` has `|σ H| ≤ exp α` for all automorphisms `σ` of
`ℂ`, `H * y ι` has `l`-adic norm at most `exp (e l)` under each `ι.iso`, and `α + ∑ e l ≤ c` for the
sum over every finite set of primes. Then `y` has height at most `c`. The `e l` may have any
sign. -/
lemma of_mul_le {H : ℂ} {α : ℝ} {e : ℕ → ℝ} (hH : H ≠ 0) (hα : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α)
    (he : ∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ exp (e ι.prime))
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, e l ≤ c) : HeightLe c y := by
  -- Take `h_l = (e l)₊ / log l`. The sum of `(e l)₊` over `T` is that of `e l` over a part of `T`.
  have h_cancel {l : ℕ} (hl : l.Prime) : (e l)⁺ / log l * log l = (e l)⁺ := by simp [hl.log_pos.ne']
  refine ⟨H, α, fun l ↦ (e l)⁺ / log l, hH, fun l ↦ by positivity, hα, fun ι ↦ ?_, fun T hT ↦ ?_⟩
  · rw [rpow_def_of_pos (mod_cast ι.prime.prop.pos), mul_comm (log _), h_cancel ι.prime.prop]
    exact (he ι).trans (exp_le_exp.2 (le_posPart _))
  · calc α + ∑ l ∈ T, (e l)⁺ / log l * log l = α + ∑ l ∈ T with 0 ≤ e l, e l := by
          rw [sum_filter, sum_congr rfl fun l hl ↦ h_cancel (hT l hl)]
          simp only [posPart_def, max_def'] -- `(e l)⁺` is `e l` if `0 ≤ e l`, and else `0`
      _ ≤ c := h_sum _ fun l hl ↦ hT l (mem_filter.1 hl).1

/-- If reals `e l` have sum at most `c` over every finite set of primes, and `y ι` has `l`-adic norm
at most `exp (e l)` under `ι.iso` for every pair `ι` of a prime `l = ι.prime` and an isomorphism
`ι.iso : ℂ ≃+* ℚ̄_l`, then the family `y` has height at most `c`: some `H ≠ 0`, `α` and `h l ≥ 0`
satisfy `|σ H| ≤ exp α` for all automorphisms `σ` of `ℂ`, `‖ι.iso (H * y ι)‖ ≤ l ^ h l` for all `ι`,
and `α + ∑ h l * log l ≤ c` over finite sets of primes. -/
lemma of_le {e : ℕ → ℝ} (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, e l ≤ c)
    (h_norm : ∀ ι : PrimePadicIso, ‖ι.iso (y ι)‖ ≤ exp (e ι.prime)) : HeightLe c y :=
  of_mul_le (α := 0) one_ne_zero (by simp) (by simpa using h_norm) (by simpa using h_sum)

/-- If `H ≠ 0` and `|σ H| ≤ exp c` for all automorphisms `σ` of `ℂ`, then the constant family `H⁻¹`,
indexed by the pairs `ι` of a prime `l` and an isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`, has height at most
`c`: some `H' ≠ 0`, `α` and `h l ≥ 0` satisfy `|σ H'| ≤ exp α` for all `σ`,
`‖ι.iso (H' * H⁻¹)‖ ≤ l ^ h l` for all `ι`, and `α + ∑ h l * log l ≤ c` over finite sets of
primes. -/
lemma inv_const {H : ℂ} (hH : H ≠ 0) (h_conj : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp c) :
    HeightLe c fun _ : PrimePadicIso ↦ H⁻¹ :=
  of_mul_le (e := 0) hH h_conj (by simp [hH]) (by simp)

/-- Let `y`, `y'` be families of complex numbers indexed by the pairs `ι` of a prime `l` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`, of height at most `c` and `c'`; then the pointwise product
`y * y'` has height at most `c + c'`. -/
lemma mul (hy : HeightLe c y) (hy' : HeightLe c' y') : HeightLe (c + c') (y * y') := by
  obtain ⟨H, α, e, hH, he_nonneg, hα, he, h_sum⟩ := hy
  obtain ⟨H', α', e', hH', he_nonneg', hα', he', h_sum'⟩ := hy'
  -- Multiply the two multipliers and add the exponents at every place.
  refine ⟨H * H', α + α', e + e', mul_ne_zero hH hH',
    fun l ↦ add_nonneg (he_nonneg l) (he_nonneg' l), fun σ ↦ ?_, fun ι ↦ ?_, fun T hT ↦ ?_⟩
  · simpa [exp_add] using mul_le_mul (hα σ) (hα' σ) (norm_nonneg _) (exp_nonneg _)
  · calc ‖ι.iso (H * H' * (y * y') ι)‖ = ‖ι.iso (H * y ι)‖ * ‖ι.iso (H' * y' ι)‖ := by
          rw [Pi.mul_apply, mul_mul_mul_comm, map_mul, norm_mul]
      _ ≤ ((ι.prime : ℕ) : ℝ) ^ e ι.prime * ((ι.prime : ℕ) : ℝ) ^ e' ι.prime :=
        mul_le_mul (he ι) (he' ι) (norm_nonneg _) (by positivity)
      _ = ((ι.prime : ℕ) : ℝ) ^ (e + e') ι.prime := (rpow_add (mod_cast ι.prime.prop.pos) _ _).symm
  · simp only [Pi.add_apply, add_mul, sum_add_distrib]
    linarith [h_sum T hT, h_sum' T hT]

/-- Heights add in finite products: if each `y i`, a family indexed by the pairs `ι` of a prime `l`
and an isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`, has height at most `c i`, then the pointwise product of the
`y i` has height at most the sum of the `c i`. -/
lemma prod {κ : Type*} {s : Finset κ} {c : κ → ℝ} {y : κ → PrimePadicIso → ℂ}
    (hy : ∀ i ∈ s, HeightLe (c i) (y i)) : HeightLe (∑ i ∈ s, c i) (∏ i ∈ s, y i) := by
  induction s using cons_induction with
  | empty => exact of_le (e := 0) (by simp) (by simp)
  | cons i s hi ih =>
    simpa using (hy i (mem_cons_self i s)).mul (ih fun j hj ↦ hy j (mem_cons_of_mem hj))

/-- Let `y` be a family of complex numbers indexed by the pairs `ι` of a prime `l` and an
isomorphism `ι.iso : ℂ ≃+* ℚ̄_l`, of height at most `c`; then its pointwise power `y ^ n` has height
at most `n * c`. -/
lemma pow (hy : HeightLe c y) (n : ℕ) : HeightLe (n * c) (y ^ n) := by
  simpa using prod (s := range n) fun _ _ ↦ hy

/-- Let `H` be an algebraic number of degree `n` and `F` an algebraically closed normed field of
characteristic zero with the cardinality of `ℂ`. If `‖ι H‖ ≤ exp b` for all isomorphisms
`ι : ℂ ≃+* F`, then the norm of `H` from `ℚ(H)` to `ℚ` has size at most `exp (n * b)` in `F`. -/
lemma norm_algebraMap_norm_gen_le {F : Type} [NormedField F] [CharZero F] [IsAlgClosed F]
    (hF : Cardinal.mk ℂ = Cardinal.mk F) {H : ℂ} (h_alg : IsAlgebraic ℚ H) {b : ℝ}
    (hb : ∀ ι : ℂ ≃+* F, ‖ι H‖ ≤ exp b) :
    ‖algebraMap ℚ F (Algebra.norm ℚ (AdjoinSimple.gen ℚ H))‖ ≤ exp (finrank ℚ ℚ⟮H⟯ * b) := by
  have : NumberField ℚ⟮H⟯ := { to_finiteDimensional := adjoin.finiteDimensional h_alg.isIntegral }
  -- Each conjugate of `H` in `F` is `ι H` for some isomorphism `ι`.
  have conj_le (σ : ℚ⟮H⟯ →ₐ[ℚ] F) : ‖σ (gen ℚ H)‖ ≤ exp b := by
    obtain ⟨ι, hι⟩ : ∃ ι : ℂ ≃+* F, ∀ a : ℚ⟮H⟯, ι a = σ a :=
      exists_ringEquiv_extend hF ℚ⟮H⟯.val.toRingHom σ Subtype.val_injective σ.injective
    simpa [← hι] using hb ι
  calc _ = ∏ σ : ℚ⟮H⟯ →ₐ[ℚ] F, ‖σ (gen ℚ H)‖ := by rw [norm_eq_prod_embeddings, norm_prod]
    _ ≤ ∏ _σ : ℚ⟮H⟯ →ₐ[ℚ] F, exp b := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun σ _ ↦ conj_le σ
    _ = exp (finrank ℚ ℚ⟮H⟯ * b) := by simp [exp_nat_mul]

/-- If the constant family `1` has height at most `c`, then `0 ≤ c`. This is a form of the product
formula. -/
lemma nonneg_of_one (h_one : HeightLe c 1) : 0 ≤ c := by
  -- Let `q` be the norm of `H` from `ℚ(H)` to `ℚ` and `n` the degree. At every place `q` is a
  -- product of `n` conjugates of `H`, so `log |q| ≤ n α` and `log |q|_l ≤ n (e l) log l`.
  -- The product formula for `q` then gives `0 ≤ n * c`.
  obtain ⟨H, α, e, hH, -, hα, he, h_sum⟩ := h_one
  have h_padic (l : ℕ) [hl : Fact l.Prime] (ι : ℂ ≃+* PadicAlgCl l) :
      ‖ι H‖ ≤ exp (e l * log l) := by
    simpa [rpow_def_of_pos, hl.out.pos, mul_comm] using he ⟨⟨l, hl.out⟩, ι⟩
  -- `H` is algebraic, because its `2`-adic size is bounded uniformly in `ι`.
  have h_alg : IsAlgebraic ℚ H := isAlgebraic_of_norm_complexToCp_le (by simpa using h_padic 2)
  have : FiniteDimensional ℚ ℚ⟮H⟯ := adjoin.finiteDimensional h_alg.isIntegral
  let q : ℚ := Algebra.norm ℚ (gen ℚ H)
  let n : ℕ := finrank ℚ ℚ⟮H⟯
  have hq : q ≠ 0 := norm_ne_zero_iff.2 (by simpa [Subtype.ext_iff] using hH)
  have h_inf : log q ≤ n * α := by
    rw [← log_abs, log_le_iff_le_exp (by simpa using hq)]
    simpa using norm_algebraMap_norm_gen_le rfl h_alg hα
  have h_fin (l : ℕ) (hl : l.Prime) : log (padicNorm l q) ≤ n * (e l * log l) := by
    have : Fact l.Prime := ⟨hl⟩
    rw [← Padic.eq_padicNorm, log_le_iff_le_exp (norm_pos_iff.2 (Rat.cast_ne_zero.2 hq)),
      ← PadicAlgCl.norm_extends]
    exact norm_algebraMap_norm_gen_le mk_complex_eq_mk_padicAlgCl h_alg (h_padic l)
  -- Sum over the primes below a number `N` that exceeds the numerator and the denominator.
  let N : ℕ := q.num.natAbs + q.den + 1
  refine nonneg_of_mul_nonneg_right ?_ (Nat.cast_pos.2 (finrank_pos : 0 < n))
  calc 0 = log q + ∑ l ∈ range N with l.Prime, log (padicNorm l q) :=
      (log_product_formula (by omega) (by omega)).symm
    _ ≤ n * α + ∑ l ∈ range N with l.Prime, n * (e l * log l) :=
      add_le_add h_inf (sum_le_sum fun l hl ↦ h_fin l (mem_filter.1 hl).2)
    _ = n * (α + ∑ l ∈ range N with l.Prime, e l * log l) := by rw [mul_add, mul_sum]
    _ ≤ n * c := mul_le_mul_of_nonneg_left (h_sum _ fun l hl ↦ (mem_filter.1 hl).2) n.cast_nonneg

/-- A consequence of the product formula: if `z ≠ 0`, the constant family `z` has height at most
`c`, and `|σ z| ≤ exp c'` for all automorphisms `σ` of `ℂ`, then `-c ≤ c'`. -/
lemma neg_le_of_norm_map_le {z : ℂ} (h_height : HeightLe c fun _ : PrimePadicIso ↦ z) (hz : z ≠ 0)
    (h_conj : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ exp c') : -c ≤ c' := by
  -- The product of the constant families `z⁻¹` and `z` is the constant family `1`.
  have h_one : HeightLe (c' + c) 1 := by
    simpa [Pi.mul_def, Pi.one_def, hz] using (inv_const hz h_conj).mul h_height
  linarith [h_one.nonneg_of_one]

end HeightLe

end New

end GrhPort2

-- New.Determinant.Twist.FitTwists
section GrhPort3

/-!
# The ratio of twisted to untwisted Hecke L-values, main pairs and regular families of twists

Consider a pair `(ν, z)`, a tame character `ϑ` with set of places `Q` and a sign `s = ±1` (by
default `1`). For these, `New.Data.CriticalPair.ratio` is the quotient
`|L(z, (ν ϑ^s)⁻¹)| / |L(z, ν⁻¹)|`, as a complex number. The remaining definitions record what the
congruence arguments need to know about a family of twists `θ ι`. The family has one twist for each
prime `ℓ` and isomorphism `ι : ℂ ≃ ℚ̄_ℓ` (`New.PrimePadicIso`).

## Main definitions

* `New.Data.goodLift`: the lift `New.Data.singleLift` restricted to good forms, whose range is the
  space of lifts.
* `New.Data.CriticalPair.IsRamified`, `New.Data.CriticalPair.IsMainPair`: ramified pairs and main
  pairs.
* `New.Data.denominatorBudget`: the bound for the sums over primes of the logarithmic denominator
  bounds.
* `New.Data.IsNegligible`: numbers `e ℓ ≥ 0` with `∑ e ℓ log ℓ ≤ x ^ C` over every finite set of
  primes.
* `New.Data.HasSmallRatios`: families of twists `θ ι` with modulus prime to `ℓ` whose powers have
  ratios of L-values of small height.
* `New.Data.IsRegularFamily`: regular families, that is, families with small ratios for whose powers
  the projections to the lifts have small denominators.

Notions from other files:
* `New.AutChar.L`: The partial Hecke L-function of the character x ↦ ν(x/x̄) of E.
* `New.Data.CriticalPair`: An integer 1 ≤ z ≤ `D.t` and a character ν of U(1)(𝔸) of weight −c, with
  z ≤ c(v) ≤ 4 `D.b` at every infinite place v and tame part ψ supported on the chosen places.
* `New.Data.Twist`, `New.Data.MFoldTwist`: A tame character whose tame part ψ_w (for an m-fold
  twist: each ψ_wⁿ, 1 ≤ n ≤ m) is non-trivial at every place w of its finite set Q.
* `New.HeightLe`: A bound for the height of a family of complex numbers indexed by the ι.

## Relation to the literature

See `New.Congruences.FitTwistsExist` for related work.
-/

namespace New.Data

/-!
## The ratio of twisted to untwisted Hecke L-values of a pair

`New.AutChar.L S` omits the Euler factors at `S` and its conjugate. The inverse in the denominator
does not change the L-value (`New.Data.CriticalPair.L_inv`).
-/

section LValueRatio

variable {P : Parameters} {D : Data P}

/-- The trivial twist has the trivial character of `U(1)(𝔸)`. -/
lemma Twist.toAutChar_one : (1 : D.Twist).toAutChar = 1 :=
  rfl

/-- The modulus `Q` of the trivial twist, its finite set of finite places, is empty. -/
lemma Twist.Q_one : (1 : D.Twist).Q = ∅ :=
  rfl

/-- The twist underlying the trivial `m`-fold twist is the trivial twist. -/
lemma MFoldTwist.toTwist_one : (1 : D.MFoldTwist).toTwist = 1 :=
  rfl

/-- Let `D` be admissible data, with CM field `E = D.E` and number of lifts `m = D.m`. The trivial
twist has the trivial character, underlies the trivial `m`-fold twist, and has empty modulus. -/
lemma toAutChar_one_and_toTwist_one_and_Q_one :
    ((1 : D.Twist).toAutChar = 1 ∧ (1 : D.MFoldTwist).toTwist = 1) ∧
      (1 : D.Twist).Q = ∅ :=
  ⟨⟨Twist.toAutChar_one, MFoldTwist.toTwist_one⟩, Twist.Q_one⟩

/-- For a pair `p = (ν, z)`, a tame character `ϑ` and a sign `s` (by default `1`), the ratio
`|L(z, (ν ϑ^s)⁻¹)| / |L(z, ν⁻¹)|`, as a complex number. Both L-functions omit the Euler factors at
the chosen places and their conjugates. The numerator also omits those at the places `Q` of `ϑ` and
their conjugates. -/
noncomputable def CriticalPair.ratio (p : D.CriticalPair) (ϑ : D.TameChar) (s : ℤˣ := 1) : ℂ :=
  (‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z‖ /
    ‖p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} p.z‖ : ℂ)

end LValueRatio

/-!
## Lifts, ramified pairs, main pairs and regular families

Valuations at `ι : ℂ ≃ ℚ̄_ℓ` are written as norms: `v_ι (y) ≥ -β_ℓ` reads `‖ι y‖ ≤ exp β` with
`β = β_ℓ log ℓ`.
-/

section FitTwists

open Set Selmer

variable {P : Parameters} (D : Data P)

/-- An index type with `20 + (2 z - 20)` elements, so `2 z` for `z ≥ 10`: the basis of the
definite space `E ^ (2 z)` to which the character of a main pair is lifted, split into four blocks
of ranks `12`, `4`, `4` and `2 z - 20`. -/
abbrev RankOneIndex (z : ℕ) : Type := (Fin 12 ⊕ Fin 4 ⊕ Fin 4) ⊕ Fin (2 * z - 20)

/-- The theta lift `New.Data.singleLift` for the tame character `ϑ` and index `j`, restricted to the
good forms. It takes forms on the hermitian space `W_j = D.spaceW j` of rank `D.r` to forms on the
definite space `V` of rank `D.r + D.t`; `D.descentPair ϑ j` is the datum of this lift. The good
forms are the forms fixed by the principal congruence subgroup at the chosen places that lie in the
image of `D.e₀`, an idempotent of the group algebra of the product of the groups `GL_r (k_w)` over
the residue fields `k_w` of the chosen places. -/
noncomputable abbrev goodLift (ϑ : D.TameChar) (j : ℕ) :
    D.goodForms (D.spaceW j) →ₗ[ℂ] (D.descentPair ϑ j).FormV :=
  D.singleLift ϑ j ∘ₗ (D.goodForms (D.spaceW j)).subtype

/-- A pair `p = (ν, z)` is ramified if the tame part `ψ` of `ν`, a character `ψ_w` of the residue
field at each finite place `w` of `E`, is nontrivial exactly at the chosen places, those dividing
the integer `D.piM` of norm `p₀ p₁` of the imaginary quadratic field `K`. -/
def CriticalPair.IsRamified {D : Data P} (p : D.CriticalPair) : Prop :=
  ∀ w : FinPlace D.E, p.tamePart w ≠ 1 ↔ D.IsChosen w

/-- The pair `p = (ν, z)`, with `ν` of weight `-c`, is a main pair for `j`: the type
`RankOneIndex z` has `2 z` elements and `2 ≤ z` (`HasLiftRank`), `m < z ≤ r`, `1 ≤ j ≤ m`, the tame
part of `ν` is `D.chiMLocal ^ j`, and `w_j + r - t ≤ c ≤ w_j` at every infinite place. Here
`m = D.m` is the number of lifts, `r = D.r` the rank of the spaces `W_j` and `t = D.t = 5 r`;
`D.chiMLocal` is the fixed family of residue characters that is trivial off the chosen places, and
`w_j = D.liftWeight j` is minus the weight of the character of the `j`-th lift. -/
structure CriticalPair.IsMainPair {D : Data P} (p : D.CriticalPair) (j : ℕ) : Prop where
  /-- The type `RankOneIndex z` has `2 z` elements, and `2 ≤ z`. -/
  hasLiftRank : p.HasLiftRank (RankOneIndex p.z)
  /-- The point satisfies `m < z ≤ r`. -/
  z_mem : p.z ∈ Ioc D.m D.r
  /-- The index satisfies `1 ≤ j ≤ m`. -/
  j_mem : j ∈ D.LiftIndex
  /-- The tame part of `ν` is `ω ^ j`, with `ω = D.chiMLocal`. -/
  tamePart_eq : p.tamePart = D.chiMLocal ^ (j : ℤ)
  /-- The upper bound `c ≤ w_j` at each infinite place. -/
  negWeight_le (v : D.Φ) : p.negWeight v ≤ D.liftWeight j v
  /-- The lower bound `w_j + r - t ≤ c` at each infinite place, written without subtraction. -/
  le_negWeight (v : D.Φ) : D.liftWeight j v + D.r ≤ p.negWeight v + D.t

/-- Let `D` be admissible data, with CM field `E = D.E` and number of lifts `m = D.m`. If `p` is a
main pair for `j`, so in particular `1 ≤ j ≤ m` and the tame part is `ω ^ j` for the fixed family
`ω = D.chiMLocal` of residue characters, trivial off the chosen places and of order above `8 m` at
them, then `p` is ramified: its tame part is nontrivial exactly at the chosen places. -/
lemma CriticalPair.IsMainPair.isRamified {D : Data P} {p : D.CriticalPair} {j : ℕ}
    (hp : p.IsMainPair j) :
    p.IsRamified := by
  obtain ⟨hj_pos, hj_le⟩ : 1 ≤ j ∧ j ≤ D.m := hp.j_mem
  rw [CriticalPair.IsRamified, hp.tamePart_eq]
  exact D.chiMLocal_zpow_ne_one_iff_isChosen j (by omega) (by omega)

/-- The bound `denominatorBudget = f a log³ b / (m k)` for the sum over all primes of the
logarithmic denominator bounds. The numerator is `D.errorUnit`, with `f` the number of infinite
places of `E`, `b` the weight scale of the data and `a = x b` for `x` the length of the prime sum;
`m` is the number of lifts and `k = r + 1 - m`. -/
noncomputable abbrev denominatorBudget : ℝ := D.errorUnit / (D.m * D.k)

open scoped Classical in
/-- Let `Z` be the space of lifts from `W_j` for the twist `ϑ`, the range of `D.goodLift ϑ j` in the
forms on the space `V` of the lift datum `D.descentPair ϑ j`, and let `pr` be the orthogonal
projection to `Z`. Some operator `Λ` on `Z`, with `log |ι (det Λ)| ≥ -(dim Z) r β` for `r = D.r`,
makes `Λ (pr y)` integral at `ι` for every form `y` that is integral at `ι` and orthogonal to the
false lifts. A form is integral (`integralForms`) if all its values lie in the unit ball of the
`ℓ`-adic gauge at `ι`. The false lifts (`IsOrthogonalToFalseLifts`) are the forms orthogonal to `Z`,
in the image of the idempotent `D.e₀`, that are killed by the Hecke polynomial at its test value at
some split place off the level. -/
def ClearsProjection {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (ϑ : D.Twist) (j : ℕ)
    (β : ℝ) : Prop :=
  ∃ Λ : Module.End ℂ (D.goodLift ϑ j).range,
    Real.exp (-(Module.finrank ℂ (D.goodLift ϑ j).range * (D.r * β))) ≤ ‖ι Λ.det‖ ∧
    ∀ y ∈ LevelPlaces.LevelForm.integralForms ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩,
      (D.descentPair ϑ j).IsOrthogonalToFalseLifts D.e₀ (D.goodLift ϑ j).rangeᗮ y →
        (Λ ((D.goodLift ϑ j).range.orthogonalProjectionOnto y) : (D.descentPair ϑ j).FormV) ∈
          LevelPlaces.LevelForm.integralForms ⟨(algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp ι.toRingHom⟩

/-- At `ι` and for the twist `ϑ`, two bounds hold. An operator on the space `Z` of lifts from `W_j`,
with determinant of norm at least `exp (-(dim Z) r β)` at `ι`, clears the denominators of the
projection to `Z` (`ClearsProjection`). For each main pair `p = (ν, z)` for `j`, the inner product
of the projections of two test forms (`IsTestForm`) to the line of the lift of `ν ϑ` has norm at
most `exp β`. Here `p.lValueData _ ϑ` is the datum of the theta lift of the character `ν ϑ` from
`U(1)` to the definite space of rank `2 z`, its `descentPair.FormV` is the space of forms on that
space, and its `trivialLift` is the lifted form. -/
structure HasDenominatorsLe {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (ϑ : D.Twist) (j : ℕ)
    (β : ℝ) : Prop where
  /-- An operator of controlled determinant clears the denominator of the projection. -/
  clearsProjection : D.ClearsProjection ι ϑ j β
  /-- For a main pair for `j` and two test forms (`IsTestForm`: integral above `ℓ` and orthogonal to
  the false lifts in the kernel of the adjoint of the lift), the inner product of the projections to
  the line of the lift of the constant function has norm at most `exp β` at `ι`. -/
  mainPair (p : D.CriticalPair) (hp : p.IsMainPair j)
    {Ξ Ξ' : (p.lValueData hp.hasLiftRank ϑ).descentPair.FormV}
    (hΞ : (p.lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ℓ Ξ)
    (hΞ' : (p.lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ℓ Ξ') :
    ‖ι (inner ℂ ((ℂ ∙ (p.lValueData hp.hasLiftRank ϑ).trivialLift).starProjection Ξ)
      ((ℂ ∙ (p.lValueData hp.hasLiftRank ϑ).trivialLift).starProjection Ξ'))‖ ≤ Real.exp β

/-- The reals `γ ℓ`, one for each prime `ℓ`, bound the logarithms of the denominators
(`HasDenominatorsLe`) for the `j`-th powers of the twists `θ ι`, and their sum stays within the
budget `denominatorBudget`. -/
structure IsDenominatorBound (θ : PrimePadicIso → D.MFoldTwist) (j : D.LiftIndex) (γ : ℕ → ℝ) :
    Prop where
  /-- The sum of `γ ℓ` over a finite set of primes is at most `denominatorBudget`. -/
  sum_le (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) : ∑ ℓ ∈ T, γ ℓ ≤ D.denominatorBudget
  /-- At `ι`, with prime `ℓ = ι.1`, both bounds of `HasDenominatorsLe` hold for the `j`-th power of
  `θ ι` with `β = γ ℓ`. -/
  hasDenominatorsLe (ι : PrimePadicIso) : D.HasDenominatorsLe ι.2 ((θ ι).powTwist j) j (γ ι.1)

/-- Reals `e ℓ ≥ 0`, one for each `ℓ`, are negligible, with the exponent `C`, if
`∑ e ℓ log ℓ ≤ x ^ C`, the sum taken over any finite set of primes. Here `x = D.x` is the length of
the prime sum, the smallest scale of the data. -/
structure IsNegligible (C : ℕ) (e : ℕ → ℝ) : Prop where
  /-- The numbers `e ℓ` are nonnegative. -/
  nonneg (ℓ : ℕ) : 0 ≤ e ℓ
  /-- The sum of `e ℓ log ℓ` over a finite set of primes is at most `x ^ C`. -/
  sum_mul_log_le (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) : ∑ ℓ ∈ T, e ℓ * Real.log ℓ ≤ D.x ^ C

/-- A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, has small ratios
if the modulus of `θ ι` is prime to `ℓ` and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j`
and their inverses have, for every ramified pair, inverse ratios of L-values of height at most
`D.x₁`, the second cut-off of the data. -/
structure HasSmallRatios (θ : PrimePadicIso → D.MFoldTwist) : Prop where
  /-- The norm of the modulus of `θ ι` is prime to the prime `ℓ = ι.1` of `ι`. -/
  coprime (ι : PrimePadicIso) : Nat.Coprime ι.1 (θ ι).normQ
  /-- For a ramified pair, the inverse ratios of L-values at the `j`-th powers of the twists
  (`s = 1`) or at their inverses (`s = -1`) form a family of height at most `D.x₁`. -/
  height_le (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ) (hp : p.IsRamified) :
    HeightLe (D.x₁) fun ι : PrimePadicIso ↦ (p.ratio ((θ ι).powTwist j) s)⁻¹

/-- A family of `m`-fold twists `θ ι`, one for each prime `ℓ` and `ι : ℂ ≃ ℚ̄_ℓ`, is regular if it
has small ratios (`HasSmallRatios`) and, for `1 ≤ j ≤ m`, the `j`-th powers `(θ ι).powTwist j`
have denominators within the budget `denominatorBudget` (`IsDenominatorBound`). -/
structure IsRegularFamily (θ : PrimePadicIso → D.MFoldTwist) : Prop extends D.HasSmallRatios θ where
  /-- Some reals `γ ℓ` bound the denominators of the `j`-th powers within `denominatorBudget`. -/
  exists_denominator_bound (j : D.LiftIndex) : ∃ γ : ℕ → ℝ, D.IsDenominatorBound θ j γ

end FitTwists

end New.Data

end GrhPort3

-- New.OneLift.HeckeValues.TwistedRatio
section GrhPort4

/-!
# The algebraic part as a Hecke L-value, and products of L-values of twists

Let `p = (ν, z)` be a critical pair and `ϑ` a tame character of modulus `Q`. For the statements on
`algPart` and `integralAlgebraicPart` assume `z ≥ 2` and fix an index set with `2 z` elements
(`New.Data.CriticalPair.HasLiftRank`). The number `New.Data.CriticalPair.algPart` is the normalised
squared norm of the lift `New.Data.CriticalPair.trivialLift` of `ν ϑ`. It is positive and equals a
constant independent of `ϑ` times an `L`-value of `ν ϑ`, so the ratio of the absolute values of the
twisted and untwisted `L`-values, which is nonzero, is a ratio of values of `algPart`.

## Main definitions and results

* `New.Data.CriticalPair.algPart_pos`, `New.Data.CriticalPair.exists_ne_zero_algPart_eq_mul_L`: the
  number `New.Data.CriticalPair.algPart` is positive, and it is a nonzero constant independent of
  `ϑ` times an `L`-value of `ν ϑ`. `New.Data.CriticalPair.exists_algPart_eq_mul_L` states the value
  with the positivity.
* `New.Data.CriticalPair.ratio_eq_algPart_div`: the ratio `New.Data.CriticalPair.ratio` of the
  absolute values of twisted and untwisted `L`-values is a ratio of values of `algPart`.
* `New.Data.CriticalPair.exists_integralAlgebraicPart_eq_mul_L`,
  `New.Data.CriticalPair.ratio_eq_integralAlgebraicPart_div`: the same value and ratio for the
  multiple `New.Data.CriticalPair.integralAlgebraicPart`, with the `L`-value of `(ν ϑ)⁻¹`.
* `New.Data.CriticalPair.exists_ofAlgForm_trivialLift_eq_smul_lift`,
  `New.Data.CriticalPair.formAction_trivialLift`: the lift is a nonzero multiple of the theta lift
  of the constant function `1`, and the finite group of rank one at the chosen places fixes it.
* `New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq`: the product `New.Exchange.lValueProd` of
  squared L-values for the twist is the untwisted one times a power of the norm of `Q` and the
  squared ratios at `1, …, p.z`.

Notions from other files:
* `New.Data.CriticalPair`: a critical pair `p = (ν, z)`, of an integer `1 ≤ z ≤ D.t` and a character
  `ν` of U(1)(𝔸) of weight `-c` with `z ≤ c ≤ 4 D.b`, whose tame part is supported on the chosen
  places (`New.Data.IsChosen`).
* `New.Data.TameChar`: a character `ϑ` of U(1)(𝔸) of weight 0 with tame part supported on a finite
  set `Q` of places; `ϑ.normQ` is the product `N(Q)` of the norms of the places of `Q`.
* `New.AutChar.L`: `ν.L S` is the `L`-function of `x ↦ ν (x / x̄)` without the Euler factors at `S`
  and at the conjugates of the places of `S`, as an Euler product at real points `s > 1` and as
  its limit from the right at `s = 1`.
* `New.Data.CriticalPair.lValueData`: the data (`New.LValueData`) of the theta lift from U(1) to the
  definite `U(2 z)` for the character `ν ϑ`.
* `New.Data.CriticalPair.trivialLift`: the lift of `ν ϑ`, a nonzero multiple of the unscaled lift
  `New.LValueData.trivialLift`, which is the sum of the theta kernels over the classes of U(1).
* `New.Data.CriticalPair.algPart`: the number `‖φ‖ ^ 2 / N(Q) ^ (2 z - 1)`, where `φ` is the lift of
  `ν ϑ`; `integralAlgebraicPart` is a multiple of it by a natural number that does not depend on
  `ϑ`.

## Relation to the literature

Known; see `Lib.SiegelWeil.RallisInner.SharpData` for sources.
-/

/-!
## The algebraic part as a multiple of a Hecke L-value

Fix an index set `n` with `2 z` elements, where `z ≥ 2` (`New.Data.CriticalPair.HasLiftRank`).
`TameChar.one` is the trivial character, with `Q = ∅`.
-/

namespace New.Data.CriticalPair

open Fintype

variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]

/-- The unscaled lift `(lValueData H ϑ).trivialLift` of a tame character `ϑ` is the algebraic form
on the definite unitary group `U(n)` obtained from `ν ϑ` on U(1) as the sum of the theta kernels
over the classes of U(1). There is a constant `C ≠ 0` such that, for every `ϑ` of modulus `Q`, the
square of the norm of this lift is `C` times the `L`-value of `(ν ϑ)⁻¹` at `z`, away from the chosen
places, `Q` and their conjugates, times `N(Q) ^ (card n - 1)`. -/
lemma exists_norm_sq_trivialLift_eq_mul_L (H : p.HasLiftRank n) :
    ∃ C ≠ (0 : ℂ), ∀ ϑ : D.TameChar,
      (‖(lValueData H ϑ).trivialLift‖ : ℂ) ^ 2 =
        C * (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z *
          ϑ.normQ ^ (card n - 1) := by
  -- In `LValueData.inner_trivialLift_self_eq_L` the masses, the chosen places and the weight `κ`
  -- do not depend on `ϑ`.
  have h_card : 2 * p.z = card n := H.left.symm
  have hz : 1 < p.z := H.right
  let κ : NumberField.InfinitePlace D.E → ℕ → ℕ := (lValueData H .one).descentPair.columnCount
  let mass : ℂ := (stdSpace D.E n).quotMeasure.real ⊤ * (stdSpace D.E Unit).quotMeasure.real ⊤ /
    eulerProd (K := D.E) placeSign (card n / 2 : ℕ)
  let C : ℂ := mass * (∏ i : (j : Fin 2) × D.ChosenPlace j, ((D.chosenPlace i).q - 1) : ℕ) *
    hookNumber κ (rankAt fun _ ↦ n) * card (WeylIndex n κ)
  have h_mass : mass ≠ 0 := ((lValueData H .one).inner_trivialLift_self_eq_L h_card hz).left
  have hC : C ≠ 0 := by
    -- `card_pi` would split the positive number `card (WeylIndex n κ)` into a product.
    simp [C, h_mass, ne_of_gt, -card_pi, Finset.prod_eq_zero_iff, sub_eq_zero]
  refine ⟨C, hC, fun ϑ ↦ ?_⟩
  have h_inner : inner ℂ (lValueData H ϑ).trivialLift (lValueData H ϑ).trivialLift =
      C * (p.character * ϑ.toAutChar)⁻¹.L (lValueData H ϑ).places p.z *
        (∏ w : ϑ.Q, FinPlace.q w.val : ℕ) ^ (card n - 1) :=
    ((lValueData H ϑ).inner_trivialLift_self_eq_L h_card hz).right
  have h_places : (lValueData H ϑ).places = {w | D.IsChosen w} ∪ ϑ.Q := by
    simp [levelPlaces, range_chosenPlace]
  rw [← h_places, TameChar.normQ, ← ϑ.Q.prod_coe_sort]
  exact (inner_self_eq_norm_sq_to_K _).symm.trans h_inner

/-- The factor `D.chosenGroupOrder * p.denomBound ^ 2` by which `integralAlgebraicPart` is a
multiple of `algPart` is nonzero in `ℂ`. Here `D.chosenGroupOrder` is the product of the orders of
the groups `GL (r t)` over the residue fields at the chosen places, and `p.denomBound` is a
denominator for the values of the lift. -/
lemma cast_chosenGroupOrder_mul_denomBound_sq_ne_zero (p : D.CriticalPair) :
    ((D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) : ℂ) ≠ 0 := by
  simp [denomBound, NeZero.ne]

/-- The scalar `P.vacuumScale D.towerExp ^ k * (star D.piMBar * P.jetScale D.towerExp) ^
p.rowLengthSum` is nonzero. It is the scalar by which `trivialLift` is a multiple of the unscaled
lift, for an index set with `k` elements. -/
lemma vacuumScale_pow_mul_pow_rowLengthSum_ne_zero (p : D.CriticalPair) (k : ℕ) :
    P.vacuumScale D.towerExp ^ k * (star (D.piMBar : ℂ) * P.jetScale D.towerExp) ^ p.rowLengthSum ≠
      0 := by
  simp

/-- Let `p = (ν, z)` be a pair and `ϑ` a tame character. Without the Euler factors at the chosen
places, the modulus `ϑ.Q` and their conjugates, the `L`-functions of `ν ϑ` and of its inverse
agree. -/
lemma L_inv_mul (ϑ : D.TameChar) :
    (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) =
      (p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) := by
  refine (p.hasWeight.mul ϑ.hasWeight).L_inv fun w hw ↦ ?_
  rw [Pi.mul_apply, p.tamePart_eq_one w fun h ↦ hw (.inl h), ϑ.tamePart_eq_one w fun h ↦
    hw (.inr h), one_mul]

lemma one_le_cast_z (p : D.CriticalPair) : (1 : ℝ) ≤ p.z := mod_cast p.z_mem.left

/-- The weight `-c` of the character `ν` of a pair `p = (ν, z)`, that is, the function
`v ↦ -(p.negWeight v)` on `D.Φ` with `c = p.negWeight`, is not zero, as `1 ≤ z ≤ c(v)` for every
`v`. -/
lemma neg_negWeight_ne_zero (p : D.CriticalPair) : (fun v : D.Φ ↦ -(p.negWeight v : ℤ)) ≠ 0 := by
  refine Function.ne_iff.2 ⟨1, ?_⟩
  simpa [Nat.one_le_iff_ne_zero] using p.z_mem.left.trans (p.le_negWeight 1)

/-- Let `p = (ν, z)` be a pair and `ϑ` a tame character. The `L`-function of `ν ϑ`, without the
Euler factors at the chosen places, the modulus `ϑ.Q` and their conjugates, is not zero at `z`. -/
lemma L_mul_ne_zero (p : D.CriticalPair) (ϑ : D.TameChar) :
    (p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z ≠ 0 := by
  -- As `ϑ` has weight zero, `ν ϑ` has the weight `-c` of `ν`, which is not zero.
  refine (p.hasWeight.mul ϑ.hasWeight).L_ne_zero (D.finite_isChosen.union ϑ.Q.finite_toSet)
    ?_ p.one_le_cast_z
  simpa using p.neg_negWeight_ne_zero

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2` and `ϑ` a tame character. The lift
`trivialLift H ϑ` of the character `ν ϑ`, from U(1) to the definite `U(2 z)`, is nonzero. -/
@[simp]
lemma trivialLift_ne_zero (H : p.HasLiftRank n) (ϑ : D.TameChar) : trivialLift H ϑ ≠ 0 := by
  obtain ⟨C, hC, h_norm_sq⟩ := exists_norm_sq_trivialLift_eq_mul_L H
  -- The squared norm of the unscaled lift is a product of nonzero numbers.
  have h_level : (ϑ.normQ : ℂ) ^ (card n - 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.2 fun w _ ↦ w.q_ne_zero))
  have h_ne : (‖(lValueData H ϑ).trivialLift‖ : ℂ) ^ 2 ≠ 0 := by
    rw [h_norm_sq, L_inv_mul]
    exact mul_ne_zero (mul_ne_zero hC (p.L_mul_ne_zero ϑ)) h_level
  rw [trivialLift]
  exact smul_ne_zero (p.vacuumScale_pow_mul_pow_rowLengthSum_ne_zero (card n)) (by simpa using h_ne)

open scoped ComplexOrder in
/-- Let `p = (ν, z)` be a critical pair and `H` the hypothesis that the index set `n` has `2 z`
elements, with `z ≥ 2`, and let `ϑ` be a tame character. The algebraic part `algPart H
ϑ = ‖trivialLift H ϑ‖ ^ 2 / N(Q) ^ (card n - 1)` is a positive real number. -/
lemma algPart_pos (H : p.HasLiftRank n) (ϑ : D.TameChar) : 0 < algPart H ϑ := by
  have h_norm : 0 < ‖trivialLift H ϑ‖ := norm_pos_iff.2 (trivialLift_ne_zero H ϑ)
  have h_level : 0 < ϑ.normQ :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ ↦ w.q_ne_zero)
  rw [algPart]
  exact_mod_cast (show (0 : ℝ) < ‖trivialLift H ϑ‖ ^ 2 / ϑ.normQ ^ (card n - 1) by positivity)

/-- Let `p = (ν, z)` be a critical pair and `H : p.HasLiftRank n` the hypothesis that the index set
`n` has `2 z` elements, with `z ≥ 2`. For a tame character `ϑ` of modulus `Q`, `algPart H ϑ` is the
algebraic part of the `L`-value of `ν ϑ` at `z`, defined as `‖φ‖ ^ 2 / N(Q) ^ (card n - 1)`. Here
`φ = trivialLift H ϑ` is the scaled lift of `ν ϑ` to `U(n)`, and `N(Q)` is the product of the norms
of the places of `Q`. There is a constant `A ≠ 0` such that, for every `ϑ`, this number is `A` times
the `L`-value of `ν ϑ` at `z`, without the Euler factors at the chosen places, the modulus `Q` and
their conjugates. -/
theorem exists_ne_zero_algPart_eq_mul_L (H : p.HasLiftRank n) :
    ∃ A ≠ (0 : ℂ), ∀ ϑ : D.TameChar,
      algPart H ϑ = A * (p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q)
        p.z := by
  -- The constant is that of the unscaled lift times the squared absolute value of the scale.
  obtain ⟨C, hC, h_norm_sq⟩ := exists_norm_sq_trivialLift_eq_mul_L H
  let scale : ℂ := P.vacuumScale D.towerExp ^ card n * (star (D.piMBar : ℂ) * P.jetScale D.towerExp)
    ^ p.rowLengthSum
  have h_scale : scale ≠ 0 := p.vacuumScale_pow_mul_pow_rowLengthSum_ne_zero (card n)
  refine ⟨‖scale‖ ^ 2 * C, mul_ne_zero (by simpa using h_scale) hC, fun ϑ ↦ ?_⟩
  have h_level : (ϑ.normQ : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.2 fun w _ ↦ w.q_ne_zero)
  calc algPart H ϑ
      = ‖scale‖ ^ 2 * (‖(lValueData H ϑ).trivialLift‖ ^ 2 / ϑ.normQ ^ (card n - 1)) := by
        rw [algPart, trivialLift, norm_smul, Complex.ofReal_mul]
        ring
    _ = ‖scale‖ ^ 2 * C * (p.character * ϑ.toAutChar).L ({w | D.IsChosen w} ∪ ϑ.Q) p.z := by
        rw [h_norm_sq, L_inv_mul, mul_div_cancel_right₀ _ (pow_ne_zero _ h_level), ← mul_assoc]

open scoped ComplexOrder in
/-- For every tame character `ϑ` of modulus `Q`, the algebraic part `algPart H ϑ = ‖trivialLift H ϑ‖
^ 2 / N(Q) ^ (card n - 1)`, the normalised squared norm of the lift of `ν ϑ`, is positive. It is the
`L`-value of `ν ϑ` at `z`, without the factors at the chosen places, the modulus and their
conjugates, times a number `A` that depends neither on `ϑ` nor on its modulus. -/
theorem exists_algPart_eq_mul_L (H : p.HasLiftRank n) :
    ∃ A : ℂ, ∀ ϑ : D.TameChar,
      algPart H ϑ = A * (p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z
        ∧
      0 < algPart H ϑ := by
  obtain ⟨A, -, h_value⟩ := exists_ne_zero_algPart_eq_mul_L H
  exact ⟨A, fun ϑ ↦ ⟨h_value ϑ, algPart_pos H ϑ⟩⟩

open scoped ComplexOrder in
/-- The sign in `p.ratio ϑ` is the default `1`, so this is the ratio of the absolute values of the
`L`-values at `z` of `(ν ϑ)⁻¹` and of `ν⁻¹`. It is equal to the algebraic part `algPart H
ϑ = ‖trivialLift H ϑ‖ ^ 2 / N(Q) ^ (card n - 1)`, the normalised squared norm of the lift of `ν ϑ`,
divided by the same number for the trivial character. -/
theorem ratio_eq_algPart_div (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    p.ratio ϑ = algPart H ϑ / algPart H TameChar.one := by
  obtain ⟨A, hA⟩ := exists_algPart_eq_mul_L H
  obtain ⟨h_value, h_pos⟩ := hA ϑ
  obtain ⟨h_value_one, h_pos_one⟩ := hA TameChar.one
  -- The constant `A` is a factor of a positive number, so it cancels in the quotient.
  have hA_ne : A ≠ 0 := left_ne_zero_of_mul (h_value.symm.trans_ne h_pos.ne')
  have h_div : algPart H ϑ / algPart H TameChar.one =
      (p.character * ϑ.toAutChar)⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) p.z / p.character⁻¹.L
        {w | D.IsChosen w} p.z := by
    rw [h_value, h_value_one, mul_div_mul_left _ _ hA_ne, ← L_inv_mul, ← L_inv_mul]
    simp [toAutChar_one_and_toTwist_one_and_Q_one]
  -- The quotient is a positive real number, so it is equal to its norm.
  calc p.ratio ϑ = ‖algPart H ϑ / algPart H TameChar.one‖ := by
        rw [h_div]
        simp [ratio]
    _ = algPart H ϑ / algPart H TameChar.one :=
        Complex.norm_of_nonneg' (div_pos h_pos h_pos_one).le

open scoped ComplexOrder in
/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2` and `ϑ` a tame character. The number
`integralAlgebraicPart H ϑ`, a natural multiple of the normalised squared norm of the lift of `ν ϑ`,
is nonzero. -/
@[simp]
lemma integralAlgebraicPart_ne_zero (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    integralAlgebraicPart H ϑ ≠ 0 := by
  rw [integralAlgebraicPart]
  exact mul_ne_zero p.cast_chosenGroupOrder_mul_denomBound_sq_ne_zero (algPart_pos H ϑ).ne'

/-- There is a constant `A ≠ 0` such that, for every tame character `ϑ`, `integralAlgebraicPart H ϑ`
is `A` times the `L`-function of `(ν ϑ)⁻¹` at `z`, without the Euler factors at the chosen places
(`New.Data.IsChosen`), the places of the modulus `ϑ.Q` and their conjugates. -/
lemma exists_integralAlgebraicPart_eq_mul_L (H : p.HasLiftRank n) :
    ∃ A ≠ (0 : ℂ), ∀ ϑ : D.TameChar,
      integralAlgebraicPart H ϑ =
        A * (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z := by
  obtain ⟨A, hA, h_value⟩ := exists_ne_zero_algPart_eq_mul_L H
  let N : ℂ := (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ)
  refine ⟨N * A, mul_ne_zero p.cast_chosenGroupOrder_mul_denomBound_sq_ne_zero hA, fun ϑ ↦ ?_⟩
  rw [integralAlgebraicPart, h_value ϑ, L_inv_mul, mul_assoc]

/-- Let `p = (ν, z)` be a critical pair, `H : p.HasLiftRank n` and `ϑ` a tame character. The ratio
`p.ratio ϑ` of the absolute values of the `L`-values at `z` of `(ν ϑ)⁻¹` and of `ν⁻¹` equals
`integralAlgebraicPart H ϑ / integralAlgebraicPart H TameChar.one`. -/
lemma ratio_eq_integralAlgebraicPart_div (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    p.ratio ϑ = integralAlgebraicPart H ϑ / integralAlgebraicPart H TameChar.one := by
  rw [ratio_eq_algPart_div H, integralAlgebraicPart, integralAlgebraicPart,
    mul_div_mul_left _ _ p.cast_chosenGroupOrder_mul_denomBound_sq_ne_zero]

/-- For a pair `p = (ν, z)`, a tame character `ϑ` and a sign `s = ±1`, the ratio `p.ratio ϑ s` of
the absolute values of the `L`-values at `z` of `(ν ϑ ^ s)⁻¹` and of `ν⁻¹` is nonzero. -/
lemma ratio_ne_zero (p : D.CriticalPair) (ϑ : D.TameChar) (s : ℤˣ) : p.ratio ϑ s ≠ 0 := by
  -- The weight `-c` of `ν` is not zero and `ϑ` has weight zero, so neither `L`-value vanishes.
  have h_num : (p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) p.z ≠ 0 := by
    refine (p.hasWeight.mul (ϑ.hasWeight.zpow s)).inv.L_ne_zero
      (D.finite_isChosen.union ϑ.Q.finite_toSet) ?_ p.one_le_cast_z
    simpa using p.neg_negWeight_ne_zero
  have h_den : p.character⁻¹.L {w | D.IsChosen w} p.z ≠ 0 :=
    p.hasWeight.inv.L_ne_zero D.finite_isChosen (neg_ne_zero.2 p.neg_negWeight_ne_zero)
      p.one_le_cast_z
  simpa [ratio] using And.intro h_num h_den

/-- For a pair `p`, a tame character `ϑ` and a sign `s = ±1`, the ratio `p.ratio ϑ s`, a quotient
of absolute values, is real: complex conjugation fixes it. -/
lemma star_ratio (p : D.CriticalPair) (ϑ : D.TameChar) (s : ℤˣ) :
    star (p.ratio ϑ s) = p.ratio ϑ s := by
  simp [ratio]

/-- For a pair `p = (ν, z)`, a tame character `ϑ` and a sign `s = ±1`, the ratio `p.ratio ϑ s` of
the absolute values of the `L`-values at `z` of `(ν ϑ ^ s)⁻¹` and of `ν⁻¹` is nonzero and real. -/
lemma ratio_ne_zero_and_real (p : D.CriticalPair) (ϑ : D.TameChar) (s : ℤˣ) :
    p.ratio ϑ s ≠ 0 ∧ star (p.ratio ϑ s) = p.ratio ϑ s :=
  ⟨p.ratio_ne_zero ϑ s, p.star_ratio ϑ s⟩

end New.Data.CriticalPair

namespace New

open Fintype Finset Matrix Complex Space SiegelWeil Rows WeilData

section

variable {E m : Type} [Field E] [CMType E] [WeilData E] [Fintype m] [DecidableEq m]
  (X : LValueData E m)

/-- Let `X` be data for the lift from U(1) to the definite unitary group on `m`, with descent pair
`X.descentPair` (the line, the group on `m` and the character of `X`). The product `ChosenGL Unit`
of the groups `GL₁` over the residue fields at the chosen places, which acts on algebraic forms by
`formAction`, fixes `X.trivialLift`, a multiple of the theta lift of the constant function `1`. -/
lemma LValueData.formAction_trivialLift (s : X.descentPair.ChosenGL Unit) :
    X.descentPair.formAction s X.trivialLift = X.trivialLift := by
  -- The group fixes the constant `1` and commutes with the theta lift.
  have h_fix : X.descentPair.W.formRep (typeKernel 0 X.descentPair.signs)
    (liftResidue s : stdLevel E Unit)
      X.constForm = X.constForm := rfl
  rw [X.trivialLift_eq_smul_thetaLift, map_smul,
    ← X.descentPair.thetaLift_formRep X.fitsParams_descentPair _ (reduceFamily_liftResidue s),
      h_fix]

end

namespace Data.CriticalPair

variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2` and `ϑ` a tame character. Let `O` be the
descent pair `(lValueData H ϑ).descentPair` of the lift from U(1) to `U(2 z)`, with weight
`O.columnCount`. The function on the adelic group `U(2 z)(𝔸)` attached by `ofAlgForm` to the
algebraic form `trivialLift H ϑ` (its matrix coefficient against the highest vector for the
parameter `O.paramV`, all signs being `1`) is a nonzero multiple of the theta lift, by the theta
kernel `O.pairThetaKernel`, of the constant function `1` on the adelic group `New.G` of U(1), taken
at the Schwartz function `O.fockDatum` made from that highest vector. -/
theorem exists_ofAlgForm_trivialLift_eq_smul_lift (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    ∃ c : ℂ, c ≠ 0 ∧
      ofAlgForm (lValueData H ϑ).descentPair.paramV 1 (trivialLift H ϑ).val =
        c • lift (lValueData H ϑ).descentPair.pairThetaKernel
          ((lValueData H ϑ).descentPair.fockDatum
            (highestVector (lValueData H ϑ).descentPair.columnCount
              (lValueData H ϑ).descentPair.paramV))
          fun _ : New.G D.E (lValueData H ϑ).descentPair.signs ↦ 1 := by
  let scale : ℂ := P.vacuumScale D.towerExp ^ card n * (star (D.piMBar : ℂ) * P.jetScale D.towerExp)
    ^ p.rowLengthSum
  have h_scale : scale ≠ 0 := p.vacuumScale_pow_mul_pow_rowLengthSum_ne_zero (card n)
  have h_index : (stdLevelIndex (lValueData H ϑ).chosenLevel : ℂ) ≠ 0 := by simp
  refine ⟨scale * stdLevelIndex (lValueData H ϑ).chosenLevel, mul_ne_zero h_scale h_index, ?_⟩
  rw [mul_smul, (lValueData H ϑ).lift_fockDatum_const_one, smul_inv_smul₀ h_index, trivialLift]
  exact map_smul _ scale _

/-- Let `p = (ν, z)` be a critical pair, with `H` saying that `n` has `2 z` elements and `z ≥ 2`,
and let `ϑ` be a tame character. The product of the groups `GL₁` over the residue fields at the
chosen places of `lValueData H ϑ` acts by `formAction`, and it fixes the lift `trivialLift H ϑ` of
`ν ϑ`. -/
theorem formAction_trivialLift (H : p.HasLiftRank n) (ϑ : D.TameChar)
    (s : (lValueData H ϑ).descentPair.ChosenGL Unit) :
    (lValueData H ϑ).descentPair.formAction s (trivialLift H ϑ) = trivialLift H ϑ := by
  rw [trivialLift, map_smul, LValueData.formAction_trivialLift]

end Data.CriticalPair

end New

/-!
## Products of squared L-values of a twist

The section opens with `New.Data.IsRegularFamily.heightLe_of_eq_zpow_mul`: for a family of twists
with `IsRegularFamily`, a bound on the height of a family of numbers survives multiplication by
powers of the norms of the moduli, such as the power in
`New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq`.
-/

namespace New.Data

open Finset Exchange

variable {P : Parameters} {D : Data P}

/-- For each pair `ι` of a prime `ℓ` and an isomorphism `ℂ ≃ ℚ̄_ℓ` let `θ ι` be an `m`-fold twist
(`New.Data.MFoldTwist`: a twist whose tame part has nontrivial powers of exponent `1, …, m` at the
places of its modulus, for the number `m = D.m` fixed by the data `D`). Assume that the
family is regular (`New.Data.IsRegularFamily`: small ratios and bounded denominators), so that the
norm of the modulus of `θ ι` is prime to `ℓ`. Height at most `c` (`New.HeightLe`) means that there
are `H ≠ 0`, a real `α` and reals `h ℓ ≥ 0` with `‖σ H‖ ≤ exp α` for every automorphism `σ` of `ℂ`,
with `ℓ`-adic absolute value of `H * y ι` at most `ℓ ^ h ℓ` for every `ι`, and with
`α + ∑ ℓ ∈ T, h ℓ * log ℓ ≤ c` for every finite set `T` of primes. If the family `y` has height at
most `c ≤ c'`, and each `y' ι` is zero or is `y ι` times an integer power of that norm, then `y'`
has height at most `c'`. -/
lemma IsRegularFamily.heightLe_of_eq_zpow_mul {c c' : ℝ} {y y' : PrimePadicIso → ℂ}
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ) (h_height : HeightLe c y)
    (hc : c ≤ c') (hy : ∀ ι : PrimePadicIso, y' ι ≠ 0 → ∃ k : ℤ, y' ι = (θ ι).normQ ^ k * y ι) :
    HeightLe c' y' := by
  choose! k hk using hy
  -- Multiplying by powers of numbers prime to `ℓ` keeps the bound on the height.
  refine (h_height.rpow_mul hc hθ.coprime fun ι ↦ k ι).mono le_rfl fun ι ↦ ?_
  by_cases h_zero : y' ι = 0
  · simp only [h_zero, map_zero, norm_zero, norm_nonneg]
  · rw [hk ι h_zero, Rat.cast_intCast, Real.rpow_intCast, Complex.ofReal_zpow,
      Complex.ofReal_natCast]

/-- The pair with the same character as `p` and the point `max 1 (min z p.z)`; for `1 ≤ z ≤ p.z`
this is `z`. Clamping makes the definition total. -/
def CriticalPair.lowerPoint (p : D.CriticalPair) (z : ℕ) : CriticalPair D :=
  { p with
    z := 1 ⊔ z ⊓ p.z
    z_mem :=
      ⟨le_sup_left,
        sup_le (p.z_mem.left.trans p.z_mem.right) (inf_le_right.trans p.z_mem.right)⟩
    le_negWeight := fun v ↦ sup_le (p.z_mem.left.trans (p.le_negWeight v))
      (inf_le_right.trans (p.le_negWeight v)) }

/-- No place of the modulus `Q` of a tame character `ϑ` is a chosen place. -/
lemma TameChar.disjoint_isChosen_Q (ϑ : D.TameChar) :
    Disjoint {w : FinPlace D.E | D.IsChosen w} (ϑ.Q : Set (FinPlace D.E)) := by
  refine Set.disjoint_right.2 fun w hw ↦ ?_
  exact (D.normQ_mem_and_notMem_of_mem_Q ϑ (Or.inl hw)).right.left

/-- For `1 ≤ z ≤ p.z`, the ratio of the pair `p.lowerPoint z = (ν, z)` at a tame character `ϑ` and
a sign `s` is the quotient of the absolute values of the `L`-values at `z` of `(ν ϑ ^ s)⁻¹` and of
`ν⁻¹`. -/
lemma CriticalPair.ratio_lowerPoint (p : D.CriticalPair) (s : ℤˣ) (ϑ : D.TameChar) {z : ℕ}
    (hz : z ∈ Icc 1 p.z) :
    (p.lowerPoint z).ratio ϑ s =
      ‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) z‖ /
        ‖p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} z‖ := by
  simp only [ratio, lowerPoint, inf_of_le_left (mem_Icc.1 hz).right,
    sup_of_le_right (mem_Icc.1 hz).left]

/-- Let `p` be a pair with character `ν`, let `ϑ` be a tame character of modulus `Q` and `s` a sign.
Recall `lValueProd S χ e = ∏_{w ∈ S} q_w ^ e ^ 2 * ∏_{1 ≤ z ≤ e} |L^S(z, χ)| ^ 2`. This product up
to `p.z` for `(ν ϑ ^ s)⁻¹`, away from the chosen places and `Q`, equals a product of three factors.
The first is `ϑ.normQ ^ p.z ^ 2`. The second is the product for `ν⁻¹`, away from the chosen places.
The third is the product of the squares of the ratios `|L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|` of the
pairs `p.lowerPoint z = (ν, z)` for `1 ≤ z ≤ p.z`. -/
lemma CriticalPair.lValueProd_eq_mul_prod_ratio_sq (p : D.CriticalPair) (s : ℤˣ) (ϑ : D.TameChar) :
    lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹ p.z
      =
      ϑ.normQ ^ p.z ^ 2 *
        (lValueProd {w : FinPlace D.E | D.IsChosen w} p.character⁻¹ p.z *
          ∏ z ∈ Icc 1 p.z, (p.lowerPoint z).ratio ϑ s ^ 2) := by
  have h_norm : ∏ᶠ w ∈ {w | D.IsChosen w} ∪ (ϑ.Q : Set (FinPlace D.E)), FinPlace.q w =
      (∏ᶠ w ∈ {w | D.IsChosen w}, FinPlace.q w) * ϑ.normQ := by
    rw [finprod_mem_union ϑ.disjoint_isChosen_Q D.finite_isChosen ϑ.Q.finite_toSet,
      finprod_mem_coe_finset]
  have h_factor (z : ℕ) (hz : z ∈ Icc 1 p.z) :
      (‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) z‖ : ℂ) ^ 2 =
        ‖p.character⁻¹.L {w | D.IsChosen w} z‖ ^ 2 * (p.lowerPoint z).ratio ϑ s ^ 2 := by
    -- As the ratio is not zero, neither is its denominator.
    have h_ratio : (p.lowerPoint z).ratio ϑ s ≠ 0 := (p.lowerPoint z).ratio_ne_zero ϑ s
    rw [p.ratio_lowerPoint s ϑ hz] at h_ratio ⊢
    rw [← mul_pow, mul_div_cancel₀ _ (div_ne_zero_iff.1 h_ratio).right]
  rw [lValueProd, lValueProd, h_norm]
  push_cast [prod_congr rfl h_factor, prod_mul_distrib]
  ring

end New.Data

end GrhPort4

-- New.Congruences.GaloisRepresentations.AttachedRepresentations
section GrhPort5

/-!
# Lift settings and conjugate self-duality of attached Galois representations

This file shows that good tuples of labels form lift settings with the descent pairs of the data.
It also shows that, for a main pair, the constant label `X - 1` forms a lift setting for the lift
from `U(1)`. It bounds the `ℓ`-adic valuation of `p_i ^ d - 1` and gives basic facts on lattices
in a representation. It proves that representations attached to Hecke eigenforms are conjugate
self-dual. It also shows that representations of a type arise from labelled eigenforms and are
preserved by twisting with avatars.

## Main definitions and results

* `New.Selmer.isConjSelfDual_of_attached`: a Galois representation `r` of rank `n` attached to a
  Hecke eigenform (`New.GaloisRep.Attached`) satisfies `New.Selmer.IsConjSelfDual`. In particular,
  tr r(g^c) = χ(g)^(n-1) tr r(g⁻¹) with χ = `New.Selmer.cyclotomicInv`. The Hecke operators at w and
  w̄ are dual (`New.heckeSplit_dual`), which gives the relation for most Frobenii. It passes to
  every g along the filter `New.mostFrobeniiAt`.
* `New.Selmer.isRepOfType_of_hasProductLabel`: the representation attached to a labelled eigenform
  is a representation of a type.

Notions from other files:
* `New.Data.descentPair`: The j-th descent pair (`New.DescentPair`) for ϑ: W = W_j of rank r,
  V = I_{r+t}, the character μ_j⁰ϑ of weight −w_j, and the places `New.Data.levelPlaces`.
* `New.Data.CriticalPair.IsMainPair`: A pair `p = (p.character, z)` with `p.character` of weight
  `-c` is a main pair for `j` if the index type `RankOneIndex z` has `2 z` elements and `2 ≤ z`
  (`HasLiftRank`), `m < z ≤ r`, `1 ≤ j ≤ m`, the tame part of `p.character` is `D.chiMLocal ^ j`
  (`D.chiMLocal` the tame character of the data), and `w_j + r - t ≤ c ≤ w_j` at every infinite
  place, with `w_j = D.liftWeight j`.
* `New.Selmer.IsConjSelfDual`: `R` is continuous, has non-degenerate trace form, and is conjugate
  self-dual up to twist on traces, tr R(g^c) = χ(g)^(t-1) tr R(g⁻¹), with `g^c = c g c`
  (`New.conjGal`) and χ = `New.Selmer.cyclotomicInv`.
* `New.Selmer.IsLiftSetting`: the descent pair `O` with the labels `c` is a lift setting for the
  twist `ϑ`.
* `New.Selmer.IsRepOfType`: `R` is a conjugate self-dual representation of level `S`, and inertia
  at the chosen places acts through the roots of the labels `c`.

## Relation to the literature

For sources see `Lib.GaloisRep.Main.OddRank`, `Lib.PadicHodge.Crystalline.Regularity` and
`New.Congruences.GaloisRepresentations.RowsFromEigensystems`.
-/

noncomputable section

namespace New.Selmer

/-!
## Lift settings for the descent pairs and for the lift from U(1)

* `New.Selmer.isLiftSetting_descentPair`: the good tuples of labels form a lift setting with the
  descent pair of index `j`.
* `New.Selmer.isLiftSetting_mainPair`, `New.Selmer.trivialLift_mem_range_typeProjection`: for a main
  pair, the constant label `X - 1` forms a lift setting for the lift from `U(1)`. The form
  `trivialLift`, a multiple of the theta lift of the constant function `1`, lies in the range of the
  corresponding idempotent.
-/

section AptInstances

open Polynomial Fintype Finset

/-- If a unit `y` is not a root of `q`, then `1` is not a root of `q` with its roots multiplied by
`y⁻¹`. -/
lemma not_isRoot_one_scaleRoots_inv {K : Type*} [Field K] {q : K[X]} {y : Kˣ}
    (hy : ¬q.IsRoot y.val) : ¬(q.scaleRoots (y⁻¹).val).IsRoot 1 := by
  rw [IsRoot.def, ← y.inv_mul, scaleRoots_eval_mul]
  simpa using hy

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : Data P) (ϑ : D.Twist)

/-- Let `j` be a lift index, `1 ≤ j ≤ D.m`, and `ϑ` a twist. Let `c` be a good family of polynomials
over the residue fields at the chosen places: each is a label of degree `D.r` (monic, squarefree,
nonzero at `0`) that vanishes at no `q₂`-th root of unity of its field, `q₂ = P.q₂ D.towerExp`, and
over each of `p₀`, `p₁` one of them is primitive. The `j`-th descent pair with the labels `c` is a
lift setting for `ϑ`. -/
theorem isLiftSetting_descentPair (j : D.LiftIndex)
    {c : ∀ x : Σ i : Fin 2, D.ChosenPlace i, (ResField (D.chosenPlace x))[X]}
    (hc : c ∈ D.goodTupleFamilies) : IsLiftSetting (D.descentPair ϑ j) c ϑ := by
  classical
  -- Over each of the two primes, the labels form a good tuple.
  have h_good (i : Fin 2) :
      (∀ w : D.ChosenPlace i, IsAllowedPolynomial (P.q₂ D.towerExp) (card D.RowIndex) (c ⟨i, w⟩)) ∧
      ∃ w : D.ChosenPlace i, IsPrimitivePolynomial (card D.RowIndex) (c ⟨i, w⟩) :=
    mem_goodTuples.1 (mem_piFinset.1 (mem_map_equiv.1 hc) i)
  refine
    { toLevelPlaces_eq := rfl
      exists_tamePart_eq_chiMLocal_zpow_mul := ⟨j, j.2, rfl⟩
      odd := by simp [D.card_rowIndex, D.r_odd, D.t_odd, DescentPair.rankDiff]
      rank_le := by simp [D.card_rowIndex, DescentPair.rankDiff]
      isLabel w := ((h_good w.1).1 w.2).isLabel
      exists_primitive_or_one i := ?_
      not_isRoot_scaledTypePoly w := ?_ }
  · obtain ⟨w, hw⟩ := (h_good i).2
    exact ⟨⟨i, w⟩, w.2.2, .inl ⟨D.card_rowIndex, hw⟩⟩
  · -- `1` is a root of the scaled type polynomial exactly when `x`, the unit naming the character
    -- at `w`, is a root of `c w`; it is a root of unity of order dividing `P.q₂ D.towerExp`, so it
    -- is not.
    have hϑ_one : ϑ.tamePart ((D.levelPlaces ϑ).chosenPlace w) = 1 :=
      ϑ.toTameChar.tamePart_eq_one_of_isChosen (D.isChosen_levelPlaces_chosenPlace ϑ w)
    set v : FinPlace D.E := (D.descentPair ϑ j).chosenPlace w
    set x : (ResField v)ˣ := charName (faithfulChar (ResField v)) ((D.descentPair ϑ j).tamePart v)
    have h_not_root : ¬(c w).IsRoot x.val :=
      ((h_good w.1).1 w.2).not_isRoot
        (charName_pow_eq_one (k := ResField v) (D.chiMLocal_zpow_mul_pow_eq_one _ hϑ_one))
    show ¬((c w).scaleRoots
      (charName (faithfulChar (ResField v)) ((D.descentPair ϑ j).tamePart v)⁻¹).val).IsRoot 1
    rw [map_inv]
    exact not_isRoot_one_scaleRoots_inv h_not_root

variable {D} {p : D.CriticalPair} {j : ℕ}

/-- Let `p = (ν, z)` be a main pair for `j` (`New.Data.CriticalPair.IsMainPair`): `D.m < z ≤ D.r`,
`1 ≤ j ≤ D.m`, the character `ν` of `U(1)` has tame part `D.chiMLocal ^ j`, and its weight `-c`
satisfies `w_j + D.r - D.t ≤ c ≤ w_j` with `w_j = D.liftWeight j`. Let `ϑ` be a twist. The descent
pair of `p.lValueData hp.hasLiftRank ϑ`, the data for the lift of `ν ϑ` from `U(1)` to `U(2 z)`, has
a space `W` of rank one. With every label equal to `X - 1` it is a lift setting for `ϑ`
(`New.Selmer.IsLiftSetting`). -/
theorem isLiftSetting_mainPair (hp : p.IsMainPair j) :
    IsLiftSetting (p.lValueData hp.hasLiftRank ϑ).descentPair
      (fun _ : (p.lValueData hp.hasLiftRank ϑ).descentPair.ChosenIndex ↦ X - 1) ϑ := by
  have h_fit : p.HasLiftRank (Data.RankOneIndex p.z) := hp.hasLiftRank
  have hz : p.z ∈ Set.Ioc D.m D.r := hp.z_mem
  -- The rank `card Unit` of `W` is `1` and the difference `rankDiff` is `2 z - 1`; both are odd.
  refine
    { toLevelPlaces_eq := rfl
      exists_tamePart_eq_chiMLocal_zpow_mul := ⟨j, hp.j_mem,
        show p.tamePart * ϑ.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart by rw [hp.tamePart_eq]⟩
      odd := by grind [card_unique]
      rank_le := by grind [card_unique]
      -- `map_one` is kept out of `simp` because it would undo the rewriting of `1` as `C 1`.
      isLabel i := by simp [IsLabel, ← C_1, Monic, -map_one, separable_X_sub_C.squarefree]
      exists_primitive_or_one k := ⟨⟨k, D.chosenEquiv k 1⟩, (D.chosenEquiv k 1).2.2, by simp⟩
      not_isRoot_scaledTypePoly i := ?_ }
  -- The scaled type polynomial has the root `1` only if the tame part of `ν` is trivial at the
  -- place, and a main pair is ramified.
  have h_ram (w : FinPlace D.E) : p.tamePart w ≠ 1 ↔ D.IsChosen w := hp.isRamified w
  simp [MulEquiv.map_eq_one_iff, scaledTypePoly, ← C_1, -map_one, isChosen_chosenPlace, h_ram,
    sub_eq_zero]

/-- Let `p = (ν, z)` be a main pair for `j`: `D.m < z ≤ D.r`, `1 ≤ j ≤ D.m`, the character `ν` of
`U(1)` has tame part `D.chiMLocal ^ j`, and its weight `-c` satisfies `w_j + D.r - D.t ≤ c ≤ w_j`
with `w_j = D.liftWeight j`. Let `ϑ` be a twist and `Y = p.lValueData hp.hasLiftRank ϑ` the data for
the lift of `ν ϑ` from `U(1)` to `U(2 z)`. Then the form `Y.trivialLift`, a multiple of the theta
lift of the constant function `1`, lies in the range of the idempotent `typeProjection` of the
descent pair of `Y` with every label equal to `X - 1`. -/
theorem trivialLift_mem_range_typeProjection (hp : p.IsMainPair j) :
    (p.lValueData hp.hasLiftRank ϑ).trivialLift ∈
      (typeProjection (p.lValueData hp.hasLiftRank ϑ).descentPair
        fun _ : (p.lValueData hp.hasLiftRank ϑ).descentPair.ChosenIndex ↦ X - 1).range := by
  classical
  set Y := p.lValueData hp.hasLiftRank ϑ
  -- The label `X - 1` belongs to the trivial character of `GL₁`.
  have h_label (w : FinPlace D.E) (g : GL Unit (ResField w)) :
      (labelChar (faithfulChar (ResField w))
          (X - C (charName (faithfulChar (ResField w)) 1).1)).evalGL g = 1 := by
    rw [labelChar_X_sub_C]
    -- On `GL₁` the rank `1` part of a function is the function itself.
    exact (ite_eq_left (by simp)).trans ((evalGL_detChar 1 g).trans (MulChar.one_apply_coe g.det))
  have h_isLabel (i : Y.descentPair.ChosenIndex) :
      IsLabel (card Unit) (X - 1 : (ResField (Y.descentPair.chosenPlace i))[X]) :=
    (isLiftSetting_mainPair ϑ hp).isLabel i
  refine ⟨Y.trivialLift, ?_⟩
  -- The idempotent is the mean over the group, which fixes `Y.trivialLift`.
  show typeProjection Y.descentPair (fun _ ↦ X - 1) Y.trivialLift = Y.trivialLift
  simp_all [asAlgebraHom_eq_sum, tupleIdem, labelIdem, Y.formAction_trivialLift,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, prod_ne_zero_iff]

end AptInstances

/-!
## Divisors of the chosen group order, places above p₀ and p₁, and lattices

* `New.Selmer.levelPrime_pow_sub_one_dvd_chosenGroupOrder`,
  `New.Selmer.ellVal_levelPrime_pow_sub_one_le`: with `p_i = D.levelPrime i`, the number
  `p_i ^ d - 1` divides `New.Data.chosenGroupOrder` for `1 ≤ d ≤ r t`, which bounds its `ℓ`-adic
  valuation.
* `New.Selmer.IsLatticeIn.exists_algHom` and its companions: a lattice `u` in `R` has the same
  determinants and traces as `R`, is trivial where `R` is, and is continuous if `R` is.
-/

section CrudeBounds

open Matrix Finset Topology NeZero Data FinPlace

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]
  {n : Type} [Fintype n] [DecidableEq n] {O : CoeffRing ℓ}

/-! ### The primes `p₀`, `p₁` and the places above them -/

/-- For `1 ≤ d ≤ D.r * D.t` and each of the two primes `p_i = D.levelPrime i`, the number
`p_i ^ d - 1` divides `D.chosenGroupOrder`. That number is the product, over the chosen places above
`p₀` and `p₁`, of the orders of `GL (D.r * D.t)` over the residue fields. -/
lemma levelPrime_pow_sub_one_dvd_chosenGroupOrder {i : Fin 2} {d : ℕ}
    (hd : d ∈ Set.Icc 1 (D.r * D.t)) : D.levelPrime i ^ d - 1 ∣ D.chosenGroupOrder := by
  -- It is the first factor of the order of `GL_d` over the residue field (with `p_i` elements)
  -- of a place `w` above `p_i`, and `chosenGroupOrder` is a multiple of the product of these
  -- orders.
  let w : D.ChosenPlace i := D.chosenEquiv i 1
  have h_above : ↑(D.levelPrime i) ∈ w.val.asIdeal := w.2.2
  calc
    D.levelPrime i ^ d - 1 ∣ Nat.card (GL (Fin d) (ResField w.1)) := by
      grw [card_GL_field, ← dvd_prod_of_mem _ (mem_univ ⟨0, hd.1⟩), Fintype.card_eq_nat_card,
        card_ResField, D.q_eq_levelPrime h_above, pow_zero]
    _ ∣ Nat.card (∀ x, GL (Fin d) (ResField (D.chosenPlace x))) := by
      grw [Nat.card_pi, ← dvd_prod_of_mem _ (mem_univ ⟨i, w⟩), chosenPlace]
    _ ∣ D.chosenGroupOrder := D.card_GL_dvd_chosenGroupOrder (by simpa using hd.2)

/-- For each of the two primes `p_i = D.levelPrime i` and each `d` with `1 ≤ d ≤ D.r * D.t`, the
`ℓ`-adic valuation of `p_i ^ d - 1` is at most that of `D.chosenGroupOrder`. -/
lemma ellVal_levelPrime_pow_sub_one_le (i : Fin 2) {d : ℕ} (hd : d ∈ Set.Icc 1 (D.r * D.t)) :
    ellVal (D.levelPrime i ^ d - 1 : PadicAlgCl ℓ) ≤ padicValNat ℓ D.chosenGroupOrder := by
  simpa [pos, ellVal_natCast, ne] using
    dvd_iff_ellVal_le.1 (levelPrime_pow_sub_one_dvd_chosenGroupOrder D hd).natCast

/-- Every finite set `T` of finite places of `E = D.E` inside `placesAboveM D` (the places above the
primes `p₀`, `p₁` of `D`) has at most `4 * D.f` elements, where `D.f` is the number of infinite
places of `E`. -/
lemma card_le_of_subset_placesAboveM {T : Finset (FinPlace D.E)} (hT : ↑T ⊆ placesAboveM D) :
    #T ≤ 4 * D.f := by
  -- A place above `p_i` is chosen or the conjugate of a chosen one, and `f` places above each
  -- `p_i` are chosen. The `Fin 2` part of `x` says whether to conjugate.
  let place (x : Fin 2 × Sigma D.ChosenPlace) : FinPlace D.E := star^[x.1] x.2.snd.val
  have surj : Set.SurjOn place (SetLike.coe univ) T := fun v hv ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, (D.levelPrime i : NumberField.RingOfIntegers D.E) ∈ v.asIdeal :=
      hT hv
    by_cases hG : D.IsChosen v
    · exact ⟨⟨0, i, v, hG, hi⟩, by simp [place]⟩
    · exact ⟨⟨1, i, star v, (D.isChosen_star_iff hi).2 hG, by simpa⟩, by simp [place]⟩
  have card_chosen (i : Fin 2) : Fintype.card (D.ChosenPlace i) = D.f := by
    simpa using D.card_chosenPlace i
  have h_le : #T ≤ #(univ : Finset (Fin 2 × Sigma D.ChosenPlace)) :=
    card_le_card_of_surjOn place surj
  simpa [card_chosen, ← mul_assoc, ← two_mul] using h_le

/-- Let `p₀ = D.levelPrime 0` and `p₁ = D.levelPrime 1` be the two primes of the data `D`, and `ℓ`
a prime. Some finite place `w` of `D.E` is chosen (`New.Data.IsChosen`: it divides the integer
`D.piM`), lies above `p₀` or `p₁` (`placesAboveM D`) but not above `ℓ`, and has a residue field of
order `w.q` equal to `p₀` or `p₁`. -/
lemma exists_chosen_notMem_placesDividing {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ] :
    ∃ (w : FinPlace D.E) (i : Fin 2),
      D.IsChosen w ∧ w ∈ placesAboveM D \ placesDividing D.E ℓ ∧ w.q = D.levelPrime i := by
  -- Take a chosen place above a prime `D.levelPrime i` other than `ℓ`.
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, D.levelPrime i ≠ ℓ := D.levelPrime_injective.exists_ne ℓ
  obtain ⟨w, hw, hwi⟩ : D.ChosenPlace i := D.chosenEquiv i 1
  -- A place above both primes would have a residue field of two characteristics.
  have h_off : w ∉ placesDividing D.E ℓ :=
    fun hℓ ↦ hi ((charP_quotient w hwi).eq _ (charP_quotient w hℓ))
  exact ⟨w, i, hw, ⟨⟨i, hwi⟩, h_off⟩, D.q_eq_levelPrime hwi⟩

variable {D ℓ} {R : AbsGal D →* GL n (PadicAlgCl ℓ)} {u : AbsGal D →* Matrix n n O}

/-! ### Lattices in a representation -/

/-- If u is a lattice in R over O (`New.Selmer.IsLatticeIn`: R is conjugate to the image of u over
ℚ̄_ℓ), some injective O-algebra map F from matrices over O to matrices over ℚ̄_ℓ sends u(g) to R(g)
and preserves determinants and traces. -/
lemma IsLatticeIn.exists_algHom (h : IsLatticeIn R u) :
    ∃ F : Matrix n n O →ₐ[O] Matrix n n (PadicAlgCl ℓ),
      -- (a) `F` is injective and carries `u` to `R`
      Function.Injective F ∧
      (∀ g : AbsGal D, F (u g) = R g) ∧
      -- (b) `F` keeps determinants and traces
      ∀ A : Matrix n n O, (F A).det = A.det.val ∧ (F A).trace = A.trace.val := by
  obtain ⟨Q : ConjAct (GL n (PadicAlgCl ℓ)), hQ⟩ := h
  -- `F` maps the entries into the algebraic closure and then conjugates by `Q`.
  refine ⟨(MulSemiringAction.toAlgHom O _ Q).comp (Algebra.ofId O (PadicAlgCl ℓ)).mapMatrix,
    (MulAction.injective Q).comp (map_injective Subtype.coe_injective),
    fun g ↦ (eq_inv_smul_iff (g := Q)).1 (hQ g).symm, fun A ↦ ?_⟩
  let q : GL n (PadicAlgCl ℓ) := ConjAct.ofConjAct Q
  change (q.val * A.map O.val.val * q⁻¹.val).det = _ ∧ (q.val * A.map O.val.val * q⁻¹.val).trace = _
  rw [det_units_conj, trace_units_conj]
  simp [trace, det_apply]

/-- A lattice in a continuous representation is continuous. -/
lemma IsLatticeIn.continuous (h : IsLatticeIn R u) (hR : Continuous R) : Continuous u := by
  -- After the embedding of the entries, `u` is a fixed conjugate of `R`.
  obtain ⟨Q, hQ⟩ := h
  exact IsInducing.subtypeVal.matrix_map.continuous_iff.2 (.congr (by fun_prop) hQ)

/-- A lattice in `R` is trivial wherever `R` is trivial. -/
lemma IsLatticeIn.eq_one (h : IsLatticeIn R u) {g : AbsGal D} (hg : R g = 1) : u g = 1 := by
  obtain ⟨F, hF_inj, hF_u, -⟩ := h.exists_algHom
  exact hF_inj (by simp [hF_u, hg])

/-- If `u` is a lattice in `R` (`IsLatticeIn R u`), then for every `g` in `AbsGal D` the trace of
`u g`, read in `ℚ̄_ℓ`, equals the trace of `R g`. -/
lemma IsLatticeIn.trace_eq (h : IsLatticeIn R u) (g : AbsGal D) :
    (u g).trace.val = (R g).val.trace := by
  obtain ⟨F, -, hF_u, hF_inv⟩ := h.exists_algHom
  rw [← hF_u, (hF_inv _).2]

end CrudeBounds

end New.Selmer

/-! ## Conjugate self-duality of attached representations -/

section ConjugateSelfDual

open Matrix Polynomial Filter Fintype New.GaloisRep

/-- Let a nonzero `f` in rank `k + 1` be spherical at the split place `w` with Hecke polynomial
`Q w` and at `star w` with Hecke polynomial `Q (star w)` (`New.HasHeckePolyAt`). Then the constant
coefficient of `Q w` times the `k`-th coefficient of `Q (star w)` is `q ^ k` times the linear
coefficient of `Q w`, where `q` is the order of the residue field at `w`. -/
lemma New.Selmer.coeff_zero_mul_coeff_star {P : Parameters} {D : Data P} {n M : Type} [Fintype n]
    [DecidableEq n] {f : Gf D.E n → M → ℂ} (hf : f ≠ 0) {Q : FinPlace D.E → ℂ[X]} {k : ℕ}
    (h_card : card n = k + 1) {w : FinPlace D.E}
    (hQw : ∃ hw : star w ≠ w, HasHeckePolyAt f w hw (Q w))
    (hQw_star : ∃ hw' : star (star w) ≠ star w, HasHeckePolyAt f (star w) hw' (Q (star w))) :
    (Q w).coeff 0 * (Q (star w)).coeff k = w.q ^ k * (Q w).coeff 1 := by
  -- `s j` and `u j` are the eigenvalues of the `j`-th Hecke operators at `w` and at `star w`.
  obtain ⟨hw, h_sph, s, hQs, hs⟩ := hQw
  obtain ⟨hw', h_sph', u, hQu, hu⟩ := hQw_star
  let σ := rightRegular ℂ (Gf D.E n) (M → ℂ)
  -- By `heckeSplit_dual`, for `card n = i + j` the `i`-th operator at `star w` followed by the
  -- scalar matrix `uniformizer w` is the `j`-th operator at `w`. For `i = 0` that scalar acts on
  -- `f` by `s (k + 1)`; then `i = 1` relates the eigenvalues.
  have h_rel (i j : ℕ) : card n = i + j →
      σ (ofSplitPlace hw (.scalar n (uniformizer w))) (heckeSplit σ hw' i f) =
        heckeSplit σ hw j f :=
    heckeSplit_dual hw i j h_sph (v_uniformizer _)
  have h_top := h_rel 0 (k + 1) (by omega)
  rw [heckeSplit, heckeGL_zero ((mem_sphericalAt_iff _).1 h_sph')] at h_top
  have h_one : u 1 * s (k + 1) = s k := by
    simpa [σ, smul_left_inj, smul_smul, hf, h_top, hs, hu] using h_rel 1 k (by omega)
  have h_zero : (Q w).coeff 0 = (-1) ^ (k + 1) * (w.q : ℂ) ^ (k + k.choose 2) * s (k + 1) := by
    simp [hQs, h_card, Nat.choose]
  have h_first : (Q w).coeff 1 = (-1) ^ k * (w.q : ℂ) ^ k.choose 2 * s k := by
    simp [hQs, h_card]
  have h_star : (Q (star w)).coeff k = -u 1 := by simp [hQu, h_card]
  rw [h_zero, h_first, h_star, ← h_one]
  ring

/-- Let f be an eigenform in rank n for the system Q of Hecke polynomials (`New.IsEigenform`), and
let r be an ℓ-adic Galois representation attached to Q. Then r satisfies
`New.Selmer.IsConjSelfDual`: it is continuous, has non-degenerate trace form, and is conjugate
self-dual on traces, tr r(cgc) = cyc(g)^{1−n} tr r(g⁻¹) for all g, with c complex conjugation and
cyc the cyclotomic character. -/
lemma New.Selmer.isConjSelfDual_of_attached {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {P : Parameters}
    {D : Data P} {n M : Type} [Fintype n] [DecidableEq n] {f : Gf D.E n → M → ℂ}
    {Q : FinPlace D.E → ℂ[X]} {r : GalRep ℓ D.E n} (h_eigen : IsEigenform f Q)
    (hr : Attached Q r) : IsConjSelfDual (card n) r := by
  -- With `card n = k + 1`, compare the coefficients of degree `0`, `1` and `k`, first for the
  -- Hecke polynomials at `w` and `star w`, then, in the limit, for characteristic polynomials.
  refine ⟨hr.continuous, hr.isTraceNondeg, fun g ↦ ?_⟩
  rcases h_card : card n with _ | k
  · -- In rank `0` both traces vanish.
    simp_all [card_eq_zero_iff]
  -- `conjGal` is a homeomorphism that carries Frobenius elements at `w` to Frobenius elements at
  -- `star w`, so `r`, read through `conjGal`, is attached to the system `w ↦ Q (star w)`.
  have h_open : Topology.IsOpenEmbedding (conjGal (E := D.E)) :=
    (Homeomorph.mk ⟨_, _, conjGal_conjGal, conjGal_conjGal⟩).isOpenEmbedding
  have h_conj : Attached (fun w : FinPlace D.E ↦ Q (star w)) r conjGal := by
    refine ⟨hr.continuous, hr.isTraceNondeg, h_open.isOpenMap, fun η hη ↦ ?_⟩
    refine (eventually_mostFrobenii_of_isOpenEmbedding h_open star
      (hr.eventually_norm_coeff_le hη)).mono fun y hy x hx ↦ ?_
    -- If `conjGal x` is Frobenius at `y.place`, then `x` is Frobenius at `star y.place`.
    let y' : FrobeniusDatum D.E :=
      ⟨star y.place, conjPlace y.valuationSubring, x, by simp [y.prime_q],
        y.isPlaceOver.conjPlace_star, by simpa [← hx] using y.isFrob_inv.conjPlace_conjGal⟩
    exact hy y' (by simp [y']) hx x rfl
  -- For most Frobenius elements `w` is prime to `ℓ`, so `cyclotomicInv` takes the value `w.q`, and
  -- `coeff_zero_mul_coeff_star` applies.
  have h_ev : ∀ᶠ y in mostFrobenii D.E, ιℓ ((Q y.place).coeff 0) * ιℓ ((Q (star y.place)).coeff k) =
      cyclotomicInv ℓ _ (PadicAlgCl ℓ) y.frob ^ k * ιℓ ((Q y.place).coeff 1) := by
    refine eventually_mostFrobenii
      (h_eigen.2.and <| (eventually_notMem_star_notMem ℓ ∅).and
        (star_injective.tendsto_cofinite h_eigen.2))
      fun y ⟨h_eig, ⟨_, _, hℓ⟩, h_eig'⟩ ↦ ?_
    have h_coeff := congrArg ιℓ
      (coeff_zero_mul_coeff_star h_eigen.1 h_card (h_eig y.prime_q) (h_eig' (by simp [y.prime_q])))
    simpa [cyclotomicInv_frob y hℓ] using h_coeff
  -- Along Frobenius elements tending to `g`, the coefficients tend to those of the characteristic
  -- polynomials.
  have h_lim : (r g).val.charpoly.coeff 0 * (r (conjGal g)).val.charpoly.coeff k =
      cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ k * (r g).val.charpoly.coeff 1 := by
    have h_left := h_conj.tendsto_charpoly_coeff (conjGal g) k
    rw [conjGal_conjGal] at h_left
    exact tendsto_nhds_unique_of_eventuallyEq ((hr.tendsto_charpoly_coeff g 0).mul h_left)
      ((tendsto_mostFrobeniiAt fun x : Gal(Ω/D.E) ↦ cyclotomicInv ℓ D.E (PadicAlgCl ℓ) x ^ k).mul
        (hr.tendsto_charpoly_coeff g 1))
      (h_ev.filter_mono inf_le_left)
  -- Up to sign these coefficients are `det (r g)`, the trace of `r (conjGal g)`, and `det (r g)`
  -- times the trace of `r g⁻¹`; the determinant cancels.
  have h_inv : (r g).val.charpoly =
      (-1) ^ card n * C (r g).val.det * (r g).val⁻¹.charpolyRev := by
    simpa using (r g⁻¹).val.charpoly_inv
  have h_zero : (r g).val.charpoly.coeff 0 = (-1) ^ (k + 1) * (r g).val.det := by
    simp [h_inv, h_card, coeff_zero_eq_eval_zero]
  have h_star : (r (conjGal g)).val.charpoly.coeff k = -(r (conjGal g)).val.trace := by
    simp [trace_eq_neg_charpoly_nextCoeff, nextCoeff, h_card]
  have h_first : (r g).val.charpoly.coeff 1 =
      (-1) ^ (k + 1) * (r g).val.det * -(r g⁻¹).val.trace := by
    rw [h_inv, h_card, ← C_1, ← C_neg, ← C_pow, ← C_mul, coeff_C_mul]
    simp
  rw [h_zero, h_star, h_first] at h_lim
  refine mul_left_cancel₀ (a := (-1) ^ (k + 1) * (r g).val.det)
    (by simp [GeneralLinearGroup.det_ne_zero]) ?_
  rw [add_tsub_cancel_right]
  linear_combination -h_lim

end ConjugateSelfDual

/-!
## Representations of a type under conjugate places, twists, and labelled eigenforms

How the property `New.Selmer.IsRepOfType` of an `ℓ`-adic Galois representation `R` arises and how it
is preserved.

* `New.Selmer.IsRepOfType.twist_avatar`: `IsRepOfType` is preserved, with shifted twist, jumps and
  labels, by twisting with the avatar of an algebraic Hecke character whose tame part is `1` off the
  chosen places.
-/

namespace New.Selmer

open NumberField IsCMField InfinitePlace Matrix Submodule Polynomial Fintype GaloisRep Period

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {P : Parameters} {D : Data P}
  {r n m : Type} [Fintype r] [DecidableEq r] [Fintype n] [Fintype m] [DecidableEq m]

omit [PadicIso ℓ] in
/-- If the trace form on the image of `R` is non-degenerate, so is that on the image of its dual
`R'`, `g ↦ (R g⁻¹)ᵀ`. -/
lemma isTraceNondeg_transpose_inv {R R' : GalRep ℓ D.E m} (h_nondeg : IsTraceNondeg R)
    (h_eq : ∀ g : AbsGal D, R' g = transposeGL (R g⁻¹)) : IsTraceNondeg R' := by
  intro x hx h_trace
  -- Transposition carries the span of the image of `R'` into that of `R`.
  have hx' : xᵀ ∈ span (PadicAlgCl ℓ) (Set.range fun g : AbsGal D ↦ (R g).val) :=
    span_mono (by simp [h_eq, -map_inv, Set.range_subset_iff])
      (apply_mem_span_image_of_mem_span (transposeLinearEquiv m m _ (PadicAlgCl ℓ)).toLinearMap hx)
  refine transpose_eq_zero.1 (h_nondeg _ hx' fun g ↦ ?_)
  simpa [h_eq, ← trace_transpose_mul x] using h_trace g⁻¹

/-- Composing a complex embedding `σ` with complex conjugation replaces each jump `u` of a weight
`κ` in rank `k` (`New.jumps`) by `k - 1 - u`. -/
lemma count_jumps_comp_star (κ : Weight D.E) (k : ℕ) (σ : D.E →+* ℂ) (u : ℤ) :
    (jumps κ k (σ.comp starRingAut.toRingHom)).count u =
      (jumps κ k σ).count (-u - -(k.pred : ℤ)) := by
  have h_conj : σ.comp starRingAut.toRingHom = ComplexEmbedding.conjugate σ :=
    Eq.symm (isConj_complexConj D.E σ)
  simp only [h_conj, jumps, Multiset.count_map, Nat.pred_eq_sub_one]
  congr! 2
  grind [Φ_mk_eq_or_star_eq, mk_conjugate_eq, Multiset.mem_range]

/-- Let `R` be conjugate dual with twist `1 - k` and of finite type at the conjugate `conjPlace A`
of the place `A`. Then (a) `R` is of finite type at `A`; (b) if `R` has the jumps of a weight `κ` in
rank `k` at the conjugate place, it has them at `A`; (c) a polynomial that kills an inertial `s` at
the conjugate place kills `conjGal s⁻¹` at `A`.

A case of the compatibility of Weil–Deligne representations and Hodge–Tate weights with duals and
conjugation (Fontaine). -/
theorem isFiniteTypeAt_and_hasJumpsAt_of_conjPlace {R : GalRep ℓ D.E m} {k : ℕ} {A : ClosurePlace}
    (h_dual : IsConjSelfDual k R) (h_fin : IsFiniteTypeAt R (conjPlace A)) :
    -- (a)
    IsFiniteTypeAt R A ∧
    -- (b)
    (∀ κ : Weight D.E, HasJumpsAt R (conjPlace A) (jumps κ k) → HasJumpsAt R A (jumps κ k)) ∧
    -- (c)
    ∀ s ∈ inertiaGroup Gal(Ω/D.E) (conjPlace A), ∀ Q : (PadicAlgCl ℓ)[X],
      PolyKillsAt R (conjPlace A) s Q → PolyKillsAt R A (conjGal s⁻¹) Q := by
  -- `R ∘ conjGal` is conjugate to the twisted dual `r'` of `R`, as both have a nondegenerate trace
  -- form and their traces agree. So it suffices to pass each local clause at the conjugate place
  -- from `R` to `r'`; above `ℓ` this uses the dot product, which pairs `r'` and `R` into a power
  -- of the cyclotomic character.
  let Rdual : GalRep ℓ D.E m := .mk' (fun g ↦ transposeGL (R g⁻¹)) (by simp [Units.ext_iff])
  let r' := twistByChar (cyclotomicCharIn _ Ω ℓ ^ k.pred)⁻¹ Rdual
  have h_nondeg : IsTraceNondeg r' :=
    (isTraceNondeg_transpose_inv (R' := Rdual) h_dual.nondeg fun g : AbsGal D ↦ rfl).twist _
  have h_normal : IsTraceNondeg (R.comp conjGal) :=
    h_dual.nondeg.comp conjGal ⟨fun _ _ _ ↦ ⟨_, conjGal_conjGal _⟩⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm : GL m (PadicAlgCl ℓ), ∀ g, (r' g).1 * Pm = Pm * (R (conjGal g)).1 :=
    h_nondeg.exists_conj_of_trace_eq _ (AlgHom.id (PadicAlgCl ℓ) (Matrix m m (PadicAlgCl ℓ)))
      h_normal.hasSemiprimeSpan
      (by simp [r', Rdual, h_dual.trace_conj, Units.smul_def, cyclotomicInv])
  -- The local clauses pass from `r'` at the conjugate place to `R` at `A`.
  obtain ⟨fin_of, jump_of, poly_of⟩ :
      (IsFiniteTypeAt r' (conjPlace A) → IsFiniteTypeAt R A) ∧
      (Pm.val * Pm.inv = 1 → ∀ {rel : ℕ → ℕ → Prop} {J : (D.E →+* ℂ) → Multiset ℤ},
        JumpsRelAt r' (conjPlace A) rel (fun σ : D.E →+* ℂ ↦ J (σ.comp starRingAut.toRingHom)) →
          JumpsRelAt R A rel J) ∧
      ∀ s ∈ Set.univ, ∀ {Q : (PadicAlgCl ℓ)[X]},
        PolyKillsAt r' (conjPlace A) s Q → PolyKillsAt R A (conjGal s) Q :=
    local_clauses_of_retract (A := A) cmConj starRingAut.toRingHom (by simp) (by simp [conjGal])
      (Homeomorph.mk ⟨_, _, conjGal_conjGal, conjGal_conjGal⟩).isOpenEmbedding Filter.univ_mem
      (fun g _ ↦ hPm g) Pm.inv_val
  -- Above `ℓ`, compare `r'` and `R` on the decomposition group through the pairing.
  let dot := dotProductEquiv (PadicAlgCl ℓ) m
  have h_pair [H : PadicPlaceEmbedding D.E (conjPlace A) ℓ]
      (g : decompGroup Gal(Ω/D.E) (conjPlace A)) (x y : m → PadicAlgCl ℓ) :
      dot (decompRep r' (conjPlace A) g x) (decompRep R (conjPlace A) g y) =
        (χ g ^ (-k.pred : ℤ)).1 • dot x y := by
    simp [dot, r', Rdual, H.cyclotomicGp_eq_cyclotomicChar, mulVec_transpose, ← dotProduct_mulVec,
      @Algebra.smul_def ℤ_[ℓ], Units.smul_def]
  have h_jump (H : PadicPlaceEmbedding D.E (conjPlace A) ℓ) (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ])
      (u : ℤ) :
      jump (decompRep r' (conjPlace A)) γ u = jump (decompRep R (conjPlace A)) γ (-u - -k.pred) :=
    jump_eq_of_pairing h_fin.2 dot _ h_pair
  have h_adm (H : PadicPlaceEmbedding D.E (conjPlace A) ℓ) :
      IsPotentiallyCrystalline (decompRep r' (conjPlace A)) ∧ ∀ {s Q}, IsWeilPair (H.toGp s) 0 →
        IsKilledBy (decompRep R (conjPlace A)) s 0 Q →
        IsKilledBy (decompRep r' (conjPlace A)) s⁻¹ 0 Q :=
    h_fin.2.of_pairing le_rfl _ dot h_pair
  refine ⟨fin_of ⟨fun hℓ ↦ ?_, @fun H ↦ (h_adm H).1⟩, fun κ h ↦ ?_, fun s hs Q h ↦ ?_⟩
  · -- Away from `ℓ` the cyclotomic character is trivial on inertia.
    filter_upwards [h_fin.1 hℓ] with s h_triv hs
    simp [r', Rdual, h_triv hs, cyclotomicChar_eq_one_of_mem_inertiaGroup ℓ hs hℓ, Units.ext_iff]
  · refine jump_of Pm.val_inv fun H γ τ hτ u ↦ ?_
    rw [h_jump H, ← h hτ]
    -- Conjugating the embedding replaces each jump `u` of the weight by `k - 1 - u`.
    exact count_jumps_comp_star κ k _ u
  · refine poly_of _ trivial ⟨fun hℓ ↦ ?_, @fun H _ n hn ↦ ?_⟩
    · -- Away from `ℓ`, `r' s⁻¹` is the transpose of `R s` for `s` in inertia.
      have h_transpose := congrArg transpose (h.1 hℓ)
      simpa [r', Rdual, cyclotomicChar_eq_one_of_mem_inertiaGroup ℓ hs hℓ, aeval_eq_sum_range,
        transpose_sum]
        using h_transpose
    · -- An inertial element has Weil degree `0`, so `n = 0`.
      cases (ℓ.pow_right_inj Fact.out).1
        (hn.eq_pow_of_isFrob (H.isWeilPair_zero_iff.2 (inv_mem hs)))
      apply (h_adm H).2 hn.inv (@h.2 H _ _ hn.inv)

/-- Let `φ : K →* L` be multiplicative and `u` a unit of `F`. The product of `X - φ x` over the
roots `x` of `p` in `K` divides `Q (φ u * X)`, where `Q` is the same product for the polynomial
whose roots are those of `p` times `u`. -/
lemma prod_aroots_dvd_prod_aroots_scaleRoots_comp {F K L : Type*} [Field F] [Field K] [Algebra F K]
    [CommRing L] (φ : K →* L) (p : F[X]) (u : Fˣ) :
    ((p.aroots K).map fun x : K ↦ X - C (φ x)).prod ∣
      (((p.scaleRoots u.val).aroots K).map fun x : K ↦ X - C (φ x)).prod.comp
        (C (φ (algebraMap F K u.val)) * X) := by
  have h_roots : (p.scaleRoots u.val).aroots K =
      (p.aroots K).map fun x : K ↦ algebraMap F K u.val * x := by
    obtain rfl | hp := eq_or_ne p 0
    · simp
    · rw [aroots, map_scaleRoots p u.val _ (by simpa using hp),
        roots_scaleRoots _ (u.isUnit.map (algebraMap F K)), aroots]
  rw [h_roots, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
  -- Factor by factor, `φ u * X - φ (u * x) = (X - φ x) * φ u`.
  refine Multiset.prod_dvd_prod_of_dvd _ _ fun x _ ↦ ⟨C (φ (algebraMap F K u.val)), ?_⟩
  simp only [Function.comp_apply, map_mul, sub_comp, mul_comp, X_comp, C_comp]
  ring

/-- Let the descent pair `O` with some polynomials `d` form a lift setting for `ϑ`, so that the
places `O.chosenPlace i` are chosen. Let `R` be a representation of a type: conjugate self-dual of
twist `1 - k`, with jumps `J` and level `S`, inertia at `O.chosenPlace i` acting through the roots
of a polynomial `c i` over the residue field. Let `a` be a character of `U(1)` of weight `e` whose
tame part `ψ` is `1` at every place that is not chosen (`D.IsChosen`). Twist `R` by the `ℓ`-adic
avatar of the algebraic Hecke character `ha.toAlgebraic k' j`,
`y ↦ a(y / ȳ) υ(y)^{-k'} |y|^{j - k'/2}` with `υ` the fixed splitting character. The result is a
representation of a type of level `S` and twist `1 - b`, where `(b - 1) + (2 * j - k') = k - 1` with
truncated subtractions `b - 1`, `k - 1`. Its jumps are shifted by minus the infinity type, and the
roots of `c i` are scaled by the unit of the residue field that names the character
`ψ (O.chosenPlace i)` (`New.charName`). -/
theorem IsRepOfType.twist_avatar {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} {R : GalRep ℓ D.E m} {k : ℕ}
    {S : Set (FinPlace D.E)} {J : (D.E →+* ℂ) → Multiset ℤ} {a : AutChar D.E}
    {e : InfinitePlace D.E → ℤ} {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} {b : ℕ}
    (hR : IsRepOfType O k J c S R) (ha : AutChar.HasWeight a e ψ) (k' j : ℤ)
    (hb : (b - 1 : ℕ) + (2 * j - k') = (k - 1 : ℕ))
    {d : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_setting : IsLiftSetting O d ϑ)
    (hψ_off : ∀ v : FinPlace D.E, ¬D.IsChosen v → ψ v = 1) :
    IsRepOfType O b
      (fun σ : D.E →+* ℂ ↦ (J σ).map fun u : ℤ ↦ u + -(ha.toAlgebraic k' j).infinityType σ)
      (fun i : O.ChosenIndex ↦
        (c i).scaleRoots
          (charName (faithfulChar (ResField (O.chosenPlace i))) (ψ (O.chosenPlace i))).val)
      S (twistByChar (ha.toAlgebraic k' j).avatar R) := by
  -- Let `μ` be the avatar of `θ`, and `μ₁` the same character read in `1 × 1` matrices. Each local
  -- clause passes to the twist `μ • R` from the clause for `R` and the clause for `μ₁`.
  let θ : AlgHeckeChar D.E := ha.toAlgebraic k' j
  let μ : Gal(Ω/D.E) →* (PadicAlgCl ℓ)ˣ := θ.avatar
  let μ₁ : GalRep ℓ D.E (Fin 1) := (GeneralLinearGroup.scalar (Fin 1)).comp μ
  have h_twist (g : Gal(Ω/D.E)) : (twistByChar μ R g).val = (μ g).val • (R g).val := rfl
  have h_dual : IsConjSelfDual b (twistByChar μ R) := by
    have h_cont : Continuous fun g : Gal(Ω/D.E) ↦ (μ g).val • (R g).val :=
      (Units.continuous_val.comp θ.continuous_avatar).smul
        (Units.continuous_val.comp hR.continuous)
    refine ⟨.of_coeHom_comp h_cont, hR.nondeg.twist μ, fun g ↦ ?_⟩
    -- The twist shifts the power of the cyclotomic character by `2 * j - k'`, as `hb` requires.
    have hμ_conj : μ (conjGal g) =
        cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ g ^ (2 * j - k') * (μ g)⁻¹ :=
      eq_mul_inv_of_mul_eq (avatar_conjGal_mul_avatar ha k' j g)
    have h_exp : 2 * j - k' = (k - 1 : ℕ) - (b - 1 : ℕ) := eq_sub_of_add_eq' hb
    have h_trace : (R (conjGal g)).val.trace =
        cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ (k - 1) * (R g⁻¹).val.trace := hR.trace_conj g
    simp [h_exp, h_trace, hμ_conj, zpow_sub₀, field, Units.smul_def, cyclotomicInv]
  refine { toIsConjSelfDual := h_dual, local_conditions v hv A hA := ?_, labelled i A := ?_ }
  · obtain ⟨hR_fin, hR_jumps, hR_good⟩ :
        IsFiniteTypeAt R A ∧ HasJumpsAt R A J ∧ (v ∉ placesAboveM D → IsGoodAt R A) :=
      hR.local_conditions v hv hA
    -- The avatar is of finite type at `A`, with one jump, minus the infinity type of `θ`.
    have h_compat : AvatarCompatAt v θ := avatarCompatAt_of_hasPrimitiveRoot5040 θ
    obtain ⟨hμ_fin : IsFiniteTypeAt μ₁ A,
        hμ_jumps : HasJumpsAt μ₁ A fun τ : D.E →+* ℂ ↦ {-θ.infinityType τ}, -⟩ := h_compat hA
    refine ⟨hR_fin.twist h_twist hμ_fin, hR_jumps.twist h_twist hμ_jumps, fun hv_off ↦ ?_⟩
    -- Off `p₀ p₁` neither `v` nor its conjugate is chosen, so `θ` is unramified at `v`.
    have hψ_v : ψ v = 1 := hψ_off v fun h_chosen ↦ hv_off h_chosen.mem_placesAboveM
    have hψ_star : ψ (star v) = 1 :=
      hψ_off (star v) fun h_chosen ↦ hv_off (star_mem_placesAboveM.1 h_chosen.mem_placesAboveM)
    have h_unr : CharUnramifiedAt θ.character v :=
      ha.charUnramifiedAt_toAlgebraic hψ_v hψ_star k' j
    obtain ⟨hμ_good : IsGoodAt μ₁ A, -⟩ := h_compat.isSphericalAbove_of_unramified h_unr hA
    exact (hR_good hv_off).twist h_twist hμ_good
  · -- Let `s` have tame exponent `y` at `A` over `w`, and let `u` be the label of `ψ w`.
    intro s y hy
    let w : FinPlace D.E := O.chosenPlace i
    let K : Type := AlgebraicClosure (ResField w)
    let T : MulChar K ℂ := faithfulChar (ResField w)
    let u : (ResField w)ˣ := charName T (ψ w)
    let φ : K →* PadicAlgCl ℓ := ιℓ.toMonoidHom.comp (T ^ y).toMonoidHom
    -- `s` acts on `μ` by `φ u`, and on `R` through the values of `φ` at the roots of `c i`.
    have hψ_star : ψ (star w) = 1 := hψ_off (star w) (h_setting.isChosen_chosenPlace i).not_star
    have hw_split : w.IsSplit := O.isConjApart_chosenPlace.star_ne i i
    have hμ_kill : PolyKillsAt μ₁ A s (X - C (φ (algebraMap (ResField w) K u.val))) := by
      simpa [μ₁, μ, θ, φ, u, T] using isLabelledAt_avatar ha k' j hψ_star hw_split hy
    have hR_kill : PolyKillsAt R A s (((c i).aroots K).map fun x : K ↦ X - C (φ x)).prod :=
      hR.labelled hy
    -- So it acts on `μ • R` through the values of `φ` at these roots times `u`.
    show PolyKillsAt (twistByChar μ R) A s
      ((((c i).scaleRoots u.val).aroots K).map fun x : K ↦ X - C (φ x)).prod
    exact (hR_kill.of_dvd (prod_aroots_dvd_prod_aroots_scaleRoots_comp φ (c i) u)).twist h_twist
      hμ_kill

/-- Let the descent pair `O` with some polynomials `d` form a lift setting for `ϑ`, so that the
places `O.chosenPlace i` are chosen. Let `f` be an eigenform of weight `κ` on the definite unitary
group of rank `card m`, and `R` attached to its Hecke polynomials `H`. Suppose that `f` is spherical
at every place that is off `S`, above `ℓ` or above `p₀ p₁`, except the chosen places of `O` and
their conjugates. Suppose also that the type of `f` at `O.chosenPlace i` is induced from the one
with label `c i`, a polynomial of degree `card r`, and trivial characters on blocks of sizes `t l`.
Then `R` is a representation of a type: conjugate self-dual of twist `1 - card m` and level `S`,
with the jumps of `κ`, inertia at `O.chosenPlace i` acting through the roots of
`c i * (X - 1) ^ (card m - card r)`. -/
theorem isRepOfType_of_hasProductLabel {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} {R : GalRep ℓ D.E m}
    {S : Set (FinPlace D.E)} {d : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}
    (h_setting : IsLiftSetting O d ϑ) {κ : Weight D.E}
    {f : Gf D.E m → WeylIndex m κ.1 → ℂ} {s : ℕ} {H : FinPlace D.E → ℂ[X]}
    (hf : f ∈ (stdSpace D.E m).forms κ) (h_eigen : IsEigenform f H) (hR : Attached H R)
    (h_spherical : ∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D),
      v ∉ (Set.range O.chosenPlace).conjClosure →
        f ∈ sphericalAt (rightRegular ℂ (Gf D.E m) (WeylIndex m κ.1 → ℂ)) v)
    {t : Fin s → ℕ}
    (h_prod : ∀ i : O.ChosenIndex,
      HasProductLabel f (O.isConjApart_chosenPlace.star_ne i i)
        (faithfulChar (ResField (O.chosenPlace i))) (card r) (c i) 1 t)
    [Nonempty m] :
    IsRepOfType O (card m) (jumps κ (card m))
      (fun i : O.ChosenIndex ↦ c i * (X - 1) ^ (card m - card r)) S R := by
  -- At the places over `O.chosenPlace i`: finite type, jumps, and the action of inertia through the
  -- label.
  have h_lab (i : O.ChosenIndex) {A : ClosurePlace} (hA : IsPlaceOver A (O.chosenPlace i)) :
      IsFiniteTypeAt R A ∧ HasJumpsAt R A (jumps κ (card m)) ∧
        IsLabelledAt A (faithfulChar (ResField (O.chosenPlace i))) (card r).factorial
          (PolyKillsAt R A)
          (c i * ∏ l : Fin s, (X - C (charName (faithfulChar (ResField (O.chosenPlace i)))
            (1 : MulChar (ResField (O.chosenPlace i)) ℂ)).val) ^ t l) :=
    hR.isLabelledAt hf h_eigen (h_prod i) hA
  refine ⟨⟨isConjSelfDual_of_attached h_eigen hR, fun v hv A hA ↦ ?_⟩, fun i A s a hs ↦ ?_⟩
  · obtain ⟨i, rfl⟩ | ⟨i, hi⟩ | hv' :
        v ∈ Set.range O.chosenPlace ∨
        star v ∈ Set.range O.chosenPlace ∨
        v ∉ (Set.range O.chosenPlace).conjClosure := by grind
    · -- At a chosen place, which lies above `p₀` or `p₁`, the label gives the local clauses.
      obtain ⟨h_fin, h_jump, -⟩ := h_lab i hA
      have h_above : O.chosenPlace i ∈ placesAboveM D :=
        (h_setting.isChosen_chosenPlace i).mem_placesAboveM
      exact ⟨h_fin, h_jump, fun hg ↦ (hg h_above).elim⟩
    · -- At the conjugate of a chosen place, `isFiniteTypeAt_and_hasJumpsAt_of_conjPlace` carries
      -- them over.
      have hA' : IsPlaceOver (conjPlace A) (O.chosenPlace i) := by
        simpa [hi] using hA.conjPlace_star
      obtain ⟨h_fin, h_jump, -⟩ := h_lab i hA'
      obtain ⟨h_fin', h_jump', -⟩ :=
        isFiniteTypeAt_and_hasJumpsAt_of_conjPlace (isConjSelfDual_of_attached h_eigen hR) h_fin
      have h_above : v ∈ placesAboveM D := by
        simpa [hi] using (h_setting.isChosen_chosenPlace i).mem_placesAboveM
      exact ⟨h_fin', h_jump' κ h_jump, fun hg ↦ (hg h_above).elim⟩
    · -- Elsewhere the form is spherical, and local-global compatibility `sphericalCompat_std`
      -- applies.
      obtain ⟨h_unr, h_jump, -⟩ :=
        (sphericalCompat_std v hf h_eigen).2 hR (h_spherical v hv hv') A hA
      exact ⟨(isGoodAt_iff.1 h_unr).1, h_jump, fun _ ↦ h_unr⟩
  · -- The completing characters are trivial, and their exponents add up to `card m - card r`.
    obtain ⟨-, -, h_kill⟩ := h_lab i hs.1
    obtain ⟨-, -, h_sum, -⟩ := h_prod i
    have h_label :
        c i * (X - 1) ^ (card m - card r) =
          c i * ∏ l, (X - C (charName (faithfulChar (ResField (O.chosenPlace i)))
            (1 : MulChar (ResField (O.chosenPlace i)) ℂ)).val) ^ t l := by
      simp [Finset.prod_pow_eq_pow_sum, ← h_sum]
    rw [h_label]
    exact h_kill hs

end New.Selmer

end

end GrhPort5

-- New.Congruences.GaloisRepresentations.RowsAndColumnsFromLabels
section GrhPort6

/-!
# Main summands and conjugate self-dual representations from type polynomials

Let `O` be a descent pair (`New.DescentPair`) with type polynomials `c` in a lift setting
(`New.Selmer.IsLiftSetting`). This file describes inertia on representations of a type for `O` and
on representations attached to its eigenforms.

* `New.Selmer.exists_inertiaGroup_isInertiaSpectrum`: inertia elements above the primes
  `D.levelPrime 0` and `D.levelPrime 1` are killed by polynomials whose roots are roots of unity of
  controlled order (`New.Selmer.IsInertiaSpectrum`).
* `New.Selmer.IsRepOfType.isMainSummandLike`: a representation of a type of rank `card r` and empty
  level, with jumps as in `New.Selmer.IsMainSummandWeights`, is a main summand
  (`New.Selmer.IsMainSummandLike`).
* `New.Selmer.isFiniteTypeAt_and_polyKillsAt_of_mem_conjClosure`: a representation attached to an
  eigenform of parahoric type at the auxiliary places (`New.Selmer.HasTwistParahoricType`) has no
  monodromy above `ϑ.Q` and its conjugates, and a quadratic polynomial kills inertia there.
* `New.Selmer.normalisedRep_quadratic_on_inertia`: its normalised representation satisfies the same
  quadratic relation on inertia above `ϑ.Q` and its conjugates.

Notions from other files:
* `New.Selmer.IsLiftSetting O c ϑ`: the places of `O` are the chosen places above `D.levelPrime 0`,
  `D.levelPrime 1` and those of `ϑ.Q`, its character is a power of `D.chiMLocal` times `ϑ.tamePart`,
  and `c` are type polynomials of degree `card r`.
* `New.Selmer.IsRepOfType O k J c S R`: `R` is a conjugate self-dual representation of given level
  (`New.Selmer.IsConjSelfDualOfLevel`: on traces `R^c ≅ R^∨(1 - k)`, with Hodge–Tate jumps `J` and
  local conditions off the level `S` and above `ℓ M`), and inertia at the chosen places acts through
  the roots of the type polynomials `c` over the residue fields.
* `New.ClosurePlace`: a place of the algebraic closure `Ω` of `ℚ`, that is, a valuation subring;
  `conjPlace A` is the complex conjugate place, and `AbsGal D` is `Gal(Ω/D.E)`.
* `New.Data.IsChosen`: a place of `D.E` is chosen if it divides `D.piM`, an integer whose product
  with its conjugate is `M = D.levelPrime 0 * D.levelPrime 1`.
* `New.GaloisRep.PolyKillsAt R A s P`: `P` kills `s` at the place `A`, that is, `P (R s) = 0` off
  `ℓ`, and an analogue for Weil pairs (`New.Period.IsKilledBy`) above `ℓ`.
* `New.Selmer.scaledTypePoly`: the scaled type polynomial, `c i` with its roots multiplied by the
  element of the residue field that names the character `(O.tamePart w)⁻¹`, `w = O.chosenPlace i`.
* `New.ellVal`: the `ℓ`-adic valuation with values in `[0, ∞]`.
* `New.Data.Twist`: a tame character (`New.Data.TameChar`) whose tame part is non-trivial at every
  place of its set `Q`.

## Relation to the literature

See `New.Congruences.GaloisRepresentations.RowsFromEigensystems` for related work.
-/

namespace New.Selmer

open Matrix Polynomial Fintype GaloisRep Fact IsAlgClosed

attribute [local instance low] Fintype.ofFinite
open Multiset hiding card
open scoped NumberField

variable {ℓ : ℕ} [hp : ThePrime ℓ] {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

/-- Let `x` be a root of unity in `ℚ̄_ℓ`. If `(x ^ a) ^ ℓ ^ u ≠ (x ^ b) ^ ℓ ^ u` for all `u`, then
`x ^ a - x ^ b` has norm `1`. -/
lemma norm_pow_sub_pow_eq_one {x : PadicAlgCl ℓ} (hx : IsOfFinOrder x) (a b : ℕ)
    (h_ne : ∀ u : ℕ, (x ^ a) ^ ℓ ^ u ≠ (x ^ b) ^ ℓ ^ u) : ‖x ^ a - x ^ b‖ = 1 := by
  -- Write the order of `x` as `ℓ ^ u * k` with `¬ℓ ∣ k`. The `ℓ ^ u`-th powers of `x ^ a` and
  -- `x ^ b` are distinct `k`-th roots of unity, so their difference has norm at least `‖k‖ ≥ 1`;
  -- and it is an integral multiple of `x ^ a - x ^ b`.
  obtain ⟨u, k, hk, h_ord⟩ := WfDvdMonoid.max_power_factor hx.orderOf_pos.ne' (out : ℓ.Prime)
  have h_root (c : ℕ) : ((x ^ c) ^ ℓ ^ u) ^ k = 1 := by
    rw [← pow_mul, ← h_ord, pow_right_comm, pow_orderOf_eq_one, one_pow]
  let z : NormedField.valuation.integer := ⟨x, hx.norm_eq_one.le⟩
  refine le_antisymm (z ^ a - z ^ b).prop ?_
  calc 1 ≤ ‖(k : PadicAlgCl ℓ)‖ := by
        simpa [← Padic.norm_natCast_lt_one_iff, ← PadicAlgCl.norm_extends] using hk
    _ ≤ ‖(x ^ a) ^ ℓ ^ u - (x ^ b) ^ ℓ ^ u‖ :=
      norm_natCast_le_norm_sub_of_pow_eq_one (h_root a) (h_root b) (h_ne u)
    _ ≤ ‖x ^ a - x ^ b‖ :=
      (Valuation.integer.integers _).le_of_dvd (sub_dvd_pow_sub_pow (z ^ a) (z ^ b) _)

/-- Let the matrix `Z` be killed by the polynomial with roots `μ`, where each member `y` of `μ` is
different from `1` and satisfies `y ^ (D.levelPrime i ^ d - 1) = 1` for some `1 ≤ d ≤ D.r`. Then the
`ℓ`-adic valuation of `det (Z - 1)` is at most `card r` times that of `D.chosenGroupOrder`. -/
lemma ellVal_det_sub_one_le_card_mul {i : Fin 2} {μ : Multiset (PadicAlgCl ℓ)}
    (hμ : ∀ y ∈ μ, y ≠ 1 ∧ ∃ d ∈ Set.Icc 1 D.r, y ^ (D.levelPrime i ^ d - 1) = 1)
    {Z : Matrix r r (PadicAlgCl ℓ)} (h_kill : aeval Z (μ.map (X - C ·)).prod = 0) :
    ellVal (Z - 1).det ≤ card r * padicValNat ℓ D.chosenGroupOrder := by
  -- Each eigenvalue `x` is a root of unity `≠ 1` of order dividing some `D.levelPrime i ^ d - 1`,
  -- so the valuation of `x - 1` is at most that of `D.levelPrime i ^ d - 1`.
  have h_root : ∀ x ∈ Z.charpoly.roots, ellVal (x - 1) ≤ padicValNat ℓ D.chosenGroupOrder := by
    intro x hx
    have hxμ : x ∈ μ := by simpa [eval_multiset_prod, sub_eq_zero] using
      isRoot_of_isRoot_charpoly h_kill (isRoot_of_mem_roots hx)
    obtain ⟨h_ne, d, ⟨hd_pos, hd_le⟩, hxd⟩ := hμ x hxμ
    have h_norm : ‖(D.levelPrime i ^ d - 1 : PadicAlgCl ℓ)‖ ≤ ‖x - 1‖ := by
      simpa [NeZero.pos] using norm_natCast_le_norm_sub_of_pow_eq_one hxd (one_pow _) h_ne
    exact (ellVal_le_ellVal h_norm).trans
      (ellVal_levelPrime_pow_sub_one_le D ℓ i ⟨hd_pos, hd_le.trans D.nat_le_of_hasLogBound⟩)
  have h_det : (Z - 1).det = (Z.charpoly.roots.map (· - 1)).prod := by
    simpa using (det_aeval_neg_eq_prod_roots Z (-X - 1) :)
  rw [h_det]
  calc _ ≤ ((Z.charpoly.roots.map (· - 1)).map ellVal).sum :=
        apply_prod_le_sum_map _ ellVal (by simp [ellVal]) fun _ _ ↦ ellVal_mul_le
    _ ≤ _ := sum_le_card_nsmul _ _ (by simpa only [forall_mem_map_iff] using h_root)
    _ = card r * padicValNat ℓ D.chosenGroupOrder := by simp [card_roots_eq_natDegree]

/-- Let `D` be the data of the construction with parameters `P`, so that `D.m` is the number of
lifts and `D.r` the rank of the target, and let `1 ≤ j ≤ D.m`, `1 ≤ t ≤ 4 * D.r + 2`. Let
`s = D.towerExp`
be the exponent with `2 ^ s = D.m ^ 22`. The number `P.q₂ s` is a multiple of `P.q₀ ^ s` and is the
order of the fixed residue field characters `D.chiMLocal` at the chosen places of `D.E` above the
level. It does not divide `j * t` times a power of `ℓ`. -/
lemma not_q₂_dvd_mul_pow_mul {j t : ℕ} (hj : j ∈ Set.Icc 1 D.m)
    (ht : t ∈ Set.Icc 1 (4 * D.r + 2)) (b : ℕ) : ¬P.q₂ D.towerExp ∣ j * (ℓ ^ b * t) := by
  -- For a prime `p ≠ ℓ` dividing `q₀` we would get `p ^ D.towerExp ∣ j * t`, but
  -- `0 < j * t < p ^ D.towerExp`.
  intro h_dvd
  -- one of the primes `2` and `5`, which divide `18480` and hence `q₀`
  obtain ⟨p, hpℓ, hp_prime, hp_dvd⟩ : ∃ p : ℕ, p ≠ ℓ ∧ p.Prime ∧ p ∣ P.q₀ := by
    by_cases h_two : 2 = ℓ
    · exact ⟨5, by omega, Nat.prime_five, Nat.dvd_trans (by norm_num) P.dvd_q₀⟩
    · exact ⟨2, h_two, Nat.prime_two, Nat.dvd_trans (by norm_num) P.dvd_q₀⟩
  have h_lt : j * t < p ^ D.towerExp :=
    calc j * t ≤ D.m * (4 * D.r + 2) := Nat.mul_le_mul hj.2 ht.2
      _ < 2 ^ D.towerExp := D.nat_lt_of_hasLogBound
      _ ≤ p ^ D.towerExp := Nat.pow_le_pow_left hp_prime.two_le _
  have h_pow_dvd : p ^ D.towerExp ∣ ℓ ^ b * (j * t) :=
    calc p ^ D.towerExp ∣ P.q₂ D.towerExp := by
          grw [hp_dvd.mul_right P.d, Parameters.q₂, ← le_self_add]
      _ ∣ j * (ℓ ^ b * t) := h_dvd
      _ = ℓ ^ b * (j * t) := mul_left_comm _ _ _
  exact Nat.not_dvd_of_pos_of_lt (mul_pos hj.1 ht.1) h_lt
    ((Nat.coprime_pow_primes D.towerExp b hp_prime out hpℓ).dvd_mul_left.1 h_pow_dvd)

variable [PadicIso ℓ]
  {O : DescentPair D.E r n} {ϑ : D.Twist}
  {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]}

variable (O c) in
/-- A multiset `μ` of possible eigenvalues of `s` at the place `A` of `Ω = ℚ̄`, common to all
representations `R` of a type of rank `card m` whose type polynomials are the scaled type
polynomials `scaledTypePoly O c i` times `(X - 1) ^ t`; the duality twist `k`, the jumps `J` and the
level `S` of `R` are arbitrary. It consists of `card r + t` roots of unity whose orders are bounded
through `p = D.levelPrime l`. On every such representation the polynomial with roots `μ` kills `s`
at `A`, and kills `conjGal s⁻¹` at the complex conjugate place `conjPlace A`. Here `conjGal` is
conjugation by complex conjugation, and off `ℓ` "`Q` kills `s`" (`PolyKillsAt`) means
`Q (R s) = 0`. -/
structure IsInertiaSpectrum (m : Type) [Fintype m] [DecidableEq m] (l : Fin 2) (A : ClosurePlace)
    (t : ℕ) (s : Gal(Ω/D.E)) (μ : Multiset (PadicAlgCl ℓ)) : Prop where
  /-- `μ` has `card r + t` members. -/
  card_eq : Multiset.card μ = card r + t
  /-- Each member of `μ` has order dividing `p ^ (card r)! - 1`, `p = D.levelPrime l`. -/
  pow_factorial_eq_one : ∀ y ∈ μ, y ^ (D.levelPrime l ^ (card r).factorial - 1) = 1
  /-- Each member of `μ` has order dividing `p ^ d - 1` for some `1 ≤ d ≤ D.r`. -/
  exists_pow_eq_one : ∀ y ∈ μ, ∃ d ∈ Set.Icc 1 D.r, y ^ (D.levelPrime l ^ d - 1) = 1
  /-- On every such representation, the polynomial with roots `μ` kills `s` at `A`. -/
  polyKillsAt {R : GalRep ℓ D.E m} {k : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace D.E)}
    (hR : IsRepOfType (m := m) O k J
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ t) S R) :
    PolyKillsAt R A s (μ.map fun y : PadicAlgCl ℓ ↦ X - C y).prod
  /-- On every such representation, the polynomial with roots `μ` kills `conjGal s⁻¹` at the
  conjugate place. -/
  polyKillsAt_conjPlace {R : GalRep ℓ D.E m} {k : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    {S : Set (FinPlace D.E)} (hR : IsRepOfType (m := m) O k J
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ t) S R) :
    PolyKillsAt R (conjPlace A) (conjGal s⁻¹) (μ.map fun y : PadicAlgCl ℓ ↦ X - C y).prod

/-- If `μ` is an inertia spectrum (`IsInertiaSpectrum`: a multiset of possible eigenvalues) of
`conjGal s⁻¹` at the conjugate place `conjPlace A`, then `μ` is also an inertia spectrum of `s` at
`A`. -/
lemma IsInertiaSpectrum.of_conjPlace {m : Type} [Fintype m] [DecidableEq m] {l : Fin 2}
    {A : ClosurePlace} {t : ℕ} {s : Gal(Ω/D.E)} {μ : Multiset (PadicAlgCl ℓ)}
    (hμ : IsInertiaSpectrum O c m l (conjPlace A) t (conjGal s⁻¹) μ) :
    IsInertiaSpectrum O c m l A t s μ :=
  { hμ with
    polyKillsAt hR := by simpa using hμ.polyKillsAt_conjPlace hR
    polyKillsAt_conjPlace hR := hμ.polyKillsAt hR }

/-- The eigenvalues of inertia at a chosen place. Let `O.chosenPlace i` divide `p = D.levelPrime l`,
and let `A` be a place of `Ω = ℚ̄` over it. Each `s` in inertia at `A` has a multiset `μ` of
`card r + t` roots of unity (`IsInertiaSpectrum`), each of order dividing `p ^ (card r)! - 1` and
some `p ^ d - 1`, `1 ≤ d ≤ D.r`, such that the polynomial with roots `μ` kills `s` at `A` and
`conjGal s⁻¹` at the conjugate place in every rank `card m` representation with type polynomials
`scaledTypePoly O c i * (X - 1) ^ t`. Moreover `1 ∉ μ` if `t = 0` and `s` is `hA.tameGenerator`, the
fixed generator of tame inertia at `A`. -/
lemma exists_isInertiaSpectrum_chosenPlace (m : Type) [Fintype m] [DecidableEq m]
    (hc : IsLiftSetting O c ϑ) {l : Fin 2} {i : O.ChosenIndex}
    (hv : (D.levelPrime l : 𝓞 D.E) ∈ (O.chosenPlace i).asIdeal) {A : ClosurePlace}
    (hA : IsPlaceOver A (O.chosenPlace i)) (t : ℕ) {s : Gal(Ω/D.E)}
    (hs : s ∈ inertiaGroup Gal(Ω/D.E) A) :
    ∃ μ : Multiset (PadicAlgCl ℓ),
      IsInertiaSpectrum O c m l A t s μ ∧ (t = 0 → s = hA.tameGenerator.val → 1 ∉ μ) := by
  -- `s` acts through the roots of the type polynomial raised to its tame exponent.
  have h_label : IsLabel (card r) (scaledTypePoly O c i) := (hc.isLabel i).scaleRoots _
  have hq : (O.chosenPlace i).q = D.levelPrime l := D.q_eq_levelPrime hv
  let K : Type := AlgebraicClosure (ResField (O.chosenPlace i))
  let T : MulChar K ℂ := faithfulChar _
  -- `a` is the tame exponent of `s`, prime to `q ^ (card r)! - 1` for the tame generator
  obtain ⟨a, h_tame, h_coprime⟩ := (GaloisRep.exists_isTameExponent T hA (card r)).2 s hs
  -- `μ` consists of the images under `ιℓ ∘ T ^ a` of the roots of the scaled type polynomial times
  -- `(X - 1) ^ t`
  let roots : Multiset K := (scaledTypePoly O c i * (X - 1) ^ t).aroots K
  let μ : Multiset (PadicAlgCl ℓ) := roots.map fun x ↦ ιℓ ((T ^ a) x)
  have h_roots (x : K) (hx : x ∈ roots) : aeval x (scaledTypePoly O c i) = 0 ∨ x = 1 ∧ t ≠ 0 := by
    simpa [sub_eq_zero] using (mem_aroots.1 hx).2
  -- every root is killed by `D.levelPrime l ^ (card r)! - 1` and by some `D.levelPrime l ^ d - 1`
  have h_order (x : K) (hx : x ∈ roots) : x ^ (D.levelPrime l ^ (card r).factorial - 1) = 1 ∧
      ∃ d ∈ Set.Icc 1 D.r, x ^ (D.levelPrime l ^ d - 1) = 1 := by
    obtain h_root | ⟨rfl, -⟩ := h_roots x hx
    · grw [← hq, ← hc.rank_le.1]
      exact h_label.root_pow_eq_one h_root
    · exact ⟨one_pow _, 1, ⟨le_rfl, D.nat_le_of_hasLogBound⟩, one_pow _⟩
  have h_image (x : K) (e : ℕ) (hx : x ^ e = 1) : ιℓ ((T ^ a) x) ^ e = 1 := by simp [← map_pow, hx]
  -- the polynomial of the type polynomials kills `s`
  have h_kill {R : GalRep ℓ D.E m} {k : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ} {S : Set (FinPlace D.E)}
      (hR : IsRepOfType (m := m) O k J (fun i ↦ scaledTypePoly O c i * (X - 1) ^ t) S R) :
      PolyKillsAt R A s (μ.map (X - C ·)).prod := by
    simpa [μ, Multiset.map_map, Function.comp_def] using hR.labelled h_tame
  refine ⟨μ,
    { card_eq := ?_
      pow_factorial_eq_one := forall_mem_map_iff.2 fun x hx ↦ h_image x _ (h_order x hx).1
      exists_pow_eq_one := forall_mem_map_iff.2 fun x hx ↦ ?_
      polyKillsAt := h_kill
      polyKillsAt_conjPlace := fun hR ↦ ?_ }, fun ht hs_gen h_one ↦ ?_⟩
  · obtain ⟨h_monic, -, h_deg, -⟩ := h_label
    simp [μ, roots, card_aroots_eq_natDegree, ← C_1,
      h_monic.natDegree_mul ((monic_X_sub_C 1).pow t), h_deg, -map_one]
  · obtain ⟨-, d, hd, h_pow_d⟩ := h_order x hx
    exact ⟨d, hd, h_image x _ h_pow_d⟩
  · -- duality carries the relation to the conjugate place
    have h_above : O.chosenPlace i ∈ placesAboveM D := ⟨l, hv⟩
    obtain ⟨h_fin, -⟩ := hR.local_conditions _ (by simp [h_above]) hA
    obtain ⟨-, -, h_dual⟩ := isFiniteTypeAt_and_hasJumpsAt_of_conjPlace hR.toIsConjSelfDual
      (A := conjPlace A) (by simpa using h_fin)
    exact h_dual s (by simpa) _ (by simpa using h_kill hR)
  · -- For the tame generator `a` is prime to the order of a root `x`, so `T x ^ a = 1` forces
    -- `x = 1`, which is not a root of the scaled type polynomial.
    obtain ⟨x, hx, hx_image⟩ : ∃ x ∈ roots, ιℓ ((T ^ a) x) = 1 := mem_map.1 h_one
    have hxa : x ^ a = 1 := by
      obtain rfl | ha := eq_or_ne a 0
      · exact pow_zero x
      · apply IsFaithfulMulChar.injective (T := T)
        simpa [← T.pow_apply' ha] using ιℓ.map_eq_one_iff.1 hx_image
    obtain rfl : x = 1 :=
      (pow_eq_one_iff_of_coprime (h_coprime hs_gen)).1 ⟨hxa, by simpa [hq] using (h_order x hx).1⟩
    exact hc.not_isRoot_scaledTypePoly i (by simpa [aeval_def, ht] using h_roots 1 hx)

/-- The eigenvalues of inertia above the two primes `D.levelPrime l` of the level. Let `v` be a
place of `D.E` dividing `p = D.levelPrime l` and `A` a place of `Ω = ℚ̄` over `v`. There is `γ` in
inertia at `A`, the fixed generator `hA.tameGenerator` of tame inertia if `v` is chosen, such that
each `s` in inertia has a multiset `μ` of `card r + t` possible eigenvalues (`IsInertiaSpectrum`),
with `1 ∉ μ` if `t = 0` and `s = γ`. These are roots of unity of order dividing `p ^ (card r)! - 1`
and some `p ^ d - 1`, `1 ≤ d ≤ D.r`, and the polynomial with roots `μ` kills `s` at `A`, and
`conjGal s⁻¹` at the conjugate place, in every rank `card m` representation whose type polynomials
are the `scaledTypePoly O c i` times `(X - 1) ^ t`. -/
lemma exists_inertiaGroup_isInertiaSpectrum (m : Type) [Fintype m] [DecidableEq m]
    (hc : IsLiftSetting O c ϑ)
    {l : Fin 2} {v : FinPlace D.E} (hv : (D.levelPrime l : 𝓞 D.E) ∈ v.asIdeal)
    {A : ClosurePlace} (hA : IsPlaceOver A v) (t : ℕ) :
    ∃ γ : inertiaGroup Gal(Ω/D.E) A,
      (D.IsChosen v → γ = hA.tameGenerator) ∧
      ∀ s ∈ inertiaGroup Gal(Ω/D.E) A, ∃ μ : Multiset (PadicAlgCl ℓ),
        IsInertiaSpectrum O c m l A t s μ ∧ (t = 0 → s = γ.val → 1 ∉ μ) := by
  -- The places above `D.levelPrime l` that are not chosen are the conjugates of chosen ones.
  wlog h_chosen : D.IsChosen v generalizing v A with at_chosen
  · obtain ⟨γ, -, hγ⟩ :=
      at_chosen (by simpa) hA.conjPlace_star ((D.isChosen_star_iff hv).2 h_chosen)
    use ⟨conjGal γ.val⁻¹, conjGal_mem_inertiaGroup_iff.1 (by simp)⟩, h_chosen.elim
    intro s hs
    obtain ⟨μ, hμ, h_one⟩ := hγ (conjGal s⁻¹) (inv_mem hs).conjPlace_conjGal
    exact ⟨μ, hμ.of_conjPlace, fun ht hs_eq ↦ h_one ht (by simp [hs_eq])⟩
  obtain ⟨i, rfl⟩ : ∃ i : O.ChosenIndex, O.chosenPlace i = v := by
    rw [hc.toLevelPlaces_eq]
    exact D.range_chosenPlace.ge h_chosen
  exact ⟨hA.tameGenerator, fun _ ↦ rfl, fun _ ↦ exists_isInertiaSpectrum_chosenPlace m hc hv hA t⟩

/-- Ramification of a representation of a type above `M = D.levelPrime 0 * D.levelPrime 1`. Let `R`
be a rank `card r` representation of a type (`IsRepOfType`) and empty level: conjugate self-dual of
weight `k` with Hodge–Tate jumps `J`, unramified off `ℓ M`, inertia at each `O.chosenPlace i` acting
through the roots of `scaledTypePoly O c i`. Let `A` lie over a place `v` that divides `M`
(`placesAboveM`) but not `ℓ`. Then `R` is trivial on the `N`-th powers of the inertia group of `A`
in `AbsGal D = Gal(Ω/D.E)` for some `N` that is a unit at `A`. For some `γ` in inertia, the fixed
tame generator if `v` is chosen, the `ℓ`-adic valuations of the determinants of `R γ - 1` and
`R (conjGal γ)⁻¹ - 1` are at most `card r` times that of `D.chosenGroupOrder`, the product of the
orders of `GL (D.r * D.t)` over the residue fields at the chosen places. Here `conjGal γ` is the
conjugate of `γ` by the chosen complex conjugation `cmConj` of `Ω`. -/
lemma IsRepOfType.exists_map_pow_eq_one_and_ellVal_det_le (hc : IsLiftSetting O c ϑ)
    {R : GalRep ℓ D.E r} {k : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    (hR : IsRepOfType (m := r) O k J (Selmer.scaledTypePoly O c) ∅ R) {v : FinPlace D.E}
    (hvM : v ∈ placesAboveM D) (hℓ : v ∉ placesDividing D.E ℓ) {A : ClosurePlace}
    (hA : IsPlaceOver A v) :
    ∃ (γ : inertiaGroup (AbsGal D) A) (N : ℕ),
      (D.IsChosen v → γ = hA.tameGenerator) ∧
      A.valuation (N : Ω) = 1 ∧
      (∀ s ∈ inertiaGroup (AbsGal D) A, R (s ^ N) = 1) ∧
      ellVal ((R γ).val - 1).det ≤ card r * padicValNat ℓ D.chosenGroupOrder ∧
      ellVal ((R (conjGal γ.val)⁻¹).val - 1).det ≤ card r * padicValNat ℓ D.chosenGroupOrder := by
  obtain ⟨l, hl⟩ : ∃ l : Fin 2, (D.levelPrime l : 𝓞 D.E) ∈ v.asIdeal := hvM
  have h_val : A.valuation ℓ = 1 := hA.valuation_natCast_eq_one_iff.mpr hℓ
  let N : ℕ := D.levelPrime l ^ (card r).factorial - 1
  have hR_zero : IsRepOfType (m := r) O k J
      (fun j ↦ Selmer.scaledTypePoly O c j * (X - 1) ^ 0) ∅ R := by simpa using hR
  -- `h_eigen s` gives a multiset `μ` containing the eigenvalues of `s` and of `(conjGal s)⁻¹`
  obtain ⟨γ, hγ, h_eigen⟩ := exists_inertiaGroup_isInertiaSpectrum (ℓ := ℓ) r hc hl hA 0
  refine ⟨γ, N, hγ, ?_, fun s hs ↦ ?_, ?_⟩
  · -- `D.levelPrime l` vanishes in the residue field, so `N` is `-1` there
    rw [hA.valuation_natCast_eq_one_iff]
    simp [N, ← algebraMap_ResField_eq_zero, ← D.q_eq_levelPrime hl, ← card_ResField, NeZero.pos,
      Nat.factorial_ne_zero]
  · -- the members of `μ` are roots of `X ^ N - 1`
    obtain ⟨μ, hμ, -⟩ := h_eigen s hs
    have h_pow : aeval (R s).val (X ^ N - 1 : (PadicAlgCl ℓ)[X]) = 0 :=
      (hR.local_conditions v (by simp) hA).1.aeval_eq_zero_of_roots h_val hs
        (hμ.polyKillsAt hR_zero) _
        (by simpa [eval_multiset_prod, sub_eq_zero] using hμ.pow_factorial_eq_one)
    simpa [Units.ext_iff, sub_eq_zero] using h_pow
  · -- both matrices are killed by the polynomial with roots `μ`
    obtain ⟨μ, hμ, h_one⟩ := h_eigen γ γ.prop
    have h_roots : ∀ y ∈ μ, y ≠ 1 ∧ ∃ d ∈ Set.Icc 1 D.r, y ^ (D.levelPrime l ^ d - 1) = 1 :=
      fun y hy ↦ ⟨ne_of_mem_of_not_mem hy (h_one rfl rfl), hμ.exists_pow_eq_one y hy⟩
    have h_val_conj : (conjPlace A).valuation ℓ = 1 := by
      simpa [hA.conjPlace_star.valuation_natCast_eq_one_iff]
    constructor
    · exact ellVal_det_sub_one_le_card_mul h_roots ((hμ.polyKillsAt hR_zero).1 h_val)
    · apply ellVal_det_sub_one_le_card_mul h_roots
      simpa using (hμ.polyKillsAt_conjPlace hR_zero).1 h_val_conj

variable (ℓ O c) in
/-- The roots of the scaled type polynomial `scaledTypePoly O c i`, taken in an algebraic closure of
the residue field of `O.chosenPlace i`, have the common `e`-th power `y`, of large order relative to
`j`. With `q` the order of the residue field, each root is fixed by the `q ^ card r`-th power, and
its Frobenius conjugates stay distinct after raising to powers of `ℓ`. -/
structure IsCommonRootPower (i : O.ChosenIndex) (j e : ℕ)
    (y : AlgebraicClosure (ResField (O.chosenPlace i))) : Prop where
  /-- Each root `ξ` has `ξ ^ e = y`. -/
  pow_eq : ∀ ξ ∈ (scaledTypePoly O c i).aroots (AlgebraicClosure (ResField (O.chosenPlace i))),
    ξ ^ e = y
  /-- Each root is fixed by the `q ^ card r`-th power. -/
  pow_q_pow_card_eq : ∀ ξ ∈ (scaledTypePoly O c i).aroots
    (AlgebraicClosure (ResField (O.chosenPlace i))), ξ ^ (O.chosenPlace i).q ^ card r = ξ
  /-- For each root `ξ` and each `u`, the powers `(ξ ^ q ^ a) ^ ℓ ^ u`, `a < card r`, are
  distinct. -/
  injOn_pow : ∀ ξ ∈ (scaledTypePoly O c i).aroots (AlgebraicClosure (ResField (O.chosenPlace i))),
    ∀ u : ℕ, (Set.Iio (card r)).InjOn fun a : ℕ ↦ (ξ ^ (O.chosenPlace i).q ^ a) ^ ℓ ^ u
  /-- If `y ^ x = 1` then `P.q₂ D.towerExp`, the order of `D.chiMLocal` at the chosen places,
  divides `j * x`. -/
  dvd_of_pow_eq_one (x : ℕ) (hx : y ^ x = 1) : P.q₂ D.towerExp ∣ j * x

omit [PadicIso ℓ] in
/-- Let `c` be a lift setting for the descent pair `O` and the twist `ϑ`, so that `c i` is a type
polynomial over the residue field, of order `q`, of the place `O.chosenPlace i` above the level, and
let `O.tamePart = D.chiMLocal ^ j * ϑ.tamePart`, where `D.chiMLocal` has order `N = P.q₂ D.towerExp`
at the chosen places (`P`: the parameters of the data `D`). Let `card r = D.r` and let `c i` be a
primitive polynomial: monic irreducible of degree `card r` with a root of order `q ^ card r - 1`.
Then the roots `ξ` of the scaled type polynomial `scaledTypePoly O c i` have a common `e`-th power
`y` such that, for every `x : ℕ`, `y ^ x = 1` forces `N ∣ j * x`; moreover (`IsCommonRootPower`)
`ξ ^ q ^ card r = ξ`, and for each `u` the powers `(ξ ^ q ^ a) ^ ℓ ^ u`, `a < card r`, are
distinct. -/
lemma IsLiftSetting.exists_isCommonRootPower_of_isPrimitivePolynomial (hc : IsLiftSetting O c ϑ)
    {i : O.ChosenIndex} (h_card : card r = D.r)
    (h_primitive : IsPrimitivePolynomial (card r) (c i)) {j : ℕ}
    (h_tamePart : O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart) :
    ∃ (e : ℕ) (y : AlgebraicClosure (ResField (O.chosenPlace i))),
      IsCommonRootPower ℓ O c i j e y := by
  -- A primitive polynomial stays primitive after normalisation; `y` is the product of its roots.
  have h_chosen : D.IsChosen (O.chosenPlace i) := hc.isChosen_chosenPlace i
  obtain ⟨l, hl⟩ : O.chosenPlace i ∈ placesAboveM D := h_chosen.mem_placesAboveM
  obtain ⟨r_exp, hr_exp⟩ := D.exists_r_eq_three_pow
  -- `q = D.levelPrime l`, so `q₂ ^ 2` divides `q - 1`; and so does `9`, as `3 ∣ 18480 ∣ q₀ ∣ q₂`
  have h_Mω_sq : P.q₂ D.towerExp ^ 2 ∣ Nat.card (ResField (O.chosenPlace i)) - 1 := by
    simpa only [card_ResField, D.q_eq_levelPrime hl] using D.dvd_levelPrime_sub_one l
  have h_nine : 3 ^ 2 ∣ Nat.card (ResField (O.chosenPlace i)) - 1 := by
    refine (pow_dvd_pow_of_dvd ?_ 2).trans h_Mω_sq
    exact dvd_pow ((Nat.dvd_trans (by norm_num) P.dvd_q₀).mul_right P.d) (by omega)
  have h_tamePart_pow : O.tamePart (O.chosenPlace i) ^ P.q₂ D.towerExp = 1 := by
    rw [h_tamePart, D.chiMLocal_zpow_mul_pow_eq_one j (ϑ.tamePart_eq_one_of_isChosen h_chosen)]
  have h_twisted : IsPrimitivePolynomial (card r) (Selmer.scaledTypePoly O c i) :=
    h_primitive.scaleRoots _ (charName_pow_eq_one (by simp [h_tamePart_pow])) h_Mω_sq
  let K : Type := AlgebraicClosure (ResField (O.chosenPlace i))
  let roots : Multiset K := (Selmer.scaledTypePoly O c i).aroots K
  obtain ⟨h_prod, e, h_pow⟩ :
      IsPrimitiveRoot roots.prod (Nat.card (ResField (O.chosenPlace i)) - 1) ∧
      ∃ e : ℕ, ∀ ξ ∈ roots, ξ ^ e = roots.prod :=
    h_twisted.isPrimitiveRoot_prod_aroots_and_exists_pow_eq
  obtain ⟨⟨-, -, h_deg, -⟩, h_irred, η, hη, hη_order⟩ := h_twisted
  refine ⟨e, roots.prod,
    { pow_eq := h_pow
      pow_q_pow_card_eq := fun ξ hξ ↦ ?_
      injOn_pow := fun ξ hξ u a ha b hb hab ↦ ?_
      dvd_of_pow_eq_one := fun x hx ↦ ?_ }⟩
  · -- the type polynomial is irreducible of degree `card r`
    rw [← card_ResField, root_pow_card_pow_eq_self_iff h_irred (mem_aroots.mp hξ).2, h_deg]
  · -- `ξ` is a Frobenius conjugate of the primitive root `η`; as `9 ∣ q - 1` and `card r` is a
    -- power of `3`, the conjugates of `η ^ ℓ ^ u` are distinct
    obtain ⟨d, -, rfl⟩ := exists_pow_card_pow_eq_of_root h_irred (mem_aroots.mp hξ).2 hη
    rw [h_card, hr_exp] at hη_order ha hb
    apply injOn_Iio_pow_card_pow_of_isPrimitiveRoot u h_nine hη_order hp.out ha hb
    have h_comm (q a : ℕ) : ((ξ ^ q ^ d) ^ ℓ ^ u) ^ q ^ a = ((ξ ^ q ^ a) ^ ℓ ^ u) ^ q ^ d := by ring
    simp only [h_comm, card_ResField, hab]
  · -- `y` has order `q - 1`, a multiple of `q₂ ^ 2`
    grw [dvd_pow_self (P.q₂ D.towerExp) two_ne_zero, h_Mω_sq, h_prod.dvd_of_pow_eq_one x hx]
    exact dvd_mul_left x j

omit hp [PadicIso ℓ] in
/-- Let `c` be a lift setting for the descent pair `O` and the twist `ϑ`, so that `c i` is a type
polynomial over the residue field, of order `q`, of the place `O.chosenPlace i` above the level, and
let `O.tamePart = D.chiMLocal ^ j * ϑ.tamePart`, where `D.chiMLocal` has order
`N = P.q₂ D.towerExp` at the chosen places (`P`: the parameters of the data `D`). Let `card r = 1`
and `c i = X - 1`, so that `scaledTypePoly O c i` has as only root `ξ` the element naming
`O.tamePart⁻¹`. Then some power `y = ξ ^ e` has the property that, for every `x : ℕ`, `y ^ x = 1`
forces `N ∣ j * x`; moreover (`IsCommonRootPower`) `ξ ^ q = ξ`, the remaining condition being
empty in rank `1`. -/
lemma IsLiftSetting.exists_isCommonRootPower_of_eq_X_sub_one (hc : IsLiftSetting O c ϑ)
    {i : O.ChosenIndex} (h_card : card r = 1) (h_eq : c i = X - 1) {j : ℕ}
    (h_tamePart : O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart) :
    ∃ (e : ℕ) (y : AlgebraicClosure (ResField (O.chosenPlace i))),
      IsCommonRootPower ℓ O c i j e y := by
  -- The only root is the name `z` of `ω⁻ʲ`, where the character
  -- `ω = D.chiMLocal (O.chosenPlace i)` has order `q₂`.
  have h_chosen : D.IsChosen (O.chosenPlace i) := hc.isChosen_chosenPlace i
  let K : Type := AlgebraicClosure (ResField (O.chosenPlace i))
  let z : (ResField (O.chosenPlace i))ˣ :=
    charName (faithfulChar (ResField (O.chosenPlace i))) (O.tamePart (O.chosenPlace i))⁻¹
  let y : K := algebraMap _ K z.val
  have h_scaled_eq : Selmer.scaledTypePoly O c i = X - C z.val := by
    rw [Selmer.scaledTypePoly, h_eq, ← C_1, X_sub_C_scaleRoots, one_mul]
  have h_root (ξ : K) (hξ : ξ ∈ (Selmer.scaledTypePoly O c i).aroots K) : ξ = y := by
    simpa [h_scaled_eq] using hξ
  refine ⟨1, y,
    { pow_eq := fun ξ hξ ↦ by rw [pow_one, h_root ξ hξ]
      pow_q_pow_card_eq := fun ξ hξ ↦ ?_
      injOn_pow := fun ξ hξ u a ha b hb _ ↦ ?_
      dvd_of_pow_eq_one := fun x hx ↦ ?_ }⟩
  · simp [h_root ξ hξ, h_card, y, ← card_ResField, ← map_pow, FiniteField.pow_card]
  · -- the only index below `card r = 1` is `0`
    rw [h_card, Set.mem_Iio] at ha hb
    omega
  · have hz : z ^ x = 1 := by simpa [y, K, ← map_pow, ← Units.val_pow_eq_pow_val] using hx
    have hω : O.tamePart (O.chosenPlace i) = D.chiMLocal (O.chosenPlace i) ^ j := by
      simp [h_tamePart, ϑ.toTameChar.tamePart_eq_one_of_isChosen h_chosen]
    rw [← D.orderOf_chiMLocal h_chosen, orderOf_dvd_iff_pow_eq_one, pow_mul, ← hω]
    simpa [z, ← map_pow, MulEquiv.map_eq_one_iff] using hz

omit [PadicIso ℓ] in
/-- Let `c` be a lift setting for the descent pair `O` and the twist `ϑ`, so that `c i` is a type
polynomial over the residue field, of order `q`, of the place `O.chosenPlace i` above the level, and
let `O.tamePart = D.chiMLocal ^ j * ϑ.tamePart`, where `D.chiMLocal` has order `N = P.q₂ D.towerExp`
at the chosen places (`P`: the parameters of the data `D`). Let `c i` be primitive with
`card r = D.r`, or `X - 1` with `card r = 1`. Then the roots `ξ` of `scaledTypePoly O c i` have a
common `e`-th power `y` such that, for every `x : ℕ`, `y ^ x = 1` forces `N ∣ j * x`; moreover
`ξ ^ q ^ card r = ξ`, and for each `u` the powers `(ξ ^ q ^ a) ^ ℓ ^ u`, `a < card r`, are
distinct. -/
lemma IsLiftSetting.exists_isCommonRootPower (hc : IsLiftSetting O c ϑ) {i : O.ChosenIndex}
    (h_primitive_or_one :
      (card r = D.r ∧ IsPrimitivePolynomial (card r) (c i)) ∨ (card r = 1 ∧ c i = X - 1))
    {j : ℕ} (h_tamePart : O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart) :
    ∃ (e : ℕ) (y : AlgebraicClosure (ResField (O.chosenPlace i))),
      IsCommonRootPower ℓ O c i j e y := by
  obtain ⟨h_card, h_primitive⟩ | ⟨h_card, h_eq⟩ := h_primitive_or_one
  · exact hc.exists_isCommonRootPower_of_isPrimitivePolynomial h_card h_primitive h_tamePart
  · exact hc.exists_isCommonRootPower_of_eq_X_sub_one h_card h_eq h_tamePart

/-- Let `c` be a lift setting for the descent pair `O` and the twist `ϑ`. Let `R` be a rank `card r`
representation of `AbsGal D = Gal(Ω/D.E)` over `ℚ̄_ℓ` of empty level whose inertia at each chosen
place acts through the roots of `scaledTypePoly O c i` (`IsRepOfType`), these being the roots of
`c i` times the element naming `O.tamePart⁻¹`. Let the place `A` of `Ω = ℚ̄` lie over
`O.chosenPlace i` and not over `ℓ`. There are `s` in inertia at `A` and an injective multiplicative
map `τ` from the algebraic closure of the residue field to `ℚ̄_ℓ` such that `R s` is killed by every
polynomial that vanishes on the images of the roots of the scaled type polynomial, and one image
`τ ξ`, a root of unity, is an eigenvalue of `R s`. -/
lemma IsRepOfType.exists_inertia_isRoot_charpoly (hc : IsLiftSetting O c ϑ) {R : GalRep ℓ D.E r}
    {k : ℕ} {J : (D.E →+* ℂ) → Multiset ℤ}
    (hR : IsRepOfType (m := r) O k J (Selmer.scaledTypePoly O c) ∅ R) {i : O.ChosenIndex}
    {A : ClosurePlace} (hA : IsPlaceOver A (O.chosenPlace i)) (h_val : A.valuation ℓ = 1) :
    ∃ (s : inertiaGroup (AbsGal D) A)
      (τ : AlgebraicClosure (ResField (O.chosenPlace i)) →* PadicAlgCl ℓ),
      Function.Injective τ ∧
      (∀ p : (PadicAlgCl ℓ)[X],
        (∀ η ∈ (Selmer.scaledTypePoly O c i).aroots (AlgebraicClosure (ResField (O.chosenPlace i))),
          p.IsRoot (τ η)) → aeval (R s).val p = 0) ∧
      ∃ ξ ∈ (Selmer.scaledTypePoly O c i).aroots (AlgebraicClosure (ResField (O.chosenPlace i))),
        (R s).val.charpoly.IsRoot (τ ξ) ∧ IsOfFinOrder (τ ξ) := by
  -- `s` has tame exponent `1`, and `τ` is the faithful character followed by `ιℓ`
  let K : Type := AlgebraicClosure (ResField (O.chosenPlace i))
  let T : MulChar K ℂ := faithfulChar _
  let τ : K →* PadicAlgCl ℓ := ιℓ.toMonoidHom.comp T
  let Z : Multiset K := (Selmer.scaledTypePoly O c i).aroots K
  obtain ⟨⟨s, hs⟩, -⟩ := GaloisRep.exists_isTameExponent T hA (card r)
  have h_poly : PolyKillsAt R A s (Z.map fun ξ ↦ X - C (τ ξ)).prod := by
    simpa [τ] using hR.labelled hs
  have h_root (x : PadicAlgCl ℓ) (hx : (Z.map fun ξ ↦ X - C (τ ξ)).prod.IsRoot x) :
      ∃ ξ ∈ Z, x = τ ξ := by
    simpa [eval_multiset_prod, sub_eq_zero] using hx
  refine ⟨s, τ, ιℓ.injective.comp IsFaithfulMulChar.injective, fun p hp_root ↦ ?_, ?_⟩
  · have h_fin : IsFiniteTypeAt R A := (hR.local_conditions _ (by simp) hA).1
    refine h_fin.aeval_eq_zero_of_roots h_val s.prop h_poly p fun x hx ↦ ?_
    obtain ⟨ξ, hξ, rfl⟩ := h_root x hx
    exact hp_root ξ hξ
  · obtain ⟨ζ, hζ⟩ := exists_root (R s).val.charpoly (by simp [hc.odd.1.pos.ne'])
    obtain ⟨ξ, hξ, rfl⟩ := h_root ζ (isRoot_of_isRoot_charpoly (h_poly.1 h_val) hζ)
    obtain ⟨h_pow, -⟩ := ((hc.isLabel i).scaleRoots _).root_pow_eq_one (mem_aroots'.1 hξ).2
    exact ⟨ξ, hξ, hζ, τ.isOfFinOrder
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, by simp [FinPlace.one_lt_q, NeZero.ne], h_pow⟩)⟩

omit [PadicIso ℓ] in
/-- Let `A` be a place of `Ω = ℚ̄`, not over `ℓ`, over the place `w` dividing `D.levelPrime l`, with
residue field of order `q`. Let the representation `R` of rank `card r` have finite type at `A` and
be trivial on the `N`-th powers of inertia, `N` a unit at `A`. Let `s` in inertia have
`R (s ^ q ^ card r) = R s` and an eigenvalue `ζ`, a root of unity, whose conjugates `ζ ^ q ^ a`,
`a < card r`, are pairwise incongruent. Then over all large coefficient rings the image of a lattice
in `R` spans all matrices and has a scalar matrix at an element of cyclotomic character
`D.levelPrime m ^ card r` for some `m`. -/
lemma eventually_span_eq_top_and_exists_scalar_of_tame_pair {R : GalRep ℓ D.E r} {l : Fin 2}
    {w : FinPlace D.E} (hlw : ↑(D.levelPrime l) ∈ w.asIdeal) {A : ClosurePlace}
    (hA : IsPlaceOver A w) (h_val : A.valuation ℓ = 1) (h_fin : IsFiniteTypeAt R A) {N : ℕ}
    (hN : A.valuation (N : Ω) = 1) (hRN : ∀ s ∈ inertiaGroup (AbsGal D) A, R (s ^ N) = 1)
    {s : inertiaGroup (AbsGal D) A} {ζ : PadicAlgCl ℓ} (h_ord : IsOfFinOrder ζ)
    (h_eigen : (R s).val.charpoly.IsRoot ζ) (h_fix : R (s ^ w.q ^ card r) = R s)
    (h_dist : ∀ a < card r, ∀ b < card r, a ≠ b → ‖ζ ^ w.q ^ a - ζ ^ w.q ^ b‖ = 1) :
    ∀ᶠ 𝒪 : CoeffRing ℓ in Filter.atTop, ∀ u : AbsGal D →* Matrix r r 𝒪,
      IsLatticeIn R u →
      Submodule.span 𝒪 (Set.range u) = ⊤ ∧
      ∃ (g : AbsGal D) (m : Fin 2) (α : ↑𝒪),
        (cyclotomicChar Ω ℓ g).val = D.levelPrime m ^ card r ∧ u g = α • 1 := by
  -- conjugation by a Frobenius `φ` raises `R s` to the `q`-th power
  obtain ⟨φ, hφ⟩ := hA.exists_isFrob (AbsGal D)
  have h_frob : R s ^ w.q = R (φ * s * φ⁻¹) :=
    ((hA.tame_inertia R (h_fin.1 h_val) hN (by simpa using hRN) s).2 w.q φ hφ).symm
  filter_upwards [CoeffRing.eventually_mem h_ord.norm_eq_one.le] with 𝒪 h_mem u hu
  -- the image of the lattice `u` spans all matrices over `𝒪`, and `φ ^ card r` acts by a scalar
  obtain ⟨h_span, α, hα⟩ :=
    hu.span_range_eq_top_of_map_pow_eq_map_conj (ζ := ⟨ζ, h_mem⟩) (φ := φ⁻¹) h_frob h_dist
      h_eigen h_fix
  refine ⟨h_span, φ ^ card r, l, α, ?_, by rwa [inv_inv] at hα⟩
  simp [hφ.cyclotomicChar_eq ℓ h_val, D.q_eq_levelPrime hlw]

/-- Let `c` be a lift setting for the descent pair `O` and the twist `ϑ`, and let
`M = D.levelPrime 0 * D.levelPrime 1`. Let `R` be a representation of a type of rank `card r` and
empty level: in particular `R^c ≅ R^∨(1 - k)` on traces, `R` has Hodge–Tate jumps `J` and is
unramified off `ℓ M`, and inertia at `O.chosenPlace i` acts through the roots of
`scaledTypePoly O c i`. Let `k` and `J` satisfy `IsMainSummandWeights`: `k ≤ D.t`; for one
`j ≤ D.m` each jump `u` has `D.gap / 4 ≤ |u| ≤ 2 D.m D.gap` or is within `D.t` of `-D.liftWeight j`
(of `D.liftWeight j` at embeddings outside the CM type); at most `card r * D.m / D.k` jumps at an
embedding have `|u| ≤ 2 D.halfGap ^ 2`, and at most `card r` at a conjugate pair are negative. Then
`R` is like a main summand (`IsMainSummandLike`): above `M` and off `ℓ`, inertia is killed by a
power prime to the place and, for some inertia element `γ`, `det (R γ - 1)` and
`det (R (conjGal γ)⁻¹ - 1)` have valuation at most `card r` times that of `D.chosenGroupOrder`; over
all large coefficient rings the image of a lattice spans all matrices and has a scalar at an element
of cyclotomic character `D.levelPrime m ^ card r`; and an inertia element above `M` acts by a scalar
`y` with `y ^ (ℓ ^ a * t) - 1` a unit for all `a` and `1 ≤ t ≤ 4 * card r + 2`. -/
lemma IsRepOfType.isMainSummandLike (hc : IsLiftSetting O c ϑ) {R : GalRep ℓ D.E r} {k : ℕ}
    {J : (D.E →+* ℂ) → Multiset ℤ} (hR : IsRepOfType (m := r) O k J (Selmer.scaledTypePoly O c) ∅ R)
    (hJ : IsMainSummandWeights D (card r) k J) : IsMainSummandLike D k J R := by
  -- Take a chosen place `w` not above `ℓ` whose type polynomial is primitive or `X - 1`, and `s` in
  -- inertia at `w` of tame exponent `1`; the eigenvalues of `R s` come from the roots of the scaled
  -- type polynomial, `R s` and a Frobenius generate all matrices, and a power of `s` acts by a
  -- scalar of large order.
  obtain ⟨l, hl⟩ : ∃ l : Fin 2, D.levelPrime l ≠ ℓ := D.levelPrime_injective.exists_ne ℓ
  obtain ⟨i, hli, h_primitive_or_one⟩ := hc.exists_primitive_or_one l
  obtain ⟨j, hj, h_tamePart⟩ :
      ∃ j ∈ Set.Icc 1 D.m, O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart :=
    hc.exists_tamePart_eq_chiMLocal_zpow_mul
  -- the roots of the scaled type polynomial have the common `e`-th power `y`, of large order
  obtain ⟨e, y, hy⟩ := hc.exists_isCommonRootPower (ℓ := ℓ) h_primitive_or_one h_tamePart
  let w : FinPlace D.E := O.chosenPlace i
  obtain ⟨A, hA⟩ : ∃ A : ClosurePlace, IsPlaceOver A w := ⟨_, w.isPlaceOver_placeOver⟩
  have hwℓ : w ∉ placesDividing D.E ℓ :=
    fun hw ↦ hl ((FinPlace.charP_quotient w hli).eq _ (FinPlace.charP_quotient w hw))
  have hwM : w ∈ placesAboveM D := ⟨l, hli⟩
  have h_val : A.valuation ℓ = 1 := hA.valuation_natCast_eq_one_iff.2 hwℓ
  -- `τ ξ` is an eigenvalue of `R s`
  obtain ⟨s, τ, hτ, h_kill, ξ, hξ, h_eigen, h_ord⟩ := hR.exists_inertia_isRoot_charpoly hc hA h_val
  have h_fin : IsFiniteTypeAt R A := (hR.local_conditions w (by simp) hA).1
  have h_fix : R (s ^ w.q ^ card r) = R s := by
    have h_aeval : aeval (R s).val (X ^ w.q ^ card r - X : (PadicAlgCl ℓ)[X]) = 0 := by
      refine h_kill _ fun η hη ↦ ?_
      rw [IsRoot, eval_sub, eval_X_pow, ← map_pow, hy.pow_q_pow_card_eq η hη, eval_X, sub_self]
    simpa [Units.ext_iff, sub_eq_zero] using h_aeval
  have h_dist (a : ℕ) (ha : a < card r) (b : ℕ) (hb : b < card r) (hab : a ≠ b) :
      ‖τ ξ ^ w.q ^ a - τ ξ ^ w.q ^ b‖ = 1 :=
    norm_pow_sub_pow_eq_one h_ord _ _ fun u hu ↦
      hab (hy.injOn_pow ξ hξ u ha hb (hτ (by simpa using hu)))
  obtain ⟨-, N, -, hN, hRN, -⟩ := hR.exists_map_pow_eq_one_and_ellVal_det_le hc hwM hwℓ hA
  have h_large := eventually_span_eq_top_and_exists_scalar_of_tame_pair hli hA h_val h_fin hN hRN
    h_ord h_eigen h_fix h_dist
  -- the scalar is `R (s ^ e) = τ y`, as `X ^ e - τ y` kills `R s`
  have h_scalar : (R ↑(s ^ e)).val = τ y • 1 := by
    have h_aeval : aeval (R s).val (X ^ e - C (τ y) : (PadicAlgCl ℓ)[X]) = 0 :=
      h_kill _ fun η hη ↦ by simp [← map_pow, hy.pow_eq η hη]
    simpa [Algebra.smul_def, sub_eq_zero] using h_aeval
  -- `y ^ (ℓ ^ a * t)` does not have `ℓ`-power order, as `q₂` does not divide `j * ℓ ^ b * t`
  have h_unit (a t : ℕ) (ht : t ∈ Set.Icc 1 (4 * card r + 2)) :
      ‖τ y ^ (ℓ ^ a * t) - 1‖ = 1 := by
    have ht_le : t ∈ Set.Icc 1 (4 * D.r + 2) := ⟨ht.1, by grw [ht.2, hc.rank_le.1]⟩
    have h_ne (u : ℕ) : y ^ (ℓ ^ (a + u) * t) ≠ 1 :=
      fun hu ↦ not_q₂_dvd_mul_pow_mul hj ht_le (a + u) (hy.dvd_of_pow_eq_one _ hu)
    have hτy : τ y = τ ξ ^ e := by rw [← map_pow, hy.pow_eq ξ hξ]
    have h_norm : ‖τ ξ ^ (e * ℓ ^ a * t) - τ ξ ^ 0‖ = 1 := by
      refine norm_pow_sub_pow_eq_one h_ord _ _ fun u hu ↦ h_ne u (hτ ?_)
      simpa [hτy, pow_mul, pow_add, pow_right_comm] using hu
    simpa [hτy, pow_mul] using h_norm
  have h_inertia : (↑(s ^ e) : AbsGal D) ∈
      inertiaAbove (placesAboveM D \ placesDividing D.E ℓ) :=
    ⟨w, ⟨hwM, hwℓ⟩, A, hA, (s ^ e).prop⟩
  exact
    { hR.toIsConjSelfDualOfLevel, hJ with
      inertia_above_M := fun v ⟨hvM, hvℓ⟩ B ↦
        hR.exists_map_pow_eq_one_and_ellVal_det_le hc hvM hvℓ
      span_eq_top := h_large.mono fun 𝒪 h𝒪 u hu ↦ (h𝒪 u hu).1
      exists_scalar_cyclotomicChar := h_large.mono fun 𝒪 h𝒪 u hu ↦ (h𝒪 u hu).2
      exists_scalar_inertia := ⟨↑(s ^ e), h_inertia, τ y, h_scalar, h_unit⟩ }

/-- Let `ϑ` be a twist, that is, a tame Hecke character with tame part `ϑ.tamePart` non-trivial on
its set of places `ϑ.Q`, and let `ϑ.invAvatar` be the `ℓ`-adic avatar of `ϑ⁻¹`, the Galois character
with values in `ℚ̄_ℓ` obtained through the fixed isomorphism `ιℓ : ℂ ≅ ℚ̄_ℓ`. Let `A` be a place of
`Ω = ℚ̄` not over `ℓ`, let `w` be a place in `ϑ.Q` different from its conjugate `star w`, with
residue field `k` of order `q`, and let `T = faithfulChar k` be the fixed injective character of the
algebraic closure of `k`. Let `s` have tame exponent `a` of level `f` at `A` over `w`: `s` is in
inertia, and `T` sends the residue of `s z / z` to `exp (2πi / (q ^ f - 1)) ^ a` for a
`(q ^ f - 1)`-th root `z` of a uniformiser. Then `ϑ.invAvatar` sends `s` to `ιℓ ((T ^ a) x⁻¹)`,
where `x` is the unit of `k` that corresponds to the character `ϑ.tamePart w` under the isomorphism
`charName T`. -/
lemma invAvatar_eq_of_isTameExponent {w : FinPlace D.E} (hw : w ∈ ϑ.Q) (h_split : star w ≠ w)
    {A : ClosurePlace} (h_val : A.valuation ℓ = 1) {s : AbsGal D} {f a : ℕ}
    (ha : IsTameExponent w A (faithfulChar (ResField w)) f s a) :
    ϑ.invAvatar (ℓ := ℓ) s = ιℓ ((faithfulChar (ResField w) ^ a)
      (algebraMap (ResField w) (AlgebraicClosure (ResField w))
        (charName (faithfulChar (ResField w)) (ϑ.tamePart w)).val)⁻¹) := by
  have h_star : ϑ.tamePart⁻¹ (star w) = 1 := by simp [ϑ.tamePart_eq_one _ (ϑ.star_notMem w hw)]
  -- the avatar, as a one-dimensional representation, is labelled by `X - x⁻¹` at `w`
  have h_kill : aeval
      ((GeneralLinearGroup.scalar (Fin 1)).comp
        (ϑ.hasWeight.inv.toAlgebraic 0 0).avatar s).val
      ((((X - C (charName (faithfulChar (ResField w)) (ϑ.tamePart⁻¹ w)).val).aroots
        (AlgebraicClosure (ResField w))).map fun x ↦
          X - C (ιℓ ((faithfulChar (ResField w) ^ a) x))).prod : (PadicAlgCl ℓ)[X]) = 0 :=
    (isLabelledAt_avatar (ℓ := ℓ) ϑ.hasWeight.inv 0 0 h_star h_split ha).1 h_val
  -- on `1 × 1` scalar matrices this says that the avatar takes the value `ιℓ ((T ^ a) x⁻¹)`
  simpa [algebraMap_eq_diagonal, funext_iff, Data.TameChar.invAvatar, sub_eq_zero] using h_kill

/-- Each place `O.twistPlace i` of the twist of the pair `O` differs from its conjugate. -/
lemma isSplit_twistPlace (O : DescentPair D.E r n) (i : O.TwistIndex) : (O.twistPlace i).IsSplit :=
  O.apart.star_ne (.inr i) (.inr i)

variable (O) in
/-- The function `f` on the finite adelic unitary group `Gf D.E n`, with values in the coordinates
`WeylIndex n O.columnCount → ℂ` of the Weyl module of weight `O.columnCount`, has the parahoric type
(`New.HasParahoricType`) of the pair `O` at `w = O.twistPlace i`, a place of the twist of `O`.
Block `0` is empty; block `1` is the complement of the range of the embedding `O.incl : r ↪ n`, with
the trivial character; block `2` is that range, with the character `(O.tamePart w)⁻¹`. So an
integral matrix at `w` whose reduction is block triangular multiplies `f` by `(O.tamePart w)⁻¹` of
the determinant of block `2` of the reduction. -/
def HasTwistParahoricType [DecidableEq n] (f : Gf D.E n → WeylIndex n O.columnCount → ℂ)
    (i : O.TwistIndex) : Prop :=
  HasParahoricType f (isSplit_twistPlace O i) (ρ := Empty) Function.Embedding.ofIsEmpty
    (fun a : n ↦ if a ∈ Set.range O.incl then 2 else 1) 1 ![1, (O.tamePart (O.twistPlace i))⁻¹]
    fun _ : GL Empty (ResField (O.twistPlace i)) ↦ f

omit [PadicIso ℓ] in
/-- If `ϑ.Q` is auxiliary (`IsAuxiliary`) for the places dividing `ℓ p₀ p₁ N` (`badPlaces D ℓ`),
then no place `w` of `ϑ.Q` or of its conjugate divides `ℓ`, that is, `ℓ ∉ w.asIdeal`. -/
lemma natCast_notMem_of_mem_conjClosure (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) {w : FinPlace D.E}
    (hwQ : w ∈ Set.conjClosure ϑ.Q) : (ℓ : 𝓞 D.E) ∉ w.asIdeal := by
  have h_bad {v : FinPlace D.E} (hv : v ∈ placesDividing D.E ℓ) : v ∉ ϑ.Q :=
    fun hvQ ↦ (hQ v hvQ).1 (placesDividing_union_subset_badPlaces D ℓ (.inl hv))
  exact fun hw ↦ hwQ.elim (h_bad hw) (h_bad (star_mem_placesDividing.2 hw))

/-- Let `c` be a lift setting (`IsLiftSetting`) for the descent pair `O` and `ϑ`: the places
`O.twistPlace i` are those of `ϑ.Q`, and `O.tamePart` agrees with `ϑ.tamePart` there. Let `ϑ.Q` be
auxiliary for the places dividing `ℓ * D.levelPrime 0 * D.levelPrime 1 * D.N` (`badPlaces D ℓ`): its
places have prime norm, and neither they nor their conjugates are bad. Let `R` be attached
(`Attached`) to the Hecke polynomials `H` of an eigenform `f`. Suppose that at each `O.twistPlace i`
the form `f` has the parahoric type of `O`: block triangular integral matrices act through
`O.tamePart⁻¹` of the determinant of the block indexed by `r`. Let `A` lie over a place `w` in
`Set.conjClosure ϑ.Q`. Then `R` has finite type at `A`. Also `(X - a s) (X - 1)` kills each `s` in
the inertia group of `A`, where `a = ϑ.invAvatar` is the `ℓ`-adic avatar of `ϑ⁻¹`. -/
lemma isFiniteTypeAt_and_polyKillsAt_of_mem_conjClosure [DecidableEq n] [Nonempty n]
    (hc : IsLiftSetting O c ϑ) (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q)
    {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} {H : FinPlace D.E → ℂ[X]}
    {R : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ)} (he : IsEigenform f.val H) (hR : Attached H R)
    (h_type : ∀ i : O.TwistIndex, HasTwistParahoricType O f.val i) {w : FinPlace D.E}
    (hwQ : w ∈ Set.conjClosure ϑ.Q) {A : ClosurePlace} (hA : IsPlaceOver A w) :
    IsFiniteTypeAt R A ∧
      ∀ s ∈ inertiaGroup (AbsGal D) A, PolyKillsAt R A s ((X - C (ϑ.invAvatar s)) * (X - 1)) := by
  -- At a place of `Q` inertia acts through `1` and the tame character of `ϑ.tamePart⁻¹`; duality
  -- carries both clauses to the conjugate places.
  wlog hw : w ∈ ϑ.Q generalizing w A with at_Q
  · have hw_star : star w ∈ ϑ.Q := hwQ.resolve_left hw
    obtain ⟨h_fin_conj, h_poly⟩ := at_Q (.inl hw_star) hA.conjPlace_star hw_star
    obtain ⟨h_fin, -, h_dual⟩ :=
      isFiniteTypeAt_and_hasJumpsAt_of_conjPlace (isConjSelfDual_of_attached he hR) h_fin_conj
    refine ⟨h_fin, fun s hs ↦ ?_⟩
    have hs_conj : conjGal s⁻¹ ∈ inertiaGroup (AbsGal D) (conjPlace A) := by simpa using hs
    have h_av : ϑ.invAvatar (ℓ := ℓ) (conjGal s⁻¹) = ϑ.invAvatar s := by
      simp [eq_inv_of_mul_eq_one_left (avatar_conjGal_mul_avatar _ 0 0 s), Data.TameChar.invAvatar]
    have h_kill : PolyKillsAt R (conjPlace A) (conjGal s⁻¹)
        ((X - C (ϑ.invAvatar s)) * (X - 1)) := by
      rw [← h_av]
      exact h_poly _ hs_conj
    simpa using h_dual _ hs_conj _ h_kill
  obtain ⟨i, rfl⟩ : ∃ i : O.TwistIndex, O.twistPlace i = w := by
    rw [hc.toLevelPlaces_eq]
    exact ⟨⟨w, hw⟩, rfl⟩
  let K : Type := AlgebraicClosure (ResField (O.twistPlace i))
  let T : MulChar K ℂ := faithfulChar _
  have h_val : A.valuation ℓ = 1 :=
    hA.valuation_natCast_eq_one_iff.2 (natCast_notMem_of_mem_conjClosure hQ hwQ)
  -- `D.chiMLocal` is trivial at `Q`, so there `O.tamePart = D.chiMLocal ^ j * ϑ.tamePart` is
  -- `ϑ.tamePart`
  have h_tamePart : O.tamePart (O.twistPlace i) = ϑ.tamePart (O.twistPlace i) := by
    obtain ⟨j, -, hj⟩ := hc.exists_tamePart_eq_chiMLocal_zpow_mul
    obtain ⟨-, h_not_chosen, -⟩ := D.normQ_mem_and_notMem_of_mem_Q _ hwQ
    simp [hj, D.chiMLocal_eq_one_of_not_isChosen h_not_chosen]
  have h_split : star (O.twistPlace i) ≠ O.twistPlace i := isSplit_twistPlace O i
  -- block `0` is empty, so its label is `1`, whose idempotent does not kill `f`
  obtain ⟨t, h_lab⟩ : ∃ t : Fin 2 → ℕ,
      HasProductLabel f.val h_split T (card Empty) 1 ![1, (ϑ.tamePart (O.twistPlace i))⁻¹] t := by
    have h_idem : (1 : Representation ℂ _ _).asAlgebraHom
        (labelIdem (k := ResField (O.twistPlace i)) Empty 1) f.val ≠ 0 := by
      simp [he.1, labelIdem, IsLabel, asAlgebraHom_eq_sum, Hall.evalGL]
    have h_lab := (h_type i).hasProductLabel 1 Function.injective_id h_idem
      (by simp [h_tamePart, ϑ.tamePart_ne_one, hw]) (by simp)
    exact ⟨_, by simpa only [scaleRoots_one, map_one, Units.val_one, h_tamePart] using h_lab⟩
  obtain ⟨h_fin, -, h_labelled⟩ := hR.isLabelledAt f.prop he h_lab hA
  refine ⟨h_fin, fun s hs ↦ ?_⟩
  -- with `a` the tame exponent of `s`, the roots of the label give the eigenvalues of `s`
  obtain ⟨a, ha, -⟩ := (GaloisRep.exists_isTameExponent T hA (card Empty)).2 s hs
  refine ⟨fun _ ↦ h_fin.aeval_eq_zero_of_roots h_val hs (h_labelled ha) _ ?_, fun {L} ↦ ?_⟩
  · -- the roots of the label are `1` and the name of `(ϑ.tamePart)⁻¹`, whose images are the roots
    -- of the quadratic
    rw [invAvatar_eq_of_isTameExponent hw h_split h_val ha]
    simp +contextual [or_imp, T, K, eval_multiset_prod, sub_eq_zero]
  · -- `A` is not above `ℓ`, so no embedding in `ℚ̄_ℓ` induces it
    obtain ⟨⟨h_comap, -⟩, -⟩ := L.inducesPlace
    rw [← h_comap] at h_val
    exact absurd h_val (valuation_comap_intQpBar_lt_one L.e).ne

/-- Let `c` be a lift setting (`IsLiftSetting`) for the descent pair `O` and the twist `ϑ`: the
places `O.twistPlace i` are those of `ϑ.Q`. Let `ϑ.Q` be auxiliary for the set `badPlaces D ℓ` of
places dividing `ℓ * D.M * D.N`: its places have prime norm, and they and their conjugates are not
bad. Let `f ≠ 0` have Hecke polynomial `H w` at almost all places `w` of prime norm (`IsEigenform`),
and the parahoric type of `O` at each `O.twistPlace i`: block triangular integral matrices act
through `O.tamePart⁻¹` of the determinant of the block indexed by `r`. Let `R` be attached to `H`:
for each `η > 0` and most Frobenius elements, the coefficients of the characteristic polynomial are
within `η` of those of `ιℓ (H w)`. Let `u = normalisedRep O R` be the twist of `R` by
`normalizingAvatar O`, the avatar of a Hecke character made from the inverse of the character
`O.charW` of the hermitian space of `O`. Then `(u g - a g) (u g - 1) = 0` for `g` in inertia above
`ϑ.Q` and its conjugates, where `a = ϑ.invAvatar` is the `ℓ`-adic avatar of `ϑ⁻¹`. -/
lemma normalisedRep_quadratic_on_inertia [DecidableEq n] [Nonempty n] (hc : IsLiftSetting O c ϑ)
    (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)}
    {H : FinPlace D.E → ℂ[X]} {R : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ)} (he : IsEigenform f.val H)
    (hR : Attached H R) (h_type : ∀ i : O.TwistIndex, HasTwistParahoricType O f.val i) :
    ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
      ((normalisedRep O R g).val - ϑ.invAvatar g • 1) * ((normalisedRep O R g).val - 1) = 0 := by
  -- On inertia away from `ℓ` the normalising character is trivial, so it is enough that
  -- `(X - ϑ.invAvatar s) * (X - 1)` kills `s` on `R`.
  rintro s ⟨w, hwQ, A, hA, hs⟩
  have hℓ : (ℓ : 𝓞 D.E) ∉ w.asIdeal := natCast_notMem_of_mem_conjClosure hQ hwQ
  obtain ⟨-, h_kill⟩ := isFiniteTypeAt_and_polyKillsAt_of_mem_conjClosure hc hQ he hR h_type hwQ hA
  have h_aeval : aeval (R s).val ((X - C (ϑ.invAvatar s)) * (X - 1) : (PadicAlgCl ℓ)[X]) = 0 :=
    (h_kill s hs).1 (hA.valuation_natCast_eq_one_iff.2 hℓ)
  simpa [Units.smul_def, normalizingAvatar_eq_of_isFrob_inv hA hℓ 0 (inv_mem hs), Algebra.smul_def]
    using h_aeval

end New.Selmer

end GrhPort6

-- Lib.ClassField.LocalDuality.CrystallineDuality
section GrhPort7

/-!
# Classes of Galois lattices, pairings and local duality for crystalline cocycles

The file studies classes of Galois lattices given by admissibility, allowed Hodge–Tate jumps and
polynomials that kill inertia. It shows how a class changes under twisted duals, tensor products and
jointly injective maps. It also defines pairings `Y × L → ℤ/p^m(1)` and the extensions of `O` by
`(Y ⊗ L)^∨(1)` that they give. At `ℓ`, it proves local duality statements for potentially
crystalline lattices: a perfect `ℤ_[ℓ]`-pairing of a lattice with its dual, the sizes of the
crystalline cocycles modulo `ℓ ^ m` and a divisibility of indices. Here Z_f denotes the crystalline
cocycles `New.Period.crysCocycles`.

## Main definitions and results

* `New.Lift.InClass`: the class of lattices given by admissibility, allowed jumps and polynomials
  that kill inertia.
* `New.Lift.Pairing`: an `O(1)`-valued form on `Y ⊗ L` whose coboundary is `p ^ m` times a
  crystalline cocycle.
* `New.Lift.cupOrthogonal`: the functions `Γ → L` whose cup products with crystalline cocycles of
  the lattices of a class are coboundaries.
* `New.Lift.dualDefect`: the length of the crystalline cocycles of `L` modulo those in
  `New.Lift.cupOrthogonal`.
* `New.Period.IsPotentiallyCrystalline.index_mul_index_dual`: the sizes of Z_f(L) and Z_f(L') modulo
  `ℓ ^ m`.
* `New.Period.IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal`: a divisibility of indices from
  local Tate duality, which bounds the cocycles of `L / ℓ ^ m` orthogonal to a subgroup of Z_f(L').

Notions from other files, for a representation `ρ` of `Γ` on an `O`-module `T`:
* `New.Period.IsAdmissible ρ F`: the elements of `Bmax ⊗ T` fixed by `F`-almost all `g` span
  `Bmax ⊗ T` over `Bmax`; `New.Period.nearOne Γ` is the pull-back to `Γ` of the neighbourhoods of
  `1` in `G_p`.
* `New.Period.IsPotentiallyCrystalline ρ`: `ρ` is admissible along `New.Period.nearOne Γ`.
* `New.Period.IsKilledBy ρ s m Q`: `ρ` is potentially crystalline and `Q` evaluated at the linear
  Frobenius `New.Period.linearFrob ρ s m` is zero.
* `New.Period.IsWeilPair s 0`: `s` lies in the inertia group of `G_p`.
* `New.Period.jump ρ γ u`: the multiplicity of the Hodge–Tate jump `u : ℤ` of `ρ` at the
  `ℤ_[p]`-algebra map `γ : O → ℂ_[p]`. It is the dimension over Q̄_p (zero if infinite) of the space
  of `γ`-semilinear maps f : T → ℂ_p with f(gx) = χ(g)^(−u)·g f(x) for g near 1.
* `New.Period.HasJumps ρ γ J`: for every integer `u`, the multiplicity `jump ρ γ u` equals the
  number of times `u` occurs in the multiset `J`.

## Relation to the literature

Known result: Local Tate duality in degree 1 as an upper bound for orthogonal cocycle groups. Only
an inequality is proved. The bound is proved by Kummer theory and dévissage when `Γ` acts by
elements of `ℓ`-power order. For a general finite module `M`,
`New.DiscreteModule.local_duality_card_dvd` gives only a divisibility, by descent from an open
subgroup `U` of index prime to `#M`. It takes as a hypothesis a largest orthogonal pair of cocycle
groups over `U`, and this file supplies that pair for the reductions of crystalline cocycles
(`h_orth`, `h_max` in `card_pairingAnnihilator_mul_card_dvd`). Perfectness of the duality and the
Euler characteristic formula are outside the scope of this file, and no result in it uses them.
Source: J.-P. Serre, Galois Cohomology (1997), II §5.2 Thm 2 and §5.7; J. S. Milne, Arithmetic
Duality Theorems (2nd ed. 2006), I 2.3, 2.8.

See also `Lib.PadicHodge.Crystalline.Regularity` and `Lib.PadicHodge.ArtinSchreierSequence`.
-/

noncomputable section

/-!
## Classes of Galois lattices under duals and tensor products; pairings

The group `Γ` acts on periods through the map `toGp : Γ → G_p` given by `[OverGp Γ p]`. The results
on twisted duals, tensor products and jointly injective maps assume that `O` is a domain, finite
over `ℤ_[p]`.
-/

namespace New.Lift

section

variable {p : ℕ} [ThePrime p] (O Γ : Type) [CommRing O] [Algebra ℤ_[p] O] [Group Γ]

/-- A finite free O-module, with compatible Z_p-module structure, together with an O-linear
representation of the group Γ on it. -/
structure GalLattice where
  /-- The underlying module `Λ`. -/
  (Carrier : Type)
  /-- `Λ` is an abelian group. -/
  [addCommGroup : AddCommGroup Carrier]
  /-- `Λ` is an `O`-module. -/
  [moduleO : Module O Carrier]
  /-- `Λ` is a `ℤ_p`-module. -/
  [moduleZp : Module ℤ_[p] Carrier]
  /-- The two module structures are compatible. -/
  [isScalarTower : IsScalarTower ℤ_[p] O Carrier]
  /-- `Λ` is free over `O`. -/
  [free : Module.Free O Carrier]
  /-- `Λ` is finitely generated over `O`. -/
  [module_finite : Module.Finite O Carrier]
  /-- The `O`-linear action of `Γ` on `Λ`. -/
  ρ : Representation O Γ Carrier

open Module Submodule Period GalLattice TensorProduct Polynomial AdjoinRoot IsWeilPair

attribute [instance] GalLattice.addCommGroup moduleO moduleZp GalLattice.isScalarTower free
  module_finite

/-- A lattice is read as its underlying type. -/
instance : CoeSort (GalLattice O Γ) Type := ⟨Carrier⟩

variable {O Γ} [OverGp Γ p]
  (F : Filter Γ) (K : Γ → O[X] → Prop) (U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ) (Y L : GalLattice O Γ)

/-- The twisted dual L^∨(1) = Hom_O(L, O(1)) of a lattice L, with Γ acting on O(1) through the
cyclotomic character. -/
abbrev GalLattice.tateDual : GalLattice O Γ := mk (L.Carrier →ₗ[O] O) (L.ρ.linHom (actionRep O O χ))

/-- The lattice `Y` lies in the class given by a filter `F` on `Γ`, a relation `K`, and finite sets
`U g` of integers for the `ℤ_[p]`-algebra maps `g : O → ℂ_[p]`. The periods of `Y` fixed by almost
all elements of `Γ` for the supremum of `F` and the filter 'near 1' span
(`New.Period.IsAdmissible`); every Hodge–Tate jump of `Y` at `g` lies in `U g`; and if `K s Q` holds
and `toGp s` is in inertia, the polynomial `Q` over `O` kills `s` on the periods of `Y`
(`New.Period.IsKilledBy`). For `K = ⊥` the last condition is empty. -/
def InClass : Prop :=
  IsAdmissible Y.ρ (nearOne Γ ⊔ F) ∧
  (∀ (g : O →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ), jump Y.ρ g u ≠ 0 → u ∈ U g) ∧
  ∀ (s : Γ) (Q : O[X]), K s Q → IsWeilPair (toGp s) 0 → IsKilledBy Y.ρ s 0 Q

section Projections

variable {F K U Y}

lemma InClass.isAdmissible (h : InClass F K U Y) : IsAdmissible Y.ρ (nearOne Γ ⊔ F) := h.left

/-- The jumps of a lattice in the class at the embedding `g` lie in `U g`. -/
lemma InClass.mem_of_jump_ne_zero (h : InClass F K U Y) ⦃g : O →ₐ[ℤ_[p]] ℂ_[p]⦄ ⦃u : ℤ⦄
    (hu : jump Y.ρ g u ≠ 0) : u ∈ U g := h.right.left g u hu

/-- If `K s Q` holds and `toGp s` is in inertia, then `Q` kills `s` on a lattice in the class. -/
lemma InClass.isKilledBy_of_isWeilPair (h : InClass F K U Y) ⦃s : Γ⦄ ⦃Q : O[X]⦄ (hK : K s Q)
    (hs : IsWeilPair (toGp s) 0) : IsKilledBy Y.ρ s 0 Q := h.right.right s Q hK hs

end Projections

/-- If the lattice `Y` lies in the class `InClass F K U`, then its representation `Y.ρ` is
potentially crystalline. Lying in the class means its periods are admissible, its Hodge–Tate jumps
lie in `U`, and it satisfies the killing condition `K`. -/
lemma InClass.isPotentiallyCrystalline (h : InClass F K U Y) : IsPotentiallyCrystalline Y.ρ :=
  h.isAdmissible.mono le_sup_left

/-- The tensor product Y ⊗_O L of two lattices, with the diagonal action of Γ. -/
abbrev GalLattice.tensor : GalLattice O Γ := mk (Y.Carrier ⊗[O] L.Carrier) (Y.ρ.tprod L.ρ)

/-- A pairing of Y and L modulo p^m, with m = `exponent`: an O-linear ψ = `integralForm` :
Y ⊗ L → O(1) with gψ − ψ = p^m c(g) for a crystalline cocycle c = `cocycle`, and a Z_p-linear
f = `toZp` : O → Z_p. -/
structure Pairing where
  /-- The exponent `m` of the modulus `p ^ m`. -/
  (exponent : ℕ)
  /-- An `O`-linear form `ψ : Y ⊗ L → O(1)`, an element of `Z = (Y.tensor L).tateDual`. -/
  integralForm : (Y.tensor L).tateDual.Carrier
  /-- A `ℤ_p`-linear map `f : O → ℤ_p`; the pairing is its composite with `ψ`, modulo `p ^ m`. -/
  (toZp : Dual ℤ_[p] O)
  /-- A crystalline cocycle `c` of `Z`; it defines an extension `Z ⊕ O` of `O` by `Z`. -/
  (cocycle : crysCocycles (tateDual (Y.tensor L)).ρ)
  /-- The coboundary of `ψ` is `p ^ m` times the cocycle. -/
  pow_smul_cocycle (g : Γ) :
    p ^ exponent • cocycle.val g = ρ (Y.tensor L).tateDual g integralForm - integralForm

variable {Y L} (P : Pairing Y L)

/-- The Z_p-bilinear pairing Y × L → Z_p/p^m sending (y, l) to f(ψ(y ⊗ l)) modulo p^m, for the
form ψ and the functional f: O → Z_p of P. -/
def Pairing.modPairing : Y.Carrier →ₗ[ℤ_[p]] L.Carrier →ₗ[ℤ_[p]] QuotSpan
  ((p : ℤ_[p]) ^ P.exponent) :=
  ((curry P.integralForm).restrictScalars₁₂ ℤ_[p] ℤ_[p]).compr₂
    (Qₗ := QuotSpan (p ^ P.exponent : ℤ_[p]))
      (mkQ (Ideal.span {(p : ℤ_[p]) ^ P.exponent}) ∘ₗ P.toZp)

/-- The cup product (g, h) ↦ b(a(g), g·c(h)) for b = `P.modPairing`, with Z/p^m(1) embedded in
Q̄_p^×, is the coboundary of a continuous cochain Γ → Q̄_p^×. -/
def Pairing.IsCupCoboundary [TopologicalSpace Γ] (a : Γ → Y.Carrier) (c : Γ → L.Carrier) : Prop :=
  (fun q : Γ × Γ ↦ zmodPowToUnits P.exponent (P.modPairing (a q.fst) (L.ρ q.fst (c q.snd)))) ∈
    B2 (unitsRep.comp toGp)

/-- The annihilator `L^{⊥𝒬}` of a class `𝒬` of lattices: the `O`-module of functions `c : Γ → L`
(not assumed to be cocycles) such that for every lattice `Y` in `𝒬`, every `m`, every pairing
`P : Y × L → ℤ/p^m(1)` (`New.Lift.Pairing`) and every crystalline cocycle `a` of `Y`
(`New.Period.crysCocycles`), the cup product of `a` and `c` under `P` is a coboundary
(`New.Lift.Pairing.IsCupCoboundary`). -/
def cupOrthogonal [TopologicalSpace Γ] (𝒬 : GalLattice O Γ → Prop) (L : GalLattice O Γ) :
    Submodule O (Γ → L.Carrier) where
  carrier := {c : Γ → L | ∀ (Y : GalLattice O Γ) (P : Pairing Y L), 𝒬 Y →
    ∀ a ∈ crysCocycles Y.ρ, P.IsCupCoboundary a c}
  add_mem' := by simp_all [← Pi.add_def, add_mem, Pairing.IsCupCoboundary]
  zero_mem' := by simp [← Pi.zero_def, Pairing.IsCupCoboundary]
  smul_mem' (o : O) c hc Y P hY a ha := by
    -- `integralForm` is a form on the tensor product over `O`, so the scalar moves from `c` to `a`
    simpa [Pairing.modPairing, Pairing.IsCupCoboundary] using hc Y P hY (o • a) (smul_mem _ o ha)

/-- The defect on the dual side: the length over `O`, not normalised, of the crystalline cocycles of
`L` modulo those in the annihilator `cupOrthogonal 𝒬 L` of the class `𝒬` under cup products. -/
def dualDefect [TopologicalSpace Γ] (𝒬 : GalLattice O Γ → Prop) (L : GalLattice O Γ) : ℕ∞ :=
  relLength (crysCocycles L.ρ) (cupOrthogonal 𝒬 L)

/-- The defect vanishes exactly when all crystalline cocycles of `L` are orthogonal to `𝒬`. -/
lemma dualDefect_eq_zero_iff [TopologicalSpace Γ] {𝒬 : GalLattice O Γ → Prop}
    {L : GalLattice O Γ} : dualDefect 𝒬 L = 0 ↔ crysCocycles L.ρ ≤ cupOrthogonal 𝒬 L :=
  relLength_eq_zero

/-- The power `p ^ e` carries every crystalline cocycle of `L` into the annihilator
`cupOrthogonal 𝒬 L` of the class `𝒬` under cup products. -/
def HasCupExponent [TopologicalSpace Γ] (𝒬 : GalLattice O Γ → Prop) (L : GalLattice O Γ) (e : ℕ) :
    Prop := ∀ x : Γ → L, x ∈ crysCocycles L.ρ → (p : O) ^ e • x ∈ cupOrthogonal 𝒬 L

/-- A larger power of `p` also carries the crystalline cocycles into `cupOrthogonal 𝒬 L`. -/
lemma HasCupExponent.mono [TopologicalSpace Γ] {𝒬 : GalLattice O Γ → Prop} {L : GalLattice O Γ}
    {e e' : ℕ} (h : HasCupExponent 𝒬 L e) (h_le : e ≤ e') : HasCupExponent 𝒬 L e' := by
  intro x hx
  rw [← Nat.sub_add_cancel h_le, pow_add, mul_smul]
  exact smul_mem _ _ (h x hx)

variable [Free ℤ_[p] O]

instance : Free ℤ_[p] L := .trans (S := O)

/-- The O-valued pairing ((λ, o), t) ↦ (p^m λ + oψ)(t) of the extension of O by (Y ⊗ L)^∨(1)
along the cocycle c of P with Y ⊗ L. -/
def Pairing.extensionForm : (Y.tensor L).tateDual.Carrier × O →ₗ[O] (Y.tensor L).tateDual.Carrier :=
  (p ^ P.exponent • LinearMap.id).coprod (.toSpanSingleton O (Y.tensor L).tateDual P.integralForm)

/-- The pairing β = `P.extensionForm` of the extension of O by (Y ⊗ L)^∨(1) with Y ⊗ L is
equivariant into the Tate twist: β(gx, gt) = χ(g)·β(x, t) for g in Γ, where `g` acts on the
extension (`extensionRep`) by (λ, o) ↦ (gλ + o·c(g), o), with χ the cyclotomic character. -/
lemma Pairing.extensionForm_equivariant (g : Γ) (x : (Y.tensor L).tateDual × O) (t : Y.tensor L) :
    P.extensionForm (extensionRep
        (LinearMap.toSpanSingleton O (crysCocycles (Y.tensor L).tateDual.ρ) P.cocycle) g x)
        (ρ (Y.tensor L) g t) = χ g • P.extensionForm x t := by
  -- `extensionForm x` is the form `p ^ m • x.1 + x.2 • integralForm`. By `P.pow_smul_cocycle`,
  -- `p ^ m • cocycle g = g integralForm - integralForm`, so `extensionForm` of the action on the
  -- extension is `g` applied to this form, and the dual action twists by `χ g`.
  simp [extensionForm, smul_comm (p ^ _), P.pow_smul_cocycle, -Representation.tprod_apply,
    smul_sub, -nsmul_eq_mul, extensionRep, Units.smul_def, add_assoc]

/-- Let `Y`, `L` be lattices over the `ℤ_[p]`-algebra `O` with an action of the group `Γ`. The
pairing `Y × L → ℤ_p / p ^ m` of `P` is equivariant into the Tate twist: `⟨g y, g l⟩ = χ(g) ⟨y, l⟩`,
with `χ` the cyclotomic character. -/
lemma Pairing.modPairing_rho (g : Γ) (y : Y) (l : L) :
    P.modPairing (Y.ρ g y) (L.ρ g l) = χ g • P.modPairing y l := by
  -- `extensionForm (0, 1) = ψ` and `extensionForm (g (0, 1)) = p ^ m • cocycle g + ψ` for
  -- `ψ = integralForm`. Apply `toZp` to the equivariance of `extensionForm` and reduce modulo
  -- `p ^ m`, which kills the term in `cocycle g`.
  have h_toZp : (P.toZp (P.integralForm (Y.ρ g y ⊗ₜ L.ρ g l)) : QuotSpan (p ^ P.exponent : ℤ_[p])) =
      (χ g • P.toZp (P.integralForm (y ⊗ₜ l)) : ℤ_[p]) := by
    simpa [extensionForm, Selmer.nsmul_quot_eq_zero, -nsmul_eq_mul, extensionRep] using
      congrArg (fun z ↦ (P.toZp z : QuotSpan (p ^ P.exponent : ℤ_[p])))
        (P.extensionForm_equivariant g (0, 1) (y ⊗ₜ l))
  simpa [Pairing.modPairing, Units.smul_def, Algebra.smul_def] using h_toZp

end

open Module Submodule Period GalLattice TensorProduct Polynomial AdjoinRoot IsWeilPair

variable {p : ℕ} [ThePrime p] {O Γ : Type} [CommRing O] [Algebra ℤ_[p] O] [Group Γ] [OverGp Γ p]
  {F : Filter Γ} {K : Γ → O[X] → Prop} {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ} {Y L : GalLattice O Γ}
  [Module.Finite ℤ_[p] O] {K' : Γ → O[X] → Prop}
  {U' : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ}

instance : Module.Finite ℤ_[p] L := .trans O _

/-- If every `g : Γ` acts on `L` by the scalar `χ g ^ c`, where `χ` is the cyclotomic character,
then `L` satisfies `InClass F ⊥ U` for every filter `F`, with `U` equal to `{-c}` at every embedding
`O → ℂ_[p]`. This means its periods are admissible, its only Hodge–Tate jump is `-c`, and the empty
relation `⊥` imposes no killing condition. -/
lemma InClass.of_cyclotomic_pow (c : ℤ) (h_action : ∀ (g : Γ) (x : L), L.ρ g x = χ g ^ c • x) :
    InClass F ⊥ (fun _ : O →ₐ[ℤ_[p]] ℂ_[p] ↦ {-c}) L := by
  refine ⟨isAdmissible_of_cyclotomicGp_zpow c h_action, fun g u hu ↦ ?_, nofun⟩
  rw [hasJumps_of_cyclotomicGp_zpow c h_action u, Multiset.count_ne_zero] at hu
  exact Finset.mem_singleton.2 (Multiset.eq_of_mem_replicate hu)

/-- Let `toGp` have open image and L be potentially crystalline. At each embedding γ, the
multiplicity of the jump u of the twisted dual L^∨(1) equals that of the jump −u − 1 of L. -/
lemma jump_tateDual (h : IsPotentiallyCrystalline L.ρ) (γ : O →ₐ[ℤ_[p]] ℂ_[p]) (u : ℤ) :
    jump (tateDual L).ρ γ u = jump L.ρ γ (-u - 1) :=
  jump_eq_of_pairing h 1 1 (by simp [Units.smul_def])

/-- A lattice `Y` with jointly injective equivariant `O`-linear maps to finitely many lattices of a
class lies in that class. -/
lemma InClass.of_jointly_injective [IsDomain O] {ι : Type*} [Fintype ι] {M : ι → GalLattice O Γ}
    (h : ∀ a : ι, InClass F K U (M a)) (f : ∀ a : ι, Y →ₗ[O] M a)
    (hf : ∀ (a : ι) (g : Γ) (x : Y), f a (Y.ρ g x) = (M a).ρ g (f a x))
    (h_inj : ∀ x : Y, (∀ a : ι, f a x = 0) → x = 0) : InClass F K U Y := by
  refine ⟨?_, fun g u hu ↦ ?_, fun s Q hK hs ↦ ?_⟩
  · exact .of_jointly_injective le_sup_left (fun a ↦ (h a).isAdmissible) (fun a ↦ f a)
      (fun a ↦ .of_forall (hf a)) h_inj
  · -- a jump of `Y` is a jump of some `M a`
    obtain ⟨a, ha⟩ : ∃ a : ι, jump (M a).ρ g u ≠ 0 :=
      exists_jump_of_jointly_injective (fun a ↦ (h a).isPotentiallyCrystalline) f hf h_inj hu
    exact (h a).mem_of_jump_ne_zero ha
  · -- `Q` kills `s` on every `M a`, hence on `Y`
    exact .of_jointly_injective hs (fun a ↦ (f a).restrictScalars ℤ_[p])
      (fun a ↦ .of_forall (hf a)) h_inj le_rfl (fun a ↦ (h a).isKilledBy_of_isWeilPair hK hs) map_id
        (by simp)

/-- The twisted dual `Hom(Y, O(1))` of a lattice of a class lies in the class with the same filter
`F`. Its jumps at `g` are among the `-u - 1` with `u ∈ U g`, and `Q` kills `s` on it if `K s⁻¹ Q`
holds and `toGp s` is in inertia. -/
lemma InClass.dual (h : InClass F K U Y) :
    InClass F (fun s : Γ ↦ K s⁻¹)
      (fun g : O →ₐ[ℤ_[p]] ℂ_[p] ↦ (U g).image fun u : ℤ ↦ -u - 1) Y.tateDual := by
  -- the evaluation pairing makes the dual admissible; what kills `s` on `Y` kills `s⁻¹` on it
  obtain ⟨h_adm, h_killed⟩ : IsAdmissible Y.tateDual.ρ (nearOne Γ ⊔ F) ∧
      ∀ (s : Γ) (Q : O[X]), IsWeilPair (toGp s) 0 → IsKilledBy Y.ρ s 0 Q →
        IsKilledBy Y.tateDual.ρ s⁻¹ 0 Q :=
    h.isAdmissible.of_pairing (σ := Y.tateDual.ρ) (by simp) 1 1 (by simp [Units.smul_def])
  refine ⟨h_adm, fun g u hu ↦ ?_, fun s Q hK hs ↦ ?_⟩
  · -- if `u` is a jump of the dual, then `-u - 1` is a jump of `Y`
    rw [jump_tateDual h.isPotentiallyCrystalline] at hu
    exact Finset.mem_image.2 ⟨-u - 1, h.mem_of_jump_ne_zero hu, by ring⟩
  · -- `Q` kills `s⁻¹` on `Y`, hence `s` on the dual
    simpa using h_killed s⁻¹ Q hs.inv (h.isKilledBy_of_isWeilPair hK hs.inv)

variable [IsDomain O]

/-- Let `O` be a domain, finite over `ℤ_[p]`. Let `Y` lie in the class `InClass F K U` and `L` in
`InClass F K' U'`, with the same filter `F`. Such a class says that the periods fixed by almost all
elements of `Γ` (for `F` and 'near 1') span, that every Hodge–Tate jump at `g` lies in `U g`, and
that `K s Q` with `toGp s` in inertia forces `Q` to kill `s`. Then `Y ⊗ L` lies in the class with
filter `F`, allowed jumps `U g + U' g` at `g`, and the empty relation `⊥`, so no killing condition.

This is a form of the additivity of Hodge–Tate weights in tensor products: an inclusion of sets of
weights, without multiplicities. -/
lemma InClass.tensor (h : InClass F K U Y) (h' : InClass F K' U' L) :
    InClass F ⊥ (fun g : O →ₐ[ℤ_[p]] ℂ_[p] ↦ (U g).image₂ (· + ·) (U' g)) (Y.tensor L) := by
  -- admissibility passes to `Y ⊗ L`, which the pure tensors span
  have h_adm : IsAdmissible (Y.tensor L).ρ (nearOne Γ ⊔ F) :=
    .of_bilinear ((mk O Y L).restrictScalars₁₂ ℤ_[p] ℤ_[p]) (fun _ _ _ ↦ rfl) h.isAdmissible
      h'.isAdmissible (mapOfCompatibleSMul_surjective O ℤ_[p] ℤ_[p] Y L)
  refine ⟨h_adm, fun g u hu ↦ ?_, nofun⟩
  -- If `P⁻¹`, `Q⁻¹` have Hodge–Tate rows for `Y`, `L` with jumps `k`, `l`, then their Kronecker
  -- product has Hodge–Tate rows for the tensor product with jumps `k a + l b`.
  obtain ⟨P, k, hPk, hk, -⟩ := h.isPotentiallyCrystalline.exists_isHodgeTateFrame (finBasis ..) g
  obtain ⟨Q, l, hQl, hl, -⟩ := h'.isPotentiallyCrystalline.exists_isHodgeTateFrame (finBasis ..) g
  have jumps : HasJumps (Y.tensor L).ρ g (Finset.univ.1.map (k · + l ·).uncurry) := by
    refine (hasJumps_of_rows ((finBasis O Y).tensorProduct (finBasis O L)) (kroneckerGL P⁻¹ Q⁻¹) _
      ?_).1
    filter_upwards [hPk, hQl] with x hPx hQx ⟨a, b⟩ ⟨a', b'⟩
    -- the row identity at `((a, b), (a', b'))` is the product of those for `P⁻¹` and for `Q⁻¹`
    simpa [Matrix.mul_apply, zpow_add, mul_smul, Finset.sum_mul_sum, Fintype.sum_prod_type,
      LinearMap.toMatrix_apply, mul_comm (_ : O), kroneckerGL, mul_mul_mul_comm] using
      congrArg₂ HMul.hMul (inv_mul_apply_of_isHodgeTateFrame hPx a a')
        (inv_mul_apply_of_isHodgeTateFrame hQx b b')
  -- so a jump is some `k a + l b`, where `k a` is a jump of `Y` and `l b` is a jump of `L`
  obtain ⟨a, b, rfl⟩ : ∃ a b, k a + l b = u := by simpa [jumps _] using hu
  exact Finset.mem_image₂_of_mem (h.mem_of_jump_ne_zero (by simp [hk _, -Fin.univ_val_map]))
    (h'.mem_of_jump_ne_zero (by simp [hl _, -Fin.univ_val_map]))

/-- Let `O` be a domain, finite over `ℤ_[p]`. Let `Y` lie in the class `InClass F K U` and `L` in
`InClass F K' U'`, with the same filter `F`. Such a class says that the periods fixed by almost all
of `Γ` (for `F` and 'near 1') span, that the Hodge–Tate jumps at `g` lie in `U g`, and that a
relation `K s Q` with `toGp s` in inertia forces `Q` to kill `s`. If `toGp s` is in inertia and `K`,
`K'` relate `s` to the images in `O[X]` of monic `q`, `r` over `ℤ_[p]`, then some monic `e` over
`ℤ_[p]` with degree at most `deg q * deg r` kills `(s⁻¹, 0)` on the twisted dual `(Y ⊗ L)^∨(1)`:
evaluated at the linear Frobenius of `s⁻¹`, it vanishes on `Bmax ⊗ (Y ⊗ L)^∨(1)`. -/
lemma exists_isKilledBy_tateDual_tensor (h : InClass F K U Y) (h' : InClass F K' U' L) {s : Γ}
    {q r : ℤ_[p][X]} (hs : IsWeilPair (toGp s) 0) (hq : Monic q) (hr : Monic r)
    (hKq : K s (q.map (algebraMap ℤ_[p] O))) (hKr : K' s (r.map (algebraMap ℤ_[p] O))) :
    ∃ e : ℤ_[p][X], Monic e ∧ e.natDegree ≤ q.natDegree * r.natDegree ∧
      IsKilledBy (tateDual (Y.tensor L)).ρ s⁻¹ 0 (e.map (algebraMap ℤ_[p] O)) := by
  -- Take the characteristic polynomial of multiplication by `x ⊗ x'` on
  -- `ℤ_p[x] / q ⊗ ℤ_p[x'] / r`. By Cayley–Hamilton it kills `s` on the tensor product, hence
  -- `s⁻¹` on the dual.
  obtain ⟨hY, killY⟩ := h.isKilledBy_of_isWeilPair hKq hs
  obtain ⟨hL, killL⟩ := h'.isKilledBy_of_isWeilPair hKr hs
  have hYL : IsPotentiallyCrystalline (Y.tensor L).ρ := (h.tensor h').isPotentiallyCrystalline
  let f := algEquivMatrix ((powerBasisAux' hq).tensorProduct (powerBasisAux' hr))
  let A := f (.mulLeft _ (root q ⊗ₜ root r))
  -- `Y ⊗ L` lies in the class whose killing condition is `IsKilledBy` itself; pass to the dual.
  have h_in : InClass F (fun s Q ↦ IsKilledBy (Y.tensor L).ρ s 0 Q)
      (fun g ↦ Finset.image₂ (· + ·) (U g) (U' g)) (Y.tensor L) :=
    ⟨(h.tensor h').isAdmissible, (h.tensor h').mem_of_jump_ne_zero, fun _ _ hQ _ ↦ hQ⟩
  refine ⟨A.charpoly, A.charpoly_monic, by
    simp, h_in.dual.isKilledBy_of_isWeilPair ⟨hYL, ?_⟩ hs.inv⟩
  -- Write `β` for `linearFrob _ s 0`. The maps attached to `s ^ n` respect the tensor product:
  -- `β_n a ⊗ β_n b = β_n (a ⊗ b)`, and `β_n = β ^ n` (`linearFrob_pow`).
  let B := (mk O Y L).restrictScalars₁₂ ℤ_[p] ℤ_[p]
  have frob_tensor n := linearFrob_baseChangePairing hL (hs.pow n) hY B (by tauto) hYL
  ext z
  refine z.inductionOn (fun a b ↦ ?_) (by simp_all [tmul_add])
  -- `Φ` sends `u(x) ⊗ v(x')` to `u(β) a ⊗ v(β) b`, read on remainders modulo `q`, `r` (these kill
  -- `β`); by `frob_tensor` it sends `(x ⊗ x') ^ n` to `β ^ n (a ⊗ b)`.
  let Φ : AdjoinRoot q ⊗[ℤ_[p]] AdjoinRoot r →ₗ[ℤ_[p]] Bmax ⊗[ℤ_[p]] (Y ⊗[O] L) :=
    TensorProduct.lift (((baseChangePairing B).restrictScalars₁₂ ..).compl₁₂
      ((aeval (linearFrob Y.ρ s 0)).toLinearMap.flip (1 ⊗ₜ a) ∘ₗ modByMonicHom hq)
      ((aeval (linearFrob L.ρ s 0)).toLinearMap.flip (1 ⊗ₜ b) ∘ₗ modByMonicHom hr))
  have cayley : Φ (f.symm (aeval A A.charpoly) 1) = 0 := by simp [A.aeval_self_charpoly]
  -- expanding the characteristic polynomial in powers of `A` turns `cayley` into the goal
  simp_all [Φ, coeffEnd, A, B, baseChangePairing, (Matrix.charpoly _).aeval_eq_sum_range,
    aeval_modByMonic_eq_self_of_root, eval₂_map, ← mk_X, -map_eq_zero, ← aeval_def, ← map_pow,
    aeval_X_pow, LinearMap.ext_iff, ← linearFrob_pow]

end New.Lift

/-!
## Perfect pairings and local duality for crystalline cocycles

`R` is the integer ring of a finite extension of `ℚ_ℓ`, and `Γ` maps by `𝒥.toGp` with open image to
the absolute Galois group of `ℚ_ℓ`. `L` and `L'` are potentially crystalline lattices. `b`
identifies `L'` equivariantly with the `ℤ_[ℓ]`-dual of `L`, twisted by the cyclotomic character `χ`.
-/

section CrystallineDuality

namespace New

open Period Lift Module LE Submodule Function crysCocycles NeZero AddSubgroup Multiset Topology Nat
  Algebra LinearMap IsDiscreteValuationRing PadicInt MulAction Equiv DFunLike IsLocalGalois Selmer

variable {ℓ : ℕ} [ThePrime ℓ] {R Γ : Type} [CommRing R] [PadicIntegerRing R ℓ] [Group Γ]
  {L L' : GalLattice R Γ}

/-- There is a `ℤ_[ℓ]`-linear form `f` on `R` such that `(φ, x) ↦ f (φ x)` is a perfect pairing
over `ℤ_[ℓ]` between the `R`-dual of the lattice `L` and `L`. -/
lemma Selmer.exists_perfect_pairing :
    ∃ f : Dual ℤ_[ℓ] R, Bijective ((restrictScalarsₗ ℤ_[ℓ] R L R ℤ_[ℓ]).compr₂ f) := by
  -- The `ℤ_[ℓ]`-dual `D` of `R` is a free `R`-module of rank one; take a generator for `f`.
  let D : Type := Dual ℤ_[ℓ] R
  let instModuleD : Module R D := compHom (R := Rᵈᵐᵃ) D (algebraMap R Rᵐᵒᵖ)
  have smul_apply (o : R) (y : D) (x : R) : (o • y) x = y (o * x) := rfl
  have h_tower : IsScalarTower ℤ_[ℓ] R D := ⟨by aesop⟩
  have h_finite : Module.Finite R D := Finite.right ℤ_[ℓ] R D
  -- a nonzero `o` divides a nonzero `k` of `ℤ_[ℓ]`, and `k` acts injectively on `D`
  have h_torsion_free : IsTorsionFree R D := ⟨fun o ho ↦ by
    obtain ⟨c, k, hk, hc⟩ : ∃ (c : R) (k : ℤ_[ℓ]), k ≠ 0 ∧ k • (1 : R) = o * c :=
      Algebra.IsAlgebraic.exists_smul_eq_mul ℤ_[ℓ] 1 ho.ne_zero
    exact .of_mul (a := c) fun y ↦ by simp [mul_comm, ← hc, hk]⟩
  have h_rank : finrank R D = finrank R R := by
    simpa [finrank_linearMap, finrank_pos.ne', D] using finrank_mul_finrank ℤ_[ℓ] R D
  let t : D ≃ₗ[R] R := .ofFinrankEq D R h_rank
  -- `ψ ↦ f ∘ ψ` has the inverse `l ↦ (x ↦ t (o ↦ l (o • x)))`
  let inv (l : L →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) : L →ₗ[R] R := t.toLinearMap ∘ₗ
    { toFun x := l ∘ₗ .smulRight LinearMap.id x
      map_add' := by simp [DFunLike.ext_iff, D]
      map_smul' := by simp [DFunLike.ext_iff, D, smul_apply, smul_smul, mul_comm, -smul_eq_mul] }
  -- `t.symm o` is `o` times the generator `t.symm 1`
  have h_gen (o x : R) : t.symm o x = t.symm 1 (o * x) := by simp [← smul_apply, ← map_smul]
  refine ⟨t.symm 1, bijective_iff_has_inverse.2 ⟨inv, fun ψ ↦ ?_, fun l ↦ LinearMap.ext fun x ↦ ?_⟩⟩
  · simp [inv, D, ← t.eq_symm_apply, DFunLike.ext_iff, h_gen (ψ _), mul_comm]
  · simpa [inv, D] using (h_gen (t (l ∘ₗ .smulRight LinearMap.id x)) 1).symm

/-- The crystalline cocycles Z_f(L), Z_f(L') (`crysCocycles`) of two potentially crystalline
lattices in duality `b` have complementary sizes: the orders of Z_f(L) / ℓᵐ Z_f(L) and Z_f(L') / ℓᵐ
Z_f(L') multiply to `(ℓ ^ m) ^ (d (n + 2))`. Here `d` is the rank of `L` over `ℤ_[ℓ]`, and `n` is
the index of the image of `𝒥.toGp`.

The proof uses only the duality of Hodge–Tate jumps (`jump_eq_of_pairing`) and the rank formula
`crysCocycles.finrank_eq`. Classically the same count follows from Bloch–Kato duality for
crystalline classes and Tate's Euler characteristic formula, but neither is used here; only the
product of the orders is stated, not mutual annihilation. -/
lemma Period.IsPotentiallyCrystalline.index_mul_index_dual [𝒥 : OverGp Γ ℓ]
    (hL : IsPotentiallyCrystalline L.ρ)
    (hL' : IsPotentiallyCrystalline L'.ρ) (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y) (m : ℕ) :
    (pPowMultiples (crysCocycles L.ρ) m).index * (pPowMultiples (crysCocycles L'.ρ) m).index =
      ((ℓ ^ m) ^ finrank ℤ_[ℓ] L) ^ (2 + 𝒥.toGp.range.index) := by
  -- The jumps of `L'` are the `-u - 1` for the jumps `u` of `L`, so the numbers of negative jumps
  -- of the two lattices add up to the rank `d`. By `crysCocycles.finrank_eq` the ranks of the two
  -- modules of cocycles add up to `2 d + n d`, with `n` the index of the image of `toGp`.
  obtain ⟨J, hJ_card, hJ⟩ : ∃ J : Multiset ℤ, J.card = finrank ℤ_[ℓ] L ∧
      HasJumps (overZp L.ρ) (ofId ℤ_[ℓ] ℂ_[ℓ]) J :=
    hL.exists_hasJumps (ρ := overZp _) (ofId ℤ_[ℓ] ℂ_[ℓ])
  have hJ' : HasJumps (overZp L'.ρ) (ofId ℤ_[ℓ] ℂ_[ℓ]) (J.map fun u ↦ -u - 1) := by
    intro u
    have h_inj : Injective fun u : ℤ ↦ -u - 1 := fun u₁ u₂ h_eq ↦ by lia
    have h_dual : jump (overZp L'.ρ) (ofId ℤ_[ℓ] ℂ_[ℓ]) u =
        jump (overZp L.ρ) (ofId ℤ_[ℓ] ℂ_[ℓ]) (-u - 1) :=
      jump_eq_of_pairing (ρ := overZp _) hL b 1 (by simpa [Units.smul_def] using hb)
    simpa [← J.count_map_eq_count' (fun u ↦ -u - 1) h_inj] using h_dual.trans (hJ _)
  have h_count : J.countP (· < 0) + (J.map fun u ↦ -u - 1).countP (· < 0) = finrank ℤ_[ℓ] L := by
    grind [countP_map, countP_eq_card_filter, card_eq_countP_add_countP]
  obtain ⟨h_fin, h_rank⟩ : Module.Finite ℤ_[ℓ] (crysCocycles L.ρ) ∧
      finrank ℤ_[ℓ] (crysCocycles L.ρ) =
        finrank ℤ_[ℓ] L + 𝒥.toGp.range.index * J.countP (· < 0) :=
    finrank_eq hL hJ
  obtain ⟨h_fin', h_rank'⟩ : Module.Finite ℤ_[ℓ] (crysCocycles L'.ρ) ∧
      finrank ℤ_[ℓ] (crysCocycles L'.ρ) =
        finrank ℤ_[ℓ] L' + 𝒥.toGp.range.index * (J.map fun u ↦ -u - 1).countP (· < 0) :=
    finrank_eq hL' hJ'
  have h_sum : finrank ℤ_[ℓ] (crysCocycles L.ρ) + finrank ℤ_[ℓ] (crysCocycles L'.ρ) =
      finrank ℤ_[ℓ] L * (2 + 𝒥.toGp.range.index) := by
    grind [b.finrank_eq, finrank_linearMap_self]
  -- Each index is `ℓᵐ` to the power of the rank.
  simp [← pow_add, ← pow_mul, ← mul_add, h_sum, mul_assoc]

/-- The pairing `b` reduced modulo `ℓᵐ` gives a map from `L'` onto the dual `Hom(V, Q̄_ℓ^×)` of
`V = L / ℓᵐ L`, with kernel `ℓᵐ L'`. -/
lemma Period.exists_dual_reduction (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L) {m : ℕ} {V : Type}
    [AddCommGroup V] [Finite V] {q : L →+ V} (hq_surj : Surjective q)
    (hq_ker : q.ker = pPowMultiples L m) :
    ∃ r : L' →+ V →+ DiscreteUnits (PadicAlgCl ℓ),
      (∀ (x : L') (y : L), r x (q y) =
        zmodPowToUnits m (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b x y))) ∧
      r.ker = pPowMultiples L' m ∧
      Surjective r := by
  let u : ℤ_[ℓ] →+ DiscreteUnits (PadicAlgCl ℓ) := (zmodPowToUnits m).comp (mkQ _).toAddMonoidHom
  obtain ⟨r, hr⟩ : ∃ r : L' →+ V →+ DiscreteUnits (PadicAlgCl ℓ),
      ∀ (x : L') (y : L), r x (q y) = u (b x y) := by
    let β : L →+ L' →+ DiscreteUnits (PadicAlgCl ℓ) :=
      (toAddMonoidHom'.comp b.flip.toAddMonoidHom).compr₂ u
    have hβ_ker : q.ker ≤ β.ker := by simp [β, hq_ker, le, u, ext_iff]
    exact ⟨(q.liftOfSurjective hq_surj ⟨β, hβ_ker⟩).flip, by simp [β]⟩
  have hr_ker : r.ker = pPowMultiples L' m := by
    ext x
    -- `x` is in the kernel when all values `b x y` are divisible by `ℓᵐ`, and a linear form all
    -- of whose values are divisible by `ℓᵐ` is `ℓᵐ` times a linear form
    have h_ker_iff : x ∈ r.ker ↔ ∀ y : L, ∃ a : ℤ_[ℓ], a * (ℓ : ℤ_[ℓ]) ^ m = b x y := by
      simp [u, ext_iff, hq_surj.forall, hr, zmodPowToUnits, (rootPowHom ..).property,
        map_eq_zero_iff, ← RingHom.mem_ker, ker_toZModPow, mem_span_singleton]
    have h_mult_iff : x ∈ pPowMultiples L' m ↔
        ∃ f : Dual ℤ_[ℓ] L, ∀ y : L, f y * (ℓ : ℤ_[ℓ]) ^ m = b x y := by
      simp [b.symm.surjective.exists, ← b.injective.eq_iff, ext_iff, mul_comm (_ ^ m)]
    rw [h_ker_iff, h_mult_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨f, hf⟩ y ↦ ⟨f y, hf y⟩⟩
    -- divide `b x` by `ℓᵐ`: multiplication by `ℓᵐ ≠ 0` is injective on `ℤ_[ℓ]`
    have h_inj : Injective (mulRight ℤ_[ℓ] ((ℓ : ℤ_[ℓ]) ^ m)) := mul_left_injective₀ out
    exact ⟨(b x).codRestrictOfInjective _ h_inj hx, codRestrictOfInjective_comp_apply _ _ h_inj hx⟩
  refine ⟨r, hr, hr_ker, r.range_eq_top.mp (eq_top_of_card_eq _ ?_)⟩
  -- `L' / ℓᵐ` and the dual of `V` both have the order of `V`
  have h_card : Nat.card V = (ℓ ^ m) ^ finrank ℤ_[ℓ] L := by
    simpa [hq_ker] using (index_comap_of_surjective ⊥ hq_surj).symm
  rw [← index_ker, hr_ker, index_pPowMultiples, b.finrank_eq, finrank_linearMap_self,
    card_congr (β := _ →* _ˣ) AddMonoidHom.toMultiplicativeLeft,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity, Nat.card_congr Multiplicative.toAdd, h_card]

variable [TopologicalSpace Γ] [𝒥 : OverGp Γ ℓ]

/-- Division by `l ≠ 0`: some additive `E : ℤ_ℓ → Q̄_ℓ^×`, killed by a power of `ℓ`, takes at `l z`
the value of `zmodPowToUnits m` at the class of `z`. -/
lemma Period.exists_div_rootOfUnity (m : ℕ) {l : ℤ_[ℓ]} (hl : l ≠ 0) :
    ∃ (E : ℤ_[ℓ] →+ DiscreteUnits (PadicAlgCl ℓ)) (n : ℕ),
      (∀ z : ℤ_[ℓ], E (l * z) =
        zmodPowToUnits m (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) z)) ∧
      ∀ z : ℤ_[ℓ], ℓ ^ n • E z = 0 := by
  let u : ℤ_[ℓ] →+ DiscreteUnits (PadicAlgCl ℓ) := (zmodPowToUnits m).comp (mkQ _).toAddMonoidHom
  -- `E` exists because the target is divisible and multiplication by `l` is injective.
  obtain ⟨E, hE⟩ : ∃ E : ℤ_[ℓ] →+ DiscreteUnits (PadicAlgCl ℓ), ∀ z : ℤ_[ℓ], E (l * z) = u z := by
    simpa using QZ.exists_extend (l • AddMonoidHom.id ℤ_[ℓ]) u (by simp [le, hl])
  -- `l` is `ℓ ^ i` up to a unit, so `ℓ ^ (i + m)` kills the values of `E`.
  obtain ⟨i, v, hv⟩ : ∃ i : ℕ, Associated l ((ℓ : ℤ_[ℓ]) ^ i) :=
    associated_pow_irreducible hl irreducible_p
  refine ⟨E, i + m, hE, fun z ↦ ?_⟩
  simp [← E.map_nsmul, pow_add, ← hv, mul_assoc, hE, u]

/-- The cup product `(g, h) ↦ b (g c(h)) (a g)` of maps `a : Γ → L` and `c : Γ → L'`, reduced
modulo `ℓᵐ` and embedded in `Q̄_ℓ^×` by `zmodPowToUnits m`. -/
noncomputable def Period.cupModPow (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L) (m : ℕ) (a : Γ → L) (c : Γ → L')
    (x : Γ × Γ) : DiscreteUnits (PadicAlgCl ℓ) :=
  zmodPowToUnits m
    (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b (L'.ρ x.fst (c x.snd)) (a x.fst)))

/-- A map `s : Γ → V`, with `q : L → V` a reduction modulo `ℓᵐ`, is a continuous cocycle that is
orthogonal under the cup product to the group `H` of maps `Γ → L'`. -/
structure Period.IsCupOrthogonal (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L) (m : ℕ)
    {V : DiscreteModule ℤ_[ℓ] Γ} (q : L →ₗ[ℤ_[ℓ]] V) (H : AddSubgroup (Γ → L')) (s : Γ → V) :
    Prop where
  /-- `s` is a continuous cocycle. -/
  mem_Z1 : s ∈ Z1 V.ρ
  /-- The cup products of some lift of `s` with the elements of `H` are 2-coboundaries. -/
  exists_lift : ∃ a : Γ → L, q ∘ a = s ∧ ∀ c ∈ H, cupModPow b m a c ∈ B2 (unitsRep.comp 𝒥.toGp)

/-- Let `L`, `L'` be potentially crystalline lattices over `R`, and let `b : L' ≃ Dual L` be a
pairing with `b (ρ' g x) (ρ g y) = χ g • b x y`. Let `q : L → V` be a `Γ`-equivariant map to a
finite discrete `Γ`-module, and let `U` be a subgroup whose `OverGp` structure is the restriction of
that of `Γ`. Then there are potentially crystalline `R`-linear actions `σ`, `σ'` of `Γ` on `L`, `L'`
such that `b` still satisfies the same twisted pairing identity and `q` is still equivariant for
`σ`. Moreover, every Hodge–Tate jump `k` of `σ'` restricted to `U`, read over `ℤ_[ℓ]` at the
standard embedding `ℤ_[ℓ] → ℂ_[ℓ]`, with nonzero multiplicity is positive. -/
lemma Period.IsPotentiallyCrystalline.exists_twist_jump_pos (hL : IsPotentiallyCrystalline L.ρ)
    (hL' : IsPotentiallyCrystalline L'.ρ) (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q : L →ₗ[ℤ_[ℓ]] V}
    (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
    (U : Subgroup Γ) [J : OverGp U ℓ] (hJ : ∀ g : U, J.toGp g = 𝒥.toGp g) :
    ∃ (σ : Representation R Γ L) (σ' : Representation R Γ L'),
      IsPotentiallyCrystalline σ ∧
      IsPotentiallyCrystalline σ' ∧
      (∀ (g : Γ) (x : L') (y : L), b (σ' g x) (σ g y) = χ g • b x y) ∧
      (∀ (g : Γ) (x : L), q (σ g x) = V.ρ g (q x)) ∧
      ∀ k : ℤ, jump (overZp (σ'.comp U.subtype)) (ofId ℤ_[ℓ] ℂ_[ℓ]) k ≠ 0 → 0 < k := by
  -- Twist by `χ^(±N)`. Here `N` exceeds the bound `a` on the jumps of `L'` over `U`, and is a
  -- multiple of `#(Perm V)`, so that the unit `χ(g)^N` acts trivially on `V`.
  obtain ⟨a, ha⟩ : ∃ a : ℕ, ∀ k : ℤ,
      jump (overZp (L'.ρ.comp U.subtype)) (ofId ℤ_[ℓ] ℂ_[ℓ]) k ≠ 0 → -(a : ℤ) ≤ k ∧ k ≤ a :=
    exists_jump_bound
  let N : ℤ := (a + 1) * Nat.card (Perm V)
  let σ : Representation R Γ L := smulMonoidHom.comp ((χ ^ N).prod L.ρ)
  let σ' : Representation R Γ L' := smulMonoidHom.comp ((χ ^ (-N)).prod L'.ρ)
  refine ⟨σ, σ', IsAdmissible.tate_twist hL N fun _ _ ↦ rfl,
    IsAdmissible.tate_twist hL' (-N) fun _ _ ↦ rfl, fun g x y ↦ ?_, fun g x ↦ ?_, fun k hk ↦ ?_⟩
  · simp [σ, σ', hb, Units.smul_def]
  · have h_triv : toPermHom ℤ_[ℓ]ˣ V (χ g ^ N) = 1 := by simp [N, zpow_mul, -toPermHom_apply]
    calc q (σ g x) = (χ g ^ N) • q (L.ρ g x) := q.map_smul _ _
      _ = q (L.ρ g x) := Perm.ext_iff.mp h_triv _
      _ = V.ρ g (q x) := hq_equivariant g x
  · -- A jump `k` of `σ'` gives the jump `k - N ≥ -a` of `L'`.
    have h_shift : jump (overZp (L'.ρ.comp U.subtype)) (ofId ℤ_[ℓ] ℂ_[ℓ]) (k - N) =
        jump (overZp (σ'.comp U.subtype)) (ofId ℤ_[ℓ] ℂ_[ℓ]) k :=
      jump_twist_cyclotomicGp N (by simp [σ', hJ, ← Units.smul_def])
    obtain ⟨h_bound, -⟩ : -(a : ℤ) ≤ k - N ∧ k - N ≤ a := ha (k - N) (h_shift.trans_ne hk)
    nlinarith [Nat.card_pos (α := Perm V)]

/-- Suppose `𝒥.toGp` is an open embedding, `L` and `L'` are potentially crystalline, and `b`
identifies `L'` with the `ℤ_[ℓ]`-dual of `L` so that `b (g x) (g y) = χ g • b x y`. If every
Hodge–Tate jump `k` of `L'` with nonzero multiplicity (over `ℤ_[ℓ]`, at the inclusion into `ℂ_[ℓ]`)
is positive, then the cup product modulo `ℓᵐ` of a crystalline cocycle `c` of `L'` with a
crystalline cocycle `w` of `L` is a 2-coboundary. Here the cup product is the map
`(g, h) ↦ ζ^(b (c g) (g • w h))`, with the pairing reduced modulo `ℓ^m` and `ζ` the chosen primitive
`ℓ^m`-th root of unity (`zmodPowToUnits m`), and the coboundary is for `Γ` acting on the units of
Q̄_ℓ through `𝒥.toGp`. -/
lemma Period.IsPotentiallyCrystalline.cup_mem_B2_of_jump_pos [IsTopologicalGroup Γ]
    (hj : IsOpenEmbedding 𝒥.toGp)
    (hL : IsPotentiallyCrystalline L.ρ) (hL' : IsPotentiallyCrystalline L'.ρ)
    (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    (h_pos : ∀ k : ℤ, jump (overZp L'.ρ) (ofId ℤ_[ℓ] ℂ_[ℓ]) k ≠ 0 → 0 < k) (m : ℕ)
    {c : Γ → L'} (hc : c ∈ crysCocycles L'.ρ) {w : Γ → L} (hw : w ∈ crysCocycles L.ρ) :
    (fun x : Γ × Γ ↦ zmodPowToUnits m
      (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b (c x.fst) (L.ρ x.fst (w x.snd))))) ∈
      B2 (unitsRep.comp 𝒥.toGp) := by
  -- A multiple `l c` with `l ≠ 0` is the coboundary of some `y`, and `E` divides by `l`. The cup
  -- product is the coboundary of `g ↦ E (b y (w g))`.
  obtain ⟨l, hl, y, hy⟩ : ∃ l : ℤ_[ℓ], l ≠ 0 ∧ ∃ y : L', (fun g : Γ ↦ L'.ρ g y - y) = l • c :=
    hL'.exists_coboundary_eq_smul h_pos hc
  obtain ⟨E, n, hE, hE_tors⟩ := exists_div_rootOfUnity m hl
  refine ⟨fun g ↦ E (b y (w g)), continuous_comp hj hL (E.comp (b y)) (fun x ↦ hE_tors _) hw,
    fun g g' ↦ ?_⟩
  have h_cob : E (b (l • c g) (L.ρ g (w g'))) = E (b (L'.ρ g y - y) (L.ρ g (w g'))) := by
    rw [congrFun hy g, Pi.smul_apply]
  change _ = unitsRep (𝒥.toGp g) (E (b y (w g'))) - E (b y (w (g * g'))) + E (b y (w g))
  rw [← map_cyclotomicGp_smul E hE_tors]
  simpa [apply_mul hw, sub_add, hE, hb, Units.smul_def] using h_cob

/-- Suppose `𝒥.toGp` is an open embedding, `L` and `L'` are potentially crystalline, and `b`
identifies `L'` with the `ℤ_[ℓ]`-dual of `L` so that `b (g x) (g y) = χ g • b x y`. Let `q : L → V`
and `r : L' → V'` be `Γ`-equivariant additive maps into discrete modules, with kernels `ℓ^m L` and
`ℓ^m L'`. Then the number of cocycles `q ∘ c` (for `c` a crystalline cocycle of `L`) times the
number of cocycles `r ∘ c'` (for `c'` a crystalline cocycle of `L'`) equals `((ℓ^m)^n)^(2 + i)`,
where `n` is the `ℤ_[ℓ]`-rank of `L` and `i` is the index of the range of `𝒥.toGp`. -/
lemma Period.IsPotentiallyCrystalline.card_range_reducedCocycle_mul [IsTopologicalGroup Γ]
    (hj : IsOpenEmbedding 𝒥.toGp)
    (hL : IsPotentiallyCrystalline L.ρ) (hL' : IsPotentiallyCrystalline L'.ρ)
    (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    {m : ℕ} {S S' : Type} [CommRing S] [CommRing S'] {V : DiscreteModule S Γ}
    {V' : DiscreteModule S' Γ} {q : L →+ V} {r : L' →+ V'}
    (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
    (hq_ker : q.ker = pPowMultiples L m)
    (hr_equivariant : ∀ (g : Γ) (x : L'), r (L'.ρ g x) = V'.ρ g (r x))
    (hr_ker : r.ker = pPowMultiples L' m) :
    Nat.card (hL.reducedCocycle hj hq_equivariant hq_ker).range *
        Nat.card (hL'.reducedCocycle hj hr_equivariant hr_ker).range =
      ((ℓ ^ m) ^ finrank ℤ_[ℓ] L) ^ (2 + 𝒥.toGp.range.index) := by
  rw [← index_ker, ker_reducedCocycle, ← index_ker, ker_reducedCocycle,
    hL.index_mul_index_dual hL' b hb]

omit [TopologicalSpace Γ] in
/-- In the local field cut out by `toGp`, of degree `n` over `ℚ_ℓ` (`n` is the index of the image of
`𝒥.toGp`), the integers modulo `ℓ` have `ℓⁿ` elements. -/
lemma Period.card_quotient_span_localFieldOf :
    Nat.card (valRingBelow (localFieldOf Γ) (intQpBar ℓ) ⧸
        Ideal.span {(ℓ : valRingBelow (localFieldOf Γ) (intQpBar ℓ))}) =
      ℓ ^ 𝒥.toGp.range.index := by
  simp [(of_finite ⟨𝒥.toGp.range, 𝒥.isOpen_range.out⟩).card_quotient,
    isUniformiser_ell.card_quotient_span_eq_pow isLocalGalois_padic 1, residueCard_padic]

/-- For an additive map `f` and a subgroup `H` of its source, the size of the range of `f` divides
the size of the image of `H` times the index of `H`. -/
lemma Period.card_range_dvd_card_map_mul_index {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (H : AddSubgroup A) : Nat.card f.range ∣ Nat.card (H.map f) * H.index := by
  calc Nat.card f.range = f.ker.index := (index_ker f).symm
    _ ∣ (f.ker ⊓ H).index := index_dvd_of_le inf_le_left
    _ = (f.ker ⊓ H).relIndex H * H.index := (relIndex_mul_index inf_le_right).symm
    _ = Nat.card (H.map f) * H.index := by rw [inf_relIndex_right, relIndex_ker]

/-- `Γ` acts on `Q̄_ℓ` through `𝒥.toGp`. -/
local instance instMulSemiringActionPadicAlgCl : MulSemiringAction Γ (PadicAlgCl ℓ) :=
  MulSemiringAction.compHom (PadicAlgCl ℓ) 𝒥.toGp

/-- The reduction `r` of the pairing `b` modulo `ℓᵐ` is an equivariant map from `L'` to the dual
`Hom(V, Q̄_ℓ^×)` of `V`. Here `Γ` acts on `Q̄_ℓ` through `𝒥.toGp`. -/
lemma Period.dual_reduction_equivariant [IsLocalGalois Γ (fixedFieldOf 𝒥.toGp.range) (intQpBar ℓ)]
    (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    {m : ℕ} {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q : L →ₗ[ℤ_[ℓ]] V}
    (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
    (hq_surj : Surjective q) {r : L' →+ V →+ DiscreteUnits (PadicAlgCl ℓ)}
    (hr : ∀ (x : L') (y : L),
      r x (q y) = zmodPowToUnits m (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b x y)))
    (g : Γ) (x : L') : r (L'.ρ g x) = V.cartierDual.ρ g (r x) := by
  let u : ℤ_[ℓ] →+ DiscreteUnits (PadicAlgCl ℓ) := (zmodPowToUnits m).comp (mkQ _).toAddMonoidHom
  have hru (x : L') (y : L) : r x (q y) = u (b x y) := hr x y
  -- Test on `q (g y)`: both sides are `g` applied to the class of `b x y`.
  refine AddMonoidHom.ext ((hq_surj.comp (L.ρ.apply_bijective g).surjective).forall.mpr fun y ↦ ?_)
  calc r (L'.ρ g x) (q (L.ρ g y)) = u (χ g • b x y) := by rw [hru, hb]
    _ = unitsRep (𝒥.toGp g) (u (b x y)) :=
        map_cyclotomicGp_smul u (fun _ ↦ nsmul_zmodPowToUnits _) (b x y) (𝒥.toGp g)
    _ = unitsRep (𝒥.toGp g) (r x (V.ρ g⁻¹ (q (L.ρ g y)))) := by simp [← hq_equivariant, hru]

/-- Local duality for potentially crystalline Galois lattices `L`, `L'` (`hL`, `hL'`), with
`b : L' ≃ Hom(L, ℤ_ℓ)` satisfying `b (g x) (g y) = χ g • b x y`, and `𝒥.toGp` an open embedding
(`hj`). Let `V = L / ℓᵐ L` (via `q`), whose dual is `L' / ℓᵐ L'` through `r` (the reduction of `b`).
For a group `Y` of cocycles of `V.cartierDual = Hom(V, Q̄_ℓ^×)`, with annihilator `Y^⊥` under the
cup product, `#Y^⊥ · #Y` divides `#V ^ (2 + n)`, with `n` the index of the image of `𝒥.toGp` (the
degree of the local field). Here `Γ` acts on `Q̄_ℓ` through `𝒥.toGp`, and the `IsLocalGalois`
instance follows from `hj` (`isLocalGalois_of_isOpenEmbedding`). -/
lemma Period.IsPotentiallyCrystalline.card_pairingAnnihilator_mul_card_dvd
    (hj : IsOpenEmbedding 𝒥.toGp) [IsLocalGalois Γ (fixedFieldOf 𝒥.toGp.range) (intQpBar ℓ)]
    (hL : IsPotentiallyCrystalline L.ρ) (hL' : IsPotentiallyCrystalline L'.ρ)
    (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    {m : ℕ} {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q : L →ₗ[ℤ_[ℓ]] V}
    (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
    (hq_surj : Surjective q) (hq_ker : q.toAddMonoidHom.ker = pPowMultiples L m)
    {r : L' →+ V →+ DiscreteUnits (PadicAlgCl ℓ)}
    (hr : ∀ (x : L') (y : L),
      r x (q y) = zmodPowToUnits m (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ m}) (b x y)))
    (hr_surj : Surjective r) (hr_ker : r.ker = pPowMultiples L' m)
    (Y : AddSubgroup (Z1 V.cartierDual.ρ)) :
    Nat.card (pairingAnnihilator V.evalCup Y) * Nat.card Y ∣
      ((ℓ ^ m) ^ finrank ℤ_[ℓ] L) ^ (2 + 𝒥.toGp.range.index) := by
  -- A Tate twist of `L`, `L'` has the same reductions, and its crystalline cocycles form an
  -- orthogonal pair of the largest size over an open subgroup `U` of index prime to `ℓ`.
  have h_card : Nat.card V = (ℓ ^ m) ^ finrank ℤ_[ℓ] L := by
    simpa [hq_ker] using (index_comap_of_surjective (f := q.toAddMonoidHom) ⊥ hq_surj).symm
  -- An open normal `Q` fixes `V`; over `U` every element acts on `V` with `ℓ`-power order.
  obtain ⟨Q, hQ⟩ := exists_openNormalSubgroup_apply_eq V.continuous
  obtain ⟨U, -, hU_index, hU_pow⟩ := DiscreteModule.exists_open_sylow ℓ Q
  have hU : IsOpenEmbedding (𝒥.toGp.comp U.subtype) := hj.comp U.isOpen.isOpenEmbedding_subtypeVal
  let J : OverGp U.toSubgroup ℓ := ⟨𝒥.toGp.comp U.subtype, ⟨hU.isOpen_range⟩⟩
  obtain ⟨σ, σ', hσ, hσ', hbσ, hqσ, h_pos⟩ :=
    hL.exists_twist_jump_pos hL' b hb hq_equivariant U.toSubgroup (J := J) fun _ ↦ rfl
  have hrσ : ∀ (g : Γ) (x : L'), r (σ' g x) = V.cartierDual.ρ g (r x) :=
    dual_reduction_equivariant (L := ⟨L, σ⟩) (L' := ⟨L', σ'⟩) b hbσ hqσ hq_surj hr
  -- Over `U` the reductions of the crystalline cocycles of the twists are orthogonal.
  let M : GalLattice R U.toSubgroup := ⟨L, σ.comp U.subtype⟩
  let M' : GalLattice R U.toSubgroup := ⟨L', σ'.comp U.subtype⟩
  let Z : AddSubgroup (Z1 (V.restrictTo U).ρ) :=
    (reducedCocycle (V := V.restrictTo U) hU (hσ.comp U.subtype) (fun g ↦ hqσ g) hq_ker).range
  let Z' : AddSubgroup (Z1 (V.cartierDual.restrictTo U).ρ) := (reducedCocycle
    (V := V.cartierDual.restrictTo U) hU (hσ'.comp U.subtype) (fun g ↦ hrσ g) hr_ker).range
  have h_orth : Z ≤ pairingAnnihilator (V.restrictTo U).evalCup Z' := by
    rintro _ ⟨⟨w, hw⟩, rfl⟩ _ ⟨⟨c, hc⟩, rfl⟩
    have h_cup : (fun x : U.toSubgroup × U.toSubgroup ↦ r (c x.fst) (V.ρ x.fst (q (w x.snd)))) ∈
        B2 (unitsRep.comp J.toGp) := by
      simp only [← hqσ, hr]
      exact cup_mem_B2_of_jump_pos (L := M) (L' := M') hU (hσ.comp _) (hσ'.comp _) b
        (fun g ↦ hbσ g) h_pos m hc hw
    exact (ker_mkQ _).ge h_cup
  -- They reach the bound on the size of an orthogonal pair.
  have h_max (X : AddSubgroup (Z1 (V.restrictTo U).cartierDual.ρ))
      (W : AddSubgroup (Z1 (V.restrictTo U).ρ))
      (hXW : X ≤ pairingAnnihilator (V.restrictTo U).evalCup.flip W) :
      Nat.card X * Nat.card W ≤ Nat.card Z' * Nat.card Z := by
    have h_incl (g : (U : Subgroup Γ)) : subgroupIncl (U : Subgroup Γ) g = (g : Γ) := rfl
    have hV : (V.restrictTo U).FiniteKilledFixedInj (ℓ ^ (m * finrank ℤ_[ℓ] L))
        (Q.subgroupOf U) 1 0 :=
      ⟨inferInstance, by simp [pow_mul, ← h_card], fun g hg ↦ by simpa [h_incl] using hQ g hg,
        fun _ ↦ by simp⟩
    calc Nat.card X * Nat.card W ≤ Nat.card V ^ (2 + J.toGp.range.index) :=
        card_mul_card_le_of_orthogonal (J := isLocalGalois_of_isOpenEmbedding (j := J.toGp) hU) _
          card_quotient_span_localFieldOf hV (fun g ↦ hU_pow g g.property) X W hXW
      _ = Nat.card Z' * Nat.card Z := by
        rw [h_card, mul_comm]
        exact (card_range_reducedCocycle_mul (L := M) (L' := M') hU _ _ b (fun g ↦ hbσ g) ..).symm
  have h_coprime : (Nat.card V).Coprime U.toSubgroup.index := by
    simpa only [h_card] using (hU_index.pow_left _).pow_left _
  -- Local duality descends from `U` to `Γ`, as the index of `U` is prime to the order of `V`.
  calc Nat.card (pairingAnnihilator V.evalCup Y) * Nat.card Y
      ∣ Nat.card (hσ.reducedCocycle hj hqσ hq_ker).range *
          Nat.card (hσ'.reducedCocycle (V := V.cartierDual) hj hrσ hr_ker).range :=
        V.local_duality_card_dvd (hσ'.holdsCorestrictions hj hrσ hr_ker hr_surj hU)
          (hσ.holdsCorestrictions hj hqσ hq_ker hq_surj hU) h_coprime h_orth h_max Y
    _ = ((ℓ ^ m) ^ finrank ℤ_[ℓ] L) ^ (2 + 𝒥.toGp.range.index) :=
        card_range_reducedCocycle_mul (L := ⟨L, σ⟩) (L' := ⟨L', σ'⟩) hj hσ hσ' b hbσ ..

/-- The inequality of local duality. Suppose `𝒥.toGp` is an open embedding of `Γ` into the Galois
group of `ℚ_ℓ`, `L` and `L'` are potentially crystalline lattices in perfect equivariant duality `b`
into `ℤ_ℓ(1)`, and `q` presents the finite module `V = L / ℓᵐ L` as a `Γ`-module. Let `A` be the
image under `q` of the crystalline cocycles `Z_f(L)` (`crysCocycles`), as maps `Γ → V`; if the
elements of `A` and of `S` are continuous cocycles orthogonal to `H` under the cup product built
from `b` modulo `ℓᵐ`, then `[S : S ∩ A]` divides `[Z_f(L') : H ∩ Z_f(L')]`.

One divisibility in Bloch–Kato duality for crystalline classes. -/
lemma Period.IsPotentiallyCrystalline.relIndex_dvd_of_orthogonal [IsTopologicalGroup Γ]
    (hj : IsOpenEmbedding 𝒥.toGp)
    (hL : IsPotentiallyCrystalline L.ρ) (hL' : IsPotentiallyCrystalline L'.ρ)
    (b : L' ≃ₗ[ℤ_[ℓ]] Dual ℤ_[ℓ] L)
    (hb : ∀ (g : Γ) (x : L') (y : L), b (L'.ρ g x) (L.ρ g y) = χ g • b x y)
    {m : ℕ} {V : DiscreteModule ℤ_[ℓ] Γ} [Finite V] {q : L →ₗ[ℤ_[ℓ]] V}
    (hq_equivariant : ∀ (g : Γ) (x : L), q (L.ρ g x) = V.ρ g (q x))
    (hq_surj : Surjective q) (hq_ker : q.toAddMonoidHom.ker = pPowMultiples L m)
    {H : AddSubgroup (Γ → L')} {S : AddSubgroup (Γ → V)}
    (h_crys_orth : ∀ z ∈ crysCocycles L.ρ, IsCupOrthogonal b m q H (q ∘ z))
    (hS_orth : ∀ s ∈ S, IsCupOrthogonal b m q H s) :
    ((crysCocycles L.ρ).toAddSubgroup.map (q.toAddMonoidHom.compLeft Γ)).relIndex S ∣
      H.relIndex (crysCocycles L'.ρ).toAddSubgroup := by
  -- Reduce `b` modulo `ℓᵐ` to identify `L' / ℓᵐ` with the dual of `V`. Local duality bounds
  -- `#Y^⊥ · #Y` for `Y` the reduction of `H ⊓ crysCocycles L'.ρ`, and `Y^⊥` contains `A ⊔ S`.
  have h_localGalois := isLocalGalois_of_isOpenEmbedding hj
  obtain ⟨r, hr, hr_ker, hr_surj⟩ : ∃ r : L' →+ V.cartierDual,
      (∀ (x : L') (y : L), r x (q y) = zmodPowToUnits m (Ideal.Quotient.mk _ (b x y))) ∧
        r.ker = pPowMultiples L' m ∧ Surjective r :=
    exists_dual_reduction b hq_surj hq_ker
  have hrL : ∀ (g : Γ) (x : L'), r (L'.ρ g x) = V.cartierDual.ρ g (r x) :=
    dual_reduction_equivariant b hb hq_equivariant hq_surj hr
  set A : AddSubgroup (Γ → V) :=
    (crysCocycles L.ρ).toAddSubgroup.map (q.toAddMonoidHom.compLeft Γ)
  let H' := H.addSubgroupOf (crysCocycles L'.ρ).toAddSubgroup
  let Y : AddSubgroup (Z1 V.cartierDual.ρ) := H'.map (hL'.reducedCocycle hj hrL hr_ker)
  -- The elements of `A ⊔ S` are cocycles that annihilate `Y`.
  have h_mem_annih {s : Γ → V} (hs : IsCupOrthogonal b m q H s) :
      s ∈ (pairingAnnihilator V.evalCup Y).map (Z1 V.ρ).toAddSubgroup.subtype := by
    obtain ⟨hs_mem, a, rfl, h_cup⟩ := hs
    refine ⟨⟨q ∘ a, hs_mem⟩, ?_, rfl⟩
    rintro _ ⟨c, hc, rfl⟩
    -- Up to sign, the cup product of `r ∘ c` and `q ∘ a` is the class of `cupModPow b m a c`.
    have h_mem : (fun x : Γ × Γ ↦ V.cartierDual.ρ x.fst (r (c.val x.snd)) (q (a x.fst))) ∈
        B2 (unitsRep.comp 𝒥.toGp) := by
      simp only [← hrL, hr]
      exact h_cup c hc
    exact neg_eq_zero.mp ((cupProduct_flip ..).symm.trans ((ker_mkQ _).ge h_mem))
  have h_sub : A ⊔ S ≤ (pairingAnnihilator V.evalCup Y).map (Z1 V.ρ).toAddSubgroup.subtype := by
    refine sup_le ?_ fun s hs ↦ h_mem_annih (hS_orth s hs)
    rintro _ ⟨z, hz, rfl⟩
    exact h_mem_annih (h_crys_orth z hz)
  have hA : Nat.card A = Nat.card (hL.reducedCocycle hj hq_equivariant hq_ker).range := by
    rw [← relIndex_ker, ← index_ker, AddMonoidHom.ker_codRestrict]
    rfl
  have h_sup : Nat.card ↥(A ⊔ S) = Nat.card A * A.relIndex S := by
    simp [← relIndex_bot_left, ← relIndex_mul_relIndex _ A _ bot_le le_sup_left]
  set N : ℕ := ((ℓ ^ m) ^ finrank ℤ_[ℓ] L) ^ (2 + 𝒥.toGp.range.index) with hN
  have h_key : Nat.card A * Nat.card Y * A.relIndex S ∣ N :=
    calc _ = Nat.card ↥(A ⊔ S) * Nat.card Y := by rw [h_sup, mul_right_comm]
      _ ∣ Nat.card (pairingAnnihilator V.evalCup Y) * Nat.card Y :=
          mul_dvd_mul_right ((card_dvd_of_le h_sub).trans (card_map_dvd ..)) _
      _ ∣ N := hL.card_pairingAnnihilator_mul_card_dvd hj hL' b hb hq_equivariant hq_surj hq_ker hr
          hr_surj hr_ker Y
  -- The same number counts the reductions of the crystalline cocycles of `L` and `L'`.
  have h_count : N ∣ Nat.card A * Nat.card Y * H'.index := by
    rw [hN, ← hL.card_range_reducedCocycle_mul hj hL' b hb hq_equivariant hq_ker hrL hr_ker, ← hA,
      mul_assoc]
    exact mul_dvd_mul_left _ (card_range_dvd_card_map_mul_index _ H')
  have h_ne : Nat.card A * Nat.card Y ≠ 0 :=
    left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero (NeZero.ne N) h_key)
  exact (mul_dvd_mul_iff_left h_ne).mp (h_key.trans h_count)

end New

end CrystallineDuality

end

end GrhPort7
