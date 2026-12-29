module

public import GrhPort.G704_11
public import GrhPort.G441_8
public import GrhPort.G404_7
public import GrhPort.G736_8
public import GrhPort.G694_10
public import GrhPort.G715_8
public import Lib.General.LinearAlgebra.MinorProducts
public import Lib.General.Algebra.FittingIdealsAndLengths
public import GrhPort.G395_9
public import GrhPort.G631_7
public import GrhPort.G723_7
public import GrhPort.G730_6

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.OneLift.HeckeValues.AlgebraicPartSize
section GrhPort0

/-!
# Archimedean bounds and heights of squared norms of rank-one theta lifts

This file bounds the absolute values of the conjugates under `Aut(ℂ/K)` of the squared norm `‖φ‖²`
of the lift `φ = New.Data.CriticalPair.trivialLift` of a critical pair for the trivial twist. It
also bounds the conjugates of `New.Data.CriticalPair.integralAlgebraicPart` for flat pairs
(`New.Data.CriticalPair.HasEmptyRow`, `c = z`). A conjugate of the squared norm is a multiple of the
squared norm of the lift for the conjugate character, and this is an `L`-value times explicit
factors. The file shows that flat pairs exist over a given character of weight zero and bounds the
range of the jet degrees of a main pair (`New.Data.CriticalPair.IsMainPair`). It bounds the height
(`New.HeightLe`) of the squared norm of the untwisted lift of a main pair.

## Main definitions and results

* `New.Data.heightLe_norm_trivialLift_sq`: for a main pair, a bound for the height of the squared
  norm of the untwisted lift.
* `New.Data.CriticalPair.norm_map_integralAlgebraicPart_le`: for a flat pair, every conjugate under
  `Aut ℂ` of `integralAlgebraicPart` at the trivial twist has absolute value at most
  `exp (x ^ 34)`.

Notions from other files:
* `New.Data.CriticalPair`: An integer 1 ≤ z ≤ t and a character ν of U(1)(𝔸) of weight −c, z ≤ c(v)
  ≤ 4b, with tame part supported on the chosen places.
* `New.Data.CriticalPair.integralAlgebraicPart`: The product of
  `n_L = chosenGroupOrder * denomBound ^ 2` and the algebraic part `‖φ‖² / N(Q) ^ (2 z - 1)`
  (`New.Data.CriticalPair.algPart`); the first factor of `n_L` clears the orders of automorphism
  groups, the second the denominators of `φ`.

## Relation to the literature

Critical Hecke L-values of CM fields as squared norms of theta lifts from U(1). See
`Lib.SiegelWeil.RallisInner.SharpData` for sources.
-/

noncomputable section

/-! ## Archimedean bounds for the algebraic part of flat pairs -/

section AlgebraicPartSize

open New Fintype Real LValueData Ideal LevelPlaces «GL» DescentPair

/-- Archimedean bound for one value of the theta kernel of a flat pair `p = (ν, z)`. For
`σ ∈ Aut ℂ`, the Gram norm of the conjugate under `σ` of `pointKernel` at the trivial twist and any
point of `U(1) × U(n)` has a bound that depends on `D` and `card n` only. -/
lemma New.Data.CriticalPair.sqrt_weylNormSq_pointKernel_le {P : Parameters} {D : Data P}
    {p : D.CriticalPair}
    {n : Type} [Fintype n] [DecidableEq n] (hp : p.HasEmptyRow n) (σ : ℂ ≃+* ℂ) (u : Gf D.E Unit)
    (g : Gf D.E n) :
    √(weylNormSq (σ ∘ pointKernel hp.2 TameChar.one u g)) ≤
      (D.M ^ D.f : ℝ) ^ card n *
        exp (P.constantBound * (P.q₁ D.towerExp * card n + 1) ^ 2 + D.f * card n * log 4) := by
  -- The weight is `0`, the test vector has norm `1`, and the datum is that of
  -- `identityBlockIndicator`, a function modulo an ideal of norm `M ^ f` with values `0` and `1`.
  let L : LValueData D.E n := lValueData hp.2 .one
  have h_weight : L.descentPair.columnCount = 0 := by aesop
  have h_vec : weylNormSq (σ ∘ (1 : WeylIndexFamily (fun _ : D.Φ ↦ Unit) 0 → ℂ)) = 1 := by
    refine (congrArg weylNormSq ?_).trans (weylNormSq_weylEval_permArray (rowEquivFin _))
    simp [funext_iff, weylEval, Exchange.nablaBasis_eq_one]
  have h_card : card ((D.levelPlaces .one).levelModulus 1).ResidueRing = D.M ^ D.f := by
    have h_twist : IsEmpty (D.levelPlaces .one).TwistIndex := ⟨nofun⟩
    rw [card_levelModulus_residueRing, pow_one, prod_empty (ι := TwistIndex _), mul_one]
    exact prod_q_chosenPlace
  have h_values (σ : ℂ ≃+* ℂ) (y : Matrix n Unit (L.descentPair.levelModulus 1).ResidueRing) :
      ‖σ (L.descentPair.identityBlockIndicator y)‖ ≤ 1 := by
    grind [identityBlockIndicator, norm_one, norm_zero]
  grw (transparency := default) [P.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
      (hb := L.charV_hasWeight)
      (P.isVacuumCombination_of_isAdmissibleCombination
        (P.isAdmissibleCombination_vacuumDatum 1 h_values)) u g 1
      L.isLiftWeight,
    card_fun, h_card, h_weight, h_vec]
  simp [Parameters.jetSizeBound, schurGrowthExponent, diagramWeight,
    show (2 + 2 : ℝ) = 4 by norm_num]

/-- Let `p = (ν, z)` be a critical pair of the data `D`, let `n` have `2 z ≥ 4` elements, let
`φ = trivialLift h_rank .one` be the normalised lift of `ν` to `U(n)` at the trivial twist, and let
`σ ∈ Aut ℂ`. Suppose all `σ`-conjugates of kernel values have norm at most `C`. Then `normSqAt σ`,
the sum over the classes of `U(n)` at the level of `φ` of the squared norms of the `σ`-conjugates of
the values of `φ`, each divided by the order of its stabiliser, is at most
`exp (x ^ 30) * (exp (x ^ 30) * C) ^ 2`, where `x = D.x` is the length of the prime sum. -/
lemma New.Data.CriticalPair.normSqAt_trivialLift_le {P : Parameters} {D : Data P}
    {p : D.CriticalPair} {n : Type}
    [Fintype n] [DecidableEq n] (h_rank : p.HasLiftRank n) (σ : ℂ ≃+* ℂ) {C : ℝ}
    (h_ker : ∀ (u : Gf D.E Unit) (g : Gf D.E n),
      √(weylNormSq (σ ∘ pointKernel h_rank TameChar.one u g)) ≤ C) :
    (trivialLift h_rank TameChar.one).normSqAt σ ≤ exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2 := by
  have hC : 0 ≤ C := (sqrt_nonneg _).trans (h_ker 1 1)
  -- Both class numbers, of `U(1)` and of `U(n)`, are at most `exp (x ^ 30)`.
  have h_classes_one : Nat.card (StdClasses (n := Unit) D.chosenLevel) ≤ exp (D.x ^ 30) :=
    D.card_stdClasses_le_exp (D.principalLevel_le_chosenLevel (dvd_mul_right ..))
      (by simpa using D.nat_le_of_hasLogBound)
  have h_level :
      principalLevel n (D.piM * D.piN) ≤ (lValueData h_rank .one).descentPair.levelGroup := by
    refine principalLevel_le_levelOf ?_
    rintro (⟨i, w, hw⟩ | w)
    exacts [mul_mem_right _ _ hw.1, nomatch w]
  have h_classes : Nat.card (StdClasses (lValueData h_rank .one).descentPair.levelGroup) ≤ exp
    (D.x ^ 30) :=
    D.card_stdClasses_le_exp h_level (h_rank.1.trans_le D.nat_le_of_hasLogBound)
  -- A value of `φ` is a sum of kernel values over the classes of `U(1)` and the units at the
  -- twist places, of which there are none.
  have h_twist : IsEmpty (D.levelPlaces .one).TwistIndex := ⟨nofun⟩
  have h_value (g : Gf D.E n) : √(weylNormSq (σ ∘ trivialLift h_rank .one g)) ≤
      Nat.card (StdClasses (n := Unit) D.chosenLevel) * C := by
    grw (transparency := default) [trivialLift_apply, sqrt_weylNormSq_sum_le, h_ker]
    simp [← Nat.card_eq_fintype_card, Nat.card_prod,
      (Nat.card_unique : Nat.card (TwistGL (D.levelPlaces .one) Unit) = 1)]
  calc (trivialLift h_rank .one).normSqAt σ
      ≤ Nat.card (StdClasses (lValueData h_rank .one).descentPair.levelGroup) *
          (Nat.card (StdClasses (n := Unit) D.chosenLevel) * C) ^ 2 :=
        classSum_le_card_mul_sq h_value
    _ ≤ exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2 := by gcongr

/-- For a flat pair `p = (ν, z)` (`HasEmptyRow`: `ν` has weight `-z` at every infinite place), the
integer `D.chosenGroupOrder * p.denomBound ^ 2`, by which `integralAlgebraicPart` multiplies the
algebraic part `algPart`, is at most `exp (x ^ 33)`, where `x = D.x` is the length of the prime sum.
-/
lemma New.Data.CriticalPair.chosenGroupOrder_mul_denomBound_sq_le {P : Parameters} {D : Data P}
    {p : D.CriticalPair} {n : Type} [Fintype n] (hp : p.HasEmptyRow n) :
    (D.chosenGroupOrder * p.denomBound ^ 2 : ℝ) ≤ exp (D.x ^ 33) := by
  -- The rows are empty, so `p.denomBound = D.M ^ (4 f z)`.
  have h_log : log (D.chosenGroupOrder * p.denomBound ^ 2) =
      log D.chosenGroupOrder + 8 * D.f * p.z * log D.M := by
    simp [denomBound, hp, log_mul, NeZero.ne]
    ring
  exact le_exp_of_log_le (h_log.trans_le D.le_of_hasLogBound)

/-- Archimedean bound for a flat pair. Let `p = (ν, z)` with `ν` of weight `-z` at every infinite
place, let `n` have `2 z ≥ 4` elements (`HasEmptyRow`), and let `φ` be the normalised lift of `ν` to
`U(n)`. At the trivial twist `integralAlgebraicPart` is `‖φ‖²` times the integer
`chosenGroupOrder * denomBound ^ 2`, which clears the orders of stabilisers and the denominators of
`φ`. Every conjugate of it under `Aut ℂ` has absolute value at most `exp (x ^ 34)`, where `x = D.x`
is the length of the prime sum. -/
lemma New.Data.CriticalPair.norm_map_integralAlgebraicPart_le {P : Parameters} {D : Data P}
    {p : D.CriticalPair} {n : Type}
    [Fintype n] [DecidableEq n] (hp : p.HasEmptyRow n) (σ : ℂ ≃+* ℂ) :
    ‖σ (integralAlgebraicPart hp.2 TameChar.one)‖ ≤ exp (D.x ^ 34) := by
  -- Cauchy–Schwarz bounds the conjugates of `‖φ‖²` by the class sums `φ.normSqAt`, and these are
  -- bounded through the bound `C` for one kernel value.
  let φ : (lValueData hp.2 .one).descentPair.FormV := trivialLift hp.2 .one
  let C : ℝ := (D.M ^ D.f : ℝ) ^ card n *
    exp (P.constantBound * (P.q₁ D.towerExp * card n + 1) ^ 2 + D.f * card n * log 4)
  have h_normSq (σ : ℂ ≃+* ℂ) : φ.normSqAt σ ≤ exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2 :=
    normSqAt_trivialLift_le hp.2 σ (sqrt_weylNormSq_pointKernel_le hp σ)
  have h_inner : ‖σ (inner ℂ φ φ)‖ ≤ exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2 := by
    grw [φ.norm_map_inner_le φ, h_normSq, h_normSq, mul_self_sqrt (by positivity)]
  -- Every term of the logarithm is small against `x ^ 34`.
  have h_log : log (exp (D.x ^ 33) * (exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2)) ≤ D.x ^ 34 := by
    simpa [C, hp, log_mul, NeZero.ne] using D.le_of_hasLogBound
  calc ‖σ (integralAlgebraicPart hp.2 .one)‖
      = D.chosenGroupOrder * p.denomBound ^ 2 * ‖σ (inner ℂ φ φ)‖ := by
        simp [integralAlgebraicPart, toAutChar_one_and_toTwist_one_and_Q_one, φ]
    _ ≤ exp (D.x ^ 33) * (exp (D.x ^ 30) * (exp (D.x ^ 30) * C) ^ 2) := by
        grw [h_inner, chosenGroupOrder_mul_denomBound_sq_le hp]
    _ ≤ exp (D.x ^ 34) := le_exp_of_log_le h_log

end AlgebraicPartSize

/-!
## Galois conjugates of the squared norm of the lift

`New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize` estimates the
absolute values of the conjugates under `Aut(ℂ/K)` of the squared norm of the lift for the trivial
twist. A conjugate of the squared norm is a multiple of the squared norm of the lift for the
conjugate character, and this is an `L`-value times explicit factors.
-/

section AlgebraicPartConjugates

open Real Fintype New Parameters LValueData

/-- For `σ ∈ Aut(ℂ/K)` the map `star ∘ σ ∘ star` lies in `Aut(ℂ/K)`, and it permutes the infinite
places of `P.E s`, the CM field of index `s` in the tower over `K`, as `σ` does (`placePerm`). -/
lemma New.Parameters.exists_eq_star_map_star_and_placePerm_eq {P : Parameters} (s : ℕ)
    (σ : Gal(ℂ/K P)) :
    ∃ σ' : Gal(ℂ/K P), (∀ x : ℂ, σ' x = star (σ (star x))) ∧ placePerm s σ' = placePerm s σ := by
  have h_comm (x : K P) : star (σ (star (x : ℂ))) = x := by
    simpa using congrArg star (σ.commutes (star x))
  let σ' : Gal(ℂ/K P) := { starRingAut * σ.toRingEquiv * starRingAut with commutes' := h_comm }
  have h_emb : (σ' : ℂ →+* ℂ).comp (Φ (1 : P.Φ s)) = (σ : ℂ →+* ℂ).comp (Φ (1 : P.Φ s)) :=
    RingHom.ext fun x ↦ by simp [σ', ← map_star_complex, apply_Phi_eq_Phi_placePerm]
  exact ⟨σ', fun _ ↦ rfl, by rw [placePerm, placePerm, h_emb]⟩

/-- Let `p = (ν, z)` be a critical pair with `card n = 2 z ≥ 4` and `ν` of weight `-p.negWeight`,
let `ϑ` be a tame character and `J = p.rowLengthSum = ∑ τ, (p.negWeight τ - z)`. Let `A` be
`jetScale ^ J` times the lift of `ν ϑ` to `U(n)` without scaling. The normalised lift
`φ = trivialLift H ϑ` is `vacuumScale ^ card n * (star piMBar) ^ J` times `A`, where `piMBar` is an
integer of `K` of norm `M = D.M`. Hence `‖φ‖² = ‖vacuumScale ^ card n‖² * M ^ J * ⟪A, A⟫`. -/
lemma New.Data.CriticalPair.norm_trivialLift_sq_eq_mul_inner {P : Parameters} {D : Data P}
    {p : D.CriticalPair}
    {n : Type} [Fintype n] [DecidableEq n] (H : p.HasLiftRank n) (ϑ : D.TameChar) :
    let A : (lValueData H ϑ).descentPair.FormV :=
      P.jetScale D.towerExp ^ p.rowLengthSum • (lValueData H ϑ).trivialLift
    (‖trivialLift H ϑ‖ ^ 2 : ℂ) =
      (‖P.vacuumScale D.towerExp ^ card n‖ ^ 2 : ℝ) * D.M ^ p.rowLengthSum * inner ℂ A A := by
  intro A
  have h_smul :
      trivialLift H ϑ = (P.vacuumScale D.towerExp ^ card n * star (D.piMBar : ℂ) ^ p.rowLengthSum) •
        A := by
    rw [trivialLift, mul_pow, ← mul_assoc, mul_smul]
  have h_norm : ‖trivialLift H ϑ‖ ^ 2 =
      ‖P.vacuumScale D.towerExp ^ card n‖ ^ 2 * D.M ^ p.rowLengthSum * ‖A‖ ^ 2 := by
    rw [h_smul, norm_smul, norm_mul, norm_pow (star _), mul_pow, mul_pow, pow_right_comm,
      show ‖star (D.piMBar : ℂ)‖ ^ 2 = D.M from D.norm_map_star_piMBar_sq 1]
  rw [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, h_norm]
  simp

/-- Let `σ` be an automorphism of `ℂ` over the imaginary quadratic field `K = ℚ(i√d)` of the
parameters `P`. There is a constant `a > 0` with the following property. Let `p = (ν, z)` be a pair
with `card n = 2 z ≥ 4` and `ν` of weight `-p.negWeight`, and let
`J = p.rowLengthSum = ∑ τ, (p.negWeight τ - z)`. Let `A` be `jetScale ^ J` times the lift for the
data of `p` at the trivial twist. Then there are lift data `Y` on the same places, with the row
lengths `p.negWeight τ - z` permuted by `σ` (`placePerm`), such that `‖σ ⟪A, A⟫‖` is `Ω ^ (-J) * a`
times the squared norm of the lift for `Y`. Here `Ω = P.bigOmega D.towerExp = exp (γ - Re L'/L(1,
χ_K)) 2π / rd_E`, with Euler's constant `γ` and the root discriminant `rd_E` of `D.E`. -/
lemma New.Data.CriticalPair.exists_norm_map_inner_trivialLift_eq_mul {P : Parameters} (D : Data P)
    (n : Type) [Fintype n] [DecidableEq n] (σ : Gal(ℂ/K P)) :
    ∃ a : ℝ, 0 < a ∧ ∀ (p : D.CriticalPair) (H : p.HasLiftRank n),
      let A : (lValueData H TameChar.one).descentPair.FormV :=
        P.jetScale D.towerExp ^ p.rowLengthSum • (lValueData H TameChar.one).trivialLift
      ∃ Y : LValueData D.E n,
        Y.toLevelPlaces = D.levelPlaces TameChar.one ∧
        (∀ τ : D.Φ, Y.rowLength (placePerm D.towerExp σ τ) = p.negWeight τ - p.z) ∧
        ‖σ (inner ℂ A A)‖ = (√(P.bigOmega D.towerExp))⁻¹ ^ (2 * p.rowLengthSum) * a *
          ‖inner ℂ Y.trivialLift Y.trivialLift‖ := by
  -- Both `σ` and `σ' = star ∘ σ ∘ star` carry `A` to a constant times `multiplierRatio` times the
  -- lift for the conjugate character `ν` (`LValueData.map_trivialLift`).
  obtain ⟨σ', hσ' : ∀ x : ℂ, σ' x = star (σ (star x)),
    h_perm : placePerm D.towerExp σ' = placePerm D.towerExp σ⟩ :=
      exists_eq_star_map_star_and_placePerm_eq D.towerExp σ
  obtain ⟨t, c, u, ht : ‖t‖ = (√(P.bigOmega D.towerExp))⁻¹, hc : c ≠ 0, h_law⟩ :=
    map_trivialLift n (D.levelPlaces .one) ⟨nofun⟩ σ
  obtain ⟨t', c', u', ht' : ‖t'‖ = (√(P.bigOmega D.towerExp))⁻¹, hc' : c' ≠ 0, h_law'⟩ :=
    map_trivialLift n (D.levelPlaces .one) ⟨nofun⟩ σ'
  refine ⟨‖c'‖ * ‖c‖, by positivity, fun p H ↦ ?_⟩
  intro A
  let X : LValueData D.E n := lValueData H .one
  obtain ⟨ν, hν_weight, hν : ∀ v : unitary (𝔸 D.E), v.val.1 = 1 → ν.val v = σ (X.u1Char.val v)⟩ :=
    X.hasWeight.exists_conj (σ := σ) apply_Phi_eq_Phi_placePerm
  have hν' (v : unitary (𝔸 D.E)) (hv : v.val.1 = 1) : ν.val v = σ' (X.u1Char.val v) := by
    simp [hσ', ← Circle.coe_inv_eq_conj, ← hν, hv]
  let Y : LValueData D.E n :=
    { toLevelPlaces := X.toLevelPlaces
      rowLength τ := X.rowLength ((placePerm D.towerExp σ).symm τ)
      u1Char := ν
      tamePart w := (X.tamePart w).ringHomComp σ
      hasWeight := hν_weight
      one_lt_card := X.one_lt_card
      unramified w hw := by simp [X.unramified w hw] }
  let toPair (h : Gf D.E n) : Gf D.E (n × Unit) :=
    (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).2
  have h_map (h : Gf D.E n) (i : WeylIndex n X.descentPair.columnCount) :
      σ (A h i) = t ^ p.rowLengthSum * (c * Y.descentPair.charV.val u) *
        multiplierRatio σ (toPair h) *
        Y.trivialLift h fun τ ↦ i ((placePerm D.towerExp σ).symm τ) :=
    h_law hν_weight Y.unramified rfl H.1 rfl hν h i
  have h_map' (h : Gf D.E n) (i : WeylIndex n X.descentPair.columnCount) :
      star (σ (star (A h i))) =
        t' ^ p.rowLengthSum * (c' * Y.descentPair.charV.val u') * multiplierRatio σ' (toPair h) *
          Y.trivialLift h fun τ ↦ i ((placePerm D.towerExp σ).symm τ) :=
    (hσ' _).symm.trans (h_law' hν_weight Y.unramified rfl H.1 h_perm hν' h i)
  -- The factors `multiplierRatio` for `σ` and `σ'` cancel in the inner product.
  have h_cancel (h : Gf D.E n) :
      multiplierRatio σ (toPair h) * star (multiplierRatio σ' (toPair h)) = 1 := by
    simpa [hσ', multiplierRatio, div_mul_div_comm, div_eq_one_iff_eq, finMultiplier_ne_zero] using
      map_finMultiplier_mul_conj σ (toPair h)
  have h_inner : σ (inner ℂ A A) = star (t' ^ p.rowLengthSum * (c' * Y.descentPair.charV.val u')) *
      (t ^ p.rowLengthSum * (c * Y.descentPair.charV.val u)) * inner ℂ Y.trivialLift
        Y.trivialLift :=
    LevelPlaces.map_inner_self_eq σ A h_map h_map' h_cancel
  refine ⟨Y, rfl, fun τ ↦ by simp [Y, X], ?_⟩
  simp only [h_inner, norm_mul, norm_star, norm_pow, ht, ht', Circle.norm_coe]
  ring

/-- Size of the squared norm of a lift without twist. Let `S` be level places of `D.E` without twist
places. There is a constant `c` such that for all data `Y` on `S` of a theta lift from `U(1)` to
`U(n)`, with `card n = 2 k ≥ 4`, the lift `φ = Y.trivialLift` has `⟪φ, φ⟫ ≠ 0` and
`log ‖⟪φ, φ⟫‖ = c + r + ∑ τ, log (Y.rowLength τ)!` with `-4 f ≤ r`, and `r ≤ 4 f` if all row lengths
vanish. Here `f` is the number of infinite places `τ`. -/
lemma New.Data.exists_log_norm_inner_trivialLift_eq {P : Parameters} (D : Data P) (n : Type)
    [Fintype n] [DecidableEq n] (S : LevelPlaces D.E) (hS : IsEmpty S.TwistIndex) :
    ∃ c : ℝ, ∀ (Y : LValueData D.E n) (k : ℕ), Y.toLevelPlaces = S → card n = 2 * k → 2 ≤ k →
      inner ℂ Y.trivialLift Y.trivialLift ≠ 0 ∧
      ∃ r : ℝ,
        -(4 * D.f) ≤ r ∧
        ((∀ τ : D.Φ, Y.rowLength τ = 0) → r ≤ 4 * D.f) ∧
        log ‖inner ℂ Y.trivialLift Y.trivialLift‖ =
          c + r + ∑ τ : D.Φ, log (Y.rowLength τ).factorial := by
  -- In `LValueData.inner_trivialLift_self_eq_L` the factors `C` and `unitsCard` depend on `n` and
  -- `S` only, and `r` is the logarithm of the dimension `d` times the `L`-value `ℓ`.
  let C : ℂ :=
    (stdSpace D.E n).quotMeasure.real ⊤ * (stdSpace D.E Unit).quotMeasure.real ⊤ /
      eulerProd (K := D.E) placeSign (card n / 2 : ℕ)
  let unitsCard : ℕ := ∏ i : S.ChosenIndex, ((S.chosenPlace i).q - 1)
  refine ⟨log ‖C‖ + log unitsCard, ?_⟩
  rintro Y k rfl h_card hk
  let ℓ : ℂ := Y.u1Char⁻¹.L Y.places k
  let d : ℕ := card (WeylIndex n Y.descentPair.columnCount)
  have h_unitsCard_pos : 0 < unitsCard := by simp [unitsCard]
  have hd_pos : 0 < d := NeZero.pos _
  obtain ⟨hC_ne, h_inner⟩ : C ≠ 0 ∧ inner ℂ Y.trivialLift Y.trivialLift =
      C * unitsCard * hookNumber Y.descentPair.columnCount (rankAt fun _ ↦ n) * d * ℓ *
        (∏ i : Y.TwistIndex, (Y.twistPlace i).q : ℕ) ^ (card n - 1) :=
    Y.inner_trivialLift_self_eq_L h_card.symm hk
  -- The `L`-value is taken at `k ≥ 2`, where the Euler product is bounded.
  obtain ⟨hℓ_ne : ℓ ≠ 0, h_log⟩ :=
    eulerProd_ne_zero_and_abs_log_norm_le Y.hasWeight.inv.isHeckeOfType.norm_heckeCoeff_le le_rfl
      (mod_cast hk : (2 : ℝ) ≤ k)
  obtain ⟨h_log_ge, h_log_le⟩ : -(4 * D.f) ≤ log ‖ℓ‖ ∧ log ‖ℓ‖ ≤ 4 * D.f :=
    abs_le.1 <| h_log.trans_eq <| by
      norm_num [finrank_eq_two_mul_card_infinitePlace, ← mul_assoc]
  have h_norm : ‖inner ℂ Y.trivialLift Y.trivialLift‖ =
      ‖C‖ * unitsCard * (∏ τ : D.Φ, (Y.rowLength τ).factorial : ℝ) * d * ‖ℓ‖ := by
    rw [h_inner, hookNumber_eq_prod_factorial, prod_empty fun i ↦ (Y.twistPlace i).q]
    simp
  refine ⟨norm_pos_iff.1 (by rw [h_norm]; positivity), log d + log ‖ℓ‖,
    by linarith [log_natCast_nonneg d], fun h_zero ↦ ?_, ?_⟩
  · -- In degree zero all basis polynomials are `1`, so the weight has dimension one.
    have hd_le : d ≤ 1 := card_le_one_iff.2 fun _ _ ↦
      linearIndependent_nablaBasis (R := ℂ).injective (by simp [Exchange.nablaBasis_eq_one, h_zero])
    simpa [hd_le.antisymm hd_pos] using h_log_le
  · rw [h_norm, ← log_prod (fun _ _ ↦ by positivity)]
    simp (disch := positivity) only [log_mul]
    ring

/-- Size of the conjugates of `‖φ‖²`, where `φ = trivialLift H .one` is the normalised theta lift to
the definite `U(n)` of the character `ν` of a pair `p = (ν, z)`, without twist. Let `K P = ℚ(i√d)`
be the imaginary quadratic field of the parameters. For `σ ∈ Aut(ℂ/K)` there is a constant `c` such
that for every critical pair `p` with `card n = 2 z ≥ 4` and `ν` of weight `-p.negWeight` there is a
real `r` with (a) `-4 f ≤ r`, (b) `r ≤ 4 f` if `p.negWeight τ = z` for all `τ` (`HasEmptyRow`), and
(c) `log ‖σ ‖φ‖²‖ = c + r + ∑ τ, jetSize (p.negWeight τ - z)`. Here
`jetSize j = log j! + j log (M / Ω)` with `M = D.M` and `Ω = P.bigOmega D.towerExp`, and `f` is the
number of infinite places `τ`. -/
lemma New.Data.CriticalPair.exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize
    {P : Parameters} (D : Data P) (n : Type)
    [Fintype n] [DecidableEq n] (σ : Gal(ℂ/K P)) :
    ∃ c : ℝ, ∀ (p : D.CriticalPair) (H : p.HasLiftRank n), ∃ r : ℝ,
      -(4 * D.f) ≤ r ∧
      (p.HasEmptyRow n → r ≤ 4 * D.f) ∧
      log ‖σ (‖trivialLift H TameChar.one‖ ^ 2)‖ = c + r + ∑ τ : D.Φ,
        D.jetSize (p.negWeight τ - p.z) := by
  -- `‖φ‖²` is an explicit multiple of `⟪A, A⟫`, whose conjugate is a multiple of the squared norm
  -- of the lift for conjugate data `Y`.
  obtain ⟨a, ha_pos : 0 < a, h_conj⟩ := exists_norm_map_inner_trivialLift_eq_mul D n σ
  obtain ⟨c, h_size⟩ := D.exists_log_norm_inner_trivialLift_eq n (D.levelPlaces .one) ⟨nofun⟩
  let vacuumFactor : ℝ := ‖σ (‖P.vacuumScale D.towerExp ^ card n‖ ^ 2 : ℝ)‖
  have h_vacuumFactor_pos : 0 < vacuumFactor := by simp [vacuumFactor]
  refine ⟨log vacuumFactor + log a + c, fun p H ↦ ?_⟩
  obtain ⟨Y, h_places, h_deg : ∀ τ : D.Φ,
    Y.rowLength (placePerm D.towerExp σ τ) = p.negWeight τ - p.z,
    h_inner⟩ :=
    h_conj p H
  let N : ℝ := ‖inner ℂ Y.trivialLift Y.trivialLift‖
  obtain ⟨h_ne, r, hr_ge, hr_le : (∀ τ : D.Φ, Y.rowLength τ = 0) → r ≤ 4 * D.f,
    h_log : log N = c + r + ∑ τ : D.Φ, log (Y.rowLength τ).factorial⟩ :=
    h_size Y p.z h_places H.1 H.2
  have hN_pos : 0 < N := norm_pos_iff.2 h_ne
  refine ⟨r, hr_ge, fun ⟨h_flat, _⟩ ↦ hr_le fun τ ↦ ?_, ?_⟩
  · obtain ⟨τ, rfl⟩ := (placePerm D.towerExp σ).surjective τ
    rw [h_deg, h_flat, Nat.sub_self]
  have h_norm : ‖σ (‖trivialLift H .one‖ ^ 2)‖ =
      vacuumFactor * D.M ^ p.rowLengthSum *
        ((√(P.bigOmega D.towerExp))⁻¹ ^ (2 * p.rowLengthSum) * a * N) := by
    rw [norm_trivialLift_sq_eq_mul_inner, map_mul, norm_mul, h_inner]
    simp [vacuumFactor, N]
  have h_fact : ∑ τ : D.Φ, log (Y.rowLength τ).factorial = ∑ τ : D.Φ,
    log (p.negWeight τ - p.z).factorial := by
    simp only [← h_deg, Equiv.sum_comp (placePerm D.towerExp σ) fun τ ↦
      log (Y.rowLength τ).factorial]
  have hΩ_pos : 0 < P.bigOmega D.towerExp := bigOmega_pos
  have hM_pos : 0 < D.M := NeZero.pos _
  have h_jet : ∑ τ : D.Φ, D.jetSize (p.negWeight τ - p.z) = ∑ τ : D.Φ,
    log (p.negWeight τ - p.z).factorial +
      p.rowLengthSum * (log D.M - log (P.bigOmega D.towerExp)) := by
    simp [jetSize, Finset.sum_add_distrib, Finset.sum_mul, log_div, hΩ_pos.ne', hM_pos.ne']
  rw [h_norm, h_jet]
  simp (disch := positivity) only [log_mul, log_pow, log_inv, log_sqrt, h_log, h_fact]
  push_cast
  ring

end AlgebraicPartConjugates

/-!
## Critical pairs with an empty row and the height of the squared norm of the lift

* `New.Data.exists_hasEmptyRow`: critical pairs with an empty row over a given character of weight
  zero.
* `New.Data.heightLe_norm_trivialLift_sq`: the height of the untwisted value of a main pair.
* `New.Data.CriticalPair.IsMainPair.negWeight_sub_z_mem_Icc`: the range of the jet degrees of a main
  pair.
-/

namespace New.Data

variable {P : Parameters} {D : Data P}

open Fintype Real WeilData CriticalPair AutChar

/-- Let `card n` be even and between `4` and the number `D.t = 5 * D.r` of the data `D`. Let
`χ = (μ, ψ)` be a character `μ` of `U(1)(𝔸)` of weight zero with its tame part `ψ`, which is trivial
off the chosen places. Then some critical pair `p = (ν, z)` has an empty row on `n`, has tame part
`ψ`, and has `ν υ ^ (card n / 2) = μ`, where `υ` is the splitting character on the norm-one ideles
(`New.rankTwist`). -/
lemma exists_hasEmptyRow (n : Type) [Fintype n] (h_four_le : 4 ≤ card n) (h_le_t : card n ≤ D.t)
    (h_even : 2 ∣ card n) (χ : tameChars D.finite_isChosen.toFinset) :
    ∃ p : D.CriticalPair, (rankTwist p.character n = χ.val.1 ∧ p.tamePart = χ.val.2) ∧ p.HasEmptyRow
      n := by
  -- Take `p.character = ν υ ^ (-z)` and the constant `negWeight` `z`, with `z = card n / 2`.
  obtain ⟨⟨ν, ψ⟩, h_weight : ν.HasWeight 0 ψ,
    h_tame : ∀ w ∉ D.finite_isChosen.toFinset, ψ w = 1⟩ := χ
  obtain ⟨z, hz : card n = 2 * z⟩ := h_even
  have h_weight_twist : (ν * (upsilonU1 ^ z)⁻¹).HasWeight (fun _ ↦ -(z : ℤ)) ψ := by
    have h_mul : (ν * (upsilonU1 ^ z)⁻¹).HasWeight (0 + -fun _ ↦ (z : ℤ)) (ψ * 1⁻¹) :=
      h_weight.mul (hasWeight_upsilonU1_pow z).inv
    rwa [zero_add, inv_one, mul_one] at h_mul
  have hz_mem : z ∈ Set.Icc 1 D.t := ⟨by lia, by lia⟩
  have hz_le : (z : ℝ) ≤ 4 * D.b :=
    calc (z : ℝ) ≤ D.t := mod_cast hz_mem.2
      _ ≤ 4 * D.b := D.le_of_hasLogBound
  let p : D.CriticalPair :=
    { character := ν * (upsilonU1 ^ z)⁻¹
      negWeight _ := z
      tamePart := ψ
      z := z
      hasWeight := h_weight_twist
      tamePart_eq_one w hw := h_tame w (by simpa using hw)
      z_mem := hz_mem
      le_negWeight _ := le_rfl
      negWeight_le _ := hz_le }
  have h_twist : rankTwist p.character n = ν := by simp [p, rankTwist, hz]
  have h_rank : p.HasLiftRank n := ⟨hz, show 2 ≤ z by lia⟩
  exact ⟨p, ⟨h_twist, rfl⟩, fun _ ↦ rfl, h_rank⟩

lemma CriticalPair.HasEmptyRow.hasLiftRank {p : D.CriticalPair} {n : Type} [Fintype n]
    (h_flat : p.HasEmptyRow n) :
    p.HasLiftRank n :=
  h_flat.2

/-- Let `p = (ν, z)` be a main pair for `j` (`IsMainPair`: `m < z ≤ r`, tame part `D.chiMLocal ^ j`,
and `w_j + r - t ≤ c ≤ w_j` at every infinite place, for the weight `-c` of `ν` and
`w_j = D.liftWeight j`). At every infinite place `τ`, the row length `c τ - z` lies between the
weight `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`, where `x = D.x` is the length of the prime sum. -/
lemma CriticalPair.IsMainPair.negWeight_sub_z_mem_Icc {p : D.CriticalPair} {j : ℕ}
    (hp : p.IsMainPair j) (τ : D.Φ) :
    ((p.negWeight τ - p.z : ℕ) : ℝ) ∈ Set.Icc (D.weight τ : ℝ) (D.weight τ + D.x ^ 42) := by
  -- As `z ≤ r`, the degree lies in `[w_j - t, w_j]`; and `κ + t ≤ w_j ≤ κ + x ^ 42`.
  have hz_le : p.z ≤ D.r := hp.z_mem.2
  have hc_le : p.negWeight τ ≤ D.liftWeight j τ := hp.negWeight_le τ
  have hc_ge : D.liftWeight j τ + D.r ≤ p.negWeight τ + D.t := hp.le_negWeight τ
  have h_gap : D.weight τ + D.t ≤ D.liftWeight j τ := by
    rw [D.liftWeight_eq j τ]
    linarith [D.k_add_t_add_one_le_halfGap, Nat.zero_le (j * D.gap), Nat.zero_le D.k]
  exact ⟨Nat.cast_le.2 (by omega),
    (Nat.cast_le.2 (by omega : p.negWeight τ - p.z ≤ D.liftWeight j τ)).trans
      (D.liftWeight_le_weight_add (by linarith [hp.j_mem.2]) τ)⟩

/-- Let `p = (ν, z)` be a main pair for `j`, with `m = D.m` the number of lifts, `r = D.r` the rank
of the target and `t = 5 r`. Take the squared norm `‖φ‖²` of the untwisted lift of `ν` to `U(2 z)`
as a constant family, indexed by the primes `l` with an isomorphism `ℂ ≃ ℚ̄_l`. Then it has height
(`New.HeightLe`) at most `denominatorBudget - ∑ τ, jetSize (κ τ)`. Here
`denominatorBudget = f a log³ b / (m k)`, with `f` the number of infinite places `τ`, `b = D.b` the
weight scale, `a = x b` for the length `x` of the prime sum and `k = r + 1 - m`; further
`κ τ = D.weight τ`, and `jetSize i = log i! + i log (M / Ω)` is the size of a derivative of order
`i`, with `M = D.M` and `Ω = P.bigOmega D.towerExp`. -/
lemma heightLe_norm_trivialLift_sq {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) :
    HeightLe (D.denominatorBudget - ∑ τ : D.Φ, D.jetSize (D.weight τ)) fun _ : PrimePadicIso ↦
      ‖trivialLift hp.hasLiftRank TameChar.one‖ ^ 2 := by
  -- Compare with the critical pair with an empty row `q = (υ ^ (-z), z)` of the same rank. The
  -- multiplier is `q.integralAlgebraicPart / ‖φ‖²`: its product with `‖φ‖²` is
  -- `q.integralAlgebraicPart`, integral at every prime, and in its conjugates the unknown constant
  -- of `exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize` cancels.
  obtain ⟨h_card : card (RankOneIndex p.z) = 2 * p.z, hz_two : 2 ≤ p.z⟩ := hp.hasLiftRank
  have h_card_le : card (RankOneIndex p.z) ≤ D.t := by
    have hz_le : p.z ≤ D.r := hp.z_mem.2
    rw [h_card, Data.t]
    lia
  obtain ⟨q, -, h_flat : q.HasEmptyRow (RankOneIndex p.z)⟩ :=
    D.exists_hasEmptyRow (RankOneIndex p.z) (by lia) h_card_le ⟨p.z, h_card⟩ 1
  let normSqP : ℂ := ‖trivialLift hp.hasLiftRank .one‖ ^ 2
  let normSqQ : ℂ := ‖trivialLift h_flat.2 .one‖ ^ 2
  let mult : ℂ := q.integralAlgebraicPart h_flat.2 .one / normSqP
  have h_conj (σ : Gal(ℂ/P.K)) : log ‖σ mult‖ ≤ D.denominatorBudget - ∑ τ,
    D.jetSize (D.weight τ) := by
    obtain ⟨c, hc⟩ := exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize D
      (RankOneIndex p.z) σ
    obtain ⟨r₀, -, hr₀_le : q.HasEmptyRow (RankOneIndex p.z) → r₀ ≤ 4 * D.f,
      h_log_q : log ‖σ normSqQ‖ = c + r₀ + ∑ τ, D.jetSize (q.negWeight τ - q.z)⟩ := hc q h_flat.2
    obtain ⟨r, hr_ge : -(4 * D.f) ≤ r, -,
      h_log_p : log ‖σ normSqP‖ = c + r + ∑ τ, D.jetSize (p.negWeight τ - p.z)⟩ :=
        hc p hp.hasLiftRank
    have h_size_q : ∑ τ, D.jetSize (q.negWeight τ - q.z) = 0 := by simp [h_flat, jetSize]
    have h_weight (τ : D.Φ) : D.weight τ ≤ p.negWeight τ - p.z :=
      mod_cast (hp.negWeight_sub_z_mem_Icc τ).1
    have h_size_p : ∑ τ, D.jetSize (D.weight τ) ≤ ∑ τ, D.jetSize (p.negWeight τ - p.z) :=
      Finset.sum_le_sum fun τ _ ↦ by simpa using D.jetSize_le_add (e := 0) (h_weight τ)
    have h_log_mult : log ‖σ mult‖ = log (D.chosenGroupOrder * q.denomBound ^ 2) +
        log ‖σ normSqQ‖ - log ‖σ normSqP‖ := by
      simp [mult, normSqP, normSqQ, CriticalPair.integralAlgebraicPart,
        toAutChar_one_and_toTwist_one_and_Q_one,
        denomBound, log_mul, log_div,
        NeZero.ne]
    have h_log_int : log (D.chosenGroupOrder * q.denomBound ^ 2) ≤ D.x ^ 33 :=
      (log_le_iff_le_exp (by simp [h_flat, denomBound, NeZero.pos])).2
        (chosenGroupOrder_mul_denomBound_sq_le h_flat)
    have h_budget : D.x ^ 33 + 8 * D.f ≤ D.denominatorBudget := D.le_of_hasLogBound
    linarith [hr₀_le h_flat]
  -- The multiplier takes the whole bound at infinity, and nothing is lost at the primes.
  refine .of_mul_le (H := mult) (α := D.denominatorBudget - ∑ τ, D.jetSize (D.weight τ)) (e := 0)
    (by simp [mult, normSqP]) (fun σ ↦ ?_) (fun ι ↦ ?_) (by simp)
  · -- `σ` has the same moduli as some `σ'` fixing `K`
    obtain ⟨σ', hσ'⟩ := P.exists_algEquiv_norm_eq σ
    exact (hσ' mult).trans_le (le_exp_of_log_le (h_conj σ'))
  · -- `integralAlgebraicPart` at the trivial character is integral at every prime
    have h_prod : mult * normSqP = q.integralAlgebraicPart h_flat.2 .one :=
      div_mul_cancel₀ _ (by simp [normSqP])
    change ‖ι.2 (mult * normSqP)‖ ≤ exp 0
    simp [h_prod, norm_integralAlgebraicPart_one_le_one]

end New.Data

end

end GrhPort0

-- New.OneLift.HeckeValues.TwistedValueHeights
section GrhPort1

/-!
# Heights of ratios of twisted to untwisted Hecke values via rank-one theta lifts

This file builds a test form (`New.DescentPair.IsTestForm`: integral above `ℓ` and orthogonal to the
false lifts) from class sums on four blocks of indices. Its pairing with the lift of a main pair has
small valuation at `ℓ`. With the bound for the denominators of the projections to the line of the
lift, this bounds the valuation of the squared norm of the twisted lift from above. Here
`New.HeightLe c y` says that the family `y ι`, one number for each `ι : ℂ ≃ ℚ̄_ℓ`, has height at
most `c`; the file bounds the heights of inverse ratios of twisted to untwisted Hecke values, with
twists along a family `θ` with `New.Data.IsRegularFamily`.

## Main definitions and results

* `New.Data.exists_isTestForm_le_norm_inner_trivialLift`: at every prime `l` coprime to `ϑ.normQ` of
  a twist `ϑ`, some test form has a pairing of small valuation with the lift
  `New.Data.CriticalPair.trivialLift` of a main pair.
* `New.Data.heightLe_inv_ratio`: the inverse ratios of a main pair have height at most
  `6 denominatorBudget - directionAmount`.
* `New.Data.exists_heckeValueProd_eq_mul_prod_ratio`: the quotient of the Hecke values
  `New.Data.heckeValueProd j` at a twist and at `1` as a product of ratios of L-values.
* `New.Data.heightLe_inv_heckeValueProd_div`: a bound for the height of the inverse of this
  quotient.

Notions from other files:
* `New.Data.CriticalPair`: An integer 1 ≤ z ≤ t and a character ν of U(1)(𝔸) of weight −c,
  z ≤ c(v) ≤ 4b, with tame part supported on the chosen places.
* `New.Data.CriticalPair.integralAlgebraicPart`: The product of
  `n_L = chosenGroupOrder * denomBound ^ 2` and the algebraic part `‖φ‖² / N(Q) ^ (2 z - 1)`
  (`New.Data.CriticalPair.algPart`); the first factor of `n_L` clears the orders of automorphism
  groups, the second the denominators of `φ`.
* `New.Data.CriticalPair.ratio`: The ratio |L(z, (νϑ^s)⁻¹)| / |L(z, ν⁻¹)| for a sign s (by default
  1), without the Euler factors at the level.

The data `D` over the parameters `P` supply the CM field `D.E`, with `f` infinite places and
`D.towerExp` its index in the tower over `K = ℚ(i√d)`, the natural numbers `m`, `k`, `r`, `t`, `M`
and `a`, and the reals `b`, `x`, `x₁` of the bounds. Here `M ^ f` is the norm of the product of the
chosen places, `x` the length of the prime sum, `denominatorBudget = f a log³ b / (m k)` and
`directionAmount` the sum over the infinite places `σ` of `jetSize (κ σ) - primeSum (κ σ) σ`, where
`κ = D.weight`, `jetSize` is the size of a derivative and `primeSum` measures its guaranteed
divisibility.

`P.vacuumScale D.towerExp` scales the vacuum of rank one to integral values, `P.jetScale D.towerExp`
scales Taylor series of theta functions, `modKernel` is the theta kernel given by a function on
matrices modulo an ideal and a polynomial, and `p.rowLengthSum` is `∑ τ, (p.negWeight τ - p.z)`.

## Relation to the literature

Norms of lifts of Hecke characters as L-values, their divisibility via congruences, and divisibility
at inert primes are known from the literature. Related work: Prasanna, Integrality of a ratio of
Petersson norms, 2006; Coates–Liang–Sujatha, Tate–Shafarevich group for elliptic curves with CM II,
2010 (after Katz, 1977); Y.-S. Lee, Hida family of theta lift from U(1) to definite U(2), 2024.
-/

noncomputable section

namespace New.Data

open Matrix Fintype Real Finset IsUltrametricDist Rows LValueData Submodule CriticalPair Exchange
  AutChar

variable {P : Parameters} {D : Data P}

/-- Let `u` be a norm-one adele, rational or with integral finite part congruent to `1` at the
places of `S`, or a product of such. Let `Γ` contain the rational points of `U(1)`, and let `K`
contain the principal level at places `w i ∈ S`. Then the finite part of `u`, as a `1 × 1` matrix,
lies in `Γ ⊔ K`. -/
lemma _root_.New.rationalU1_sup_integralU1_le_comap {E κ : Type} [Field E] [CMType E]
    {w : κ → FinPlace E} {S : Finset (FinPlace E)} (hS : ∀ i : κ, w i ∈ S)
    {Γ K : Subgroup (Gf E Unit)} (hΓ : stdRatPoints ≤ Γ) (hK : levelOf w ⊥ ≤ K)
    {fin : unitary (𝔸 E) →* Gf E Unit}
    (h_entry : ∀ (u : unitary (𝔸 E)) (i j : Unit), (fin u).val i j = (u : 𝔸 E).2) :
    rationalU1 ⊔ integralU1 S ≤ (Γ ⊔ K).comap fin := by
  refine sup_le ?_ ?_
  · rintro u ⟨γ, hγ⟩
    refine Γ.mem_sup_left (hΓ (mem_stdRatPoints_iff.2 fun i j ↦ ⟨γ, ?_⟩))
    exact (congrArg Prod.snd hγ).trans (h_entry u i j).symm
  · rintro u ⟨h_int, h_one⟩
    have h_mem : fin u ∈ stdLevel E Unit := mem_stdLevel.2 fun i j ↦ by rwa [h_entry]
    refine Γ.mem_sup_right (hK (mem_levelOf.2 ⟨h_mem, ?_⟩))
    have h_red (i : κ) : reduceAt (w i) ⟨(fin u).val () (), mem_stdLevel.1 h_mem () ()⟩ = 1 := by
      simpa only [h_entry] using h_one (w i) (hS i)
    ext i
    simpa using! h_red i

open QuotientGroup DoubleCoset IsMulCommutative in
/-- Orthogonality of characters on the classes of `U(1)(𝔸_f) = Gf E Unit`. Let `Γ` contain the
rational points, let `K` contain the principal level at the places `w i ∈ S`, let `K` be compact
open and `Γ \ U(1)(𝔸_f) / K` finite (`HasFiniteType`), and let all stabilisers be trivial, so that
`classSum Γ K` is the sum over chosen representatives of the classes. Let `l` be a prime and
`ι : ℂ → ℂ_l` an embedding. Then for every function `s` there are a translation `z` and a character
`χ` of weight zero, with tame part trivial off `S`, such that the class sum of
`g ↦ χ(det(g z)) · s(g z)`, divided by the class sum of `1`, has norm under `ι` at least that of
`s 1`. -/
theorem _root_.New.exists_norm_le_norm_twisted_classSum {l : ℕ} [Fact l.Prime] {E κ : Type}
    [Field E] [CMType E] (w : κ → FinPlace E)
    (S : Finset (FinPlace E)) (hS : ∀ i : κ, w i ∈ S) (ι : ℂ →+* ℂ_[l]) (s : Gf E Unit → ℂ)
    {Γ K : Subgroup (Gf E Unit)} (hΓ : stdRatPoints ≤ Γ) (hK : levelOf w ⊥ ≤ K) [HasFiniteType Γ K]
    (h_aut : ∀ g : Gf E Unit, classAut Γ K g = ⊥) :
    ∃ z : Gf E Unit, ∃ χ : tameChars S,
      ‖ι (s 1)‖ ≤ ‖ι
          (classSum Γ K (fun g : Gf E Unit ↦ χ.val.1.val (detFin 1 (g * z)) * s (g * z)) /
            classSum Γ K 1)‖ := by
  classical
  -- The group is commutative, so the double cosets are the cosets of `Γ ⊔ K`.
  have h_setoid : setoid Γ K = leftRel (Γ ⊔ K) := by
    ext x
    simp only [rel_iff, eq_comm, leftRel_apply, Γ.mem_sup, mul_left_comm x, eq_inv_mul_iff_mul_eq,
      mul_assoc]
  have : Finite (_root_.Quotient (leftRel (Γ ⊔ K))) := by
    rw [← h_setoid]
    exact HasFiniteType.finite_classes
  have : Fintype (Gf E Unit ⧸ Γ ⊔ K) := ofFinite (_root_.Quotient _)
  have h_sum (f : Gf E Unit → ℂ) : classSum Γ K f = ∑ o : Gf E Unit ⧸ Γ ⊔ K, f o.out :=
    calc classSum Γ K f = ∑ᶠ c : _root_.Quotient (setoid Γ K), f c.out := by
          simp only [classSum, h_aut, Subgroup.card_bot, Nat.cast_one, inv_one, one_smul]
          rfl
      _ = ∑ᶠ c : _root_.Quotient (leftRel (Γ ⊔ K)), f c.out := by rw [h_setoid]
      _ = ∑ o : Gf E Unit ⧸ Γ ⊔ K, f o.out := finsum_eq_sum_of_fintype _
  -- The finite part `fin` of a norm-one adele maps the rational points and the units of tame
  -- level `S` into `Γ ⊔ K`, so every character of the classes comes from a tame character.
  let fin : unitary (𝔸 E) →* Gf E Unit :=
    (scalarFin Unit).comp (Unitary.map ⟨MonoidHom.snd _ _, by simp⟩).toMonoidHom
  have h_entry (u : unitary (𝔸 E)) (i j : Unit) : (fin u).val i j = (u : 𝔸 E).2 := rfl
  have h_le : rationalU1 ⊔ integralU1 S ≤ (Γ ⊔ K).comap fin :=
    rationalU1_sup_integralU1_le_comap hS hΓ hK h_entry
  have h_det (g : Gf E Unit) : fin (detFin 1 g) = g := by
    ext
    simp [G.det, U.det, Gf.atPlace, h_entry]
    rfl
  have h_lift (ψ : AddChar (Additive (Gf E Unit ⧸ Γ ⊔ K)) ℂ) :
      ∃ χ : tameChars S, ∀ g : Gf E Unit, χ.val.1.val (detFin 1 g) = ψ (.ofMul ⟦g⟧) := by
    obtain ⟨χ, hχ⟩ : ∃ χ : tameChars S, ∀ u : unitary (𝔸 E), χ.val.1.val u = ψ (.ofMul ⟦fin u⟧) :=
      AutChar.exists_mem_tameChars (ψ.toMonoidHom.comp (QuotientGroup.map _ _ fin h_le))
    exact ⟨χ, fun g ↦ by rw [hχ, h_det]⟩
  choose χ hχ using h_lift
  -- Translate so that the representative of the trivial class becomes 1. By orthogonality the
  -- normalised class sums add up to `s 1`, and an ultrametric norm of a sum is at most one term's.
  let z : Gf E Unit := (1 : Gf E Unit ⧸ Γ ⊔ K).out⁻¹
  let term (ψ : AddChar (Additive (Gf E Unit ⧸ Γ ⊔ K)) ℂ) : ℂ :=
    classSum Γ K (fun g ↦ (χ ψ).val.1.val (detFin 1 (g * z)) * s (g * z)) / classSum Γ K 1
  have h_orth : ∑ ψ, term ψ = s 1 := by
    simp only [term, hχ, h_sum, ← sum_div]
    rw [sum_comm]
    simp [z, ← sum_mul, AddChar.sum_apply_eq_ite]
  obtain ⟨ψ, -, hψ⟩ : ∃ ψ ∈ univ, ‖∑ ψ', ι (term ψ')‖ ≤ ‖ι (term ψ)‖ :=
    exists_norm_finsetSum_le_of_nonempty univ_nonempty fun ψ ↦ ι (term ψ)
  rw [← map_sum, h_orth] at hψ
  exact ⟨z, χ ψ, hψ⟩

/-- Multiplicative pigeonhole. Let `V^{|G|} = ∏_χ a(χ)b(χ)` over a finite group `G`, and let `ι` be
a ring homomorphism into a normed field. Then every `ψ` has a factorisation `ψ = φχ` with
`‖ι V‖ ≤ ‖ι(a(φ)b(χ))‖`. -/
theorem exists_mul_eq_norm_map_le_norm_map_mul {G F : Type*} [Group G] [Fintype G] [NormedField F]
    (ι : ℂ →+* F) {a b : G → ℂ} {V : ℂ} (hV : V ^ Fintype.card G = ∏ χ : G, a χ * b χ) (ψ : G) :
    ∃ φ χ : G, φ * χ = ψ ∧ ‖ι V‖ ≤ ‖ι (a φ * b χ)‖ := by
  -- Take `χ` with `‖ι (a (ψ / χ) * b χ)‖` largest; `χ ↦ ψ / χ` permutes `G`, so the product of
  -- these sizes is `‖ι V‖ ^ card G`.
  obtain ⟨χ, -, h_max⟩ :=
    exists_max_image univ (fun χ ↦ ‖ι (a (ψ / χ) * b χ)‖) univ_nonempty
  refine ⟨ψ / χ, χ, div_mul_cancel ..,
    le_of_pow_le_pow_left₀ (n := card G) card_ne_zero (norm_nonneg _) ?_⟩
  calc ‖ι V‖ ^ card G = ∏ χ, ‖ι (a (ψ / χ) * b χ)‖ := by
        simp [← norm_pow, ← map_pow, hV, ← (Equiv.divLeft ψ).prod_comp a, prod_mul_distrib]
    _ ≤ ∏ _, ‖ι (a (ψ / χ) * b χ)‖ := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) h_max
    _ = ‖ι (a (ψ / χ) * b χ)‖ ^ card G := prod_const _

/-- The point form with vector `v`, supported on one class next to the point `h`, is integral at
`j : ℂ → ℂ_l`, for a prime `l`, if `v` has gauge at most one at `h`. The gauge `weylGauge` is the
largest `l`-adic norm of a coordinate of `h⁻¹ v`, in the representation of weight `O.columnCount`
twisted by the determinant powers `O.detExp`, with coordinates indexed by
`WeylIndex n O.columnCount`. -/
theorem pointForm_mem_integralForms {l : ℕ} [Fact l.Prime] {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] (j : PadicPlace l) {O : DescentPair E r n}
    {h : Gf E n} {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (.inl i)))}
    {hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective} {e : r ↪ n}
    {v : WeylIndex n O.columnCount → ℂ} (hv : weylGauge (p := l) O.columnCount O.detExp h v ≤ 1) :
    pointForm h hY e v ∈ LevelPlaces.LevelForm.integralForms j := by
  -- The form is supported on the class of `h * k` with `k` integral, which keeps the gauge.
  let k : stdLevel E n := pointLift hY e
  change deltaForm stdEmbFin _ O.levelChar (h * k) v ∈ _
  intro g
  refine (weylGauge_deltaForm_le LevelPlaces.isOfFinOrder_level_char).trans ?_
  rwa [weylGauge_mul_of_mem_integralAbove h (stdLevel_le_localLevel k.2)]

section ClassSum

variable {n : Type} [Fintype n] [DecidableEq n]
  {X : LValueData D.E n} {m : ℕ} {q : D.CriticalPair}

/-- For a pair `q = (ν, z)` that is flat (`HasEmptyRow`: the character has weight `-z` at every
infinite place, and the index type has `2 z ≥ 4` elements) on `Fin m` and a function `F` on
`U(m)(𝔸_f)` with values in the forms for `X`, this is `D.chosenGroupOrder` times the class sum over
`h` of `d / N(Q) ^ (m - 1) * ⟨1, d • Ξ h⟩ • F h`. Here `Ξ = trivialLift H.hasLiftRank ϑ` is the
normalised lift of `ν ϑ`, `d = q.denomBound`, `N(Q) = ϑ.normQ` is the norm of the modulus of `ϑ`,
and `⟨ , ⟩` is the pairing `gramForm`. -/
def CriticalPair.trivialLiftClassSum (H : q.HasEmptyRow (Fin m)) (ϑ : D.TameChar)
    (F : Gf D.E (Fin m) → X.descentPair.FormV) : X.descentPair.FormV :=
  D.chosenGroupOrder •
    stdClassSum (lValueData H.hasLiftRank ϑ).descentPair.levelGroup fun h ↦
      (q.denomBound / ϑ.normQ ^ (m - 1) *
        gramForm 1 ((q.denomBound : ℂ) • trivialLift H.hasLiftRank ϑ h)) • F h

/-- Let the pair `q = (ν, z)` be flat on `Fin m`, and fix a prime `l` with an embedding `ℂ → ℂ_l`
(`PadicPlace l`), of valuation ring `embValRing`. Let `l` be prime to the norm `ϑ.normQ` of the
modulus of `ϑ`. If `F` takes values in an `embValRing`-module `N` of forms for the lift data `X`,
then `N` contains `trivialLiftClassSum hq ϑ F`, the class sum of `F` over `U(m)` weighted by the
values of the lift of `ν ϑ`. -/
theorem CriticalPair.trivialLiftClassSum_mem {l : ℕ} [Fact l.Prime] {ϑ : D.TameChar}
    {F : Gf D.E (Fin m) → X.descentPair.FormV} (hq : q.HasEmptyRow (Fin m)) [PadicPlace l]
    (hl : l.Coprime ϑ.normQ) {N : Submodule embValRing X.descentPair.FormV}
    (hF : ∀ g : Gf D.E (Fin m), F g ∈ N) :
    trivialLiftClassSum hq ϑ F ∈ N := by
  -- `D.chosenGroupOrder` clears the orders of the stabilisers in the class sum, so it suffices that
  -- each summand lies in `N`; its scalar is a product of two integral numbers.
  have h_rank : card (Fin m) ≤ 2 * D.n D.m := hq.2.1.trans_le D.nat_le_of_hasLogBound
  have h_unit := hl.norm_natCast_eq_one ℂ_[l]
  have h_quot : (q.denomBound / ϑ.normQ ^ (m - 1) : ℂ) ∈ embValRing := by
    generalize ϑ.normQ = Nm at h_unit
    simp [← NNReal.coe_le_coe, norm_natCast_le_one, h_unit]
  -- In jet degree zero the group acts trivially, so the vector `1` has gauge at most one.
  have h_gram (g : Gf D.E (Fin m)) :
      gramForm 1 ((q.denomBound : ℂ) • trivialLift hq.2 ϑ g) ∈ embValRing :=
    gramForm_mem_embValRing _ (by simp [weylGauge, weylRep, schur_eq_one, hq])
      (denomBound_smul_trivialLift_mem_integralForms hq.2 ϑ _ hl g)
  exact smul_classSum_mem N (D.card_classAut_dvd_chosenGroupOrder h_rank levelOf_le_stdLevel)
    fun g ↦
    N.smul_mem ⟨_, mul_mem h_quot (h_gram g)⟩ (hF g)

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `ϑ` be a tame character, `g` a point of `Gf D.E Unit`, and `F` a map from `Gf D.E (Fin m)`
to the forms `X.descentPair.FormV`. Let the pair `q = (ν, z)` have an empty row on `Fin m`. Let a
conjugate-linear form `L` take at `F h` the value `B * (A * kernelForm g h i)`, for every `h` and
every coordinate `i` of the theta kernel at `(g, h)` of the lift data `lValueData` of `ν ϑ`. Then
`N * P.vacuumScale D.towerExp ^ m` times the value of `L` at the class sum
`trivialLiftClassSum hq ϑ F` is `B * integralAlgebraicPart * A`. Here
`N = stdClassSum chosenLevel 1` is the class sum of `1` on `U(1)` at the chosen level. -/
theorem CriticalPair.smul_apply_trivialLiftClassSum {ϑ : D.TameChar}
    {F : Gf D.E (Fin m) → X.descentPair.FormV} (hq : q.HasEmptyRow (Fin m)) (g : Gf D.E Unit)
    {A B : ℂ} {L : X.descentPair.FormV →L⋆[ℂ] ℂ}
    (h_pair : ∀ (h : Gf D.E (Fin m))
      (i : WeylIndex (Fin m) (lValueData hq.hasLiftRank ϑ).descentPair.columnCount),
      L (F h) = B * (A * (lValueData hq.hasLiftRank ϑ).kernelForm g h i)) :
    ((stdClassSum (lValueData hq.hasLiftRank ϑ).chosenLevel 1 * P.vacuumScale D.towerExp ^ m) • L)
        (trivialLiftClassSum hq ϑ F) =
      B * integralAlgebraicPart hq.hasLiftRank ϑ * A := by
  -- By adjointness `‖trivialLift‖²` is the class sum over `U(1)` of the pairing of the kernel with
  -- `trivialLift`, which does not depend on the point of `U(1)`, since the operators
  -- `normalizedCentralOp` fix `trivialLift`.
  let Y : LValueData D.E (Fin m) := lValueData hq.hasLiftRank ϑ
  have h_const (k : Gf D.E Unit) :
      inner ℂ (Y.kernelForm (k * g)) Y.trivialLift = inner ℂ (Y.kernelForm g) Y.trivialLift := by
    rw [mul_comm' k g, ← normalizedCentralOp_kernelForm, ← inner_normalizedCentralOp,
      normalizedCentralOp_trivialLift]
  have h_norm : (‖Y.trivialLift‖ : ℂ) ^ 2 = stdClassSum Y.chosenLevel fun _ ↦
      starRingEnd ℂ (inner ℂ (Y.kernelForm g) Y.trivialLift) := by
    simpa [map_classSum, normalizedDescent_eq_inner_kernelForm, h_const] using
      congrArg (starRingEnd ℂ) (Y.inner_trivialLift g Y.trivialLift)
  -- Both sides unfold to double class sums of double sums over coordinates, and these agree term
  -- by term by `h_pair`.
  simp [inner, LevelPlaces.LevelForm.innerAt_eq_stdClassSum, trivialLiftClassSum,
    integralAlgebraicPart,
    trivialLift,
    norm_smul, mul_pow, Y, h_norm, ← Complex.mul_conj', apply_eq_evalForm, map_classSum,
    ↓classSum_mul, mul_classSum, division_def, hq.1, gramForm_apply, mul_sum, sum_mul,
    dot_mulVec_eq_sum_sum, -norm_pow]
  congr! 6 with _ h
  rw [h_pair h]
  ring!

end ClassSum

/-- Let the pair `q = (ν, z)` be flat on `Fin m`, let `ϑ` be a tame character and `lValueData` the
data of the lift of `ν ϑ` from `U(1)` to `U(m)`. Every coordinate of its kernel at `(g, h)` is the
theta kernel `modKernelStdSpace`, with polynomial `1` and character `charV = ν ϑ υ ^ z` (`υ` the
splitting character), of the function `residueBlockDatum`, read modulo any multiple `𝔪` of
`levelModulus 2` through the residues `levelResidueAt`. This function is zero unless the residue at
each chosen place is the standard column, and is then the product over the twist places `w` of the
tame part at `w` of the determinant of the chosen row. -/
lemma CriticalPair.kernelForm_eq_modKernelStdSpace_of_hasEmptyRow {q : D.CriticalPair} {m : ℕ}
    (hq : q.HasEmptyRow (Fin m)) (ϑ : D.TameChar) {𝔪 : Modulus D.E}
    (h_le : 𝔪.ideal ≤ ((lValueData hq.hasLiftRank ϑ).levelModulus 2).ideal) (g : Gf D.E Unit)
    (h : Gf D.E (Fin m))
    (i : WeylIndex (Fin m) (lValueData hq.hasLiftRank ϑ).descentPair.columnCount) :
    (lValueData hq.hasLiftRank ϑ).kernelForm g h i =
      modKernelStdSpace (stdSpace D.E Unit) 1 (lValueData hq.hasLiftRank ϑ).descentPair.charV 𝔪
        (fun T : Matrix (Fin m) Unit 𝔪.ResidueRing ↦
          (lValueData hq.hasLiftRank ϑ).descentPair.residueBlockDatum
          fun w : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex ↦
            (T.map (Ideal.Quotient.factor h_le)).map (levelResidueAt w)) 1 (1, g) h := by
  have h_deg : (lValueData hq.hasLiftRank ϑ).rowLength = 0 := funext fun τ ↦ by simp [hq.1 τ]
  rw [kernelForm_of_rowLength_eq_zero _ _ _ h_deg, ← modKernel_factor h_le]

section Seesaw

variable {p q q₂ q₃ : D.CriticalPair}

/-- The chosen row of the second of the four blocks of `RankOneIndex z`, the block that carries the
twist. -/
def twistRow (z : ℕ) : Unit ↪ RankOneIndex z :=
  arbitraryIndexEmbedding.trans (.trans .inl (.trans .inr .inl))

open LevelPlaces in
/-- For a main pair `p` and a chosen place `i`, the column over the residue field at `i`, with rows
`RankOneIndex p.z`, made of the residue of `x₀` on the first block, of size `12`, and of a standard
basis vector on each of the other three blocks. -/
def testColumn (H : q.HasEmptyRow (Fin (2 * p.z - 20))) {j : ℕ} (hE : p.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hE.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (i : (lValueData hE.hasLiftRank ϑ).ChosenIndex) :
    Matrix (RankOneIndex p.z) Unit
      (ResField ((lValueData hE.hasLiftRank ϑ).descentPair.placeAt (.inl i))) :=
  fromRows
    (fromRows (x₀.map (modulusResidue _ (places_levelModulus_false.ge ⟨_, rfl⟩)))
      (fromRows (inclMatrix _ arbitraryIndexEmbedding) (inclMatrix _ arbitraryIndexEmbedding)))
    (inclMatrix _ (lValueData H.hasLiftRank .one).descentPair.incl)

/-- The column `testColumn` is injective as a linear map, since its last block is a standard basis
vector. -/
lemma testColumn_injective (hq : q.HasEmptyRow (Fin (2 * p.z - 20))) {j : ℕ} (hp : p.IsMainPair j)
    (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (i : (lValueData hp.hasLiftRank ϑ).ChosenIndex) :
    (testColumn hq hp ϑ x₀ i).mulVec.Injective := by
  intro v v' h_eq
  simp only [testColumn, fromRows_mulVec] at h_eq
  exact inclMatrix_mulVecLin_injective _ _ (funext fun k ↦ congrFun h_eq (.inr k))

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Seesaw factorisation at one point. Let `X` be the lift data of a main pair `p`, with point
`z = p.z`, at the twist `ϑ`; its `2 z` indices form blocks of sizes `12`, `4`, `4`, `2 z - 20`. Let
`q₂`, `q₃`, `q` be flat on the last three blocks; `q₂` is taken at `ϑ`, the other two at the trivial
character. Take the point form, supported on one class of `U(2 z)(𝔸_f)`, at the block diagonal point
`diag (1, h₂, h₃, h₁)`. Its datum is `testColumn` (`x₀` on the first block) at the chosen places and
reads the row `twistRow` of the second block at the places of the modulus of `ϑ`. Its vector `c` has
as polynomial `a` times the monomial `α` in the first block. If `χ` and the characters of the last
three blocks multiply to the character of `X`, then the inner product of the point form with the
theta kernel `X.kernelForm g`, for `g ∈ U(1)(𝔸_f)`, is `a` times a product of four theta kernels at
`g`, one for each block. The first, `modKernel`, belongs to `χ`, the indicator of `x₀` and `α`. -/
theorem inner_pointForm_kernelForm (hq : q.HasEmptyRow (Fin (2 * p.z - 20)))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (hq₃ : q₃.HasEmptyRow (Fin 4)) {j : ℕ}
    {α : NumberField.InfinitePlace D.E × Fin 12 × Unit →₀ ℕ} {χ : AutChar D.E}
    (hp : p.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    {c : WeylIndex (RankOneIndex p.z) (lValueData hp.hasLiftRank ϑ).descentPair.columnCount → ℤ}
    {a : ℂ}
    (h_pol : (lValueData hp.hasLiftRank ϑ).descentPair.fockPoly (star ((↑) ∘ c)) =
      a • renameRowsCols (Function.Embedding.trans .inl .inl : Fin 12 ↪ RankOneIndex p.z) id
        (monomial α 1))
    (h_char : χ * ((lValueData hq₂.hasLiftRank ϑ).descentPair.charV *
        (lValueData hq₃.hasLiftRank .one).descentPair.charV) *
          (lValueData hq.hasLiftRank .one).descentPair.charV =
      (lValueData hp.hasLiftRank ϑ).descentPair.charV)
    (g : Gf D.E Unit) (h₁ : Gf D.E (Fin (2 * p.z - 20))) (h₂ h₃ : Gf D.E (Fin 4))
    (i₁ : WeylIndex (Fin (2 * p.z - 20)) (lValueData hq.hasLiftRank .one).descentPair.columnCount)
    (i₂ : WeylIndex (Fin 4) (lValueData hq₂.hasLiftRank ϑ).descentPair.columnCount)
    (i₃ : WeylIndex (Fin 4) (lValueData hq₃.hasLiftRank .one).descentPair.columnCount) :
    let X : LValueData D.E (RankOneIndex p.z) := lValueData hp.hasLiftRank ϑ
    let u : D.TameChar := TameChar.one
    innerSLFlip ℂ (X.kernelForm g)
        (pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
          (testColumn_injective hq hp ϑ x₀) (twistRow p.z) ((↑) ∘ c)) =
      a * (modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 χ (X.levelModulus 1 false)
          (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1) *
        (lValueData hq₂.hasLiftRank ϑ).kernelForm g h₂ i₂ *
        (lValueData hq₃.hasLiftRank u).kernelForm g h₃ i₃ *
        (lValueData hq.hasLiftRank u).kernelForm g h₁ i₁) := by
  classical
  intro X u
  have h_not_chosen (i : X.TwistIndex) : ¬D.IsChosen (X.twistPlace i) :=
    (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl i.2)).2.1
  have h_no_twist : IsEmpty (D.levelPlaces u).TwistIndex := ⟨nofun⟩
  -- Read the data of the four blocks modulo the same `𝔪`.
  let 𝔪 : Modulus D.E := X.levelModulus 2
  have h_first : 𝔪.ideal ≤ (X.levelModulus 1 false).ideal := by
    simp [𝔪, New.LevelPlaces.levelModulus, sq, Ideal.mul_le_left.trans]
  have h_untwisted : 𝔪.ideal ≤ ((D.levelPlaces u).levelModulus 2).ideal := by
    simp +instances [𝔪, New.LevelPlaces.levelModulus, levelPlaces, X, ↓prod_of_isEmpty,
      Ideal.mul_le_left.trans]
  let Ψ₀ (T : Matrix (Fin 12) Unit 𝔪.ResidueRing) : ℂ :=
    Pi.single (M := fun _ ↦ ℂ) x₀ 1 (T.map (Ideal.Quotient.factor h_first))
  let Ψ₂ (T : Matrix (Fin 4) Unit 𝔪.ResidueRing) : ℂ :=
    (lValueData hq₂.hasLiftRank ϑ).descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor le_rfl)).map (levelResidueAt w)
  let Ψ₃ (T : Matrix (Fin 4) Unit 𝔪.ResidueRing) : ℂ :=
    (lValueData hq₃.hasLiftRank u).descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor h_untwisted)).map (levelResidueAt w)
  let Ψ₁ (T : Matrix (Fin (2 * p.z - 20)) Unit 𝔪.ResidueRing) : ℂ :=
    (lValueData hq.hasLiftRank u).descentPair.residueBlockDatum fun w ↦
      (T.map (Ideal.Quotient.factor h_untwisted)).map (levelResidueAt w)
  -- The datum of the point form is the product of the data of the four blocks.
  have h_datum (T : Matrix (RankOneIndex p.z) Unit 𝔪.ResidueRing) :
      pointFormDatum (O := X.descentPair) (testColumn hq hp ϑ x₀) (twistRow p.z)
          (fun i ↦ T.map (levelResidueAt i)) =
        Ψ₀ (T.submatrix (.inl ∘ .inl) id) *
          (Ψ₂ (T.submatrix ((.inl ∘ .inr) ∘ .inl) id) *
            Ψ₃ (T.submatrix ((.inl ∘ .inr) ∘ .inr) id)) *
          Ψ₁ (T.submatrix .inr id) := by
    obtain ⟨T, rfl⟩ := mk_surjective.comp_left.comp_left T
    -- Both sides are the same product over the twist places under a condition, block by block.
    simp [Modulus.matrix_eq_iff_map_modulusResidue_eq X.isConjApart_chosenPlace.injective
      X.ideal_levelModulus_one_false, ← ext_iff, DescentPair.residueBlockDatum, pointFormDatum, X,
        𝔪, Ψ₀, Ψ₁,
      Ψ₂, Ψ₃, Pi.single_apply, testColumn, twistRow, tamePart_eq_one, h_not_chosen, univ_eq_empty,
      forall_and, ← ite_and]
    congr! 1
    tauto
  rw [innerSLFlip_apply_apply, ← inner_conj_symm, ← X.normalizedDescent_eq_inner_kernelForm 1]
  -- `erw` identifies the space and the level data of `X.descentPair` with those of `X`.
  erw [normalizedDescent_pointForm, h_pol, ← modKernelBilin_apply]
  rw [mul_assoc (modKernel ..), ← h_char, ← modKernel_factor h_first,
    kernelForm_eq_modKernelStdSpace_of_hasEmptyRow hq₂ ϑ (𝔪 := 𝔪) le_rfl,
    kernelForm_eq_modKernelStdSpace_of_hasEmptyRow hq₃ u h_untwisted,
    kernelForm_eq_modKernelStdSpace_of_hasEmptyRow hq u h_untwisted]
  -- Join the four kernels by the seesaw identity.
  simp_rw [← modKernelStdSpace_block (.refl _)]
  rw [Complex.conj_conj, map_smul, smul_eq_mul, modKernelBilin_apply]
  congr! 3
  · simp [DescentPair.charW]
  · exact h_datum _
  · simp only [map_one, mul_one, rename_rename]
    rfl

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Let `l` be a prime, `p` a main pair for `j` with point `z = p.z`, whose `2 z` indices form
blocks of sizes `12`, `4`, `4`, `2 z - 20`, and `ϑ` a twist. Let `q` be flat on the last block. Take
the point forms at the block diagonal points `diag (1, h₂, h₃, h₁)` of `U(2 z)(𝔸_f)` whose datum is
`testColumn` at the chosen places and reads the row `twistRow` of the second block at the twist
places. Let their integer vector `c` be fixed by `weylRep`, the representation of weight
`columnCount` twisted by the powers `detExp` of the determinant, at every family `g` over the
infinite places `D.Φ`, over a field of characteristic zero, whose columns in the first block are
those of the identity. Then their class sum `trivialLiftClassSum` over `h₁`, weighted by the values
of the untwisted lift of `q`, is a test form (`IsTestForm`): integral above `l` and orthogonal to
the false lifts, the forms in the kernel of the descent to `U(1)`, in the image of the mean over the
residue units at the chosen places, that the Hecke polynomial of a split place `w` at
`liftHeckeRoot w` kills. -/
theorem isTestForm_trivialLiftClassSum_pointForm {l : ℕ} [Fact l.Prime]
    (hq : q.HasEmptyRow (Fin (2 * p.z - 20))) {j : ℕ} (hp : p.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    {c : WeylIndex (RankOneIndex p.z) (lValueData hp.hasLiftRank ϑ).descentPair.columnCount → ℤ}
    (h_fix : ∀ {R : Type} [Field R] [CharZero R] {g : D.Φ → GL (RankOneIndex p.z) R},
      (∀ (τ : D.Φ) (a : Fin 12) (b : RankOneIndex p.z),
        (g τ).val b (.inl (.inl a)) = if b = .inl (.inl a) then 1 else 0) →
      weylRep (lValueData hp.hasLiftRank ϑ).descentPair.columnCount
        (lValueData hp.hasLiftRank ϑ).descentPair.detExp
        g *ᵥ ((↑) ∘ c) = (↑) ∘ c)
    (h₂ h₃ : Gf D.E (Fin 4)) :
    (lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm l
      (trivialLiftClassSum hq .one fun h₁ : Gf D.E (Fin (2 * p.z - 20)) ↦
        pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
          (testColumn_injective hq hp ϑ x₀) (twistRow p.z) ((↑) ∘ c)) := by
  classical
  let X : LValueData D.E (RankOneIndex p.z) := lValueData hp.hasLiftRank ϑ
  let u : D.TameChar := TameChar.one
  have h_not_chosen (i : X.TwistIndex) : ¬D.IsChosen (X.twistPlace i) :=
    (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl i.2)).2.1
  have h_large : 45 < 2 * p.z := by
    have hz_gt : D.m < p.z := hp.z_mem.1
    have hm : 10000 ≤ D.m := D.ten_thousand_le_m
    omega
  have hu : l.Coprime u.normQ := .prod_right nofun
  have h_no_twist : IsEmpty (D.levelPlaces u).TwistIndex := ⟨nofun⟩
  have h_inj (i : X.ChosenIndex) : (testColumn hq hp ϑ x₀ i).mulVec.Injective :=
    testColumn_injective hq hp ϑ x₀ i
  let e : Unit ↪ RankOneIndex p.z := twistRow p.z
  let F (h₁ : Gf D.E (Fin (2 * p.z - 20))) : X.descentPair.FormV :=
    pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁)) h_inj e ((↑) ∘ c)
  change X.descentPair.IsTestForm l (trivialLiftClassSum hq u F)
  -- `F` is integral: the point is `1` on the first block, so it fixes the integral vector `c`.
  have h_int (v : PadicPlace l) (h₁ : Gf D.E (Fin (2 * p.z - 20))) :
      F h₁ ∈ LevelForm.integralForms v := by
    refine pointForm_mem_integralForms v ?_
    -- the coefficients are rational integers, and the point fixes them
    have h_cast : v.ιₚ ∘ Int.cast ∘ c = Int.cast ∘ c := funext fun i ↦ map_intCast v.ιₚ (c i)
    erw [weylGauge, h_cast, h_fix]
    · simp [pi_norm_le_iff_of_nonneg, norm_intCast_le_one]
    · simp [← map_inv, U.sum, Matrix.one_apply]
  refine ⟨fun v ↦ trivialLiftClassSum_mem hq hu (h_int v), fun w hw hS y hy ↦
    inner_eq_zero_symm.1 ?_⟩
  -- Pair the sum with a `y` in the image of the idempotent that the Hecke polynomial and the
  -- descent kill.
  -- Expanding `trivialLift` over `U(1)` gives a sum of periods, and these vanish.
  obtain ⟨⟨⟨y₀, h_good⟩, h_hecke⟩, h_theta⟩ := hy
  let X₁ : LValueData D.E (Fin (2 * p.z - 20)) := lValueData hq.2 u
  have h_period (g : Gf D.E Unit) :
      stdClassSum X₁.descentPair.levelGroup (fun x ↦
        starRingEnd ℂ (gramForm 1 (evalForm x (X₁.kernelForm g))) *
          innerSLFlip ℂ y (F x)) = 0 := by
    refine stdClassSum_period_eq_zero X.fitsParams_descentPair
      (by simpa [X, tamePart_eq_one, h_not_chosen] using! fun i ↦ ϑ.tamePart_ne_one _ i.2)
          (fun i v hv ↦ ?_)
        h_theta
      h_hecke (by simpa using by omega) (.refl _) h_inj
      (.toSpanSingleton _ _ ((↑) ∘ c) ∘ₛₗ (gramForm (κ := X₁.descentPair.columnCount)).flip 1)
      (fun g g' ζ hg ↦ ?_) (b := X₁.descentPair.charV) (𝔪 := X₁.levelModulus 2) ?_ (e' := e)
      (Ψ := fun T ↦ X₁.descentPair.residueBlockDatum fun i ↦ T.map (Rows.levelResidueAt i))
        (g := (1, g))
      (h₁ := U.blockSumOne (1, U.blockSumOne (h₂, h₃))) (one_mem _) (fun x ↦ ?_) rfl fun k hk ↦ ?_
    · -- `y` is killed by the hyperplane sums, since a main pair is ramified at the chosen places
      have h_chosen (i : X.descentPair.ChosenIndex) :
        X.descentPair.tamePart (X.descentPair.chosenPlace i) ≠ 1 := by
        have h_place : D.IsChosen (X.descentPair.chosenPlace i) :=
          D.isChosen_levelPlaces_chosenPlace ϑ i
        simpa [X, ϑ.toTameChar.tamePart_eq_one_of_isChosen h_place] using (hp.isRamified _).2
          h_place
      exact hyperplaneSum_apply_eq_zero_of_rank_one h_chosen ⟨y₀, h_good⟩ i v hv
    · -- equivariance: `g` fixes `c`, and `g'` acts trivially in weight zero
      suffices h_triv : gramForm ζ 1 = gramForm (conjWeylRep X₁.descentPair.columnCount 0 g' ζ) 1 by
        simp [conjWeylRep, X, h_fix, hg, Matrix.one_apply, h_triv]
      simp [conjWeylRep, weylRep, schur_eq_one, hq.1, X₁]
    · simp [places_levelModulus, X, X₁, u, levelPlaces, toAutChar_one_and_toTwist_one_and_Q_one]
    · -- in weight zero every coordinate of `kernelForm` is the same theta constant
      simp [X₁, kernelForm_of_rowLength_eq_zero, kernelVector, nablaBasis_eq_one, hq.1,
        _root_.funext_iff, gramForm_apply, ← apply_eq_evalForm, dot_mulVec_eq_sum_sum, ← mul_sum,
        ← sum_mul, DescentPair.charW]
      have h_block (a : Gf D.E (Fin 12 ⊕ Fin 4 ⊕ Fin 4)) :
          U.blockSumOne (a, x) = U.block (.refl _) (a, x) := rfl
      unfold F
      rw [h_block]
      ring
    · -- an element of the level fixes the unit column at the chosen places, hence both data
      have h_col (i : X₁.descentPair.ChosenIndex) :
          (stdLevel.reduceFamily X₁.descentPair.placeAt k (.inl i)).1 * inclMatrix _
            X₁.descentPair.incl =
            inclMatrix _ X₁.descentPair.incl :=
        mem_stabilizer_col_iff.1 ((mem_levelOf.1 hk).2 (.inl i) ⟨⟩)
      refine ⟨?_, by simpa using (map_block_eq_blockGL (reduceAt w) _ 1 k).1, fun i ↦ ?_⟩
      · simp [X₁, DescentPair.residueBlockDatum, ↓Matrix.map_mul, ↓reductionGL_map_modulusResidue,
          inv_mul_eq_iff_eq_mul_of_invertible, univ_eq_empty, -Sum.elim_inl]
        intro T
        congr! 3
        exact h_col _
      · simp
        erw [(map_block_eq_blockGL _ _ 1 k).2, fromBlocks_mul_fromRows]
        simpa +instances [testColumn, fromRows_ext_iff] using! h_col i
  -- Pull out the scalars and exchange the two class sums; the inner sums are the periods.
  simp [trivialLiftClassSum, CriticalPair.trivialLift, apply_eq_evalForm, LValueData.trivialLift,
    map_classSum, mul_assoc,
    ← mul_classSum, classSum_comm (K' := levelOf _ ⊥), ← innerSLFlip_apply_apply]
  simp only [X₁, h_period]
  simp [classSum]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Seesaw factorisation. Let `l` be a prime with a chosen embedding `ℂ → ℂ_l`. Let `p` be a main
pair for `j` with point `z = p.z`, and let `X` be the lift data of `p` at the twist `ϑ`, with `l`
prime to `ϑ.normQ`. Let `q₂`, `q₃`, `q` have empty row on blocks of sizes `4`, `4` and `2 z - 20`:
`q₂` is taken at `ϑ`, the other two at the trivial character. Let the monomial `α` have degree
`X.rowLength τ` at each infinite place `τ`, and let `χ` and the characters of the three blocks
multiply to that of `X`. Then there is a test form `Ξ` on `U(2 z)` at `l`. Its inner product with
the theta kernel `X.kernelForm g`, for `g ∈ U(1)(𝔸_f)`, times
`N ^ 3 * vacuumScale ^ (2 z - 20 + 8)`, is `∏ (X.rowLength τ)! / α!` times the three numbers
`integralAlgebraicPart` and the theta kernel `modKernel` of `χ`, the indicator of `x₀` and `α`. Here
`integralAlgebraicPart` is `chosenGroupOrder * denomBound ^ 2 * ‖φ‖² / N(Q) ^ (2 z' - 1)` for the
normalised lift `φ` of a pair with point `z'` at a twist of norm `N(Q)`, `N` is the class sum of `1`
over `X.chosenLevel`, `vacuumScale` scales the vacuum vector of the Weil representation of rank one
to integral values, and `x₀` is read modulo `X.levelModulus 1 false`, the product of the chosen
places. -/
theorem exists_isTestForm_inner_kernelForm_eq {l : ℕ} [Fact l.Prime]
    (hq : q.HasEmptyRow (Fin (2 * p.z - 20))) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (hq₃ : q₃.HasEmptyRow (Fin 4)) {j : ℕ}
    {α : NumberField.InfinitePlace D.E × Fin 12 × Unit →₀ ℕ} {χ : AutChar D.E} [PadicPlace l]
    (hp : p.IsMainPair j) (ϑ : D.Twist) (hl : l.Coprime ϑ.normQ)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (hα : ∀ τ : NumberField.InfinitePlace D.E,
      ∑ i : Fin 12, α (τ, i, ()) = (lValueData hp.hasLiftRank ϑ).rowLength τ)
    (h_char : χ * ((lValueData hq₂.hasLiftRank ϑ).descentPair.charV *
        (lValueData hq₃.hasLiftRank .one).descentPair.charV) *
          (lValueData hq.hasLiftRank .one).descentPair.charV =
      (lValueData hp.hasLiftRank ϑ).descentPair.charV) :
    let X : LValueData D.E (RankOneIndex p.z) := lValueData hp.hasLiftRank ϑ
    let u : D.TameChar := TameChar.one
    ∃ Ξ : X.descentPair.FormV,
      -- the pairing with the kernel of `X` is a product over the four blocks
      (∀ g : Gf D.E Unit,
        inner ℂ Ξ (X.kernelForm g) *
            (stdClassSum X.chosenLevel 1 ^ 3 * P.vacuumScale D.towerExp ^ (2 * p.z - 20 + 8)) =
          (∏ τ : NumberField.InfinitePlace D.E, (X.rowLength τ)! : ℕ) /
            α.prod (fun _ (k : ℕ) ↦ (k ! : ℂ)) * q.integralAlgebraicPart hq.hasLiftRank u *
            q₃.integralAlgebraicPart hq₃.hasLiftRank u *
            q₂.integralAlgebraicPart hq₂.hasLiftRank ϑ *
            modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 χ (X.levelModulus 1 false)
              (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1)) ∧
      -- `Ξ` is an integral test form
      X.descentPair.IsTestForm l Ξ := by
  classical
  -- The form is the class sum, against the lifts of the last three blocks, of a point form `F`
  -- whose vector `c` reads the coefficient of the monomial `α` in the first block.
  intro X u
  have hu : l.Coprime u.normQ := .prod_right nofun
  obtain ⟨c, h_pol, h_fix⟩ := exists_int_weylRep_invariant_fockPoly_eq_smul_monomial X
    (.trans .inl .inl) hα
  let F (h₁ : Gf D.E (Fin (2 * p.z - 20))) (h₂ h₃ : Gf D.E (Fin 4)) : X.descentPair.FormV :=
    pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
      (testColumn_injective hq hp ϑ x₀) (twistRow p.z) ((↑) ∘ c)
  -- The pairing of `F` with the kernel of `X` factors over the four blocks.
  have h_pair (g : Gf D.E Unit) (h₁ : Gf D.E (Fin (2 * p.z - 20))) (h₂ h₃ : Gf D.E (Fin 4))
      (i₁ : WeylIndex (Fin (2 * p.z - 20)) (lValueData hq.2 u).descentPair.columnCount)
      (i₂ : WeylIndex (Fin 4) (lValueData hq₂.2 ϑ).descentPair.columnCount)
      (i₃ : WeylIndex (Fin 4) (lValueData hq₃.2 u).descentPair.columnCount) :
      innerSLFlip ℂ (X.kernelForm g) (F h₁ h₂ h₃) =
        (∏ τ, (X.rowLength τ)! : ℕ) / α.prod (fun _ k ↦ (k ! : ℂ)) *
          (modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 χ (X.levelModulus 1 false)
              (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1) *
            (lValueData hq₂.2 ϑ).kernelForm g h₂ i₂ * (lValueData hq₃.2 u).kernelForm g h₃ i₃ *
            (lValueData hq.2 u).kernelForm g h₁ i₁) := by
    unfold F X u
    exact inner_pointForm_kernelForm hq hq₂ hq₃ hp ϑ x₀ h_pol h_char g h₁ h₂ h₃ i₁ i₂ i₃
  -- The class sum over the last block is a test form, and the two outer class sums keep both
  -- integrality and orthogonality to the false lifts.
  have h_test (h₂ h₃ : Gf D.E (Fin 4)) :
      X.descentPair.IsTestForm l (trivialLiftClassSum hq u fun h₁ ↦ F h₁ h₂ h₃) :=
    isTestForm_trivialLiftClassSum_pointForm hq hp ϑ x₀ h_fix h₂ h₃
  refine ⟨trivialLiftClassSum hq₂ ϑ fun h₂ ↦ trivialLiftClassSum hq₃ u fun h₃ ↦
    trivialLiftClassSum hq u fun h₁ ↦ F h₁ h₂ h₃, fun g ↦ ?_,
    fun v ↦ trivialLiftClassSum_mem hq₂ hl fun h₂ ↦ trivialLiftClassSum_mem hq₃ hu fun h₃ ↦
      (h_test h₂ h₃).1 v,
    fun w hw hS ↦ (restrictScalars_mem embValRing ..).1 <|
      trivialLiftClassSum_mem hq₂ hl fun h₂ ↦ trivialLiftClassSum_mem hq₃ hu fun h₃ ↦
        (h_test h₂ h₃).2 w hw hS⟩
  -- Sum out the three blocks one after the other.
  refine .trans ?_ (smul_apply_trivialLiftClassSum hq₂ g fun h₂ i₂ ↦
    smul_apply_trivialLiftClassSum hq₃ g fun h₃ i₃ ↦
    smul_apply_trivialLiftClassSum hq g fun h₁ i₁ ↦ h_pair g h₁ h₂ h₃ i₁ i₂ i₃)
  simp [-classSum_mul]
  ring!

end Seesaw

/-- The theta kernel `modKernel` of the datum given by a function `Ψ` modulo `𝔪` and a polynomial
`Q`, with the characters `a` and `b` that twist the action, is multiplied at `(g, h)` by
`ψ (det g)` when `b`, the character of the first group, is divided by `ψ`. -/
lemma modKernel_div_apply {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {s : r → ℤˣ} {s' : n → ℤˣ} (S : Space E r s)
    (T : Space E n s') (a b ψ : AutChar E) (𝔪 : Modulus E) (Ψ : Matrix n r 𝔪.ResidueRing → ℂ)
    (Q : MvPolynomial (NumberField.InfinitePlace E × n × r) ℂ) (g : G E s) (h : G E s') :
    modKernel S T a (b / ψ) 𝔪 Ψ Q g h = ψ.val g.det * modKernel S T a b 𝔪 Ψ Q g h := by
  simp [modKernel, pairTheta, pairWeil, division_def]
  ring

/-- For an embedding `ι` of `ℂ` in a normed field and `ρ ≠ 0`, the bound
`‖ι (V * ρ)‖ * a ≤ ‖ι y‖` is the bound `‖ι V‖ * a ≤ ‖ι (y / ρ)‖`. -/
lemma norm_map_mul_le_iff_le_div {F : Type*} [NormedField F] (ι : ℂ →+* F) {V y ρ : ℂ} {a : ℝ}
    (hρ : ρ ≠ 0) : ‖ι (V * ρ)‖ * a ≤ ‖ι y‖ ↔ ‖ι V‖ * a ≤ ‖ι (y / ρ)‖ := by
  have h_pos : 0 < ‖ι ρ‖ := norm_pos_iff.2 ((map_ne_zero ι).2 hρ)
  rw [map_mul, map_div₀, norm_mul, norm_div, le_div_iff₀ h_pos, mul_right_comm]

/-- Let `χ` run over the finite group `tameChars` of characters of `U(1)(𝔸)` of weight zero whose
tame part is trivial off the chosen places. Let the critical pairs `q₁ χ` and `q₃ χ` have empty row
(`HasEmptyRow`) on `n` and on `Fin 4`. Some geometric mean `L` over `χ` of the products of their
untwisted values `integralAlgebraicPart` is not zero, and its conjugates have size at most
`exp (x ^ 34) ^ 2`. -/
lemma exists_root_prod_integralAlgebraicPart {n : Type} [Fintype n] [DecidableEq n]
    [Fintype (tameChars D.finite_isChosen.toFinset)]
    {q₁ q₃ : tameChars D.finite_isChosen.toFinset → D.CriticalPair}
    (hq₁ : ∀ χ : tameChars D.finite_isChosen.toFinset, (q₁ χ).HasEmptyRow n)
    (hq₃ : ∀ χ : tameChars D.finite_isChosen.toFinset, (q₃ χ).HasEmptyRow (Fin 4)) :
    ∃ L : ℂ, L ≠ 0 ∧
      L ^ card (tameChars D.finite_isChosen.toFinset) =
        ∏ χ : tameChars D.finite_isChosen.toFinset,
          (q₃ χ).integralAlgebraicPart (hq₃ χ).hasLiftRank .one *
            (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one ∧
      ∀ σ : ℂ ≃+* ℂ, ‖σ L‖ ≤ exp (D.x ^ 34) ^ 2 := by
  obtain ⟨L, hL_pow⟩ : ∃ L : ℂ, L ^ card (tameChars D.finite_isChosen.toFinset) =
      ∏ χ, (q₃ χ).integralAlgebraicPart (hq₃ χ).hasLiftRank .one *
        (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one :=
    IsAlgClosed.exists_pow_nat_eq _ card_pos
  have h_pow_ne : L ^ card (tameChars D.finite_isChosen.toFinset) ≠ 0 := by
    simp [hL_pow, prod_eq_zero_iff]
  refine ⟨L, ne_zero_pow card_ne_zero h_pow_ne, hL_pow, fun σ ↦ ?_⟩
  -- By the pigeonhole principle `‖σ L‖` is bounded by a product of values at two characters.
  obtain ⟨φ, χ, -, h_le : ‖σ L‖ ≤
      ‖σ ((q₃ φ).integralAlgebraicPart (hq₃ φ).hasLiftRank .one *
        (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one)‖⟩ :=
    exists_mul_eq_norm_map_le_norm_map_mul (σ : ℂ →+* ℂ) hL_pow 1
  grw [h_le, map_mul, norm_mul, norm_map_integralAlgebraicPart_le (hq₃ φ),
    norm_map_integralAlgebraicPart_le (hq₁ χ), sq]

/-- A form with small pairing. Let `1 ≤ j ≤ m`, let `p` be a main pair for `j` (`IsMainPair`) and
`q₂ = (ν₂, 2)` a pair with empty row on `Fin 4`. There is a number `c₀ ≠ 0` whose conjugates have
size at most `exp (f m b / k + 3 x ^ 34)` such that, for every prime `l`, every embedding
`ιₚ : ℂ → ℂ_l` (`PadicPlace l`) and every twist `ϑ` with modulus prime to `l`, some test form `Ξ` on
`U(2 p.z)` has `v ⟪Ξ, φ⟫ ≤ v(c₀ · q₂.ratio ϑ) + localPrimeSumTotal l`. Here `φ` is the normalised
lift of the character of `p` times `ϑ`, `q₂.ratio ϑ = |L(2, (ν₂ ϑ)⁻¹)| / |L(2, ν₂⁻¹)|` without the
Euler factors at the level, `localPrimeSumTotal l` is the exponent of `l` that is forced on
derivatives of order `D.weight`, summed over the infinite places, and the valuation `v` of `ιₚ` is
written with norms. -/
theorem exists_isTestForm_le_norm_inner_trivialLift {j : D.LiftIndex} {p q₂ : D.CriticalPair}
    (hp : p.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4)) :
    ∃ c₀ : ℂ, c₀ ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) ∧
      ∀ (l : ℕ) [Fact l.Prime] [PadicPlace l] (ϑ : D.Twist), l.Coprime ϑ.normQ →
        ∃ Ξ : (lValueData hp.hasLiftRank ϑ).descentPair.FormV,
          (lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm l Ξ ∧
          ‖ιₚ (c₀ * q₂.ratio ϑ)‖ * (l : ℝ) ^ (-D.localPrimeSumTotal l) ≤
            ‖ιₚ (inner ℂ Ξ (CriticalPair.trivialLift hp.hasLiftRank ϑ))‖ := by
  -- Split the `2 z` indices of `p` into blocks of sizes 12 (the derivative), 4 (the twist), 4 and
  -- `2 z - 20` (the two factors of a character `ψ` of the classes of `U(1)`). A test form built on
  -- these blocks pairs with `trivialLift` to a sum of derivatives on the first block, weighted by
  -- `ψ`, times values of pairs with empty row on the other three. `c₀` is the product of the
  -- number `t` of `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`, the untwisted value `L_twist`
  -- of the second block and the geometric mean `L` of the values of the last two blocks.
  have fin : Fintype (tameChars D.finite_isChosen.toFinset) := ofFinite _
  have h_large : 10000 ≤ D.m := D.ten_thousand_le_m
  have h_free : ∀ g : Gf D.E Unit, classAut stdRatPoints D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (card_unit.trans_le D.nat_le_of_hasLogBound)
  obtain ⟨hz_gt : D.m < p.z, hz_le : p.z ≤ D.r⟩ := hp.z_mem
  -- Pairs with empty row for the last two blocks, one over every tame character.
  have h_card : card (Fin (2 * p.z - 20)) = 2 * (p.z - 10) := by
    rw [Fintype.card_fin]
    lia
  have h_card_le : card (Fin (2 * p.z - 20)) ≤ D.t := by
    rw [h_card, Data.t]
    lia
  have h_four_le : card (Fin 4) ≤ D.t := (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  have exists_last (χ : tameChars D.finite_isChosen.toFinset) : ∃ q : D.CriticalPair,
      (rankTwist q.character (Fin (2 * p.z - 20)) = χ.val.1 ∧ q.tamePart = χ.val.2) ∧
        q.HasEmptyRow (Fin (2 * p.z - 20)) :=
    D.exists_hasEmptyRow (Fin (2 * p.z - 20)) (by lia) h_card_le ⟨p.z - 10, h_card⟩ χ
  have exists_third (χ : tameChars D.finite_isChosen.toFinset) : ∃ q : D.CriticalPair,
      (rankTwist q.character (Fin 4) = χ.val.1 ∧ q.tamePart = χ.val.2) ∧ q.HasEmptyRow (Fin 4) :=
    D.exists_hasEmptyRow (Fin 4) (by simp) h_four_le (by simp) χ
  choose q₁ hχ₁ hq₁ using exists_last
  choose q₃ hχ₃ hq₃ using exists_third
  -- The jet degrees `p.negWeight τ - p.z` of `p` lie in the range where
  -- `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` applies.
  obtain ⟨t, ht_ne, ht, h_depth⟩ := D.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff
    (fun τ ↦ p.negWeight τ - p.z)
    fun τ ↦ Set.mem_Icc.1 (hp.negWeight_sub_z_mem_Icc τ)
  obtain ⟨L, hL_ne, hL_pow, hL_le⟩ := exists_root_prod_integralAlgebraicPart hq₁ hq₃
  let L_twist : ℂ := q₂.integralAlgebraicPart hq₂.2 .one
  refine ⟨t * L_twist * L, by simp [L_twist, ht_ne, hL_ne], fun σ ↦ ?_, ?_⟩
  · calc ‖σ (t * L_twist * L)‖ = ‖σ t‖ * ‖σ L_twist‖ * ‖σ L‖ := by
          simp only [map_mul, norm_mul]
      _ ≤ exp (D.f * D.m / D.k * D.b) * exp (D.x ^ 34) * exp (D.x ^ 34) ^ 2 := by
          gcongr
          exacts [ht σ, norm_map_integralAlgebraicPart_le hq₂ σ, hL_le σ]
      _ = exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34) := by
          simp only [sq, ← exp_add]
          ring_nf
  intro l _ _ ϑ hl
  let N : ℕ := Nat.card (StdClasses (n := Unit) D.chosenLevel)
  -- On the first block `h_depth` gives a point `x₀` and a monomial `α`; `s` is their kernel.
  let χ₀ : AutChar D.E :=
    (lValueData hp.hasLiftRank ϑ).descentPair.charV / (lValueData hq₂.2 ϑ).descentPair.charV
  obtain ⟨α, x₀, hα, h_coeff⟩ :=
    h_depth (D.twistModulus ϑ 1 false) (D.ideal_untwistedModulus_eq_span.trans (by simp)) l
  let s (g : Gf D.E Unit) : ℂ :=
    modKernel (stdSpace ..) (stdSpace ..) 1 χ₀ _ (Pi.single x₀ 1) (.monomial α 1) (1, g) 1
  -- Averaging: a character `ψ` whose twisted mean of `s` is as large as `s 1`, and a
  -- factorisation `ψ = ψ₃ ψ₁` whose product of values is as large as `L`.
  have h_chosen (i : (D.levelPlaces ϑ).ChosenIndex) :
      (D.levelPlaces ϑ).chosenPlace i ∈ D.finite_isChosen.toFinset :=
    D.finite_isChosen.mem_toFinset.2 (D.isChosen_levelPlaces_chosenPlace ϑ i)
  obtain ⟨z, ψ, h_avg⟩ := exists_norm_le_norm_twisted_classSum (D.levelPlaces ϑ).chosenPlace _
    h_chosen ιₚ s le_rfl le_rfl h_free
  obtain ⟨ψ₃, ψ₁, hψ, hL_l⟩ := exists_mul_eq_norm_map_le_norm_map_mul ιₚ hL_pow ψ
  -- The characters of the four blocks multiply to that of the lift data of `p`, as `ψ = ψ₃ ψ₁`.
  obtain ⟨Ξ, h_pair, h_test⟩ := exists_isTestForm_inner_kernelForm_eq (hq₁ ψ₁) hq₂ (hq₃ ψ₃)
    (χ := χ₀ / ψ.1.1) hp ϑ hl x₀ hα
    (by simp [χ₀, DescentPair.charV, ← hψ, hχ₁, hχ₃, toAutChar_one_and_toTwist_one_and_Q_one,
      div_div, mul_assoc])
  refine ⟨Ξ, h_test, ?_⟩
  have hN : stdClassSum (lValueData hp.hasLiftRank ϑ).chosenLevel 1 = (N : ℂ) := by
    change stdClassSum D.chosenLevel 1 = _
    simp [classSum, h_free, N, ↓ finsum_eq_sum_of_fintype]
    rfl
  -- The scaled Taylor coefficient bounded below in `h_coeff` is `s 1` times the scalar `c`.
  let c : ℂ := P.vacuumScale D.towerExp ^ 12 / t * (∏ τ, (p.negWeight τ - p.z).factorial :) *
    ((starRingEnd ℂ D.piMBar.1.1 * P.jetScale D.towerExp) ^ α.degree / α.prod fun _ k ↦
      (k.factorial : ℂ))
  have h_lower : (l : ℝ) ^ (-D.localPrimeSumTotal l) ≤ ‖ιₚ c‖ * ‖ιₚ (s 1)‖ := by
    simpa [c, s, MvPowerSeries.coeff_apply, Space.jetSeries_apply, modKernel, pairTheta, pairWeil,
      modDatum, mul_assoc, Prod.mk_one_one] using! h_coeff
  set W : ℂ := (q₃ ψ₃).integralAlgebraicPart (hq₃ ψ₃).2 .one * (q₁ ψ₁).integralAlgebraicPart
    (hq₁ ψ₁).2 .one
  set A : ℂ :=
    stdClassSum (lValueData hp.hasLiftRank ϑ).chosenLevel
        (fun g ↦ ψ.1.1.1 (detFin 1 (g * z)) * s (g * z)) /
      stdClassSum (lValueData hp.hasLiftRank ϑ).chosenLevel 1
  -- By adjointness the pairing with `trivialLift` is the class sum of the pairings of `h_pair`,
  -- whose kernels are `ψ` times `s`. The factor `t` cancels the `/ t` of `c`, and dividing by
  -- `q₂.ratio` turns the twisted value `q₂.integralAlgebraicPart hq₂.2 ϑ` into the untwisted value
  -- `L_twist`.
  have h_inner : t * L_twist * W * (c * A) =
      N ^ 2 * inner ℂ Ξ (CriticalPair.trivialLift hp.hasLiftRank ϑ) / q₂.ratio ϑ := by
    let V : ℂ := P.vacuumScale D.towerExp
    let J : ℂ := (starRingEnd ℂ D.piMBar.1.1 * P.jetScale D.towerExp) ^ p.rowLengthSum
    let T : ℂ := (∏ τ, (p.negWeight τ - p.z).factorial :) / α.prod fun _ k ↦ (k.factorial : ℂ)
    let I : ℂ := inner ℂ Ξ (lValueData hp.hasLiftRank ϑ).trivialLift
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    -- Each pairing with the kernel is a constant times `ψ (det g) * s g`; sum over the classes.
    have h_term (g : Gf D.E Unit) :
        inner ℂ Ξ ((lValueData hp.hasLiftRank ϑ).kernelForm g) * (N ^ 3 * V ^ (2 * p.z - 20 + 8)) =
          T * W * q₂.integralAlgebraicPart hq₂.2 ϑ * (ψ.1.1.1 (detFin 1 g) * s g) := by
      rw [← hN, h_pair, modKernel_div_apply, mul_assoc (_ / _),
        mul_comm (integralAlgebraicPart (hq₁ ψ₁).2 _)]
      rfl
    have h_sum : I * (N ^ 3 * V ^ (2 * p.z - 20 + 8)) =
        T * W * q₂.integralAlgebraicPart hq₂.2 ϑ * (A * N) := by
      have h_adjoint : I = stdClassSum (lValueData hp.hasLiftRank ϑ).chosenLevel fun g ↦
          inner ℂ Ξ ((lValueData hp.hasLiftRank ϑ).kernelForm (g * z)) := by
        unfold I
        rw [trivialLift_eq_stdClassSum_translate _ z]
        exact map_classSum (innerSL ℂ Ξ) _
      rw [← hN, div_mul_cancel₀ _ (hN.trans_ne hN_ne), hN, h_adjoint, classSum_mul, mul_classSum]
      simp only [h_term]
    -- The scalars of `c` and of `trivialLift` agree up to `T / t` and a power of `V`.
    have h_c : c = V ^ 12 / t * T * J := by
      have h_degree : α.degree = p.rowLengthSum := by
        simp [α.degree_eq_sum, sum_prod_type, hα]
      simp only [c, V, T, J, h_degree]
      ring
    have h_lift : inner ℂ Ξ (CriticalPair.trivialLift hp.hasLiftRank ϑ) =
        V ^ 12 * V ^ (2 * p.z - 20 + 8) * J * I := by
      have h_card : card (RankOneIndex p.z) = 12 + (2 * p.z - 20 + 8) := by
        simp only [card_sum, Fintype.card_fin]
        ring
      rw [CriticalPair.trivialLift, inner_smul_right, h_card, pow_add]
      rfl
    have h_twist_ne : q₂.integralAlgebraicPart hq₂.2 ϑ ≠ 0 := by simp
    rw [ratio_eq_integralAlgebraicPart_div hq₂.2, h_lift, h_c, div_div_eq_mul_div,
      eq_div_iff h_twist_ne]
    apply mul_left_cancel₀ hN_ne
    linear_combination -(L_twist * V ^ 12 * J) * h_sum +
      N * L_twist * W * V ^ 12 * T * J * A * q₂.integralAlgebraicPart hq₂.2 ϑ *
        mul_inv_cancel₀ ht_ne
  rw [norm_map_mul_le_iff_le_div ιₚ (q₂.ratio_ne_zero ϑ 1)]
  calc ‖ιₚ (t * L_twist * L)‖ * (l : ℝ) ^ (-D.localPrimeSumTotal l)
      ≤ ‖ιₚ (t * L_twist)‖ * ‖ιₚ W‖ * (‖ιₚ c‖ * ‖ιₚ A‖) := by
        grw [map_mul, norm_mul, h_lower, hL_l, h_avg]
    _ = ‖ιₚ (N ^ 2 * inner ℂ Ξ (CriticalPair.trivialLift hp.hasLiftRank ϑ) / q₂.ratio ϑ)‖ := by
        simp only [← h_inner, map_mul, norm_mul]
    _ ≤ ‖ιₚ (inner ℂ Ξ (CriticalPair.trivialLift hp.hasLiftRank ϑ) / q₂.ratio ϑ)‖ := by
        -- the class number `N` is an integer
        rw [mul_div_assoc, ← Nat.cast_pow, map_mul, norm_mul, map_natCast]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)

/-- Let `θ ι` be `m`-fold twists (characters of weight zero whose first `m` powers are ramified at
every place of the modulus), one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. Let them form a
regular family (`IsRegularFamily`): the modulus is prime to `l`, the inverse ratios of `L`-values of
ramified pairs have height at most the second cut-off `x₁ = D.x₁`, and the logarithmic denominators
of projections to lifts add up over `l` to at most `denominatorBudget`. Let `p = (ν, z)` be a main
pair for `j` (`IsMainPair`) and `p.ratio ϑ = |L(z, (ν ϑ)⁻¹)| / |L(z, ν⁻¹)|`, without the Euler
factors at the level. Then the family over `ι` of the inverse ratios at `ϑ = (θ ι) ^ j` has height
(`New.HeightLe`) at most `6 denominatorBudget - directionAmount`. Here
`denominatorBudget = f a log³ b / (m k)`. -/
theorem heightLe_inv_ratio {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
    (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j) :
    HeightLe (6 * D.denominatorBudget - D.directionAmount) fun ι : PrimePadicIso ↦
      (p.ratio ((θ ι).powTwist j))⁻¹ := by
  -- Up to a power of `N(Q)`, the inverse ratio is `‖φ₁‖² / ‖φ‖²` for the untwisted lift `φ₁` and
  -- the twisted lift `φ`. With test forms `Ξ`, `Ξ'` at `ι` and at its conjugate it is the product
  -- of four factors: `‖φ₁‖²`, `⟪pr Ξ, pr Ξ'⟫`, `1 / ρ²` and `ρ² / (⟪Ξ, φ⟫ ⟪φ, Ξ'⟫)`, where `pr`
  -- projects to the line of `φ` and `ρ = q₂.ratio`. Their heights add.
  have h_large : 10000 ≤ D.m := D.ten_thousand_le_m
  have h_rank : p.HasLiftRank (RankOneIndex p.z) := hp.hasLiftRank
  -- The pair `q₂` with empty row over `D.chiM` is ramified and gives the ratio `ρ`.
  have h_tame (w : FinPlace D.E) (hw : w ∉ D.finite_isChosen.toFinset) : D.chiMLocal w = 1 :=
    D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw)
  have h_four_le : card (Fin 4) ≤ D.t := (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  obtain ⟨q₂, hχ₂, hq₂⟩ := D.exists_hasEmptyRow (Fin 4) (by simp) h_four_le (by simp)
    ⟨(D.chiM, D.chiMLocal), D.chiM_hasWeight, h_tame⟩
  have h_ram : q₂.IsRamified := by
    simpa [CriticalPair.IsRamified, hχ₂] using
      D.chiMLocal_zpow_ne_one_iff_isChosen 1 one_ne_zero (by omega)
  obtain ⟨c₀, hc₀_ne, hc₀_small, h_test⟩ := exists_isTestForm_le_norm_inner_trivialLift hp hq₂
  have h_budget : D.f * D.m / D.k * D.b + 3 * D.x ^ 34 ≤ D.denominatorBudget := D.le_of_hasLogBound
  have hc₀_le (σ : ℂ ≃+* ℂ) : ‖σ c₀‖ ≤ exp D.denominatorBudget :=
    (hc₀_small σ).trans (exp_le_exp.2 h_budget)
  let φ (ι : PrimePadicIso) := CriticalPair.trivialLift h_rank ((θ ι).powTwist j)
  let ρ (ι : PrimePadicIso) : ℂ := q₂.ratio ((θ ι).powTwist j)
  -- Multiply the bounds at `ι` and at its conjugate; `ρ` is real.
  have exists_tests (ι : PrimePadicIso) :
      ∃ Ξ Ξ', (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.1 Ξ ∧
        (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.1 Ξ' ∧
        ‖ι.2 (c₀ * star c₀ * ρ ι ^ 2)‖ * ((ι.1 : ℝ) ^ (-D.localPrimeSumTotal ι.1)) ^ 2 ≤
          ‖ι.2 (inner ℂ Ξ (φ ι) * inner ℂ (φ ι) Ξ')‖ := by
    obtain ⟨Ξ, hΞ, h_le⟩ := @h_test ι.1 _ ⟨complexToCp ι.2⟩ ((θ ι).powTwist j) (hθ.coprime ι)
    obtain ⟨Ξ', hΞ', h_le'⟩ := @h_test ι.1 _ ⟨(complexToCp ι.2).comp starRingAut.toRingHom⟩
      ((θ ι).powTwist j) (hθ.coprime ι)
    refine ⟨Ξ, Ξ', hΞ, hΞ', ?_⟩
    have h_mul : ‖ι.2 (c₀ * ρ ι)‖ * ι.1 ^ (-D.localPrimeSumTotal ι.1) *
        (‖ι.2 (star c₀ * ρ ι)‖ * ι.1 ^ (-D.localPrimeSumTotal ι.1)) ≤
        ‖ι.2 (inner ℂ Ξ (φ ι))‖ * ‖ι.2 (inner ℂ (φ ι) Ξ')‖ := by
      simpa [φ, ρ, star_ratio] using
        mul_le_mul h_le h_le' (by positivity) (norm_nonneg _)
    simp only [map_mul, map_pow, norm_mul, norm_pow] at h_mul ⊢
    linarith
  choose Ξ Ξ' hΞ hΞ' h_both using exists_tests
  have hρ (ι : PrimePadicIso) : ρ ι ≠ 0 := q₂.ratio_ne_zero ((θ ι).powTwist j) 1
  have h_pos (ι : PrimePadicIso) : 0 < ‖ι.2 (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι))‖ := by
    have h_ne : ι.2 (c₀ * star c₀ * ρ ι ^ 2) ≠ 0 := by simp [hc₀_ne, hρ]
    exact lt_of_lt_of_le (by have := ι.1.2.pos; positivity) (h_both ι)
  -- The second factor: few congruences.
  obtain ⟨γ, hγ⟩ := hθ.exists_denominator_bound j
  have h_proj : HeightLe D.denominatorBudget fun ι ↦
      inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)) := by
    refine .of_le hγ.sum_le fun ι ↦ ?_
    have h_line : (ℂ ∙ (lValueData h_rank ((θ ι).powTwist j)).trivialLift) = ℂ ∙ φ ι :=
      (span_singleton_smul_eq
        (left_ne_zero_of_smul (trivialLift_ne_zero h_rank .one)).isUnit _).symm
    simpa only [h_line] using (hγ.hasDenominatorsLe ι).mainPair p hp (hΞ ι) (hΞ' ι)
  -- The fourth factor: small pairings, with the multiplier `c₀ * star c₀`.
  have h_pair : HeightLe (2 * D.denominatorBudget + ∑ τ, D.primeSum (D.weight τ) τ) fun ι ↦
      ρ ι ^ 2 / (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι)) := by
    refine .of_mul_le (H := c₀ * star c₀) (α := D.denominatorBudget + D.denominatorBudget)
      (e := fun l ↦ 2 • (D.localPrimeSumTotal l * log l))
        (mul_ne_zero hc₀_ne (star_ne_zero.2 hc₀_ne))
      (fun σ ↦ ?_) (fun ι ↦ ?_) fun T hT ↦ ?_
    · rw [exp_add, map_mul]
      exact norm_mul_le_of_le (hc₀_le σ) (hc₀_le (.trans starRingAut σ))
    · have h_exp : ((ι.1 : ℝ) ^ (-D.localPrimeSumTotal ι.1)) ^ 2 =
          (exp (2 • (D.localPrimeSumTotal ι.1 * log ι.1)))⁻¹ := by
        rw [rpow_def_of_pos (mod_cast ι.1.2.pos), Real.exp_nsmul, ← inv_pow, ← Real.exp_neg,
          mul_neg, mul_comm]
      rw [← mul_div_assoc, map_div₀, norm_div, div_le_iff₀' (h_pos ι), ← div_le_iff₀ (exp_pos _),
        div_eq_mul_inv, ← h_exp]
      exact h_both ι
    · linarith [D.sum_localPrimeSumTotal_mul_log_le T hT]
  refine ((((heightLe_norm_trivialLift_sq hp).mul h_proj).mul
    ((hθ.height_le j q₂ 1 h_ram).pow 2)).mul h_pair).mono ?_ fun ι ↦ ?_
  · rw [directionAmount, sum_sub_distrib, Nat.cast_ofNat]
    linarith [(D.le_of_hasLogBound : D.x₁ ≤ D.denominatorBudget)]
  -- `‖φ‖²` is the product of the two pairings over the pairing of the projections.
  have h_ne : inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι) ≠ 0 := fun h ↦ by simpa [h] using h_pos ι
  have h_norm : inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)) =
      inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι) / (‖φ ι‖ : ℂ) ^ 2 := by
    rw [inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.2 (starProjection_apply_mem ..), starProjection_singleton,
      inner_smul_right]
    simp [field]
  have h_four : (p.ratio ((θ ι).powTwist j))⁻¹ =
      (((θ ι).powTwist j).normQ ^ (card (RankOneIndex p.z) - 1) : ℕ) *
        ((‖CriticalPair.trivialLift h_rank .one‖ : ℂ) ^ 2 *
          inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)) *
          (ρ ι)⁻¹ ^ 2 * (ρ ι ^ 2 / (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι)))) := by
    have h_value : (p.ratio ((θ ι).powTwist j))⁻¹ =
        (((θ ι).powTwist j).normQ ^ (card (RankOneIndex p.z) - 1) : ℕ) *
          ((‖CriticalPair.trivialLift h_rank .one‖ : ℂ) ^ 2 / (‖φ ι‖ : ℂ) ^ 2) := by
      have h_one : (TameChar.one : D.TameChar).normQ = 1 := by
        simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
      rw [ratio_eq_algPart_div h_rank, inv_div, algPart, algPart, h_one, Nat.cast_one, one_pow,
        div_one, div_div_eq_mul_div, Nat.cast_pow, mul_comm, mul_div_assoc]
    have hρι : ρ ι ≠ 0 := hρ ι
    rw [h_value, h_norm]
    generalize inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι) = pairings at h_ne
    field_simp
  -- The power of `N(Q)` is an integer, so it has norm at most one.
  refine (congrArg (‖ι.2 ·‖) h_four).trans_le ?_
  rw [map_mul, norm_mul, map_natCast]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)

/-- Let `1 ≤ j ≤ m`, and let `exchangePair j none = (ν_j, z_*)` be the pair made from the character
of the `j`-th lift, of tame part `D.chiMLocal ^ j`, at the point
`z_* = mainPairPoint = 7 (m / 2) + k / 2`, where `m = D.m` and `k = D.r + 1 - m`. For
`7 (m / 2) < z ≤ z_*` the pair `lowerPoint z = (ν_j, z)` is a main pair for `j`. -/
lemma isMainPair_lowerPoint_exchangePair_none (j : D.LiftIndex) {z : ℕ}
    (hz : z ∈ Ioc (7 * (D.m / 2)) D.mainPairPoint) :
      ((exchangePair j none).lowerPoint z).IsMainPair j := by
  set p : D.CriticalPair := (exchangePair j none).lowerPoint z
  have hz_mem : z ∈ Set.Ioc D.m D.r := by grind [mainPairPoint, ten_thousand_le_m]
  have h_point : p.z = z := by
    change 1 ⊔ z ⊓ D.mainPairPoint = z
    grind
  have h_card : card (RankOneIndex p.z) = 20 + (2 * p.z - 20) := by simp
  have h_weight (v : D.Φ) : p.negWeight v = D.liftWeight j v - (j + (D.t - 11 * D.m - 1) / 2) := rfl
  exact
    { hasLiftRank := by grind [ten_thousand_le_m]
      z_mem := by rwa [h_point]
      j_mem := j.2
      tamePart_eq := rfl
      negWeight_le v := by grind [ten_thousand_le_m]
      le_negWeight v := by grind [ten_thousand_le_m] }

/-- For every `z`, the pair `(exchangePair j i).lowerPoint z`, which has the same character as
`exchangePair j i`, is ramified: its tame part is non-trivial exactly at the chosen places. -/
lemma isRamified_lowerPoint_exchangePair (j : D.LiftIndex) (i : Option ℤˣ) (z : ℕ) :
    ((exchangePair j i).lowerPoint z).IsRamified := by
  obtain ⟨hj_pos : 1 ≤ j.val, hj_le : j.val ≤ D.m⟩ := j.2
  cases i with
  | none => exact chiMLocal_zpow_ne_one_iff_isChosen j (by omega) (by omega)
  | some s =>
    have h_abs : ((s : ℤ) * j).natAbs = j := by simp [Int.natAbs_mul]
    exact chiMLocal_zpow_ne_one_iff_isChosen (s * j) (by omega) (by omega)

/-- The Hecke value `heckeValueProd j ϑ` is the product, over the three pairs
`(ν_i, z_i) = exchangePair j i` for `i = none, 1, -1`, of `∏_{w ∈ S} q_w ^ (z_i ^ 2) ∏_{1 ≤ z ≤ z_i}
|L^S(z, (ν_i ϑ ^ s_i)⁻¹)|²`. Here `s_i = i.getD 1` is a sign, and `S` consists of the chosen places
and the places `ϑ.Q` of the twist `ϑ`. It equals the untwisted value `heckeValueProd j 1`, times
`ϑ.normQ ^ ∑ z_i ^ 2` (the product of the norms of the places of `ϑ.Q`), times the square of the
product of the ratios `ratio ϑ s_i = |L(z, (ν_i ϑ ^ s_i)⁻¹)| / |L(z, ν_i⁻¹)|`. These ratios are
taken for the pairs `lowerPoint z = (ν_i, z)` with `1 ≤ z ≤ z_i`. -/
lemma heckeValueProd_eq_mul_prod_ratio_sq (j : D.LiftIndex) (ϑ : D.Twist) :
    heckeValueProd j ϑ = ϑ.normQ ^ (∑ i : Option ℤˣ, (exchangePair j i).z ^ 2) *
      (∏ i : Option ℤˣ, ∏ z ∈ Icc 1 (exchangePair j i).z,
        ((exchangePair j i).lowerPoint z).ratio ϑ (i.getD 1)) ^ 2 * heckeValueProd j 1 := by
  have h_one : heckeValueProd j 1 = ∏ i : Option ℤˣ,
      (lValueProd {w : FinPlace D.E | D.IsChosen w} (exchangePair j i).character⁻¹
        (exchangePair j i).z : ℂ) := by
    simp [heckeValueProd, toAutChar_one_and_toTwist_one_and_Q_one]
  rw [h_one, heckeValueProd]
  simp only [lValueProd_eq_mul_prod_ratio_sq, prod_mul_distrib, prod_pow_eq_pow_sum, ← prod_pow]
  ring

/-- Let `heckeValueProd j ϑ` be the product of the squared `L`-values at `1 ≤ z ≤ z_i` of the three
pairs `(ν_i, z_i) = exchangePair j i`, twisted by `ϑ` or its inverse, with powers of the norms of
the omitted places. It is the untwisted value times a power `e` of the norm `ϑ.normQ` of the modulus
of `ϑ` and the square of a product of ratios `(ν, z).ratio ϑ s = |L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|`.
Of these `k / 2` belong to main pairs `p a` for `j` (`IsMainPair`), with `s = 1`, and `5 m` to
ramified pairs `q b`, with signs `s b`. Here `m = D.m` is the number of lifts and `k = D.r + 1 - m`.
The exponent, the pairs and the signs do not depend on `ϑ`. -/
lemma exists_heckeValueProd_eq_mul_prod_ratio (j : D.LiftIndex) :
    ∃ (e : ℕ) (A : Finset ℕ) (B : Finset (Σ _ : Option ℤˣ, ℕ)) (p : ℕ → D.CriticalPair)
      (q : (Σ _ : Option ℤˣ, ℕ) → D.CriticalPair) (s : (Σ _ : Option ℤˣ, ℕ) → ℤˣ),
      2 * #A = D.k ∧
      #B = 5 * D.m ∧
      (∀ a ∈ A, (p a).IsMainPair j) ∧
      (∀ b : Σ _ : Option ℤˣ, ℕ, (q b).IsRamified) ∧
      ∀ ϑ : D.Twist, heckeValueProd j ϑ = ϑ.normQ ^ e *
        ((∏ a ∈ A, (p a).ratio ϑ) * ∏ b ∈ B, (q b).ratio ϑ (s b)) ^ 2 * heckeValueProd j 1 := by
  -- The factors of `exchangePair j none` with `7 (m / 2) < z ≤ mainPairPoint` are main pairs; `B`
  -- indexes the remaining factors.
  let B : Finset (Σ _ : Option ℤˣ, ℕ) :=
    univ.sigma fun i ↦ Ioc 0 (i.elim (7 * (D.m / 2)) D.signPoint)
  refine ⟨∑ i, (exchangePair j i).z ^ 2, Ioc (7 * (D.m / 2)) D.mainPairPoint, B,
    (exchangePair j none).lowerPoint, fun ⟨i, z⟩ ↦ (exchangePair j i).lowerPoint z, fun ⟨i, _⟩ ↦
      i.getD 1,
    ?_, ?_, fun z ↦ isMainPair_lowerPoint_exchangePair_none j,
    fun ⟨i, z⟩ ↦ isRamified_lowerPoint_exchangePair j i z, fun ϑ ↦ ?_⟩
  · simp [mainPairPoint, Nat.mul_div_cancel' D.k_even.two_dvd]
  · have h_card : #B = 7 * (D.m / 2) + (D.m + D.m / 2) := by simp [B, signPoint]
    obtain ⟨m', hm' : D.m = m' + m'⟩ := D.m_even
    omega
  · -- The two products together run over `1 ≤ z ≤ (exchangePair j i).z` for the three `i`.
    have range_eq (i : Option ℤˣ) :
        Icc 1 (exchangePair j i).z = Ioc 0 (i.elim D.mainPairPoint D.signPoint) := by
      cases i <;> rfl
    rw [heckeValueProd_eq_mul_prod_ratio_sq]
    congr 3
    simp only [B, Finset.prod_sigma, range_eq, mainPairPoint, Fintype.prod_option, Option.elim,
      Option.getD, ← prod_Ioc_consecutive _ zero_le le_self_add]
    ring

/-- Let `θ ι` be `m`-fold twists, one for each prime `l` and isomorphism `ι : ℂ ≃ ℚ̄_l`. Let them
form a regular family (`IsRegularFamily`): the modulus is prime to `l`, the inverse ratios of
`L`-values of ramified pairs have height at most the second cut-off `x₁ = D.x₁`, and the logarithmic
denominators of projections to lifts add up over `l` to at most `denominatorBudget`. Let
`1 ≤ j ≤ m`, and let `heckeValueProd j ϑ` be the product of the Hecke values `lValueProd` of the
three pairs `exchangePair j i`, twisted by `ϑ` or its inverse: the pair made from the character of
the `j`-th lift, and two flat pairs of tame parts `D.chiMLocal ^ (± j)` at the points `m` and
`m / 2`. Then the family over `ι` of the inverse ratios of its value at `(θ ι) ^ j` to its value at
`1` has height (`New.HeightLe`) at most `10 m x₁ + k (6 denominatorBudget - directionAmount)`. -/
theorem heightLe_inv_heckeValueProd_div {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.IsRegularFamily θ) (j : D.LiftIndex) :
    HeightLe (10 * D.m * D.x₁ + D.k * (6 * D.denominatorBudget - D.directionAmount))
      fun ι : PrimePadicIso ↦ (heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1)⁻¹ := by
  -- A main pair costs `6 denominatorBudget - directionAmount`, and a ramified pair costs `x₁`.
  obtain ⟨e, A, B, p, q, s, hA : 2 * #A = D.k, hB : #B = 5 * D.m,
      h_main : ∀ a ∈ A, (p a).IsMainPair j, h_ram : ∀ b, (q b).IsRamified, h_eq⟩ :=
    exists_heckeValueProd_eq_mul_prod_ratio j
  have h_height_main : HeightLe (∑ _a ∈ A, (6 * D.denominatorBudget - D.directionAmount))
      (∏ a ∈ A, fun ι ↦ ((p a).ratio ((θ ι).powTwist j))⁻¹) :=
    HeightLe.prod fun a ha ↦ heightLe_inv_ratio hθ j _ (h_main a ha)
  have h_height_ram : HeightLe (∑ _b ∈ B, D.x₁)
      (∏ b ∈ B, fun ι ↦ ((q b).ratio ((θ ι).powTwist j) (s b))⁻¹) :=
    HeightLe.prod fun b _ ↦ hθ.height_le j _ _ (h_ram b)
  refine hθ.heightLe_of_eq_zpow_mul ((h_height_main.mul h_height_ram).pow 2) (le_of_eq ?_)
    fun ι h_ne ↦ ⟨-e, ?_⟩
  · simp [← hA, hB]
    ring
  · have h_one : heckeValueProd j 1 ≠ 0 := fun h ↦ h_ne (by simp [h])
    rw [h_eq, mul_div_cancel_right₀ _ h_one,
      show ((θ ι).powTwist j).normQ = (θ ι).normQ from rfl]
    simp [mul_pow, mul_comm]

end New.Data

end

end GrhPort1

-- New.OneLift.LiftVolumeHeight
section GrhPort2

/-!
# The cost of one lift: a height bound for Z_j(1)/Z_j(ξ^j)

The comparison operators `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` take lifts to forms orthogonal to the
false lifts. A tight frame of integral tuples writes them as sums of operators of rank one, so they
keep integrality away from `Q` and `U_1` is short (`IsComparisonOperator`). The product
`Z_j (ϑ) det (pr U_ϑ)` depends on the twist `ϑ` only through Hecke values. Eigenvalue bounds control
the denominator of `det (pr U_ϑ)` at `ι` and the conjugates of `det (pr U_1)`; this bounds the
height of `Z_j (1) / Z_j (ξ_ι ^ j)`, for m-fold twists `ξ_ι`.

Notions from other files:
* `D : Data P` fixes a CM field `E = D.E`, weights at its infinite places, a level, and the ranks:
  `m = D.m` lifts, from hermitian spaces `W_j = D.spaceW j` (`1 ≤ j ≤ m`) of rank `r = D.r` to the
  standard definite space `V_j` of rank `r + t`, where `t = D.t = 5 r`. The datum of the lift at a
  twist `ϑ` is `D.descentPair ϑ j`, and its `FormV` is the space of forms on `V_j`.
* `D.goodLift ϑ j` is the lift at the twist `ϑ` on the good forms on `W_j` (the range of the
  idempotent `D.e₀`), with values in the forms on `V_j`. `D.liftDeterminant ξ j`, written
  `Z_j (ξ ^ j)` for an m-fold twist `ξ`, is, at `ϑ = ξ ^ j`, the Gram determinant of this lift.
* `IsOrthogonalToFalseLifts O D.e₀ Z φ` says that the form `φ` is orthogonal to the false lifts: the
  forms that satisfy the conditions on a lift from `D.e₀` and lie in `Z`, here the complement of the
  lifts.
* `glue j ϑ` is the gluing map `glue_ϑ` from tuples of forms on `V°` (`FormTuples j`) to forms on
  `V_j`; `periodLift j` is `twistFactor j 1` times its adjoint after the lift, at the trivial twist.
  Here `V°` is the standard definite space with basis `D.SecondFactorIndex`.
* `heckeValueProd j ϑ` is a product of three real numbers `Exchange.lValueProd` (norms of places
  times squared moduli of partial Hecke `L`-values at integers), for the three characters of
  `exchangePair j` twisted by `ϑ` or its inverse.

## Relation to the literature

Bounding the norm of a lift by an integral form and a congruence denominator is known in the
literature for one eigenform.

Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; X. Zhang,
Special L-values and Selmer groups of Siegel modular forms of genus 2, 2018; Hida, Congruences of
cusp forms and special values of their zeta functions, 1981.
-/

namespace New.Data

open Matrix NumberField Function ComplexConjugate IsAlgClosed Module Real Finset DescentPair Rows
open LinearMap Space «GL» LevelPlaces.LevelForm Selmer IsUltrametricDist
open scoped ComplexOrder

/-- Let `u : U → V` be an injective linear map of finite-dimensional complex inner product spaces,
`pr` the orthogonal projection of `V` to the range of `u`, and `T` an operator on `V`. The
determinant of `pr T` on the range of `u`, times `u.normDet ^ 2 = det (u* u)`, is `det (u* T u)`. -/
lemma normDet_sq_mul_det_compression {U V : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    (T : End ℂ V) {u : U →ₗ[ℂ] V} (hu : Injective u) :
    u.normDet ^ 2 * (u.range.orthogonalProjectionOnto.toLinearMap ∘ₗ T.domRestrict u.range).det =
      (u.adjoint ∘ₗ T ∘ₗ u).det := by
  -- `u*` kills the orthogonal complement of the range, so `u* u (u⁻¹ pr T u) = u* T u`.
  let e : U ≃ₗ[ℂ] u.range := .ofInjective u hu
  let S : End ℂ u.range := u.range.orthogonalProjectionOnto.toLinearMap ∘ₗ T.domRestrict u.range
  have h_apply (z : u.range) : u (e.symm z) = z := congrArg Subtype.val (e.apply_symm_apply z)
  have h_comp : u.adjoint ∘ₗ T ∘ₗ u =
      (u.adjoint ∘ₗ u) ∘ₗ (e.symm.toLinearMap ∘ₗ S ∘ₗ e.symm.symm.toLinearMap) := by
    refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
    have h_proj : inner ℂ (u x) (u.range.starProjection (T (u y))) = inner ℂ (u x) (T (u y)) :=
      u.range.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨u x, x, rfl⟩ (T (u y))
    simpa [adjoint_inner_right, h_apply, S, e] using h_proj.symm
  rw [h_comp, det_comp, LinearMap.det_conj, ← normDet_sq, RCLike.ofReal_pow]
  rfl

/-- A determinant is the product of the eigenvalues. So if `‖f α‖ ≤ B` for every eigenvalue `α` of
`u` (`h_eigen`), then `‖f u.det‖ ≤ B ^ finrank ℂ L`, for the ring map `f : ℂ →+* K` into a normed
field. -/
lemma norm_map_det_le_pow {K L : Type} [NormedField K] [AddCommGroup L] [Module ℂ L]
    [Module.Finite ℂ L] (f : ℂ →+* K) (u : End ℂ L) {B : ℝ}
    (h_eigen : ∀ (α : ℂ) (z : L), u.HasEigenvector α z → ‖f α‖ ≤ B) :
    ‖f u.det‖ ≤ B ^ finrank ℂ L := by
  let N : ℂ →* ℝ := (normHom (α := K)).toMonoidHom.comp f.toMonoidHom
  change N u.det ≤ B ^ finrank ℂ L
  rw [End.det_eq_prod_roots_charpoly_of_splits (splits _), map_multiset_prod,
    ← u.charpoly_natDegree, ← card_roots_eq_natDegree]
  refine Multiset.prod_map_le_pow_card (fun α _ ↦ norm_nonneg (f α)) fun α hα ↦ ?_
  obtain ⟨z, hz⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly u α).2
    (Polynomial.isRoot_of_mem_roots hα)).exists_hasEigenvector
  exact h_eigen α z hz

/-- Multiplying a form on the space `V` of a descent pair `O` by `c` multiplies its squared norm
`normSqAt` at an automorphism `σ` of `ℂ` by `‖σ c‖ ^ 2`. -/
lemma _root_.New.LevelPlaces.LevelForm.normSqAt_smul {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    (c : ℂ) (φ : O.FormV) (σ : ℂ ≃+* ℂ) :
    (c • φ).normSqAt σ = ‖σ c‖ ^ 2 * φ.normSqAt σ := by
  rw [normSqAt, normSqAt, mul_classSum]
  exact congrArg _ (funext fun g ↦ weylNormSq_comp_smul (φ g) σ c)

/-- The squared norm `φ.normSqAt σ` of a form (the weighted sum over classes of the squared norms
of the values after applying `σ`) is not negative. -/
lemma _root_.New.LevelPlaces.LevelForm.normSqAt_nonneg {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    (φ : O.FormV) (σ : ℂ ≃+* ℂ) :
    0 ≤ φ.normSqAt σ := by
  rw [normSqAt, classSum]
  exact finsum_nonneg fun _ ↦ smul_nonneg (by positivity) (weylNormSq_nonneg _)

/-- Let `E` be a CM field with a CM type and Weil data, and `O` a descent pair over `E`: the datum
of a lift from a hermitian space `W` with basis indexed by `r` to the standard space `V` with basis
indexed by `n`. For `φ ≠ 0` in `O.FormV`, the algebraic forms on `V` of the weight and level of `O`,
the squared norm `φ.normSqAt σ` is positive at every automorphism `σ` of `ℂ`. -/
lemma _root_.New.LevelPlaces.LevelForm.normSqAt_pos {E r n : Type} [Field E] [CMType E]
    [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair E r n}
    {φ : O.FormV} (hφ : φ ≠ 0) (σ : ℂ ≃+* ℂ) :
    0 < φ.normSqAt σ := by
  obtain ⟨c, hc⟩ : ∃ c : StdClasses (levelOf O.placeAt
    (descentResidueLevel O.toLevelPlaces O.incl)),
      φ c.out ≠ 0 := by
    by_contra! h
    exact hφ (levelSpace_ext_doubleCosets Quot.out_eq h)
  exact classSum_pos (c := c) (by simp)
    (weylGramOver_posDef.re_dotProduct_pos (by simpa [funext_iff] using hc : σ ∘ φ c.out ≠ 0))

/-- A nonzero form `φ` in the space `O.FormV` of forms on `V` of a descent pair `O` over the CM
field `E` can be scaled to valuation `0` at a place `ι` (an embedding `ι.ιₚ` of `ℂ` into `ℂ_[l]`):
there is `c ≠ 0` such that `c • φ` is integral at `ι`, and `α • c • φ` is integral only if
`‖ι.ιₚ α‖ ≤ 1`. -/
lemma _root_.New.DescentPair.exists_smul_mem_integralForms_maximal {E r n : Type} [Field E]
    [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {φ : O.FormV} (hφ : φ ≠ 0) {l : ℕ} [Fact l.Prime] (ι : PadicPlace l) :
    ∃ c : ℂ, c ≠ 0 ∧ c • φ ∈ integralForms ι ∧
      ∀ α : ℂ, α • c • φ ∈ integralForms ι → ‖ι.ιₚ α‖ ≤ 1 := by
  -- Divide by a coordinate of least valuation at representatives that are integral above `l`.
  let K : Subgroup (Gf E n) := levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)
  obtain ⟨s, hs_mk, hs_int⟩ := exists_reps_integralAbove (K := K) l
  obtain ⟨x₁, hx₁⟩ : ∃ x : StdClasses K × WeylIndex n O.columnCount, φ (s x.1) x.2 ≠ 0 := by
    by_contra! h
    exact hφ (levelSpace_ext_doubleCosets hs_mk fun q ↦ funext fun i ↦ h (q, i))
  have : Nonempty (StdClasses K × WeylIndex n O.columnCount) := ⟨x₁⟩
  obtain ⟨x, h_max⟩ :=
    Finite.exists_max fun y : StdClasses K × WeylIndex n O.columnCount ↦ ‖ι.ιₚ (φ (s y.1) y.2)‖
  have hx : 0 < ‖ι.ιₚ (φ (s x.1) x.2)‖ := lt_of_lt_of_le (by simpa using hx₁) (h_max x₁)
  have hx_ne : φ (s x.1) x.2 ≠ 0 := by simpa using hx
  have h_smul (c : ℂ) (ψ : O.FormV) (g : Gf E n) : (c • ψ) g = c • ψ g := rfl
  refine ⟨(φ (s x.1) x.2)⁻¹, inv_ne_zero hx_ne, fun g ↦ ?_, fun α hα ↦ ?_⟩
  · -- Write `g = γ (s q) k` with `γ` rational and `k` in the level; the gauge is that at `s q`.
    let q : StdClasses K := DoubleCoset.mk _ _ g
    let ψ : O.FormV := (φ (s x.1) x.2)⁻¹ • φ
    obtain ⟨_, ⟨γ, rfl⟩, k, hk, hg⟩ :
        ∃ γ' ∈ (stdSpace E n).Γf, ∃ k ∈ K, g = γ' * s q * k :=
      (DoubleCoset.eq ..).1 (hs_mk q)
    have h_char : ‖ι.ιₚ (O.levelChar ⟨k, hk⟩)‖ = 1 :=
      (ι.ιₚ.isOfFinOrder (LevelPlaces.isOfFinOrder_level_char _)).norm_eq_one
    have h_bound (i : WeylIndex n O.columnCount) : ‖ι.ιₚ (ψ (s q) i)‖ ≤ 1 := by
      simpa [ψ, h_smul, ← div_eq_inv_mul] using (div_le_one hx).2 (h_max (q, i))
    have h_value : ψ g =
        O.levelChar ⟨k, hk⟩ • (stdSpace E n).weightRep O.columnCount O.detExp γ (ψ (s q)) := by
      rw [hg]
      exact levelSpace_smoothFormRep_apply ψ.2 γ (s q) ⟨k, hk⟩
    calc weylGauge O.columnCount O.detExp g (ψ g)
      _ = weylGauge O.columnCount O.detExp (s q) (ψ (s q)) := by
        rw [h_value, weylGauge_smul, h_char, one_mul, hg,
          weylGauge_mul_of_mem_integralAbove _ (stdLevel_le_localLevel (levelOf_le_stdLevel hk)),
            weylGauge_embFin]
      _ ≤ 1 := (weylGauge_le_one_iff _ (hs_int q)).2 h_bound
  · simpa [h_smul, hx_ne] using (weylGauge_le_one_iff _ (hs_int x.1)).1 (hα (s x.1)) x.2

section Operator

variable {P : Parameters} {D : Data P}

/-- A comparison operator for the lift from `W_j`: a family of operators `U_ϑ` on the forms on `V_j`
through which the lifts `Θ_ϑ = D.goodLift ϑ j` at the twists `ϑ` are compared with the untwisted
one. In the bound, `f = D.f` is the number of infinite places, `m = D.m` the number of lifts in the
chain and `b = D.b`, with `log b = D.logB`, the weight at the infinite places in `D.bPlaces`. -/
structure IsComparisonOperator (j : D.LiftIndex)
    (U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV) : Prop where
  /-- The ratio of the twisted to the untwisted Hecke values of the lift is not `0`. -/
  ratio_ne_zero (ϑ : D.Twist) : heckeValueProd j ϑ / heckeValueProd j 1 ≠ 0
  /-- `⟨Θ_ϑ y', U_ϑ Θ_ϑ y⟩` is this ratio times `⟨y', U° y⟩`, for a positive definite operator `U°`
  on the good forms that does not depend on `ϑ`. The shape of the ratio is given by
  `exists_heckeValueProd_eq_mul_prod_ratio`. -/
  exists_inner_eq : ∃ U₀ : End ℂ (D.goodForms (D.spaceW j)),
    (∀ y : D.goodForms (D.spaceW j), y ≠ 0 → 0 < inner ℂ y (U₀ y)) ∧
    ∀ (ϑ : D.Twist) (y' y : D.goodForms (D.spaceW j)),
      inner ℂ (D.goodLift ϑ j y') (U ϑ (D.goodLift ϑ j y)) =
        heckeValueProd j ϑ / heckeValueProd j 1 * inner ℂ y' (U₀ y)
  /-- `U_ϑ` takes lifts to forms that are orthogonal to the false lifts
  (`IsOrthogonalToFalseLifts`). -/
  isOrthogonalToFalseLifts (ϑ : D.Twist) (z : (D.goodLift ϑ j).range) :
    IsOrthogonalToFalseLifts (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).rangeᗮ (U ϑ z)
  /-- `U_ϑ` keeps integrality above every prime that does not divide `ϑ.normQ`, the product
  of the norms of the places in the set `Q` of `ϑ`. -/
  mem_integralForms (ϑ : D.Twist) (l : ℕ) [Fact l.Prime] (ι : PadicPlace l)
    (hl : l.Coprime ϑ.normQ) : ∀ φ ∈ integralForms ι, U ϑ φ ∈ integralForms ι
  /-- `U_1` multiplies norms at every `σ` by at most `exp (3 f m b log² b)`. -/
  normSqAt_le (φ : (D.descentPair (1 : D.Twist) j).FormV) (σ : ℂ ≃+* ℂ) :
    (U 1 φ).normSqAt σ ≤ exp (3 * (D.f * D.m * D.b * D.logB ^ 2)) ^ 2 * φ.normSqAt σ

/-- The operator `U_ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`. Here `glue_ϑ = glue j ϑ`
is the linear map that builds a form on `V_j` from a tuple of forms on `V°`,
`hk = hookNumberMinus j` is the hook number of the diagram `μ⁻` (the weight of the forms on `V°`),
and `n_Aut = D.chosenGroupOrder` is a multiple of the orders of all stabilisers. -/
noncomputable def comparisonOp (j : D.LiftIndex) (ϑ : D.Twist) : End ℂ (D.descentPair ϑ j).FormV :=
  (D.chosenGroupOrder * hookNumberMinus j ^ 2 : ℂ) •
    glue j ϑ ∘ₗ (glue j ϑ).adjoint

/-- The ratio of the twisted to the untwisted product of Hecke values (`heckeValueProd`) is
`|c′_1|² / |c′_ϑ|²`, where `c′_ϑ = twistFactor j ϑ` is the nonzero scalar that normalises the
series of the gluing at the twist `ϑ`. -/
lemma heckeValueProd_div_eq (j : D.LiftIndex) (ϑ : D.Twist) :
    heckeValueProd j ϑ / heckeValueProd j 1 =
      ‖Rows.twistFactor j 1‖ ^ 2 / ‖Rows.twistFactor j ϑ‖ ^ 2 := by
  obtain ⟨C, hC⟩ : ∃ C : ℂ, ∀ ϑ : D.Twist,
      (‖Rows.twistFactor j ϑ‖ : ℂ) ^ 2 = C / heckeValueProd j ϑ := exists_norm_twistFactor_sq_eq j
  have hC_ne : C ≠ 0 := fun h ↦ by simpa [h, twistFactor_ne_zero] using hC 1
  rw [hC, hC, div_div_div_cancel_left' _ _ hC_ne]

/-- The adjoint of the gluing map `glue j ϑ` takes the lift of `y` at the twist `ϑ` to
`c′_ϑ⁻¹ Θ° y`, where `c′_ϑ = twistFactor j ϑ` and `Θ° = periodLift j`. -/
lemma adjoint_glue_goodLift (j : D.LiftIndex) (ϑ : D.Twist) (y : D.goodForms (D.spaceW j)) :
    (glue j ϑ).adjoint (D.goodLift ϑ j y) = (Rows.twistFactor j ϑ)⁻¹ • periodLift j y := by
  rw [eq_inv_smul_iff₀ (twistFactor_ne_zero j ϑ)]
  exact LinearMap.congr_fun (twistFactor_smul_adjoint_glue_comp j ϑ) y

end Operator

/-- Let `D` be the data of the chain of lifts, `1 ≤ j ≤ D.m`, `ϑ` a twist, and `y'`, `y` good forms
on the hermitian space `W_j = D.spaceW j`. Let `Θ_ϑ = D.goodLift ϑ j` be the theta lift to forms on
the definite space `V_j`, and `glue_ϑ = glue j ϑ` the linear map that builds a form on `V_j` from a
tuple of forms on the smaller definite space `V°`, with adjoint `glue_ϑ*`. For
`U_ϑ = comparisonOp j ϑ = n_Aut hk² glue_ϑ glue_ϑ*` we have `⟨Θ_ϑ y', U_ϑ Θ_ϑ y⟩ = n_Aut hk²
|c′_ϑ|⁻² ⟨Θ° y', Θ° y⟩`. Here `n_Aut = D.chosenGroupOrder` is a multiple of the orders of all
stabilisers, `hk = hookNumberMinus j` is the hook number of the weight of the forms on `V°`, and
`c′_ϑ = twistFactor j ϑ` is the nonzero scalar for which `c′_ϑ glue_ϑ* Θ_ϑ` does not depend on `ϑ`;
this common map is `Θ° = periodLift j`. -/
lemma inner_goodLift_comparisonOp {P : Parameters} {D : Data P} (j : D.LiftIndex) (ϑ : D.Twist)
    (y' y : D.goodForms (D.spaceW j)) :
    inner ℂ (D.goodLift ϑ j y') (comparisonOp j ϑ (D.goodLift ϑ j y)) =
      D.chosenGroupOrder * hookNumberMinus j ^ 2 / ‖Rows.twistFactor j ϑ‖ ^ 2 *
        inner ℂ (periodLift j y') (periodLift j y) := by
  calc
    _ = D.chosenGroupOrder * hookNumberMinus j ^ 2 *
        inner ℂ ((glue j ϑ).adjoint (D.goodLift ϑ j y'))
          ((glue j ϑ).adjoint (D.goodLift ϑ j y)) := by
      simp only [comparisonOp, LinearMap.smul_apply, inner_smul_right, LinearMap.comp_apply,
        adjoint_inner_left]
    _ = _ := by
      rw [adjoint_glue_goodLift, adjoint_glue_goodLift, inner_smul_left,
        inner_smul_right, ← Complex.conj_mul', map_inv₀]
      ring

/-- Let `D` be the data of the chain of lifts, `1 ≤ j ≤ D.m` and `ϑ` a twist. Let `z` be a lift: a
form on `V_j` in the range of the theta lift `D.goodLift ϑ j` of the good forms on `W_j`;
`D.descentPair ϑ j` is the datum of this lift. Then the image of `z` under `comparisonOp j ϑ`, a
positive multiple of the gluing map `glue j ϑ` after its adjoint, is orthogonal to the false
lifts. -/
lemma isOrthogonalToFalseLifts_comparisonOp {P : Parameters} {D : Data P} {j : D.LiftIndex}
    {ϑ : D.Twist} (z : (D.goodLift ϑ j).range) :
    IsOrthogonalToFalseLifts (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).rangeᗮ
      (comparisonOp j ϑ z) := by
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 z.2
  have h_op : comparisonOp j ϑ z = ((D.chosenGroupOrder : ℂ) * hookNumberMinus j ^ 2 *
      (Rows.twistFactor j ϑ)⁻¹) • glue j ϑ (periodLift j y) := by
    rw [← hy, comparisonOp, LinearMap.smul_apply, LinearMap.comp_apply, adjoint_glue_goodLift,
      map_smul, smul_smul]
  intro w hw hS
  rw [h_op]
  exact Submodule.smul_mem _ _ (isOrthogonalToFalseLifts_glue_periodLift j ϑ y w hw hS)

variable {P : Parameters} {D : Data P}

section Gluing

/-- The index set of the frame of tuples of forms on `V°`: an index `ChoiceIndex j` of a component
of the tuple (a matrix modulo `D.piM ^ 2` with a row choice), a class of `U(V°)` at principal level
`D.piM ^ 2`, and a basis tensor of the shape `μ⁻ = (untwistedDescentPair j).colsMinus`, the column
counts of the negative sign for the descent pair at the trivial twist. -/
abbrev TightFrameIndex (j : D.LiftIndex) : Type :=
  (ChoiceIndex j × D.SecondFactorClasses) ×
    ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus

/-- Let `V° = stdSpace D.E D.SecondFactorIndex` be the standard definite hermitian space over the CM
field `D.E` of the data `D`, with basis `D.SecondFactorIndex`. Let `γ` be an element of its rational
unitary group `U (stdSpace D.E D.SecondFactorIndex).J`. Let
`μ⁻ = (untwistedDescentPair j).colsMinus` be the family of Young diagrams, one at each infinite
place and given by its column counts. The group acts by `weightRep μ⁻ 0` on coordinate vectors
indexed by the standard fillings `WeylIndex` of `μ⁻`. There is a tight frame of such vectors `η T`,
one for each filling `T` of `μ⁻` with increasing columns (`ColumnFilling`): (a)
`∑ T, ⟨η T, ξ⟩ η T = hk² ξ` for all `ξ`, where `hk = hookNumberMinus j` is the hook number of `μ⁻`
and `⟨·, ·⟩ = gramForm` is the Hermitian form of the integer Gram matrix; (b) `γ` takes the complex
conjugate of each `η T` to an integer vector; (c) each has squared norm (`weylNormSq`, for that
form) at most `hk²` after every automorphism of `ℂ`. -/
lemma exists_frame_weightRep_eq_intCast (j : D.LiftIndex)
    (γ : U (stdSpace D.E D.SecondFactorIndex).J) :
    ∃ η : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus →
        WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℂ,
      (∀ ξ : WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℂ,
        ∑ T : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus,
          gramForm (η T) ξ • η T = (hookNumberMinus j : ℂ) ^ 2 • ξ) ∧
      (∀ T : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus,
        ∃ z : WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℤ,
          (stdSpace D.E D.SecondFactorIndex).weightRep (untwistedDescentPair j).colsMinus 0 γ
            (star (η T)) = Int.cast ∘ z) ∧
      ∀ (T : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus)
        (σ : ℂ ≃+* ℂ),
        weylNormSq (σ ∘ η T) ≤ (hookNumberMinus j : ℝ) ^ 2 := by
  -- Move the integral frame of `exists_tightFrame` by the unitary map `ξ ↦ star (γ⁻¹ (star ξ))`.
  classical
  let W : Type := WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℂ
  obtain ⟨η, h_frame, h_norm⟩ :
      ∃ η : ColumnFilling (fun _ ↦ D.SecondFactorIndex) (untwistedDescentPair j).colsMinus →
          WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℤ,
        (∀ ξ : W, ∑ T, gramForm (Int.cast ∘ η T) ξ • (Int.cast ∘ η T : W) =
          (hookNumberMinus j : ℂ) ^ 2 • ξ) ∧
        ∀ T, weylNormSq (Int.cast ∘ η T) ≤ (hookNumberMinus j : ℝ) ^ 2 :=
    exists_tightFrame
  let ρ : Representation ℂ (U (stdSpace D.E D.SecondFactorIndex).J) W :=
    (stdSpace D.E D.SecondFactorIndex).weightRep (untwistedDescentPair j).colsMinus 0
  let u (δ : U (stdSpace D.E D.SecondFactorIndex).J) : W →ₗ[ℂ] W :=
    { toFun := fun ξ ↦ star (ρ δ (star ξ))
      map_add' ξ ξ' := by rw [star_add, map_add, star_add]
      map_smul' := by simp }
  have h_inv (δ : U (stdSpace D.E D.SecondFactorIndex).J) (ξ : W) : u δ⁻¹ (u δ ξ) = ξ := by simp [u]
  refine ⟨fun T ↦ u γ⁻¹ (Int.cast ∘ η T), fun ξ ↦ ?_, fun T ↦ ⟨η T, ?_⟩, fun T σ ↦ ?_⟩
  · have h_unitary (ξ' : W) : gramForm (u γ⁻¹ ξ') ξ = gramForm ξ' (u γ ξ) := by
      have h_conj : gramForm (u γ⁻¹ ξ') (u γ⁻¹ (u γ ξ)) =
          gramForm (star (star ξ')) (star (star (u γ ξ))) :=
        gramForm_map_weightRep (e := 0) conj γ⁻¹ (star ξ') (star (u γ ξ))
      rwa [h_inv, star_star, star_star] at h_conj
    calc ∑ T, gramForm (u γ⁻¹ (Int.cast ∘ η T)) ξ • u γ⁻¹ (Int.cast ∘ η T)
      _ = u γ⁻¹ (∑ T, gramForm (Int.cast ∘ η T) (u γ ξ) • Int.cast ∘ η T) := by simp [h_unitary]
      _ = (hookNumberMinus j : ℂ) ^ 2 • ξ := by rw [h_frame, map_smul, h_inv]
  · have h_real : star (Int.cast ∘ η T : W) = Int.cast ∘ η T := funext fun _ ↦ by simp
    simp [u, ρ, h_real]
  · -- After `σ` the map `u` is still unitary, and `σ` fixes the integer vector `ξ`.
    let ξ : W := Int.cast ∘ η T
    have h_fix : σ ∘ ξ = ξ := funext fun i ↦ map_intCast σ (η T i)
    have h_value : (weylNormSq (σ ∘ u γ⁻¹ ξ) : ℂ) = weylNormSq (σ ∘ star (star ξ)) := by
      rw [coe_weylNormSq, coe_weylNormSq]
      exact gramForm_map_weightRep (e := 0) (σ.toRingHom.comp conj) γ⁻¹ (star ξ) (star ξ)
    rw [star_star, h_fix] at h_value
    exact (Complex.ofReal_injective h_value).le.trans (h_norm T)

/-- A tuple (`FormTuples j`) has one form for each `i` in the finite set `ChoiceIndex j`, given by
its values at the classes `c` in `D.SecondFactorClasses`, the double cosets of `U(V°)(𝔸_f)` by the
rational points and a principal congruence subgroup. The values are coordinate vectors, indexed by
standard fillings (`WeylIndex`), of the representation `weightRep` whose weight is the family of
Young diagrams `μ⁻ = (untwistedDescentPair j).colsMinus`. Let `δ c` be an element of the rational
unitary group of `V°` for each class `c`. There are tuples `f a`, for `a` in `TightFrameIndex j`,
with (a) `∑ a, ⟨f a, ζ⟩ f a = hk² ζ` for all `ζ`, where `hk` is the hook number of `μ⁻`; (b) `δ c`
takes the complex conjugate of the value of `f a` at `(i, c)` to an integer vector; (c) squared norm
(`formTupleNormSq`) at most `hk²` at every automorphism of `ℂ`. -/
lemma exists_tight_frame_formTuples (j : D.LiftIndex)
    (δ : D.SecondFactorClasses → U (stdSpace D.E D.SecondFactorIndex).J) :
    ∃ f : TightFrameIndex j → FormTuples j,
      (∀ ζ : FormTuples j,
        ∑ a : TightFrameIndex j, inner ℂ (f a) ζ • f a = (hookNumberMinus j : ℂ) ^ 2 • ζ) ∧
      (∀ (a : TightFrameIndex j) (i : ChoiceIndex j) (c : D.SecondFactorClasses),
        ∃ z : WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℤ,
          (stdSpace D.E D.SecondFactorIndex).weightRep (untwistedDescentPair j).colsMinus 0 (δ c)
            (star (f a (i, c))) = Int.cast ∘ z) ∧
      ∀ (a : TightFrameIndex j) (σ : ℂ ≃+* ℂ),
        formTupleNormSq σ (f a) ≤ (hookNumberMinus j : ℝ) ^ 2 := by
  -- The tuple `f (b, T)` is the vector `η b T` of the moved frame at `b`, and `0` elsewhere.
  classical
  choose η h_frame h_coord h_norm using
    fun b : ChoiceIndex j × D.SecondFactorClasses ↦ exists_frame_weightRep_eq_intCast j (δ b.2)
  let f (a : TightFrameIndex j) : FormTuples j := .toLp 2 (Pi.single a.1 (η a.1 a.2))
  -- The metric of `SecondFactorFormValues` is the form of the Gram matrix.
  have h_inner (ξ ξ' : SecondFactorFormValues j) : inner ℂ ξ ξ' = gramForm ξ ξ' :=
    dotProduct_comm ..
  refine ⟨f, fun ζ ↦ ?_, fun a i c ↦ ?_, fun a σ ↦ ?_⟩
  · have h_coeff (a : TightFrameIndex j) : inner ℂ (f a) ζ = gramForm (η a.1 a.2) (ζ a.1) := by
      rw [← h_inner, PiLp.inner_apply, Fintype.sum_eq_single a.1 fun b hb ↦ by simp [f, hb]]
      simp [f]
    ext1 b
    calc (∑ a : TightFrameIndex j, inner ℂ (f a) ζ • f a) b
      _ = ∑ T, gramForm (η b T) (ζ b) • η b T := by
        simp only [h_coeff]
        simp [Fintype.sum_prod_type (α₁ := ChoiceIndex j × D.SecondFactorClasses), f,
          Pi.single_apply]
      _ = ((hookNumberMinus j : ℂ) ^ 2 • ζ) b := h_frame b (ζ b)
  · rcases eq_or_ne (i, c) a.1 with hb | hb
    · simpa [f, ← hb] using h_coord (i, c) a.2
    · exact ⟨0, by simp [f, hb]⟩
  · rw [formTupleNormSq, Fintype.sum_eq_single a.1 fun b hb ↦ by simp [f, hb, weylNormSq]]
    simpa [f] using h_norm a.1 a.2 σ

/-- The operator `U_ϑ = comparisonOp j ϑ` is a sum of operators of rank one: if the tuples `f a`
satisfy `∑ a, ⟨f a, ζ⟩ f a = hk² ζ` for all tuples `ζ` of forms on `V°`, with the hook number
`hk = hookNumberMinus j`, then `U_ϑ φ = ∑ n_Aut ⟨φ′, φ⟩ φ′`. Here `n_Aut = D.chosenGroupOrder` and
`φ′` runs over the glued forms `glue_ϑ (f a) = glue j ϑ (f a)`. -/
lemma comparisonOp_eq_sum {j : D.LiftIndex} {ϑ : D.Twist} {f : TightFrameIndex j → FormTuples j}
    (h_frame : ∀ ζ : FormTuples j,
      ∑ a : TightFrameIndex j, inner ℂ (f a) ζ • f a = (hookNumberMinus j : ℂ) ^ 2 • ζ)
    (φ : (D.descentPair ϑ j).FormV) :
    comparisonOp j ϑ φ = ∑ a : TightFrameIndex j,
      (D.chosenGroupOrder • inner ℂ (glue j ϑ (f a)) φ) • glue j ϑ (f a) := by
  have h_sum : ∑ a : TightFrameIndex j, inner ℂ (glue j ϑ (f a)) φ • glue j ϑ (f a) =
      (hookNumberMinus j : ℂ) ^ 2 • glue j ϑ ((glue j ϑ).adjoint φ) := by
    simp only [← adjoint_inner_right, ← map_smul, ← map_sum, h_frame]
  simp [comparisonOp, mul_smul, nsmul_eq_mul, ← smul_sum, ← h_sum]

/-- Let `ϑ` be a twist (a tame character of `U(1)`, ramified at a finite set `Q` of places), `l` a
prime that does not divide the product `ϑ.normQ` of the norms of the places in `Q`, and `ι` a ring
homomorphism `ℂ → ℂ_[l]`. A form on `V_j`, the target of the `j`-th lift, is integral at `ι`
(`integralForms ι`) if for every `g` the vector `g⁻¹ ι (φ g)` has coordinates of norm at most `1`.
The operator `comparisonOp j ϑ`, an integer multiple of the gluing map `glue j ϑ` after its adjoint,
takes integral forms to integral forms. -/
lemma comparisonOp_mem_integralForms {j : D.LiftIndex} {ϑ : D.Twist} {l : ℕ} [Fact l.Prime]
    (ι : PadicPlace l) (hl : l.Coprime ϑ.normQ) {φ : (D.descentPair ϑ j).FormV}
    (hφ : φ ∈ integralForms ι) :
    comparisonOp j ϑ φ ∈ integralForms ι := by
  -- Take the frame `f` at representatives that are integral above `l`. The forms `φ′ = glue (f a)`
  -- are integral at `ι` and at its conjugate, so the coefficients `n_Aut ⟨φ′, φ⟩` are integral.
  have h_exists (c : D.SecondFactorClasses) : ∃ γ : U (stdSpace D.E D.SecondFactorIndex).J,
      (stdSpace D.E D.SecondFactorIndex).embFin γ * c.out ∈ integralAbove D.SecondFactorIndex l :=
    (exists_mul_mem_integralAbove l c.out 1).imp fun _ ↦ And.left
  choose δ hδ using h_exists
  obtain ⟨f, h_frame, h_coord, -⟩ := exists_tight_frame_formTuples j δ
  have h_int (ι' : PadicPlace l) (a : TightFrameIndex j) :
      glue j ϑ (f a) ∈ integralForms ι' := by
    refine glue_mem_integralForms j ϑ ι' hl fun b ↦ ?_
    obtain ⟨z, hz⟩ : ∃ z : WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℤ,
        (stdSpace D.E D.SecondFactorIndex).weightRep (untwistedDescentPair j).colsMinus 0 (δ b.2)
          (star (f a b)) = Int.cast ∘ z := h_coord a b.1 b.2
    -- The gauge at a rational translate is the gauge of the translated vector.
    rw [← weylGauge_embFin, weylGauge_le_one_iff (ι := ⟨ι'.ιₚ.comp conj⟩) _ (hδ b.2), hz]
    simp [IsUltrametricDist.norm_intCast_le_one]
  rw [comparisonOp_eq_sum h_frame]
  refine sum_mem fun a _ ↦ ?_
  have h_conj : glue j ϑ (f a) ∈ integralForms ⟨ι.ιₚ.comp conj⟩ := h_int _ a
  have h_coeff : ‖ι.ιₚ (D.chosenGroupOrder • inner ℂ (glue j ϑ (f a)) φ)‖ ≤ 1 :=
    (glue j ϑ (f a)).norm_nsmul_inner_le_one φ ι (D.card_classAut_dvd_chosenGroupOrder
      (card_rowIndex_sum_fin_le_two_mul_n D) levelOf_le_stdLevel) h_conj hφ
  exact (integralForms ι).smul_mem ⟨_, h_coeff⟩ (h_int ι a)

/-- A tuple of forms on the definite space `V°` has one value for each pair of an index in
`ChoiceIndex j` and a class in `D.SecondFactorClasses`. The number of these pairs, times the square
of `#(TightFrameIndex j) n_Aut hk²`, is at most `exp (2 f m b log² b)`. Here `TightFrameIndex j` is
the set of such pairs together with a filling with increasing columns of the Young diagrams `μ⁻`
that give the weight of the forms on `V°`, `hk = hookNumberMinus j` is the hook number of `μ⁻` and
`n_Aut = D.chosenGroupOrder` is a multiple of the orders of all stabilisers; `f = D.f` is the number
of infinite places, `m = D.m` the number of lifts in the chain and `b = D.b`, with `log b = D.logB`,
the weight at the infinite places in `D.bPlaces`. -/
lemma card_prod_mul_card_tightFrameIndex_mul_sq_le (j : D.LiftIndex) :
    Fintype.card (ChoiceIndex j × D.SecondFactorClasses) *
        (Fintype.card (TightFrameIndex j) * (D.chosenGroupOrder * hookNumberMinus j ^ 2) : ℝ) ^ 2 ≤
      exp (2 * (D.f * D.m * D.b * D.logB ^ 2)) := by
  set A : ℝ := D.f * D.m * D.b * D.logB ^ 2 with hA
  set N : ℝ := Nat.cast (Fintype.card (ChoiceIndex j × D.SecondFactorClasses))
  have h_aut : (1 : ℝ) ≤ D.chosenGroupOrder := mod_cast NeZero.one_le
  have h_hook : (0 : ℝ) < hookNumberMinus j := Int.cast_pos.2 hookNumber_pos
  have h_classes : (N * D.chosenGroupOrder) ^ 2 ≤ exp A := by
    have hM : (1 : ℝ) ≤ D.M := mod_cast NeZero.one_le
    have hb : 1 ≤ exp D.b := one_le_exp (exp_pos _).le
    -- `M_pow_denominatorExponent_sq_mul_le_exp` has further factors `M` and `exp b`, all of which
    -- are at least `1`.
    calc (N * D.chosenGroupOrder) ^ 2
      _ = (1 ^ (splittingV j 1).denominatorExponent) ^ 2 *
        (1 * (N * (1 * D.chosenGroupOrder)) ^ 2) := by simp
      _ ≤ (D.M ^ (splittingV j 1).denominatorExponent) ^ 2 *
          (exp D.b * (N * (exp D.b * D.chosenGroupOrder)) ^ 2) := by gcongr
      _ ≤ exp A := M_pow_denominatorExponent_sq_mul_le_exp j
  have h_root : N * D.chosenGroupOrder ≤ exp (A / 2) := by
    refine le_of_sq_le_sq ?_ (exp_pos _).le
    rwa [← exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero]
  have h_card : N ≤ exp (A / 2) := (le_mul_of_one_le_right (Nat.cast_nonneg _) h_aut).trans h_root
  have h_pow_x_le : 6 * D.x ^ 999 ≤ A / 2 := by simpa [hA] using D.le_of_hasLogBound
  calc
    _ = N * (N * D.chosenGroupOrder) ^ 2 * (Nat.card (ColumnFilling (fun _ ↦ D.SecondFactorIndex)
        (untwistedDescentPair j).colsMinus) * hookNumberMinus j ^ 2) ^ 2 := by
      rw [Fintype.card_prod _ (ColumnFilling _ _), Nat.card_eq_fintype_card, Nat.cast_mul]
      ring
    _ ≤ exp (A / 2) * exp A * (exp (D.x ^ 999) * exp (D.x ^ 999) ^ 2) ^ 2 := by
      grw [h_classes, h_card, card_columnFilling_colsMinus_le, hookNumberMinus_le]
    _ = exp (A / 2 + A + 6 * D.x ^ 999) := by
      simp only [← exp_nat_mul, ← exp_add]
      ring_nf
    _ ≤ exp (2 * A) := exp_le_exp.2 (by linarith)

/-- Let `φ` be a form on `V_j`, the target of the `j`-th lift at the trivial twist `1`, and
`φ.normSqAt σ` the weighted sum over classes of the squared norms of its values after applying an
automorphism `σ` of `ℂ`. The operator `U_1 = comparisonOp j 1`, a multiple of the gluing map
`glue j 1` after its adjoint, multiplies this number by at most `exp (6 f m b log² b)`. Here
`f = D.f` is the number of infinite places, `m = D.m` the number of lifts and `b = D.b` the weight
parameter, with `log b = D.logB`. -/
lemma normSqAt_comparisonOp_le (j : D.LiftIndex) (φ : (D.descentPair (1 : D.Twist) j).FormV)
    (σ : ℂ ≃+* ℂ) :
    (comparisonOp j 1 φ).normSqAt σ ≤
      exp (3 * (D.f * D.m * D.b * D.logB ^ 2)) ^ 2 * φ.normSqAt σ := by
  -- `U_1 φ` is glued from the tuple `∑ c a • f a` with `c a = n_Aut ⟨glue (f a), φ⟩`.
  -- Cauchy–Schwarz bounds `σ (c a)`, and there are few terms.
  set A : ℝ := D.f * D.m * D.b * D.logB ^ 2
  obtain ⟨f, h_frame, h_norm⟩ : ∃ f : TightFrameIndex j → FormTuples j,
      (∀ ζ : FormTuples j,
        ∑ a : TightFrameIndex j, inner ℂ (f a) ζ • f a = (hookNumberMinus j : ℂ) ^ 2 • ζ) ∧
      ∀ (a : TightFrameIndex j) (τ : ℂ ≃+* ℂ),
        formTupleNormSq τ (f a) ≤ (hookNumberMinus j : ℝ) ^ 2 :=
    (exists_tight_frame_formTuples j 1).imp fun _ h ↦ h.imp_right And.right
  -- `formTupleNormSq` is the sum of the Gram norms `weylNormSq` of the values of a tuple.
  let hk : ℝ := hookNumberMinus j
  let c (a : TightFrameIndex j) : ℂ := D.chosenGroupOrder • inner ℂ (glue j 1 (f a)) φ
  let S : ℝ := exp (2 * A) * φ.normSqAt σ
  have h_hook : 0 < hk := Int.cast_pos.2 hookNumber_pos
  have h_normSq_nonneg : 0 ≤ φ.normSqAt σ := φ.normSqAt_nonneg σ
  have h_coeff (a : TightFrameIndex j) : ‖σ (c a)‖ ≤ D.chosenGroupOrder * (√S * hk) := by
    calc ‖σ (c a)‖
      _ = D.chosenGroupOrder * ‖σ (inner ℂ (glue j 1 (f a)) φ)‖ := by
        rw [map_nsmul, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
      _ ≤ D.chosenGroupOrder * (√(φ.normSqAt σ) * √(exp (2 * A) * hk ^ 2)) := by
        grw [norm_map_inner_le, normSqAt_glue_le, h_norm]
      _ = _ := by
        rw [sqrt_mul (exp_pos _).le, sqrt_mul (exp_pos _).le, sqrt_sq h_hook.le]
        ring
  have h_value (b : ChoiceIndex j × D.SecondFactorClasses) :
      √(weylNormSq (σ ∘ (∑ a : TightFrameIndex j, c a • f a) b)) ≤
        Fintype.card (TightFrameIndex j) * (D.chosenGroupOrder * hk ^ 2) * √S := by
    have h_term (a : TightFrameIndex j) :
        √(weylNormSq (σ ∘ (c a • f a b))) ≤ D.chosenGroupOrder * hk ^ 2 * √S := by
      have h_single : weylNormSq (σ ∘ f a b) ≤ formTupleNormSq σ (f a) :=
        single_le_sum (fun b _ ↦ weylNormSq_nonneg (σ ∘ f a b)) (mem_univ b)
      calc √(weylNormSq (σ ∘ (c a • f a b)))
        _ = ‖σ (c a)‖ * √(weylNormSq (σ ∘ f a b)) := by
          rw [weylNormSq_comp_smul, sqrt_mul (sq_nonneg _), sqrt_sq (norm_nonneg _)]
        _ ≤ D.chosenGroupOrder * (√S * hk) * √(hk ^ 2) := by grw [h_coeff, h_single, h_norm a σ]
        _ = _ := by
          rw [sqrt_sq h_hook.le]
          ring
    rw [WithLp.ofLp_sum, Finset.sum_apply, mul_assoc, ← nsmul_eq_mul]
    exact (sqrt_weylNormSq_sum_le σ univ _).trans (sum_le_card_nsmul _ _ _ fun a _ ↦ h_term a)
  have h_tupleNormSq : formTupleNormSq σ (∑ a : TightFrameIndex j, c a • f a) ≤
      Fintype.card (ChoiceIndex j × D.SecondFactorClasses) *
        (Fintype.card (TightFrameIndex j) * (D.chosenGroupOrder * hk ^ 2)) ^ 2 * S := by
    rw [mul_assoc, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun b _ ↦ ?_
    grw [(sqrt_le_left (by positivity)).1 (h_value b), mul_pow, sq_sqrt (by positivity)]
  calc
    _ = (glue j 1 (∑ a : TightFrameIndex j, c a • f a)).normSqAt σ := by
      simp only [comparisonOp_eq_sum h_frame, map_sum, map_smul, c]
    _ ≤ exp (2 * A) * (exp (2 * A) * S) := by
      grw [normSqAt_glue_le, h_tupleNormSq, card_prod_mul_card_tightFrameIndex_mul_sq_le]
    _ = _ := by
      simp only [S, ← exp_nat_mul, ← mul_assoc, ← exp_add]
      ring_nf

/-- The operators `U_ϑ = comparisonOp j ϑ = n_Aut hk² glue_ϑ glue_ϑ*` on the forms on `V_j`, one for
each twist `ϑ`, satisfy `IsComparisonOperator`. Here `glue_ϑ = glue j ϑ` builds a form on `V_j` from
a tuple of forms on `V°`, `n_Aut = D.chosenGroupOrder` and `hk = hookNumberMinus j`. That is, for
the theta lift `Θ_ϑ = D.goodLift ϑ j` and the nonzero ratio
`ρ_ϑ = heckeValueProd j ϑ / heckeValueProd j 1` of Hecke values,
`⟨Θ_ϑ y', U_ϑ Θ_ϑ y⟩ = ρ_ϑ ⟨y', U° y⟩` with `U°` positive definite and independent of `ϑ`. Also,
`U_ϑ` takes lifts to forms orthogonal to the false lifts, which are the forms orthogonal to the
lifts with the same idempotent and Hecke conditions at a split place. `U_ϑ` keeps integrality above
the primes that do not divide `ϑ.normQ`, and `U_1` multiplies norms by at most
`exp (3 f m b log² b)`, with `f = D.f`, `m = D.m` and `b = D.b`. -/
theorem isComparisonOperator_comparisonOp (j : D.LiftIndex) :
    IsComparisonOperator j (comparisonOp j) where
  ratio_ne_zero ϑ := by simp [heckeValueProd_div_eq, twistFactor_ne_zero]
  exists_inner_eq := by
    -- Take `U° = n_Aut hk² |c′_1|⁻² Θ°* Θ°`; it is positive definite, as `Θ°` is injective.
    let scale : ℝ := D.chosenGroupOrder * hookNumberMinus j ^ 2 / ‖Rows.twistFactor j 1‖ ^ 2
    have h_scale_pos : 0 < scale := div_pos (mul_pos (Nat.cast_pos.2 (NeZero.pos _))
      (sq_pos_of_pos (Int.cast_pos.2 hookNumber_pos))) (by simp [twistFactor_ne_zero])
    refine ⟨(scale : ℂ) • (periodLift j).adjoint ∘ₗ periodLift j, fun y hy ↦ ?_, fun ϑ y' y ↦ ?_⟩
    · have h_norm : 0 < ‖periodLift j y‖ :=
        norm_pos_iff.2 ((map_ne_zero_iff _ (periodLift_injective j)).2 hy)
      rw [LinearMap.smul_apply, inner_smul_right, LinearMap.comp_apply, adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      exact mul_pos (Complex.zero_lt_real.2 h_scale_pos) (pow_pos (Complex.zero_lt_real.2 h_norm) 2)
    · rw [inner_goodLift_comparisonOp, heckeValueProd_div_eq, LinearMap.smul_apply,
        inner_smul_right, LinearMap.comp_apply, adjoint_inner_right]
      have h_ne : (‖Rows.twistFactor j 1‖ : ℂ) ≠ 0 := by simp [twistFactor_ne_zero]
      push_cast [scale]
      field_simp
  isOrthogonalToFalseLifts _ := isOrthogonalToFalseLifts_comparisonOp
  mem_integralForms ϑ l _ ι hl φ hφ := comparisonOp_mem_integralForms ι hl hφ
  normSqAt_le := normSqAt_comparisonOp_le j

end Gluing

/-- The lift `D.goodLift ϑ j` is injective, so the lifts have the dimension of the good forms on
`W_j`. -/
lemma finrank_range_goodLift (j : D.LiftIndex) (ϑ : D.Twist) :
    finrank ℂ (D.goodLift ϑ j).range = finrank ℂ (D.goodForms (D.spaceW j)) :=
  finrank_range_of_inj (by simp [singleLift_injective])

/-- For a split place `w` off the level, the lifts lie in the image of the idempotent `e₀ = D.e₀`
that cuts out the good forms and are killed by the Hecke polynomial `heckePolyOnForms` at
`liftHeckeRoot w`, a power of the norm of `w` times a power of the value of the Weil data's
character at `w`. -/
lemma range_goodLift_le_range_inf_ker {j : D.LiftIndex} {ϑ : D.Twist} {w : FinPlace D.E}
    (hw : star w ≠ w) (hS : w ∉ (D.descentPair ϑ j).places.conjClosure) :
    (D.goodLift ϑ j).range ≤ ((D.descentPair ϑ j).groupAlgAction D.e₀).range ⊓
      ((D.descentPair ϑ j).heckePolyOnForms hw hS ((D.descentPair ϑ j).liftHeckeRoot w)).ker := by
  refine D.range_goodLift_le fun eigensystem y hy c hc h_mem ↦ ?_
  exact ⟨D.range_tupleIdem_le hc h_mem, D.heckePolyOnForms_liftHeckeRoot_singleLift_eq_zero ϑ hw hS
    y⟩

/-- Let `y` be a form on `V_j` that is orthogonal to the false lifts. Then the orthogonal projection
of `y` to the lifts has norm (`normSqAt`) at most that of `y`, at every automorphism `σ` of `ℂ`. -/
lemma normSqAt_starProjection_range_goodLift_le {j : D.LiftIndex} {ϑ : D.Twist}
    {y : (D.descentPair ϑ j).FormV}
    (hy : (D.descentPair ϑ j).IsOrthogonalToFalseLifts D.e₀ (D.goodLift ϑ j).rangeᗮ y)
    (σ : ℂ ≃+* ℂ) :
    normSqAt ((D.goodLift ϑ j).range.starProjection y) σ ≤ normSqAt y σ := by
  obtain ⟨w, hw, hw_off⟩ := (frequently_isSplit_notMem_places (D.descentPair ϑ j)).exists
  exact normSqAt_starProjection_le _ hw hw_off D.isCentralProj_e₀
    (range_goodLift_le_range_inf_ker hw hw_off) hy σ

/-- For operators `U_ϑ` on the forms on `V_j`, the operator `pr U_ϑ` on the lifts (the range of
`D.goodLift ϑ j`), with `pr` the orthogonal projection to them. -/
noncomputable def liftCompression {j : D.LiftIndex}
    (U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV) (ϑ : D.Twist) :
    End ℂ (D.goodLift ϑ j).range :=
  (D.goodLift ϑ j).range.orthogonalProjectionOnto.toLinearMap ∘ₗ
    (U ϑ).domRestrict (D.goodLift ϑ j).range

section Comparison

/-- Let `Θ_ϑ = D.goodLift ϑ j` be the theta lift at the twist `ϑ` to the forms on `V_j`. Its source
is the good forms (the image of the idempotent `D.e₀`, a space of dimension `d`) on the hermitian
space `W_j = D.spaceW j`. Let `ρ_ϑ` be the ratio of the values at `ϑ` and at `1` of
`heckeValueProd j`. Let `U` be a comparison operator, so that `⟨Θ_ϑ y', U_ϑ Θ_ϑ y⟩ = ρ_ϑ ⟨y', U° y⟩`
with `U°` positive definite. Then the Gram determinant `Θ_ϑ.normDet ^ 2 = det (Θ_ϑ* Θ_ϑ)`, times the
determinant of `pr U_ϑ = liftCompression U ϑ`, is `C ρ_ϑ ^ d` for a constant `C ≠ 0` that does not
depend on `ϑ`. -/
lemma IsComparisonOperator.exists_normDet_sq_mul_det_eq {j : D.LiftIndex}
    {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ ϑ : D.Twist,
      (D.goodLift ϑ j).normDet ^ 2 * (liftCompression U ϑ).det =
        C * (heckeValueProd j ϑ / heckeValueProd j 1) ^ finrank ℂ (D.goodForms (D.spaceW j)) := by
  -- `U₀` is positive definite and gives the inner products `⟨Θ_ϑ y', U_ϑ Θ_ϑ y⟩` up to the ratio.
  obtain ⟨U₀, h_pos, h_inner⟩ := hU.exists_inner_eq
  have h_ker : ker U₀ = ⊥ :=
    ker_eq_bot'.2 fun y hy ↦ by_contra fun hy_ne ↦ by simpa [hy] using h_pos y hy_ne
  have h_det : U₀.det ≠ 0 := fun h ↦ (bot_lt_ker_of_det_eq_zero h).ne' h_ker
  refine ⟨U₀.det, h_det, fun ϑ ↦ ?_⟩
  have h_comp : (D.goodLift ϑ j).adjoint ∘ₗ U ϑ ∘ₗ D.goodLift ϑ j =
      (heckeValueProd j ϑ / heckeValueProd j 1) • U₀ := by
    refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun y' ↦ ?_
    rw [LinearMap.smul_apply, inner_smul_right, ← h_inner]
    exact (D.goodLift ϑ j).adjoint_inner_right y' (U ϑ (D.goodLift ϑ j y))
  rw [liftCompression, normDet_sq_mul_det_compression _ (by simp [singleLift_injective]), h_comp,
    LinearMap.det_smul, mul_comm]

/-- Let `ϑ` be a twist, ramified at a finite set `Q` of places with product of norms `ϑ.normQ`, and
`ι` an isomorphism of `ℂ` with `ℚ̄_l` for a prime `l` that does not divide `ϑ.normQ`. Let `U` be a
comparison operator: `U_ϑ` takes lifts to forms orthogonal to the false lifts and keeps integrality
at `ι`. Let `ClearsProjection` hold with `β`: for some operator `Λ` on the lifts with
`|ι (det Λ)| ≥ exp (-d r β)` and the orthogonal projection `pr` to the lifts, `Λ (pr y)` is integral
at `ι` for all integral `y` orthogonal to the false lifts. Then `det (pr U_ϑ)`, with
`pr U_ϑ = liftCompression U ϑ`, has norm at most `exp (d r β)` at `ι`, with `d` the dimension of the
good forms on `W_j = D.spaceW j` and `r = D.r` the rank of `W_j`. -/
lemma IsComparisonOperator.norm_padic_det_liftCompression_le {j : D.LiftIndex}
    {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U)
    (ϑ : D.Twist) (ι : PrimePadicIso) (hι : (ι.prime : ℕ).Coprime ϑ.normQ) {β : ℝ}
    (h_clears : D.ClearsProjection ι.iso ϑ j β) :
    ‖ι.iso (liftCompression U ϑ).det‖ ≤
      exp (finrank ℂ (D.goodForms (D.spaceW j)) * (D.r * β)) := by
  -- If `Λ` clears the denominator of the projection, then `Λ pr U_ϑ` keeps the integral lifts, so
  -- its eigenvalues are integral.
  obtain ⟨Λ, h_det, hΛ_integral⟩ := h_clears
  have h_one : ‖ι.iso (Λ * liftCompression U ϑ).det‖ ≤ 1 ^ finrank ℂ (D.goodLift ϑ j).range := by
    refine norm_map_det_le_pow ι.iso.toRingHom _ fun α z hz ↦ ?_
    let ιp : PadicPlace ι.prime := ⟨(algebraMap _ ℂ_[ι.prime]).comp ι.iso.toRingHom⟩
    obtain ⟨c, -, h_int, h_least⟩ : ∃ c : ℂ, c ≠ 0 ∧ c • z.1 ∈ integralForms ιp ∧
        ∀ μ : ℂ, μ • c • z.1 ∈ integralForms ιp → ‖ιp.ιₚ μ‖ ≤ 1 :=
      DescentPair.exists_smul_mem_integralForms_maximal (Subtype.coe_ne_coe.2 hz.2) ιp
    have h_image : (Λ ((D.goodLift ϑ j).range.orthogonalProjectionOnto (U ϑ (c • z.1))) :
        (D.descentPair ϑ j).FormV) ∈ integralForms ιp :=
      -- `U_ϑ (c • z)` is integral and orthogonal to the false lifts.
      hΛ_integral _ (hU.mem_integralForms ϑ ι.prime ιp hι _ h_int)
        (hU.isOrthogonalToFalseLifts ϑ (c • z))
    have h_apply : Λ ((D.goodLift ϑ j).range.orthogonalProjectionOnto (U ϑ z.1)) = α • z :=
      hz.apply_eq_smul
    have h_eigen : (Λ ((D.goodLift ϑ j).range.orthogonalProjectionOnto (U ϑ (c • z.1))) :
        (D.descentPair ϑ j).FormV) = α • c • z.1 := by
      rw [map_smul, map_smul, map_smul, h_apply, smul_comm α c]
      rfl
    rw [h_eigen] at h_image
    -- The place `ιp` is `ι` followed by the isometric inclusion of `ℚ̄_l` into `ℂ_l`.
    have h_norm : ‖algebraMap (PadicAlgCl ι.prime) ℂ_[ι.prime] (ι.iso α)‖ ≤ 1 := h_least α h_image
    simpa using h_norm
  rw [map_mul, map_mul, norm_mul, one_pow] at h_one
  rw [finrank_range_goodLift] at h_det
  set d : ℕ := finrank ℂ (D.goodForms (D.spaceW j))
  have h_mul : exp (-(d * (D.r * β))) * ‖ι.iso (liftCompression U ϑ).det‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right h_det (norm_nonneg _)).trans h_one
  rwa [Real.exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one] at h_mul

/-- Let `U` be a comparison operator on the forms on `V_j`, the target of the `j`-th lift, and
`pr U_1 = liftCompression U 1` its compression to the range of the untwisted lift. The image of
`det (pr U_1)` under every ring automorphism `σ` of `ℂ` has modulus at most
`exp (3 d f m b log² b)`. Here `d` is the dimension of the good forms on `W_j = D.spaceW j`,
`f = D.f` the number of infinite places, `m = D.m` the number of lifts in the chain and `b = D.b`,
with `log b = D.logB`, the weight at the infinite places in `D.bPlaces`. -/
lemma IsComparisonOperator.norm_map_det_liftCompression_le {j : D.LiftIndex}
    {U : ∀ ϑ : D.Twist, End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U)
    (σ : ℂ ≃+* ℂ) :
    ‖σ (liftCompression U 1).det‖ ≤
      exp (finrank ℂ (D.goodForms (D.spaceW j)) * (3 * (D.f * D.m * D.b * D.logB ^ 2))) := by
  rw [exp_nat_mul, ← finrank_range_goodLift j 1]
  refine norm_map_det_le_pow σ.toRingHom _ fun α z hz ↦ ?_
  have hz_pos : 0 < normSqAt z.1 σ := normSqAt_pos (Subtype.coe_ne_coe.2 hz.2) σ
  -- `U_1 z` is orthogonal to the false lifts, so projecting it does not raise its norm at `σ`.
  have h_proj : normSqAt ((D.goodLift (1 : D.Twist) j).range.starProjection (U 1 z)) σ ≤
      normSqAt (U 1 z) σ :=
    normSqAt_starProjection_range_goodLift_le (hU.isOrthogonalToFalseLifts 1 z) σ
  have h_eigen : (D.goodLift (1 : D.Twist) j).range.starProjection (U 1 z) = α • z.1 :=
    congrArg Subtype.val hz.apply_eq_smul
  rw [h_eigen, normSqAt_smul] at h_proj
  have h_sq : ‖σ α‖ ^ 2 ≤ exp (3 * (D.f * D.m * D.b * D.logB ^ 2)) ^ 2 :=
    le_of_mul_le_mul_right (h_proj.trans (hU.normSqAt_le z σ)) hz_pos
  exact le_of_sq_le_sq h_sq (exp_pos _).le

end Comparison

/-- The `j`-th power of the trivial `m`-fold twist, formed as a tame character (`TameChar.pow`), is
the trivial tame character `TameChar.one`. -/
lemma mFoldTwist_one_pow (j : ℕ) : (1 : D.MFoldTwist).pow j = (TameChar.one : D.TameChar) := by
  rw [TameChar.pow]
  congr 1 <;> exact one_pow j

/-- The cost of one lift: for a family of twists `ξ_ι = θ ι` as in `IsRegularFamily`, the ratio
`Z_j (1) / Z_j (ξ_ι ^ j)` has height at most `d k (log b · denominatorBudget - directionAmount)`.
Here `d = D.targetDim` is the dimension of the good forms, `k = D.k = D.r + 1 - D.m`,
`log b = D.logB` is a parameter, `denominatorBudget = D.denominatorBudget` is the budget for
denominators and `directionAmount = D.directionAmount` is the sum over the infinite places `σ`, of
weight `κ = D.weight σ`, of `D.jetSize κ = log κ! + κ log (M / Ω)`, the size of a derivative of
order `κ`, less the prime sum `D.primeSum κ σ` that measures its divisibility. -/
lemma heightLe_liftDeterminant_ratio {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
    (j : D.LiftIndex) :
    HeightLe (D.targetDim * (D.k * (D.logB * D.denominatorBudget - D.directionAmount)))
      fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j := by
  -- The ratio is `det (pr U_ξ) / det (pr U_1)` times the `d`-th power of the inverse ratio of
  -- Hecke values.
  obtain ⟨β, hβ_sum, hβ_denom⟩ : ∃ β : ℕ → ℝ, D.IsDenominatorBound θ j β :=
    hθ.exists_denominator_bound j
  rw [D.targetDim_eq_finrank_goodForms_spaceW j]
  have hU : IsComparisonOperator j (comparisonOp j) := isComparisonOperator_comparisonOp j
  set d : ℕ := finrank ℂ (D.goodForms (D.spaceW j))
  obtain ⟨C, hC, h_cancel⟩ : ∃ C : ℂ, C ≠ 0 ∧ ∀ ϑ : D.Twist,
      (D.goodLift ϑ j).normDet ^ 2 * (liftCompression (comparisonOp j) ϑ).det =
        C * (heckeValueProd j ϑ / heckeValueProd j 1) ^ d :=
    hU.exists_normDet_sq_mul_det_eq
  set A : ℝ := D.f * D.m * D.b * D.logB ^ 2
  let Δ (ϑ : D.Twist) : ℂ := (liftCompression (comparisonOp j) ϑ).det
  have h_ratio : ∀ ϑ : D.Twist, heckeValueProd j ϑ / heckeValueProd j 1 ≠ 0 := hU.ratio_ne_zero
  have hΔ_ne (ϑ : D.Twist) : Δ ϑ ≠ 0 :=
    right_ne_zero_of_mul ((h_cancel ϑ).trans_ne (mul_ne_zero hC (pow_ne_zero d (h_ratio ϑ))))
  have h_arch (σ : ℂ ≃+* ℂ) : ‖σ (Δ 1)‖ ≤ exp (d * (3 * A)) := hU.norm_map_det_liftCompression_le σ
  have h_padic (ι : PrimePadicIso) :
      ‖ι.iso (Δ ((θ ι).powTwist j))‖ ≤ exp (d * (D.r * β ι.prime)) :=
    hU.norm_padic_det_liftCompression_le ((θ ι).powTwist j) ι (hθ.coprime ι)
      (hβ_denom ι).clearsProjection
  -- Take `Δ 1` as the denominator; its conjugates and the norms of `Δ ξ` at `ι` bound the height.
  have h_height : HeightLe (d * (3 * A) + d * (D.r * D.denominatorBudget))
      fun ι : PrimePadicIso ↦ Δ ((θ ι).powTwist j) / Δ 1 := by
    refine .of_mul_le (e := fun l : ℕ ↦ d * (D.r * β l)) (hΔ_ne 1) h_arch (fun ι ↦ ?_)
      fun T hT ↦ ?_
    · simpa only [mul_div_cancel₀ _ (hΔ_ne 1)] using h_padic ι
    · grw [← mul_sum, ← mul_sum, hβ_sum T hT]
  refine (h_height.mul ((heightLe_inv_heckeValueProd_div hθ j).pow d)).mono ?_ fun ι ↦ ?_
  · have h_bound : 3 * A + D.r * D.denominatorBudget +
      (10 * D.m * D.x₁ + D.k * (6 * D.denominatorBudget - D.directionAmount)) ≤
        D.k * (D.logB * D.denominatorBudget - D.directionAmount) := by
      simpa [A, mul_sub, add_sub] using D.le_of_hasLogBound
    rw [← mul_add, ← mul_add]
    gcongr
  · set ρ : ℂ := heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1
    have h_twist : D.liftDeterminant (θ ι) j * Δ ((θ ι).powTwist j) = C * ρ ^ d :=
      h_cancel ((θ ι).powTwist j)
    have h_trivial : D.liftDeterminant 1 j * Δ 1 = C := by
      rw [liftDeterminant, mFoldTwist_one_pow]
      exact (h_cancel 1).trans (by simp [(div_ne_zero_iff.1 (h_ratio 1)).2])
    have hρ : ρ ≠ 0 := h_ratio ((θ ι).powTwist j)
    have h_eq : D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j =
        Δ ((θ ι).powTwist j) / Δ 1 * ρ⁻¹ ^ d := by
      rw [eq_div_of_mul_eq (hΔ_ne _) h_twist, eq_div_of_mul_eq (hΔ_ne _) h_trivial, inv_pow]
      field [hΔ_ne, pow_ne_zero d hρ]
    rw [h_eq, Pi.mul_apply, Pi.pow_apply]

end New.Data

end GrhPort2

-- Lib.General.LinearAlgebra.GramDeterminant
section GrhPort3

/-!
# Gram determinants

* `New.exists_extend_basis_of_span_eq_top`: an independent family is completed to a basis by members
  of a spanning set.
* `New.det_gram_comp`: `det ⟨u x_i, u x_k⟩ = (normDet u)² det ⟨x_i, x_k⟩` for a family `x` of as
  many vectors as the dimension of the source of `u`; here `(normDet u)² = det (u* u)`.
* `New.norm_det_mul_det_gram_mul_det_le_one`: a bound on a Gram determinant times `conj (det u')`
  and `det u` in a nonarchimedean field when the inner products of the families transformed by `u'`
  and `u` have norm at most `1`.
* `New.formGram`, `New.norm_det_formGram_le`, `New.norm_det_pairing_sq_le`: Gram matrices for a
  form given by a matrix; a consequence of Hadamard's inequality and the Cauchy–Schwarz inequality
  for determinants, for a positive semidefinite form.

Notions from other files:

* `Matrix.gram ℂ x`: the matrix of the inner products `⟨x_i, x_k⟩`.
-/

open Module Submodule Real LinearMap Matrix Fintype NormedField InnerProductSpace

open scoped ComplexOrder

namespace New

section Basis

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

/-- A linearly independent family `y` in a finite-dimensional space is completed to a basis by
finitely many members `z` of a given spanning set `S`. -/
lemma exists_extend_basis_of_span_eq_top {n : ℕ} {S : Set V} {y : Fin n → V}
    (hy : LinearIndependent ℂ y) (hS : span ℂ S = ⊤) :
    ∃ (n' : ℕ) (z : Fin n' → V),
      (∀ i : Fin n', z i ∈ S) ∧
      LinearIndependent ℂ (Sum.elim y z) ∧
      finrank ℂ V = n + n' := by
  -- Choose a basis `w` of `V ⧸ span y` among the images of members of `S`, and lift it to `z`.
  let Y : Submodule ℂ V := span ℂ (Set.range y)
  obtain ⟨w, hw, -, w_indep⟩ := exists_fun_fin_finrank_span_eq ℂ (Y.mkQ '' S)
  choose z hz hzw using fun i ↦ (Set.mem_image _ _ _).mp (hw i)
  have z_indep : LinearIndependent ℂ (Y.mkQ ∘ z) := by rwa [← funext hzw] at w_indep
  refine ⟨_, z, hz, (linearIndependent_span hy).sumElim_of_quotient z z_indep, ?_⟩
  have image_spans : span ℂ (Y.mkQ '' S) = ⊤ := by simp [span_image, hS, range_mkQ]
  rw [image_spans, finrank_top, ← Y.finrank_quotient_add_finrank, finrank_span_eq_card hy,
    Fintype.card_fin, add_comm]

end Basis

section Gram

variable {W H S : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Module.Finite ℂ W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype S] [DecidableEq S]

/-- For a linear map `u` and a family `x` of `dim W` vectors of `W`, the Gram determinant of
`u ∘ x` is that of `x` times `(normDet u) ^ 2`, where `normDet u` is the square root of
`det (u* u)`. -/
lemma det_gram_comp (u : W →ₗ[ℂ] H) (x : S → W) (h_card : finrank ℂ W = card S) :
    (gram ℂ (u ∘ x)).det = u.normDet ^ 2 * (gram ℂ x).det := by
  -- With `X` sending the standard basis to `x`, the two Gram determinants are the squared volumes
  -- of `u ∘ X` and of `X`.
  let e : OrthonormalBasis S ℂ (EuclideanSpace ℂ S) := EuclideanSpace.basisFun S ℂ
  let X : EuclideanSpace ℂ S →ₗ[ℂ] W := e.toBasis.constr ℂ x
  have hX (i : S) : X (e i) = x i := e.toBasis.constr_basis ℂ x i
  have h_comp : (gram ℂ (u ∘ x)).det = (u ∘ₗ X).normDet ^ 2 := by
    simpa [hX, Function.comp_def] using ((u ∘ₗ X).normDet_sq_eq_det_gram e).symm
  have h_id : (gram ℂ x).det = X.normDet ^ 2 := by
    simpa [hX] using (X.normDet_sq_eq_det_gram e).symm
  rw [h_comp, h_id, normDet_comp_of_finrank_eq X u (by simp [h_card]), Complex.ofReal_mul, mul_pow]

/-- Let `φ` be a family of vectors, `u'` and `u` square matrices, and `ι` a ring homomorphism from
`ℂ` to a nonarchimedean normed field. If the inner products of the transformed families
`∑ c, u' a c • φ c` and `∑ c, u b c • φ c` all have norm at most `1` under `ι`, then so does
`conj (det u') · det ⟨φ_i, φ_k⟩ · det u`, the determinant of these products. -/
lemma norm_det_mul_det_gram_mul_det_le_one {F : Type} [NormedField F] [IsUltrametricDist F]
    (ι : ℂ →+* F) {φ : S → H} {u u' : Matrix S S ℂ}
    (h_inner : ∀ a b : S, ‖ι ⟪∑ c : S, u' a c • φ c, ∑ c : S, u b c • φ c⟫_ℂ‖ ≤ 1) :
    ‖ι (starRingEnd ℂ u'.det)‖ * ‖ι (gram ℂ φ).det‖ * ‖ι u.det‖ ≤ 1 := by
  -- The matrix of the inner products has entries, hence determinant, in the ring of integers.
  have h_mem (z : F) : z ∈ (valuation (K := F)).integer ↔ ‖z‖ ≤ 1 := .rfl
  have h_entry (a b : S) :
      (u'ᴴᵀ * (gram ℂ φ * uᵀ)) a b = ⟪∑ c : S, u' a c • φ c, ∑ c : S, u b c • φ c⟫_ℂ := by
    simp only [← star_dotProduct_gram_mulVec, Matrix.mul_apply, dotProduct, mulVec,
      Matrix.transpose_apply, Matrix.conjTranspose_apply, Pi.star_apply]
  have h_int : ι (u'ᴴᵀ * (gram ℂ φ * uᵀ)).det ∈ (valuation (K := F)).integer := by
    rw [ι.map_det, det_apply']
    refine sum_mem fun σ _ ↦ mul_mem (intCast_mem _ _) (prod_mem fun b _ ↦ ?_)
    simpa [h_mem, h_entry] using h_inner (σ b) b
  simpa [h_mem, mul_assoc] using h_int

end Gram

section FormGram

variable {I S : Type} [Fintype I] {G : Matrix I I ℂ}

/-- The matrix of the products `star (v i) ⬝ᵥ G *ᵥ v k` of a family `v` for the form `G`. -/
noncomputable def formGram (G : Matrix I I ℂ) (v : S → I → ℂ) : Matrix S S ℂ :=
  of fun i k ↦ star (v i) ⬝ᵥ G *ᵥ v k

/-- The matrix `formGram G v` of a positive semidefinite form is positive semidefinite. -/
lemma posSemidef_formGram [Fintype S] (hG : G.PosSemidef) (v : S → I → ℂ) :
    (formGram G v).PosSemidef := by
  have h_eq : formGram G v = (of v)ᵀᴴ * G * (of v)ᵀ := by
    rw [Matrix.mul_assoc]
    ext i k
    simp [formGram, Matrix.mul_apply, dotProduct, mulVec, Matrix.of_apply]
  rw [h_eq]
  exact hG.conjTranspose_mul_mul_same _

/-- For a positive semidefinite form `G`, if each diagonal product `star (v i) ⬝ᵥ G *ᵥ v i` of a
family `v` of `n` vectors is at most `exp h`, then `‖det (formGram G v)‖ ≤ exp (n * h)`
(Hadamard's inequality). -/
lemma norm_det_formGram_le (hG : G.PosSemidef) {n : ℕ} {v : Fin n → I → ℂ} {h : ℝ}
    (hv : ∀ i : Fin n, (star (v i) ⬝ᵥ G *ᵥ v i).re ≤ exp h) :
    ‖(formGram G v).det‖ ≤ exp (n * h) := by
  calc ‖(formGram G v).det‖ ≤ ∏ i : Fin n, ‖formGram G v i i‖ :=
        hadamard_det_inequality (posSemidef_formGram hG v)
    _ ≤ ∏ _i : Fin n, exp h := by
        gcongr with i
        simpa [formGram, Complex.re_eq_norm.mpr (hG.dotProduct_mulVec_nonneg (v i))] using hv i
    _ = exp (n * h) := by rw [Fin.prod_const, exp_nat_mul]

/-- The Cauchy–Schwarz inequality in the exterior power, where the product of `v₁ ∧ ⋯ ∧ vₙ` and
`w₁ ∧ ⋯ ∧ wₙ` is `det (v_i* G w_k)`: for `G` positive semidefinite,
`|det (v_i* G w_k)|² ≤ det (v_i* G v_k) det (w_i* G w_k)`. -/
lemma norm_det_pairing_sq_le [Fintype S] [DecidableEq S] (hG : G.PosSemidef) (v w : S → I → ℂ) :
    ‖(of fun i k : S ↦ star (v i) ⬝ᵥ G *ᵥ w k).det‖ ^ 2 ≤
      ‖(formGram G v).det‖ * ‖(formGram G w).det‖ := by
  -- The three matrices are blocks of the Gram matrix of the union of the two families.
  have h_pos : (formGram G (Sum.elim v w)).PosSemidef := posSemidef_formGram hG _
  rw [← fromBlocks_toBlocks (formGram G (Sum.elim v w))] at h_pos
  exact norm_det_sq_le_of_posSemidef h_pos

end FormGram

end New

end GrhPort3

-- New.Reduction.Lattices.Colength
section GrhPort4

/-!
# Colength of modules, and endomorphisms surjective up to a bounded colength

A substitute for the colength of one module in another, and the bookkeeping of such colengths under
images, preimages, sums of submodules and products of endomorphisms.

* `New.ColengthDvd`: every finite family in `M` is carried into `N` by a square matrix whose
  determinant divides `z`; read it as "the colength of `N` in `M` divides `z`" or, over a valuation
  ring, "`N` has colength at most `v(z)` in `M`". `N ≤ M` is not required.
* `New.ColengthDvd.comap`, `New.ColengthDvd.map`, `New.ColengthDvd.trans`, `New.ColengthDvd.comp`:
  it passes along linear maps, and the bounds multiply along chains and compositions.
* `New.IsOntoUpToColength`, `New.IsOntoUpToColength.prod`: endomorphisms that keep `M` and are onto
  modulo `p ^ n` up to a colength dividing `p ^ l` with `l ≤ c`; the bounds `c` add under products.
* `New.ColengthDvd.of_det_dvd`: over a valuation domain the image of a square matrix `A` has
  colength dividing every multiple of `det A`, by the Smith normal form.
* `New.ColengthDvd.relLength_le`, `New.IsOntoUpToColength.exists_relLength_le`: over a discrete
  valuation ring `New.ColengthDvd` bounds a length.
-/

namespace New

open Matrix Submodule Finset Pointwise Module

variable {O U V ι : Type*} [CommRing O] [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
  {M N P : Submodule O V} {M' N' : Submodule O U} {z z' a : O}

variable (M N z) in
/-- `New.ColengthDvd M N z`, for submodules `M`, `N` of `V` and `z : O`, is read as "the colength of
`N` in `M` divides `z`" (over a valuation ring: it is at most `v(z)`). It needs no bases and no
inclusion `N ≤ M`: for every finite family `Φ k` (`k : Fin n`) of vectors of `M` there is a square
matrix `m` indexed by `Fin n` with `det m ∣ z` such that all `∑ k, m i k • Φ k` lie in `N`. -/
def ColengthDvd : Prop :=
  ∀ (n : ℕ) (Φ : Fin n → V), (∀ k : Fin n, Φ k ∈ M) → ∃ m : Matrix (Fin n) (Fin n) O,
    det m ∣ z ∧ ∀ i : Fin n, ∑ k : Fin n, m i k • Φ k ∈ N

@[simp]
lemma ColengthDvd.of_le (hMN : M ≤ N) : ColengthDvd M N z := fun _ _ hΦ ↦
  ⟨1, by simp, fun i ↦ by simpa [Matrix.one_apply] using hMN (hΦ i)⟩

lemma ColengthDvd.of_dvd (hMN : ColengthDvd M N z) (hz : z ∣ z') : ColengthDvd M N z' :=
  fun n Φ hΦ ↦ (hMN n Φ hΦ).imp fun _ ⟨h_det, h_mem⟩ ↦ ⟨h_det.trans hz, h_mem⟩

/-- Colength bounds multiply along chains. Let `M`, `N`, `P` be submodules of `V`, with no inclusion
assumed. If every finite family in `M` is carried into `N` by a square matrix whose determinant
divides `z` (this is `ColengthDvd M N z`), and likewise from `N` into `P` with `a`, then every
finite family in `M` is carried into `P` by a square matrix whose determinant divides `z * a`. -/
lemma ColengthDvd.trans (hMN : ColengthDvd M N z) (hNP : ColengthDvd N P a) :
    ColengthDvd M P (z * a) := by
  intro n Φ hΦ
  -- combine `Φ` by `m` into `N`, then combine the results by `m'` into `P`
  obtain ⟨m, hm_det, hm_mem⟩ := hMN n Φ hΦ
  obtain ⟨m', hm'_det, hm'_mem⟩ := hNP n (fun i : Fin n ↦ ∑ k, m i k • Φ k) hm_mem
  have h_assoc (i : Fin n) : ∑ k, (m' * m) i k • Φ k = ∑ j, m' i j • ∑ k, m j k • Φ k := by
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  refine ⟨m' * m, ?_, fun i ↦ by simpa only [h_assoc] using hm'_mem i⟩
  simpa [mul_comm z] using mul_dvd_mul hm'_det hm_det

/-- Colength bounds pull back along a linear map `f : U → V`. Let every finite family in `M` be
carried into `N` by a square matrix whose determinant divides `z` (this is `ColengthDvd M N z`). If
`M'`, `N'` are submodules of `U` such that `f (M') ⊆ M` and every `x ∈ M'` with `f x ∈ N` lies in
`N'`, then the same holds for `M'`, `N'` and `z`. -/
lemma ColengthDvd.comap (hMN : ColengthDvd M N z) (f : U →ₗ[O] V) (hM : M' ≤ M.comap f)
    (hN : ∀ x ∈ M', f x ∈ N → x ∈ N') : ColengthDvd M' N' z := by
  intro n Φ hΦ
  obtain ⟨m, hm_det, hm_mem⟩ := hMN n (f ∘ Φ) fun k ↦ hM (hΦ k)
  exact ⟨m, hm_det, fun i ↦ hN _ (sum_smul_mem M' _ fun k _ ↦ hΦ k) (by simpa using hm_mem i)⟩

/-- Colength bounds push forward along a linear map `f : V → U`. Let every finite family in `M` be
carried into `N` by a square matrix whose determinant divides `z` (this is `ColengthDvd M N z`). If
`M'`, `N'` are submodules of `U` such that `M' ⊆ f (M) + N'` and `f (N) ⊆ N'`, then the same holds
for `M'`, `N'` and `z`. -/
lemma ColengthDvd.map (hMN : ColengthDvd M N z) (f : V →ₗ[O] U) (hM' : M' ≤ M.map f ⊔ N')
    (hN : N.map f ≤ N') : ColengthDvd M' N' z := by
  intro n Φ hΦ
  -- Write `Φ k = f (x k) + y k` with `x k ∈ M` and `y k ∈ N'`.
  have h_split (k : Fin n) : ∃ x ∈ M, ∃ y ∈ N', f x + y = Φ k := by
    simpa using mem_sup.1 (hM' (hΦ k))
  choose x hx y hy hxy using h_split
  obtain ⟨m, hm_det, hm_mem⟩ := hMN n x hx
  refine ⟨m, hm_det, fun i ↦ ?_⟩
  -- The combination of the Φ k is f (∑ k, m i k • x k) plus a combination of the y k.
  simpa [← hxy, sum_add_distrib] using
    add_mem (hN (mem_map_of_mem (hm_mem i))) (sum_smul_mem N' (m i) fun k _ ↦ hy k)

/-- Let `M`, `N` be submodules of `V` and let the endomorphism `f` keep `M`. If every finite family
in `M` is carried into `f (M) + a • M` by a square matrix whose determinant divides `z`, and into
`N + a • M` by one whose determinant divides `z'` (these are instances of `ColengthDvd`), then it is
carried into `f (N) + a • M` by one whose determinant divides `z * z'`. -/
lemma ColengthDvd.comp {f : V →ₗ[O] V} (hf_keep : M.map f ≤ M)
    (hf_onto : ColengthDvd M (M.map f ⊔ a • M) z) (hMN : ColengthDvd M (N ⊔ a • M) z') :
    ColengthDvd M (N.map f ⊔ a • M) (z * z') := by
  -- Push `hMN` forward by `f` and chain it after `hf_onto`; `f (a • M) ≤ a • M` because `f` keeps
  -- `M`.
  refine hf_onto.trans (hMN.map f (by order) ?_)
  grw [Submodule.map_sup, map_pointwise_smul, hf_keep]

/-! ### Endomorphisms that are onto up to a bounded colength -/

/-- The endomorphism `y` of `V` keeps `M` and is onto on `M` modulo `p ^ n` up to a colength
dividing `p ^ l`, for some natural number `l ≤ c`: every finite family in `M` is carried into
`y (M) + p ^ n • M` by a square matrix whose determinant divides `p ^ l` (see `ColengthDvd`). -/
def IsOntoUpToColength (p : O) (M : Submodule O V) (n : ℕ) (y : End O V) (c : ℝ) : Prop :=
  M.map y ≤ M ∧ ∃ l : ℕ, l ≤ c ∧ ColengthDvd M (M.map y ⊔ p ^ n • M) (p ^ l)

/-- The bounds on exponents add under products. Here `IsOntoUpToColength z M s y c` says that the
endomorphism `y` keeps the submodule `M` and that, for some natural number `j ≤ c`, every finite
family in `M` is carried into `y (M) + z ^ s • M` by a square matrix whose determinant divides
`z ^ j`. If each `T l`, `l` in the list `L`, satisfies this with bound `t l`, then the product of
the `T l` satisfies it with bound the sum of the `t l`. -/
lemma IsOntoUpToColength.prod {s : ℕ} {T : ι → End O V} {t : ι → ℝ} (L : List ι)
    (hT : ∀ l ∈ L, IsOntoUpToColength z M s (T l) (t l)) :
    IsOntoUpToColength z M s (L.map T).prod (L.map t).sum := by
  induction L with
  | nil => simp [IsOntoUpToColength, End.one_eq_id]
  | cons a L ih =>
    -- The product `T a ∘ ∏ L` keeps `M`, and the bounds multiply by `ColengthDvd.comp`.
    obtain ⟨ha_map, i, hi, ha⟩ := hT a List.mem_cons_self
    obtain ⟨hL_map, j, hj, hL⟩ := ih fun l hl ↦ hT l (List.mem_cons_of_mem a hl)
    rw [IsOntoUpToColength, List.map_cons, List.prod_cons, End.mul_eq_comp, map_comp]
    refine ⟨by grw [hL_map, ha_map], i + j, by simpa using add_le_add hi hj, ?_⟩
    simpa [pow_add] using ColengthDvd.comp ha_map ha hL

/-! ### The image of a square matrix over a valuation domain -/

/-- Let `O` be a valuation domain, `M` a submodule of `V`, `f` a linear form on `V` and `a : O`. The
vectors of `M` on which `f` is divisible by `a` have colength dividing `a` in `M`, in the sense of
`ColengthDvd`: every finite family in `M` is carried into them by a square matrix whose determinant
divides `a`. -/
lemma colengthDvd_inf_comap_span [IsDomain O] [ValuationRing O] (M : Submodule O V) (f : V →ₗ[O] O)
    (a : O) : ColengthDvd M (M ⊓ Submodule.comap f (Ideal.span {a})) a := by
  intro n Φ hΦ
  obtain rfl | hn := n.eq_zero_or_pos
  · exact ⟨1, by simp, finZeroElim⟩
  -- Take a member `Φ p` whose value divides the others, subtract multiples of it to clear them,
  -- and multiply it by `a`.
  classical
  obtain ⟨p, -, hp⟩ := exists_max_image univ (fun k ↦ Ideal.span {f (Φ k)}) ⟨⟨0, hn⟩, mem_univ _⟩
  replace hp (k : Fin n) : f (Φ p) ∣ f (Φ k) :=
    Ideal.span_singleton_le_span_singleton.1 (hp k (mem_univ k))
  choose c hc using hp
  let m : Matrix (Fin n) (Fin n) O := updateCol 1 p fun i ↦ if i = p then a else -c i
  have h_det : m.det = a := by simp [m, ← cramer_apply, cramer_one]
  have h_comb (i : Fin n) : ∑ k, m i k • Φ k = if i = p then a • Φ p else Φ i - c i • Φ p := by
    obtain rfl | hip := eq_or_ne i p
    · rw [Fintype.sum_eq_single i] <;> simp +contextual [m, eq_comm]
    · rw [Fintype.sum_eq_add i p hip] <;>
        simp +contextual [m, hip, Ne.symm hip, sub_eq_add_neg, eq_comm]
  refine ⟨m, h_det.dvd, fun i ↦ ⟨sum_smul_mem M _ fun k _ ↦ hΦ k, ?_⟩⟩
  rw [h_comb]
  split_ifs <;> simp [Ideal.mem_span_singleton, hc i, mul_comm]

/-- Let `O` be a valuation domain and `A` a square matrix over `O` indexed by `ι` whose determinant
divides `z`. If the submodule `L` of `ι → O` contains the image of `A`, then `L` has colength
dividing `z` in the sense of `ColengthDvd`: every finite family in `ι → O` is carried into `L` by a
square matrix, of the size of the family, whose determinant divides `z`.

A consequence of the elementary divisor theorem (Smith normal form) over a valuation domain. -/
lemma ColengthDvd.of_det_dvd [IsDomain O] [ValuationRing O] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι O} {L : Submodule O (ι → O)} (h_dvd : A.det ∣ z)
    (h_le : LinearMap.range A.mulVecLin ≤ L) : ColengthDvd (⊤ : Submodule O (ι → O)) L z := by
  -- Write `A = g · diag(d) · g'` with `g`, `g'` invertible. Let `S s` consist of the vectors `x`
  -- such that the `j`-th coordinate of `g⁻¹ x` is divisible by `d j` for all `j ∈ s`.
  obtain ⟨g, -, g', -, d, rfl⟩ := isValuationPair_top.smith_normal_form A
  let f (j : ι) : (ι → O) →ₗ[O] O := .proj j ∘ₗ g⁻¹.val.mulVecLin
  let S (s : Finset ι) : Submodule O (ι → O) := ⨅ j ∈ s, Submodule.comap (f j) (Ideal.span {d j})
  -- Each further coordinate costs `d j`.
  have h_chain (s : Finset ι) : ColengthDvd ⊤ (S s) (∏ j ∈ s, d j) := by
    induction s using Finset.induction with
    | empty => exact .of_le (by simp [S])
    | insert j s hj ih =>
      simpa only [S, Finset.iInf_insert, inf_comm, prod_insert hj, mul_comm] using
        ih.trans (colengthDvd_inf_comap_span _ (f j) (d j))
  -- The last module lies in the image of `A`.
  have h_image : S univ ≤ LinearMap.range (g.val * diagonal d * g'.val).mulVecLin := by
    intro x hx
    simp only [S, mem_iInf, mem_univ, forall_const] at hx
    choose w hw using fun j ↦ Ideal.mem_span_singleton.1 (hx j)
    have h_diag : diagonal d *ᵥ w = g⁻¹.val *ᵥ x :=
      funext fun j ↦ by simpa [f, mulVec_diagonal] using (hw j).symm
    exact ⟨g'⁻¹.val *ᵥ w, by simp [mul_assoc, h_diag]⟩
  have h_prod : ∏ j, d j ∣ z := .trans (by simp) h_dvd
  simpa using ((h_chain univ).of_dvd h_prod).trans (of_le (z := 1) (h_image.trans h_le))

/-- Over a valuation domain `O`, the submodule `a • O ^ ι` of `O ^ ι` has colength dividing
`a ^ #ι` in the sense of `ColengthDvd`: every finite family in `O ^ ι` is carried into `a • O ^ ι`
by a square matrix whose determinant divides `a ^ #ι`. -/
lemma colengthDvd_top_smul_top [IsDomain O] [ValuationRing O] [Fintype ι] [DecidableEq ι] (a : O) :
    ColengthDvd (⊤ : Submodule O (ι → O)) (a • ⊤) (a ^ Fintype.card ι) := by
  refine .of_det_dvd (A := a • (1 : Matrix ι ι O)) (by simp) ?_
  rintro _ ⟨v, rfl⟩
  simpa [smul_mulVec] using smul_mem_pointwise_smul v a ⊤ mem_top

/-- Over a valuation domain `O`, let `N` be a submodule of `V` and `s` a finite set of vectors. The
colength of `N + z • V` in `N + span s` divides `z ^ #s`, in the sense of `ColengthDvd`: every
finite family in `N + span s` is carried into `N + z • V` by a square matrix whose determinant
divides `z ^ #s`. -/
lemma colengthDvd_sup_span [IsDomain O] [ValuationRing O] (N : Submodule O V) (s : Finset V)
    (z : O) : ColengthDvd (N ⊔ span O (s : Set V)) (N ⊔ z • ⊤) (z ^ #s) := by
  -- Push the bound for `z • O ^ s` in `O ^ s` forward along the map to linear combinations of `s`.
  classical
  let comb : (s → O) →ₗ[O] V := Fintype.linearCombination O fun v : s ↦ (v : V)
  have h_range : Submodule.map comb ⊤ = span O s := by simp [comb, Fintype.range_linearCombination]
  have h_free : ColengthDvd (⊤ : Submodule O (s → O)) (z • ⊤) (z ^ #s) := by
    simpa using colengthDvd_top_smul_top (ι := s) z
  refine h_free.map comb (by order) ?_
  grw [map_pointwise_smul, le_top (a := Submodule.map comb ⊤), ← le_sup_right]

/-! ### Comparison with lengths -/

/-- Over a discrete valuation ring `O`, `ColengthDvd` bounds a length. Let `M`, `N` be submodules of
`V` with `M` finitely generated; `N` need not lie in `M`. If every finite family in `M` is carried
into `N` by a square matrix whose determinant divides `z`, then `relLength M N`, the length of
`M / (M ∩ N)`, is at most the length of `O / z`. -/
lemma ColengthDvd.relLength_le [IsDomain O] [IsDiscreteValuationRing O]
    (hMN : ColengthDvd M N z) (hM : M.FG) :
    relLength M N ≤ length O (O ⧸ Ideal.span {z}) := by
  -- For generators `Φ` of `M` the hypothesis gives a matrix `m` with `det m ∣ z` and `m Φ` in `N`.
  -- Write `m = Q * diagonal a * P` in Smith normal form. The vectors `Ψ = P Φ` still generate `M`
  -- and `a j • Ψ j ∈ N`, so the quotient is an image of the product of the `O / a j`.
  -- `DVR O` bundles the two instances above; it is assumed by the imported lemmas on lengths.
  have : DVR O := {}
  obtain ⟨n, Φ, rfl⟩ := fg_iff_exists_fin_generating_family.1 hM
  obtain ⟨m, hm_det, hm_mem⟩ := hMN n Φ fun i ↦ subset_span ⟨i, rfl⟩
  obtain ⟨Q, -, P, -, a, rfl⟩ := isValuationPair_top.smith_normal_form m
  let Ψ : Fin n → V := P.val • Φ
  have h_comb : diagonal a • Ψ = Q⁻¹.val • (Q.val * diagonal a * P.val) • Φ := by
    simp only [Ψ, smul_smul, mul_assoc, Units.inv_mul_cancel_left]
  have h_kill (j : Fin n) : a j • N.mkQ (Ψ j) = 0 := by
    rw [← map_smul, mkQ_apply, Quotient.mk_eq_zero,
      show a j • Ψ j = (diagonal a • Ψ) j by simp [diagonal], h_comb]
    exact N.sum_mem fun i _ ↦ N.smul_mem (Q⁻¹.val j i) (hm_mem i)
  let π : (∀ j : Fin n, O ⧸ Ideal.span {a j}) →ₗ[O] V ⧸ N :=
    ∑ j, liftQSpanSingleton (a j) (.toSpanSingleton O _ (N.mkQ (Ψ j))) (h_kill j) ∘ₗ .proj j
  have h_onto : (span O (Set.range Φ)).map N.mkQ ≤ .map π ⊤ := by
    rw [map_le_iff_le_comap, span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨fun j ↦ Submodule.Quotient.mk (P⁻¹.val i j), mem_top, ?_⟩
    have h_back : P⁻¹.val • Ψ = Φ := by simp [Ψ, smul_smul]
    -- The classes stay `Submodule.Quotient.mk`, the form on which `π` evaluates.
    simp [π, ← h_back, -Ideal.Quotient.mk_eq_mk]
  have h_dvd : ∏ j, a j ∣ z := .trans (by simp) hm_det
  calc relLength (span O (Set.range Φ)) N
    _ ≤ length O (⊤ : Submodule O (∀ j : Fin n, O ⧸ Ideal.span {a j})) :=
      (relLength_eq_length_map_mkQ _ _).trans_le (length_le_of_le_map π ⊤ h_onto)
    _ = IsDiscreteValuationRing.addVal O (∏ j, a j) := by simp [addVal_prod]
    _ ≤ IsDiscreteValuationRing.addVal O z := IsDiscreteValuationRing.addVal_le_iff_dvd.2 h_dvd
    _ = length O (O ⧸ Ideal.span {z}) := length_quot_span_eq_addVal.symm

/-- Let `M` be a finitely generated submodule of `V` over a discrete valuation ring `O`, and let
`IsOntoUpToColength p M n y c` hold: the endomorphism `y` keeps `M` and, for some natural number
`l ≤ c`, every finite family in `M` is carried into `y (M) + p ^ n • M` by a square matrix whose
determinant divides `p ^ l`. Then, for some natural number `l ≤ c`, the length
`relLength M (y (M) + p ^ n • M)` of `M / (y (M) + p ^ n • M)` is at most `l` times the length of
`O / p`. -/
lemma IsOntoUpToColength.exists_relLength_le [IsDomain O] [IsDiscreteValuationRing O] {p : O}
    {n : ℕ} {y : End O V} {c : ℝ} (h_onto : IsOntoUpToColength p M n y c) (hM : M.FG) :
    ∃ l : ℕ, l ≤ c ∧ relLength M (M.map y ⊔ p ^ n • M) ≤ l * length O (O ⧸ Ideal.span {p}) := by
  have : DVR O := {}
  obtain ⟨-, l, hl, h_colength⟩ := h_onto
  exact ⟨l, hl, (h_colength.relLength_le hM).trans_eq (by simp [length_quot_span_eq_addVal])⟩

end New

end GrhPort4

-- New.Reduction.Lattices.TwistedLattice
section GrhPort5

/-!
# Twisted lattices

A twisted lattice on a complex vector space `V` is a family of linear maps `Θ_ξ` from `V` to inner
product spaces, one for each twist `ξ`, with a module of integral vectors at every `ι ∣ l` in each
of these spaces, and coordinates on the space for the trivial twist in which the inner product
has a rational matrix. A twist is a member of an index type `T`, the trivial twist is `1`, and for
each prime `l` some twists are called allowed at `l` (`IsAllowed`). A vector of `V` is integral at
`ι ∣ l` if its images for all twists allowed at `l` are (`integralVectors`), while the covolume
refers to the trivial twist alone. An inner product on `V` and its finite dimension are assumed only
from the definition of the number `Z(ξ)` on.

* `New.TwistedLattice.IndexLe`, `New.TwistedLattice.CovolumeLe`, `New.TwistedLattice.volume`: index
  and covolume of a family in `V`, and the number `Z(ξ) = det (Θ_ξ* Θ_ξ)`.
* `New.TwistedLattice.CovolumeLe.norm_map_det_gram_le`, `New.TwistedLattice.CovolumeLe.sumElim`,
  `New.TwistedLattice.norm_det_mul_det_gram_le_one`: conjugates of Gram determinants, adjoining
  vectors, and valuations of Gram determinants.
* `New.TwistedLattice.covolume_add_index_nonneg`: given an allowed twist `ξ_ι` for each `ι`, a
  lower bound for the covolume of a family in terms of its index, the height of `Z(1) / Z(ξ_ι)`,
  and the sizes and denominators of vectors that complete the family to a basis.

Notions from other files:
* `New.PrimePadicIso`: pairs `ι` of a prime `l = ι.prime` and an isomorphism `ι.iso : ℂ ≃ ℚ̄_l`,
  written `ι ∣ l`. A number `x` is integral at `ι` if `‖ι.iso x‖ ≤ 1`.
* `New.HeightLe c y`: the family `y`, with one complex number for each `ι`, has height at most `c`:
  for some `H ≠ 0`, bounds for all `log |σ H|` and for `log ‖ι (H y_ι)‖` at each prime add up to at
  most `c`.
* `New.formGram G v`: the matrix of the products `v_i* G v_k`.

## Relation to the literature

Size-versus-divisibility bounds for a determinant are known in the literature. Related work: Bost,
Algebraic leaves of algebraic foliations over number fields, 2001; Laurent, Linear forms in two
logarithms and interpolation determinants, 1994.
-/

noncomputable section

namespace New

open Finset Matrix Module Real Submodule InnerProductSpace ComplexOrder

namespace PrimePadicIso

variable (ι : PrimePadicIso)

/-- The isomorphism `ῑ`, with `ῑ z = ι z̄`. -/
abbrev conj : PrimePadicIso := ⟨ι.prime, starRingAut.trans ι.iso⟩

/-- The embedding `ℂ → ℂ_l` given by `ι ∣ l`. -/
abbrev place : PadicPlace ι.prime := ⟨complexToCp ι.iso⟩

/-- The valuation ring `𝒪_ι` of the valuation that `ι` induces on `ℂ`. -/
abbrev integers : ValuationSubring ℂ := (NormedField.valuation.comap ι.place.ιₚ).valuationSubring

lemma conj_snd_apply (z : ℂ) : ι.conj.iso z = ι.iso (starRingEnd ℂ z) := rfl

/-- The embedding `ℂ → ℂ_l` given by `ι ∣ l` induces the same absolute value on `ℂ` as `ι`. -/
lemma norm_place (x : ℂ) : ‖ι.place.ιₚ x‖ = ‖ι.iso x‖ := norm_algebraMap' ℂ_[ι.prime] (ι.iso x)

/-- Let `ι` consist of the prime `l = ι.prime` and the isomorphism `ι.iso : ℂ ≃ ℚ̄_l`. If `x`
divides `l ^ j` in the valuation ring `𝒪_ι`, then `‖ι x‖ ≥ l ^ (-j)`. -/
lemma inv_pow_le_norm_of_dvd {x : ι.integers} {j : ℕ} (hx : x ∣ ((ι.prime : ℕ) : ι.integers) ^ j) :
    (((ι.prime : ℕ) : ℝ) ^ j)⁻¹ ≤ ‖ι.iso (x : ℂ)‖ := by
  rw [← norm_place]
  simpa [norm_p_eq_inv, ← NNReal.coe_le_coe] using
    (Valuation.valuationSubring.integers _).le_of_dvd hx

/-- The square matrix `u` over `𝒪_ι` carries the family `y` into `M` with loss `a`: the combinations
`∑ u_ik y_k` lie in `M`, and the valuation of `det u` at `ι` is at most `a`. -/
structure Carries {S W : Type} [Fintype S] [DecidableEq S] [AddCommGroup W] [Module ι.integers W]
    (u : Matrix S S ι.integers) (y : S → W) (M : Submodule ι.integers W) (a : ℝ) : Prop where
  /-- `‖ι (det u)‖ ≥ l ^ (-a)`: the valuation of `det u` at `ι ∣ l` is at most `a`. -/
  le_norm_det : ((ι.prime : ℕ) : ℝ) ^ (-a) ≤ ‖ι.iso (u.det : ℂ)‖
  /-- The combinations `∑ u_ik y_k` lie in `M`. -/
  sum_smul_mem (i : S) : ∑ k : S, u i k • y k ∈ M

/-- Let `ι` consist of a prime `l` and an isomorphism `ℂ ≃ ℚ̄_l`, and let `𝒪_ι = ι.integers` be the
ring of complex numbers `x` with `‖ι x‖ ≤ 1`. If `u` carries `y` into `M` with loss `a` and `u'`
carries `y'` into `M` with loss `a'`, then the block diagonal matrix with blocks `u` and `u'`
carries the union of the two families into `M` with loss `a + a'`. -/
lemma Carries.fromBlocks {ι : PrimePadicIso} {S S' W : Type} [Fintype S] [Fintype S']
    [DecidableEq S] [DecidableEq S'] [AddCommGroup W] [Module ι.integers W]
    {M : Submodule ι.integers W} {u : Matrix S S ι.integers} {u' : Matrix S' S' ι.integers}
    {y : S → W} {y' : S' → W} {a a' : ℝ}
    (hu : ι.Carries u y M a) (hu' : ι.Carries u' y' M a') :
    ι.Carries (fromBlocks u 0 0 u') (Sum.elim y y') M (a + a') := by
  constructor
  · rw [det_fromBlocks_zero₂₁, neg_add, rpow_add (mod_cast ι.prime.prop.pos), MulMemClass.coe_mul,
      map_mul, norm_mul]
    exact mul_le_mul hu.le_norm_det hu'.le_norm_det (by positivity) (norm_nonneg _)
  · rintro (i | i)
    · simpa using hu.sum_smul_mem i
    · simpa using hu'.sum_smul_mem i

end PrimePadicIso

/-- The automorphism `σ'` of `ℂ`, with `σ' z = conj (σ (conj z))`. -/
abbrev conjAut (σ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ := (starRingAut.trans σ).trans starRingAut

/-- A twisted lattice on `V`, with twists `ξ : T` and trivial twist `1`: linear maps `Θ_ξ` to inner
product spaces, in each of them a module of vectors integral at `ι`, such that, if `ξ` is allowed at
the prime of `ι`, products of vectors integral at `ῑ` with vectors integral at `ι` are integral at
`ι`, and coordinates for the trivial twist in which the inner product has a rational matrix. -/
structure TwistedLattice (V T : Type) [AddCommGroup V] [Module ℂ V] [One T] where
  /-- The inner product space for the twist `ξ`. -/
  Space : T → Type
  [normedAddCommGroup (ξ : T) : NormedAddCommGroup (Space ξ)]
  [innerProductSpace (ξ : T) : InnerProductSpace ℂ (Space ξ)]
  /-- The map `Θ_ξ`. -/
  lift (ξ : T) : V →ₗ[ℂ] Space ξ
  /-- The twist `ξ` is allowed at the prime `l`. -/
  IsAllowed : ℕ → T → Prop
  /-- The vectors for the twist `ξ` that are integral at `ι`. -/
  lattice (ξ : T) (ι : PrimePadicIso) : Submodule ι.integers (Space ξ)
  /-- For `ξ` allowed at the prime of `ι`, the product of a vector integral at `ῑ` and a vector
  integral at `ι` is integral at `ι`. -/
  norm_inner_le_one {ξ : T} (ι : PrimePadicIso) (hξ : IsAllowed ι.prime ξ) :
    ∀ φ ∈ lattice ξ ι.conj, ∀ φ' ∈ lattice ξ ι, ‖ι.iso ⟪φ, φ'⟫_ℂ‖ ≤ 1
  /-- The set of coordinates on the space for the trivial twist. -/
  Coord : Type
  [fintypeCoord : Fintype Coord]
  /-- The coordinates of a vector. -/
  coord : Space 1 →ₗ[ℂ] Coord → ℂ
  /-- The rational matrix of the inner product in these coordinates. -/
  gramMatrix : Matrix Coord Coord ℚ
  /-- The matrix defines an inner product on all coordinate vectors. -/
  posDef_gramMatrix : (gramMatrix.map (↑) : Matrix Coord Coord ℂ).PosDef
  /-- The inner product is the one induced from coordinate vectors. -/
  inner_eq (φ φ' : Space 1) : ⟪φ, φ'⟫_ℂ = star (coord φ) ⬝ᵥ gramMatrix.map (↑) *ᵥ coord φ'

namespace TwistedLattice

attribute [instance] normedAddCommGroup innerProductSpace fintypeCoord

section Index

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)

/-- The vectors of `V` that are integral at `ι ∣ l`: those `y` for which `Θ_ξ y` is integral at `ι`
for every twist `ξ` allowed at `l`. -/
def integralVectors (ι : PrimePadicIso) : Submodule ι.integers V :=
  ⨅ (ξ : T) (_ : L.IsAllowed ι.prime ξ),
    (L.lattice ξ ι).comap ((L.lift ξ).restrictScalars ι.integers)

lemma mem_integralVectors {L : TwistedLattice V T} {ι : PrimePadicIso} {y : V} :
    y ∈ L.integralVectors ι ↔ ∀ ξ : T, L.IsAllowed ι.prime ξ → L.lift ξ y ∈ L.lattice ξ ι := by
  simp [integralVectors]

variable {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']

/-- The family `y` has index at most `δ`: there are numbers `δ_l = e l ≥ 0` with `∑ δ_l log l ≤ δ`,
the sum taken over primes, such that for every `ι ∣ l` some matrix over `𝒪_ι` carries the family
into the vectors integral at `ι` with loss `δ_l`. The matrix does not depend on the twist. -/
def IndexLe (y : S → V) (δ : ℝ) : Prop :=
  ∃ e : ℕ → ℝ,
    (∀ l : ℕ, 0 ≤ e l) ∧
    (∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l * log l ≤ δ) ∧
    ∀ ι : PrimePadicIso, ∃ u : Matrix S S ι.integers,
      ι.Carries u y (L.integralVectors ι) (e ι.prime)

variable {L}

lemma IndexLe.mono {y : S → V} {δ δ' : ℝ} (hy : L.IndexLe y δ) (hδ : δ ≤ δ') : L.IndexLe y δ' := by
  obtain ⟨e, he_nonneg, he_sum, hu⟩ := hy
  exact ⟨e, he_nonneg, fun U hU ↦ (he_sum U hU).trans hδ, hu⟩

/-- Let `L` be a twisted lattice on `V`. The index does not depend on the numbering of the family:
if `y ∘ f` has index at most `δ` for a bijection `f`, then so has `y`. -/
lemma IndexLe.of_comp_equiv {y : S → V} {δ : ℝ} (f : S' ≃ S) (hy : L.IndexLe (y ∘ f) δ) :
    L.IndexLe y δ := by
  obtain ⟨e, he_nonneg, he_sum, h_carries⟩ := hy
  refine ⟨e, he_nonneg, he_sum, fun ι ↦ ?_⟩
  obtain ⟨u, hu⟩ := h_carries ι
  refine ⟨u.submatrix f.symm f.symm, by simpa using hu.le_norm_det, fun i ↦ ?_⟩
  simpa [← f.sum_comp] using hu.sum_smul_mem (f.symm i)

/-- Let `L` be a twisted lattice on `V`, and let `e l ≥ 0` with `∑ e l log l ≤ δ` over every finite
set of primes. Suppose that for every prime `l` and every `ι ∣ l` (so `l = ι.prime`) the family `y`
lies in an `𝒪_ι`-module `M` all of whose finite families are taken into the vectors integral at `ι`
by matrices with determinant dividing `l ^ j` (`New.ColengthDvd`), where `j ≤ e l`. Then `y` has
index at most `δ` (`IndexLe`): for some `δ_l ≥ 0` with `∑ δ_l log l ≤ δ` and each `ι ∣ l`, a matrix
`u` over `𝒪_ι` with `‖ι (det u)‖ ≥ l ^ (-δ_l)` takes `y` into the vectors integral at `ι`. -/
lemma indexLe_of_colengthDvd {n : ℕ} {y : Fin n → V} {δ : ℝ} {e : ℕ → ℝ}
    (he_nonneg : ∀ l : ℕ, 0 ≤ e l)
    (he_sum : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l * log l ≤ δ)
    (h_local : ∀ ι : PrimePadicIso, ∃ (j : ℕ) (M : Submodule ι.integers V),
      j ≤ e ι.prime ∧ (∀ i : Fin n, y i ∈ M) ∧ ColengthDvd M (L.integralVectors ι)
        ((ι.prime : ℕ) ^ j)) :
    L.IndexLe y δ := by
  refine ⟨e, he_nonneg, he_sum, fun ι ↦ ?_⟩
  obtain ⟨j, M, hj, hy, h_colength⟩ := h_local ι
  obtain ⟨u, hu_dvd, hu_mem⟩ := h_colength n y hy
  set l : ℕ := (ι.prime : ℕ)
  refine ⟨u, ?_, hu_mem⟩
  calc (l : ℝ) ^ (-e l) ≤ (l : ℝ) ^ (-(j : ℝ)) :=
        rpow_le_rpow_of_exponent_le (mod_cast ι.prime.prop.one_le) (neg_le_neg hj)
    _ = ((l : ℝ) ^ j)⁻¹ := by rw [rpow_neg l.cast_nonneg, rpow_natCast]
    _ ≤ ‖ι.iso (u.det : ℂ)‖ := ι.inv_pow_le_norm_of_dvd hu_dvd

/-- Let `L` be a twisted lattice on `V`. If two families have index at most `δ` and `δ'`, then their
union `Sum.elim y y'` has index at most `δ + δ'`. -/
lemma IndexLe.sumElim {y : S → V} {y' : S' → V} {δ δ' : ℝ} (hy : L.IndexLe y δ)
    (hy' : L.IndexLe y' δ') : L.IndexLe (Sum.elim y y') (δ + δ') := by
  -- Add the numbers `δ_l` and put the two matrices in diagonal blocks.
  obtain ⟨e, he_nonneg, he_sum, h_carries⟩ := hy
  obtain ⟨e', he'_nonneg, he'_sum, h_carries'⟩ := hy'
  refine ⟨e + e', fun l ↦ add_nonneg (he_nonneg l) (he'_nonneg l), fun U hU ↦ ?_, fun ι ↦ ?_⟩
  · simpa [add_mul, sum_add_distrib] using add_le_add (he_sum U hU) (he'_sum U hU)
  · obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h_carries ι, h_carries' ι
    exact ⟨fromBlocks u 0 0 u', hu.fromBlocks hu'⟩

/-- Let `t` be a finite set of indices, and suppose that for each `s ∈ t` every finite family in the
set `A s ⊆ V` has index at most `δ`. Then a finite family `y` with all its members in the union of
these sets has index at most `#t δ`. -/
lemma indexLe_card_mul {y : S → V} {δ : ℝ} {κ : Type} {A : κ → Set V} (t : Finset κ)
    (hA : ∀ s ∈ t, ∀ (n : ℕ) (z : Fin n → V), (∀ i : Fin n, z i ∈ A s) → L.IndexLe z δ)
    (hy : ∀ i : S, ∃ s ∈ t, y i ∈ A s) :
    L.IndexLe y (#t * δ) := by
  induction t using Finset.cons_induction generalizing S with
  | empty =>
    have : IsEmpty S := ⟨fun i ↦ by simpa using hy i⟩
    exact ⟨0, fun _ ↦ le_rfl, by simp, fun ι ↦ ⟨1, by simp, isEmptyElim⟩⟩
  | cons s t hs ih =>
    -- Split the family into the members of `A s` and the rest.
    classical
    let p (i : S) : Prop := y i ∈ A s
    let f : Fin (Fintype.card {i : S // p i}) ≃ {i : S // p i} := (Fintype.equivFin _).symm
    have h_mem : L.IndexLe (fun i : {i : S // p i} ↦ y i) δ :=
      .of_comp_equiv f (hA s (mem_cons_self s t) _ _ fun i ↦ (f i).prop)
    have h_rest : L.IndexLe (fun i : {i : S // ¬p i} ↦ y i) (#t * δ) := by
      refine ih (fun s' hs' ↦ hA s' (mem_cons_of_mem hs')) fun i ↦ ?_
      simpa [i.prop, p] using hy i
    refine .of_comp_equiv (Equiv.sumCompl p) ?_
    rw [card_cons, Nat.cast_succ, add_one_mul, add_comm,
      ← Sum.elim_comp_inl_inr (y ∘ Equiv.sumCompl p)]
    exact h_mem.sumElim h_rest

end Index

section FormGram

variable {I S S' : Type} [Fintype I] (G : Matrix I I ℂ) (v : S → I → ℂ) (w : S' → I → ℂ)

/-- The upper left block of the Gram matrix of the union of `v` and `w` is the Gram matrix
of `v`. -/
lemma toBlocks₁₁_formGram_sumElim : (formGram G (Sum.elim v w)).toBlocks₁₁ = formGram G v := rfl

/-- The lower right block of the Gram matrix of the union of `v` and `w` is the Gram matrix
of `w`. -/
lemma toBlocks₂₂_formGram_sumElim : (formGram G (Sum.elim v w)).toBlocks₂₂ = formGram G w := rfl

end FormGram

section Covolume

variable {V T S : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)
  [Fintype S] [DecidableEq S]

/-- The coordinates of `σ Θ₁ y`: those of `Θ₁ y`, with `σ` applied to each of them. -/
def conjCoord (σ : ℂ ≃+* ℂ) (y : V) : L.Coord → ℂ := σ ∘ L.coord (L.lift 1 y)

/-- The number `‖Θ₁ y‖_σ² = ⟨σ Θ₁ y, σ Θ₁ y⟩`, with the product given by the rational matrix
`L.gramMatrix` on coordinate vectors. -/
def normSqAt (y : V) (σ : ℂ ≃+* ℂ) : ℝ :=
  (star (L.conjCoord σ y) ⬝ᵥ L.gramMatrix.map (↑) *ᵥ L.conjCoord σ y).re

/-- The family `y` has covolume at most `c`: for every automorphism `σ` of `ℂ` the determinant of
the products `⟨σ Θ₁ y_i, σ Θ₁ y_k⟩`, taken by the rational Gram matrix on the coordinate vectors
`L.conjCoord σ (y i)`, has absolute value at most `exp c`. -/
def CovolumeLe (y : S → V) (c : ℝ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ, ‖(formGram (L.gramMatrix.map (↑)) (L.conjCoord σ ∘ y)).det‖ ≤ exp c

variable {L}

/-- Since the Gram matrix `L.gramMatrix` is rational, `σ ⟪Θ₁ v, Θ₁ w⟫ = ⟨σ' Θ₁ v, σ Θ₁ w⟩`, where
`Θ₁ = L.lift 1` and `σ' = conjAut σ`, with `σ' z = conj (σ (conj z))`; the right side pairs the
coordinate vectors `L.conjCoord` by the Gram matrix. -/
lemma map_inner_lift_one (σ : ℂ ≃+* ℂ) (v w : V) :
    σ ⟪L.lift 1 v, L.lift 1 w⟫_ℂ =
      star (L.conjCoord (conjAut σ) v) ⬝ᵥ L.gramMatrix.map (↑) *ᵥ L.conjCoord σ w := by
  simp [conjCoord, inner_eq, dotProduct, mulVec]

/-- **Gram determinants, conjugates.** Let `L` be a twisted lattice on `V`, with map `Θ₁ = L.lift 1`
for the trivial twist. For an automorphism `τ` of `ℂ`, write `τ Θ₁ v` for the coordinate vector of
`Θ₁ v` with `τ` applied to each coordinate (`conjCoord`); such vectors are paired by the rational
matrix `L.gramMatrix` of the inner product. If `y` has covolume at most `c`, that is,
`|det ⟨τ Θ₁ y_i, τ Θ₁ y_k⟩| ≤ exp c` for all `τ`, then `|σ Gram(1)| ≤ exp c` for every automorphism
`σ`, where `Gram(1) = det ⟨Θ₁ y_i, Θ₁ y_k⟩`. -/
lemma CovolumeLe.norm_map_det_gram_le {y : S → V} {c : ℝ} (hy : L.CovolumeLe y c) (σ : ℂ ≃+* ℂ) :
    ‖σ (gram ℂ (L.lift 1 ∘ y)).det‖ ≤ exp c := by
  -- `σ Gram(1)` is the product of `σ' Θ₁ y₁ ∧ ⋯` and `σ Θ₁ y₁ ∧ ⋯` in the exterior power.
  let G : Matrix L.Coord L.Coord ℂ := L.gramMatrix.map (↑)
  let v : S → L.Coord → ℂ := L.conjCoord (conjAut σ) ∘ y
  let w : S → L.Coord → ℂ := L.conjCoord σ ∘ y
  have h_pair :
      σ (gram ℂ (L.lift 1 ∘ y)).det = (of fun i k : S ↦ star (v i) ⬝ᵥ G *ᵥ w k).det := by
    rw [σ.map_det]
    exact congrArg det (Matrix.ext fun i k ↦ map_inner_lift_one σ (y i) (y k))
  refine le_of_sq_le_sq ?_ (exp_nonneg c)
  rw [h_pair]
  calc _ ≤ ‖(formGram G v).det‖ * ‖(formGram G w).det‖ :=
        norm_det_pairing_sq_le L.posDef_gramMatrix.posSemidef v w
    _ ≤ exp c * exp c := mul_le_mul (hy (conjAut σ)) (hy σ) (norm_nonneg _) (exp_nonneg c)
    _ = exp c ^ 2 := (sq _).symm

/-- Let `L` be a twisted lattice on `V`, with map `Θ₁ = L.lift 1` for the trivial twist. For an
automorphism `σ` of `ℂ`, apply `σ` to the coordinates of `Θ₁ v` and pair the results by the rational
Gram matrix: `L.normSqAt v σ = ‖Θ₁ v‖_σ²` is the product of such a vector with itself, and a family
has covolume at most `c` (`CovolumeLe`) if for every `σ` the determinant of these products of its
members has absolute value at most `exp c`. If `‖Θ₁ z_i‖_σ² ≤ exp h` for all `i` and `σ`, then
`z_1, …, z_n` has covolume at most `n h`. This is Hadamard's inequality. -/
lemma covolumeLe_of_normSqAt_le {n : ℕ} {z : Fin n → V} {h : ℝ}
    (hz : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp h) :
    L.CovolumeLe z (n * h) :=
  fun σ ↦ norm_det_formGram_le L.posDef_gramMatrix.posSemidef fun i ↦ hz i σ

/-- **Gram determinants, adjoining vectors.** Let `L` be a twisted lattice on `V`, with map
`Θ₁ = L.lift 1` for the trivial twist. For an automorphism `σ` of `ℂ`, write `σ Θ₁ v` for the
coordinate vector of `Θ₁ v` with `σ` applied to each coordinate (`conjCoord`); such vectors are
paired by the rational matrix `L.gramMatrix` of the inner product. If `y` has covolume at most `c`,
that is, `|det ⟨σ Θ₁ y_i, σ Θ₁ y_k⟩| ≤ exp c` for all `σ`, and
`L.normSqAt (z i) σ = ⟨σ Θ₁ z_i, σ Θ₁ z_i⟩ ≤ exp h` for all `i` and `σ`, then the family `y`
together with `z_1, …, z_n` has covolume at most `c + n h`. This is Fischer's inequality together
with Hadamard's. -/
lemma CovolumeLe.sumElim {y : S → V} {n : ℕ} {z : Fin n → V} {c h : ℝ} (hy : L.CovolumeLe y c)
    (hz : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp h) :
    L.CovolumeLe (Sum.elim y z) (c + n * h) := by
  -- Apply Fischer's inequality to the Gram matrix `M` of the union at `σ`.
  intro σ
  rw [Sum.comp_elim]
  set M : Matrix (S ⊕ Fin n) (S ⊕ Fin n) ℂ :=
    formGram (L.gramMatrix.map (↑)) (Sum.elim (L.conjCoord σ ∘ y) (L.conjCoord σ ∘ z))
  calc ‖M.det‖ ≤ ‖M.toBlocks₁₁.det‖ * ‖M.toBlocks₂₂.det‖ :=
        fischer_det_inequality (posSemidef_formGram L.posDef_gramMatrix.posSemidef _)
    _ ≤ exp c * exp (n * h) :=
        mul_le_mul (hy σ) (covolumeLe_of_normSqAt_le hz σ) (norm_nonneg _) (exp_nonneg c)
    _ = exp (c + n * h) := (Real.exp_add _ _).symm

end Covolume

section Twist

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  (L : TwistedLattice V T)

/-- The number `Z(ξ) = det (Θ_ξ* Θ_ξ)`, the Gram determinant of the images of an orthonormal basis
of `V`. -/
def volume (ξ : T) : ℂ := (L.lift ξ).normDet ^ 2

variable {L}

/-- If the space `L.Space ξ` for `ξ` has finite dimension, the volume `Z(ξ) = L.volume ξ` is the
determinant of `Θ_ξ* Θ_ξ` on `V`, where `Θ_ξ = L.lift ξ`. -/
lemma volume_eq_det_adjoint_comp (ξ : T) [Module.Finite ℂ (L.Space ξ)] :
    L.volume ξ = ((L.lift ξ).adjoint ∘ₗ L.lift ξ).det := by
  simp [volume, ← LinearMap.normDet_sq]

lemma volume_ne_zero {ξ : T} (h_inj : Function.Injective (L.lift ξ)) : L.volume ξ ≠ 0 := by
  simp [volume, LinearMap.normDet_eq_zero_iff_ker_ne_bot, LinearMap.ker_eq_bot.2 h_inj]

section

omit [Module.Finite ℂ V]

/-- **Gram determinants, valuations.** Let `L` be a twisted lattice on `V` with maps
`Θ_ξ = L.lift ξ`. Let `ι` consist of a prime `l` and an isomorphism `ι.iso : ℂ ≃ ℚ̄_l`, and let
`ῑ z = ι z̄`. Let `ξ` be allowed at `l`. If `u` takes the vectors `Θ_ξ w_i` to vectors integral at
`ι` and `u'` takes them to vectors integral at `ῑ`, then
`‖ι (conj (det u') · Gram(ξ) · det u)‖ ≤ 1`, where `Gram(ξ) = det ⟨Θ_ξ w_i, Θ_ξ w_k⟩`. -/
lemma norm_det_mul_det_gram_le_one {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ)
    {S : Type} [Fintype S] [DecidableEq S] {w : S → V} {u u' : Matrix S S ℂ}
    (hu : ∀ i : S, ∑ k : S, u i k • L.lift ξ (w k) ∈ L.lattice ξ ι)
    (hu' : ∀ i : S, ∑ k : S, u' i k • L.lift ξ (w k) ∈ L.lattice ξ ι.conj) :
    ‖ι.conj.iso u'.det‖ * ‖ι.iso (gram ℂ (L.lift ξ ∘ w)).det‖ * ‖ι.iso u.det‖ ≤ 1 := by
  rw [ι.conj_snd_apply]
  exact norm_det_mul_det_gram_mul_det_le_one ι.iso.toRingHom fun i k ↦
    L.norm_inner_le_one ι hξ _ (hu' i) _ (hu k)

/-- Let `L` be a twisted lattice with maps `Θ_ξ = L.lift ξ`, let `ι ∣ l`, and let the twist `ξ` be
allowed at `l`. Let `u` take `y` into `L.integralVectors ι`, and let the vectors `γ Θ_ξ z_i` be
integral at `ι`. Then a matrix `v` with `det v = det u · γ ^ n'` takes
`Θ_ξ y_1, …, Θ_ξ y_n, Θ_ξ z_1, …, Θ_ξ z_n'` to vectors integral at `ι`. -/
lemma exists_matrix_elim_mem_lattice {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ) {u : Matrix (Fin n) (Fin n) ι.integers}
    (hu : ∀ i : Fin n, ∑ k : Fin n, u i k • y k ∈ L.integralVectors ι) {γ : ℂ}
    (hz : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι) :
    ∃ v : Matrix (Fin n ⊕ Fin n') (Fin n ⊕ Fin n') ℂ,
      v.det = u.det * γ ^ n' ∧
      ∀ i : Fin n ⊕ Fin n',
        ∑ k : Fin n ⊕ Fin n', v i k • L.lift ξ (Sum.elim y z k) ∈ L.lattice ξ ι := by
  -- Take the block diagonal matrix with blocks `u` and `γ`.
  have hu_coe : (u.map (↑) : Matrix (Fin n) (Fin n) ℂ).det = u.det :=
    (ι.integers.subtype.map_det u).symm
  refine ⟨fromBlocks (u.map (↑)) 0 0 (γ • 1), by simp [hu_coe], ?_⟩
  rintro (i | i)
  · have h_lift : L.lift ξ (∑ k : Fin n, u i k • y k) ∈ L.lattice ξ ι :=
      mem_integralVectors.1 (hu i) ξ hξ
    simpa [← ValuationSubring.algebraMap_apply] using h_lift
  · simpa [Matrix.one_apply] using hz i

/-- Let `L` be a twisted lattice with maps `Θ_ξ = L.lift ξ`. Let `l = ι.prime`, so that
`‖ι x‖ = ‖ι.iso x‖` is the `l`-adic absolute value of `x` under `ι.iso : ℂ ≃ ℚ̄_l`, and let
`ῑ z = ι z̄`. Let `ξ` be allowed at `l`, let `u` carry `y` into the vectors integral at `ι` and `u'`
carry `y` into those integral at `ῑ`, both with loss `a`, and let the vectors `γ Θ_ξ z_i` be
integral both at `ι` and at `ῑ`. Then `‖ι (|γ| ^ (2 n') Gram(ξ))‖ ≤ l ^ (2 a)`, where `Gram(ξ)` is
the Gram determinant of the images of `y_1, …, y_n, z_1, …, z_n'` under `Θ_ξ`. -/
lemma norm_pow_mul_det_gram_le {n n' : ℕ} {y : Fin n → V}
    {z : Fin n' → V} {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ) {a : ℝ}
    {u : Matrix (Fin n) (Fin n) ι.integers} {u' : Matrix (Fin n) (Fin n) ι.conj.integers}
    (hu : ι.Carries u y (L.integralVectors ι) a)
    (hu' : ι.conj.Carries u' y (L.integralVectors ι.conj) a) {γ : ℂ}
    (hz : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz' : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι.conj) :
    ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det)‖ ≤
      exp (2 * (a * log ι.prime)) := by
  obtain ⟨v, hv_det, hv_mem⟩ := exists_matrix_elim_mem_lattice hξ hu.sum_smul_mem hz
  obtain ⟨v', hv'_det, hv'_mem⟩ :=
    exists_matrix_elim_mem_lattice (ι := ι.conj) hξ hu'.sum_smul_mem hz'
  set Gram : ℂ := (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det
  have h_int : ‖ι.conj.iso v'.det‖ * ‖ι.iso Gram‖ * ‖ι.iso v.det‖ ≤ 1 :=
    norm_det_mul_det_gram_le_one hξ hv_mem hv'_mem
  set β : ℝ := a * log ι.prime with hβ
  have h_exp : exp (-β) = ((ι.prime : ℕ) : ℝ) ^ (-a) := by
    rw [rpow_def_of_pos (mod_cast ι.prime.prop.pos), mul_neg, mul_comm, hβ]
  have hu_det : exp (-β) ≤ ‖ι.iso (u.det : ℂ)‖ := h_exp.trans_le hu.le_norm_det
  have hu'_det : exp (-β) ≤ ‖ι.conj.iso (u'.det : ℂ)‖ := h_exp.trans_le hu'.le_norm_det
  calc ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * Gram)‖
      = ‖ι.conj.iso γ‖ ^ n' * ‖ι.iso Gram‖ * ‖ι.iso γ‖ ^ n' := by
        simp [← Complex.conj_mul', mul_pow, mul_right_comm]
    _ = exp (2 * β) *
          (exp (-β) * ‖ι.conj.iso γ‖ ^ n' * ‖ι.iso Gram‖ * (exp (-β) * ‖ι.iso γ‖ ^ n')) := by
        rw [two_mul, Real.exp_add, Real.exp_neg]
        field_simp
    _ ≤ exp (2 * β) * (‖ι.conj.iso v'.det‖ * ‖ι.iso Gram‖ * ‖ι.iso v.det‖) := by
        simp only [hv_det, hv'_det, map_mul, map_pow, norm_mul, norm_pow]
        gcongr
    _ ≤ exp (2 * β) := mul_le_of_le_one_right (exp_nonneg _) h_int

/-- Let `L` be a twisted lattice with maps `Θ_ξ = L.lift ξ`. Let `y` have index at most `δ`, let
`ξ_ι = θ ι` be allowed at the prime of `ι`, and let the vectors `γ_ι Θ_{ξ_ι} z_i` be integral both
at `ι` and at `ῑ`, where `ῑ z = ι z̄`. Let `Gram(ξ)` be the Gram determinant of the images of
`y_1, …, y_n, z_1, …, z_n'` under `Θ_ξ`. Then the family `x_ι = |γ_ι| ^ (2 n') Gram(ξ_ι)` has height
at most `2 δ` (`New.HeightLe`): for some common `H ≠ 0`, the bounds for `log |σ H|` over
automorphisms `σ` of `ℂ` and for `log ‖ι (H x_ι)‖` at the primes add up to at most `2 δ`. -/
lemma heightLe_pow_mul_det_gram {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V} {δ : ℝ}
    (hδ : L.IndexLe y δ) {θ : PrimePadicIso → T}
    (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι)) {γ : PrimePadicIso → ℂ}
    (hz : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz' : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.conj) :
    HeightLe (2 * δ) fun ι : PrimePadicIso ↦
      ((‖γ ι‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift (θ ι) ∘ Sum.elim y z)).det := by
  obtain ⟨e, -, he_sum, h_carries⟩ := hδ
  refine .of_le (e := fun l ↦ 2 * (e l * log l)) (fun U hU ↦ ?_) fun ι ↦ ?_
  · simpa [← mul_sum] using he_sum U hU
  · -- Take the matrices of the index at `ι` and at `ῑ`. Both serve for the twist `ξ_ι`, as `ι` and
    -- `ῑ` have the same prime and the matrices do not depend on the twist.
    obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h_carries ι, h_carries ι.conj
    exact norm_pow_mul_det_gram_le (hθ ι) hu hu' (hz ι) (hz' ι)

end

/-- **A twist for each prime.** Let `L` be a twisted lattice on `V` with maps `Θ_ξ = L.lift ξ`, all
injective. Let `y_1, …, y_n, z_1, …, z_n'` be a basis of `V`, and let `ξ_ι = θ ι` be allowed at the
prime of `ι`. Suppose that
* `y` has covolume at most `c` and index at most `δ`;
* `γ(ξ) ≠ 0`, and `γ(ξ) Θ_ξ z_i` is integral at all `ι ∣ l` for `ξ` allowed at `l`;
* `⟨σ Θ₁ z_i, σ Θ₁ z_i⟩ ≤ exp b_short` for all automorphisms `σ` of `ℂ`;
* the families `|γ(ξ_ι)| ^ (-2)` and `Z(1) / Z(ξ_ι)` have height at most `b_denom` and `b_volume`
  respectively.

Then `c + 2 δ + n' (b_short + b_denom) + b_volume ≥ 0`. -/
theorem covolume_add_index_nonneg {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {c δ b_volume b_short b_denom : ℝ} (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    {γ : T → ℂ} (hγ_ne : ∀ ξ : T, γ ξ ≠ 0)
    (hz_int : ∀ (i : Fin n') (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short)
    (hγ : HeightLe b_denom fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹)
    (hZ : HeightLe b_volume fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) :
    0 ≤ c + 2 * δ + n' * (b_short + b_denom) + b_volume := by
  -- Write `Gram(1)` as a product of three factors, add their heights, and compare with the
  -- conjugates of `Gram(1)` by the product formula.
  let Gram (ξ : T) : ℂ := (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det
  have h_gram (ξ : T) : Gram ξ = L.volume ξ * (gram ℂ (Sum.elim y z)).det :=
    det_gram_comp (L.lift ξ) _ (by simpa using h_card)
  have h_factor (ι : PrimePadicIso) : Gram 1 = ((‖γ (θ ι)‖ : ℂ) ^ 2) ^ n' * Gram (θ ι) *
      ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹ ^ n' * (L.volume 1 / L.volume (θ ι)) := by
    have hγ_norm : (‖γ (θ ι)‖ : ℂ) ≠ 0 := by simpa using hγ_ne (θ ι)
    have hZ_ne : L.volume (θ ι) ≠ 0 := volume_ne_zero (h_inj (θ ι))
    simp [h_gram, field]
  have h_index : HeightLe (2 * δ) fun ι ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2) ^ n' * Gram (θ ι) :=
    heightLe_pow_mul_det_gram hδ hθ (fun ι i ↦ hz_int i ι (θ ι) (hθ ι))
      fun ι i ↦ hz_int i ι.conj (θ ι) (hθ ι)
  have h_height : HeightLe (2 * δ + n' * b_denom + b_volume) fun _ ↦ Gram 1 := by
    simpa only [← h_factor, Pi.mul_def, Pi.pow_def] using (h_index.mul (hγ.pow n')).mul hZ
  have h_ne : Gram 1 ≠ 0 :=
    det_gram_ne_zero_iff_linearIndependent.2 (h_indep.map_injOn _ (h_inj 1).injOn)
  have h_conj (σ : ℂ ≃+* ℂ) : ‖σ (Gram 1)‖ ≤ exp (c + n' * b_short) :=
    (hc.sumElim hz_short).norm_map_det_gram_le σ
  linarith [h_height.neg_le_of_norm_map_le h_ne h_conj]

end Twist

end TwistedLattice

end New

end

end GrhPort5

-- New.Reduction.IntegralTargetForms
section GrhPort6

/-!
# The target forms as a twisted lattice

The target forms `D.targetForms` have no evident integral structure, so a target form is called
integral if its lifts are. The maps `Θ_ϑ`, with the inner products, conjugates and integrality of
algebraic forms, make the target a twisted lattice (`New.Data.targetLattice`). Its twists are the
`m`-fold twists `ϑ`, and `ϑ` is allowed at `l` if the norm of its modulus is prime to `l`. The file
identifies the integral vectors, the conjugate norms and the volumes of this lattice.

Notions from other files:
* `New.TwistedLattice`: maps `Θ_ϑ` from a space to inner product spaces with integral structures.
* `New.Data.targetForms`: the target forms, the good forms on the space `Y_0`.
* `New.Data.TameChar`: an automorphic character `ϑ` of `U(1)` of weight `0` whose tame part is
  supported on a finite set `Q` of places, its modulus.
* `New.Data.MFoldTwist`: a twist `ϑ` whose tame part `ψ` has `ψ_w^n ≠ 1` for `w ∈ Q`, `1 ≤ n ≤ m`.
* `New.Data.Θ`: the chain of `m` lifts with twist `ϑ`, from the target forms to forms on `Y_m`.
* `New.Data.lastResidueLevel`: the group of reductions that cuts out the level of the forms on
  `Y_m`.
* `New.LevelPlaces.LevelForm.integralForms`: the forms integral at an embedding `ℂ → ℂ_l`.
-/

noncomputable section

namespace New.Data

open LevelPlaces.LevelForm

variable {P : Parameters} {D : Data P}

/-- Let `ϑ` be a tame character. Its level places, listed by `placeAt`, are the chosen places and
the places of `Q`. The left side is the group of elements of the finite adelic unitary group of
`Y_m` that are integral at every finite place and whose reductions lie in `lastResidueLevel ϑ`, that
is, are `1` at the chosen places and block upper triangular at the places of `Q`. It lies in
`D.chosenLevel`, the integral elements that reduce to `1` at every chosen place. -/
lemma levelOf_lastResidueLevel_le_chosenLevel (ϑ : D.TameChar) :
    levelOf (D.levelPlaces ϑ).placeAt (lastResidueLevel ϑ) ≤ D.chosenLevel := by
  refine Subgroup.map_mono fun k hk ↦ ?_
  rw [Subgroup.mem_comap, Subgroup.mem_bot]
  funext w
  exact eq_one_of_mem_lastResidueLevel ϑ hk w

/-- Let `ϑ` be a tame character, and `K` the level cut out by `lastResidueLevel ϑ`: the integral
elements that reduce to `1` at the chosen places and to a block upper triangular matrix at the
places of `Q`. Then `K` is sufficiently small: for every `g`, the stabiliser
`classAut Γ K g = Γ ∩ gKg⁻¹` of the coset `gK` in the group `Γ = stdRatPoints` of rational points is
trivial. -/
lemma classAut_lastResidueLevel_eq_bot (ϑ : D.TameChar) (g : Gf D.E (D.Y D.m)) :
    classAut stdRatPoints (levelOf (D.levelPlaces ϑ).placeAt (lastResidueLevel ϑ)) g = ⊥ := by
  have h_card : Fintype.card (D.Y D.m) ≤ 2 * D.n D.m := by linarith [D.card_Y_le le_rfl]
  exact D.classAut_eq_bot_of_le_chosenLevel (levelOf_lastResidueLevel_le_chosenLevel ϑ) h_card g

variable (D) in
/-- The target forms `D.targetForms` as a twisted lattice. Its twists are the `m`-fold twists `ϑ`:
twists whose tame part `ψ` has `ψ_w^n ≠ 1` for `1 ≤ n ≤ m` and `w` in its modulus, a finite set `Q`
of places. The map at `ϑ` is the chain of lifts `Θ_ϑ` to the forms on `Y_m` with the level and
character of `ϑ` and the weight given by the column counts `D.columnsY` and the last entries
`D.lastEntry D.m`. The lattice at `ι` consists of the forms integral at `ι`, and `ϑ` is allowed at
`l` if the norm `ϑ.normQ` of its modulus is prime to `l`. The coordinates of a form for the
trivial twist are those of its values at representatives of the classes, in the standard basis of
the Weyl module. -/
def targetLattice : TwistedLattice D.targetForms D.MFoldTwist where
  Space (ϑ : D.MFoldTwist) := (D.levelPlaces ϑ.toTameChar).LevelForm (lastResidueLevel ϑ.toTameChar)
    (lastLevelChar ϑ.toTameChar) D.columnsY (D.lastEntry D.m)
  lift := D.Θ
  IsAllowed (l : ℕ) (ϑ : D.MFoldTwist) := l.Coprime ϑ.normQ
  lattice (_ : D.MFoldTwist) (ι : PrimePadicIso) := integralForms ι.place
  norm_inner_le_one {ϑ} ι _ φ hφ φ' hφ' := by
    -- The place of `ῑ` is that of `ι` composed with complex conjugation.
    have hφ_conj : φ ∈ integralForms ⟨ι.place.ιₚ.comp (starRingEnd ℂ)⟩ := hφ
    have h_card (g : Gf D.E (D.Y D.m)) : Nat.card (classAut stdRatPoints
        (levelOf (D.levelPlaces ϑ.toTameChar).placeAt (lastResidueLevel ϑ.toTameChar)) g) ∣ 1 := by
      rw [classAut_lastResidueLevel_eq_bot, Subgroup.card_bot]
    have h_bound : ‖ι.place.ιₚ ((1 : ℕ) • inner ℂ φ φ')‖ ≤ 1 :=
      norm_nsmul_inner_le_one φ φ' ι.place h_card hφ_conj hφ'
    rwa [one_nsmul, ι.norm_place] at h_bound
  Coord := ValueIndex (lastResidueLevel (1 : D.MFoldTwist).toTameChar) D.columnsY
  coord := valueCoord
  gramMatrix := valueMetric (lastResidueLevel (1 : D.MFoldTwist).toTameChar) D.columnsY
  posDef_gramMatrix := posDef_valueMetric
  inner_eq := inner_eq_valueCoord (classAut_lastResidueLevel_eq_bot _)

/-- Let `y` be a target form: an automorphic form on the unitary group of the space `Y_0`, of
principal level at the chosen places, in the image of the idempotent `D.e₀`. Let `ι : ℂ ≃ ℚ̄_l`,
where `l = ι.prime`, and let `ι.place` be the embedding `ℂ → ℂ_l` that it gives. Then `y` is an
integral vector of the twisted lattice at `ι` if and only if `Θ_ϑ y` is integral at `ι.place` for
every `ϑ` with `ϑ.normQ` prime to `l`. -/
lemma mem_integralVectors_targetLattice {ι : PrimePadicIso} {y : D.targetForms} :
    y ∈ D.targetLattice.integralVectors ι ↔
      ∀ ϑ : D.MFoldTwist, Nat.Coprime ι.prime ϑ.normQ → D.Θ ϑ y ∈ integralForms ι.place :=
  TwistedLattice.mem_integralVectors

/-- Let `y` be a target form, `σ ∈ Aut ℂ`, and `φ = Θ₁ y` the lift of `y` to an algebraic form on
`Y_m` for the trivial twist, of level `K`. The coordinates of `y` in the twisted lattice are those
of the values `φ(g_c)` in the standard basis of the Weyl module, where `g_c` runs over
representatives of the classes `c ∈ Γ\G_f/K`. The left side is the sum over `c` of the squared norms
of the vectors `σ(φ(g_c))` for the Gram matrix of the Weyl module. The right side `‖φ‖²_σ` is the
same sum with the term at `c` divided by `#(Γ ∩ g_c K g_c⁻¹)`. They agree since these stabilisers
are trivial. -/
lemma normSqAt_targetLattice (y : D.targetForms) (σ : ℂ ≃+* ℂ) :
    D.targetLattice.normSqAt y σ = (D.Θ 1 y).normSqAt σ :=
  (normSqAt_eq_re_valueCoord (classAut_lastResidueLevel_eq_bot _) σ (D.Θ 1 y)).symm

/-- The volume of the twisted lattice of target forms at `ϑ` is
`chainDeterminant(ϑ) = det (Θ_ϑ* Θ_ϑ)`. -/
lemma volume_targetLattice (ϑ : D.MFoldTwist) : D.targetLattice.volume ϑ = D.chainDeterminant ϑ :=
  rfl

/-- For every `m`-fold twist `ϑ`, the map `D.targetLattice.lift ϑ` is injective on the target forms
`D.targetForms`. -/
lemma injective_lift_targetLattice (ϑ : D.MFoldTwist) :
    Function.Injective (D.targetLattice.lift ϑ) := by
  change Function.Injective (D.lowerChainAtLevel ϑ ∘ D.targetForms.subtype)
  exact (D.lowerChainAtLevel_injective ϑ).comp D.targetForms.injective_subtype

end New.Data

end

end GrhPort6

-- New.Reduction.PrimeSums
section GrhPort7

/-!
# Prime sums: main amount, expected value and total remainder

For admissible data `D` this file defines the main amount (`D.mainAmount`), the expected value
`s_main` (`D.mainPrimeSum`) and the total remainder `rem` (`D.totalRemainder`). It expresses the
total remainder through the remainders `R_q` of prime sums (`totalRemainder_eq`) and bounds `s_fin`,
`s_∞`, the direction amount and the main amount (`primeSum_le`, `jetSize_mem_Icc`,
`directionAmount_mem_Icc`, `le_mainAmount`). The modulus `q₀` is `P.q₀`.

Notions from other files:
* `lambdaKResidueClass d q n` is `Λ_K(n) = Λ(n) (1 - chiK d n)` if `n ≡ 1` modulo `q`, and `0`
  otherwise; `Λ` is the von Mangoldt function and `chiK d` is the Legendre symbol `(·/d)`.
* `primeRemainder d q z` is `R_q(z) = ∑_{n ≤ z} λ(n) (1 / n - 1 / z) - log z / φ(q) - c_q` with
  `λ = lambdaKResidueClass d q` and `c_q = (logDerivMean d q 1).re`. The function `logDerivMean d q`
  is `(∑_ψ (L'/L(quadTwist ψ d) - L'/L(ψ)) - 1) / φ(q)`, summed over the Dirichlet characters `ψ`
  modulo `q`, where `L = entireL` is the `L`-function made entire.
* `D.Φ` is the group of the `D.f` infinite places; `D.aPlaces` (`Φ_a`, the `a`-places) are those
  `≡ 1` modulo `q₀`, and `D.bPlaces` (`Φ_b`, the `b`-places) is a set of places `≡ -1` modulo `q₀`.
  The class of a place modulo `q₀` is its image under `P.placeClass`, and `-n τ` stands for
  `D.placeOfInt (-n) * τ`. The weight `κ = D.weight` is `b = a / x` on `Φ_b` and `a / x₁` elsewhere.
* `D.primeSum y τ` is `s_fin(y, τ) = ∑_{n ≤ a} Λ_K(n) (y / n - κ(-n τ))₊`.
* `D.jetSize j` is `s_∞(j) = log j! + j log (M / Ω)` with `M = D.M` and `Ω = P.bigOmega D.towerExp`,
  and the direction amount `D.directionAmount` is `∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`.
-/

noncomputable section

open Real Finset

namespace New

variable {d : ℕ} [Fact d.Prime] {q : ℕ}

/-- The function `lambdaKResidueClass d q` is the restriction of `Λ_K = lambdaKResidueClass d 1` to
the integers `n ≡ 1` modulo `q`. -/
lemma lambdaKResidueClass_eq_ite (n : ℕ) :
    lambdaKResidueClass d q n = if (n : ZMod q) = 1 then lambdaKResidueClass d 1 n else 0 := by
  simp [lambdaKResidueClass, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
    Subsingleton.elim (n : ZMod 1) 1]

/-- For `0 < z ≤ A` with `A` an integer, the sum of `Λ_K(n) (A / n - A / z)₊` over the `n ≤ A` with
`n ≡ 1` modulo `q` equals `A (R_q(z) + log z / φ(q) + c_q)`. -/
lemma sum_lambdaKResidueClass_mul_posPart [NeZero q] (A : ℕ) {z : ℝ} (hz : 0 < z) (hzA : z ≤ A) :
    ∑ n ∈ Icc 1 A, lambdaKResidueClass d q n * (A / n - A / z : ℝ)⁺ =
      A * (primeRemainder d q z + log z / q.totient + (logDerivMean d q 1).re) := by
  have hA : (A : ℝ) ≠ 0 := (hz.trans_le hzA).ne'
  rw [primeRemainder_eq_sum A hz hzA, ← sum_div]
  field_simp
  ring

namespace Data

open Parameters

variable {P : Parameters} (D : Data P)

/-- The main amount `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, that is, `m k` times the direction
amount. Here `m = D.m` is the number of theta lifts in each chain; the source has rank
`k = D.k = r + 1 - m` and the target has rank `r = D.r`. -/
def mainAmount : ℝ := D.m * D.k * D.directionAmount

/-- The expected value `s_main = a (log (a / κ̄) + c₁)` of the mean of the prime sums `s_fin(a, τ)`
over the `a`-places `τ`, that is, the main term of this mean (see `sum_aPlaces_primeSum` and
`card_aPlaces_mul_mainPrimeSum`). Here `log κ̄` is the mean of `log κ(τ)` over all `f` places, `κ`
is the weight, and `c₁ = (logDerivMean P.d 1 1).re`. -/
def mainPrimeSum : ℝ :=
  D.a * (log D.a - (∑ τ : D.Φ, log (D.weight τ)) / D.f + (logDerivMean P.d 1 1).re)

/-- The total remainder `rem = ∑ (s_fin(a, τ) - s_main)`, summed over the `a`-places `τ`; `s_fin` is
`D.primeSum` and `s_main` is `D.mainPrimeSum`. -/
def totalRemainder : ℝ := ∑ τ ∈ D.aPlaces, (D.primeSum D.a τ - D.mainPrimeSum)

/-- The set `D.aPlaces` of places `≡ 1` modulo `q₀` has `towerDeg towerExp = q₁ / q₀` elements. Here
`towerExp = D.towerExp` is the exponent with `2 ^ towerExp = m ^ 22` that selects the field
`E = P.E towerExp`, and `q₁ = P.q₁ towerExp` is the order of the root of unity that generates `E`
over `K`. -/
lemma card_aPlaces : #D.aPlaces = towerDeg D.towerExp :=
  card_placeClass_eq_one_eq_towerDeg (P.q₀.dvd_mul_right (towerDeg D.towerExp))

/-- The number `f` of all places is the number of `a`-places times `φ(q₀)`. -/
lemma f_eq_card_aPlaces_mul : D.f = #D.aPlaces * P.q₀.totient := by
  rw [card_aPlaces]
  exact numInfPlaces_E D.towerExp

/-- If `-n τ` is a `b`-place, hence `≡ -1` modulo `q₀`, then `τ` is an `a`-place (`τ ≡ 1`) if and
only if `n ≡ 1` modulo `q₀`. -/
lemma mem_aPlaces_iff_of_mul_mem_bPlaces {n : ℕ} {τ : D.Φ}
    (hτ : D.placeOfInt (-n) * τ ∈ D.bPlaces) :
    τ ∈ D.aPlaces ↔ (n : ZMod P.q₀) = 1 := by
  have h_dvd : P.q₀ ∣ P.q₁ D.towerExp := P.q₀.dvd_mul_right (towerDeg D.towerExp)
  have h_class : P.placeClass h_dvd (D.placeOfInt (-n)) * P.placeClass h_dvd τ = -1 :=
    (map_mul _ _ _).symm.trans (D.placeClass_of_mem_bPlaces _ hτ)
  calc τ ∈ D.aPlaces ↔ P.placeClass h_dvd τ = 1 := by rw [aPlaces, mem_filter_univ]
    _ ↔ P.placeClass h_dvd (D.placeOfInt (-n)) = -1 := by rw [← h_class, left_eq_mul]
    _ ↔ (n : ZMod P.q₀) = 1 := by simp [placeClass_placeOfInt_eq_neg_one_iff]

/-- As `τ` runs over the `a`-places `D.aPlaces`, the place `-n τ = D.placeOfInt (-n) * τ` lies in
`D.bPlaces` for `#D.bPlaces` values of `τ` if `n ≡ 1` modulo `q₀`, and for none otherwise. -/
lemma card_filter_mem_bPlaces (n : ℕ) :
    #{τ ∈ D.aPlaces | D.placeOfInt (-n) * τ ∈ D.bPlaces} =
      if (n : ZMod P.q₀) = 1 then #D.bPlaces else 0 := by
  split_ifs with hn
  · refine card_equiv (Equiv.mulLeft (D.placeOfInt (-n))) fun τ ↦ ?_
    simpa using fun hτ ↦ (D.mem_aPlaces_iff_of_mul_mem_bPlaces hτ).2 hn
  · simpa [filter_eq_empty_iff] using
      fun τ hτa hτb ↦ hn ((D.mem_aPlaces_iff_of_mul_mem_bPlaces (τ := τ) hτb).1 hτa)

/-- The contribution of one integer `n` to the sum of the prime sums `D.primeSum D.a τ` over the
places `τ ≡ 1` modulo `q₀` (the set `D.aPlaces`). So every `τ` gives the term of weight `a / x₁`,
and if `n ≡ 1` modulo `q₀` there is one correction to the weight `a / x` for each place of
`D.bPlaces`. -/
lemma sum_aPlaces_lambdaKResidueClass_mul_posPart (n : ℕ) :
    ∑ τ ∈ D.aPlaces, lambdaKResidueClass P.d 1 n * (D.a / n - D.weight (D.placeOfInt (-n) * τ) : ℝ)⁺
      =
      #D.aPlaces * (lambdaKResidueClass P.d 1 n * (D.a / n - D.a / D.x₁ : ℝ)⁺) +
        #D.bPlaces * (lambdaKResidueClass P.d P.q₀ n * (D.a / n - D.a / D.x : ℝ)⁺ -
          lambdaKResidueClass P.d P.q₀ n * (D.a / n - D.a / D.x₁ : ℝ)⁺) := by
  have h_term (σ : D.Φ) : (D.a / n - D.weight σ : ℝ)⁺ = (D.a / n - D.a / D.x₁ : ℝ)⁺ +
      if σ ∈ D.bPlaces then (D.a / n - D.a / D.x : ℝ)⁺ - (D.a / n - D.a / D.x₁ : ℝ)⁺ else 0 := by
    rw [cast_weight]
    split_ifs <;> ring
  have h_sum : ∑ τ ∈ D.aPlaces, (D.a / n - D.weight (D.placeOfInt (-n) * τ) : ℝ)⁺ =
      #D.aPlaces * (D.a / n - D.a / D.x₁ : ℝ)⁺ +
        #{τ ∈ D.aPlaces | D.placeOfInt (-n) * τ ∈ D.bPlaces} *
        ((D.a / n - D.a / D.x : ℝ)⁺ - (D.a / n - D.a / D.x₁ : ℝ)⁺) := by
    simp only [h_term, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [← mul_sum, h_sum, card_filter_mem_bPlaces, lambdaKResidueClass_eq_ite (q := P.q₀)]
  split_ifs <;> simp [mul_add, mul_sub, mul_left_comm]

/-- The sum over the `a`-places `τ` of the prime sums `D.primeSum a τ = s_fin(a, τ) = ∑_{1 ≤ n ≤ a}
Λ_K(n) (a / n - κ(-n τ))₊` is `a` times the remainders `#Φ_b (R_{q₀}(x) - R_{q₀}(x₁)) + #Φ_a R₁(x₁)`
plus `a` times the main terms `#Φ_a (log x₁ + c₁) + #Φ_b log (x / x₁) / φ(q₀)`. -/
lemma sum_aPlaces_primeSum :
    ∑ τ ∈ D.aPlaces, D.primeSum D.a τ =
      D.a * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁) +
          #D.aPlaces * primeRemainder P.d 1 D.x₁) +
        D.a * (#D.aPlaces * (D.logX₁ + (logDerivMean P.d 1 1).re) +
          #D.bPlaces * ((D.logX - D.logX₁) / P.q₀.totient)) := by
  simp only [primeSum]
  rw [sum_comm, sum_congr rfl fun n _ ↦ D.sum_aPlaces_lambdaKResidueClass_mul_posPart n]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_lambdaKResidueClass_mul_posPart (q := 1) D.a (exp_pos D.logX₁) D.le_of_hasLogBound,
    sum_lambdaKResidueClass_mul_posPart (q := P.q₀) D.a (exp_pos D.logX) D.le_of_hasLogBound,
    sum_lambdaKResidueClass_mul_posPart (q := P.q₀) D.a (exp_pos D.logX₁) D.le_of_hasLogBound,
    log_exp D.logX, log_exp D.logX₁, Nat.totient_one, Nat.cast_one]
  ring

/-- The sum of `log κ(τ)` over all `D.f` places `τ` is `f log (a / x₁) - #Φ_b log (x / x₁)`. This
holds since the weight `κ = D.weight` is `a / x` on the set `Φ_b = D.bPlaces` of `b`-places and
`a / x₁` elsewhere. -/
lemma sum_log_weight :
    ∑ τ : D.Φ, log (D.weight τ) = D.f * (log D.a - D.logX₁) - #D.bPlaces * (D.logX - D.logX₁) := by
  have h_log (τ : D.Φ) :
      log (D.weight τ) = log D.a - D.logX₁ - if τ ∈ D.bPlaces then D.logX - D.logX₁ else 0 := by
    rw [cast_weight]
    split_ifs <;> simp [log_div, (HasLogBound.pos D).ne']
  simp [h_log, sum_sub_distrib, mul_sub, Finset.univ_inter]

/-- Let `s_main = D.mainPrimeSum = a (log a - f⁻¹ ∑_τ log κ(τ) + c₁)`, the sum running over all `f`
places with weights `κ = D.weight`. Then `#Φ_a s_main` equals
`a (#Φ_a (log x₁ + c₁) + #Φ_b log (x / x₁) / φ(q₀))`, the main term of the sum of `D.primeSum a τ`
over `τ ∈ Φ_a` in `sum_aPlaces_primeSum`. -/
lemma card_aPlaces_mul_mainPrimeSum :
    #D.aPlaces * D.mainPrimeSum =
      D.a * (#D.aPlaces * (D.logX₁ + (logDerivMean P.d 1 1).re) +
        #D.bPlaces * ((D.logX - D.logX₁) / P.q₀.totient)) := by
  have hf : (#D.aPlaces * P.q₀.totient : ℝ) ≠ 0 := by
    rw [← Nat.cast_mul, ← f_eq_card_aPlaces_mul]
    exact (HasLogBound.pos D).ne'
  rw [mainPrimeSum, sum_log_weight, f_eq_card_aPlaces_mul, Nat.cast_mul]
  field [left_ne_zero_of_mul hf, right_ne_zero_of_mul hf]

/-- The total remainder `∑_{τ ∈ Φ_a} (D.primeSum a τ - D.mainPrimeSum)` is
`a (#Φ_b (R_{q₀}(x) - R_{q₀}(x₁)) + #Φ_a R₁(x₁))`. -/
lemma totalRemainder_eq :
    D.totalRemainder =
      D.a * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁) +
        #D.aPlaces * primeRemainder P.d 1 D.x₁) := by
  rw [totalRemainder, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_aPlaces_primeSum,
    card_aPlaces_mul_mainPrimeSum, add_sub_cancel_right]

/-- For `0 ≤ y ≤ a = D.a`, `n ≥ 1` and a place `σ` (an element of `D.Φ`) of weight
`κ(σ) = D.weight σ`, the term `Λ_K(n) (y / n - κ(σ))₊` is at most `2 y Λ(n) / n` for `n` up to the
cut-off `x₁ = D.x₁`, and at most `0` for `n > x₁` because `κ(σ) ≥ a / x₁`. -/
lemma lambdaKResidueClass_mul_posPart_le_ite {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (σ : D.Φ) {n : ℕ}
    (hn : 0 < n) :
    lambdaKResidueClass P.d 1 n * (y / n - D.weight σ : ℝ)⁺ ≤
      if n ∈ Ioc 0 ⌊D.x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 := by
  split_ifs with h_mem
  · have h_part : (y / n - D.weight σ : ℝ)⁺ ≤ y / n :=
      sup_le (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
    calc _ ≤ 2 * ArithmeticFunction.vonMangoldt n * (y / n) :=
          mul_le_mul (lambdaKResidueClass_le_two_mul_vonMangoldt n) h_part (posPart_nonneg _)
            (by positivity)
      _ = 2 * y * (ArithmeticFunction.vonMangoldt n / n) := by ring
  · have hxn : D.x₁ ≤ n := (Nat.lt_of_floor_lt (by simpa [hn] using h_mem)).le
    have h_le : y / n ≤ D.weight σ :=
      calc y / n ≤ D.a / D.x₁ := by gcongr
        _ ≤ D.weight σ := (D.weight_mem_Icc σ).1
    rw [posPart_eq_zero.2 (sub_nonpos.2 h_le), mul_zero]

/-- For `0 ≤ y ≤ a = D.a` and every place `τ` (an element of `D.Φ`) the prime sum `s_fin(y,
τ) = ∑_{1 ≤ n ≤ a} Λ_K(n) (y / n - κ(-n τ))₊` is at most `4 y log x₁`, as only `n ≤ x₁` count. -/
lemma primeSum_le {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (τ : D.Φ) :
    D.primeSum y τ ≤ 4 * y * D.logX₁ := by
  have h_log : log ⌊D.x₁⌋₊ ≤ D.logX₁ :=
    (log_le_iff_le_exp (mod_cast Nat.floor_pos.2 (D.le_of_hasLogBound : 1 ≤ D.x₁))).2
      (Nat.floor_le (exp_nonneg _))
  calc D.primeSum y τ
      ≤ ∑ n ∈ Icc 1 D.a,
          if n ∈ Ioc 0 ⌊D.x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 :=
        sum_le_sum fun n hn ↦ D.lambdaKResidueClass_mul_posPart_le_ite hy hya _ (mem_Icc.1 hn).1
    _ ≤ ∑ n ∈ Ioc 0 ⌊D.x₁⌋₊, 2 * y * (ArithmeticFunction.vonMangoldt n / n) := by
        rw [sum_ite_mem]
        exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun n _ _ ↦ by positivity
    _ ≤ 2 * y * (2 * D.logX₁) := by grw [← mul_sum, sum_vonMangoldt_div_le, h_log]
    _ = 4 * y * D.logX₁ := by ring

/-- For `0 ≤ y ≤ a` and every place `τ` the prime sum `D.primeSum y τ = ∑_{1 ≤ n ≤ a} Λ_K(n)
(y / n - κ(-n τ))₊` lies between `0` and `y log b`. -/
lemma primeSum_mem_Icc {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (τ : D.Φ) :
    D.primeSum y τ ∈ Set.Icc 0 (y * D.logB) := by
  have h_scale : 4 * D.logX₁ ≤ D.logB := D.le_of_hasLogBound
  refine ⟨sum_nonneg fun n _ ↦ mul_nonneg (lambdaKResidueClass_nonneg P.d 1 n) (posPart_nonneg _),
    ?_⟩
  grw [D.primeSum_le hy hya, ← h_scale]
  linarith

/-- For an integer `y ≤ a` the quantity `s_∞(y) = D.jetSize y = log y! + y log (M / Ω)` satisfies
`20 y log b ≤ s_∞(y) ≤ 25 y log b`. Here `M = D.M = p₀ p₁` is the principal level, a product of two
primes in `[b¹⁰, b¹¹]`, `Ω = P.bigOmega D.towerExp = exp (γ - Re L'/L(1, χ_K)) 2π / rd_E` with `γ`
Euler's constant and `rd_E` the root discriminant of `E`, and `log b = D.logB`. -/
lemma jetSize_mem_Icc {y : ℕ} (hya : y ≤ D.a) :
    D.jetSize y ∈ Set.Icc (20 * y * D.logB) (25 * y * D.logB) := by
  have h_fact : log y.factorial ≤ y * (2 * D.logB) := by
    have ha : (D.a : ℝ) ≤ D.b ^ 2 := D.le_of_hasLogBound
    calc log y.factorial ≤ log ((D.b ^ 2) ^ y) := by
          gcongr
          grw [Nat.factorial_le_pow, Nat.cast_pow, hya, ha]
      _ = y * (2 * D.logB) := by simp
  obtain ⟨h_log_lower, h_log_upper⟩ :
      log (D.M / P.bigOmega D.towerExp) ∈ Set.Icc (20 * D.logB) (23 * D.logB) :=
    D.log_M_div_bigOmega_mem_Icc
  have h_lower : y * (20 * D.logB) ≤ y * log (D.M / P.bigOmega D.towerExp) := by gcongr
  have h_upper : y * log (D.M / P.bigOmega D.towerExp) ≤ y * (23 * D.logB) := by gcongr
  rw [jetSize]
  constructor <;> linarith [log_natCast_nonneg y.factorial]

/-- For a place `τ` of weight `y = D.weight τ`, the difference `s_∞(y) - s_fin(y, τ)` lies between
`y log b` and `25 y log b`. -/
lemma jetSize_sub_primeSum_mem_Icc (τ : D.Φ) :
    D.jetSize (D.weight τ) - D.primeSum (D.weight τ) τ ∈
      Set.Icc (D.weight τ * D.logB) (25 * D.weight τ * D.logB) := by
  have hκa : (D.weight τ : ℝ) ≤ D.a := D.le_of_hasLogBound
  obtain ⟨h_jet_lower, h_jet_upper⟩ : D.jetSize (D.weight τ) ∈
      Set.Icc (20 * D.weight τ * D.logB) (25 * D.weight τ * D.logB) :=
    D.jetSize_mem_Icc (mod_cast hκa)
  obtain ⟨h_prime_lower, h_prime_upper⟩ :
      D.primeSum (D.weight τ) τ ∈ Set.Icc 0 (D.weight τ * D.logB) :=
    D.primeSum_mem_Icc (Nat.cast_nonneg _) hκa τ
  constructor <;> linarith

/-- The direction amount `D.directionAmount = ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, summed over all `f`
places with weights `κ`, lies between `b #Φ_a` and `25 f b log b`. -/
lemma directionAmount_mem_Icc :
    D.directionAmount ∈ Set.Icc (D.b * #D.aPlaces) (25 * D.f * D.b * D.logB) := by
  have h_log : 0 ≤ D.logB := (HasLogBound.pos D).le
  constructor
  · -- On the `b`-places `κ = b`, and there are at least `#Φ_a / log b` of them.
    calc D.b * #D.aPlaces ≤ D.b * (#D.bPlaces * D.logB) := by
          grw [card_aPlaces, D.towerDeg_le_card_bPlaces_mul]
      _ = ∑ τ ∈ D.bPlaces, D.weight τ * D.logB := by
        simp +contextual [D.weight_eq, ← D.exp_logB, mul_left_comm]
      _ ≤ ∑ τ : D.Φ, D.weight τ * D.logB := sum_le_univ_sum_of_nonneg fun τ ↦ by positivity
      _ ≤ D.directionAmount := sum_le_sum fun τ _ ↦ (D.jetSize_sub_primeSum_mem_Icc τ).1
  · calc D.directionAmount ≤ ∑ τ : D.Φ, 25 * D.weight τ * D.logB :=
          sum_le_sum fun τ _ ↦ (D.jetSize_sub_primeSum_mem_Icc τ).2
      _ ≤ ∑ _τ : D.Φ, 25 * D.b * D.logB := by
          gcongr with τ
          exact D.weight_le_b τ
      _ = 25 * D.f * D.b * D.logB := by simp [mul_assoc, mul_left_comm]

/-- The main amount `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))` is at least `x⁴ f a`. Here
`m ∈ [√x, 2 √x]` is the number of theta lifts, `k = r + 1 - m` is the rank of the source
(`r ∈ [x⁵, 3 x⁵]` that of the target), `x` is the first cut-off, `b` is the weight on `D.bPlaces`
and `a = x b`. -/
lemma le_mainAmount : D.x ^ 4 * D.f * D.a ≤ D.mainAmount := by
  -- The first step is an inequality between products of the parameters, compared by logarithms.
  calc D.x ^ 4 * D.f * D.a ≤ D.m * D.k * (D.b * towerDeg D.towerExp) := D.le_of_hasLogBound
    _ ≤ D.mainAmount := by grw [mainAmount, ← D.card_aPlaces, D.directionAmount_mem_Icc.1]

/-- The main amount `D.mainAmount` is nonnegative. -/
lemma mainAmount_nonneg : 0 ≤ D.mainAmount := le_trans (by positivity) D.le_mainAmount

end Data

end New

end

end GrhPort7

-- New.UpperBound.Divisibility.ChainDatumExpansion
section GrhPort8

/-!
# Two invariant sums of translates attached to a chain datum

A chain datum `Ψ` has a plain tensor `φ♭` and a glued tensor `Glue φ♭`, and the latter is jointly
invariant. Expanding the gluing writes `Glue φ♭` as a double sum of translates of the vacuum
(`IsChainDatum.gluedTensor_eq_sum_translates`), and collecting its terms gives a weak chain datum
(`IsChainDatum.exists_isWeakChainDatum_compositeLift_eq`); this serves for sums of norms and for the
primes `p ≠ N`. The projection on vacua above `N` takes `Glue φ♭` to `φ♭`, so `φ♭` is jointly
invariant too (`IsChainDatum.isWeakChainDatum`); this serves for `p = N`.

Notions from other files:
* `D : Data P`: a CM field `E` with `f` infinite places, spaces `X_0, …, X_m` over it in a chain of
  `m` theta lifts, `X_j` of rank `n_j`, and a prime level `N = π π̄` with `π = D.piN`.
* `D.piNPlaces`: the places `w ∣ π`.
* `D.X j = D.InitIndex j ⊕ Unit`: the basis indices of `X_j`; the last one is the `Unit` summand.
* A tuple of translations `t`: a finite adelic matrix `t j` for each `j`, with rows indexed by
  `X_{j+1}` and columns by `X_j`. It is admissible for `q` if each `t j`, times the conjugate of
  `D.piM`, is integral at the places prime to `q`.
* `D.translateDatum t j`: the integral vacuum of `Hom(X_j, X_{j+1})` translated by the matrix `t j`.
* `D.gluedDoubleLiftDatum v i`: the gluing, the sum over `y` modulo `N` of the translates of
  `v (2 i) ⊗ v (2 i + 1)` by the last column `-y / N` and the last row `-ȳ / N`.
* `plainTensor Ψ`, `gluedTensor Ψ`: the tensors `φ♭ = ∑ x, Ψ x • ⊗ⱼ translateDatum x j` and
  `Glue φ♭`.
* `IsAdmissibleCombination v A q d p B z`: `z = ∑ x, r x • v x` with `r` supported in `A`, each
  `d * r x` integral away from `q` and, if `p` holds, all conjugates of `r` of `ℓ¹`-norm at most
  `B`.
* `IsChainDatum ϑ Ψ`, `IsWeakChainDatum ϑ Ψ`: admissible coefficients whose glued, respectively
  plain, tensor is jointly invariant under the levels `D.levelX j`; the conditions on support and
  sum of norms are weaker for a weak chain datum.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

namespace New.Data

open TensorProduct Seesaw Space TensorChain

variable {P : Parameters} (D : Data P)

variable {D} in
/-- A place `w` above the level `N` does not divide `ϑ.normQ`, the product of the norms of the
places in the finite set `ϑ.Q` of the tame character `ϑ`. -/
lemma TameChar.normQ_notMem_of_N_mem (ϑ : D.TameChar) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) : ↑ϑ.normQ ∉ w.asIdeal :=
  w.isPrime.notMem_of_isCoprime_of_mem ϑ.coprime.coprime_mul_left.cast hw

/-- Let `ϑ` be a tame character and `ϑ.normQ = q` the product of the norms of the places in its
finite set `ϑ.Q`. Let the tuple of translations `t` be admissible for `q`: each matrix `t j`, times
the conjugate of `D.piM`, is integral at the places prime to `q`. Then the projection on the vacuum
at the places of `D.piNPlaces` and their conjugates fixes the translate `D.translateDatum t j` of
the integral vacuum by `t j`. -/
lemma vacuumProjFinPart_translateDatum (ϑ : D.TameChar) {t : D.Translations}
    (ht : t ∈ D.admissibleTranslations ϑ.normQ) (j : ℕ) :
    vacuumProjFinPart (D.homX j) D.piNPlaces (D.translateDatum t j) = D.translateDatum t j := by
  -- `t j` is integral above `N`: these places are not chosen and do not divide the modulus.
  refine Subtype.ext (D.projOn_translateDatum
    (D.mem_integralAfter_of_mem_admissibleTranslations ht fun w hw ↦ ?_))
  have hN : ↑D.N ∈ w.asIdeal := by simpa [D.isSplitLevel_piNPlaces.natCast_mem_iff] using hw
  exact ⟨ϑ.normQ_notMem_of_N_mem hN, .inr (D.not_isChosen_of_N_mem hN).right⟩

/-- Let `y` be a vector on `X_{j+1}` of classes modulo `N` at each `w ∣ π`, and suppose that the
adelic matrix `poleColumn`, with last column `-y / N` at these places and all other entries `0`, is
integral at these places and their conjugates. Then `y = 0`. -/
lemma eq_zero_of_poleColumn_mem_integralBox {j : ℕ} {y : D.X (j + 1) → D.piNPlaces → ZMod D.N}
    (hy : poleColumn (D.InitIndex j) y ∈
      integralBox (D.X (j + 1) × D.X j) (D.piNPlaces : Set (FinPlace D.E)).conjClosure) :
    y = 0 := by
  funext k
  rw [Pi.zero_apply, ← D.isSplitLevel_piNPlaces.reduction.map_zero, eq_comm,
    D.isSplitLevel_piNPlaces.reduction_eq_iff]
  intro w
  have h_entry : Valued.v (poleColumn (D.InitIndex j) y (k, Sum.inr ()) w) ≤ 1 :=
    idem_mul_mem_Ô.1 (mem_integralBox.1 hy (k, Sum.inr ())) w (.inl w.2)
  simpa [poleColumn] using h_entry

/-- Let `t` be a tuple of translations that is admissible for `ϑ.normQ`, the product of the norms of
the places in the set of the tame character `ϑ`. Gluing the `i`-th double lift means summing, over
the vectors `y` on `X_{2i+1}` of classes modulo `N` at each place `w ∣ π`, the translates of
`translateDatum t (2 i) ⊗ translateDatum t (2 i + 1)` by the last column `-y / N` and the last row
`-ȳ / N`. The projection on the vacuum at the places above `N`, applied to both factors of this sum
`D.gluedDoubleLiftDatum`, keeps only the term `y = 0`, so it undoes the gluing. -/
lemma vacuumProjFinPart_gluedDoubleLiftDatum (ϑ : D.TameChar) {t : D.Translations}
    (ht : t ∈ D.admissibleTranslations ϑ.normQ) (i : ℕ) :
    map (vacuumProjFinPart (D.homX (2 * i)) D.piNPlaces)
      (vacuumProjFinPart (D.homX (2 * i + 1)) D.piNPlaces)
        (D.gluedDoubleLiftDatum (D.translateDatum t) i) =
      D.translateDatum t (2 * i) ⊗ₜ D.translateDatum t (2 * i + 1) := by
  classical
  -- The projection keeps a further translate by `y` if `y` is integral above `N`, else kills it.
  have h_proj (j : ℕ) (y : D.X (j + 1) × D.X j → 𝔸f D.E) :
      vacuumProjFinPart (D.homX j) D.piNPlaces
        (heisenbergFinPart (D.homX j) y (D.translateDatum t j)) =
        boxIndicator (D.X (j + 1) × D.X j) (D.piNPlaces : Set (FinPlace D.E)).conjClosure y •
          heisenbergFinPart (D.homX j) y (D.translateDatum t j) :=
    Subtype.ext (projOn_finHeisenbergOp _
      (Subtype.ext_iff.1 (D.vacuumProjFinPart_translateDatum ϑ ht j)) y)
  simp only [gluedDoubleLiftDatum, doubleLiftGluing, LinearMap.sum_apply, map_sum, map_tmul, h_proj]
  rw [Fintype.sum_eq_single 0]
  · unfold poleColumn poleRow
    simp [← Pi.zero_def, residueOverN, heisenbergFinPart, LinearMap.restrict_apply,
      finHeisenbergOp, stdLattice.semichar]
  · exact fun y hy ↦ by simp [mt D.eq_zero_of_poleColumn_mem_integralBox hy]

/-- Let the tuple of translations `t` vanish at the places above `N` and let the matrix `z` vanish
at all other places, that is, outside `D.piNPlaces` and its conjugate. Then translating the integral
vacuum by `t j` and then by `z` is translating it by `z + t j`: as the supports are disjoint, there
is no phase. -/
lemma heisenbergFinPart_translateDatum_of_disjoint {t : D.Translations}
    (ht : ∀ (j : ℕ) (k : D.X (j + 1) × D.X j) (w : FinPlace D.E), ↑D.N ∈ w.asIdeal → t j k w = 0)
    (j : ℕ) (z : D.X (j + 1) × D.X j → 𝔸f D.E)
    (hz : ∀ (k : D.X (j + 1) × D.X j) (w : FinPlace D.E),
      w ∉ D.piNPlaces → star w ∉ D.piNPlaces → z k w = 0) :
    (D.homX j).heisenbergFinPart z (D.translateDatum t j) =
      (D.homX j).heisenbergFinPart (z + t j) (D.translateDatum 0 j) := by
  have h_orth (k : D.X (j + 1) × D.X j) : star (t j k) * z k = 0 := by
    ext w
    by_cases hw : ↑D.N ∈ w.asIdeal
    · simp [ht j k (star w) (by simpa using hw)]
    · rw [D.isSplitLevel_piNPlaces.natCast_mem_iff, not_or] at hw
      simp [hz k w hw.left hw.right]
  ext1
  simp [translateDatum, finHeisenbergOp_finHeisenbergOp, dotProduct, h_orth]

open scoped Classical in
/-- Let the translations `t` vanish at the places above `N`. Then `D.gluedDoubleLiftDatum` is a sum
over the vectors `y` on `X_{2i+1}` of classes modulo `N` at each place `w ∣ π` (`D.piNPlaces`). Its
term is the tensor of the translates of the integral vacuum by `t (2 i)` plus `poleColumn`, the
matrix with last column `-y / N` at the `w ∣ π`, and by `t (2 i + 1)` plus `poleRow`, the matrix
with last row `-ȳ / N` at their conjugates. -/
lemma gluedDoubleLiftDatum_translateDatum {t : D.Translations}
    (ht : ∀ (j : ℕ) (k : D.X (j + 1) × D.X j) (w : FinPlace D.E), ↑D.N ∈ w.asIdeal → t j k w = 0)
    (i : ℕ) :
    D.gluedDoubleLiftDatum (D.translateDatum t) i = ∑ y : D.X (2 * i + 1) → D.piNPlaces → ZMod D.N,
      (D.homX (2 * i)).heisenbergFinPart (poleColumn (D.InitIndex (2 * i)) y + t (2 * i))
          (D.translateDatum 0 (2 * i)) ⊗ₜ
        (D.homX (2 * i + 1)).heisenbergFinPart
          (poleRow (D.InitIndex (2 * i + 1 + 1)) y + t (2 * i + 1))
          (D.translateDatum 0 (2 * i + 1)) := by
  simp only [gluedDoubleLiftDatum, doubleLiftGluing, LinearMap.sum_apply, map_tmul,
    D.heisenbergFinPart_translateDatum_of_disjoint ht _ _
      fun k w hw _ ↦ poleColumn_apply_eq_zero _ k w hw,
    D.heisenbergFinPart_translateDatum_of_disjoint ht _ _
      fun k w _ hw_star ↦ poleRow_apply_eq_zero _ k w hw_star]

/-- The index set of the gluing: for each of the `ϱ + 1 = m / 2` double lifts, a vector on the
middle space `X_{2 i + 1}` modulo `N` at each place `w ∣ π`. -/
abbrev GluingClasses : Type :=
  ∀ i : Fin (D.ϱ + 1), D.X (2 * (i : ℕ) + 1) → D.piNPlaces → ZMod D.N

variable {D} in
/-- The tuple of translations `z` attached to the classes `y`: in the `i`-th double lift, `z (2 i)`
has last column `-y i / N` and the last row of `z (2 i + 1)` is its conjugate; all other entries
are `0`. -/
noncomputable def gluingTuple (y : D.GluingClasses) : D.Translations :=
  ∑ i : Fin (D.ϱ + 1), (Pi.single (2 * (i : ℕ)) (poleColumn (D.InitIndex (2 * i)) (y i)) +
    Pi.single (2 * (i : ℕ) + 1) (poleRow (D.InitIndex (2 * i + 1 + 1)) (y i)))

variable {D} in
lemma gluingTuple_two_mul (y : D.GluingClasses) (i : Fin (D.ϱ + 1)) :
    gluingTuple y (2 * i) = poleColumn (D.InitIndex (2 * i)) (y i) := by
  rw [gluingTuple, Finset.sum_apply, Fintype.sum_eq_single i]
  · simp
  · intro i' hi'
    simp [show (i : ℕ) ≠ i' by lia, show 2 * (i : ℕ) ≠ 2 * i' + 1 by lia]

variable {D} in
lemma gluingTuple_two_mul_add_one (y : D.GluingClasses) (i : Fin (D.ϱ + 1)) :
    gluingTuple y (2 * i + 1) = poleRow (D.InitIndex (2 * i + 1 + 1)) (y i) := by
  rw [gluingTuple, Finset.sum_apply, Fintype.sum_eq_single i]
  · simp
  · intro i' hi'
    simp [show (i : ℕ) ≠ i' by lia, show 2 * (i : ℕ) + 1 ≠ 2 * i' by lia]

variable {D} in
/-- For each class `y` in `D.GluingClasses`, the tuple of translations `gluingTuple y` lies in
`D.supportedTranslations D.N`: it vanishes at all places prime to `N`. -/
lemma gluingTuple_mem_supportedTranslations (y : D.GluingClasses) :
    gluingTuple y ∈ D.supportedTranslations D.N := by
  intro j k w hw
  obtain ⟨hw_notMem, hw_star⟩ : w ∉ D.piNPlaces ∧ star w ∉ D.piNPlaces := by
    simpa [D.isSplitLevel_piNPlaces.natCast_mem_iff] using hw
  have h_single (l : ℕ) (z : D.X (l + 1) × D.X l → 𝔸f D.E)
      (hz : ∀ k' : D.X (l + 1) × D.X l, z k' w = 0) :
      (Pi.single l z : D.Translations) j k w = 0 := by
    obtain rfl | h_ne := eq_or_ne j l <;> simp [*]
  refine Finset.sum_induction _ (fun z : D.Translations ↦ z j k w = 0)
    (by simp +contextual) (by simp) fun i _ ↦ ?_
  simp [h_single _ _ fun k' ↦ poleColumn_apply_eq_zero (y i) k' w hw_notMem,
    h_single _ _ fun k' ↦ poleRow_apply_eq_zero (y i) k' w hw_star]

open scoped Classical in
/-- A class of the gluing assigns a residue modulo `N` to each double lift `i`, basis index of
`X_{2i+1}` and place `w ∣ π`. There are at most `N ^ (f m n_m / 2)` of them. -/
lemma card_gluingClasses_le : Fintype.card D.GluingClasses ≤ D.N ^ (D.f * D.m * D.n D.m / 2) := by
  -- There are `m / 2 = ϱ + 1` double lifts, each with at most `N ^ (f n_m)` classes.
  have hm : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  have h_exponent : D.f * D.m * D.n D.m = D.f * D.n D.m * (D.ϱ + 1) * 2 := by
    linear_combination (D.f * D.n D.m) * hm
  have h_pair (i : Fin (D.ϱ + 1)) :
      Fintype.card (D.X (2 * (i : ℕ) + 1) → D.piNPlaces → ZMod D.N) ≤ D.N ^ (D.f * D.n D.m) :=
    calc _ = D.N ^ (D.f * D.n (2 * i + 1)) := by
          rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_coe, card_piNPlaces,
            card_X, pow_mul]
      _ ≤ D.N ^ (D.f * D.n D.m) :=
        Nat.pow_le_pow_right NeZero.one_le (Nat.mul_le_mul_left _ (D.n_mono (by lia)))
  calc Fintype.card D.GluingClasses
    _ = ∏ i : Fin (D.ϱ + 1), Fintype.card (D.X (2 * (i : ℕ) + 1) → D.piNPlaces → ZMod D.N) :=
      Fintype.card_pi
    _ ≤ (D.N ^ (D.f * D.n D.m)) ^ (D.ϱ + 1) := by
      simpa using Finset.prod_le_pow_card .univ _ _ fun i _ ↦ h_pair i
    _ = D.N ^ (D.f * D.m * D.n D.m / 2) := by
      rw [h_exponent, Nat.mul_div_cancel _ two_pos, ← pow_mul]

/-- The tensor `⊗ⱼ translateDatum t j` of the translates of the integral vacuum by `t`, grouped by
double lifts and not glued. -/
noncomputable def ungluedVacuum (t : D.Translations) : D.ChainTensor :=
  pure (fun i : ℕ ↦ D.translateDatum t (2 * i) ⊗ₜ D.translateDatum t (2 * i + 1)) (D.ϱ + 1)

variable {D} in
/-- The plain tensor of `Ψ` is `∑ x, Ψ x • D.ungluedVacuum x`. -/
lemma plainTensor_eq_sum_ungluedVacuum (Ψ : D.Translations →₀ ℂ) :
    plainTensor Ψ = Ψ.sum fun (x : D.Translations) (c : ℂ) ↦ c • D.ungluedVacuum x :=
  rfl

open scoped Classical in
/-- If the translations `t` vanish at the places above `N`, the glued tensor `D.gluedVacuum t` is
the sum, over the classes `y` of the gluing, of `D.ungluedVacuum (t + gluingTuple y)`: the tensors,
not glued, of the translates of the integral vacuum by `t + gluingTuple y`. -/
lemma gluedVacuum_eq_sum_translates {t : D.Translations}
    (ht : ∀ (j : ℕ) (k : D.X (j + 1) × D.X j) (w : FinPlace D.E), ↑D.N ∈ w.asIdeal → t j k w = 0) :
    D.gluedVacuum t = ∑ y : D.GluingClasses, D.ungluedVacuum (t + gluingTuple y) := by
  have h_datum (x : D.Translations) (j : ℕ) :
      D.translateDatum x j = (D.homX j).heisenbergFinPart (x j) (D.translateDatum 0 j) :=
    Subtype.ext (by simp [translateDatum, finHeisenbergOp_finHeisenbergOp])
  -- Expand each double lift, then the tensor product of the sums.
  unfold gluedVacuum ungluedVacuum
  rw [pure_congr fun i _ ↦ D.gluedDoubleLiftDatum_translateDatum ht i]
  refine pure_sum _ _ fun y i ↦ ?_
  rw [h_datum, h_datum _ (2 * i + 1), add_comm t, Pi.add_apply, Pi.add_apply, gluingTuple_two_mul,
    gluingTuple_two_mul_add_one]

variable {D} in
/-- Adding a tuple `z` that vanishes at the places not above `N` to a tuple that is admissible for
`q` gives a tuple that is admissible for `q N`. -/
lemma add_mem_admissibleTranslations_mul_N {q : ℕ} {t z : D.Translations}
    (ht : t ∈ D.admissibleTranslations q) (hz : z ∈ D.supportedTranslations D.N) :
    t + z ∈ D.admissibleTranslations (q * D.N) := by
  intro j k w hw
  rw [Nat.cast_mul, w.isPrime.mul_mem_iff_mem_or_mem, not_or] at hw
  simpa [hz j k w hw.right] using ht j k w hw.left

open scoped Classical in
variable {D} in
/-- A class `y` of the gluing gives a residue modulo `N` for each double lift, middle basis index
and place `w ∣ π`, and `gluingTuple y` puts `-y / N` in the corresponding last columns and its
conjugate in the last rows. `D.ungluedVacuum t` is the tensor product over `j` of the translates of
the integral vacuum by `t j`.

Let the tuple `t` be admissible for `q`: each `t j`, times the conjugate of `D.piM`, is integral at
the places prime to `q`. Then the sum of `D.ungluedVacuum (t + gluingTuple y)` over all classes `y`
equals `∑ x, r x • D.ungluedVacuum x` with `r` supported on tuples admissible for `q N`. The values
of `r` are integral away from `q` with denominator `1`, and all conjugates of `r` have `ℓ¹`-norm at
most `N ^ (f m n_m)`. The norm bound is only asked when `boundRequired` holds. -/
lemma isAdmissibleCombination_sum_ungluedVacuum {q : ℕ} {t : D.Translations}
    (ht : t ∈ D.admissibleTranslations q) (boundRequired : Prop) :
    IsAdmissibleCombination D.ungluedVacuum (D.admissibleTranslations (q * D.N)) q 1 boundRequired
      (D.N ^ (D.f * D.m * D.n D.m))
      (∑ y : D.GluingClasses, D.ungluedVacuum (t + gluingTuple y)) := by
  -- The coefficients are `1`, so the sum of norms is the number of classes.
  have h_card : (Fintype.card D.GluingClasses : ℝ) ≤ D.N ^ (D.f * D.m * D.n D.m) :=
    mod_cast D.card_gluingClasses_le.trans
      (Nat.pow_le_pow_right NeZero.one_le (Nat.div_le_self _ 2))
  have h_classes : IsAdmissibleCombination
      (fun y : D.GluingClasses ↦ D.ungluedVacuum (t + gluingTuple y))
      .univ q 1 boundRequired (D.N ^ (D.f * D.m * D.n D.m))
      (∑ y : D.GluingClasses, D.ungluedVacuum (t + gluingTuple y)) := by
    simpa using IsAdmissibleCombination.of_sum (c := 1) (d := 1)
      (v := fun y : D.GluingClasses ↦ D.ungluedVacuum (t + gluingTuple y)) (s := .univ)
      (by simp) fun _ _ ↦ by simpa using h_card
  exact h_classes.bind 1 1 (fun y _ ↦ .single (t + gluingTuple y)
    (add_mem_admissibleTranslations_mul_N ht (gluingTuple_mem_supportedTranslations y)))
    (by simp) (by simp)

variable {D}

/-- Suppose that the plain tensor `∑ x, Ψ x • ⊗ⱼ translateDatum x j`, with the factors grouped in
pairs `2 i, 2 i + 1` (the double lifts), is fixed by every tuple `b j ∈ D.levelX j` with `b m = 1`.
Then the same sum, with `m` single factors, is jointly invariant: for every tuple `b` with `b j = 1`
for all `j ≥ m` and every linear map from the `m`-fold tensor product to the functions on the Weyl
indices of `X_m`, the sum before and after the action of `b` has the same image. -/
lemma isJointlyInvariant_of_plainTensor {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (h_plain : (plainTensor Ψ).IsInvariant ϑ) :
    IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) D.translateDatum := by
  -- `T` regroups the `ϱ + 1` pairs into `m = 2 (ϱ + 1)` single factors.
  let S (j : ℕ) : Type := (D.homX j).finitePart
  let T : D.ChainTensor →ₗ[ℂ] TensorChain S (2 * (D.ϱ + 1)) :=
    TensorChain.lift (liftInPairs (M := fun j ↦ TensorChain S j) fun j ↦
      TensorProduct.mk ℂ (S j) (TensorChain S j)) (1 : ℂ) (D.ϱ + 1)
  have hT (f : ∀ j : ℕ, S j) :
      T (pure (fun i : ℕ ↦ f (2 * i) ⊗ₜ f (2 * i + 1)) (D.ϱ + 1)) = pure f (2 * (D.ϱ + 1)) :=
    (lift_pure ..).trans (compUpTo_liftInPairs_tmul ..)
  rw [show D.m = 2 * (D.ϱ + 1) from D.m_eq_two_mul_varrho_add_two]
  intro b hb β
  have h_inv : β (T (TensorChain.map (twoKernelAction (D.liftKernel ϑ) fun j ↦ b j) (D.ϱ + 1)
      (plainTensor Ψ))) = β (T (plainTensor Ψ)) := by
    rw [h_plain b (hb _ le_rfl)]
  simpa [plainTensor, twoKernelAction, ← hT, Finsupp.sum] using h_inv

/-- A place `w` above the level `N` divides neither the principal level `D.M` nor `ϑ.normQ`, the
product of the norms of the places in the finite set `ϑ.Q` of the tame character `ϑ`. -/
lemma TameChar.M_mul_normQ_notMem_of_N_mem (ϑ : D.TameChar) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) : ↑(D.M * ϑ.normQ) ∉ w.asIdeal := by
  have h_gProd : ↑D.M ∉ w.asIdeal := by
    simpa [← piM_mul_star, IsChosen, w.isPrime.mul_mem_iff_mem_or_mem]
      using D.not_isChosen_of_N_mem hw
  simpa [w.isPrime.mul_mem_iff_mem_or_mem, h_gProd] using ϑ.normQ_notMem_of_N_mem hw

open scoped Classical in
/-- **Expanding the gluing.** Fix admissible data `D`: a CM field `E` with `f` infinite places, a
chain of `m` theta lifts `X_0 → ⋯ → X_m` with `X_j` of rank `n_j`, and a prime level `N = π π̄`. A
twist `ϑ` is a character of `U(1)(𝔸)` of weight `0` with tame part non-trivial exactly at a finite
set of places of norm prime to `N`. A tuple of translations (`D.Translations`) is a finite adelic
matrix for each lift. A chain datum `Ψ` for `ϑ` is a finitely supported coefficient function on such
tuples, with bounded support and size, whose glued tensor `gluedTensor Ψ` (its tensor, glued in each
double lift) is invariant.

Then `gluedTensor Ψ` is the double sum, over `x` and over the classes `y` in `D.GluingClasses` (a
residue modulo `N` for each double lift, middle basis index and place above `π`), of `Ψ x` times
`D.ungluedVacuum (x + gluingTuple y)`, the tensor product over the lifts of the integral vacuum (a
fixed scalar multiple of the vacuum vector of `Hom(X_j, X_{j+1})`) translated by
`x + gluingTuple y`. There are at most `N ^ (f m n_m / 2)` classes `y`, and the tuples
`gluingTuple y` vanish at the places not above `N`. -/
lemma IsChainDatum.gluedTensor_eq_sum_translates {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (hΨ : IsChainDatum ϑ Ψ) :
    (gluedTensor Ψ = Ψ.sum fun (x : D.Translations) (c : ℂ) ↦
      c • ∑ y : D.GluingClasses, D.ungluedVacuum (x + gluingTuple y)) ∧
    Fintype.card D.GluingClasses ≤ D.N ^ (D.f * D.m * D.n D.m / 2) ∧
    ∀ y : D.GluingClasses, gluingTuple y ∈ D.supportedTranslations D.N := by
  refine ⟨Finsupp.sum_congr fun x hx ↦ ?_, D.card_gluingClasses_le,
    gluingTuple_mem_supportedTranslations⟩
  -- `x` vanishes at the places prime to `D.M * ϑ.normQ`, hence above `N`.
  have hx_zero : x ∈ D.supportedTranslations (D.M * ϑ.normQ) :=
    Set.inter_subset_right (hΨ.support_subset x hx)
  rw [D.gluedVacuum_eq_sum_translates fun j k w hw ↦
    hx_zero j k w (ϑ.M_mul_normQ_notMem_of_N_mem hw)]

/-- Every chain datum `Ψ` has a weak chain datum `Ψ'`, obtained by expanding the gluing, such that
on every source form `φ` (a form on `X_0` of level `D.levelX 0`) the two composite lifts agree:
`compositeLift ϑ Ψ φ`, which lifts `φ` through the double lifts with the glued tensor of `Ψ` as data
and restricts the result from `X_m` to its subspace `Y_m`, equals `restrictedChain ϑ Ψ' φ`, the
combination `Ψ'` of chains of `m` single lifts, restricted in the same way. -/
lemma IsChainDatum.exists_isWeakChainDatum_compositeLift_eq {ϑ : D.Twist}
    {Ψ : D.Translations →₀ ℂ} (hΨ : IsChainDatum ϑ Ψ) :
    ∃ Ψ' : D.Translations →₀ ℂ, IsWeakChainDatum ϑ Ψ' ∧
      ∀ φ : D.SourceForm, compositeLift ϑ Ψ φ = restrictedChain ϑ Ψ' φ := by
  classical
  -- The glued tensor is a combination, with coefficients `Ψ`, of the sums over the classes `y`.
  have h_outer : IsAdmissibleCombination
      (fun x : D.Translations ↦ ∑ y : D.GluingClasses, D.ungluedVacuum (x + gluingTuple y))
      (D.admissibleTranslations ϑ.normQ ∩ D.supportedTranslations (D.M * ϑ.normQ))
      ϑ.normQ 1 (ϑ.Q = ∅) (D.M ^ (3 * D.f * D.m * D.n D.m ^ 2)) (gluedTensor Ψ) :=
    ⟨Ψ, hΨ.toIsAdmissibleCoeffs, hΨ.gluedTensor_eq_sum_translates.left⟩
  have h_size : (D.M ^ (3 * D.f * D.m * D.n D.m ^ 2) * D.N ^ (D.f * D.m * D.n D.m) : ℝ) ≤
      Real.exp (D.x ^ 60) := Real.le_exp_of_log_le D.le_of_hasLogBound
  obtain ⟨Ψ', h_adm, h_sum⟩ : IsAdmissibleCombination D.ungluedVacuum
      (D.admissibleTranslations (ϑ.normQ * D.N)) ϑ.normQ 1 (ϑ.Q = ∅)
      (Real.exp (D.x ^ 60)) (gluedTensor Ψ) :=
    h_outer.bind 1 (D.N ^ (D.f * D.m * D.n D.m))
      (fun x hx ↦ isAdmissibleCombination_sum_ungluedVacuum (Set.inter_subset_left hx) (ϑ.Q = ∅))
      (by simp) fun _ ↦ by simpa using h_size
  have h_eq : gluedTensor Ψ = plainTensor Ψ' := by rw [h_sum, plainTensor_eq_sum_ungluedVacuum]
  have h_inv : (plainTensor Ψ').IsInvariant ϑ := by simpa [← h_eq] using hΨ.isInvariant
  refine ⟨Ψ', ⟨h_adm, isJointlyInvariant_of_plainTensor h_inv⟩, fun φ ↦ ?_⟩
  have h_chain : chainOfTensor ϑ φ (plainTensor Ψ') =
      chainCombination ϑ Ψ' D.translateDatum (2 * (D.ϱ + 1)) φ := by
    simp [plainTensor, chain, Finsupp.sum, compUpTo_liftInPairs_tmul]
  rw [compositeLift, h_eq, h_chain]
  exact restrictToYOfEq_apply _ fun j ↦ chainCombination ϑ Ψ' D.translateDatum j φ

/-- Let `ϑ` be a twist and `Ψ` a chain datum for `ϑ`: coefficients on tuples `x` of translation
matrices whose glued tensor is invariant. Then the plain tensor
`φ♭ = ∑ x, Ψ x • ⊗ⱼ translateDatum x j` of the translated integral vacua is invariant too: under the
Weil actions of the theta kernels `D.liftKernel ϑ`, every tuple `b j ∈ D.levelX j` with `b m = 1`
fixes it. -/
lemma IsChainDatum.isInvariant_plainTensor {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (hΨ : IsChainDatum ϑ Ψ) : (plainTensor Ψ).IsInvariant ϑ := by
  let pr : D.ChainTensor →ₗ[ℂ] D.ChainTensor := TensorChain.map
    (fun i ↦ map (vacuumProjFinPart (D.homX (2 * i)) D.piNPlaces)
      (vacuumProjFinPart (D.homX (2 * i + 1)) D.piNPlaces)) (D.ϱ + 1)
  have h_pr : pr (gluedTensor Ψ) = plainTensor Ψ := by
    simp +contextual [pr, gluedTensor, plainTensor, gluedVacuum, Finsupp.sum,
      hΨ.mem_admissibleTranslations, D.vacuumProjFinPart_gluedDoubleLiftDatum ϑ]
  -- The levels are integral, so they commute with the projection.
  have h_comm (j : ℕ) (a : D.levelX j) (b : D.levelX (j + 1)) :
      (D.liftKernel ϑ j).ω (a, b) ∘ₗ vacuumProjFinPart (D.homX j) D.piNPlaces =
        vacuumProjFinPart (D.homX j) D.piNPlaces ∘ₗ (D.liftKernel ϑ j).ω (a, b) := by
    ext v : 2
    simp [liftKernel_ω, pairWeil_apply, omega_projOn,
      mem_stdLevel_iff.1 (D.isLevel_levelX.le a.property),
      mem_stdLevel_iff.1 (D.isLevel_levelX.le b.property)]
  intro b hb
  calc TensorChain.map (twoKernelAction (D.liftKernel ϑ) fun j ↦ b j) (D.ϱ + 1) (plainTensor Ψ)
    _ = pr (TensorChain.map (twoKernelAction (D.liftKernel ϑ) fun j ↦ b j) (D.ϱ + 1)
          (gluedTensor Ψ)) := by
      simp only [← h_pr, pr, gluedTensor, gluedVacuum, Finsupp.sum, map_sum, map_smul,
        TensorChain.map_pure, twoKernelAction, TensorProduct.map_map, h_comm]
    _ = plainTensor Ψ := by rw [hΨ.isInvariant b hb, h_pr]

/-- Here `D` is admissible data with scale `x = D.x` and prime level `N`. `ϑ` is a twist: a
weight-`0` character whose tame part is non-trivial exactly at the places of the finite set `ϑ.Q`.
Also `q = ϑ.normQ`, the product of their norms. A chain datum `Ψ` for `ϑ` is a weak chain datum.
That is: the tuples of translations in its support are admissible for `q N`, its values are integral
away from `q`, their conjugates have `ℓ¹`-norm at most `exp (x ^ 60)` if `ϑ.Q` is empty, and its
plain tensor `∑ x, Ψ x • ⊗ⱼ translateDatum x j`, with no gluing, is invariant under all the levels
`D.levelX j` at once. -/
lemma IsChainDatum.isWeakChainDatum {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ}
    (hΨ : IsChainDatum ϑ Ψ) :
    IsWeakChainDatum ϑ Ψ where
  support_subset x hx j k w hw :=
    -- A place prime to `q N` is prime to `q`.
    hΨ.mem_admissibleTranslations hx j k w fun h_mem ↦
      hw (by simpa using w.asIdeal.mul_mem_right _ h_mem)
  integral := hΨ.integral
  sum_norm_le hQ σ := by
    have h_log : Real.log (D.M ^ (3 * D.f * D.m * D.n D.m ^ 2)) ≤ D.x ^ 60 := by
      simpa using D.le_of_hasLogBound
    exact (hΨ.sum_norm_le hQ σ).trans (Real.le_exp_of_log_le h_log)
  isJointlyInvariant := isJointlyInvariant_of_plainTensor hΨ.isInvariant_plainTensor

end New.Data

end GrhPort8

-- New.UpperBound.Size.ArchimedeanSize
section GrhPort9

/-!
# Archimedean size of the composite lift, and passage to target forms by the good projection

The composite lift of a chain datum is `New.Data.restrictedChain` of the expansion of its glued
tensor, so its size (`New.Data.weylNormSq_compositeLift_le`) follows from the bound for
`New.Data.restrictedChain`. This map sends source forms (algebraic forms on `X_0`) to forms on
`Y_m`. Separately, a form `z` of principal level on `Y₀` (the side of the target forms) is replaced
by its good part `|𝖦| e₀ s z`. For the lift to `Y_m` (`lowerChainAtLevel`), this replacement keeps
integrality of any scalar multiple `c •` of it, and it enlarges the bound `exp B` on its values to a
bound `exp (x ^ 99 + B)` on the class sum.

## Main definitions and results

* `New.Data.rowSizeSum`, `New.Data.chainSize`: the size of the rows of one lift diagram, and the
  main term of the size of the chain.
* `New.Data.weylNormSq_restrictedChain_le`, `New.Data.weylNormSq_compositeLift_le`: the size bounds
  for the restricted chain and for the composite lift.
* `New.Data.lowerChain_goodProjTranslate_apply`: the lift of `|𝖦| e₀ s z` is a combination of right
  translates of the lift of `z`, with the coefficients of `|𝖦| e₀`.

Notions from other files:
* `New.Data.jetSize`: The size `s_∞(j) = log j! + j log (M / Ω)` of a derivative of order `j`.
* `New.Data.restrictedChain`: For coefficients `Ψ` on translations of the integral vacuum, the
  combination of the chains of `m` lifts of these translates, restricted to `Y_m`. `Ψ` is a weak
  chain datum (`New.Data.IsWeakChainDatum`) if the combined tensor is invariant and the coefficients
  are admissible.
* `New.Data.gain`: The divisibility at a prime `p` that is asked of the chain.
* `New.LevelPlaces.LevelForm.integralForms`: The forms φ whose value φ(g) has gauge `New.weylGauge`
  at most 1 for every g.
* `New.LevelPlaces.LevelForm.normSqAt`: The class sum of the squared Gram norms `New.weylNormSq` of
  the vectors σ(φ(g)).

## Relation to the literature

The untwisted chain of lifts enlarges squared norms of all conjugates by at most an explicit factor,
which gives the size side of the product formula. Related work on algebraic modular forms as values
on lattice classes: Gross, Algebraic modular forms, 1999; Greenberg–Voight, Lattice methods for
algebraic modular forms on classical groups, 2014.
-/

/-!
## Archimedean size bound for the composite of theta lifts on source forms

The map `New.Data.restrictedChain` is a combination, with coefficients `Ψ`, of chains of `m` theta
lifts `X_0 → X_1 → … → X_m`, followed by the restriction `New.Data.restrictToY` to `Y_m`. The proof
of `New.Data.weylNormSq_restrictedChain_le` multiplies four bounds: those for the single lifts
(`New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`), the class numbers, the size
of the coefficients and the bound for the restriction.
-/

section SizeBound

open Finset Real

namespace New.Data

open Parameters Stirling

/-! ### The level compensates the excess -/

/-- The excess of one lift: `s_∞(a) - s_main ≤ a log (κ̄ M rd_E / 2π) + 1 + (log a) / 2`. Here
`a = D.a` is the product `x b` of the integer scales `x` and `b` of the data `D`, `M = D.M` is the
product of the two primes of the principal level, `rd_E` is the root discriminant of the CM field
`E = D.E`, and `log κ̄` is the mean of `log κ(τ)`, with `κ = D.weight`, over the set `D.Φ` of the
`f = D.f` infinite places of `E`. Further `s_∞(a) = D.jetSize a = log a! + a log (M / Ω)`, with the
period `Ω = P.bigOmega D.towerExp`, and `s_main = D.mainPrimeSum = a (log (a / κ̄) + c₁)`, with `c₁`
the real part of `logDerivMean P.d 1 1`. -/
lemma jetSize_sub_mainPrimeSum_le {P : Parameters} (D : Data P) :
    D.jetSize D.a - D.mainPrimeSum ≤
      D.a * ((∑ τ : D.Φ, log (D.weight τ)) / D.f + log (D.M * D.rootDisc / (2 * Real.pi))) +
        (1 + log D.a / 2) := by
  have stirling : log D.a.factorial ≤ D.a * log D.a - D.a + (1 + log D.a / 2) := by
    have ha : 1 ≤ D.a := D.nat_le_of_hasLogBound
    have h_seq : log D.a.factorial ≤
        1 - log 2 / 2 + D.a * (log D.a - 1) + 2⁻¹ * (log 2 + log D.a) := by
      -- The logarithm of the Stirling sequence is antitone, so it is at most its value at `1`.
      simpa [log_stirlingSeq_formula, log_div, log_mul, log_sqrt, (HasLogBound.pos D).ne', ha]
        using log_stirlingSeq'_antitone D.a.pred.zero_le
    linarith
  -- We have `log Ω = -1 - c₁ + log (2π / rd_E)`, with `c₁` the real part of `logDerivMean P.d 1 1`.
  have period : log (D.M / P.bigOmega D.towerExp) =
      1 + (logDerivMean P.d 1 1).re + log (D.M * D.rootDisc / (2 * Real.pi)) := by
    rw [re_logDerivMean_one, bigOmega]
    -- Expand both logarithms; the terms in `c₁`, `M`, `π` and `rd_E` agree.
    simp [log_div, log_mul, (HasLogBound.pos D).ne']
    ring
  -- The constant `c₁` cancels.
  rw [jetSize, mainPrimeSum, period]
  linarith

/-- The level compensates the excess of the `m` lifts:
`m (s_∞(a) - s_main) - a log N ≤ 32 a log b`. Here `m = D.m` is the number of theta lifts in the
chain, `a = D.a` is the product `x b` of the integer scales `x` and `b` of the data `D`,
`log b = D.logB`, and the level `N = D.N` is a prime. Further
`s_∞(a) = D.jetSize a = log a! + a log (M / Ω)`, with `M = D.M` the product of the two primes of the
principal level and `Ω` the period `New.Parameters.bigOmega` of the field `D.E`, and
`s_main = D.mainPrimeSum` is the expected mean of the prime sums `D.primeSum a τ` over the infinite
places `τ ∈ D.aPlaces`. -/
lemma mul_jetSize_sub_mainPrimeSum_sub_le {P : Parameters} (D : Data P) :
    D.m * (D.jetSize D.a - D.mainPrimeSum) - D.a * log D.N ≤ 32 * (D.a * D.logB) := by
  set w : ℝ := (∑ τ : D.Φ, log (D.weight τ)) / D.f
  set G : ℝ := log (D.M * D.rootDisc / (2 * Real.pi))
  -- The lower end of the window for `log N`.
  have level : D.m * (w + G) - (G + 15 / 2 * D.logB) ≤ log D.N := by
    grw [← D.log_N_mem_Icc_logLevelTarget.1, logLevelTarget]
    linarith
  have h_stirling : D.m * (1 + log D.a / 2) ≤ D.a * D.logB := D.le_of_hasLogBound
  have h_size : G ≤ 23 * D.logB := le_of_abs_le D.abs_log_M_mul_rootDisc_le
  have h_log : 0 ≤ D.logB := (HasLogBound.pos D).le
  calc D.m * (D.jetSize D.a - D.mainPrimeSum) - D.a * log D.N
      ≤ D.m * (D.a * (w + G) + (1 + log D.a / 2)) -
          D.a * (D.m * (w + G) - (G + 15 / 2 * D.logB)) := by
        grw [D.jetSize_sub_mainPrimeSum_le, ← level]
    -- The terms `m a (w + G)` cancel.
    _ = D.m * (1 + log D.a / 2) + D.a * (G + 15 / 2 * D.logB) := by ring
    _ ≤ D.a * D.logB + D.a * (23 * D.logB + 8 * D.logB) := by
        grw [h_stirling, h_size, show (15 / 2 : ℝ) ≤ 8 by norm_num]
    _ = 32 * (D.a * D.logB) := by ring

/-- The level compensates the excess at all `a`-places together:
`#Φ_a (m (s_∞(a) - s_main) - a log N) ≤ 32 f a log b`. Here `Φ_a = D.aPlaces` is a set of infinite
places of `D.E`, `f = D.f` is the number of all infinite places, `s_∞ = D.jetSize` and
`s_main = D.mainPrimeSum`. -/
lemma card_aPlaces_mul_excess_le {P : Parameters} (D : Data P) :
    #D.aPlaces * (D.m * (D.jetSize D.a - D.mainPrimeSum) - D.a * log D.N) ≤
      32 * (D.f * D.a * D.logB) := by
  have h_log : 0 ≤ D.logB := (HasLogBound.pos D).le
  grw [mul_jetSize_sub_mainPrimeSum_sub_le, show #D.aPlaces ≤ D.f from card_le_univ _]
  linarith

/-! ### The exponent in the size bound -/

/-- The gains add up to the prime sums: over the primes `p < x₁` that do not split in
`K = ℚ(√-d)`, with `d = P.d` and the cut-off `x₁ = D.x₁`,
`2 ∑ gain_p log p = m ∑_{τ ∈ Φ_a} s_fin(a, τ) + m k ∑_τ s_fin(κ(τ), τ)`. Here `gain_p = D.gain p` is
the divisibility at `p` asked of the chain of `m = D.m` theta lifts, `k = D.k` is the rank of the
source of the chain, `κ(τ) = D.weight τ` is the weight at the infinite place `τ` of `D.E`, and
`Φ_a = D.aPlaces` is the set of places `≡ 1` modulo `P.q₀`. The prime sum `D.primeSum y τ` is
`s_fin(y, τ) = ∑_{1 ≤ ν ≤ a} Λ(ν) (1 - χ_K(ν)) (y / ν - κ(-ν τ))₊`, with `a = D.a`. -/
lemma two_mul_sum_gain_mul_log {P : Parameters} (D : Data P) :
    2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p =
      D.m * ∑ τ ∈ D.aPlaces, D.primeSum D.a τ +
        D.m * D.k * ∑ τ : D.Φ, D.primeSum (D.weight τ) τ := by
  -- The gain is zero at split primes, so the sum may run over all primes below `x₁`.
  have h_primes : ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p =
      ∑ p ∈ range ⌈D.x₁⌉₊ with p.Prime, D.gain p * log p := by
    rw [smallNonsplitPrimes, ← filter_filter]
    exact sum_filter_of_ne fun p _ h_ne h_split ↦ h_ne (by simp [D.gain_eq_zero (Or.inl h_split)])
  -- Each prime sum is the sum of its local terms over the same primes.
  have h_aPlaces : ∑ τ ∈ D.aPlaces, D.primeSum D.a τ =
      ∑ p ∈ range ⌈D.x₁⌉₊ with p.Prime, ∑ τ ∈ D.aPlaces, 2 * D.localPrimeSum p D.a τ * log p :=
    (sum_congr rfl fun τ _ ↦ D.primeSum_eq_sum_localPrimeSum le_rfl τ le_rfl).trans sum_comm
  have h_allPlaces : ∑ τ : D.Φ, D.primeSum (D.weight τ) τ =
      ∑ p ∈ range ⌈D.x₁⌉₊ with p.Prime,
        ∑ τ : D.Φ, 2 * D.localPrimeSum p (D.weight τ) τ * log p :=
    (sum_congr rfl fun τ _ ↦
      D.primeSum_eq_sum_localPrimeSum le_rfl τ D.le_of_hasLogBound).trans sum_comm
  rw [h_primes, h_aPlaces, h_allPlaces, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [gain, localPrimeSumTotal, ← sum_mul, ← mul_sum]
  ring

/-- The prime sums cancel in the exponent of the size bound:
`h_main - m rem + 2 ∑ gain_p log p = m #Φ_a s_main + m k ∑_τ s_∞(κ(τ))`. Write `s_∞ = D.jetSize` for
the size `log j! + j log (M / Ω)` of a derivative of order `j`, `s_fin = D.primeSum` for the prime
sums, `s_main = D.mainPrimeSum` for the expected mean of `s_fin(a, τ)` over `τ ∈ Φ_a = D.aPlaces`,
and `κ(τ) = D.weight τ` for the weight at an infinite place `τ`. Then the main amount is
`h_main = m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, with `m` the number of lifts and `k` the rank of
the source, the total remainder is `rem = ∑_{τ ∈ Φ_a} (s_fin(a, τ) - s_main)`, and
`gain_p = D.gain p` is the divisibility asked at a prime `p < x₁` that does not split in
`ℚ(√-d)`. -/
lemma mainAmount_sub_add_two_mul_sum_gain {P : Parameters} (D : Data P) :
    D.mainAmount - D.m * D.totalRemainder + 2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p =
      D.m * #D.aPlaces * D.mainPrimeSum + D.m * D.k * ∑ τ : D.Φ, D.jetSize (D.weight τ) := by
  simp only [two_mul_sum_gain_mul_log, mainAmount, directionAmount, totalRemainder, sum_sub_distrib,
    sum_const, nsmul_eq_mul]
  ring

/-! ### One kernel -/

/-- For row `i` of the Young diagram of the weight of a lift at the infinite place `τ`, the main
length plus the slack is at most `2 a`, where `a = D.a` is the product `x b` of two scales. The main
length is `a` or `0` for `i = 0`, the weight `D.weight τ` for `0 < i < D.k`, and `0` otherwise; the
slack is the number of boxes by which the row may exceed its main length. -/
lemma rowMainLength_add_rowSlack_le {P : Parameters} (D : Data P) (τ : D.Φ) (i : ℕ) :
    D.rowMainLength τ i + D.rowSlack i ≤ 2 * D.a := by
  have h_slack : D.natB + D.offWeight + D.halfGap ^ 2 ≤ D.a := D.nat_le_of_hasLogBound
  have h_weight : D.weight τ ≤ D.natB + D.offWeight := D.weight_le_natB_add_offWeight τ
  -- Both the main length and the slack are at most `a`.
  have h_main_le : D.rowMainLength τ i ≤ D.a := by
    rw [rowMainLength, columnCount_one, firstRowExcess]
    split_ifs <;> omega
  have h_slack_le : D.rowSlack i ≤ D.a := by
    rw [rowSlack]
    split_ifs <;> omega
  omega

/-- The sum of `s_∞ = D.jetSize` over the lengths of the first `n_j = D.n j` rows, at all infinite
places `τ`, of the Young diagrams of the weight of the lift from `X_j` to `X_{j+1}`. The diagram at
`τ` has `D.columnCount τ h` columns of height `h`. -/
noncomputable def rowSizeSum {P : Parameters} (D : Data P) (j : ℕ) : ℝ :=
  ∑ τ : D.Φ, ∑ i ∈ range (D.n j),
    D.jetSize (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i))

/-- The main term `m (#Φ_a s_∞(a) + k ∑ τ, s_∞(κ(τ)))` of the size of the chain of `m` lifts, where
`s_∞ = D.jetSize`, `κ = D.weight`, `k` is the rank of the source and `Φ_a = D.aPlaces` is the set of
`a`-places, the places at which the diagrams have `a` columns of height `1`. -/
noncomputable def chainSize {P : Parameters} (D : Data P) : ℝ :=
  D.m * (#D.aPlaces * D.jetSize D.a + D.k * ∑ τ : D.Φ, D.jetSize (D.weight τ))

/-- **One kernel.** Let `j < m`, let `X_j` be the definite hermitian space over `E = D.E` with basis
`D.X j`, and let `Gf` denote the finite adelic points of its unitary group. The theta kernel
`D.liftKernel TameChar.one j` of the lift from `X_j` to `X_{j+1}`, for the trivial twisting
character, acts through the Weil representation `ω` on Schwartz functions. Apply `ω (g, g')` to the
translate `D.translateDatum t j` by `t` of the normalised vacuum function; `jetMap` turns the result
into a linear map between the Weyl modules with column numbers `D.columnCount`, whose coordinates
are indexed by `WeylIndex`. For `σ ∈ Aut ℂ`, this map multiplies the norm √`weylNormSq` of
`σ`-conjugates by at most `exp (x ^ 50 + rowSizeSum j / 2)`. Here `x = D.x` is the scale and
`rowSizeSum j` is the sum of `D.jetSize` over the row lengths of the weight. -/
lemma sqrt_weylNormSq_jetMap_le {P : Parameters} (D : Data P) (σ : ℂ ≃+* ℂ) (t : D.Translations)
    {j : ℕ} (hj : j < D.m) (g : Gf D.E (D.X j)) (g' : Gf D.E (D.X (j + 1)))
    (ξ : WeylIndex (D.X j) D.columnCount → ℂ) :
    √(weylNormSq (σ ∘ (D.liftKernel TameChar.one j).jetMap
        ((D.liftKernel TameChar.one j).ω (g, g') (D.translateDatum t j)) ξ)) ≤
      exp (D.x ^ 50 + D.rowSizeSum j / 2) * √(weylNormSq (σ ∘ ξ)) := by
  -- Apply the bound for the jets of one translate of the vacuum with growth rate `a + 1`. Its
  -- terms other than `rowSizeSum j` add up to at most `x ^ 50`, as each row has length `≤ 2 a`.
  let const : ℝ := P.constantBound * (P.q₀ * towerDeg D.towerExp * (D.n (j + 1) * D.n j) + 1) ^ 2
  let count : ℝ :=
    Fintype.card (P.Φ D.towerExp) * (D.n (j + 1) * D.n j) * log (2 * ((D.a : ℝ) + 1) + 2)
  let lengths : ℝ := ∑ τ : D.Φ, ∑ i ∈ range (D.n j),
    (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) : ℝ) / (D.a + 1)
  have h_other : const + count + lengths / 2 ≤ D.x ^ 50 := by
    -- The instance bounds the index `j` for `le_of_hasLogBound`.
    have h_upper : D.HasLogUpper (j : ℕ) (D.logX / 2 + 2) := D.hasLogUpper_of_le hj.le
    simp only [const, count, lengths]
    grw [D.diagramWeight_le_rowMainLength_add_rowSlack hj, D.rowMainLength_add_rowSlack_le]
    simp only [n, sum_const, card_univ, card_range, nsmul_eq_mul]
    push_cast
    exact D.le_of_hasLogBound
  have h_kernel : √(weylNormSq (σ ∘ (D.liftKernel TameChar.one j).jetMap
      ((D.liftKernel TameChar.one j).ω (g, g') (D.translateDatum t j)) ξ)) ≤
      exp (const + (count + (lengths + D.rowSizeSum j) / 2)) * √(weylNormSq (σ ∘ ξ)) := by
    refine (P.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
      (P.isVacuumCombination_finHeisenbergOp (D.homX j) (t j)) g g' D.a.succPNat
      (D.isLiftWeight_columnCount j) ξ).trans_eq ?_
    -- The conjugate of `piMBar` that scales the jets has squared norm `M`, and `#X_j = n_j`.
    rw [norm_map_star_piMBar_sq, Parameters.jetSizeBound, schurGrowthExponent,
      Fintype.card_prod (P.Φ D.towerExp), Fintype.card_prod, card_X, card_X]
    simp [const, count, lengths, rowSizeSum, jetSize, add_assoc, sum_add_distrib]
  grw [h_kernel, show const + (count + (lengths + D.rowSizeSum j) / 2) ≤
    D.x ^ 50 + D.rowSizeSum j / 2 by linarith]

/-! ### The rows -/

lemma jetSize_zero {P : Parameters} (D : Data P) : D.jetSize 0 = 0 := by simp [jetSize]

/-- Sum, over the `n_j = D.n j` rows of the Young diagram of lift `j` at the infinite place `τ`, the
size `s_∞ = D.jetSize` of the main length of the row plus `25 log b` times its slack. The main
lengths are `D.columnCount τ 1` for the first row, the weight `κ(τ) = D.weight τ` for the next
`k - 1` rows, with `k = D.k` the rank of the source, and `0` otherwise. The slacks add up to
`b + offWeight + n_j halfGap ^ 2`, where `b = D.natB` and `offWeight` are the two values of `κ` and
`halfGap = D.r ^ 8`. -/
lemma sum_range_jetSize_add_eq {P : Parameters} (D : Data P) (τ : D.Φ) (j : ℕ) :
    ∑ i ∈ range (D.n j), (D.jetSize (D.rowMainLength τ i) + 25 * D.logB * D.rowSlack i) =
      D.jetSize (D.columnCount τ 1) + (D.k - 1) * D.jetSize (D.weight τ) +
        25 * D.logB * (D.natB + D.offWeight + D.n j * D.halfGap ^ 2) := by
  have h_main : ∑ i ∈ range (D.n j), D.jetSize (D.rowMainLength τ i) =
      D.jetSize (D.columnCount τ 1) + (D.k - 1) * D.jetSize (D.weight τ) := by
    -- Split off the row `0`, then the rows `0 < i < k`; the other rows have `s_∞(0) = 0`.
    simp [rowMainLength, apply_ite D.jetSize, D.jetSize_zero, sum_ite, filter_eq', filter_ne',
      ← Nat.Ico_zero_eq_range, n]
  have h_slack :
      ∑ i ∈ range (D.n j), D.rowSlack i = D.natB + D.offWeight + D.n j * D.halfGap ^ 2 := by
    simp [rowSlack, sum_add_distrib, n]
  rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, h_main, h_slack]
  norm_cast

/-- The chain has `m = D.m` lifts, and `rowSizeSum j` adds the sizes `s_∞ = D.jetSize` of the row
lengths of the Young diagrams of the weight of lift `j`. The sum over `j < m` is at most
`chainSize = m (#Φ_a s_∞(a) + k ∑ τ, s_∞(κ(τ)))` plus half of `errorUnit = f a log³ b`. Here
`Φ_a = D.aPlaces`, `k = D.k` is the rank of the source, `κ(τ) = D.weight τ` is the weight at the
infinite place `τ`, `f` is the number of infinite places, and `a = x b` for the scales `x`, `b`. -/
lemma sum_rowSizeSum_le {P : Parameters} (D : Data P) :
    ∑ j ∈ range D.m, D.rowSizeSum j ≤ D.chainSize + D.errorUnit / 2 := by
  -- Compare each row with its main length; each box of the slack costs at most `25 log b`.
  have h_log : 0 < D.logB := HasLogBound.pos D
  have h_box : log ((2 * D.a : ℕ) + 1) + log (D.M / P.bigOmega D.towerExp) ≤ 25 * D.logB := by
    grw [show ((2 * D.a : ℕ) + 1 : ℝ) ≤ D.b ^ 2 from D.le_of_hasLogBound,
      D.log_M_div_bigOmega_mem_Icc.2, log_pow, log_exp]
    exact le_of_eq (by ring)
  have h_row (j : ℕ) (hj : j < D.m) (τ : D.Φ) (i : ℕ) :
      D.jetSize (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i)) ≤
        D.jetSize (D.rowMainLength τ i) + 25 * D.logB * D.rowSlack i := by
    grw [D.jetSize_le_add (D.diagramWeight_le_rowMainLength_add_rowSlack hj τ i),
      D.rowMainLength_add_rowSlack_le τ i, h_box]
  have h_first : ∑ τ : D.Φ, D.jetSize (D.columnCount τ 1) = #D.aPlaces * D.jetSize D.a := by
    simp [columnCount, apply_ite D.jetSize, D.jetSize_zero, Finset.univ_inter]
  let main : ℝ :=
    ∑ τ : D.Φ, D.jetSize (D.columnCount τ 1) + (D.k - 1) * ∑ τ : D.Φ, D.jetSize (D.weight τ)
  let slack : ℝ := D.f * (25 * D.logB * (D.natB + D.offWeight + D.n D.m * D.halfGap ^ 2))
  have h_lift (j : ℕ) (hj : j ∈ range D.m) : D.rowSizeSum j ≤ main + slack := by
    calc D.rowSizeSum j
      _ ≤ ∑ τ : D.Φ, ∑ i ∈ range (D.n j),
          (D.jetSize (D.rowMainLength τ i) + 25 * D.logB * D.rowSlack i) := by
        grw [rowSizeSum, h_row j (mem_range.mp hj)]
      _ ≤ main + slack := by
        simp only [D.sum_range_jetSize_add_eq]
        grw [D.n_mono (mem_range.mp hj).le]
        simp [main, slack, sum_add_distrib, mul_sum]
  -- A lift has `k - 1` further rows with main length `κ(τ)`; as `s_∞ ≥ 0`, we may count `k`.
  have h_nonneg : 0 ≤ ∑ τ : D.Φ, D.jetSize (D.weight τ) := by
    refine sum_nonneg fun τ _ ↦ ?_
    calc (0 : ℝ) ≤ 20 * D.weight τ * D.logB := by positivity
      _ ≤ D.jetSize (D.weight τ) := (D.jetSize_mem_Icc D.nat_le_of_hasLogBound).1
  -- The error is `O(b log b)` for each of the `m f` pairs `(j, τ)`, and `m b ≤ a`.
  have h_error : D.m * slack ≤ D.errorUnit / 2 := D.le_of_hasLogBound
  calc ∑ j ∈ range D.m, D.rowSizeSum j
      ≤ D.m * (main + slack) := by grw [sum_le_sum h_lift, sum_const, card_range, nsmul_eq_mul]
    _ ≤ D.chainSize + D.errorUnit / 2 := by
        grw [mul_add, h_error]
        simp only [main]
        grw [h_first, sub_le_self (D.k : ℝ) zero_le_one, chainSize]

/-- The main term `chainSize = m (#Φ_a s_∞(a) + k ∑ τ, s_∞(κ(τ)))` of the size of the chain of `m`
lifts, less the saving `#Φ_a a log N` from the restriction, is at most
`h_main - m rem + 2 ∑ gain_p log p + 32 f a log b`. Here `s_∞ = D.jetSize`, `κ = D.weight`,
`Φ_a = D.aPlaces` is a subset of the `f` infinite places, the level `N` is a prime, and `a = x b`
for the scales `x`, `b`. With `s_fin = D.primeSum`, the main amount is
`h_main = m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))` and the total remainder is
`rem = ∑_{τ ∈ Φ_a} (s_fin(a, τ) - D.mainPrimeSum)`. -/
lemma chainSize_sub_le {P : Parameters} (D : Data P) :
    D.chainSize - #D.aPlaces * D.a * log D.N ≤
      D.mainAmount - D.m * D.totalRemainder + 2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p +
        32 * (D.f * D.a * D.logB) := by
  rw [mainAmount_sub_add_two_mul_sum_gain, chainSize]
  linarith [D.card_aPlaces_mul_excess_le]

/-! ### The terms and the restriction -/

/-- Let `X_j`, `Y_m` be the hermitian spaces over the CM field `E = D.E` of the chain of `m = D.m`
theta lifts; `Gf` denotes finite adelic points of their unitary groups and `D.FormX j` the forms on
`X_j`. Let `Ψ` be a weak chain datum for the trivial twist: coefficients of translates of the vacuum
function whose sum is invariant, with `∑ t, |σ (Ψ t)| ≤ exp (D.x ^ 60)` among the conditions.
`restrictedChain TameChar.one Ψ φ` lifts the form `φ` from `X_0` to `X_m` with these translates,
combines the results by `Ψ` and restricts to `Y_m`. If the values of `σ φ` have squared norm at most
`exp B`, then those of the `σ`-conjugate of the lift have squared norm at most `exp (B + β)`, where
`β = h_main - m rem + 2 ∑ gain_p log p + f a log³ b`. Here `h_main = D.mainAmount` is a difference
of archimedean sizes and prime sums, and `rem = D.totalRemainder` one of prime sums and their
expected mean `D.mainPrimeSum`, `gain_p` is the divisibility asked at a prime `p < D.x₁` that does
not split in `ℚ(√-d)`, `f` is the number of infinite places of `E`, and `a = x b` for the scales
`x`, `b`. -/
lemma weylNormSq_restrictedChain_le {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    (hΨ : D.IsWeakChainDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (y : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (restrictedChain TameChar.one Ψ φ).val y) ≤
      exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit)) := by
  -- A value of the chain is a sum, over tuples of classes and over `t`, of `Ψ t` times products
  -- of `m` kernels. Bound each product by `R`, count the terms, and restrict to `Y_m`.
  let size (j : ℕ) (ξ : WeylIndex (D.X j) D.columnCount → ℂ) : ℝ := √(weylNormSq (σ ∘ ξ))
  let R : ℝ := (∏ j ∈ range D.m, exp (D.x ^ 50 + D.rowSizeSum j / 2)) * √(exp B)
  let ψ : D.FormX D.m := chainCombination (1 : D.Twist).toTameChar Ψ D.translateDatum D.m φ
  let g : ∀ j : ℕ, Gf D.E (D.X j) := Pi.mulSingle D.m (D.borderU y)
  have hg : g D.m = D.borderU y := Pi.mulSingle_eq_same ..
  have h_term (t : D.Translations) (p : ∀ j : ℕ, Gf D.E (D.X j)) :
      size D.m (kernelProduct (D.liftKernel (1 : D.Twist).toTameChar) (D.translateDatum t)
        φ.val p D.m) ≤ R :=
    apply_kernelProduct_le_prod_mul _ (fun j _ ↦ size j) (fun _ ↦ exp_nonneg _)
      (fun _ ↦ D.sqrt_weylNormSq_jetMap_le σ t) (fun g ↦ sqrt_le_sqrt (hB g)) p
  have h_coeff : ∑ t ∈ Ψ.support, ‖σ (Ψ t)‖ ≤ exp (D.x ^ 60) := hΨ.sum_norm_le rfl σ
  have h_count : (Fintype.card (∀ j : Fin D.m, StdClasses (D.levelX j)) : ℝ) ≤
      exp (D.x ^ 30) ^ D.m := by
    have h_classes (j : Fin D.m) :
        (Fintype.card (StdClasses (D.levelX j)) : ℝ) ≤ exp (D.x ^ 30) := by
      rw [← Nat.card_eq_fintype_card]
      exact D.card_stdClasses_le_exp (principalLevel_le_levelX ..)
        (by grw [card_X, D.n_mono j.isLt.le])
    grw [Fintype.card_pi, Nat.cast_prod, h_classes, prod_const, card_univ, Fintype.card_fin]
  -- The value of the chain at `diag (y, 1)` is a sum over classes and translations.
  have h_chain :
      size D.m (ψ.val (D.borderU y)) ≤ exp (D.x ^ 30) ^ D.m * (exp (D.x ^ 60) * R) := by
    unfold size at h_term ⊢
    rw [← hg, chainCombination_eq_sum hΨ.isJointlyInvariant]
    calc
      _ ≤ ∑ c : ∀ j : Fin D.m, StdClasses (D.levelX j), ∑ t ∈ Ψ.support, ‖σ (Ψ t)‖ *
          √(weylNormSq (σ ∘ kernelProduct (D.liftKernel (1 : D.Twist).toTameChar)
            (D.translateDatum t) φ.val (classPoints c g) D.m)) := by
        grw [sqrt_weylNormSq_sum_le, sqrt_weylNormSq_sum_le]
        simp
      _ ≤ exp (D.x ^ 30) ^ D.m * (exp (D.x ^ 60) * R) := by
        grw [h_term]
        simp only [← sum_mul, sum_const, card_univ, nsmul_eq_mul]
        grw [h_count, h_coeff, mul_assoc]
  have h_rest : exp (70 * D.logX) + D.f * (D.m * D.halfGap) * log D.N +
      2 * (D.m * exp (30 * D.logX) + exp (60 * D.logX) + D.m * exp (50 * D.logX)) +
      32 * (D.f * D.a * D.logB) ≤ D.errorUnit / 2 :=
    D.le_of_hasLogBound
  have hx (k : ℕ) : D.x ^ k = exp (k * D.logX) := (exp_nat_mul _ _).symm
  calc weylNormSq (σ ∘ (restrictedChain TameChar.one Ψ φ).val y)
    _ ≤ exp (D.x ^ 70 - (∑ τ : D.Φ, D.branchExponent τ : ℝ) * log D.N) *
        size D.m (ψ.val (D.borderU y)) ^ 2 := by
      rw [sq_sqrt (weylNormSq_nonneg _)]
      exact D.weylNormSq_restrictToY_le σ ψ y
    _ ≤ exp (D.x ^ 70 - (#D.aPlaces * D.a - D.f * (D.m * D.halfGap)) * log D.N) *
        (exp (D.x ^ 30) ^ D.m * (exp (D.x ^ 60) * R)) ^ 2 := by
      grw [sum_branchExponent, h_chain]
    _ = exp (D.x ^ 70 - (#D.aPlaces * D.a - D.f * (D.m * D.halfGap)) * log D.N +
        2 * (D.m * D.x ^ 30 + (D.x ^ 60 +
          (D.m * D.x ^ 50 + (∑ j ∈ range D.m, D.rowSizeSum j) / 2 + B / 2)))) := by
      simp [R, ← exp_nat_mul, ← exp_sum, sum_add_distrib, ← sum_div, ← exp_half, ← exp_add]
    _ ≤ exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit)) := by
      refine exp_le_exp.2 ?_
      simp only [hx]
      push_cast
      linarith [D.sum_rowSizeSum_le, D.chainSize_sub_le]

/-- **Size of the composite lift.** Let `Ψ` be a chain datum for the trivial twist and `σ` an
automorphism of `ℂ`. `compositeLift TameChar.one Ψ φ` lifts the form `φ` from the hermitian space
`X_0` over `E = D.E` to `X_m` by `m = D.m` theta lifts, with the glued tensor as Schwartz data, and
restricts to `Y_m`; `Gf` denotes finite adelic points. If the values of `σ φ` have squared norm at
most `exp B`, then those of the `σ`-conjugate of the lift have squared norm at most `exp (B + β)`,
where `β = h_main - m rem + 2 ∑ gain_p log p + f a log³ b`. Here `h_main = D.mainAmount` is a
difference of archimedean sizes and prime sums, and `rem = D.totalRemainder` one of prime sums and
their expected mean `D.mainPrimeSum`, `gain_p` is the divisibility asked at a prime `p < D.x₁` that
does not split in `ℚ(√-d)`, `f` is the number of infinite places of `E`, and `a = x b` for the
scales `x`, `b`. -/
theorem weylNormSq_compositeLift_le {P : Parameters} {D : Data P}
    {Ψ : D.Translations →₀ ℂ} (hΨ : D.IsChainDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (y : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (compositeLift TameChar.one Ψ φ).val y) ≤
      exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.errorUnit)) := by
  obtain ⟨Ψ', h_weak, h_eq⟩ : ∃ Ψ' : D.Translations →₀ ℂ, D.IsWeakChainDatum 1 Ψ' ∧
      ∀ φ : D.SourceForm, compositeLift TameChar.one Ψ φ = restrictedChain TameChar.one Ψ' φ :=
    hΨ.exists_isWeakChainDatum_compositeLift_eq
  rw [h_eq φ]
  exact weylNormSq_restrictedChain_le h_weak hB y

end New.Data

end SizeBound

/-!
## Passage to target forms by the good projection

A form `z` of principal level on `Y₀` is replaced by the target form `|𝖦| e₀ s z`, its good part
(`New.Data.goodProjTranslate s z`, for `s ∈ 𝖦`).

Here `𝖦 = New.Data.chosenGL` is a finite product of groups `GL_r` over residue fields, `New.Data.e₀`
is an element of its group algebra, and `New.Data.lowerChain`, `New.Data.lowerChainAtLevel` are the
same lift with two target types.
-/

namespace New.Data

open Finset Real LevelPlaces.LevelForm

attribute [local instance low] Fintype.ofFinite

lemma coe_lowerChainAtLevel_apply {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    (z : ↥(D.principalForms (D.spaceY 0))) :
    ((lowerChainAtLevel ϑ z).val : AlgForm (E := D.E) (D.Y D.m) D.columnsY (D.lastEntry D.m)) =
      lowerChain ϑ z := rfl

/-- Let `𝖦 = D.chosenGL` be the finite group `∏ GL_r(𝔽_w)` over the chosen places `w` above `p₀`,
`p₁`, let `e₀ = D.e₀` be the good idempotent in `ℂ[𝖦]`, and let `ι = lowerChain ϑ` be the composite
of the `m` lifts from `Y₀` to `Y_m` for the tame character `ϑ`. For `s ∈ 𝖦` and a form `z` of
principal level on `Y₀`, the value at `g` of `ι (|𝖦| e₀ s z)` is the sum over `t ∈ 𝖦` of `|𝖦| e₀(t)`
times the value of `ι z` at `g * firstBlockLift ϑ (t * s)`. -/
lemma lowerChain_goodProjTranslate_apply {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    (s : D.chosenGL) (z : ↥(D.principalForms (D.spaceY 0))) (g : Gf D.E (D.Y D.m)) :
    (lowerChain ϑ (D.goodProjTranslate s z).val).val g =
      ∑ t : D.chosenGL, (Nat.card D.chosenGL * D.e₀.coeff t) • (lowerChain ϑ z).val
        (g * firstBlockLift ϑ (t * s)) := by
  -- Expand the action of `e₀` as a sum over `𝖦`; the lift turns the action of `t * s` into right
  -- translation by `firstBlockLift ϑ (t * s)` (`lowerChain_principalRep`).
  simp [asAlgebraHom_eq_sum, ← Module.End.mul_apply, ← map_mul, lowerChain_principalRep, smul_sum,
    mul_smul]

/-- Passage to the good part keeps integrality. Let `j : ℂ → ℂ_l` be a ring homomorphism; a form is
integral at `j` if each value `φ(g)`, mapped by `j` and moved by `g⁻¹`, has coordinates of `l`-adic
absolute value at most `1`. Let `ι = lowerChainAtLevel ϑ` be the composite of the `m` lifts from
`Y₀` to `Y_m` for the tame character `ϑ`, with values in the forms of given level and character.
Let `𝖦 = D.chosenGL` be a finite product of groups `GL_r` over residue fields and `e₀ = D.e₀` the
central idempotent of `ℂ[𝖦]` that cuts out the good part. For `c ∈ ℂ`, `s ∈ 𝖦` and `z` of principal
level on `Y₀`, if `c • ι z` is integral at `j`, so is `c • ι (|𝖦| e₀ s z)`. -/
lemma goodProjTranslate_mem_integralForms {P : Parameters} {D : Data P} {l : ℕ} [Fact l.Prime]
    (j : PadicPlace l) {ϑ : D.TameChar} {c : ℂ} {z : ↥(D.principalForms (D.spaceY 0))}
    (h_integral : c • lowerChainAtLevel ϑ z ∈ integralForms j) (s : D.chosenGL) :
    c • lowerChainAtLevel ϑ (D.goodProjTranslate s z).val ∈ integralForms j := by
  -- The value at `g` is a sum of values of `c • lowerChainAtLevel ϑ z` at integral right translates
  -- of `g`, with algebraic integers as coefficients; the gauge is ultrametric.
  intro g
  have h_value : (c • lowerChainAtLevel ϑ (D.goodProjTranslate s z).val).val.val g =
      ∑ t : D.chosenGL, (Nat.card D.chosenGL * D.e₀.coeff t) •
        c • (lowerChain ϑ z).val (g * firstBlockLift ϑ (t * s)) := by
    change c • (lowerChainAtLevel ϑ (D.goodProjTranslate s z).val).val.val g = _
    simp only [coe_lowerChainAtLevel_apply, lowerChain_goodProjTranslate_apply, smul_sum,
      smul_comm c]
  rw [h_value]
  refine weylGauge_sum_le _ zero_le_one fun t _ ↦ ?_
  have h_int : IsIntegral ℤ (Nat.card D.chosenGL * D.e₀.coeff t) :=
    D.isCentralProj_e₀.isChar_card_mul_coeff.isIntegral _
  rw [weylGauge_smul, ← weylGauge_mul_of_mem_integralAbove
    (hk := stdLevel_le_localLevel (firstBlockLift ϑ (t * s)).2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_isIntegral _ h_int)).trans
    (h_integral _)

/-- Size of the good part, for the trivial twist, `σ ∈ Aut ℂ` and `s ∈ 𝖦`. The map `lowerChain` is
the composite of the `m` lifts from forms of principal level on `Y₀` to algebraic forms on `Y_m`. If
every value of `lowerChain TameChar.one z`, conjugated by `σ`, has squared norm at most `exp B`,
then the lift `φ` of `D.goodProjTranslate s z`, that is of `|𝖦| e₀ s z`, has
`normSqAt φ σ ≤ exp (x ^ 99 + B)`. Here `x = D.x` is the scale, `𝖦 = D.chosenGL` is a finite product
of groups `GL_r` over residue fields and `e₀ = D.e₀` is the central idempotent of `ℂ[𝖦]` that cuts
out the good part. -/
lemma normSqAt_goodProjTranslate_le {P : Parameters} {D : Data P} {σ : ℂ ≃+* ℂ}
    {z : ↥(D.principalForms (D.spaceY 0))} {s : D.chosenGL} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.Y D.m), weylNormSq (σ ∘ (D.lowerChain TameChar.one z).val g) ≤ exp B) :
    (D.lowerChainAtLevel TameChar.one (D.goodProjTranslate s z).val).normSqAt σ ≤
      exp (D.x ^ 99 + B) := by
  classical
  -- The coefficients of the central idempotent `σ e₀` have norm at most `1`, since `|𝖦| σ e₀` is
  -- the character of a representation of dimension at most `|𝖦|`.
  have h_coeff (t : D.chosenGL) : ‖σ (D.e₀.coeff t)‖ ≤ 1 := by
    simpa using (D.isCentralProj_e₀.map σ).norm_coeff_le_one t
  -- So each value is a sum of `|𝖦|` terms, each of norm at most `|𝖦| * √(exp B)`.
  have h_value (g : Gf D.E (D.Y D.m)) :
      √(weylNormSq (σ ∘ D.lowerChainAtLevel TameChar.one (D.goodProjTranslate s z).val g)) ≤
        Nat.card D.chosenGL * (Nat.card D.chosenGL * √(exp B)) := by
    let v (t : D.chosenGL) : WeylIndex (D.Y D.m) D.columnsY → ℂ :=
      (lowerChain TameChar.one z).val (g * firstBlockLift TameChar.one (t * s))
    have h_term (t : D.chosenGL) : √(weylNormSq (σ ∘ ((Nat.card D.chosenGL * D.e₀.coeff t) • v t)))
        ≤ Nat.card D.chosenGL * √(exp B) := by
      calc _ = Nat.card D.chosenGL * ‖σ (D.e₀.coeff t)‖ * √(weylNormSq (σ ∘ v t)) := by
            simp [-Fintype.card_pi, sqrt_sq_eq_abs]
        _ ≤ Nat.card D.chosenGL * √(exp B) := by grw [hB, h_coeff, mul_one]
    rw [coe_lowerChainAtLevel_apply, lowerChain_goodProjTranslate_apply]
    grw [sqrt_weylNormSq_sum_le, sum_le_sum fun t _ ↦ h_term t]
    simp [← Nat.card_eq_fintype_card]
  -- The level contains the principal level `D.piM * D.piN`, so there are at most `exp (x ^ 30)`
  -- classes.
  have h_mem (i) : D.piM * D.piN ∈ ((D.levelPlaces TameChar.one).placeAt i).asIdeal := by
    obtain ⟨i, v, h_above, hv⟩ | ⟨v, hv⟩ := i
    exacts [Ideal.mul_mem_right _ _ h_above, nomatch hv]
  grw [normSqAt, classSum_le_card_mul_sq h_value,
    D.card_stdClasses_le_exp (principalLevel_le_levelOf h_mem) (D.card_Y_le le_rfl)]
  suffices exp (D.x ^ 30) * Nat.card D.chosenGL ^ 4 ≤ exp (D.x ^ 99) by
    simpa [exp_add, ← Nat.card_eq_fintype_card, field, exp_nonneg]
  -- The order of `𝖦` divides `D.chosenGroupOrder`, and
  -- `x ^ 30 + 4 * log D.chosenGroupOrder < x ^ 99`.
  grw [Nat.le_of_dvd Fin.pos' (D.card_GL_dvd_chosenGroupOrder D.nat_le_of_hasLogBound),
    le_exp_log D.chosenGroupOrder]
  exact D.le_of_hasLogBound D.lt_of_hasLogBound

end New.Data

end GrhPort9

-- New.Determinant.Twist.LongForms
section GrhPort10

/-!
# Theorem C: integral forms are long

The main result `New.Data.integral_forms_long` bounds from below the covolume plus twice the index
of a family of target forms that spans almost all of the target. The target forms are a twisted
lattice, and the bound follows from `New.TwistedLattice.covolume_add_index_nonneg` with four inputs:
auxiliary forms that complete a family to a basis, a family of twists `ξ_ι`, the injectivity of the
lifts `Θ_ξ`, and the height of `Z(1) / Z(ξ_ι)`.

In comments, `d` is the dimension `D.targetDim` of the target `D.targetForms`, the space of good
forms on `Y₀ = D.spaceY 0`. The letters `x, x₁, b, a, m, k, t, f` are the numbers `D.x`, `D.x₁`, …
of the data `D`; inequalities between them come from `New.Data.le_of_hasLogBound`.

Notions from other files:
* `D.targetLattice`: the target forms as a twisted lattice, with the lifts `Θ_ξ = D.Θ ξ` indexed by
  the `m`-fold twists `ξ`; the modulus `Q(ξ)` has norm `ξ.normQ`.
* `D.chainDeterminant ξ` is `Z(ξ) = det (Θ_ξ* Θ_ξ)`, and `D.liftDeterminant ξ j` is `Z_j(ξ ^ j)`,
  the same determinant for the `j`-th single lift.
* `HeightLe c y`: the family `y` of complex numbers, one for each pair `ι` of a prime `l` and an
  isomorphism `ℂ ≃ ℚ̄_l` (`PrimePadicIso`), has height at most `c`.
* `D.HasSmallRatios θ`: the `m`-fold twists `ξ_ι = θ ι` have `Nm Q(ξ_ι)` prime to the prime of `ι`
  and inverse ratios of Hecke values of height at most `x₁`.
-/

namespace New.Data

open Submodule Module Real Finset Matrix LevelPlaces.LevelForm LinearMap

variable {P : Parameters} {D : Data P}

/-! ### Auxiliary forms -/

variable (D) in
/-- A target form `y` is auxiliary for the scalars `γ ϑ`, one for each `m`-fold twist `ϑ`, if its
lifts `γ ϑ • D.Θ ϑ y` are integral at primes not dividing `ϑ.normQ` and every conjugate of its lift
`D.Θ 1 y` has squared norm at most `exp (2 x₁² b²)`. -/
structure IsAuxiliaryForm (γ : D.MFoldTwist → ℂ) (y : D.targetForms) : Prop where
  /-- The form `γ ϑ • Θ_ϑ y` is integral at `ι : ℂ ≃ ℚ̄_l` whenever the norm `ϑ.normQ` of the
  modulus of `ϑ` is prime to `l = ι.1`. -/
  smul_lift_mem_integralForms (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
    (hϑ : Nat.Coprime ι.1 ϑ.normQ) : γ ϑ • D.Θ ϑ y ∈ integralForms ι.place
  /-- The conjugate of `Θ₁ y` by each automorphism `σ` of `ℂ` has squared norm at most
  `exp (2 x₁² b²)`. -/
  normSqAt_lift_le (σ : ℂ ≃+* ℂ) : (D.Θ 1 y).normSqAt σ ≤ exp (2 * D.x₁ ^ 2 * D.b ^ 2)

variable (D) in
/-- **Auxiliary forms.** There are an integer `e` and numbers `γ ϑ ≠ 0`, for the `m`-fold twists
`ϑ`, such that `γ 1 = 1`, the absolute value of `γ ϑ` is the norm `ϑ.normQ` of the modulus of `ϑ` to
the power `e / 2` times the numbers `D.turnRatio i j ϑ` for `0 ≤ i, j < m`, and the space
`D.targetForms` is spanned by the forms `y` that are auxiliary for `γ`: each lift `γ ϑ • D.Θ ϑ y` is
integral at the primes not dividing `ϑ.normQ`, and every conjugate of `D.Θ 1 y` has squared norm at
most `exp (2 x₁² b²)`, for the scales `x₁`, `b` of `D`. -/
theorem exists_span_isAuxiliaryForm_eq_top :
    ∃ (e : ℤ) (γ : D.MFoldTwist → ℂ),
      (∀ ϑ : D.MFoldTwist, γ ϑ ≠ 0) ∧
      γ 1 = 1 ∧
      (∀ ϑ : D.MFoldTwist, ‖γ ϑ‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ) ∧
      span ℂ {y : D.targetForms | D.IsAuxiliaryForm γ y} = ⊤ := by
  -- Apply `D.goodProjTranslate 1`, a multiple of the projection to the target, to the spanning
  -- forms on `Y₀` with short lifts. The lifts stay integral, and the logarithms of their squared
  -- norms are at most `x ^ 99 + x ^ 202 b²`.
  obtain ⟨scalar, h_modulus, h_span⟩ := D.exists_span_short_lifts_eq_top
  set F : D.MFoldTwist → ℝ := ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j
  have hF (ϑ : D.MFoldTwist) :
      F ϑ = ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ := by
    simp only [F, Finset.prod_apply]
  have hF_one : F 1 = 1 := by
    rw [hF]
    exact prod_eq_one fun i hi ↦ prod_eq_one fun j hj ↦
      (isRamifiedRatio_turnRatio (mem_range.1 hi) (mem_range.1 hj)).apply_one
  have hF_nonneg (ϑ : D.MFoldTwist) : 0 ≤ F ϑ := by
    rw [hF]
    exact prod_nonneg fun i hi ↦ prod_nonneg fun j hj ↦
      (isRamifiedRatio_turnRatio (mem_range.1 hi) (mem_range.1 hj)).nonneg ϑ
  obtain ⟨e, he⟩ : ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      ‖(scalar ϑ / scalar 1 : ℂ)‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) * F ϑ :=
    h_modulus.exists_norm_div_eq hF_one hF_nonneg (scalar 1).ne_zero
  have hγ_norm (ϑ : D.MFoldTwist) : ‖(scalar ϑ / scalar 1 : ℂ)‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
      ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j ϑ := by
    rw [he, hF]
  refine ⟨e, fun ϑ ↦ scalar ϑ / scalar 1,
    fun ϑ ↦ div_ne_zero (scalar ϑ).ne_zero (scalar 1).ne_zero, div_self (scalar 1).ne_zero,
    hγ_norm, ?_⟩
  -- The projection is onto, so it maps a spanning set to a spanning set.
  have h_onto : Submodule.map (D.goodProjTranslate 1) ⊤ = ⊤ := by
    simp [range_smul, NeZero.ne, End.one_eq_id]
  rw [← h_span, ← span_image] at h_onto
  refine eq_top_mono (span_mono ?_) h_onto
  rintro _ ⟨ψ, ⟨h_int, h_short⟩, rfl⟩
  have h_exponent_le : D.x ^ 99 + D.x ^ 202 * D.b ^ 2 ≤ 2 * D.x₁ ^ 2 * D.b ^ 2 :=
    D.le_of_hasLogBound
  refine ⟨fun ι ϑ hϑ ↦ ?_, fun σ ↦ ?_⟩
  · exact goodProjTranslate_mem_integralForms ι.place (h_int ϑ ι.1 ι.place hϑ) 1
  · exact (normSqAt_goodProjTranslate_le (h_short σ)).trans (exp_le_exp.2 h_exponent_le)

/-- Let `ξ_ι = θ ι` be a family of `m`-fold twists, one for each `ι : ℂ ≃ ℚ̄_l`. Assume the family
has small ratios: `Nm Q(ξ_ι) = (θ ι).normQ` is prime to `l`, and the inverse ratios of Hecke
L-values have height at most `x₁`. Let `e` be an integer. Then the inverse of the product of
`Nm Q(ξ_ι) ^ (e / 2)` and the `m²` numbers `D.turnRatio i j ξ_ι` (for `i, j < m`) has height at most
`m² t x₁`. -/
lemma HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasSmallRatios θ) (e : ℤ) :
    HeightLe (D.m * D.m * (D.t * D.x₁)) fun ι : PrimePadicIso ↦
      ((((θ ι).normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j (θ ι) : ℝ) : ℂ)⁻¹ := by
  refine (hθ.heightLe_inv_rpow_mul_prod e isRamifiedRatio_turnRatio_of_mem).mono
    (le_of_eq (by simp)) fun ι ↦ le_of_eq ?_
  rw [prod_product]

/-- The cost of completing a family to a basis: if `n ≥ (1 - 4 / b²) d` and `d = n + n'`, where
`d = D.targetDim`, then `n' (2 x₁² b² + b) ≤ d b`. That is, `n'` forms, each costing `2 x₁² b² + b`,
cost at most `d b` in total. -/
lemma mul_completion_cost_le {n n' : ℕ} (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (h_card : D.targetDim = n + n') :
    n' * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) ≤ D.targetDim * D.b := by
  -- There are at most `4 d / b²` forms, and the factor `b⁻²` cancels the `b²` in their cost.
  have hb : 0 < D.b := HasLogBound.pos D
  have h_dim : (D.targetDim : ℝ) = n + n' := mod_cast h_card
  have h_few : (n' : ℝ) ≤ 4 / D.b ^ 2 * D.targetDim := by linarith
  have h_cost : 4 * (2 * D.x₁ ^ 2 + D.b⁻¹) ≤ D.b := D.le_of_hasLogBound
  calc n' * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b)
      ≤ 4 / D.b ^ 2 * D.targetDim * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) := by gcongr
    _ = D.targetDim * (4 * (2 * D.x₁ ^ 2 + D.b⁻¹)) := by field
    _ ≤ D.targetDim * D.b := by gcongr

/-! ### The inverse ratio -/

variable (D) in
/-- **Single lifts at good twists.** There is a family of `m`-fold twists `ξ_ι = θ ι`, one for each
prime `l` and `ι : ℂ ≃ ℚ̄_l`, with small ratios such that for `1 ≤ j ≤ m` the family
`Z_j(1) / Z_j(ξ_ι ^ j)` has height at most `d (f a log⁴ b / m - k D.directionAmount)`. -/
theorem exists_hasSmallRatios_heightLe_liftDeterminant_div :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.HasSmallRatios θ ∧ ∀ j ∈ Icc 1 D.m,
      HeightLe (D.targetDim * (D.f * D.a * D.logB ^ 4 / D.m - D.k * D.directionAmount))
        fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j := by
  -- Every regular family serves.
  obtain ⟨θ, hθ⟩ := exists_isRegularFamily D
  refine ⟨θ, hθ.toHasSmallRatios, fun j hj ↦ ?_⟩
  have hk : (D.k : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
  have h_budget : D.k * (D.logB * D.denominatorBudget) = D.f * D.a * D.logB ^ 4 / D.m := by
    rw [denominatorBudget, errorUnit]
    field_simp
  rw [← h_budget, ← mul_sub]
  exact heightLe_liftDeterminant_ratio hθ ⟨j, mem_Icc.1 hj⟩

variable (D) in
/-- The inverted factorisation of the Gram determinant `D.chainDeterminant ϑ` of the lift `D.Θ ϑ`:
for an integer `e` independent of the `m`-fold twist `ϑ`, the quotient
`D.chainDeterminant 1 / D.chainDeterminant ϑ` is the product of the same quotients for the Gram
determinants `D.liftDeterminant` of the single lifts, times the `D.targetDim`-th power of the
inverse of a scalar. The scalar is the norm `ϑ.normQ` of the modulus of `ϑ` to the power `e / 2`,
times the numbers `D.quotientRatio i j ϑ` for `1 ≤ i < j ≤ m`, each the product of `D.t` ratios of
Hecke L-values of the character `D.untwistedLiftChar j / D.untwistedLiftChar i` at `ϑ ^ (j - i)`;
the characters `D.untwistedLiftChar j` of `U(1)(𝔸)` are those of the lifts at the trivial twist. -/
lemma exists_chainDeterminant_one_div_eq :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant 1 / D.chainDeterminant ϑ =
        (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ)⁻¹ ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant 1 j / D.liftDeterminant ϑ j := by
  obtain ⟨e, h_factor⟩ := D.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq
  refine ⟨e, fun ϑ ↦ ?_⟩
  obtain ⟨-, -, h_ratio⟩ := h_factor ϑ
  rw [← inv_div, h_ratio, mul_inv, inv_pow, ← prod_inv_distrib]
  simp only [inv_div]

/-- **The inverse ratio.** Let the family of `m`-fold twists `ξ_ι = θ ι`, one for each
`ι : ℂ ≃ ℚ̄_l`, have small ratios, and suppose that for `1 ≤ j ≤ m` the family
`D.liftDeterminant 1 j / D.liftDeterminant ξ_ι j` of quotients of Gram determinants of the `j`-th
single lift has height at most `d (f a log⁴ b / m - k D.directionAmount)`. Then the family
`Z(1) / Z(ξ_ι)` has height at most `d (b + f a log⁴ b - D.mainAmount)`, where
`D.mainAmount = m k D.directionAmount`. -/
lemma heightLe_chainDeterminant_one_div {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ)
    (h_single : ∀ j ∈ Icc 1 D.m,
      HeightLe (D.targetDim * (D.f * D.a * D.logB ^ 4 / D.m - D.k * D.directionAmount))
        fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) :
    HeightLe (D.targetDim * (D.b + D.f * D.a * D.logB ^ 4 - D.mainAmount))
      fun ι : PrimePadicIso ↦ D.chainDeterminant (1 : D.MFoldTwist) / D.chainDeterminant (θ ι) := by
  -- Add the heights of the factors of `Z(1) / Z(ξ_ι)`.
  obtain ⟨e, h_factor⟩ := D.exists_chainDeterminant_one_div_eq
  let scalar (ϑ : D.MFoldTwist) : ℝ := (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
    ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ
  -- The power of `Nm Q` costs nothing, and each of the at most `m² t` inverse ratios of Hecke
  -- values costs `x₁`.
  have h_scalar : HeightLe D.b fun ι : PrimePadicIso ↦ (scalar (θ ι) : ℂ)⁻¹ := by
    have h_cost : D.m * D.m * (D.t * D.x₁) ≤ D.b := D.le_of_hasLogBound
    exact (hθ.heightLe_inv_rpow_mul_prod_quotientRatio e).mono h_cost fun _ ↦ le_rfl
  -- The `m` bounds for the single lifts add up, as `m k D.directionAmount = D.mainAmount`.
  have h_lifts : HeightLe (D.targetDim * (D.f * D.a * D.logB ^ 4 - D.mainAmount))
      (∏ j ∈ Icc 1 D.m, fun ι : PrimePadicIso ↦
        D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) := by
    have hm : (D.m : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
    refine (HeightLe.prod h_single).mono (le_of_eq ?_) fun _ ↦ le_rfl
    rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mainAmount]
    field_simp
  refine ((h_scalar.pow D.targetDim).mul h_lifts).mono (le_of_eq (by ring)) fun ι ↦ le_of_eq ?_
  rw [h_factor, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]

/-! ### The lower bound -/

/-- **Theorem C: integral forms are long.** Let `y_1, …, y_n` be independent target forms with
`n ≥ (1 - 4 / b²) d`. Suppose that `y` has index at most `δ`: there are `δ_l ≥ 0` with
`∑ δ_l log l ≤ δ` such that for each `ι` an `ι`-integral matrix, with determinant of valuation at
most `δ_l`, takes `y` to forms integral at `ι`. Suppose that `y` has covolume at most `c`: the Gram
determinant of every conjugate of the untwisted lift `D.Θ 1 y` is at most `exp c` in absolute value.
Then `c + 2 δ ≥ d (D.mainAmount - 3 f a log⁴ b)`. -/
theorem integral_forms_long {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ := by
  -- Complete `y` to a basis by auxiliary forms `z` and take a twist for each prime.
  obtain ⟨θ, hθ, h_single⟩ := D.exists_hasSmallRatios_heightLe_liftDeterminant_div
  obtain ⟨e, γ, hγ_ne, -, hγ_norm, h_span⟩ := D.exists_span_isAuxiliaryForm_eq_top
  obtain ⟨n', z, hz, h_indep, h_card⟩ := exists_extend_basis_of_span_eq_top hy h_span
  have hz_aux (i : Fin n') : D.IsAuxiliaryForm γ (z i) := hz i
  have hz_int (i : Fin n') (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
      (hϑ : Nat.Coprime ι.1 ϑ.normQ) : γ ϑ • D.Θ ϑ (z i) ∈ integralForms ι.place :=
    (hz_aux i).smul_lift_mem_integralForms ι ϑ hϑ
  have hz_short (i : Fin n') (σ : ℂ ≃+* ℂ) :
      D.targetLattice.normSqAt (z i) σ ≤ exp (2 * D.x₁ ^ 2 * D.b ^ 2) :=
    (normSqAt_targetLattice (z i) σ).trans_le ((hz_aux i).normSqAt_lift_le σ)
  -- `|γ| ^ (-2)` is a power of `Nm Q` times `2 m² t` inverse ratios of Hecke values.
  have h_scalar : HeightLe D.b fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹ := by
    have h_cost : 2 * (D.m * D.m * (D.t * D.x₁)) ≤ D.b := D.le_of_hasLogBound
    refine ((hθ.heightLe_inv_rpow_mul_prod_turnRatio e).pow 2).mono (mod_cast h_cost)
      fun ι ↦ le_of_eq ?_
    rw [hγ_norm, Pi.pow_apply, inv_pow]
  have h_volume : HeightLe (D.targetDim * (D.b + D.f * D.a * D.logB ^ 4 - D.mainAmount))
      fun ι : PrimePadicIso ↦ D.targetLattice.volume 1 / D.targetLattice.volume (θ ι) := by
    simp only [volume_targetLattice]
    exact heightLe_chainDeterminant_one_div hθ h_single
  have h_nonneg : 0 ≤ c + 2 * δ + n' * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) +
      D.targetDim * (D.b + D.f * D.a * D.logB ^ 4 - D.mainAmount) :=
    TwistedLattice.covolume_add_index_nonneg injective_lift_targetLattice h_indep h_card hθ.coprime
      hc hδ hγ_ne hz_int hz_short h_scalar h_volume
  have h_completion : n' * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) ≤ D.targetDim * D.b :=
    mul_completion_cost_le hn h_card
  -- The two terms `d b` are absorbed in the error.
  have h_b_le_error : D.targetDim * D.b ≤ D.targetDim * (D.f * D.a * D.logB ^ 4) :=
    mul_le_mul_of_nonneg_left D.le_of_hasLogBound D.targetDim.cast_nonneg
  linarith

end New.Data

end GrhPort10

-- New.UpperBound.Divisibility.SetupAtLevel
section GrhPort11

/-!
# The places `Σ_N` above N and the set-up at p = N

This file sets up the case `p = N`. It defines the set `Σ_N` of the conjugates of the places above
`N` that `ιₚ` induces, and shows that it is a split level for `N`. Levels, forms and the operator
`Up` are described at the places of `Σ_N`, in bases of the lattices `L_j` (see
`New.Data.diagPointN`). The file ends with the module `𝒜'` of forms that `Up ^ (ϱ + 1)` sends to
source forms with values integral for `L_0`.

## Main definitions and results

* `New.Data.nonInducedPlaces`, `New.Data.upIntegralForms`: the places `Σ_N` and the module `𝒜'`.
* `New.Data.upOperator_mem_sourceForm`: the operator `Up = upOperator (D.formRepAtN 0)` preserves
  the source forms `D.SourceForm`, the forms on `X_0` fixed by its level.

Notions from other files:
* `New.Data.piNPlaces`: the set of primes dividing `π`, where `π π̄ = N`.
-/

noncomputable section

section PlacesAtLevel

open Matrix Finset Valued WithZero New IsSplitLevel Gf

namespace New.Data

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

open scoped Classical in
/-- The set `Σ_N` of the conjugates of the places above `N` that `ιₚ` induces. -/
def nonInducedPlaces : Finset (FinPlace D.E) :=
  univ.image fun τ : D.Φ ↦ star (D.inducedPlace τ)

lemma star_inducedPlace_mem_nonInducedPlaces (τ : D.Φ) :
    star (D.inducedPlace τ) ∈ D.nonInducedPlaces := by
  classical exact mem_image_of_mem _ (mem_univ τ)

/-- The places of `Σ_N = D.nonInducedPlaces` lie above `N`. -/
lemma natCast_mem_of_mem_nonInducedPlaces {w : FinPlace D.E} (hw : w ∈ D.nonInducedPlaces) :
    ↑D.N ∈ w.asIdeal := by
  grind [p_mem_inducedPlace, mem_star_place, star_natCast, nonInducedPlaces]

/-- The set `Σ_N = D.nonInducedPlaces` is a split level for `N`: it contains exactly one place of
each pair `w, w̄` above `N`, and these places are unramified of degree one. -/
instance isSplitLevel_nonInducedPlaces : IsSplitLevel D.nonInducedPlaces D.N where
  star_notMem := by
    -- The induced places form one orbit of `Φ`, which contains no conjugate pair as `N` splits.
    have h_ne (τ σ : D.Φ) : (σ / τ) • D.inducedPlace τ ≠ star (D.inducedPlace τ) :=
      P.smul_ne_star D.N_modEq_one (D.p_mem_inducedPlace τ)
    simpa [nonInducedPlaces, ← inducedPlace_mul] using h_ne
  q_eq w hw := P.q_eq_of_modEq_one D.N_modEq_one (D.natCast_mem_of_mem_nonInducedPlaces hw)
  v_natCast w hw := D.v_N_eq_exp_neg_one (D.natCast_mem_of_mem_nonInducedPlaces hw)
  natCast_mem_iff w := by
    refine ⟨fun hw ↦ ?_, ?_⟩
    · -- Every place above `N` is an induced place or the conjugate of one.
      obtain ⟨τ, hτ⟩ : ∃ τ : D.Φ, τ • D.inducedPlace 1 = w ∨ star (τ • D.inducedPlace 1) = w :=
        P.exists_smul_eq_or_star (D.p_mem_inducedPlace 1) hw
      rw [← inducedPlace_mul, one_mul] at hτ
      rcases hτ with rfl | rfl <;> simp [D.star_inducedPlace_mem_nonInducedPlaces τ]
    · rintro (hw | hw) <;> simpa using D.natCast_mem_of_mem_nonInducedPlaces hw

/-- The point supported above `N` that is `diag (1, …, 1, N)` at the places of `Σ_N` in `S`, and `1`
at the other places of `Σ_N`. -/
abbrev diagPoint (j : ℕ) (S : Finset (FinPlace D.E)) : Gf D.E (D.X j) :=
  embedGL (diagN (P := D.nonInducedPlaces) (D.InitIndex j) S)

/-- The point `δ_j`, which is `diag (1, …, 1, N)` at the places of `Σ_N` that divide `π` and `1` at
the others. It takes the standard lattice at `Σ_N` to `L_j`, the lattice of integral vectors whose
last coordinate is divisible by `π`. -/
abbrev diagPointN (j : ℕ) : Gf D.E (D.X j) := D.diagPoint j D.piNPlaces

/-- The point `δ_j^∨`, which takes the standard lattice to the dual lattice `L_j^∨` at `Σ_N`. -/
abbrev dualPointN (j : ℕ) : Gf D.E (D.X j) :=
  D.diagPointN j * (D.diagPoint j D.nonInducedPlaces)⁻¹

/-- A matrix `a` over `LocProd D.nonInducedPlaces`, the product of the completions at `Σ_N`, goes to
`δ_j * embedGL a * δ_j⁻¹`. Here `embedGL a` is the unitary adelic point supported above `N` with
components `a` at `Σ_N`, and `δ_j = D.diagPointN j`. So `a` is read in a basis of `L_j`. -/
def conjEmbedGL (j : ℕ) : GL (D.X j) (LocProd D.nonInducedPlaces) →* Gf D.E (D.X j) :=
  (MulAut.conj (D.diagPointN j)).toMonoidHom.comp embedGL

/-- Forms on `X_j` as a representation of `GL` at `Σ_N`, in a basis of `L_j`. -/
abbrev formRepAtN (j : ℕ) : Rep ℂ (GL (D.X j) (LocProd D.nonInducedPlaces)) :=
  Rep.of (X := D.FormX j) ((smoothFormRep (stdSpace D.E (D.X j)).embFin _).comp (D.conjEmbedGL j))

open scoped Classical in
/-- The point `D.diagPoint j S` is supported above `N`, and is `diag (1, …, 1, N)` at the places of
`Σ_N` in `S` and `1` at the other places of `Σ_N`. For an infinite place `τ`, the map
`adeleExtension (weightEmbedding ιₚ τ)` reads an adele in `ℂ_[N]` through its component at the
conjugate `w̄` of the place `w = inducedPlace τ`. It sends the point to `diag (1, …, 1, N)` if `w̄`
lies in `S`, and to `1` otherwise. -/
lemma map_adeleExtension_diagPoint (j : ℕ) (S : Finset (FinPlace D.E)) (τ : D.Φ) :
    GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (D.diagPoint j S).val =
      diagGL fun i : D.X j ↦ if i.isLeft then 1 else
        if star (inducedPlace τ) ∈ S then .mk0 ↑D.N NeZero.out else 1 := by
  -- The embedding factors through the completion at `star (inducedPlace τ)`, a place of `Σ_N`.
  let w : FinPlace D.E := placeOfEmb (weightEmbedding ιₚ τ)
  let φ : LocField w →+* ℂ_[D.N] := (exists_placeOfEmb_extension (weightEmbedding ιₚ τ)).choose
  have h_place : w = star (D.inducedPlace τ) := by simp [w, inducedPlace, placeOfEmb_comp_star]
  have h_factor (g : Gf D.E (D.X j)) :
      GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) g.val =
        GeneralLinearGroup.map φ (g.atPlace w) := rfl
  have h_at : (D.diagPoint j S).atPlace w = diagGL fun i : D.X j ↦
      if i.isLeft then 1 else if w ∈ S then .mk0 (D.N : LocField w) NeZero.out else 1 :=
    atPlace_embedGL_diagN (n := D.InitIndex j) (S := S)
      ⟨w, by simpa [h_place] using D.star_inducedPlace_mem_nonInducedPlaces τ⟩
  rw [h_factor, h_at, ← h_place, Units.ext_iff]
  by_cases hS : w ∈ S <;> simp [hS, apply_ite Units.val, apply_ite φ]

/-- The direct datum is non-zero at a matrix `M` over the completions at `Σ_N` exactly if at each
place `w` of `Σ_N` the matrix `M` is integral and its last column is that of `1` modulo `w`. Here
`v` is the valuation of the completion at `w`, with `v N = exp (-1)`. -/
lemma directDatum_ne_zero_iff {j : ℕ} (M : Matrix (D.X j) (D.X j) (LocProd D.nonInducedPlaces)) :
    directDatum M ≠ 0 ↔ ∀ w : D.nonInducedPlaces,
      (∀ b c : D.X j, v (M b c w) ≤ 1) ∧
      ∀ b : D.X j, v (M b (.inr ()) w - if b.isLeft then 0 else 1) ≤ exp (-1) := by
  -- non-vanishing means integral entries and last column `lastBasisVector` after reduction
  have h_lift : directDatum M ≠ 0 ↔ ∃ h : ∀ b c : D.X j, M b c ∈ SemilocalField.O,
      ∀ b : D.X j, D.isSplitLevel_nonInducedPlaces.reduction ⟨M b (.inr ()), h b (.inr ())⟩ =
        lastBasisVector b := by
    simp [directDatum, lastColDatum, liftFn_apply, funext_iff (α := D.X j), -Sum.forall]
    exact exists_congr fun _ ↦ by split_ifs <;> simp [*]
  simp [h_lift, mem_O_locProd, reduction_eq_iff, D.isSplitLevel_nonInducedPlaces.v_natCast,
    div_le_one₀, ZMod.val_one, ← forall_and, forall_comm (β := D.nonInducedPlaces),
    -Subtype.forall, -ZMod.natCast_val]

/-- Let `Σ_N = D.nonInducedPlaces` be the conjugates of the places above `N` induced by the
embedding of `[PadicPlace D.N]`, let `D.piNPlaces` be the primes dividing `π = D.piN` (where
`π π̄ = N`), and let `δ_j = D.diagPointN j` be `diag (1, …, 1, N)` at the places of `Σ_N` that
divide `π` and `1` at the others. The matrix of `δ_j⁻¹ k δ_j` at `Σ_N` is integral with last column
that of `1` modulo `N` exactly if, for each `w` in `Σ_N`, `k` is integral at `w`, the last row of
`k⁻¹` is that of `1` modulo `w̄` if `w̄ ∣ π`, and the last row of `k` is that of `1` modulo `w` if
`w ∣ π`. -/
lemma directDatum_conj_ne_zero_iff {j : ℕ} (k : Gf D.E (D.X j)) :
    directDatum (atPlaces D.nonInducedPlaces ((D.diagPointN j)⁻¹ * k * D.diagPointN j)).val ≠ 0 ↔
      ∀ w ∈ D.nonInducedPlaces,
        (∀ b c : D.X j, v (k.atPlace w b c) ≤ 1) ∧
        (star w ∈ D.piNPlaces → ∀ b : D.X j,
          v (((k⁻¹.atPlace (star w)).val - 1) (.inr ()) b) ≤ exp (-1)) ∧
        (w ∈ D.piNPlaces → ∀ b : D.X j, v (((k.atPlace w).val - 1) (.inr ()) b) ≤ exp (-1)) := by
  classical
  rw [directDatum_ne_zero_iff, Subtype.forall']
  refine forall_congr' fun w ↦ ?_
  -- Conjugation multiplies the last column by `t` and divides the last row by `t`, where `t = N`
  -- at `w ∣ π` and `t = 1` otherwise.
  let t (i : D.X j) : LocField w.val :=
    if i.isLeft then 1 else if w.val ∈ D.piNPlaces then D.N else 1
  have h_conj (b c : D.X j) :
      (atPlaces D.nonInducedPlaces ((D.diagPointN j)⁻¹ * k * D.diagPointN j)).val b c w =
        (t b)⁻¹ * k.atPlace w b c * t c := by
    have h_entry : atPlaces D.nonInducedPlaces k b c w = k.atPlace w b c := rfl
    cases b <;> cases c <;> simp [t, ← map_inv, diagN, h_entry, apply_ite Units.val]
  -- The last row of `k⁻¹` at `w̄` is the conjugate of the last column of `k` at `w`.
  have h_star (b : D.X j) : v (((k⁻¹.atPlace (star w.val)).val - 1) (.inr ()) b) =
      v (k.atPlace w b (.inr ()) - if b.isLeft then 0 else 1) := by
    rw [← v_conjLoc rfl (k.atPlace w b (.inr ()) - _)]
    cases b <;> simp [k⁻¹.atPlace_star rfl, ← map_inv]
  simp only [h_conj, h_star]
  by_cases hw : w.val ∈ D.piNPlaces
  · -- Integrality of the conjugate is the congruence on the last row off the corner entry; the
    -- congruence on its last column covers the corner entry and otherwise says that the last
    -- column of `k` is integral.
    have hN : v (D.N : LocField w.val) = exp (-1) :=
      D.isSplitLevel_nonInducedPlaces.v_natCast w w.prop
    have h_exp : exp (-1 : ℤ) ≤ 1 := exp_le_exp.2 (by norm_num : (-1 : ℤ) ≤ 0)
    let M : Matrix (D.X j) (D.X j) (LocField w.val) := k.atPlace w
    -- Both sides entry by entry: upper block, last row, last column, corner, then the congruences.
    suffices h_entries : (∀ a a', v (M (.inl a) (.inl a')) ≤ 1) ∧
          (∀ a, v (M (.inr ()) (.inl a)) ≤ exp (-1)) ∧
          (∀ a, exp (-1) * v (M (.inl a) (.inr ())) ≤ 1) ∧ v (M (.inr ()) (.inr ())) ≤ 1 ∧
          (∀ a, v (M (.inl a) (.inr ())) ≤ 1) ∧ v (M (.inr ()) (.inr ()) - 1) ≤ exp (-1) ↔
        (∀ a a', v (M (.inl a) (.inl a')) ≤ 1) ∧ (∀ a, v (M (.inr ()) (.inl a)) ≤ 1) ∧
          (∀ a, v (M (.inl a) (.inr ())) ≤ 1) ∧ v (M (.inr ()) (.inr ())) ≤ 1 ∧
          (∀ a, v (M (.inr ()) (.inl a)) ≤ exp (-1)) ∧ v (M (.inr ()) (.inr ()) - 1) ≤ exp (-1) by
      simpa [M, t, hw, hN, D.isSplitLevel_piNPlaces.star_notMem _ hw, inv_mul_le_one₀,
        mul_right_comm, Unique.forall_iff, inv_mul_cancel_of_invertible, forall_and, and_assoc,
        -WithZero.inv_exp] using h_entries
    constructor
    · rintro ⟨h_block, h_row, -, h_corner, h_col, h_cong⟩
      exact ⟨h_block, fun a ↦ (h_row a).trans h_exp, h_col, h_corner, h_row, h_cong⟩
    · rintro ⟨h_block, -, h_col, h_corner, h_row, h_cong⟩
      exact ⟨h_block, h_row, fun a ↦ mul_le_one' h_exp (h_col a), h_corner, h_col, h_cong⟩
  · -- Both sides ask for integrality and the congruence on the last column.
    have h_star_mem : star w.val ∈ D.piNPlaces :=
      ((D.isSplitLevel_piNPlaces.natCast_mem_iff _).1 (natCast_level_mem _ w.prop)).resolve_left hw
    simp [t, hw, h_star_mem]

/-- Let `Σ_N = D.nonInducedPlaces` be the conjugates of the places of `E` above `N = D.N` induced by
the embedding `ιₚ` of `[PadicPlace D.N]`, and let `δ_j = D.diagPointN j` be the point supported
above `N` that is `diag (1, …, 1, N)` at the places of `Σ_N` dividing `π = D.piN` (where `π π̄ = N`)
and `1` at the other places of `Σ_N`. Let `k` lie in `D.levelX j`, the group of finite adelic points
of the unitary group of the hermitian space `X_j` (basis `D.X j`) that lie in the integral subgroup
`D.chosenLevel` and have last row that of `1` modulo `π`. Then the components of `δ_j⁻¹ k δ_j` at
`Σ_N` lie in `mirabolic`, the group of integral invertible matrices whose last column is that of
`1` modulo `N`. -/
lemma atPlaces_conj_mem_mirabolic {j : ℕ} (k : D.levelX j) :
    atPlaces D.nonInducedPlaces ((D.diagPointN j)⁻¹ * k.val * D.diagPointN j) ∈ mirabolic := by
  have h_ne (k' : D.levelX j) : directDatum
      (atPlaces D.nonInducedPlaces ((D.diagPointN j)⁻¹ * k'.val * D.diagPointN j)).val ≠ 0 := by
    obtain ⟨h_level, h_row⟩ := D.mem_levelX.1 k'.prop
    obtain ⟨-, h_row_inv⟩ := D.mem_levelX.1 k'⁻¹.prop
    exact (D.directDatum_conj_ne_zero_iff _).2 fun w _ ↦
      ⟨(mem_stdLevel_iff.1 (levelOf_le_stdLevel h_level) w).isIntMatrix, h_row_inv (star w),
        h_row w⟩
  have h_ne_inv : directDatum
      (atPlaces D.nonInducedPlaces ((D.diagPointN j)⁻¹ * k.val * D.diagPointN j))⁻¹.val ≠ 0 := by
    simpa [mul_assoc] using h_ne k⁻¹
  obtain ⟨a, h_col, ha⟩ := exists_inclGL_eq (h_ne k) h_ne_inv
  -- `h_col`: the indicator of "the last column is the last basis vector" is non-zero at `a`
  have h_last : (reductionGL a).valᵀ (.inr ()) = lastBasisVector := (ite_ne_right_iff.1 h_col).1
  exact ⟨a, (mulVec_single_one ..).trans h_last, ha⟩

/-- Let `Σ_N = D.nonInducedPlaces` be the conjugates of the places of `E` above `N = D.N` induced by
the embedding `ιₚ` of `[PadicPlace D.N]`, and let `δ_j = D.diagPointN j` be the point supported
above `N` that is `diag (1, …, 1, N)` at the places of `Σ_N` dividing `π = D.piN` (where `π π̄ = N`)
and `1` at the other places of `Σ_N`. Let `g` be a finite adelic point of the unitary group of the
hermitian space `X_j` (basis `D.X j`). Suppose that `g` is `1` at every place outside `Σ_N` and its
conjugates (`supportedOn`), and that the components of `δ_j⁻¹ g δ_j` at `Σ_N` lie in `mirabolic`:
they are integral and invertible, with last column that of `1` modulo `N`. Then `g` lies in
`D.levelX j`, the elements of the integral subgroup `D.chosenLevel` with last row that of `1`
modulo `π`. -/
lemma mem_levelX_of_mem_mirabolic {j : ℕ} {g : Gf D.E (D.X j)}
    (h_supp : g ∈ supportedOn (D.X j) D.nonInducedPlaces)
    (h_mir : atPlaces D.nonInducedPlaces ((D.diagPointN j)⁻¹ * g * D.diagPointN j) ∈ mirabolic) :
    g ∈ D.levelX j := by
  choose h_int _ h_row using (D.directDatum_conj_ne_zero_iff g).1
    (directDatum_ne_zero_of_mem_mirabolic h_mir)
  choose h_int_inv h_row_inv _ using (D.directDatum_conj_ne_zero_iff g⁻¹).1
    (directDatum_ne_zero_of_mem_mirabolic (by simpa [mul_assoc] using inv_mem h_mir))
  have h_std : g ∈ stdLevel D.E (D.X j) :=
    (mem_stdLevel_iff_of_supportedOn h_supp).2 fun w hw ↦ mem_intGL.2 ⟨h_int w hw, h_int_inv w hw⟩
  refine D.mem_levelX.2
    ⟨D.inf_supportedOn_le_chosenLevel natCast_level_mem ⟨h_std, h_supp⟩, fun w hw ↦ ?_⟩
  obtain hw_mem | hw_star : w ∈ D.nonInducedPlaces ∨ star w ∈ D.nonInducedPlaces :=
    (natCast_mem_iff w).1 (D.isSplitLevel_piNPlaces.natCast_level_mem w hw)
  · exact h_row w hw_mem hw
  · -- If `w̄ ∈ Σ_N`, use the condition on `g⁻¹` at `w̄`.
    specialize h_row_inv (star w) hw_star
    rw [star_star, inv_inv] at h_row_inv
    exact h_row_inv hw

/-- The representation `ρ = D.formRepAtN 0` is the action of matrices at `Σ_N` on algebraic
automorphic forms for the unitary group of the hermitian space `X_0`, by right translation after
conjugation by `D.diagPointN 0`. Let `φ` be a source form, one fixed by the level subgroup
`D.levelX 0`, and let it be ramified: at each prime `u` dividing `π = D.piN` (where `π π̄ = N`), its
mean over the powers of the scaling `D.scalingGenerator u` is `0`. Then `φ` is a ramified vector of
`ρ`: for each `w` in `Σ_N` it has the form `ψ - ρ x ψ`, with `x` an integral unit scalar matrix that
is `1` modulo `N` at the other places of `Σ_N`. -/
lemma mem_ramified_of_mem_ramifiedSourceForms {φ : D.SourceForm} (hφ : φ ∈ D.ramifiedSourceForms) :
    φ.val ∈ ramified (D.formRepAtN 0) := by
  intro w
  -- One of `w`, `w̄` is a place `u ∣ π`, and the scaling at `u` is an integral unit scalar at `w`.
  obtain ⟨u, hu⟩ : ∃ u : D.piNPlaces, w.val = u ∨ star w.val = u := by
    simpa [and_or_left, exists_or] using
      (D.isSplitLevel_piNPlaces.natCast_mem_iff _).1 (natCast_level_mem _ w.prop)
  obtain ⟨h_int, h_supp⟩ := D.isScalingAt_scalingGenerator u
  have h_supp_w : ∀ u' ≠ w.val, star u' ≠ w → (D.scalingGenerator u).val u' = 1 := by aesop
  obtain ⟨x, hx_one, hx⟩ := exists_embedGL_scalar_eq_scalarFin (n := D.X 0) w h_int h_supp_w
  -- A scalar is not changed by the passage to a basis of `L_0`.
  have h_conj : D.conjEmbedGL 0 (inclGL (GeneralLinearGroup.scalar (D.X 0) x)) =
      scalarFin (D.X 0) (D.scalingGenerator u) := by
    simp [conjEmbedGL, hx, ← (Seesaw.commute_scalarFin _).eq]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : D.SourceForm, φ.val = ψ.val -
      algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) (D.scalingGenerator u)) ψ :=
    D.exists_eq_sub_scalingGenerator u hφ
  exact ⟨x, hx_one, ψ, by simp [h_conj, hψ]⟩

/-- For a matrix `a` over the completions at `Σ_N = D.nonInducedPlaces`, the adelic point
`D.conjEmbedGL j a` (`a` read in a basis of the lattice `L_j`) lies in
`supportedOn (D.X j) D.nonInducedPlaces`. That is, its component is `1` at every place outside `Σ_N`
and the conjugate places. -/
lemma conjEmbedGL_mem_supportedOn (j : ℕ) (a : GL (D.X j) (LocProd D.nonInducedPlaces)) :
    D.conjEmbedGL j a ∈ supportedOn (D.X j) D.nonInducedPlaces :=
  mul_mem (mul_mem (embedGL_mem_supportedOn _) (embedGL_mem_supportedOn a))
    (inv_mem (embedGL_mem_supportedOn _))

/-- The stabiliser `mirabolic` of the standard marked lattice, read in a basis of `L_j`, lies in the
level of `X_j`. -/
lemma conjEmbedGL_mem_levelX {j : ℕ} {a : GL (D.X j) (LocProd D.nonInducedPlaces)}
    (ha : a ∈ mirabolic) : D.conjEmbedGL j a ∈ D.levelX j :=
  D.mem_levelX_of_mem_mirabolic (D.conjEmbedGL_mem_supportedOn j a)
    (by simpa [conjEmbedGL, mul_assoc] using ha)

/-- The operator `Up = upOperator (D.formRepAtN 0)` acts on `D.FormX 0`, the algebraic automorphic
forms for the unitary group of the hermitian space `X_0`, and preserves `D.SourceForm`, the forms
fixed by the level subgroup `D.levelX 0`. -/
lemma upOperator_mem_sourceForm {φ : D.FormX 0} (hφ : φ ∈ D.SourceForm) :
    upOperator (D.formRepAtN 0) φ ∈ D.SourceForm := by
  -- Write an element `k` of the level as its part above `N`, with matrix `a` in a basis of `L_0`,
  -- times a part `b` away from `N`. Both parts lie in the level. `Up` commutes with `b`, which
  -- fixes `φ`, and preserves the forms fixed by the part of the level above `N`.
  intro k
  let a : GL (D.X 0) (LocProd D.nonInducedPlaces) :=
    atPlaces D.nonInducedPlaces ((D.diagPointN 0)⁻¹ * k.val * D.diagPointN 0)
  have ha : a ∈ mirabolic := D.atPlaces_conj_mem_mirabolic k
  let b : Gf D.E (D.X 0) := (D.conjEmbedGL 0 a)⁻¹ * k.val
  have hb_away : b ∈ trivialOn (D.X 0) D.nonInducedPlaces := by
    have h_one : atPlaces D.nonInducedPlaces b = 1 := by simp [a, b, conjEmbedGL, mul_assoc]
    refine mem_trivialOn.2 fun w hw ↦ Units.ext (Matrix.ext fun i j ↦ ?_)
    rw [show b.atPlace w i j = atPlaces D.nonInducedPlaces b i j ⟨w, hw⟩ from rfl, h_one]
    by_cases hij : i = j <;> simp [hij]
  have h_fix {g : Gf D.E (D.X 0)} (hg : g ∈ D.levelX 0) :
      algFormRep D.columnCount (D.lastEntry 0) g φ = φ := by simpa using hφ ⟨g, hg⟩
  have h_commute : Commute (algFormRep D.columnCount (D.lastEntry 0) b)
    (upOperator (D.formRepAtN 0)) :=
    commute_upOperator (π := D.formRepAtN 0) fun g ↦
      (commute_supportedOn_trivialOn (D.conjEmbedGL_mem_supportedOn 0 g) hb_away).symm.map _
  have hb_fix : algFormRep D.columnCount (D.lastEntry 0) b (upOperator (D.formRepAtN 0) φ) =
      upOperator (D.formRepAtN 0) φ := by
    rw [← Module.End.mul_apply, h_commute.eq, Module.End.mul_apply,
      h_fix (mul_mem (inv_mem (D.conjEmbedGL_mem_levelX ha)) k.prop)]
  -- The character of the level in the definition of `D.SourceForm` is trivial.
  rw [show k.val = D.conjEmbedGL 0 a * b from (mul_inv_cancel_left _ _).symm, map_mul,
    Module.End.mul_apply, hb_fix, MonoidHom.one_apply, one_smul]
  exact mirabolic_fix_upOperator (π := D.formRepAtN 0)
    (fun _ hg ↦ h_fix (D.conjEmbedGL_mem_levelX hg)) ha

/-- The module `𝒜'` of the forms `φ` on `X_0` such that `Up ^ (ϱ + 1) φ` is a source form with
values integral for `L_0`, over the ring `embValRing` of complex numbers that `ιₚ` sends to `N`-adic
integers. Here `Up` is the operator `upOperator` at `Σ_N` (see `upOperator_mem_sourceForm`), and
`ϱ = D.ϱ` with `ϱ + 1 = m / 2`. The module does not depend on the twist. -/
abbrev upIntegralForms : Submodule embValRing (D.FormX 0) :=
  (integralFormsAt D.SourceForm (D.diagPointN 0)).comap
    ((upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)).restrictScalars embValRing)

end New.Data

end PlacesAtLevel

end

end GrhPort11
