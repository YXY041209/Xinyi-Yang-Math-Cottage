module

public import GrhPort.G622_9
public import GrhPort.G666_9
public import GrhPort.G482_10
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import GrhPort.G213_6
public import GrhPort.G659_7
public import GrhPort.G649_10
public import GrhPort.G389_6
public import Lib.General.Algebra.AdicCompletion
public import Lib.Cohomology.Etale.Basic

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Determinant.Exchange.TheoremForPartners
section GrhPort0

/-!
# Exchange of theta integrals for matched functions and for data modulo an ideal

The exchange identity compares the theta integrals to U(W) from two spaces of complementary ranks.
For matched functions at the ramified places of a tame character, it holds with a constant whose
absolute value is expressed, up to a factor free of the character, through L-values and the ratio
`New.Exchange.equalRankThetaRatio`. This ratio is the squared absolute value of the theta integral
in equal rank, divided by the product of L-values `L_*` at half the rank of the space. For a
suitable Schwartz vector it is a nonzero constant that does not depend on the character. Together
these give the exchange theorem for finite data given by functions on matrices over `O_E / 𝔪`.

## Main definitions and results

* `New.Exchange.exchange_of_matches`: the exchange identity, with the constant measured by
  `New.Exchange.lValueProdInt` and `New.Exchange.equalRankThetaRatio`.
* `New.Exchange.exists_equalRankThetaRatio_eq_const`: the value of that ratio on `H ⊕ W`, for `W` of
  rank `2 k + 2 q` with `q` negative signs and `k ≤ μ`.
* `New.Exchange.exchange_theorem`, `New.Exchange.exchange_identity`: the exchange theorem, for one
  choice and for all choices of splitting characters.

Notions from other files:
* `New.PairFock E s t` is the Fock space of real data for a pair of spaces with signs `s`, `t`. A
  vector is a Schwartz vector (`New.Exchange.IsSchwartzVector`) if all its moments `fockMoment N v`
  are finite.
* `New.Exchange.thetaIntegral S T a b f` is the function g ↦ ∫ θ^{S,T}_{a,b}(f)(g,h) dh on U(S), the
  integral of the theta kernel `New.pairTheta` over [U(T)]. `New.Exchange.thetaLarge` and
  `New.Exchange.thetaSmall` are its cases for a datum v ⊗ Φ: Φ is read at the ramified places of a
  tame character, or Φ of the transpose is read at their conjugates.
* `New.Exchange.SplitTameChar.semilocalChar` is the character t ↦ ν(t/t̄) of ∏_{w∈S} E_w, t read as
  an idele supported on S, extended by 0 to non-invertible elements.
* `New.Exchange.lValueProd` is the number `L_*(e)` = (∏_{w ∈ S} Nw)^(e²) · ∏_{z=1}^{e}
  |L^S(z, ν)|²; `New.Exchange.lValueProdInt` extends it to integers by `L_*(-e) = L_*(e)⁻¹`.
* `υ` is the splitting character of the Weil data, `upsilonU1` its restriction to the norm-one
  ideles, and `rankTwist a n` is the character `a υ ^ ⌊|n| / 2⌋` of [U(1)].
* `AreMatched O σ χ Φ Ψ` says that `Φ` and `Ψ` are supported on the last rows of `k⁻¹` and the first
  columns of `k`, for `k` invertible over `O` and split by `σ`, and differ there by `χ (det k)`.
* `stdRowDatum σ χ z` and `stdColDatum χ z` are the standard functions of an integral matrix `z`:
  they send `x` to `χ⁻¹` of the determinant of `z` stacked on `x`, respectively of `z * x`, and to
  zero where this is not defined over the integers.
* `localDatum S T v Φ r` is the vector with real part `v`, the function `Φ` at the places that `r`
  reads, and the vacuum elsewhere; `modDatum S T 𝔪 Φ v` is the same for a function `Φ` modulo `𝔪`.

## Relation to the literature

Let V and V' be hermitian spaces of type `New.Space` over a CM field with `New.WeilData` whose ranks
and negative signs add up to those of W, which has q negative signs, with 2q + 2 ≤ rk W and rk
V − rk V' = 2e ≥ 0, and let the weights μ satisfy rk W ≤ 2μ + 2q. Then theta integrals over U(V) and
U(V') agree on matched ramified data up to a nonzero constant c, so theta lifts can be exchanged.
Only |c|² is given, up to an uncomputed factor: it is sized by the conductor and the Hecke L-values
at 1,…,e. Equal theta lifts of characters of complementary groups are known for trivial characters
(Siegel–Weil) and for O(3), O(1) to Mp(2). Related work: Snitz, Theta correspondence of automorphic
characters, J. Number Theory 122 (2007), arXiv math/0509486; Erez, Morphisms of global theta lifts
of non-trivial automorphic characters of orthogonal groups, arXiv 2401.13469, 2024; Gan–Qiu–Takeda,
The regularized Siegel–Weil formula (second term identity) and the Rallis inner product formula,
2014.
-/

noncomputable section

namespace New.Exchange

/-!
## The exchange identity for matched functions

`New.Exchange.exchange_of_matches` compares the theta integrals to U(W) from two spaces V and U of
complementary ranks. The identity at the top of the tower descends by removing planes
(`exists_rowColExchangeIdentity_of_even_rank`), passes from standard data to all matched functions
(`thetaLarge_eq_smul_of_areMatched`), and is translated from `(W, U⁻)` back to `(U, W)`
(`exists_mul_thetaSmall_adjointDatum_eq_mul_integral`).
-/

section ExchangeCore

open Matrix MeasureTheory NumberField Fintype Fock CoordChange Weil Seesaw

variable {E : Type} [Field E] [CMType E] [WeilData E] {n r b : Type} [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r] [Fintype b] [DecidableEq b] {s : n → ℤˣ} {t : r → ℤˣ} {u : b → ℤˣ}

variable (E s u) in
/-- Passing to adjoint maps: the change of coordinates that carries data for the pair `(U, W)` to
data for `(W, U⁻)`. Here `W` has signs `s`, `U` has signs `u` and the opposite space `U⁻` has
signs `-u`. -/
abbrev adjointCoords : CoordChange E (.id ℂ) (homSigns u s) (homSigns s (-u)) :=
  flipCoords (E := E) (s := s) star_normNegOne_mul_self (t := u) rfl

/-- On finite adelic matrices `adjointCoords` is the conjugate transpose, scaled by the integral
unit `normNegOne` of norm `-1`. -/
lemma adjointCoords_finEquiv_apply (x : b × n → 𝔸f E) (i : n × b) :
    (adjointCoords E s u).finEquiv x i = (normNegOne (E := E) : Ô E) * star (x i.swap) :=
  rfl

/-- The real vector `y^ad` for `(W, U⁻)` that belongs to a real vector `y` for `(U, W)`: the image
of `y` under the real part of `adjointCoords`. -/
def adjointDatum (y : PairFock E u s) : PairFock E s (-u) := (adjointCoords E s u).realMap y

/-- Let `U`, `W` have signs `u`, `s` and let `y` be a vector of the real Fock space of `(U, W)` all
of whose moments are finite. Then so are all moments of `adjointDatum y`, the vector for `(W, U⁻)`
obtained by passing to adjoint maps; the opposite space `U⁻` has signs `-u`. -/
lemma IsSchwartzVector.adjointDatum {y : PairFock E u s} (hy : IsSchwartzVector y) :
    IsSchwartzVector (adjointDatum y) := by
  -- The real part `f.realEquiv` of the change of coordinates preserves the norm and the measure.
  let f : CoordChange E (.id ℂ) (homSigns u s) (homSigns s (-u)) := adjointCoords E s u
  have h_norm (x : InfinitePlace E × b × n → ℂ) : ‖f.realEquiv x‖₊ = ‖x‖₊ := by
    have h_coord (i : InfinitePlace E × n × b) : ‖f.realEquiv x i‖₊ = ‖x (i.1, i.2.swap)‖₊ := by
      simp [f, flipCoords, starCoordEquiv, Prod.map]
      rcases Int.units_eq_one_or (homSigns u s i.2) with h | h <;> simp [h]
    refine eq_of_forall_ge_iff fun c ↦ ?_
    simp only [pi_nnnorm_le_iff, h_coord, Prod.forall, Prod.swap_prod_mk]
    exact forall_congr' fun _ ↦ forall_comm
  have h_measure : MeasurePreserving f.realEquiv (normalizedVolume _) (normalizedVolume _) :=
    Heisenberg.IsVacuum.measurePreserving_equiv (realHeisenberg 1) (realHeisenberg 1)
      f.vac_realEquiv
  intro N
  calc fockMoment N (Exchange.adjointDatum y)
      = ∫⁻ x, (1 + ‖f.realEquiv x‖ₑ) ^ N * ‖y (f.realEquiv x)‖ₑ ∂normalizedVolume _ := by
        simp only [eNorm_eq_nnNorm, h_norm]
        rfl
    _ = fockMoment N y := h_measure.lintegral_comp_emb f.realEquiv.measurableEmbedding
        fun x ↦ (1 + ‖x‖ₑ) ^ N * ‖y x‖ₑ
    _ ≠ ⊤ := hy N

/-- `New.G.neg` carries the rational points of `U` onto those of the opposite space
`U⁻ = flipSpace U`. -/
lemma neg_mem_flipSpace_Gamma_iff (U : Space E b u) (g : G E u) :
    G.neg g ∈ (flipSpace U).Γ ↔ g ∈ U.Γ := by
  simp [flipSpace, Space.mem_Gamma_iff_range, ← map_inv, ← smul_one_eq_diagonal, ← mul_assoc,
    ← star_mul]

/-- Multiplying the argument by a unit `ε` of `O` divides the second of two matched functions by
`χ ε ^ card b`, the value of `χ` at the determinant of the scalar matrix `ε` of size `b`. -/
lemma _root_.New.AreMatched.right_eq_pow_mul_apply_smul {R : Type} [CommRing R] {O : Subring R}
    {σ : b ⊕ r ≃ n} {χ : MulChar R ℂ} {Φ : Matrix r n R → ℂ} {Ψ : Matrix n b R → ℂ}
    (h : AreMatched O σ χ Φ Ψ) (ε : Oˣ) (X : Matrix n b R) :
    Ψ X = χ ε ^ card b * Ψ ((ε.val : R) • X) := by
  have h_smul : (ε.val : R) • X = X * scalar b (ε.val : R) := by simp [← ext_iff, mul_comm]
  rw [h_smul, mul_comm]
  simpa [eq_comm] using h.right_mul _ ⟨.scalar b ε, rfl⟩ X

/-- Let `σ` split `n` into `b` and `r`, let `𝔠` be a tame character: a character `ν = 𝔠.character`
of `[U(1)]` of weight `μ`, tamely ramified exactly at a finite set `S = 𝔠.ramifiedPlaces` of split
places, and let `y` lie in the real Fock space of `(U, W)`. There is a number `a` of modulus one
with the following property. Let `Ψ` be a Schwartz–Bruhat function on left invertible matrices that
is matched with some `Φ`: `Φ` is supported on the last rows of `k⁻¹` and `Ψ` on the first columns of
`k` (split by `σ`), for `k` in `GL_n` of the local integers at `S`, and there
`Φ = 𝔠.semilocalChar (det k) * Ψ`. Let `U⁻ = flipSpace U` be the opposite space, `adjointCoords` the
passage to adjoint maps from `(U, W)` to `(W, U⁻)`, and `y^ad = adjointDatum y` the image of `y`.
Then the datum with real part `y^ad`, the function `x ↦ Ψ xᵀ` at the conjugates of `S`
(`𝔠.readsAt.star`) and the vacuum elsewhere is `a` times the image of the datum with real part `y`,
the function `Ψ` at `S` (`𝔠.readsAt`) and the vacuum elsewhere. -/
lemma exists_localDatum_adjointDatum_eq_smul (W : Space E n s) (U : Space E b u) (σ : b ⊕ r ≃ n)
    {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (y : PairFock E u s) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
      Ψ ∈ schwartzBruhat {y : Matrix n b (LocProd 𝔠.ramifiedPlaces) | HasLeftInv y} →
        AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ →
        localDatum W (flipSpace U) (adjointDatum y)
            (fun x : Matrix b n (LocProd 𝔠.ramifiedPlaces) ↦ Ψ xᵀ) 𝔠.readsAt.star =
          a • (adjointCoords E s u).map (localDatum U W y Ψ 𝔠.readsAt) := by
  let f : CoordChange E (.id ℂ) (homSigns u s) (homSigns s (-u)) := adjointCoords E s u
  -- `ε` is the component at `𝔠.ramifiedPlaces` of the integral unit `normNegOne` of norm `-1`.
  let ε : (SemilocalField.O : Subring (LocProd 𝔠.ramifiedPlaces))ˣ :=
    normNegOne.map ((evalPlaces 𝔠.ramifiedPlaces).restrict _ _ evalPlaces_mem_O).toMonoidHom
  refine ⟨𝔠.semilocalChar ε ^ card b,
    by simp [TameLocalChar.norm_eq_one, IsIntegralUnit, isIntegralUnit_iff_isUnit.2],
    fun Φ Ψ hΨ hΦΨ ↦ ?_⟩
  -- The flip transposes the matrix and scales it by `ε`, dividing `Ψ` by
  -- `𝔠.semilocalChar ε ^ card b`.
  have h_scale (x : b × n → 𝔸f E) :
      Ψ ((vecToMatrix x).map ((evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E))))ᵀ =
        𝔠.semilocalChar ε ^ card b * Ψ ((vecToMatrix (f.finEquiv x)).map
          (evalPlaces 𝔠.ramifiedPlaces)) := by
    have h_matrix : (vecToMatrix (f.finEquiv x)).map (evalPlaces 𝔠.ramifiedPlaces) =
      (ε.val : LocProd 𝔠.ramifiedPlaces) •
        ((vecToMatrix x).map ((evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E))))ᵀ := by
      simp [f, adjointCoords_finEquiv_apply, vecToMatrix, starRingEnd_apply, ← ext_iff, ε]
    rw [h_matrix]
    exact hΦΨ.right_eq_pow_mul_apply_smul ε _
  rw [map_integrated, flipCoords_map_schrodingerOp _ _ U W (flipSpace U) 𝔠.readsAt.disjoint_star _
    (hΨ := 𝔠.readsAt.isSchwartzBruhat hΨ), ← map_smul, Space.smul_schrodingerOp]
  -- Both sides have real part `y^ad`; the functions that name their finite parts agree.
  change (W.hom (flipSpace U)).integrated (adjointDatum y) ((W.hom (flipSpace U)).schrodingerOp
      (star ⁻¹' (𝔠.ramifiedPlaces : Set (FinPlace E)))
      (fun x ↦ Ψ ((vecToMatrix x).map ((evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E))))ᵀ)
        _) =
    (W.hom (flipSpace U)).integrated (adjointDatum y) ((W.hom (flipSpace U)).schrodingerOp _
      (fun x ↦ 𝔠.semilocalChar ε ^ card b * Ψ
        ((vecToMatrix (f.finEquiv x)).map (evalPlaces 𝔠.ramifiedPlaces))) _)
  simp only [h_scale]

/-- Let `W` have even rank, split by `σ` into `b` and `r`, let `𝔠` be a tame character: a character
`ν = 𝔠.character` of `[U(1)]` of weight `μ`, tamely ramified exactly at a finite set
`S = 𝔠.ramifiedPlaces` of split places, and put `γ = rankTwist ν⁻¹ n = ν⁻¹ υ ^ (rk W / 2)`. There is
a number `d` of modulus one with the following property. Let `Ψ` be a Schwartz–Bruhat function on
left invertible matrices that is matched with some `Φ`: `Φ` is supported on the last rows of `k⁻¹`
and `Ψ` on the first columns of `k` (split by `σ`), for `k` in `GL_n` of the local integers at `S`,
and there `Φ = 𝔠.semilocalChar (det k) * Ψ`. Let `U⁻ = flipSpace U` be the opposite space and
`y^ad = adjointDatum y` the image of `y` under passage to adjoint maps. Then for `g` in the adelic
group `U(W) = G E s`, `γ (det g)` times `thetaSmall`, the theta integral of `(W, U⁻)` over `[U(U⁻)]`
with characters `ν υ ^ (rk W / 2)`, `υ ^ rk U`, real part `y^ad` and `x ↦ Ψ xᵀ` at the conjugates of
`S`, is `d` times the integral over the quotient `[U(U)]` of the theta kernel `pairTheta` of
`(U, W)` with characters `γ`, `γ`, real part `y` and `Ψ` at `S`. -/
lemma exists_mul_thetaSmall_adjointDatum_eq_mul_integral (W : Space E n s) (U : Space E b u)
    (σ : b ⊕ r ≃ n)
    (h_even : 2 ∣ card n) {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) (y : PairFock E u s) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
      Ψ ∈ schwartzBruhat {y : Matrix n b (LocProd 𝔠.ramifiedPlaces) | HasLeftInv y} →
        AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ →
        ∀ g : G E s,
        (rankTwist 𝔠.character⁻¹ n).val g.det * thetaSmall W (flipSpace U) 𝔠 (adjointDatum y) Ψ g =
          d * ∫ h : G E u, pairTheta U W (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n)
            (localDatum U W y Ψ 𝔠.readsAt) (h, g) ∂U.quotMeasure := by
  -- The flip changes the theta kernel by a constant `d` and the datum by a constant `a`.
  obtain ⟨d, hd, h_flip⟩ :=
    exists_pairTheta_flip star_normNegOne_mul_self rfl U W (flipSpace U) 1
      (by simp [flipSpace, G.adeleMatrix_one, ← ext_iff]) (rankTwist 𝔠.character⁻¹ n)
  obtain ⟨a, ha, h_datum⟩ := exists_localDatum_adjointDatum_eq_smul W U σ 𝔠 y
  refine ⟨a * d, by rw [norm_mul, ha, hd, mul_one], fun Φ Ψ hΨ hΦΨ g ↦ ?_⟩
  obtain ⟨k, hk⟩ := h_even
  -- `G.neg` carries the integral over `[U(U⁻)]` to the one over `[U(U)]`; compare the characters.
  have h_neg (F : G E (-u) → ℂ) :
      ∫ h : G E (-u), F h ∂(flipSpace U).quotMeasure =
        ∫ h : G E u, F (G.neg h) ∂U.quotMeasure :=
    (isForm_neg_iff_and_integral_neg U (flipSpace U) (neg_mem_flipSpace_Gamma_iff U)).2 F
  rw [thetaSmall, thetaIntegral, h_datum Φ Ψ hΨ hΦΨ, h_neg, ← integral_const_mul,
    ← integral_const_mul]
  congr with h
  -- As `card n = 2 * k`, the characters of the two kernels differ by `γ (det g)`.
  rw [mul_assoc, ← h_flip _ _ h g h.neg (by simp [G.adeleMatrix_neg, G.adeleMatrix_one])]
  simp [pairTheta, pairWeil, pairChar_apply, circleChar_inv_apply, G.det_neg, rankTwist, hk,
    pow_mul', field]

/-- Let `W` have even rank `rk U + rk V` (`σ`, `h_even`), let `𝔠` be a tame character: a character
`ν = 𝔠.character` of `[U(1)]` of weight `μ`, tamely ramified exactly at a finite set
`S = 𝔠.ramifiedPlaces` of split places, put `χ = 𝔠.semilocalChar`, and let `v`, `y` be real Schwartz
vectors. The standard functions `stdRowDatum σ χ z`, `stdColDatum χ z` send `x` to `χ⁻¹` of the
determinant of `z` stacked on `x`, resp. of `z * x`. Suppose that `thetaLarge` is `c` times
`thetaSmall` on them for all `z` with integral entries. Then the same holds for all matched `Φ`, `Ψ`
with `Ψ` locally constant, and `Ψ` has compact support in the left invertible matrices. -/
lemma thetaLarge_eq_smul_of_areMatched (W : Space E n s) (V : Space E r t) (U : Space E b u)
    (σ : b ⊕ r ≃ n) (h_even : 2 ∣ card n) {μ : InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ}
    {v : PairFock E s t} {y : PairFock E s u} (hv : IsSchwartzVector v) (hy : IsSchwartzVector y)
    {c : ℂ}
    (h_std : ∀ z : Matrix b n (LocProd 𝔠.ramifiedPlaces), IsIntMatrix SemilocalField.O z →
      thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar z) = c • thetaSmall W U 𝔠 y
        (stdColDatum 𝔠.semilocalChar z))
    {Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ} {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ) :
    Ψ ∈ schwartzBruhat {y : Matrix n b (LocProd 𝔠.ramifiedPlaces) | HasLeftInv y} ∧
      thetaLarge W V 𝔠 v Φ = c • thetaSmall W U 𝔠 y Ψ := by
  -- The difference `𝒟 Ψ` of the two sides is equivariant, so its kernel is a stable space; it
  -- contains a standard datum, which generates.
  obtain ⟨M, 𝒟, h𝒟, h_diff⟩ : ∃ (M : Submodule ℂ (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ))
      (𝒟 : (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E s → ℂ),
      IsEquivariantLift 𝔠 W M 𝒟 ∧
      ∀ {Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ}
        {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ},
        IsLocallyConstant Ψ → AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ →
        Ψ ∈ M ∧ 𝒟 Ψ = thetaLarge W V 𝔠 v Φ - c • thetaSmall W U 𝔠 y Ψ :=
    exists_isEquivariantLift_eq_thetaLarge_sub_smul W V U 𝔠 σ h_even hv hy c
  obtain ⟨h_primitive, z, hz, h_inv⟩ :=
    isPrimitiveMatrix_firstCols σ (one_mem _ : (1 : GL n (LocProd 𝔠.ramifiedPlaces)) ∈ _)
  obtain ⟨h_mem, h_value⟩ :=
    h_diff (stdColDatum_mem_schwartzBruhat _ hz).1 (areMatched_stdRowDatum_stdColDatum σ hz)
  have h_std_ker : stdColDatum 𝔠.semilocalChar z ∈ M ⊓ 𝒟.ker :=
    ⟨h_mem, by simp [h_value, h_std z hz]⟩
  -- The standard datum is taken with multiplicity `1`.
  obtain ⟨hΨ_mem, hΨ_ker : 𝒟 Ψ = 0⟩ :=
    match_mem_of_stdColDatum h𝒟.comp_mul_mem_ker (inf_le_left.trans h𝒟.le_schwartzBruhat) hΨ hΦΨ
      h_std_ker h_primitive hz h_inv 1 (by simp) one_ne_zero
  obtain ⟨-, hΨ_value⟩ := h_diff hΨ hΦΨ
  exact ⟨h𝒟.le_schwartzBruhat hΨ_mem, sub_eq_zero.1 (hΨ_value.symm.trans hΨ_ker)⟩

/-- Let `W₀ = H ⊕ W` with `H` a hyperbolic plane, and let `W` have even rank `rk U + rk V` (`σ`,
`h_even`) and as many negative signs (`negCount`) as `V ⊕ U⁻`, with `U⁻` the opposite space
(`h_signs`). For real Schwartz vectors `z` for `(W₀, W₀)` and `y` for `(W, U)` there is a vector `v`
for `(W, V)` with `RowColExchangeIdentity W V U μ σ v y`: `v` and `y` are Schwartz, and there is a
real `C` such that each tame character `𝔠` of weight `μ` has a number `c` with (a) and (b). (a)
`C |c| ^ 2` is `L_*(rk V - rk W / 2)` times the equal rank ratio `|I(z)(1)| ^ 2 / L_*(rk W₀ / 2)`,
where `I(z)` is the theta integral of `(W₀, W₀)` at `z` and `χ⁻¹(det)`, `χ = 𝔠.semilocalChar`. (b)
On the standard functions `stdRowDatum σ χ`, `stdColDatum χ` of each integral matrix (`χ⁻¹` of the
determinant that it completes), `thetaLarge` over `[U(V)]` at `v` is `c` times `thetaSmall` over
`[U(U)]` at `y`. -/
lemma exists_rowColExchangeIdentity_of_even_rank (W : Space E n s) (U : Space E b u)
    (μ : InfinitePlace E → ℤ) (V : Space E r t) (σ : b ⊕ r ≃ n)
    {z : PairFock E (hyperbolicSigns Unit ⊕ᵥ s) (hyperbolicSigns Unit ⊕ᵥ s)} {y : PairFock E s u}
    (hz : IsSchwartzVector z) (hy : IsSchwartzVector y)
    (h_signs : negCount u + negCount s = card b + negCount t) (h_even : 2 ∣ card n) :
    ∃ v : PairFock E s t, RowColExchangeIdentity W V U μ σ v y
      fun 𝔠 : SplitTameChar E μ ↦ equalRankThetaRatio (hyperbolicSum Unit W) 𝔠 z := by
  -- The tower is `W`, `W₀`, `W₀ ⊕ H ^ rk U`. Take `w` on `W₀` with zero term `y`, and on top the
  -- vectors `x`, `x'` of the large triple, where `x'` has zero term `w`.
  let A : (hyperbolicSum Unit W).Splitting W Unit := removePlanes Unit W
  obtain ⟨w, hw, hw_zero⟩ := exists_isSchwartzVector_realSlice_zero_eq A U hy
  have h_even₀ : 2 ∣ card ((Unit ⊕ Unit) ⊕ n) := by simpa using h_even.add (dvd_refl 2)
  let W₀ : Space E ((Unit ⊕ Unit) ⊕ n) (hyperbolicSigns Unit ⊕ᵥ s) := hyperbolicSum Unit W
  let σ' := (Equiv.sumAssoc b b ((Unit ⊕ Unit) ⊕ n)).symm
  obtain ⟨x, x', hx'_zero, h_top⟩ :=
    exists_rowColExchangeIdentity_sum (removePlanes b W₀) A U σ' h_even₀ μ hw hz
  -- Remove the `rk U + 1` planes; zero terms are taken in stages.
  have h_signs₀ : negCount (u ⊕ᵥ (hyperbolicSigns Unit ⊕ᵥ s)) = card (b ⊕ Unit) + negCount t := by
    simpa +arith [negCount_sumElim, negCount_one_and_neg_one] using h_signs
  have h_zero_term : realSlice ((removePlanes b W₀).symm.comp A) U 0 x' = y := by
    rw [realSlice_zero_comp U W (removePlanes b W₀).symm A x', hx'_zero, hw_zero]
  rw [← h_zero_term]
  exact exists_rowColExchangeIdentity_removing_planes U (U.sum W₀) ((removePlanes b W₀).symm.comp A)
    V σ h_signs₀ h_even h_top

/-- Let `W₀ = H ⊕ W` with `H` a hyperbolic plane, and let `W` have even rank `rk U + rk V` (`σ`,
`h_even`) and as many negative signs as `U` and `V` together (`h_signs`). Let `z` for `(W₀, W₀)` and
`y` for `(U, W)` be real Schwartz vectors. There are `C` and a Schwartz vector `v` for `(W, V)` such
that each tame character `𝔠` of weight `μ` has a number `c` with (a) and (b). Put `ν = 𝔠.character`,
`S = 𝔠.ramifiedPlaces`, `χ = 𝔠.semilocalChar` and `γ = ν⁻¹ υ ^ (rk W / 2)`, where `υ` is the
splitting character of the Weil data on norm-one ideles (`upsilonU1`). (a) `C |c| ^ 2` is
`L_*(rk V - rk W / 2)` times the equal rank ratio `|I(z)(1)| ^ 2 / L_*(rk W₀ / 2)`, where `I(z)` is
the theta integral of `(W₀, W₀)` at `z` and `χ⁻¹(det)`, `L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2)
∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2` and `L_*(-e) = L_*(e)⁻¹` (`lValueProdInt`). (b) For all matched
functions `Φ`, `Ψ` with `Ψ` locally constant, the integral over `[U(V)]` of the theta kernel of
`(W, V)` with characters `γ`, `1` at `(v, Φ)` is `c` times the integral over `[U(U)]` of the theta
kernel of `(U, W)` with characters `γ`, `γ` at `(y, Ψ)`, as functions on `U(W) = G E s`. -/
lemma exchange_of_matches (W : Space E n s) (U : Space E b u) (μ : InfinitePlace E → ℤ)
    (V : Space E r t) (σ : b ⊕ r ≃ n)
    {z : PairFock E (hyperbolicSigns Unit ⊕ᵥ s) (hyperbolicSigns Unit ⊕ᵥ s)} {y : PairFock E u s}
    (hz : IsSchwartzVector z) (hy : IsSchwartzVector y)
    (h_signs : negCount s = negCount t + negCount u) (h_even : 2 ∣ card n) :
    ∃ (C : ℝ) (v : PairFock E s t), IsSchwartzVector v ∧ ∀ 𝔠 : SplitTameChar E μ,
      let γ : AutChar E := rankTwist 𝔠.character⁻¹ n
      ∃ c : ℂ,
        -- (a) the modulus of the constant
        C * ‖c‖ ^ 2 =
          lValueProdInt 𝔠 (card r - card n / 2) * equalRankThetaRatio (hyperbolicSum Unit W) 𝔠 z ∧
        -- (b) the identity of theta integrals, for all matched functions
        ∀ (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ)
          (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
          IsLocallyConstant Ψ → AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ Ψ → ∀ g : G E s,
          thetaIntegral W V γ 1 (localDatum W V v Φ 𝔠.readsAt) g =
            c * ∫ h : G E u, pairTheta U W γ γ (localDatum U W y Ψ 𝔠.readsAt) (h, g)
              ∂U.quotMeasure := by
  -- Descend on standard data for `(W, V, U⁻)`, pass to all matched functions, and return to
  -- `(U, W)`.
  have h_signs_flip : negCount (-u) + negCount s = card b + negCount t := by
    linarith [negCount_neg_add u]
  obtain ⟨v, hv, -, C, h_std⟩ :=
    exists_rowColExchangeIdentity_of_even_rank W (flipSpace U) μ V σ hz hy.adjointDatum h_signs_flip
      h_even
  refine ⟨C, v, hv, fun 𝔠 ↦ ?_⟩
  obtain ⟨c, hc, h_std_data⟩ := h_std 𝔠
  obtain ⟨d, hd, h_form⟩ := exists_mul_thetaSmall_adjointDatum_eq_mul_integral W U σ h_even 𝔠 y
  refine ⟨c * d, by rw [norm_mul, hd, mul_one, hc], fun Φ Ψ hΨ hΦΨ g ↦ ?_⟩
  obtain ⟨hΨ_mem, h_eq⟩ := thetaLarge_eq_smul_of_areMatched W V (flipSpace U) σ h_even hv
    hy.adjointDatum h_std_data hΨ hΦΨ
  -- In `thetaLarge` the second character enters as its inverse at `det g`.
  calc thetaIntegral W V (rankTwist 𝔠.character⁻¹ n) 1 (localDatum W V v Φ 𝔠.readsAt) g
      = (rankTwist 𝔠.character⁻¹ n).val g.det * thetaLarge W V 𝔠 v Φ g := by
        rw [thetaLarge, thetaIntegral, thetaIntegral, ← integral_const_mul]
        congr with h
        simp [pairTheta, pairWeil, pairChar_apply, field]
    _ = c * ((rankTwist 𝔠.character⁻¹ n).val g.det *
          thetaSmall W (flipSpace U) 𝔠 (adjointDatum y) Ψ g) := by
        rw [h_eq, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    _ = c * d * ∫ h : G E u, pairTheta U W (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n)
          (localDatum U W y Ψ 𝔠.readsAt) (h, g) ∂U.quotMeasure := by
        rw [h_form Φ Ψ hΨ_mem hΦΨ g, mul_assoc]

end ExchangeCore

/-!
## The value of the equal rank theta integral

For `W₀ = H ⊕ W` of even rank and a Schwartz vector `v`, the theta integral of `(W₀, W₀)` on `v` and
the datum `χ⁻¹(det)` is a constant `I₀(v)`. Let `rk W = 2 k + 2 q`, where `q` is the number of
negative signs of `W`, and `k ≤ μ`. We find `v` with `|I₀(v)| ^ 2 = C L_*(rk W₀ / 2)`, where `C ≠ 0`
does not depend on the character (`exists_equalRankThetaRatio_eq_const`). The value for the standard
positive definite `W` (`exists_equalRankThetaRatio_const_ne_zero`) is carried up one hyperbolic
plane at a time; the ratio depends only on the signs of `W₀` (`equalRankThetaRatio_eq_of_signs_eq`).

Let `J` be positive definite of rank `2 k`, `k ≤ μ`, and `Y = H ⊕ J`. For a space `X` write
`r_X(v) = |I(v)(1)| ^ 2 / L_*(rk X / 2)` (`equalRankThetaRatio`), where `I(v)` is the theta integral
of `(X, X)`. Put `L_*(-k) = L_*(k)⁻¹`.

1. Non-vanishing (`exists_equalRankThetaRatio_ne_zero`). Fix the character, and suppose `r_Y(v) = 0`
   for all `v`. The periods that compute the Fourier coefficients for `(H ^ (2 k) ⊕ Y, J⁻ ⊕ Y)` are
   then zero, so this theta integral vanishes on standard data at every Schwartz vector
   (`thetaLargeVanishes_of_equalRankThetaRatio_eq_zero`). Vanishing descends along the `2 k + 1`
   planes to `(J, 0)` (`ThetaLargeVanishes.of_add_planes`, which uses the functional equation of
   `L`). But there the integral of the vacuum is a volume, not zero.
2. The identity used twice (`exists_equalRankThetaRatio_sq_eq`). Fix `v` for `(Y, Y)`. The identity
   for `(J, J, 0)` gives `y` such that `I(y)` is a constant `c₁` times a volume, with
   `B |c₁| ^ 2 = L_*(k) r_Y(v)`. The identity for `(J, 0, J)`, with `y` on the right, gives a number
   `ξ` and `c₂` with `C |c₂| ^ 2 = L_*(-k) r_Y(v)`. Integrating the theta kernel of `y` over both
   groups, in both orders, gives `ξ = c₁ c₂`. So `r_Y(v) ^ 2 = B C |ξ| ^ 2`, where `B`, `C`, `ξ` do
   not depend on the character.
3. The first floor (`exists_equalRankThetaRatio_const_ne_zero`). For the `v` that step 1 gives for
   one character, `r_Y(v) ≥ 0` is one nonzero number for all characters.
4. Adding a plane (`exists_equalRankThetaRatio_add_plane`). Let `W' = W ⊕ H` and `rk W = 2 d`. Given
   `v` for `(W, W)`, choose `v'` for `(W', W')` whose cone integral has the theta integrals of `v`.
   The constant function `I(v')` equals its constant term `κ I(v)(1)`, and `|κ| ^ 2` is a constant
   times `L_*(d + 1) / L_*(d)`.
-/

section EqualRankValue

open MeasureTheory NumberField Fintype Space Equiv Fock MixedModel Heisenberg OrthogonalSum

variable {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- Let `𝔠` be a tame character, `χ = 𝔠.semilocalChar` and `γ = rankTwist 𝔠.character⁻¹
n = 𝔠.character⁻¹ υ ^ ⌊rk W / 2⌋`. Suppose that `thetaLarge`, the theta integral of `(W, W)` over
the second `[U(W)]` with characters `γ`, `γ`, vanishes at the finite datum `χ⁻¹(det)`
(`stdColDatum χ 1`) for all real Schwartz vectors, and let `w` be such a vector for `(W, V.sum W)`.
Form `thetaOnRealData`, the theta series as a functional of the real vector, with characters `γ` and
`γ β` for any character `β`, and finite datum `f ⊗ χ⁻¹(det)` (`boxProd` of `f` for `(W, V)` and
`namedVector`, the vacuum with this function put in at the ramified places, which `𝔠.readsAt`
reads), after the Heisenberg translation by the adelic matrix with rows `x` for `V` and `0` for `W`.
Then for `g` in `U(W)` and `y` in `U(V)` its value at `w` and `(g, (y, l))` has integral zero over
`l` in `[U(W)]`. -/
lemma integral_thetaOnRealData_eq_zero (W : Space E n s) {μ : InfinitePlace E → ℤ}
    {𝔠 : SplitTameChar E μ}
    (h_zero : ∀ v : PairFock E s s, IsSchwartzVector v → ∀ g : G E s,
      thetaLarge W W 𝔠 v (stdColDatum 𝔠.semilocalChar 1) g = 0)
    {r : Type} [Fintype r] [DecidableEq r] {t : r → ℤˣ} (V : Space E r t)
    {w : PairFock E s (Sum.elim t s)} (hw : IsSchwartzVector w) (β : AutChar E) (f : 𝒮 (W.hom V))
    (x : Matrix r n (𝔸 E)) (g : G E s) (y : G E t) :
    ∫ l : G E s, thetaOnRealData W (V.sum W) (rankTwist 𝔠.character⁻¹ n)
      (rankTwist 𝔠.character⁻¹ n * β)
      (boxProd (homSigns_sum_target signs_comp_refl) f
        (namedVector W W (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt))
      (Matrix.fromRows x 0) (g, G.sum (y, l)) w ∂W.quotMeasure = 0 := by
  -- Expand `w` into coherent states `realHeisenbergOp u vacVector`. The isomorphism `φ` splits `u`
  -- into its coordinates for `V` and for `W`, and the state is the product of the two coherent
  -- states. Evaluating the first factor leaves the datum `∫ w u • F u` for `(W, W)`.
  let α : AutChar E := rankTwist 𝔠.character⁻¹ n
  let f₀ : 𝒮 (W.hom W) := namedVector W W (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt
  let T : PairFock E s t →L[ℂ] ℂ := thetaOnRealData W V α β f x (g, y)
  let φ : (InfinitePlace E × (r ⊕ n) × n → ℂ) ≃ₜ+
      (InfinitePlace E × r × n → ℂ) × (InfinitePlace E × n × n → ℂ) :=
    (realCoordSum (realSigns_comp_split (E := E)
      (homSigns_sum_target (s' := s) (signs_comp_refl : Sum.elim t s ∘ _ = _)))).equiv.symm
  let F (u : InfinitePlace E × (r ⊕ n) × n → ℂ) : PairFock E s s :=
    T (realHeisenbergOp (φ u).1 Fock.vacVector) • realHeisenbergOp (φ u).2 Fock.vacVector
  let C : ℝ := ‖T‖ * ‖(Fock.vacVector : PairFock E s t)‖
  have h_moment (N : ℕ) (u : InfinitePlace E × (r ⊕ n) × n → ℂ) : fockMoment N (F u) ≤
      fockMoment N (Fock.vacVector : PairFock E s s) * ENNReal.ofReal C * (1 + ‖u‖ₑ) ^ N := by
    have h_norm : ‖(φ u).2‖ₑ ≤ ‖u‖ₑ := enorm_le_iff_norm_le.2 (pi_norm_comp_le u _)
    have h_coeff : ‖T (realHeisenbergOp (φ u).1 Fock.vacVector)‖ₑ ≤ ENNReal.ofReal C := by
      grw [← ofReal_norm, T.le_opNorm, Heisenberg.Rep.norm_map]
    calc fockMoment N (F u)
        ≤ ENNReal.ofReal C * ((1 + ‖(φ u).2‖ₑ) ^ N *
            fockMoment N (Fock.vacVector : PairFock E s s)) := by
          grw [fockMoment_smul, fockMoment_realHeisenbergOp_le, h_coeff]
      _ ≤ _ := by grw [h_norm, mul_comm, mul_rotate]
  have h_finite (N : ℕ) : ∫⁻ u, fockMoment N (w u • F u) ∂normalizedVolume _ ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top, isSchwartzVector_vacVector _, hw _])
      (lintegral_fockMoment_smul_le (h_moment N))
  obtain ⟨h_integrable, h_schwartz⟩ := isSchwartzVector_integral (by fun_prop) h_finite
  have h_coherent (u : InfinitePlace E × (r ⊕ n) × n → ℂ) :
      (realHeisenbergOp u Fock.vacVector : PairFock E s (Sum.elim t s)) =
        realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl))
          (realHeisenbergOp (φ u).1 Fock.vacVector) (realHeisenbergOp (φ u).2 Fock.vacVector) := by
    rw [realBoxProd, ← heisenbergOp_tmul, tmul_vacElem]
  -- The integral is `thetaLarge` of that datum: compare the integrands at `l`.
  rw [← h_zero _ h_schwartz g]
  refine integral_congr_ae (.of_forall fun l ↦ ?_)
  let S : PairFock E s (Sum.elim t s) →L[ℂ] ℂ := thetaOnRealData W (V.sum W) α (α * β)
    (boxProd (homSigns_sum_target signs_comp_refl) f f₀) (Matrix.fromRows x 0) (g, G.sum (y, l))
  let L : PairFock E s s →L[ℂ] ℂ :=
    θ (W.hom W) ∘L pairWeil W W α α (g, l) ∘L (integrated (W.hom W)).flip f₀
  have h_product (u : InfinitePlace E × (r ⊕ n) × n → ℂ) :
      S (realHeisenbergOp u Fock.vacVector) = L (F u) := by
    rw [h_coherent, map_smul]
    exact thetaOnRealData_boxProd_eq_mul V α β f f₀ x g y _ _ l
  calc S w = ∫ u, w u • S (realHeisenbergOp u Fock.vacVector) ∂normalizedVolume _ :=
        IsVacuum.map_eq_integral w S
    _ = ∫ u, L (w u • F u) ∂normalizedVolume _ := by simp only [h_product, map_smul]
    _ = L (∫ u, w u • F u ∂normalizedVolume _) := L.integral_comp_comm h_integrable

omit [WeilData E] in
/-- The real Weil representation `realPairWeil` of a pair of unitary groups with signs `s`, `t` and
weights `γ`, `γ'` preserves the Fock vectors all of whose moments are finite. -/
lemma isSchwartzVector_realPairWeil {r : Type} [Fintype r] [DecidableEq r] {t : r → ℤˣ}
    (γ γ' : InfinitePlace E → ℤ) (p : GInf E s × GInf E t) {v : PairFock E s t}
    (hv : IsSchwartzVector v) : IsSchwartzVector (realPairWeil γ γ' p v) := by
  intro N
  have h_weil : fockMoment N (realWeil (pairHomInf p) v) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top, isSchwartzVector_vacVector N, hv N])
      (fockMoment_realWeil_le N (pairHomInf p))
  simp [realPairWeil_apply_apply, fockMoment_smul, ENNReal.mul_eq_top, h_weil]

variable {m : Type} [Fintype m] [DecidableEq m]

-- The index types of the spaces in the proof nest too deeply for the default instance size.
set_option synthInstance.maxSize 512 in
/-- Let `J = stdSpace E m` be positive definite of even rank `2 k`,
`Y = H ⊕ J = hyperbolicSum Unit J` with `H` a hyperbolic plane, and `𝔠` a tame character: a
character `ν = 𝔠.character` of `[U(1)]` of weight `μ`, tamely ramified exactly at a finite set
`S = 𝔠.ramifiedPlaces` of split places. Suppose that the equal rank ratio of `Y`, the normalised
square of the theta integral of `(Y, Y)` at `1`, is zero at every Schwartz vector. Then the theta
integral of the pair `(H ^ (2 k) ⊕ Y, J⁻ ⊕ Y)` vanishes at every Schwartz vector and every standard
datum: `𝔠.semilocalChar⁻¹` of the determinant of an integral `m`-row matrix completed by a variable
one, the rows being ordered by `sumAssoc`. -/
lemma thetaLargeVanishes_of_equalRankThetaRatio_eq_zero {μ : InfinitePlace E → ℤ}
    (hm : 2 ∣ card m) {𝔠 : SplitTameChar E μ}
    (h_zero : ∀ v : PairFock E (Sum.elim (hyperbolicSigns Unit) 1)
      (Sum.elim (hyperbolicSigns Unit) 1),
      IsSchwartzVector v → equalRankThetaRatio (hyperbolicSum Unit (stdSpace E m)) 𝔠 v = 0) :
    ThetaLargeVanishes 𝔠 (hyperbolicSum m (hyperbolicSum Unit (stdSpace E m)))
      ((stdSpace E m).neg.sum (hyperbolicSum Unit (stdSpace E m)))
      (sumAssoc m m ((Unit ⊕ Unit) ⊕ m)).symm := by
  -- The periods over `[U(Y)]` of a Schwartz `v` are values of the equal rank integral, so they are
  -- zero. This is the identity of periods with period `0`, whose factor `C` is then zero.
  let Y : Space E ((Unit ⊕ Unit) ⊕ m) (Sum.elim (hyperbolicSigns Unit) 1) :=
    hyperbolicSum Unit (stdSpace E m)
  have h_even : 2 ∣ card ((Unit ⊕ Unit) ⊕ m) := by simpa using hm.add (dvd_refl 2)
  have h_theta (v : PairFock E (Sum.elim (hyperbolicSigns Unit) 1)
    (Sum.elim (hyperbolicSigns Unit) 1))
      (hv : IsSchwartzVector v) (g : G E (Sum.elim (hyperbolicSigns Unit) 1)) :
      thetaLarge Y Y 𝔠 v (stdColDatum 𝔠.semilocalChar 1) g = 0 := by
    rw [thetaLarge_eq_apply_one_of_even_rank (removePlanes Unit (stdSpace E m)) _ h_even hv]
    simpa [equalRankThetaRatio, (lValueProdInt_pos 𝔠 _).ne'] using h_zero v hv
  intro v hv z hz g
  have h_period : IsPeriodIdentity (hyperbolicSum m Y) (removePlanes m Y) (stdSpace E m).neg 𝔠
      v vacVector 1 0 := by
    refine fun h ↦ ⟨1, fun B β f x g y ↦ ?_⟩
    rw [mul_zero, zero_div, zero_mul]
    exact integral_thetaOnRealData_eq_zero Y h_theta (stdSpace E m).neg
      (isSchwartzVector_realPairWeil _ _ _ (isSchwartzVector_slice _ _ hv)) β f x g y
  obtain ⟨K, -, h_identity⟩ :=
    exists_thetaLarge_eq_smul_of_isPeriodIdentity _ (removePlanes _ Y)
      (removePlanes Unit (stdSpace E m))
      (stdSpace E m).neg (σ' := (sumAssoc m m ((Unit ⊕ Unit) ⊕ m)).symm) h_even (ρ := 1)
      zero_le_one (by simp) hv isSchwartzVector_vacVector
      (.inr (by simp +arith [negCount_sumElim, negCount_one_and_neg_one]))
  obtain ⟨C, hC, h_eq⟩ := h_identity 𝔠 0 h_period
  obtain rfl : C = 0 := by simpa using hC
  rw [h_eq z hz, zero_smul, Pi.zero_apply]

/-- Non-vanishing: let `J = stdSpace E m` be the positive definite space of rank `2 k` and let
`k ≤ μ w` at every infinite place `w`. Let `𝔠` be a tame character: a character of `[U(1)]` of
weight `μ`, tamely ramified exactly at a finite set of split places. There is a Schwartz vector `v`
at which the equal rank ratio of `Y = H ⊕ J = hyperbolicSum Unit J`, the normalised square of the
theta integral of `(Y, Y)` at `1`, is not zero. -/
lemma exists_equalRankThetaRatio_ne_zero (μ : InfinitePlace E → ℤ) {k : ℕ}
    (hm : card m = 2 * k) (hμ : ∀ w : InfinitePlace E, k ≤ μ w) (𝔠 : SplitTameChar E μ) :
    ∃ v : PairFock E (Sum.elim (hyperbolicSigns Unit) 1) (Sum.elim (hyperbolicSigns Unit) 1),
      IsSchwartzVector v ∧ equalRankThetaRatio (hyperbolicSum Unit (stdSpace E m)) 𝔠 v ≠ 0 := by
  -- Otherwise the theta integral of `(H ^ (2 k) ⊕ Y, J⁻ ⊕ Y)`, `Y = H ⊕ J`, vanishes at every
  -- Schwartz vector and standard datum. Vanishing descends to `(J, 0)`, but there the integral of
  -- the vacuum is a volume, not zero.
  by_contra! h_zero
  have h_top : ThetaLargeVanishes 𝔠 (hyperbolicSum m (hyperbolicSum Unit (stdSpace E m)))
      ((stdSpace E m).neg.sum (hyperbolicSum Unit (stdSpace E m)))
      (sumAssoc m m ((Unit ⊕ Unit) ⊕ m)).symm :=
    thetaLargeVanishes_of_equalRankThetaRatio_eq_zero ⟨k, hm⟩ h_zero
  have h_bottom : ThetaLargeVanishes 𝔠 (stdSpace E m) (stdSpace E Empty) (sumEmpty m Empty) := by
    refine h_top.of_add_planes hμ (j := 2 * k + 1) (by simp) _ _ _ ⟨k, hm⟩ ?_ ?_ ?_ ?_
    all_goals simp +arith [hm, negCount_sumElim, negCount_one_and_neg_one]
  have h_vanish : thetaLarge (stdSpace E m) (stdSpace E Empty) 𝔠 vacVector
      (stdRowDatum (sumEmpty m Empty) 𝔠.semilocalChar 1) 1 = 0 :=
    h_bottom vacVector isSchwartzVector_vacVector 1 .one 1
  have h_value : stdRowDatum (sumEmpty m Empty) 𝔠.semilocalChar 1 0 = 1 := stdColDatum_one_one 𝔠
  rw [thetaLarge_stdSpace_empty_vacVector_one, h_value, mul_one, Complex.ofReal_eq_zero] at h_vanish
  have : SecondCountableTopology (G E (1 : Empty → ℤˣ)) := inferInstance
  exact measureReal_univ_ne_zero h_vanish

/-- Let `J` be positive definite. Let the integral of the theta kernel of `(J, J)` over the target
group be the constant `a`, and let `c` times its integral over the source group be the constant `b`.
Then `b = c a`, by Fubini's theorem. -/
lemma eq_mul_of_integral_pairTheta (J : Space E n 1) (γ : AutChar E) (f : 𝒮 (J.hom J)) {a b c : ℂ}
    (h_target : ∀ g : G E (1 : n → ℤˣ),
      ∫ h : G E (1 : n → ℤˣ), pairTheta J J γ γ f (g, h) ∂J.quotMeasure = a)
    (h_source : ∀ g : G E (1 : n → ℤˣ),
      b = c * ∫ h : G E (1 : n → ℤˣ), pairTheta J J γ γ f (h, g) ∂J.quotMeasure) :
    b = c * a := by
  have h_swap : ∫ g, ∫ h, pairTheta J J γ γ f (h, g) ∂J.quotMeasure ∂J.quotMeasure =
      ∫ h, ∫ g, pairTheta J J γ γ f (h, g) ∂J.quotMeasure ∂J.quotMeasure := by
    have h_one : (fun _ ↦ 1) ∈ J.rapidFunctions :=
      (J.isAutomorphic_const 1).mem_rapidFunctions fun _ _ ↦ rfl
    simpa [lift, pairTheta] using
      (pairThetaKer J J γ γ).integral_mul_lift_eq_integral_mul_lift_swap (φ := f) h_one h_one
  have h_mean : ∫ _, b ∂J.quotMeasure = c * ∫ _, a ∂J.quotMeasure := calc
    _ = ∫ g, c * ∫ h, pairTheta J J γ γ f (h, g) ∂J.quotMeasure ∂J.quotMeasure :=
        congrArg _ (funext h_source)
    _ = c * ∫ h, ∫ g, pairTheta J J γ γ f (h, g) ∂J.quotMeasure ∂J.quotMeasure := by
        rw [integral_const_mul, h_swap]
    _ = _ := by simp only [h_target]
  simp only [integral_const, Complex.real_smul] at h_mean
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 measureReal_univ_ne_zero)
    (by linear_combination h_mean)

/-- The exchange identity for `(J, J, 0)`. Let `J` be positive definite of rank `2 k` and `v` a
Schwartz vector for `(H ⊕ J, H ⊕ J)`, with `H` a hyperbolic plane. There are `B` and a Schwartz `y`
for `(J, J)` such that, for each tame character `𝔠` of weight `μ`, the theta integral of `y` and the
finite datum `stdColDatum χ 1`, the function `χ⁻¹(det)` for `χ = 𝔠.semilocalChar`, is a constant `c`
times the volume of `[U(0)]`, where `B |c| ^ 2` is `L_*(k)` times the equal rank ratio
`|I(v)(1)| ^ 2 / L_*(k + 1)`. Here `I(v)` is the theta integral at `v` and `χ⁻¹(det)`, and
`L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2` for `ν = 𝔠.character` and
`S = 𝔠.ramifiedPlaces`. -/
lemma exists_thetaLarge_eq_mul_quotMeasure (μ : InfinitePlace E → ℤ) {k : ℕ} (hm : card m = 2 * k)
    (J : Space E m 1)
    {v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))}
    (hv : IsSchwartzVector v) :
    ∃ (B : ℝ) (y : PairFock E (1 : m → ℤˣ) 1), IsSchwartzVector y ∧
      ∀ 𝔠 : SplitTameChar E μ, ∃ c : ℂ,
        B * ‖c‖ ^ 2 = lValueProdInt 𝔠 k * equalRankThetaRatio (hyperbolicSum Unit J) 𝔠 v ∧
        ∀ g : G E (1 : m → ℤˣ), thetaLarge J J 𝔠 y (stdColDatum 𝔠.semilocalChar 1) g =
          c * (stdSpace E Empty).quotMeasure.real Set.univ := by
  let Z : Space E Empty 1 := stdSpace E Empty
  obtain ⟨B, y, hy, h_all⟩ := exchange_of_matches J Z μ J (emptySum Empty m) hv
    isSchwartzVector_vacVector (by simp [negCount_one_and_neg_one]) ⟨k, hm⟩
  refine ⟨B, y, hy, fun 𝔠 ↦ ?_⟩
  obtain ⟨c, hc, h_exchange⟩ := h_all 𝔠
  have h_rank : (card m - card m / 2 : ℤ) = k := by omega
  refine ⟨c, by rw [hc, h_rank], fun g ↦ ?_⟩
  let γ : AutChar E := rankTwist 𝔠.character⁻¹ m
  let f : 𝒮 (J.hom J) := localDatum J J y (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt
  have h_identity : thetaIntegral J J γ 1 f g = c * ∫ h, pairTheta Z J γ γ
      (localDatum Z J vacVector (stdColDatum 𝔠.semilocalChar 0) 𝔠.readsAt) (h, g) ∂Z.quotMeasure :=
    h_exchange (stdColDatum 𝔠.semilocalChar 1) (stdColDatum 𝔠.semilocalChar 0) (.of_discrete _)
      (areMatched_stdRowDatum_stdColDatum (emptySum Empty m) (s := 0) nofun) g
  -- The second character enters both sides as its inverse at `det g`.
  refine mul_left_cancel₀ (γ.val g.det).coe_ne_zero ?_
  calc γ.val g.det * thetaIntegral J J γ γ f g = thetaIntegral J J γ 1 f g := by
        rw [thetaIntegral, thetaIntegral, ← integral_const_mul]
        congr with h
        simp [pairTheta, pairWeil_apply, pairChar_apply, field]
    _ = γ.val g.det * (c * Z.quotMeasure.real Set.univ) := by
        rw [h_identity]
        simp [pairTheta_source_zero, stdColDatum, IsIntMatrix, invOnUnits, IsIntegralUnit, Z, γ,
          field]

/-- The exchange identity for `(J, 0, J)`. Let `J` be positive definite of rank `2 k`, and let `v`
for `(H ⊕ J, H ⊕ J)`, with `H` a hyperbolic plane, and `y` for `(J, J)` be Schwartz vectors. There
are `C` and a number `ξ` such that each tame character `𝔠` of weight `μ` has a number `c` as
follows. The volume of `[U(0)]` times `ξ` is `c` times the integral over the first `[U(J)]` of the
theta kernel of `(J, J)` with both characters `γ = ν⁻¹ υ ^ k` and datum `y` at the infinite places,
`χ⁻¹(det)` (`stdColDatum χ 1`) at `S` and the vacuum elsewhere (`localDatum`), and `C |c| ^ 2` is
`L_*(-k) = L_*(k)⁻¹` times the equal rank ratio `|I(v)(1)| ^ 2 / L_*(k + 1)`. Here
`ν = 𝔠.character`, `S = 𝔠.ramifiedPlaces`, `χ = 𝔠.semilocalChar`, `υ` is the splitting character of
the Weil data on norm-one ideles, `I(v)` is the theta integral at `v` and `χ⁻¹(det)`, and
`L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2`. -/
lemma exists_quotMeasure_mul_eq_mul_integral_pairTheta (μ : InfinitePlace E → ℤ) {k : ℕ}
    (hm : card m = 2 * k) (J : Space E m 1)
    {v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))}
    {y : PairFock E (1 : m → ℤˣ) 1} (hv : IsSchwartzVector v) (hy : IsSchwartzVector y) :
    ∃ (C : ℝ) (ξ : ℂ), ∀ 𝔠 : SplitTameChar E μ,
      let γ : AutChar E := rankTwist 𝔠.character⁻¹ m
      ∃ c : ℂ,
        C * ‖c‖ ^ 2 = lValueProdInt 𝔠 (-k) * equalRankThetaRatio (hyperbolicSum Unit J) 𝔠 v ∧
        ∀ g : G E (1 : m → ℤˣ), (stdSpace E Empty).quotMeasure.real Set.univ * ξ =
          c * ∫ h : G E (1 : m → ℤˣ), pairTheta J J γ γ
            (localDatum J J y (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt) (h, g) ∂J.quotMeasure := by
  let Z : Space E Empty 1 := stdSpace E Empty
  obtain ⟨C, x, -, h_all⟩ := exchange_of_matches J J μ Z
    (sumEmpty m Empty) hv hy (by simp [negCount_one_and_neg_one]) ⟨k, hm⟩
  -- The vector `x` lies in the Fock space `ℂ` of `(J, 0)`, and `ξ` is its value.
  refine ⟨C, θ (J.hom Z) (integrated (J.hom Z) x (J.hom Z).vacElem), fun 𝔠 ↦ ?_⟩
  obtain ⟨c, hc, h_exchange⟩ := h_all 𝔠
  have h_size :
      C * ‖c‖ ^ 2 = lValueProdInt 𝔠 (-k) * equalRankThetaRatio (hyperbolicSum Unit J) 𝔠 v := by
    simpa [hm] using hc
  refine ⟨c, h_size, fun g ↦ ?_⟩
  let γ : AutChar E := rankTwist 𝔠.character⁻¹ m
  let Φ : Matrix Empty m (LocProd 𝔠.ramifiedPlaces) → ℂ :=
    stdRowDatum (sumEmpty m Empty) 𝔠.semilocalChar 1
  let Ψ : Matrix m m (LocProd 𝔠.ramifiedPlaces) → ℂ := stdColDatum 𝔠.semilocalChar 1
  have h_locally_const : IsLocallyConstant Ψ :=
    (stdColDatum_mem_schwartzBruhat 𝔠.semilocalChar .one).1
  have h_matched : AreMatched SemilocalField.O (sumEmpty m Empty) 𝔠.semilocalChar Φ Ψ :=
    areMatched_stdRowDatum_stdColDatum (sumEmpty m Empty) .one
  have h_identity : thetaIntegral J Z γ 1 (localDatum J Z x Φ 𝔠.readsAt) g =
      c * ∫ h : G E (1 : m → ℤˣ), pairTheta J J γ γ (localDatum J J y Ψ 𝔠.readsAt) (h, g)
        ∂J.quotMeasure :=
    h_exchange Φ Ψ h_locally_const h_matched g
  -- On the zero space the theta kernel only reads `Φ 0`, which is `1`.
  have h_value : Φ 0 = 1 := stdColDatum_one_one 𝔠
  simpa [thetaIntegral, pairTheta_target_zero, Z, h_value] using h_identity

/-- The exchange identity used twice. Let `J` be positive definite of rank `2 k` and `v` a Schwartz
vector for `(H ⊕ J, H ⊕ J)`, with `H` a hyperbolic plane. As `𝔠` runs through the tame characters of
weight `μ`, the square of the equal rank ratio `|I(v)(1)| ^ 2 / L_*(k + 1)` is one number `D`. Here
`I(v)` is the theta integral `thetaLarge` with real part `v` and the function `χ⁻¹(det)` at the
ramified places, `χ = 𝔠.semilocalChar`, and `L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i,
ν)| ^ 2` for `ν = 𝔠.character` and `S = 𝔠.ramifiedPlaces`. -/
lemma exists_equalRankThetaRatio_sq_eq (μ : InfinitePlace E → ℤ) {k : ℕ} (hm : card m = 2 * k)
    (J : Space E m 1)
    {v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))}
    (hv : IsSchwartzVector v) :
    ∃ D : ℝ, ∀ 𝔠 : SplitTameChar E μ, equalRankThetaRatio (hyperbolicSum Unit J) 𝔠 v ^ 2 = D := by
  let ratio (𝔠 : SplitTameChar E μ) : ℝ := equalRankThetaRatio (hyperbolicSum Unit J) 𝔠 v
  let vol : ℝ := (stdSpace E Empty).quotMeasure.real Set.univ
  have : SecondCountableTopology (G E (1 : Empty → ℤˣ)) := inferInstance
  have h_vol : (vol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 measureReal_univ_ne_zero
  obtain ⟨B, y, hy, h_exch₁⟩ := exists_thetaLarge_eq_mul_quotMeasure μ hm J hv
  obtain ⟨C, ξ, h_exch₂⟩ := exists_quotMeasure_mul_eq_mul_integral_pairTheta μ hm J hv hy
  refine ⟨B * C * ‖ξ‖ ^ 2, fun 𝔠 ↦ ?_⟩
  -- Both identities concern the theta kernel of `f`, integrated once over each group.
  let γ : AutChar E := rankTwist 𝔠.character⁻¹ m
  let f : 𝒮 (J.hom J) := localDatum J J y (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt
  obtain ⟨c₁, hc₁, h_target⟩ : ∃ c₁ : ℂ, B * ‖c₁‖ ^ 2 = lValueProdInt 𝔠 k * ratio 𝔠 ∧
      ∀ g : G E 1, thetaLarge J J 𝔠 y (stdColDatum 𝔠.semilocalChar 1) g = c₁ * vol := h_exch₁ 𝔠
  obtain ⟨c₂, hc₂, h_source⟩ : ∃ c₂ : ℂ, C * ‖c₂‖ ^ 2 = lValueProdInt 𝔠 (-k) * ratio 𝔠 ∧
      ∀ g : G E 1, vol * ξ = c₂ * ∫ h, pairTheta J J γ γ f (h, g) ∂J.quotMeasure := h_exch₂ 𝔠
  have h_mean : vol * ξ = c₂ * (c₁ * vol) := eq_mul_of_integral_pairTheta J γ f h_target h_source
  have h_prod : ξ = c₂ * c₁ := mul_left_cancel₀ h_vol (by linear_combination h_mean)
  have h_inverse : lValueProdInt 𝔠 k * lValueProdInt 𝔠 (-k) = 1 := by
    simp [lValueProdInt_natCast, lValueProdInt_neg_natCast, (lValueProd_pos 𝔠 k).ne']
  calc ratio 𝔠 ^ 2 = (lValueProdInt 𝔠 k * ratio 𝔠) * (lValueProdInt 𝔠 (-k) * ratio 𝔠) := by
        rw [mul_mul_mul_comm, h_inverse, one_mul, sq]
    _ = B * C * ‖ξ‖ ^ 2 := by
        simp only [ratio, ← hc₁, ← hc₂, h_prod, norm_mul]
        ring

/-- The value on the first floor. Let `J` be the standard positive definite space of rank `2 k` and
`k ≤ μ` at every infinite place. Some Schwartz vector `v` for `(H ⊕ J, H ⊕ J)` has an equal rank
ratio that is one number `C ≠ 0` for all tame characters of weight `μ`. -/
lemma exists_equalRankThetaRatio_const_ne_zero (μ : InfinitePlace E → ℤ) {k : ℕ}
    (hm : card m = 2 * k) (hμ : ∀ w : InfinitePlace E, k ≤ μ w) :
    ∃ v : PairFock E (Sum.elim (hyperbolicSigns Unit) (1 : m → ℤˣ))
      (Sum.elim (hyperbolicSigns Unit) 1),
      IsSchwartzVector v ∧ ∃ C ≠ (0 : ℝ),
        ∀ 𝔠 : SplitTameChar E μ, equalRankThetaRatio (hyperbolicSum Unit (stdSpace E m)) 𝔠 v =
          C := by
  obtain h_empty | ⟨⟨𝔠₀⟩⟩ := isEmpty_or_nonempty (SplitTameChar E μ)
  · exact ⟨vacVector, isSchwartzVector_vacVector, 1, one_ne_zero, h_empty.elim⟩
  obtain ⟨v, hv, h_ne⟩ := exists_equalRankThetaRatio_ne_zero μ hm hμ 𝔠₀
  -- The ratio of `v` is nonnegative and has constant square, so it is a nonzero constant.
  obtain ⟨D, h_sq⟩ := exists_equalRankThetaRatio_sq_eq μ hm _ hv
  have h_nonneg (𝔠 : SplitTameChar E μ) :
      0 ≤ equalRankThetaRatio (hyperbolicSum Unit (stdSpace E m)) 𝔠 v :=
    div_nonneg (sq_nonneg _) (lValueProdInt_pos 𝔠 _).le
  refine ⟨v, hv, _, h_ne, fun 𝔠 ↦ (sq_eq_sq₀ (h_nonneg 𝔠) (h_nonneg 𝔠₀)).1 ?_⟩
  rw [h_sq, h_sq]

/-- Adding a plane. Let `W` have even rank and let `A` be an adapted splitting `W' = W ⊕ H` with `H`
a hyperbolic plane (its frames are orthonormal at the infinite and integral at the finite places).
Each Schwartz vector `v` for `(W, W)` has a Schwartz vector `v'` for `(W', W')` whose equal rank
ratio is `C` times the ratio `|I(v)(1)| ^ 2 / L_*(rk W / 2)` of `v`. The constant `C > 0` is the
same for all tame characters `𝔠` of weight `μ`. Here `I(v)` is the theta integral `thetaLarge` with
real part `v` and the function `χ⁻¹(det)` at the ramified places, `χ = 𝔠.semilocalChar`, and
`L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2` for `ν = 𝔠.character` and
`S = 𝔠.ramifiedPlaces`. -/
lemma exists_equalRankThetaRatio_add_plane {W : Space E n s} (μ : InfinitePlace E → ℤ)
    {n' : Type} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}
    {W' : Space E n' s'} (A : W'.Splitting W Unit) [IsBaseAdapted A] (h_even : 2 ∣ card n)
    {v : PairFock E s s} (hv : IsSchwartzVector v) :
    ∃ v' : PairFock E s' s', IsSchwartzVector v' ∧ ∃ C > (0 : ℝ), ∀ 𝔠 : SplitTameChar E μ,
      equalRankThetaRatio W' 𝔠 v' = C * equalRankThetaRatio W 𝔠 v := by
  -- Choose `v'` whose cone integral has the theta integrals of `v`. On `W'` the theta integral is
  -- constant, so it equals its constant term.
  obtain ⟨d, hd⟩ : ∃ d : ℕ, card n = 2 * d := exists_eq_mul_right_of_dvd h_even
  have hd' : card n' = 2 * (d + 1) := by simp [A.card_eq, hd, mul_add, add_comm]
  obtain ⟨C, hC, h_plane⟩ := exists_planeConstantTerm_eq_thetaLarge_cone A A (emptySum Empty n')
    (emptySum Empty n) h_even μ (z := d) (by omega)
  obtain ⟨v', hv', h_cone⟩ :=
    exists_thetaLarge_cone_eq A A μ (emptySum Empty n) h_even (z := d + 1) (by positivity) hv
  refine ⟨v', hv', C ^ 2, by positivity, fun 𝔠 ↦ ?_⟩
  obtain ⟨κ, hκ, h_all⟩ := h_plane 𝔠
  have h_term : planeConstantTerm 𝔠 W' A (emptySum Empty n') v' 0 1 1 =
      κ * thetaLarge W W 𝔠 (cone A A μ (d + 1) v')
        (stdRowDatum (emptySum Empty n) 𝔠.semilocalChar 0) 1 :=
    h_all v' hv' 0 nofun 1 1 (.inl rfl)
  have h_const (g : G E s') : thetaLarge W' W' 𝔠 v' (stdColDatum 𝔠.semilocalChar 1) g =
      thetaLarge W' W' 𝔠 v' (stdColDatum 𝔠.semilocalChar 1) 1 :=
    thetaLarge_eq_apply_one_of_even_rank A 𝔠 ⟨d + 1, hd'⟩ hv' g
  -- With no extra rows, `stdRowDatum (emptySum Empty n) 𝔠.semilocalChar 0` unfolds to
  -- `stdColDatum 𝔠.semilocalChar 1`.
  have h_value : thetaLarge W' W' 𝔠 v' (stdColDatum 𝔠.semilocalChar 1) 1 =
      κ * thetaLarge W W 𝔠 v (stdColDatum 𝔠.semilocalChar 1) 1 := calc
    _ = ∫ q, thetaLarge W' W' 𝔠 v' (stdColDatum 𝔠.semilocalChar 1)
          (lineRadical A q * A.levi (Matrix.GeneralLinearGroup.scalar Unit 1, 1))
          ∂radicalMeasure := by
        simp_rw [h_const (_ * _)]
        simp
    _ = κ * thetaLarge W W 𝔠 (cone A A μ (d + 1) v')
          (stdRowDatum (emptySum Empty n) 𝔠.semilocalChar 0) 1 := h_term
    _ = κ * thetaLarge W W 𝔠 v (stdRowDatum (emptySum Empty n) 𝔠.semilocalChar 0) 1 := by
        rw [h_cone]
  have h_sharp : lSharp 𝔠 (d + 1) ≠ 0 := (lSharp_pos 𝔠 (by simp)).ne'
  rw [equalRankThetaRatio, equalRankThetaRatio, h_value, norm_mul, hκ,
    show (card n / 2 : ℤ) = d by omega, show (card n' / 2 : ℤ) = d + 1 by omega, lValueProdInt_succ]
  field_simp

/-- Let `Y` have even rank and let `A` be an adapted splitting `Y = W ⊕ H` with `H` a hyperbolic
plane (its frames are orthonormal at the infinite and integral at the finite places). Let `Y₁` be
any space with the signs of `Y`, `𝔠` a tame character and `v` a Schwartz vector (all Fock moments
finite). Then the equal rank ratio `|I(1)| ^ 2 / L_*(rank / 2)` is the same for `Y₁` and `Y`, where
`I` is the theta integral of `v` and `𝔠.semilocalChar⁻¹(det)` for the pair `(Y₁, Y₁)`, resp.
`(Y, Y)`, and `L_* = lValueProdInt 𝔠` is a product of partial L-values of `𝔠`. -/
lemma equalRankThetaRatio_eq_of_signs_eq {W : Space E n s} {μ : InfinitePlace E → ℤ}
    {n' : Type} [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ}
    {Y : Space E n' s'} (A : Y.Splitting W Unit) [IsBaseAdapted A] (Y₁ : Space E n' s')
    (h_even : 2 ∣ card n') (𝔠 : SplitTameChar E μ) {v : PairFock E s' s'}
    (hv : IsSchwartzVector v) :
    equalRankThetaRatio Y₁ 𝔠 v = equalRankThetaRatio Y 𝔠 v := by
  -- Changing the space moves the point and multiplies by a number of modulus one; the theta
  -- integral of `Y` is constant.
  obtain ⟨γ, hγ⟩ := exists_thetaLarge_thetaSmall_eq_circle_mul Y Y₁ Y Y₁ Y Y
  obtain ⟨⟨u, h_move⟩, -⟩ := hγ 𝔠
  simp [equalRankThetaRatio, h_move, thetaLarge_eq_apply_one_of_even_rank A 𝔠 h_even hv,
    Circle.norm_coe]

/-- The value of the equal rank ratio. Let `rk W = 2 k + 2 q`, where `q` is the number of negative
signs of `W`, and `k ≤ μ` at every infinite place. There are a Schwartz vector (all Fock moments
finite) `v` for `(H ⊕ W, H ⊕ W)`, with `H` a hyperbolic plane, and `C ≠ 0` such that
`|I(v)(1)| ^ 2 / L_*(rk W / 2 + 1) = C` for every tame character `𝔠` of weight `μ`. Here `I(v)` is
the theta integral `thetaLarge` with real part `v` and the function `χ⁻¹(det)` at the ramified
places, `χ = 𝔠.semilocalChar`, and `L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2`
for `ν = 𝔠.character` and `S = 𝔠.ramifiedPlaces`. -/
lemma exists_equalRankThetaRatio_eq_const (W : Space E n s) (μ : InfinitePlace E → ℤ) (k : ℕ)
    (h_rank : card n = 2 * k + 2 * negCount s) (hμ : ∀ w : InfinitePlace E, k ≤ μ w) :
    ∃ v : PairFock E (Sum.elim (hyperbolicSigns Unit) s) (Sum.elim (hyperbolicSigns Unit) s),
      IsSchwartzVector v ∧ ∃ C ≠ (0 : ℝ),
        ∀ 𝔠 : SplitTameChar E μ, equalRankThetaRatio (hyperbolicSum Unit W) 𝔠 v = C := by
  -- The space `H ⊕ W` has the signs of `E ^ (2 k) ⊕ H ^ (q + 1)`: climb from the first floor.
  have h_even : 2 ∣ card ((Unit ⊕ Unit) ⊕ n) := ⟨1 + k + negCount s, by simp +arith [h_rank]⟩
  induction hq : negCount s generalizing n with
  | zero =>
    obtain rfl : s = 1 := funext fun i ↦ (Int.units_eq_one_or (s i)).resolve_right fun h ↦
      (card_eq_zero_iff.1 hq).false ⟨i, h⟩
    obtain ⟨v, hv, C, hC, h_first⟩ :=
      exists_equalRankThetaRatio_const_ne_zero μ (m := n) (by rw [h_rank, hq]; rfl) hμ
    refine ⟨v, hv, C, hC, fun 𝔠 ↦ ?_⟩
    rw [equalRankThetaRatio_eq_of_signs_eq (removePlanes Unit (stdSpace E n)) _ h_even 𝔠 hv,
      h_first]
  | succ q ih =>
    let W₀ := hyperbolicSum (Fin q) (stdSpace E (Fin (2 * k)))
    have h_neg : negCount (Sum.elim (hyperbolicSigns (Fin q)) (1 : Fin (2 * k) → ℤˣ)) = q := by
      simp [negCount_sumElim, negCount_one_and_neg_one]
    have h_even₀ : 2 ∣ card ((Unit ⊕ Unit) ⊕ (Fin q ⊕ Fin q) ⊕ Fin (2 * k)) :=
      ⟨1 + k + q, by simp +arith⟩
    obtain ⟨v, hv, C, hC, h_below⟩ := ih W₀ (by simp +arith [h_neg]) h_even₀ h_neg
    -- Add a plane to `H ⊕ W₀` so that the new space `Y` has the signs of `H ⊕ W`.
    obtain ⟨Y, A, _⟩ : ∃ (Y : Space E ((Unit ⊕ Unit) ⊕ n) (Sum.elim (hyperbolicSigns Unit) s))
        (A : Y.Splitting (hyperbolicSum Unit W₀) Unit), IsBaseAdapted A :=
      exists_isBaseAdapted Unit _ _ (by simp +arith [h_rank, hq])
        (by simp +arith [hq, negCount_sumElim, negCount_one_and_neg_one])
    obtain ⟨v', hv', C', hC', h_up⟩ := exists_equalRankThetaRatio_add_plane μ A h_even₀ hv
    refine ⟨v', hv', C' * C, mul_ne_zero hC'.ne' hC, fun 𝔠 ↦ ?_⟩
    rw [equalRankThetaRatio_eq_of_signs_eq A _ h_even 𝔠 hv', h_up, h_below]

end EqualRankValue

/-!
## The exchange theorem for data modulo an ideal

`New.Exchange.exchange_theorem` exchanges a theta integral over `[U(V)]` for one over `[U(V')]`, for
finite data given by functions on matrices over `O_E / 𝔪`. It is deduced from
`New.Exchange.exchange_of_matches`, the same exchange for data on the completions at the primes of
`𝔪`, and the value `New.Exchange.exists_equalRankThetaRatio_eq_const`.
-/

section ExchangeTheorem

open RingHom Fintype Rows Modulus IsLinearMap

/-- The space character `α.spaceChar p` is the Hecke character `x ↦ α (x / x̄) υ x ^ (-p)`. In even
rank `card N = p + q` those of `α` in rank `p` and of `α'` in rank `q` multiply to the inverse of
the base change `x ↦ ν (x / x̄)` exactly if `α * α' = rankTwist ν⁻¹ N = ν⁻¹ υ ^ (card N / 2)`. -/
lemma spaceChar_mul_spaceChar_eq_iff {E : Type} [Field E] [CMType E] [WeilData E]
    {N : Type} [Fintype N] {α α' ν : AutChar E} {p q : ℕ}
    (h_card : card N = p + q) (h_even : 2 ∣ card N) :
    α.spaceChar p * α'.spaceChar q = ν.baseChange⁻¹ ↔ α * α' = rankTwist ν⁻¹ N := by
  classical
  have h_mul : α.spaceChar p * α'.spaceChar q = (α * α').spaceChar (card N) := by
    rw [h_card, AutChar.spaceChar_mul]
  rw [h_mul, ← map_inv, ← spaceChar_rankTwist h_even]
  simp only [AutChar.spaceChar, mul_left_inj, AutChar.baseChange_injective.eq_iff]

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ}
  (W : Space E n s) (V : Space E a t) (V' : Space E b t')

/-- Let `W`, `V`, `V'` be spaces with coordinates indexed by `n`, `a`, `b`, split by
`σ : b ⊕ a ≃ n`, and let the tame character `𝔠` be ramified exactly at the primes of the modulus
`𝔪`. Let `Φ`, `Ψ` be matched functions over `O_E / 𝔪` for the product `χ` of the residue characters
of `𝔠`: `Φ` is supported on the last rows of `k⁻¹` and `Ψ` on the first columns of `k` (split by
`σ`), for `k` in `GL_n(O_E / 𝔪)` (the subring `⊤`), and there `Φ = χ (det k) * Ψ`. Then there are
functions `Φ'`, `Ψ'` on matrices over the completions at these primes, matched over the local
integers `SemilocalField.O` for `𝔠.semilocalChar`, with `Ψ'` locally constant, that give the same
adelic data as `Φ` for `(W, V)` and `Ψ` for `(V', W)`, whatever the real vector. -/
lemma exists_areMatched_modDatum_eq (σ : b ⊕ a ≃ n) {μ : NumberField.InfinitePlace E → ℤ}
    (𝔪 : Modulus E) (𝔠 : SplitTameChar E μ)
    (h_ramified : (𝔠.ramifiedPlaces : Set (FinPlace E)) = 𝔪.places)
    {Φ : Matrix a n 𝔪.ResidueRing → ℂ} {Ψ : Matrix n b 𝔪.ResidueRing → ℂ}
    (h_matched : AreMatched ⊤ σ (𝔪.charOfTamePart 𝔠.tamePart) Φ Ψ) :
    ∃ (Φ' : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (Ψ' : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
      IsLocallyConstant Ψ' ∧
      AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ' Ψ' ∧
      (∀ x : PairFock E s t, modDatum W V 𝔪 Φ x = localDatum W V x Φ' 𝔠.readsAt) ∧
      ∀ v : PairFock E t' s, modDatum V' W 𝔪 Ψ v = localDatum V' W v Ψ' 𝔠.readsAt := by
  -- `Φ'` and `Ψ'` are the lifts along the reduction `π` from the local integers to `𝔪.ResidueRing`.
  have h_reads : ReadsAt 𝔪.places (evalPlaces 𝔠.ramifiedPlaces) := by
    simpa only [h_ramified] using 𝔠.readsAt
  -- `ρ` is a continuous section of the projection `evalPlaces 𝔠.ramifiedPlaces` to the components
  -- at `𝔪`
  obtain ⟨ρ, hρ_cont, ev_ρ, ρ_ev⟩ := h_reads.exists_section.2
  let ev : Ô E →+* SemilocalField.O := (evalPlaces 𝔠.ramifiedPlaces).restrict _ _ evalPlaces_mem_O
  let sec (y : SemilocalField.O (F := LocProd 𝔠.ramifiedPlaces)) : Ô E :=
    ⟨ρ y, by simpa [← ρ_ev, ev_ρ] using (h_reads.mem_iff (ρ y)).1 (by simp [ev_ρ])⟩
  have h_sec : Function.RightInverse sec ev := fun y ↦ Subtype.ext (ev_ρ y)
  -- reduction modulo `𝔪` only sees these components, so it factors as `π ∘ ev`
  have h_ker : ker ev ≤ ker 𝔪.reduction := fun y hy ↦ by
    rw [mem_ker, ← map_zero 𝔪.reduction]
    exact 𝔪.reduction_congr fun w hw ↦
      congrFun (congrArg Subtype.val hy) ⟨w, h_ramified.ge hw⟩
  let π : SemilocalField.O →+* 𝔪.ResidueRing := ev.liftOfRightInverse sec h_sec ⟨𝔪.reduction, h_ker⟩
  -- `π` is compatible with the residue maps, so it detects units; it is onto since
  -- `𝔪.reduction` is onto
  have π_res (i : 𝔠.ramifiedPlaces) (u : SemilocalField.O) :
      modulusResidue 𝔪 (h_ramified.le i.2) (π u) = residueAt i u :=
    (modulusResidue_reduction 𝔪 (h_ramified.le i.2) (sec u)).trans
      (congrArg (IsLocalRing.residue (LocInt i.val)) (Subtype.ext (congrFun (ev_ρ u) i)))
  have π_local : IsLocalHom π := by
    refine ⟨fun u hu ↦ isUnit_iff_residueAt_ne_zero.2 fun i ↦ ?_⟩
    rw [← π_res]
    exact (hu.map _).ne_zero
  have π_surj : Function.Surjective π :=
    𝔪.reduction_surjective.forall.2 fun y ↦ ⟨ev y, liftOfRightInverse_comp_apply ..⟩
  -- on units both characters are the product of the residue characters `𝔠.tamePart`
  have π_char (u : SemilocalField.O) (hu : IsUnit u) :
      𝔠.semilocalChar u.val = 𝔪.charOfTamePart 𝔠.tamePart (π u) := calc
    _ = ∏ i : 𝔠.ramifiedPlaces, 𝔠.tamePart i (residueAt i u) :=
        𝔠.localChar_apply_of_isUnit _ u hu
    _ = ∏ᶠ i : 𝔠.ramifiedPlaces, 𝔠.tamePart i (modulusResidue 𝔪 (h_ramified.le i.2) (π u)) := by
        simp only [π_res, finprod_eq_prod_of_fintype]
    _ = ∏ᶠ w : 𝔪.places, 𝔠.tamePart w (modulusResidue 𝔪 w.2 (π u)) :=
        finprod_comp_equiv (f := fun w : 𝔪.places ↦ 𝔠.tamePart w (modulusResidue 𝔪 w.2 (π u)))
          (.subtypeEquivRight (Set.ext_iff.1 h_ramified))
  -- lifting from `𝔪.ResidueRing` to adeles is lifting along `π`, then reading the components
  have π_ev (z : 𝔸f E) (hz : evalPlaces 𝔠.ramifiedPlaces z ∈ SemilocalField.O) :
      π ⟨evalPlaces 𝔠.ramifiedPlaces z, hz⟩ = 𝔪.reduction
        ⟨idem 𝔪.places * z, (h_reads.mem_iff z).1 hz⟩ :=
    congrArg 𝔪.reduction (Subtype.ext (ρ_ev z))
  have h_lift {n n' : Type} [Fintype n] [Fintype n'] (Φ : Matrix n' n 𝔪.ResidueRing → ℂ) :
      𝔪.liftFn (Φ ∘ vecToMatrix) = fun y ↦
        liftIntegralFn π Φ (vecToMatrix (evalPlaces 𝔠.ramifiedPlaces ∘ y)) := by
    ext y
    rw [liftFn_apply, liftIntegralFn, mk'_apply]
    have h_int : (∀ i : n' × n, idem 𝔪.places * y i ∈ Ô E) ↔
        ∀ (i : n') (j : n), vecToMatrix (evalPlaces 𝔠.ramifiedPlaces ∘ y) i j ∈
          SemilocalField.O := by
      simp [vecToMatrix, h_reads.mem_iff]
    by_cases h : ∀ i : n' × n, idem 𝔪.places * y i ∈ Ô E
    · rw [dite_eq_left h, dite_eq_left (h_int.1 h)]
      exact congrArg Φ (Matrix.ext fun i j ↦ (π_ev (y (i, j)) (h_int.1 h i j)).symm)
    · rw [dite_eq_right h, dite_eq_right (mt h_int.2 h)]
  have h_locally_const : IsLocallyConstant (liftIntegralFn π Ψ) := by
    have h_schwartz : IsSchwartzBruhat 𝔪.places (𝔪.liftFn (Ψ ∘ vecToMatrix)) :=
      isSchwartzBruhat_liftFn 𝔪 (Ψ ∘ vecToMatrix)
    rw [h_lift] at h_schwartz
    simpa [Function.comp_def, ev_ρ] using
      h_schwartz.locally_constant.comp_continuous (f := fun y ↦ ρ ∘ matrixToVec y)
        (by fun_prop [matrixToVec])
  refine ⟨liftIntegralFn π Φ, liftIntegralFn π Ψ, h_locally_const,
    h_matched.lift_of_reduction π π_local π_surj π_char, fun x ↦ ?_, fun v ↦ ?_⟩
  all_goals
    rw [modDatum, h_lift, ← h_ramified, localDatum]
    rfl

/-- Let `W`, `V`, `V'` have ranks `|n| = |b| + |a|` (split by `σ`), `|a| = |b| + 2e` and `|b|`. Let
`W` have as many negative signs `q` as `V` and `V'` together, with `2q + 2 ≤ |n|`. Let the weights
satisfy `|n| ≤ 2 μ + 2q`, and let `v` be a real Schwartz vector for `(V', W)`. There are `C` and a
Schwartz `x` for `(W, V)` such that every character `ν` of `[U(1)]` of weight `μ` that is tame for
`(𝔪, χ)` (ramified exactly at the primes of `𝔪`, with residue character `χ`) has some `c ≠ 0` with
(a) and (b). (a) `‖c‖²` is `C` times `lValueProd 𝔪.places ν e`, a power of the norm of the primes of
`𝔪` times the product of the squares of the partial L-values `|L^S(z, ν)|` for `z = 1, …, e`, with
`S` the primes of `𝔪`; so `C > 0` as soon as such a `ν` exists. (b) For all matched functions `Φ`,
`Ψ` modulo `𝔪`, the theta integral of `(x, Φ)` over `[U(V)]` is `c` times that of `(v, Ψ)` over
`[U(V')]`, as functions on `U(W)`. The left side has the characters `γ` and `1`, the right side `γ`
and `γ`, with `γ = rankTwist ν⁻¹ n = ν⁻¹ υ ^ (|n| / 2)`. -/
lemma exchange_theorem (σ : b ⊕ a ≃ n) (h_signs : negCount s = negCount t + negCount t') {e : ℕ}
    (h_rank : card a = card b + 2 * e) (h_few_neg : 2 * negCount s + 2 ≤ card n)
    {μ : NumberField.InfinitePlace E → ℤ}
    (hμ : ∀ τ : NumberField.InfinitePlace E, card n ≤ 2 * μ τ + 2 * negCount s)
    {v : Fock.fockSpace (realSigns E (homSigns t' s))} (hv : IsSchwartzVector v) :
    ∃ (C : ℝ) (x : Fock.fockSpace (realSigns E (homSigns s t))),
      IsSchwartzVector x ∧
      ∀ (𝔪 : Modulus E) (ν : AutChar E) (χ : MulChar 𝔪.ResidueRing ℂ), IsTameFor 𝔪 ν μ χ →
        let γ : AutChar E := rankTwist ν⁻¹ n
        ∃ c ≠ (0 : ℂ),
          -- (a) the size of the constant
          ‖c‖ ^ 2 = C * lValueProd 𝔪.places ν e ∧
          -- (b) the exchange of the two theta integrals on matched functions modulo `𝔪`
          ∀ (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (Ψ : Matrix n b 𝔪.ResidueRing → ℂ),
            AreMatched ⊤ σ χ Φ Ψ →
            ∀ g : G E s,
            thetaIntegral W V γ 1 (modDatum W V 𝔪 Φ x) g =
              c *
                ∫ h : G E t', pairTheta V' W γ γ (modDatum V' W 𝔪 Ψ v) (h, g) ∂V'.quotMeasure := by
  -- Lift matched functions modulo `𝔪` to the completions at its primes and apply
  -- `exchange_of_matches`, at a `z` whose equal rank ratio is a nonzero constant.
  have h_card : card n = 2 * card b + 2 * e := by
    rw [← card_congr σ, card_sum, h_rank]
    ring
  have h_weight (w : NumberField.InfinitePlace E) : (card n / 2 - negCount s : ℕ) ≤ μ w := by
    have h_bound : (card n : ℤ) ≤ 2 * μ w + 2 * negCount s := hμ w
    omega
  obtain ⟨z, hz, C₀, hC₀, h_value⟩ :
      ∃ z : PairFock E (Sum.elim (hyperbolicSigns Unit) s) (Sum.elim (hyperbolicSigns Unit) s),
        IsSchwartzVector z ∧ ∃ C₀ ≠ (0 : ℝ),
          ∀ 𝔠 : SplitTameChar E μ, equalRankThetaRatio (hyperbolicSum Unit W) 𝔠 z = C₀ :=
    exists_equalRankThetaRatio_eq_const W μ (card n / 2 - negCount s) (by omega) h_weight
  obtain ⟨C, x, hx, h_core⟩ := exchange_of_matches W V' μ V σ hz hv h_signs (by omega)
  refine ⟨C₀ / C, x, hx, fun 𝔪 ν χ ⟨h_ne, ψ, hν, h_ram, hχ⟩ ↦ ?_⟩
  -- the tame character ramified at the primes of `𝔪`
  have h_places : 𝔪.places.toFinite.toFinset = 𝔪.places := 𝔪.places.toFinite.coe_toFinset
  let 𝔠 : SplitTameChar E μ :=
    { character := ν, tamePart := ψ, hasWeight := hν, ramifiedPlaces := 𝔪.places.toFinite.toFinset
      nonempty := 𝔪.places.toFinite.toFinset_nonempty.2 (Set.nonempty_coe_sort.1 h_ne)
      star_notMem := fun w hw hw' ↦ 𝔪.not_le_star w (h_places.le hw) (h_places.le hw')
      ne_one_iff := by simpa using h_ram
      weight_pos := fun w ↦ by linarith [hμ w] }
  obtain ⟨c, hc, h_exch⟩ := h_core 𝔠
  -- the size of `c`: the right side below is not zero, so neither `C` nor `c` is
  have hL : lValueProdInt 𝔠 e = lValueProd 𝔪.places ν e := by
    rw [lValueProdInt_natCast]
    exact congrArg (fun S : Set (FinPlace E) ↦ lValueProd S ν e) h_places
  replace hc : C * ‖c‖ ^ 2 = lValueProd 𝔪.places ν e * C₀ := by
    rw [hc, show (card a - card n / 2 : ℤ) = e by omega, hL, h_value]
  have hL_ne : lValueProd 𝔪.places ν e ≠ 0 := hL.symm.trans_ne (lValueProdInt_pos 𝔠 e).ne'
  obtain ⟨hC, hc_ne⟩ : C ≠ 0 ∧ c ≠ 0 := by simpa using hc.trans_ne (mul_ne_zero hL_ne hC₀)
  have h_size : ‖c‖ ^ 2 = C₀ / C * lValueProd 𝔪.places ν e := by
    field_simp
    linear_combination hc
  refine ⟨c, hc_ne, h_size, fun Φ Ψ h_matched ↦ ?_⟩
  -- matched functions modulo `𝔪` give the same data as matched functions on the completions
  obtain ⟨Φ', Ψ', h_locally_const, h_matched', hΦ, hΨ⟩ :
      ∃ (Φ' : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ)
        (Ψ' : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
        IsLocallyConstant Ψ' ∧ AreMatched SemilocalField.O σ 𝔠.semilocalChar Φ' Ψ' ∧
        (∀ x, modDatum W V 𝔪 Φ x = localDatum W V x Φ' 𝔠.readsAt) ∧
        ∀ v, modDatum V' W 𝔪 Ψ v = localDatum V' W v Ψ' 𝔠.readsAt :=
    exists_areMatched_modDatum_eq W V V' σ 𝔪 𝔠 h_places (by rwa [hχ] at h_matched)
  rw [hΦ, hΨ]
  exact h_exch Φ' Ψ' h_locally_const h_matched'

/-- Let `W`, `V`, `V'` have ranks `|n| = |b| + |a|` (split by `σ`), `|a| = |b| + 2e`, `|b|`. Let `W`
have as many negative signs `q` as `V` and `V'` together, with `2q + 2 ≤ |n| ≤ 2 μ + 2q`, and let
`v` be a real Schwartz vector for `(V', W)`. There are `C > 0` and a Schwartz vector `x` for
`(W, V)`, chosen before `𝔪` and `ν`, such that every character `ν` of `[U(1)]` of weight `μ` that is
tame for `(𝔪, χ)` has a number `c` as follows. Its size is `‖c‖² = C * lValueProd 𝔪.places ν e ≠ 0`.
For all `α`, `α'` such that the characters `α.spaceChar |a|` of `V` and `α'.spaceChar |b|` of `V'`
have product inverse to the base change `x ↦ ν (x / x̄)`, and all matched functions `Φ`, `Ψ` modulo
`𝔪`, the theta integral of `(x, Φ)` over `[U(V)]` is `c` times that of `(v, Ψ)` over `[U(V')]`, as
functions on `U(W)`. The character of `W` is `rankTwist ν⁻¹ n = ν⁻¹ υ ^ (|n| / 2)`, and `modDatum`
puts a function modulo `𝔪` at the primes of `𝔪` and the vacuum at the other finite places. -/
theorem exchange_identity (σ : b ⊕ a ≃ n) (h_signs : negCount s = negCount t + negCount t')
    {e : ℕ} (h_rank : card a = card b + 2 * e) (h_few_neg : 2 * negCount s + 2 ≤ card n)
    {μ : NumberField.InfinitePlace E → ℤ}
    (hμ : ∀ τ : NumberField.InfinitePlace E, card n ≤ 2 * μ τ + 2 * negCount s)
    {v : PairFock E t' s} (hv : IsSchwartzVector v) :
    ∃ C : ℝ, 0 < C ∧ ∃ x : PairFock E s t, IsSchwartzVector x ∧
      ∀ (𝔪 : Modulus E) (ν : AutChar E) (χ : MulChar 𝔪.ResidueRing ℂ), IsTameFor 𝔪 ν μ χ →
      ∃ c : ℂ,
        ‖c‖ ^ 2 = C * lValueProd 𝔪.places ν e ∧
        C * lValueProd 𝔪.places ν e ≠ 0 ∧
        ∀ α α' : AutChar E,
          α.spaceChar (card a) * α'.spaceChar (card b) = ν.baseChange⁻¹ →
          ∀ (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (Ψ : Matrix n b 𝔪.ResidueRing → ℂ),
            AreMatched ⊤ σ χ Φ Ψ →
            ∀ g : G E s,
              thetaIntegral W V (rankTwist ν⁻¹ n) α (modDatum W V 𝔪 Φ x) g =
                c * ∫ h : G E t',
                  pairTheta V' W α' (rankTwist ν⁻¹ n) (modDatum V' W 𝔪 Ψ v) (h, g)
                  ∂V'.quotMeasure := by
  -- `exchange_theorem` is the case `α = 1`, `α' = rankTwist ν⁻¹ n`; other splitting characters
  -- multiply both sides by the same factor `α (det g)⁻¹`.
  obtain ⟨C, x, hx, h_exch⟩ := exchange_theorem W V V' σ h_signs h_rank h_few_neg hμ hv
  obtain hC | hC := le_or_gt C 0
  · -- If `C ≤ 0` there is no pair `(𝔪, ν)`: `‖c‖ ^ 2 > 0`, but `C` times the `L`-values is `≤ 0`.
    refine ⟨1, one_pos, x, hx, fun 𝔪 ν χ h_tame ↦ ?_⟩
    obtain ⟨c, hc, h_size, -⟩ := h_exch 𝔪 ν χ h_tame
    have h_L : 0 ≤ lValueProd 𝔪.places ν e := by
      unfold lValueProd
      positivity
    nlinarith [norm_pos_iff.mpr hc]
  refine ⟨C, hC, x, hx, fun 𝔪 ν χ h_tame ↦ ?_⟩
  obtain ⟨c, hc, h_size, h_base⟩ := h_exch 𝔪 ν χ h_tame
  refine ⟨c, h_size, by simp [← h_size, hc], fun α α' h_prod Φ Ψ h_matched g ↦ ?_⟩
  set γ : AutChar E := rankTwist ν⁻¹ n
  have h_card : card n = card a + card b := by rw [add_comm, ← card_sum, card_congr σ]
  -- The splitting characters determine `α * α' = γ`.
  have h_char : α * α' = γ :=
    (spaceChar_mul_spaceChar_eq_iff h_card ⟨card b + e, by omega⟩).1 h_prod
  have h_char' : γ * α⁻¹ = α' := by rw [← h_char, mul_inv_cancel_comm]
  -- The twist law on both kernels, with the factor `d = α (det g)⁻¹`.
  let d : ℂ := (α.val g.det : ℂ)⁻¹
  have h_left (h : G E t) : pairTheta W V γ α (modDatum W V 𝔪 Φ x) (g, h) =
      d * pairTheta W V γ 1 (modDatum W V 𝔪 Φ x) (g, h) := by
    simpa using pairTheta_twist W V γ 1 1 α (modDatum W V 𝔪 Φ x) g h
  have h_right (h : G E t') : pairTheta V' W α' γ (modDatum V' W 𝔪 Ψ v) (h, g) =
      d * pairTheta V' W γ γ (modDatum V' W 𝔪 Ψ v) (h, g) := by
    simpa [h_char', circleChar_inv_apply] using
      pairTheta_twist V' W γ γ α⁻¹ 1 (modDatum V' W 𝔪 Ψ v) h g
  calc thetaIntegral W V γ α (modDatum W V 𝔪 Φ x) g
      = d * thetaIntegral W V γ 1 (modDatum W V 𝔪 Φ x) g := by
        simp only [thetaIntegral, h_left, MeasureTheory.integral_const_mul]
    _ = c * ∫ h : G E t', pairTheta V' W α' γ (modDatum V' W 𝔪 Ψ v) (h, g) ∂V'.quotMeasure := by
        simp only [h_base Φ Ψ h_matched g, h_right, MeasureTheory.integral_const_mul, mul_left_comm]

end ExchangeTheorem

end New.Exchange

end

end GrhPort0

-- New.OneLift.ComparisonOperator.DeterminantProducts
section GrhPort1

/-!
# Products of determinants and first-column coordinates under substitution

This file studies polynomials in the entries of variable matrices `x_τ`, one for each `τ : Φ`, with
rows indexed by `N` and columns by `L`. It studies how these polynomials transform under the
two-sided linear substitutions `New.Rows.twoSidedSubst`, `x_τ ↦ c_τᵀ x_τ g_τᵀ`. It treats products
of determinants of constant matrices stacked over `x_τ`. It also treats the coordinates of a
polynomial in its first `p` columns, where `p` is a number of columns.

## Main definitions and results

* `New.Rows.stackedDetProd`, `New.Rows.twoSidedSubst_stackedDetProd`: a product of determinants of
  constant matrices stacked over `x_τ` (`New.Rows.stackedDet`). The substitution sends the product
  for the matrices `M τ k * (g τ)ᵀ` to a scalar multiple of the product for the matrices `M τ k`.
* `New.Rows.firstColsCoord`, `New.Rows.twoSidedSubst_firstColsCoord`: the coordinates of a
  polynomial in its first `p` columns; if the substitution with column matrices
  `fromBlocks 1 0 0 (g τ)` (fixing the first `p` columns) sends `F'` to a multiple of `F`, the
  coordinates of `F'` and `F` are related by the Schur matrix (`New.schur`).

Notions from other files:
* `New.nablaBasis`, `New.schur`: products of minors indexed by families of standard fillings
  (`New.WeylIndexFamily`), and the matrix of a substitution of rows in these polynomials.
-/

noncomputable section

section StackedDeterminants

open Matrix MvPolynomial Finset Fintype

variable {Φ a L N : Type} [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N] [Fintype L]
  [DecidableEq L]

/-- Let `Z` be a complex matrix with rows indexed by `L` and columns by `N`, and let `e` identify
`L` with `a ⊕ N`. There are a matrix `Y` and a constant `γ` such that for all `X` the determinant
of the square matrix `(X | Z)`, with columns ordered by `e`, is `γ * det (Y X)ᵀ`. -/
lemma New.exists_det_fromCols_eq_mul_det (e : L ≃ a ⊕ N) (Z : Matrix L N ℂ) :
    ∃ (Y : Matrix a L ℂ) (γ : ℂ), ∀ X : Matrix L a ℂ,
      ((fromCols X Z).submatrix id e).det = γ * (Y * X)ᵀ.det := by
  -- Choose an invertible `(U₁ | U₂)` with `U₁ᴴ Z = 0` and put `Y = U₁ᴴ`. Then `(U₁ | U₂)ᴴ (X | Z)`
  -- is block triangular; compare determinants.
  let colsZ : N ↪ L := Function.Embedding.inr.trans e.symm.toEmbedding
  obtain ⟨V, -, hV⟩ : ∃ V ∈ intGL L (⊤ : Subring ℂ),
      ∀ i : N, ∀ j ∉ Set.range colsZ, (Zᴴ * (V : Matrix L L ℂ)) i j = 0 :=
    isValuationPair_top.exists_mul_clear_cols Zᴴ colsZ
  let U₁ : Matrix L a ℂ := ((V : Matrix L L ℂ).submatrix id e.symm).toCols₁
  let U₂ : Matrix L N ℂ := ((V : Matrix L L ℂ).submatrix id e.symm).toCols₂
  have hV_eq : (fromCols U₁ U₂).submatrix id e = V := by simp [U₁, U₂]
  have hZU : Zᴴ * U₁ = 0 := Matrix.ext fun i j ↦ hV i (e.symm (.inl j)) (by simp [colsZ])
  have hUZ : U₁ᴴ * Z = 0 := conjTranspose_injective (by simpa using hZU)
  refine ⟨U₁ᴴ, (U₂ᴴ * Z).det / star (V : Matrix L L ℂ).det, fun X ↦ ?_⟩
  have h_block : (V : Matrix L L ℂ)ᴴ * (fromCols X Z).submatrix id e =
      (fromBlocks (U₁ᴴ * X) 0 (U₂ᴴ * X) (U₂ᴴ * Z)).submatrix e e := by
    rw [← hV_eq, ← hUZ, ← fromRows_mul_fromCols, ← conjTranspose_fromCols_eq_fromRows_conjTranspose]
    rfl
  have h_det : star (V : Matrix L L ℂ).det * ((fromCols X Z).submatrix id e).det =
      (U₁ᴴ * X).det * (U₂ᴴ * Z).det := by
    simp [← det_conjTranspose, ← det_mul, h_block]
  rw [det_transpose, div_mul_eq_mul_div, eq_div_iff (star_ne_zero.2 V.det_ne_zero)]
  linear_combination h_det

namespace New.Rows

/-- The substitution `x_τ ↦ c_τᵀ x_τ g_τᵀ` on complex polynomials in the entries of `N × L`
matrices `x_τ`. -/
abbrev twoSidedSubst (c : Φ → Matrix N N ℂ) (g : Φ → Matrix L L ℂ) :
    MvPolynomial (Φ × N × L) ℂ →ₐ[ℂ] MvPolynomial (Φ × N × L) ℂ :=
  aeval (R := ℂ) fun ((τ, a, b) : Φ × N × L) ↦
    ∑ i : N, ∑ j : L, (c τ i a * g τ b j) • X (R := ℂ) (τ, i, j)

/-- Rewrites a polynomial in matrix entries `x_{τ,i,j}` as a polynomial in the first `p` columns,
with coefficients polynomials in the entries of the columns indexed by `L`. -/
def inFirstCols {p : ℕ} :
    MvPolynomial (Φ × N × (Fin p ⊕ L)) ℂ →ₐ[ℂ]
      MatrixPoly ((_ : Φ) × N) (MvPolynomial (Φ × N × L) ℂ) :=
  aeval (R := ℂ) fun ((τ, a, b) : Φ × N × (Fin p ⊕ L)) ↦
    Sum.elim (fun i : Fin p ↦ X ⟨⟨τ, a⟩, i.val⟩) (fun l : L ↦ C (X (τ, a, l))) b

/-- The product over `τ` and `k` of the determinants of `M τ k` stacked over the variable matrix
`x_τ` (`New.Rows.stackedDet`), columns ordered by `e`. -/
def stackedDetProd (e : a ⊕ N ≃ L) [Fintype Φ] {ι : Φ → Type} [∀ τ : Φ, Fintype (ι τ)]
    (M : (τ : Φ) → ι τ → Matrix a L ℂ) : MvPolynomial (Φ × N × L) ℂ :=
  ∏ τ : Φ, ∏ k : ι τ, stackedDet τ (M τ k) e

/-- Write `det (A; x_τ)` for the determinant of a constant matrix `A` stacked over the variable
matrix `x_τ`; `stackedDetProd` is a product of these. Substituting `x_τ ↦ c_τᵀ x_τ g_τᵀ` in the
product of the `det (M τ k * g_τᵀ; x_τ)` gives the product of the `det (M τ k; x_τ)`, each factor
at `τ` multiplied by `det c_τ * det g_τ`. -/
lemma twoSidedSubst_stackedDetProd (e : a ⊕ N ≃ L) [Fintype Φ] {ι : Φ → Type}
    [∀ τ : Φ, Fintype (ι τ)] (M : (τ : Φ) → ι τ → Matrix a L ℂ) (c : Φ → Matrix N N ℂ)
    (g : Φ → Matrix L L ℂ) :
    twoSidedSubst c g (stackedDetProd e fun (τ : Φ) (k : ι τ) ↦ M τ k * (g τ)ᵀ) =
      (∏ τ : Φ, ((c τ).det * (g τ).det) ^ Fintype.card (ι τ)) • stackedDetProd e M := by
  -- It suffices to treat one factor. If `A` is its matrix on the right, the matrix on the left is
  -- `diag(1, c)ᵀ · A · gᵀ`.
  have h_factor (τ : Φ) (B : Matrix a L ℂ) :
      twoSidedSubst c g (stackedDet τ (B * (g τ)ᵀ) e) =
        ((c τ).det * (g τ).det) • stackedDet τ B e := by
    let A : Matrix (a ⊕ N) (a ⊕ N) (MvPolynomial (Φ × N × L) ℂ) :=
      ((B.map C).fromRows (of fun i j ↦ X (τ, i, j))).submatrix id e
    have h_left : twoSidedSubst c g (stackedDet τ (B * (g τ)ᵀ) e) =
        (C.mapMatrix (fromBlocks 1 0 0 (c τ))ᵀ * (A * C.mapMatrix ((g τ).submatrix e e)ᵀ)).det := by
      rw [stackedDet, AlgHom.map_det]
      congr 1
      ext (i | i) j : 2
      · simp [A, Matrix.mul_apply, Matrix.one_apply, ← e.sum_comp]
      · simp [A, Matrix.mul_apply, mul_sum, mul_add, mul_assoc, mul_comm, ← e.sum_comp, ← C_mul']
    simp only [h_left, det_mul, ← RingHom.map_det]
    simp [stackedDet, A, ← C_mul', mul_comm, mul_left_comm, mul_assoc]
  simp only [stackedDetProd, map_prod, h_factor, prod_smul, prod_const, card_univ]

/-- The coordinate `l` of `F` in the first `p` columns: regard `F` as a polynomial in these
columns (`New.Rows.inFirstCols`), pair it with the basis polynomial `l` of weight `κ` (a product of
minors, `nablaBasis`) by the form `⟨P, Q⟩ = P(∂) Q (0)` (`fockPairing`) and divide by the hook
number. This is the integer `⟨f, f⟩` for the product `f` of the leading principal minors with
exponents `κ`, at the ranks `rankAt (fun _ ↦ N) τ = card N`. The result is a polynomial in the
entries of the columns `L`. If `F` is the polynomial (`toPoly`) of a vector `ζ (z)` of the Weyl
module of weight `κ`, with `z` the columns `L`, these are the coordinates of `ζ (z)`. -/
def firstColsCoord {p : ℕ} [Fintype Φ] (κ : Φ → ℕ → ℕ) (F : MvPolynomial (Φ × N × (Fin p ⊕ L)) ℂ)
    (l : WeylIndexFamily (fun _ : Φ ↦ N) κ) : MvPolynomial (Φ × N × L) ℂ :=
  (hookNumber κ (rankAt fun _ : Φ ↦ N) : ℂ)⁻¹ •
    fockPairing (MvPolynomial (Φ × N × L) ℂ) (inFirstCols F)
      (nablaBasis (MvPolynomial (Φ × N × L) ℂ) (fun _ : Φ ↦ N) κ l)

omit [DecidableEq L] in
/-- Let `F`, `F'` be polynomials in the entries of matrices `x_τ` with columns `Fin p ⊕ L`, and
suppose that the substitution `x_τ ↦ c_τᵀ x_τ diag(1, g_τ)ᵀ` (`twoSidedSubst`) sends `F'` to
`s • F`. Let `b_l` be the products of minors of weight `κ` in the first `p` columns (`nablaBasis`),
indexed by families `l` of standard fillings. The coordinate `firstColsCoord κ F l` is the Fock
pairing of `F` with `b_l` in these columns, divided by the hook number; it is a polynomial in the
entries `z_τ` of the columns `L`. The Schur matrix is given by
`b_l (c y) = ∑ l', schur κ c l l' * b_l' (y)`. Then the combination of the coordinates of `F'` by
its row `l` goes to `s` times the coordinate `l` of `F` under `z_τ ↦ c_τᵀ z_τ g_τᵀ`. -/
lemma twoSidedSubst_firstColsCoord {p : ℕ} [Fintype Φ] (c : Φ → Matrix N N ℂ)
    (g : Φ → Matrix L L ℂ) [DecidableEq Φ] {F F' : MvPolynomial (Φ × N × (Fin p ⊕ L)) ℂ}
    {s : ℂ} (h_subst : twoSidedSubst c (fun τ : Φ ↦ fromBlocks 1 0 0 (g τ)) F' = s • F)
    (κ : Φ → ℕ → ℕ) (l : WeylIndexFamily (fun _ : Φ ↦ N) κ) :
    twoSidedSubst c g
        (∑ l' : WeylIndexFamily (fun _ : Φ ↦ N) κ, schur κ c l l' • firstColsCoord κ F' l') =
      s • firstColsCoord κ F l := by
  -- Take coordinates in `h_subst`. Under `inFirstCols` the substitution by `(c, diag(1, g))` splits
  -- into `twoSidedSubst c g` on the coefficients and `rowSubst cᵀ` on the first columns; the
  -- adjoint of the latter is `rowSubst c` (`fockPairing_rowSubst`), which acts on the basis by the
  -- Schur matrix (`sum_schur_smul_nablaBasis`).
  let R : Type := MvPolynomial (Φ × N × L) ℂ
  let φ : R →+* R := twoSidedSubst c g
  have h_split : (inFirstCols (p := p)).comp (twoSidedSubst c fun τ ↦ fromBlocks 1 0 0 (g τ)) =
      ((rowSubst fun τ ↦ ((c τ).map C)ᵀ).restrictScalars ℂ).comp
        ((mapAlgHom (twoSidedSubst c g)).comp inFirstCols) :=
    algHom_ext <| by simp [inFirstCols, rowSubst, ← C_mul', Matrix.one_apply]
  let v : WeylIndexFamily (fun _ : Φ ↦ N) κ → MatrixPoly ((_ : Φ) × N) R := nablaBasis R _ κ
  -- `φ` passes through the pairing with a basis vector, since it fixes that vector.
  have h_pass (l' : WeylIndexFamily (fun _ : Φ ↦ N) κ) (G : MatrixPoly ((_ : Φ) × N) R) :
      twoSidedSubst c g (fockPairing R G (v l')) = fockPairing R (map φ G) (v l') := by
    simpa [φ, v] using map_fockPairing φ G (v l')
  have h_schur : rowSubst (fun τ ↦ (c τ).map C) (v l) = ∑ l', (C (schur κ c l l') : R) • v l' := by
    simp [R, v, ← sum_schur_smul_nablaBasis, detPow, schur_map]
  have h_adjoint : fockPairing R (inFirstCols (s • F)) (v l) =
      ∑ l', schur κ c l l' • fockPairing R (map φ (inFirstCols F')) (v l') := by
    rw [← h_subst, ← inFirstCols.comp_apply, h_split]
    simp [φ, R, fockPairing_rowSubst, h_schur, C_mul']
  have h_smul : s • firstColsCoord κ F l = firstColsCoord κ (s • F) l := by
    simp [firstColsCoord, smul_comm s]
  rw [h_smul, firstColsCoord, h_adjoint]
  simp only [firstColsCoord, map_sum, map_smul, h_pass, smul_sum, smul_comm (schur ..), R, v]

end New.Rows

end StackedDeterminants

end

end GrhPort1

-- New.OneLift.ComparisonOperator.OneExchange
section GrhPort2

/-!
# One exchange, and class sums at the level of a row stabilizer

The exchange identity compares class sums of theta kernels on a definite space `E^n` with integrals
over `[U(V')]`. For `W = E^b ⊕ W'` and an invariant datum it confines the twist to the kernel of
`(V', E^b)`, two spaces of equal rank. (`E^b` is the standard definite space with basis indexed by
`b`.) If `F` is invariant under a row stabilizer, the datum is a product for `z` in the stabilizer,
and the class sum at full level unfolds to the class sum of this product at the level of the
stabilizer.

## Main definitions and results

* `New.Rows.rowStabilizer`: the invertible A with the columns of 1 off e and w · φ(A) = w.
* `New.Rows.columnDatum`: the factor that depends only on the columns e.
* `New.Rows.columnDatum_mul_ite_eq_ite_mem_rowStabilizer`: for F left invariant under
  `New.Rows.rowStabilizer`, the function χ(det z) F(z⁻¹ y), cut down to z in the stabilizer, is a
  product.
* `New.Rows.integrable_and_mul_stdClassSum_eq_integral_mul`: from the exchange identity for matched
  data on `E^b ⊕ W'`, with the constant `c`: for an invariant datum `Ψ'`, `c` times the class sum
  of the kernel of `χ (det x'') Ψ' (x''⁻¹ x')` is the integral of the kernel of `(V', E^b)` with
  datum `χ ∘ det` times the kernel of `(V', W')` with datum `Ψ'`.
  `New.Rows.mul_stdClassSum_eq_integral_mul_modKernel` sums this over the classes of `U(E^b)`.
* `New.Rows.stdClassSum_rowStabilizer_eq`: a class sum at full level equals a class sum at the level
  of a row stabilizer, with a datum supported on matrices of a special shape.

Notions from other files:
* `New.AutChar`: an automorphic circle-valued character of U(1)(𝔸). `HasWeight` e ψ gives its
  exponents e at the infinite places and its tame parts ψ at the finite places.
* `New.modKernelStdSpace` W α β 𝔪 Ψ P g h: the theta kernel of the pair of W and the standard
  definite space, with the twisting characters α and β, the datum Ψ modulo 𝔪 and the polynomial P,
  at the adelic point g and at the point with real part 1 and finite part h.
* `New.stdLevel`: the level K₀, the stabilizer of the standard lattice.
* `New.Fock.polyVector` ε P: the Fock vector P(ζ(x)) exp(-|x|²/2), where ζ conjugates the
  coordinates of positive sign. For a pair with signs s and t, `homSigns` s t gives the products of
  the signs as those of the coordinates, and `realSigns` repeats them at every infinite place.
* `New.Modulus`: a modulus, a nonzero ideal 𝔪 of O_E prime to its complex conjugate, that is, never
  divisible by both w and w̄; `New.Modulus.ResidueRing` is the residue ring O_E/𝔪.
* `New.Exchange.IsTameFor`: `IsTameFor 𝔪 ν e χ` says that 𝔪 ≠ (1), that ν has weight e and that its
  tame part is ramified exactly at the places dividing 𝔪 and gives the character χ modulo 𝔪.
* `New.Rows.liftMod`: a chosen lift of g ∈ GL_n(O_E/𝔪) to K₀, with component 1 outside the places
  dividing 𝔪 and their conjugates.
* `New.Space` E n s: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸)
  with xᴴJx equal to diag(s) at the infinite places and 1 at the finite places.
* `New.G` E s: the adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places; `New.Gf` E n is G_f.

## Relation to the literature

See `New.OneLift.ComparisonOperator.FirstFactors`, `New.OneLift.ComparisonOperator.GluingMaps`
and `New.Determinant.Exchange.ExplicitMatching` for related work.
-/

noncomputable section

/-!
## The function χ(det z) F(z⁻¹ y) on a row stabilizer as a product

`New.inclMatrix R e` is the N × r matrix whose column j is the unit vector e j.
-/

section RowStabilizer

open Matrix MulAction

namespace New.Rows

variable {R S r a c N : Type} [CommRing R] [CommRing S] [Fintype r] [DecidableEq r] [Fintype N]
  [DecidableEq N]

/-- The columns of the square matrix z outside the image of e are those of the identity matrix. -/
abbrev FixesColsOff (e : r ↪ N) (z : Matrix N N R) : Prop :=
  z * (1 - inclMatrix R e * (inclMatrix R e)ᵀ) = 1 - inclMatrix R e * (inclMatrix R e)ᵀ

/-- The subgroup of the A in GL_N(R) such that (a) the columns of A outside the image of e are those
of 1, and (b) w · φ(A) = w. Condition (a) says that A fixes the projection
`1 - inclMatrix R e * (inclMatrix R e)ᵀ` under left multiplication. Condition (b) says that φ(A)
fixes w under right multiplication, hence the passage through the opposite group. -/
def rowStabilizer (φ : R →+* S) (w : Matrix c N S) (e : r ↪ N) : Subgroup (GL N R) :=
  -- the set is the intersection of two stabilizers, for left and for right multiplication
  Subgroup.copy (s := {A : GL N R | FixesColsOff e A.1 ∧ w * A.1.map φ = w})
    (stabilizer (GL N R) (1 - inclMatrix R e * (inclMatrix R e)ᵀ) ⊓
      ((stabilizer (Matrix N N S)ᵐᵒᵖˣ w.row).comap Units.opEquiv.symm.toMonoidHom).unop.comap
        (GeneralLinearGroup.map φ))
    rfl

open scoped Classical in
/-- The function of an N×r matrix σ equal to χ(det of the rows e of σ) if
`w * σ.map φ = w * inclMatrix S e`, and 0 otherwise. -/
def columnDatum (χ : MulChar R ℂ) (φ : R →+* S) (w : Matrix c N S) (e : r ↪ N)
    (σ : Matrix N r R) : ℂ :=
  if w * map σ φ = w * inclMatrix S e then χ (submatrix σ e id).det else 0

open scoped Classical in
/-- Let H = `rowStabilizer φ w e` be the group of the invertible A that have the columns of 1 off
the image of e and satisfy w · φ(A) = w, let F be left invariant under H, and let z be an N × N
matrix. Then `columnDatum` of the columns e of z, times F(y) if z has the columns of 1 off e and 0
otherwise, equals χ(det z) F(z⁻¹ y) if z lies in H, and 0 otherwise. -/
lemma columnDatum_mul_ite_eq_ite_mem_rowStabilizer (χ : MulChar R ℂ) (φ : R →+* S)
    (w : Matrix c N S) (e : r ↪ N) {F : Matrix N a R → ℂ}
    (hF : ∀ A ∈ rowStabilizer φ w e, ∀ y : Matrix N a R, F (A.val * y) = F y) (y : Matrix N a R)
    (z : Matrix N N R) :
    columnDatum χ φ w e (z.submatrix id e) * (if FixesColsOff e z then F y else 0) =
      if ∃ Z ∈ rowStabilizer φ w e, Z.val = z then χ z.det * F (z⁻¹ * y) else 0 := by
  -- On a matrix with the columns of `1` off `e`, the datum `columnDatum` can be read on the whole
  -- matrix.
  have h_datum (hz : FixesColsOff e z) :
      columnDatum χ φ w e (z.submatrix id e) = if w * z.map φ = w then χ z.det else 0 := by
    obtain ⟨u, rfl⟩ : ∃ u : Matrix N r R, z = 1 + u * (inclMatrix R e)ᵀ :=
      ⟨(z - 1) * inclMatrix R e, by
        linear_combination (norm := noncomm_ring [Matrix.mul_assoc]) hz⟩
    -- For `z = 1 + u * (inclMatrix R e)ᵀ`: the columns `e` and their minor on the rows `e`.
    have h_cols : (1 + u * (inclMatrix R e)ᵀ).submatrix id e = inclMatrix R e + u := by
      simp [← mul_inclMatrix, Matrix.add_mul, Matrix.mul_assoc, inclMatrix_transpose_mul_self]
    have h_det : ((inclMatrix R e + u).submatrix e id).det = (1 + u * (inclMatrix R e)ᵀ).det := by
      rw [← inclMatrix_transpose_mul, Matrix.mul_add, inclMatrix_transpose_mul_self,
        det_one_add_mul_comm]
    -- Both conditions on `w` say `w * u.map φ = 0`, as `(inclMatrix S e)ᵀ` cancels on the right.
    have h_w_cols : w * (inclMatrix R e + u).map φ = w * inclMatrix S e ↔ w * u.map φ = 0 := by
      simp [Matrix.map_add, map_inclMatrix, Matrix.mul_add]
    have h_w_all : w * (1 + u * (inclMatrix R e)ᵀ).map φ = w ↔ w * u.map φ = 0 := by
      simp [Matrix.map_add, map_inclMatrix, Matrix.mul_add, transpose_map, ← w.mul_assoc,
        (mul_left_injective_of_inv _ _ (inclMatrix_transpose_mul_self e)).eq_iff'
          (Matrix.zero_mul _)]
    simp only [columnDatum, h_cols, h_det, h_w_cols, h_w_all]
  have h_mem (Z : GL N R) :
      Z ∈ rowStabilizer φ w e ↔ FixesColsOff e Z.1 ∧ w * Z.1.map φ = w := .rfl
  split_ifs with h_fixes hz hz
  · obtain ⟨Z, hZ, rfl⟩ := hz
    have hF_inv : F (Z.val⁻¹ * y) = F y := by simpa [coe_units_inv] using hF Z⁻¹ (inv_mem hZ) y
    rw [h_datum h_fixes, ite_eq_left ((h_mem Z).1 hZ).right, hF_inv]
  · -- If `z` satisfies both conditions without being in the group, it is not invertible.
    have h_det (h_rows : w * z.map φ = w) : χ z.det = 0 := χ.map_nonunit fun h_unit ↦ by
      obtain ⟨Z, rfl⟩ := (isUnit_iff_isUnit_det z).2 h_unit
      exact hz ⟨Z, (h_mem Z).2 ⟨h_fixes, h_rows⟩, rfl⟩
    simp +contextual [h_datum h_fixes, h_det]
  · obtain ⟨Z, hZ, rfl⟩ := hz
    exact absurd ((h_mem Z).1 hZ).left h_fixes
  · exact mul_zero _

end New.Rows

end RowStabilizer

/-!
## Rapid decay of kernels, one exchange, and class sums at row stabilizers

`New.modKernel S T a b 𝔪 Ψ P` is the theta kernel of the pair `(S, T)` for a function `Ψ` on
matrices modulo `𝔪` and a polynomial `P`; `New.stdClassSum K` is the class sum of level `K` on the
standard definite space `stdSpace`.
-/

namespace New.Rows

open NumberField Matrix Finset MeasureTheory Ideal.Quotient Exchange Subgroup IsLevel Fock Space

variable {E n b : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype b]
  [DecidableEq b]

/-- Let `S` and `V` be hermitian spaces with signs `s` and `t` at the infinite places. If some place
divides the modulus `𝔪` and the function `Ψ` on matrices modulo `𝔪` is supported on matrices with a
left inverse, the theta kernel `modKernel` of `(S, V)` for `Ψ`, the polynomial `P` and the twisting
characters `a`, `β` has rapid decay in the adelic point `g` of `U(S)`: its product with any power of
the height is bounded. -/
lemma isRapid_modKernel {s : n → ℤˣ} {t : b → ℤˣ} {𝔪 : Modulus E} (S : Space E n s)
    (V : Space E b t) (a β : AutChar E) (h𝔪 : Nonempty 𝔪.places)
    {Ψ : Matrix b n 𝔪.ResidueRing → ℂ}
    (hΨ : ∀ y : Matrix b n 𝔪.ResidueRing, Ψ y ≠ 0 → HasLeftInv y)
    (P : MvPolynomial (NumberField.InfinitePlace E × b × n) ℂ) (h : G E t) :
    S.IsRapid fun g : G E s ↦ modKernel S V a β 𝔪 Ψ P g h := by
  intro M
  -- `decay`: |θ(g, h)| ht(g)^M ≤ C · (N-th moment of the Fock vector) · ht(h)^B, for all `g`
  obtain ⟨B, N, C, decay⟩ := pairTheta_modDatum_decay S V a β h𝔪 hΨ M
  exact ⟨_, fun g ↦ decay _ h g (Fock.fockMoment_polyVector_ne_top N P)⟩

/-- A matrix `y` with rows indexed by `m ⊕ k` whose top block `y.toRows₁` (the rows in `m`) has unit
determinant has a left inverse (`HasLeftInv`), namely `(y.toRows₁⁻¹ 0)`. -/
lemma hasLeftInv_of_isUnit_det_toRows₁ {R m k : Type} [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {y : Matrix (m ⊕ k) m R} (hy : IsUnit y.toRows₁.det) :
    HasLeftInv y := by
  refine ⟨fromCols y.toRows₁⁻¹ 0, ?_⟩
  rw [← y.fromRows_toRows, fromCols_mul_fromRows]
  simp [hy]

omit [WeilData E] in
/-- Let `Ψ'` be a function on matrices modulo `𝔪` that is invariant under right multiplication by
invertible matrices. Then the functions `Φ x = χ (det x'') Ψ' (x''⁻¹ x')` of `x = (x' x'')` and
`Ψ y = χ (det y') Ψ' (y'')` of `y = (y'; y'')` are matched for `χ⁻¹` (`AreMatched`). -/
lemma areMatched_det_mul {𝔪 : Modulus E} (χ : MulChar 𝔪.ResidueRing ℂ)
    {Ψ' : Matrix n b 𝔪.ResidueRing → ℂ}
    (hΨ' : ∀ (y : Matrix n b 𝔪.ResidueRing) (γ : GL b 𝔪.ResidueRing), Ψ' (y * γ.1) = Ψ' y) :
    AreMatched ⊤ (.refl (b ⊕ n)) χ⁻¹
      (fun x : Matrix n (b ⊕ n) 𝔪.ResidueRing ↦ χ x.toCols₂.det * Ψ' (x.toCols₂⁻¹ * x.toCols₁))
      (fun y : Matrix (b ⊕ n) b 𝔪.ResidueRing ↦ χ y.toRows₁.det * Ψ' y.toRows₂) := by
  -- `areMatched_block` gives the matched function `χ (det y') Ψ' (-y'' y'⁻¹)`, and the invariance
  -- of `Ψ'` removes the factor `-y'⁻¹`.
  have h_row : (fun x : Matrix n (b ⊕ n) 𝔪.ResidueRing ↦
      χ x.toCols₂.det * Ψ' (x.toCols₂⁻¹ * x.toCols₁)) = blockRowDatum (.refl (b ⊕ n)) χ⁻¹ Ψ' := by
    simp [funext_iff, blockRowDatum]
  have h_col : (fun y : Matrix (b ⊕ n) b 𝔪.ResidueRing ↦ χ y.toRows₁.det * Ψ' y.toRows₂) =
      blockColDatum (.refl (b ⊕ n)) χ⁻¹ Ψ' := funext fun y ↦ by
    by_cases hy : IsUnit y.toRows₁.det
    · rw [← hΨ' _ (-(GeneralLinearGroup.mk'' _ hy)⁻¹)]
      simp [blockColDatum]
    · simp [blockColDatum, χ.map_nonunit hy]
  rw [h_row, h_col]
  exact areMatched_block (.refl (b ⊕ n)) χ⁻¹ Ψ'

/-- One exchange. Let `V'` and `W'` be hermitian spaces with bases indexed by `b` and `n` and signs
`t` and `s` at the infinite places, with adelic unitary groups `G E t` and `G E s`. Let `E^b` be the
standard definite space (`stdSpace`), `W = E^b ⊕ W'`, and let `.sum ((1, h'), g)` be the point of
`U(W)` with blocks `h'` and `g`. Let `𝔪 ≠ (1)` be a modulus and `χ` a character of `𝒪 / 𝔪`. For a
function `Φ` on matrices modulo `𝔪`, `K Φ` is a function on the finite points of `U(E^n)`. We assume
the exchange identity: for matched `Φ`, `Ψ` (`AreMatched`), `c` times the class sum of `K Φ` at full
level is the integral over the automorphic quotient of `U(V')` of the theta kernel of `(V', W)` with
datum `Ψ` and the polynomial `P` in the variables of `W'`. Let `Ψ'` be invariant under right
multiplication by `GL_b (𝒪 / 𝔪)`. Then the product of the kernel of `(V', E^b)` at `h'` and the
kernel of `(V', W')` at `g` is integrable, and its integral is `c` times the class sum of `K Φ` for
`Φ (x' x'') = χ (det x'') Ψ' (x''⁻¹ x')`. -/
lemma integrable_and_mul_stdClassSum_eq_integral_mul {s : n → ℤˣ} {t : b → ℤˣ} {𝔪 : Modulus E}
    (V' : Space E b t) (W' : Space E n s) {a β β' : AutChar E}
    (h𝔪 : Nonempty 𝔪.places) (χ : MulChar 𝔪.ResidueRing ℂ) {Ψ' : Matrix n b 𝔪.ResidueRing → ℂ}
    (hΨ' : ∀ (y : Matrix n b 𝔪.ResidueRing) (γ : GL b 𝔪.ResidueRing), Ψ' (y * γ.1) = Ψ' y)
    {P : MvPolynomial (InfinitePlace E × n × b) ℂ} {h' : Gf E b} {g : G E s}
    {K : (Matrix n (b ⊕ n) 𝔪.ResidueRing → ℂ) → Gf E n → ℂ} {c : ℂ}
    (h_exchange : ∀ (Φ : Matrix n (b ⊕ n) 𝔪.ResidueRing → ℂ)
      (Ψ : Matrix (b ⊕ n) b 𝔪.ResidueRing → ℂ),
      AreMatched ⊤ (.refl (b ⊕ n)) χ⁻¹ Φ Ψ →
      c * stdClassSum (stdLevel E n) (K Φ) =
        ∫ x : G E t, modKernel V' ((stdSpace E b).sum W') a (β * β') 𝔪 Ψ
          (renameRowsCols .inr id P) x (.sum ((1, h'), g)) ∂V'.quotMeasure) :
    Integrable (fun x : G E t ↦
      modKernelStdSpace V' a β 𝔪 (fun y : Matrix b b 𝔪.ResidueRing ↦ χ y.det) 1 x h' *
      modKernel V' W' a β' 𝔪 Ψ' P x g) V'.quotMeasure ∧
    c * stdClassSum (stdLevel E n)
      (K fun x : Matrix n (b ⊕ n) 𝔪.ResidueRing ↦ χ x.toCols₂.det * Ψ' (x.toCols₂⁻¹ * x.toCols₁)) =
      ∫ x : G E t, modKernelStdSpace V' a β 𝔪 (fun y : Matrix b b 𝔪.ResidueRing ↦ χ y.det) 1 x h' *
        modKernel V' W' a β' 𝔪 Ψ' P x g ∂V'.quotMeasure := by
  -- The function matched with `χ (det x'') Ψ' (x''⁻¹ x')` is the product `χ (det y') Ψ' (y'')`, so
  -- its kernel factors along `E^b ⊕ W'`.
  let Ψ (y : Matrix (b ⊕ n) b 𝔪.ResidueRing) : ℂ := χ y.toRows₁.det * Ψ' y.toRows₂
  have h_factor : (fun x ↦ modKernel V' ((stdSpace E b).sum W') a (β * β') 𝔪 Ψ
      (renameRowsCols .inr id P) x (.sum ((1, h'), g))) = fun x : G E t ↦
      modKernelStdSpace V' a β 𝔪 (fun y ↦ χ y.det) 1 x h' * modKernel V' W' a β' 𝔪 Ψ' P x g := by
    simp [Ψ, ← modKernel_sum_right]
  -- The integral converges, as `y'` is invertible on the support.
  have Ψ_supp (y : Matrix (b ⊕ n) b 𝔪.ResidueRing) (hy : Ψ y ≠ 0) : HasLeftInv y :=
    hasLeftInv_of_isUnit_det_toRows₁ (χ.apply_ne_zero_iff.1 (left_ne_zero_of_mul hy))
  rw [← h_factor]
  exact ⟨(isRapid_modKernel V' _ a (β * β') h𝔪 Ψ_supp _ _).integrable (by fun_prop [modKernel]),
    h_exchange _ Ψ (areMatched_det_mul χ hΨ')⟩

/-- One exchange, summed over the classes of `U(E^b)`. Let `V'` and `W'` be hermitian spaces with
bases indexed by `b` and `n` and signs `t` and `s` at the infinite places, with adelic unitary
groups `G E t` and `G E s`; let `E^b` be the standard definite space, `𝔪 ≠ (1)` a modulus and `χ` a
character of `𝒪 / 𝔪`. Suppose that `c₀` times the class sum over the finite points `h'` of `U(E^b)`
of `coef h'` times the theta kernel of `(V', E^b)` at `(x, h')` is `F x`. Suppose that the functions
`K Φ h'` on the finite points of `U(E^n)` satisfy the exchange identity: for matched data `Φ`, `Ψ`
modulo `𝔪` (`AreMatched`), `c` times the class sum of `K Φ h'` is the integral over the automorphic
quotient of `U(V')` of the kernel of `(V', E^b ⊕ W')` with datum `Ψ` and the polynomial `P` in the
variables of `W'`, at the point `.sum ((1, h'), g)` with blocks `h'` (real part `1`) and `g`. Let
`Ψ'` be invariant under right multiplication by `GL_b (𝒪 / 𝔪)`. Then `c c₀` times the class sum over
`h'` of `coef h'` times the class sum of `K Φ h'`, for `Φ (x' x'') = χ (det x'') Ψ' (x''⁻¹ x')`, is
the integral of `F` times the kernel of `(V', W')` at `g` with datum `Ψ'` and polynomial `P`. -/
lemma mul_stdClassSum_eq_integral_mul_modKernel {s : n → ℤˣ} {t : b → ℤˣ} {𝔪 : Modulus E}
    (V' : Space E b t) (W' : Space E n s) {a β β' : AutChar E}
    (h𝔪 : Nonempty 𝔪.places) {χ : MulChar 𝔪.ResidueRing ℂ} {coef : Gf E b → ℂ} {F : G E t → ℂ}
    {c₀ : ℂ} (hF : ∀ x : G E t, c₀ * stdClassSum (stdLevel E b) (fun h' : Gf E b ↦ coef h' *
      modKernelStdSpace V' a β 𝔪 (fun y : Matrix b b 𝔪.ResidueRing ↦ χ y.det) 1 x h') = F x)
    {Ψ' : Matrix n b 𝔪.ResidueRing → ℂ}
    (hΨ' : ∀ (y : Matrix n b 𝔪.ResidueRing) (γ : GL b 𝔪.ResidueRing), Ψ' (y * γ.1) = Ψ' y)
    {P : MvPolynomial (InfinitePlace E × n × b) ℂ} {g : G E s}
    {K : (Matrix n (b ⊕ n) 𝔪.ResidueRing → ℂ) → Gf E b → Gf E n → ℂ} {c : ℂ}
    (h_exchange : ∀ (Φ : Matrix n (b ⊕ n) 𝔪.ResidueRing → ℂ)
      (Ψ : Matrix (b ⊕ n) b 𝔪.ResidueRing → ℂ),
      AreMatched ⊤ (.refl (b ⊕ n)) χ⁻¹ Φ Ψ → ∀ h' : Gf E b,
      c * stdClassSum (stdLevel E n) (K Φ h') =
        ∫ x : G E t, modKernel V' ((stdSpace E b).sum W') a (β * β') 𝔪 Ψ
          (renameRowsCols .inr id P) x (.sum ((1, h'), g)) ∂V'.quotMeasure) :
    c * c₀ * stdClassSum (stdLevel E b) (fun h' : Gf E b ↦ coef h' * stdClassSum (stdLevel E n) (K
        (fun x : Matrix n (b ⊕ n) 𝔪.ResidueRing ↦ χ x.toCols₂.det * Ψ' (x.toCols₂⁻¹ * x.toCols₁))
          h')) =
      ∫ x : G E t, F x * modKernel V' W' a β' 𝔪 Ψ' P x g ∂V'.quotMeasure := by
  let θ (h' : Gf E b) (x : G E t) : ℂ :=
    modKernelStdSpace V' a β 𝔪 (fun y ↦ χ y.det) 1 x h' * modKernel V' W' a β' 𝔪 Ψ' P x g
  have h_one (h' : Gf E b) : Integrable (θ h') V'.quotMeasure ∧
      c * stdClassSum (stdLevel E n) (K (fun x : Matrix n (b ⊕ n) 𝔪.ResidueRing ↦
        χ x.toCols₂.det * Ψ' (x.toCols₂⁻¹ * x.toCols₁)) h') = ∫ x, θ h' x ∂V'.quotMeasure :=
    integrable_and_mul_stdClassSum_eq_integral_mul V' W' h𝔪 χ hΨ' (K := (K · h')) fun Φ Ψ hΦΨ ↦
      h_exchange Φ Ψ hΦΨ h'
  have h_mul (x : G E t) : F x * modKernel V' W' a β' 𝔪 Ψ' P x g =
      c₀ * stdClassSum (stdLevel E b) fun h' ↦ coef h' * θ h' x := by
    -- `finsum_eq_sum_of_fintype` must act first, before the summand is rewritten.
    simp [← hF, θ, classSum, ↓finsum_eq_sum_of_fintype, sum_mul, mul_assoc]
  -- The class sum is finite, so it commutes with the integral.
  have h_comm : ∫ x, stdClassSum (stdLevel E b) (fun h' ↦ coef h' * θ h' x) ∂V'.quotMeasure =
      stdClassSum (stdLevel E b) fun h' ↦ coef h' * ∫ x, θ h' x ∂V'.quotMeasure := by
    simp [classSum, ↓finsum_eq_sum_of_fintype, Rat.smul_def, ← mul_assoc, integral_finsetSum,
      Integrable.const_mul, h_one, integral_const_mul]
  simp_rw [h_mul, integral_const_mul, h_comm]
  rw [mul_classSum, mul_classSum]
  congr 1 with h'
  linear_combination c₀ * coef h' * (h_one h').right

/-- Let `V'` and `W'` be hermitian spaces, and let `F` on the adelic unitary group of `V'` be
automorphic, rapidly decreasing (`rapidFunctions`) and right invariant under the full level
`stdLevel`. Let `β'`, the character that twists the action of `U(V')` in the theta kernel of
`(V', W')`, have weight `wt` and trivial tame part (`HasWeight wt 1`); `a` is the other twist. In
the integral of `F` against the kernel over the quotient by rational points (`quotMeasure`), all
right translates `ψ (· γ)` of a datum `ψ` modulo `𝔪` by `γ` in `GL (𝒪 / 𝔪)` give the same value. So
their sum, read modulo a multiple `𝔪'` of `𝔪`, gives the number of the `γ` times the integral for
`ψ`. -/
lemma integral_mul_modKernel_sum_translates {s : n → ℤˣ} {t : b → ℤˣ} {𝔪 : Modulus E}
    (V' : Space E b t) (W' : Space E n s)
    {a β' : AutChar E} {wt : InfinitePlace E → ℤ} (hβ' : β'.HasWeight wt 1) {F : G E t → ℂ}
    (hF : F ∈ V'.rapidFunctions) (hF_level : HasLevel F (stdLevel E b)) {𝔪' : Modulus E}
    (h_le : 𝔪'.ideal ≤ 𝔪.ideal) (ψ : Matrix n b 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n × b) ℂ) (g : G E s) :
    ∫ x : G E t, F x * modKernel V' W' a β' 𝔪' (fun y : Matrix n b 𝔪'.ResidueRing ↦
        ∑ γ : GL b 𝔪.ResidueRing, ψ (y.map (factor h_le) * γ.1)) P x g ∂V'.quotMeasure =
      Fintype.card (GL b 𝔪.ResidueRing) *
        ∫ x : G E t, F x * modKernel V' W' a β' 𝔪 ψ P x g ∂V'.quotMeasure := by
  obtain ⟨hF_aut, hF_rapid⟩ := hF
  let I (ψ₀ : Matrix n b 𝔪.ResidueRing → ℂ) (x : G E t) : ℂ := F x * modKernel V' W' a β' 𝔪 ψ₀ P x g
  have I_cont : Continuous (I ψ) := hF_aut.continuous.mul (by fun_prop [modKernel])
  have I_rat : V'.Γ.FixesLeft (I ψ) := fun δ hδ x ↦
    congrArg₂ (· * ·) (hF_aut.rat_mul δ hδ x) ((pairThetaKer V' W' a β').theta_rat_mul δ hδ x)
  have I_rapid : V'.IsRapid (I ψ) := by
    simpa [I, Pi.mul_def, mul_comm, modKernel, pairTheta] using
      hF_rapid.mul ((pairThetaKer V' W' a β').isModerate _ g)
  -- The integrand for `ψ (· γ)` is that for `ψ`, translated by a lift of `γ`.
  have I_translate (γ : GL b 𝔪.ResidueRing) :
      I (fun y ↦ ψ (y * γ.1)) = fun x ↦ I ψ (x * (1, (liftMod γ).1)) := by
    have h_char : (β'.val (detFin t (liftMod γ).1) : ℂ) = 1 := by
      rw [hβ'.apply_det_eq_charOfTamePart (𝔪 := 𝔪) (by simp)]
      exact finprod_eq_one_of_forall_eq_one fun w ↦
        MulChar.one_apply (((isUnit_iff_isUnit_det _).1 (Units.isUnit _)).map _)
    ext x
    simp [I, modKernel_mul_stdLevel_left, h_char, hF_level _ (liftMod γ).2]
  have h_same (γ : GL b 𝔪.ResidueRing) :
      ∫ x, I (fun y ↦ ψ (y * γ.1)) x ∂V'.quotMeasure = ∫ x, I ψ x ∂V'.quotMeasure ∧
      Integrable (I fun y ↦ ψ (y * γ.1)) V'.quotMeasure := by
    simpa [I_translate, I_rapid.integrable I_cont] using
      V'.integral_comp_mul_right (1, (liftMod γ).1) I_rat I_cont
  calc _ = ∫ x, ∑ γ : GL b 𝔪.ResidueRing, I (fun y ↦ ψ (y * γ.1)) x ∂V'.quotMeasure := by
        simp [I, ← modKernel_factor h_le, ← Finset.sum_fn, ← modKernelBilin_apply, mul_sum]
    _ = _ := by simp [integral_finsetSum, h_same, I]

open scoped Classical in
omit [WeilData E] in
/-- The tower property of class sums. Let `f₀` be left invariant under the rational points `Γf` and
right invariant (`rightStabilizer`) under `levelOfSubgroup H`, the elements of the full level
`stdLevel` that reduce modulo `𝔪` into the subgroup `H`, and let `f`, of full level, be the sum of
the right translates of `f₀` by lifts of coset representatives of `H`. Then the class sum of `f₀` at
that level is the class sum of `f` at full level. -/
lemma stdClassSum_tower {𝔪 : Modulus E} (H : Subgroup (GL b 𝔪.ResidueRing)) {f f₀ : Gf E b → ℂ}
    (right_inv : stdLevel E b ≤ rightStabilizer f) (left_inv₀ : (stdSpace E b).Γf.FixesLeft f₀)
    (right_inv₀ : 𝔪.levelOfSubgroup H ≤ rightStabilizer f₀)
    (sum_eq : ∀ h : Gf E b, f h = ∑ q : GL b 𝔪.ResidueRing ⧸ H, f₀ (h * (liftMod q.out).1)) :
    stdClassSum (𝔪.levelOfSubgroup H) f₀ = stdClassSum (stdLevel E b) f := by
  refine .symm ?_
  calc _ = classIntegral (stdSpace E b).Γf (stdLevel E b) f :=
        (classIntegral_eq_classSum right_inv).symm
    _ = ∑ q : GL b 𝔪.ResidueRing ⧸ H, classIntegral (stdSpace E b).Γf (stdLevel E b) f₀ :=
      classIntegral_sum univ (fun _ ↦ .id ℂ) _
        (fun _ ↦ ⟨left_inv₀, isOpen_mono right_inv₀ isOpen⟩) sum_eq
    -- The number of cosets cancels the index of the level.
    _ = _ := by simp [classIntegral_eq_inv_smul_classSum left_inv₀ right_inv₀ le, Rat.smul_def,
        𝔪.stdLevelIndex_levelOfSubgroup, index_eq_card]

/-- The substitution `x_τ ↦ c_τᵀ x_τ` in the columns `j` with `s j = 1` and `x_τ ↦ d_τ x_τ` in the
other columns, on complex polynomials in the entries of `b × n` matrices `x_τ`, one for each
infinite place `τ`. -/
abbrev signedRowSubst (s : n → ℤˣ) (c d : InfinitePlace E → Matrix b b ℂ) :
    MvPolynomial (InfinitePlace E × b × n) ℂ →ₐ[ℂ] MvPolynomial (InfinitePlace E × b × n) ℂ :=
  MvPolynomial.aeval fun ((τ, k, j) : InfinitePlace E × b × n) ↦
    ∑ i : b, (if s j = 1 then c τ i k else d τ k i) • MvPolynomial.X (τ, i, j)

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
omit [WeilData E] in
/-- Let `δ` be a rational point of the unitary group of the standard definite space `E^b`, paired
with a space of signs `s`. Let `polyVector` of a polynomial `P` be its Fock vector
`P (ζ x) exp (-|x|²/2)` for the signs of the pair. The real part of `δ⁻¹` acts on it (by
`realPairWeil γ 0`, the real Weil action twisted by `det ^ γ`) as the substitution
`x_τ ↦ (δ⁻¹)ᵀ x_τ` in the columns of sign `1` and `x_τ ↦ δ x_τ` in those of sign `-1`, times
`∏ τ, (det δ) ^ (q - γ τ)`, where `q` (`negCount s`) is the number of signs `-1`. At the place `τ`,
`δ` is read in the complex embedding `Φ τ` that the CM type chooses. -/
lemma realPairWeil_ratEmbed_inv_polyVector {s : n → ℤˣ} (γ : InfinitePlace E → ℤ)
    (δ : U (stdSpace E b).J) (P : MvPolynomial (InfinitePlace E × b × n) ℂ) :
    realPairWeil (s := s) (s' := 1) γ 0 (1, ((stdSpace E b).ratEmbed δ⁻¹).1)
        (polyVector (realSigns E (homSigns s 1)) P) =
      (∏ τ : InfinitePlace E, Φ τ (δ : Matrix b b E).det ^ ((negCount s : ℤ) - γ τ)) •
        polyVector (realSigns E (homSigns s 1))
          (signedRowSubst s (fun τ : InfinitePlace E ↦ (↑δ⁻¹ : Matrix b b E).map (Φ τ))
            (fun τ : InfinitePlace E ↦ (δ : Matrix b b E).map (Φ τ)) P) := by
  -- The point `(1, u)` is block diagonal (the space `E^b` is definite), so it acts by a
  -- substitution times a character of the vacuum (`realPairWeil_polyVector` with `x = 1`).
  let u : GInf E (1 : b → ℤˣ) := ((stdSpace E b).ratEmbed δ⁻¹).1
  have hu_mat (τ : InfinitePlace E) : (u τ : GL b ℂ).val = (Φ τ).mapMatrix (↑δ⁻¹ : Matrix b b E) :=
    stdSpace_ratEmbed_apply δ⁻¹ τ
  have hu_inv (τ : InfinitePlace E) :
      ((↑(u τ)⁻¹ : GL b ℂ) : Matrix b b ℂ) = (Φ τ).mapMatrix (δ : Matrix b b E) := by
    simp [u, ← stdSpace_ratEmbed_apply δ τ]
  rw [realPairWeil_polyVector γ 0 (y := u) (by simp) (by simp) P]
  simp only [hu_mat, hu_inv]
  congr 1
  · -- The principal minors of the identity, and that of `u` on no rows, are `1`; the one of `u`
    -- on all rows is `det δ⁻¹`.
    simp [negCount, ← RingHom.map_det, -RingHom.mapMatrix_apply, principalMinor_of_forall,
      DiscreteSeries.principalMinor_of_forall_not]
  · simp [Matrix.one_apply, eq_comm (a := (1 : ℤˣ))]

/-- Let `W` be a hermitian space with signs `s`, definite or not. The kernel of `(W, E^b)` is that
of a function `Ψ` on matrices modulo the ideal `𝔪` and a polynomial `P`; the automorphic characters
`α` and `β` twist the actions of `U(E^b)` and `U(W)`. Let `α` have exponents `γ` at the infinite
places, and let `δ` be a rational point of `U(E^b)`. The kernel at the adelic point `g` and the
finite point `δ h` is `∏ τ, (det δ) ^ (q - γ τ)`, with `q` the number of signs `-1`, times the
kernel at `(g, h)` of the polynomial obtained from `P` by `x_τ ↦ (δ⁻¹)ᵀ x_τ` in the columns of sign
`1` and `x_τ ↦ δ x_τ` in those of sign `-1`. -/
lemma modKernelStdSpace_stdEmbFin_mul {s : n → ℤˣ} {𝔪 : Modulus E} {α β : AutChar E}
    {γ : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hα : α.HasWeight γ ψ) (W : Space E n s)
    (Ψ : Matrix b n 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × b × n) ℂ)
    (δ : U (stdSpace E b).J) (g : G E s) (h : Gf E b) :
    modKernelStdSpace W α β 𝔪 Ψ P g (stdEmbFin δ * h) =
      (∏ τ : InfinitePlace E, Φ τ (δ : Matrix b b E).det ^ ((negCount s : ℤ) - γ τ)) *
        modKernelStdSpace W α β 𝔪 Ψ
          (signedRowSubst s (fun τ : InfinitePlace E ↦ (↑δ⁻¹ : Matrix b b E).map (Φ τ))
            (fun τ : InfinitePlace E ↦ (δ : Matrix b b E).map (Φ τ)) P) g h := by
  -- The kernel is invariant under the rational point `δ⁻¹`. It cancels the finite translation and
  -- leaves the real part `u` of `δ⁻¹`, which acts on the Fock vector alone.
  let T : Space E b 1 := stdSpace E b
  let u : GInf E (1 : b → ℤˣ) := (T.ratEmbed δ⁻¹).1
  let c : ℂ := ∏ τ : InfinitePlace E, Φ τ (δ : Matrix b b E).det ^ ((negCount s : ℤ) - γ τ)
  let Q : MvPolynomial (InfinitePlace E × b × n) ℂ :=
    signedRowSubst s (fun τ : InfinitePlace E ↦ (↑δ⁻¹ : Matrix b b E).map (Φ τ))
      (fun τ : InfinitePlace E ↦ (δ : Matrix b b E).map (Φ τ)) P
  have h_point : T.ratEmbed δ⁻¹ * (1, stdEmbFin δ * h) = (u, h) :=
    Prod.ext (by simp [u, T]) (by simp [T, embFin])
  have h_split : ((g, u, h) : G E s × G E _) = (g, 1, h) * (1, u, 1) := by simp [Prod.mul_def]
  have h_inv (f : 𝒮 (W.hom T)) :
      pairTheta W T α β f (g, 1, stdEmbFin δ * h) = pairTheta W T α β f (g, u, h) := by
    simpa [← h_point, pairTheta] using
      ((pairThetaKer W T α β).rat_mul (one_mem _) ⟨δ⁻¹, rfl⟩ g (1, stdEmbFin δ * h) f).symm
  calc modKernelStdSpace W α β 𝔪 Ψ P g (stdEmbFin δ * h)
      = pairTheta W T α β (modDatum W T 𝔪 Ψ (polyVector _ P)) (g, u, h) := h_inv _
    _ = pairTheta W T α β
          (modDatum W T 𝔪 Ψ (realPairWeil γ 0 (1, u) (polyVector _ P))) (g, 1, h) := by
        rw [h_split, pairTheta_mul, modDatum, modDatum, pairWeil_integrated_right α β (ha := hα) u]
    -- `u` substitutes in `P` and multiplies it by `c`, and the kernel is linear in the Fock vector.
    _ = c * modKernelStdSpace W α β 𝔪 Ψ Q g h := by
      rw [realPairWeil_ratEmbed_inv_polyVector]
      simp [modKernelStdSpace, modKernel, modDatum, pairTheta, T, c, Q]

/-- Consider the theta kernel `modKernelStdSpace` of a hermitian space `W` and the standard definite
space `E^b`, for a function `Ψ` on matrices modulo the ideal `𝔪`, a polynomial `P` and automorphic
characters `α`, `β` that twist the actions of `U(E^b)` and `U(W)`, at an adelic point `g` of `U(W)`.
Let `α` be tame for `𝔪` (`IsTameFor`): `𝔪 ≠ (1)`, `α` has exponents `γ` at the infinite places, and
its residue characters are nontrivial exactly at the primes dividing `𝔪`, with product `χ` on
`𝒪 / 𝔪`. Let the Fock vector of `P` be fixed by the real group of `E^b`. Then the kernel, as a
function of the finite point of `U(E^b)`, is left invariant under the rational points. -/
lemma fixesLeft_modKernelStdSpace {s : n → ℤˣ} {𝔪 : Modulus E} {α β : AutChar E}
    {γ : InfinitePlace E → ℤ} {χ : MulChar 𝔪.ResidueRing ℂ}
    {P : MvPolynomial (InfinitePlace E × b × n) ℂ} {g : G E s}
    {W : Space E n s} (hα : IsTameFor 𝔪 α γ χ)
    (hP : ∀ u : GInf E (1 : b → ℤˣ), realPairWeil (s := s) (s' := 1) γ 0 (1, u)
      (polyVector (realSigns E (homSigns s 1)) P) = polyVector (realSigns E (homSigns s 1)) P)
    (Ψ : Matrix b n 𝔪.ResidueRing → ℂ) :
    (stdSpace E b).Γf.FixesLeft (modKernelStdSpace W α β 𝔪 Ψ P g) := by
  rintro _ ⟨δ, rfl⟩ h
  obtain ⟨-, ψ, h_weight, -⟩ := hα
  -- Moving `h` by `δ` replaces `P` by `c • Q`, and `c • Q = P` by `hP` at the real part of `δ⁻¹`.
  let c : ℂ := ∏ τ : InfinitePlace E, Φ τ (δ : Matrix b b E).det ^ ((negCount s : ℤ) - γ τ)
  let Q : MvPolynomial (InfinitePlace E × b × n) ℂ :=
    signedRowSubst s (fun τ : InfinitePlace E ↦ (↑δ⁻¹ : Matrix b b E).map (Φ τ))
      (fun τ : InfinitePlace E ↦ (δ : Matrix b b E).map (Φ τ)) P
  have h_fixed : c • Q = P := polyVector_injective (ε := realSigns E (homSigns s 1)) <| by
    rw [map_smul, ← realPairWeil_ratEmbed_inv_polyVector, hP]
  calc modKernelStdSpace W α β 𝔪 Ψ P g (stdEmbFin δ * h)
      = c * modKernelStdSpace W α β 𝔪 Ψ Q g h :=
        modKernelStdSpace_stdEmbFin_mul h_weight W Ψ P δ g h
    _ = modKernelStdSpace W α β 𝔪 Ψ (c • Q) g h := by simp [← modKernelBilin_apply]
    _ = modKernelStdSpace W α β 𝔪 Ψ P g h := by rw [h_fixed]

/-- Let the automorphic character `α` be tame for the ideal `𝔪` (`IsTameFor`): `𝔪 ≠ (1)`, `α` has
exponents `γ` at the infinite places, and its residue characters are nontrivial exactly at the
primes dividing `𝔪`, with product `χ` on `𝒪 / 𝔪`. Let `β` be the second twisting character, and let
the Fock vector of the polynomial `P` be fixed by the real group of the standard definite space
`E^b`. Let `F` be left invariant under the group `H` (`rowStabilizer`) of the invertible `A` modulo
`𝔪` with `w · φ(A) = w` and the columns of `1` off `e`. Write `x = (x′ | x″)`. Then the class sum at
full level of the kernel with datum `χ (det x″) F (x″⁻¹ x′)` equals the class sum, at the level
`levelOfSubgroup H` of the elements that reduce modulo `𝔪` into `H`, of the kernel with this datum
restricted to `x″` in `H`. With `σ` the columns `e` of `x″`, the restricted datum is
`columnDatum χ φ w e σ` times `F x′` if `x″` has the columns of `1` off `e`; else it is 0. -/
lemma stdClassSum_rowStabilizer_eq {𝔪 : Modulus E} {r c S : Type} [Fintype r] [DecidableEq r]
    [CommRing S] {ε : n ⊕ b → ℤˣ} {α β : AutChar E} {γ : InfinitePlace E → ℤ}
    {χ : MulChar 𝔪.ResidueRing ℂ}
    {P : MvPolynomial (InfinitePlace E × b × (n ⊕ b)) ℂ} {g : G E ε} {W : Space E (n ⊕ b) ε}
    (hα : IsTameFor 𝔪 α γ χ)
    (hP : ∀ u : GInf E (1 : b → ℤˣ), realPairWeil (s := ε) (s' := 1) γ 0 (1, u)
      (polyVector (realSigns E (homSigns ε 1)) P) = polyVector (realSigns E (homSigns ε 1)) P)
    (φ : 𝔪.ResidueRing →+* S) (w : Matrix c b S) (e : r ↪ b) {F : Matrix b n 𝔪.ResidueRing → ℂ}
    (hF : ∀ A ∈ rowStabilizer φ w e, ∀ y : Matrix b n 𝔪.ResidueRing, F (A.val * y) = F y) :
    stdClassSum (𝔪.levelOfSubgroup (rowStabilizer φ w e))
        (modKernelStdSpace W α β 𝔪 (fun x : Matrix b (n ⊕ b) 𝔪.ResidueRing ↦
          columnDatum χ φ w e (x.toCols₂.submatrix id e) *
            if FixesColsOff e x.toCols₂ then F x.toCols₁ else 0) P g) =
      stdClassSum (stdLevel E b) (modKernelStdSpace W α β 𝔪
        (fun x : Matrix b (n ⊕ b) 𝔪.ResidueRing ↦
        χ x.toCols₂.det * F (x.toCols₂⁻¹ * x.toCols₁)) P g) := by
  classical
  -- With x = (x′ | x″), the datum `Φ₀` on the left is `Φ` cut down to x″ ∈ `H`. The twisted
  -- translates of `Φ₀` by coset representatives of `H` add up to `Φ`, and their kernels are
  -- right translates of the kernel of `Φ₀`.
  let H : Subgroup (GL b 𝔪.ResidueRing) := rowStabilizer φ w e
  let Φ (x : Matrix b (n ⊕ b) 𝔪.ResidueRing) : ℂ := χ x.toCols₂.det * F (x.toCols₂⁻¹ * x.toCols₁)
  let Φ₀ (x : Matrix b (n ⊕ b) 𝔪.ResidueRing) : ℂ :=
    columnDatum χ φ w e (x.toCols₂.submatrix id e) *
    if FixesColsOff e x.toCols₂ then F x.toCols₁ else 0
  let θ (Ψ : Matrix b (n ⊕ b) 𝔪.ResidueRing → ℂ) : Gf E b → ℂ := modKernelStdSpace W α β 𝔪 Ψ P g
  let tr (A : GL b 𝔪.ResidueRing) (Ψ : Matrix b (n ⊕ b) 𝔪.ResidueRing → ℂ) :
      Matrix b (n ⊕ b) 𝔪.ResidueRing → ℂ := χ A.1.det • fun x ↦ Ψ (A⁻¹.1 * x)
  -- Right translation of the kernel by `k` is the twisted translation of the datum.
  have θ_tr (Ψ : Matrix b (n ⊕ b) 𝔪.ResidueRing → ℂ) (k : stdLevel E b) (h : Gf E b) :
      θ Ψ (h * k.1) = θ (tr (𝔪.reductionGL k) Ψ) h := by
    simp only [θ, tr, ↓modKernel_mul_stdLevel_right, hα.apply_det]
  -- The twist cancels the factor χ(det A)⁻¹ that the translation adds to χ(det x″).
  have tr_Φ (A : GL b 𝔪.ResidueRing) : tr A Φ = Φ := by
    ext x
    rw [← x.fromCols_toCols]
    generalize x.toCols₂ = y
    rcases em (IsUnit y) with ⟨Y, rfl⟩ | hy
    · simp [tr, Φ, ← mul_assoc (χ _), ← map_mul, ← det_mul, Matrix.mul_inv_rev, Matrix.mul_assoc]
    · simp [tr, Φ, χ.map_nonunit ((isUnit_iff_isUnit_det y).not.1 hy)]
  have Φ₀_eq (x : Matrix b (n ⊕ b) 𝔪.ResidueRing) :
      Φ₀ x = if ∃ Z ∈ H, Z.1 = x.toCols₂ then Φ x else 0 := by
    convert columnDatum_mul_ite_eq_ite_mem_rowStabilizer χ φ w e hF x.toCols₁ x.toCols₂
  have tr_Φ₀ (A : GL b 𝔪.ResidueRing) (x : Matrix b (n ⊕ b) 𝔪.ResidueRing) :
      tr A Φ₀ x = if ∃ Z : GL b 𝔪.ResidueRing, A⁻¹ * Z ∈ H ∧ Z.1 = x.toCols₂ then Φ x else 0 := by
    have shift : (∃ Z ∈ H, Z.1 = A⁻¹.1 * x.toCols₂) ↔ ∃ Z, A⁻¹ * Z ∈ H ∧ Z.1 = x.toCols₂ :=
      (Equiv.mulLeft A).exists_congr fun Z ↦ by simp [← Units.eq_inv_mul_iff_mul_eq]
    rw [← tr_Φ A, ← x.fromCols_toCols]
    simp only [tr, Pi.smul_apply, Φ₀_eq, smul_ite, smul_zero, mul_fromCols, toCols₂_fromCols, shift]
  -- An invertible x″ lies in exactly one coset; at any other x″ all terms vanish.
  have Φ_eq : Φ = ∑ q : GL b 𝔪.ResidueRing ⧸ H, tr q.out Φ₀ := funext fun x ↦ by
    rcases em (IsUnit x.toCols₂) with ⟨y, hy⟩ | hx
    · simp [tr_Φ₀, ← hy, -coe_units_inv, Units.val_inj, ← QuotientGroup.eq]
    · simp [tr_Φ₀, Φ, χ.map_nonunit ((isUnit_iff_isUnit_det _).not.1 hx)]
  have right_inv : stdLevel E b ≤ rightStabilizer (θ Φ) :=
    fun k hk h ↦ by simpa [tr_Φ] using θ_tr Φ ⟨k, hk⟩ h
  have right_inv₀ : 𝔪.levelOfSubgroup H ≤ rightStabilizer (θ Φ₀) := by
    rintro _ ⟨k, hk, rfl : k.1 = _⟩ h
    rw [θ_tr]
    congr with x
    simp only [tr_Φ₀, Φ₀_eq, H.mul_mem_cancel_left (inv_mem hk)]
  have θ_sum (h : Gf E b) : θ Φ h = ∑ q : GL b 𝔪.ResidueRing ⧸ H, θ Φ₀ (h * (liftMod q.out).1) := by
    simp [θ_tr, Φ_eq, θ, ← modKernelBilin_apply]
  exact stdClassSum_tower H right_inv (fixesLeft_modKernelStdSpace hα hP Φ₀) right_inv₀ θ_sum

end New.Rows

end

end GrhPort2

-- New.Determinant.Exchange.ExplicitMatching
section GrhPort3

/-!
# Explicit real data: the exchange identity for a definite space with determinant data

`New.Rows.exists_stdClassSum_eq_mul_integral_modKernel` follows from the identity
`New.Exchange.exchange_identity` for the positive definite standard space `I_a` of rank `card a`,
with the real data made explicit as products of determinants.

Its archimedean step, `New.Rows.exists_mul_apply_eq_apply_matchedPoly`, takes an identity between
functionals on two Fock spaces that holds for one polynomial and its translates, and moves it to
explicit products of determinants.

## Main definitions and results

* `New.Rows.matchedPoly`: the explicit polynomial for the pair of signs on `b` and on `n`.
* `New.Rows.realPairWeil_stackedDetProd`, `New.Rows.realPairWeil_matchedPoly`: the laws of
  `New.Rows.stackedDetProd` and `New.Rows.matchedPoly` under the real Weil representation
  `New.realPairWeil`.
* `New.Rows.exists_mul_apply_eq_apply_matchedPoly`: the matching of `New.Rows.stackedDetProd` with
  `New.Rows.matchedPoly`.
* `New.Rows.exists_stdClassSum_eq_mul_integral_modKernel`: a multiple, possibly zero, of the class
  sum equals a non-zero multiple of the integral over the group of the complementary space.
* `New.Rows.exists_mul_stdClassSum_eq_integral_modKernel`: the same identity divided by its non-zero
  constant, with the characters absorbed into the kernels and a free character for `I_a`.

Notions from other files:
* `New.GInf`: The archimedean unitary group G_∞ for signs s: one copy of the complex unitary group
  U(diag s) for each infinite place of E.
* `New.PairFock`, `New.Fock.polyVector`, `New.realPairWeil`: the Fock space of a pair of signs, the
  vector in it attached to a polynomial, and the real Weil representation of the pair on it.
* `New.Rows.stackedDetProd`: The product over τ and k of the determinants of M_{τk} stacked over the
  variable matrix x_τ (`New.Rows.stackedDet`), columns ordered by e.
* `New.AreMatched`: Φ lives on the rows `a` of k⁻¹ and Ψ on the columns `b` of k, for k in GL_n(O),
  and there the values differ by the factor χ(det k). Here the subring O is always `⊤`.
* `New.Exchange.lValueProd`: The number (∏_{w ∈ S} Nw)^(e²) · ∏_{z=1}^{e} |L^S(z, ν)|², for a
  natural number e.

## Relation to the literature

A multiple of a theta kernel summed over a definite unitary group equals a kernel integrated over a
unitary group of no larger rank, with explicit determinant polynomials on both sides. The size of
the multiple is given by Hecke L-values and the conductor up to one fixed factor, which may be zero.
The first term identity between theta integrals of complementary spaces and the harmonic polynomials
given by determinants are known in the literature. Related work: Gan–Qiu–Takeda, The regularized
Siegel–Weil formula, 2014 (after Kudla–Rallis, 1994; Ichino, 2004); Kashiwara–Vergne, On the
Segal–Shale–Weil representations and harmonic polynomials, 1978; Böcherer–Schulze-Pillot, Siegel
modular forms and theta series attached to quaternion algebras, 1991.
-/

noncomputable section

/-!
## Archimedean step for products of determinants in Fock space

Let the pair be U(signs on `n`) × U(`a`). As seen by functionals invariant under U(`a`), a mean over
a circle in the torus removes all variables but one square block, and averaging over U(`a`)
(`New.exists_forall_eq_mul_map_det_pow`) leaves a multiple of the product of determinants for the
standard frame `(1 0)`. Polarisation passes from the unitary translates of that frame to all
matrices, since the products of determinants lie in a module that is irreducible under the unitary
group (`New.exists_pairedDetProd_eq_sum_unitary`).
-/

section RealMatching

namespace New.Rows

open NumberField Finset Matrix MvPolynomial Sum Fock Fintype Function Real ComplexOrder

variable {E n m a b p l : Type} [Field E] [NumberField E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] [Fintype a] [DecidableEq a] [Fintype b] [Fintype p] [DecidableEq p] [Fintype l]
  [DecidableEq l]

section Blocks

variable (f : p ⊕ l ≃ b) (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
  {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]

/-- The signs on `b ≃ p ⊕ l` that are `+1` on `p` and `-1` on `l`. -/
abbrev blockSigns : b → ℤˣ := (1 ⊕ᵥ -1) ∘ f.symm

/-- The embedding of the compact groups `U(m)`, one for each infinite place, as the positive block
of the unitary group of signs `blockSigns j`. -/
@[simps!]
def posBlockEmb : GInf E (1 : m → ℤˣ) →* GInf E (blockSigns j) :=
  ((U.reindex j (by simp [signMatrix])).toMonoidHom.comp (U.inl 1 (-1))).compLeft (InfinitePlace E)

omit [NumberField E] in
/-- At each place, the inverse of the image of `k` has the matrix of the image of `k⁻¹`. -/
lemma coe_inv_posBlockEmb (τ : InfinitePlace E) (k : GInf E (1 : m → ℤˣ)) :
    (((posBlockEmb j k τ)⁻¹ : U (signMatrix (blockSigns j))) : Matrix n n ℂ) =
      (posBlockEmb j k⁻¹ τ : Matrix n n ℂ) := by
  simp

omit [NumberField E] in
/-- At each place, the image of `k` lies in `blockDiagAlg (blockSigns j)`, the algebra of matrices
that commute with the diagonal matrix of the signs, that is, are block diagonal for them. -/
lemma posBlockEmb_mem_blockDiagAlg (τ : InfinitePlace E) (k : GInf E (1 : m → ℤˣ)) :
    (posBlockEmb j k τ : Matrix n n ℂ) ∈ blockDiagAlg (blockSigns j) := by
  simp [mem_blockDiagAlg, reindex_equiv j]

omit [NumberField E] in
/-- At each place `τ`, the principal minor of `posBlockEmb j k τ` on the indices `i` with
`blockSigns j i = 1` (the positive block) equals the determinant of `k τ`. -/
lemma principalMinor_posBlockEmb_eq_det (τ : InfinitePlace E) (k : GInf E (1 : m → ℤˣ)) :
    principalMinor (posBlockEmb j k τ) (fun i : n ↦ blockSigns j i = 1) =
      (k τ : Matrix m m ℂ).det := by
  simp [← principalMinor_submatrix j, principalMinor_fromBlocks, principalMinor_of_forall,
    DiscreteSeries.principalMinor_of_forall_not]

omit [NumberField E] in
/-- At each place, the negative block of the image of `k` has determinant `1`. -/
lemma principalMinor_posBlockEmb_eq_one (τ : InfinitePlace E) (k : GInf E (1 : m → ℤˣ)) :
    principalMinor (posBlockEmb j k τ) (fun i : n ↦ blockSigns j i = -1) = 1 := by
  simp [← principalMinor_submatrix j, principalMinor_fromBlocks, principalMinor_of_forall,
    DiscreteSeries.principalMinor_of_forall_not]

omit [DecidableEq p] [DecidableEq l] in
@[simp↓]
lemma card_neg_blockSigns : card {i : b // blockSigns f i = -1} = card l := by
  simp [Fintype.card_subtype, card_filter, reindex_equiv f, -sum_boole]

omit [NumberField E] in
lemma continuous_posBlockEmb : Continuous (posBlockEmb (E := E) j) := by
  simp only [continuous_pi_iff, continuous_U_iff_matrix, val_posBlockEmb_apply_coe]
  fun_prop

/-- The polynomial `∏_τ det (y⁻_τ) ^ (card (ι τ) + card n - 2 * card l) ∏_{τ, k} det (η_{τ k} y_τ)`,
where `y⁻_τ` is the `l × l` block of variables with both signs negative and `y_τ` the `m × p` block
with both signs positive. The first determinant is `variableMinor` (a minor of the matrix of
variables at `τ`) and the last product is `pairedDetProd`. The subtraction in the exponent is
truncated; it is exact when `2 * card l ≤ card n`. -/
def matchedPoly (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) :
    MvPolynomial (InfinitePlace E × n × b) ℂ :=
  (∏ τ : InfinitePlace E,
      variableMinor τ (j ∘ inr) (f ∘ inr) ^ (card (ι τ) + card n - 2 * card l)) *
    pairedDetProd (fun τ i k ↦ X (τ, j (inl i), f (inl k))) η

omit [DecidableEq n] [Fintype b] [DecidableEq m] in
/-- Scaling all matrices by `w` multiplies `matchedPoly` by `(w ^ card p) ^ card (ι τ)` for each
place `τ`, as each factor that depends on the matrices is a `p × p` determinant. -/
lemma matchedPoly_smul (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (w : ℂ) :
    matchedPoly f j (fun (τ : InfinitePlace E) (i : ι τ) ↦ w • η τ i) =
      (∏ τ : InfinitePlace E, (w ^ Fintype.card p) ^ Fintype.card (ι τ)) • matchedPoly f j η := by
  simp [matchedPoly, pairedDetProd, Matrix.map_smul, ↓C_mul', ↓prod_smul]

/-- The Fock vector of a polynomial in the variables `a × m`. The map `renameRowsCols` reads them as
variables `a × n` through the positive block of `j`, and `polyVector` sends a polynomial to its
product with the Gaussian in the Fock space `fockSpace`. The signs of the variables are the products
`homSigns` of a row sign and a column sign, repeated at every infinite place by `realSigns`. -/
abbrev posFockVector :
    MvPolynomial (InfinitePlace E × a × m) ℂ →ₗ[ℂ]
      fockSpace (realSigns E (homSigns (blockSigns j) (1 : a → ℤˣ))) :=
  polyVector (realSigns E (homSigns (n' := a) (blockSigns j) 1)) ∘ₗ
    (renameRowsCols id (j ∘ inl)).toLinearMap

/-- For a linear form `L` on polynomials and exponents `w`, the value of `L` at `P` with each
variable `x` multiplied by `s ^ w x` is differentiable in `s`. -/
lemma differentiable_apply_bind₁_pow_smul {σ : Type} (L : MvPolynomial σ ℂ →ₗ[ℂ] ℂ) (w : σ → ℕ)
    (P : MvPolynomial σ ℂ) :
    Differentiable ℂ fun s : ℂ ↦ L (P.bind₁ fun x : σ ↦ s ^ w x • X x) := by
  simp only [← aeval_eq_bind₁, aeval_def, eval₂_eq, algebraMap_eq, C_mul', smul_pow, prod_smul,
    map_sum, map_smul, smul_eq_mul]
  fun_prop

/-- Fix `j : m ⊕ l ≃ n`, with signs `blockSigns j` equal to `+1` on `m` and `-1` on `l`, and fix
`e : p ⊕ a ≃ m`. `ι τ` indexes `p × m` matrices `η τ i` at each infinite place `τ`. The polynomial
`stackedDetProd e η` is the product of the determinants of `η τ i` stacked over the `a × m` matrix
of variables, with columns ordered by `e`. `posFockVector j` turns it into a vector in the Fock
space of the pair U(`blockSigns j`) × U(`a`).

Let `γ τ = card l - card (ι τ)`, so that `realPairWeil γ 0` is the real Weil representation in which
`(x, u)` is twisted by `∏_τ (det u_τ) ^ γ τ` and not by `det x`. Let `k` be in the group `GInf E 1`,
one copy of U(`m`) for each infinite place, and let `posBlockEmb j k` be its image in the block with
signs `+1`. Then `(posBlockEmb j k, u)` carries this vector for the matrices `η * (kᵀ)⁻¹` to that
for `η`, times the factor `∏_τ (det k_τ) ^ (- card (ι τ))`, which does not depend on `u`. -/
lemma realPairWeil_stackedDetProd {γ : InfinitePlace E → ℤ}
    (hγ : γ = fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ))
    (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ)
    (k : GInf E (1 : m → ℤˣ)) (u : GInf E (1 : a → ℤˣ)) :
    realPairWeil γ 0 (posBlockEmb j k, u)
        (posFockVector j (stackedDetProd e fun (τ : InfinitePlace E) (i : ι τ) ↦
          η τ i * (k τ : Matrix m m ℂ)⁻¹ᵀ)) =
      (∏ τ : InfinitePlace E, (k τ : Matrix m m ℂ).det ^ Fintype.card (ι τ))⁻¹ •
        posFockVector j (stackedDetProd e η) := by
  -- The pair acts by the substitution of `twoSidedSubst_stackedDetProd` and the vacuum character
  -- `det u ^ (γ τ - card l) = det u ^ (-card (ι τ))`, which cancels the powers of `det u`.
  have h_act (P : MvPolynomial (InfinitePlace E × a × m) ℂ) :
      realPairWeil γ 0 (posBlockEmb j k, u) (posFockVector j P) =
        (∏ τ, (u τ : Matrix a a ℂ).det ^ card (ι τ))⁻¹ • posFockVector j
          (twoSidedSubst (fun τ ↦ (u τ : Matrix a a ℂ)) (fun τ ↦ (k⁻¹ τ : Matrix m m ℂ)) P) := by
    simp [hγ, rename_eq_aeval, reindex_equiv j, principalMinor_of_forall,
      DiscreteSeries.principalMinor_of_forall_not, ↓bind₁_bind₁, ↓coe_inv_posBlockEmb,
      ↓posBlockEmb_mem_blockDiagAlg, ↓principalMinor_posBlockEmb_eq_det,
      ↓principalMinor_posBlockEmb_eq_one, ↓realPairWeil_polyVector, ↓prod_pair,
      ↓Nat.card_eq_fintype_card, ↓val_posBlockEmb_apply_coe]
  have h_inv (τ : InfinitePlace E) : (k τ : Matrix m m ℂ)⁻¹ = (k⁻¹ τ : Matrix m m ℂ) := by simp
  simp only [h_act, h_inv, twoSidedSubst_stackedDetProd, map_smul, smul_smul]
  simp [mul_pow, prod_mul_distrib, ↓prod_ne_zero_iff, GeneralLinearGroup.det_ne_zero]

/-- Let `γ τ = card l - card (ι τ)` and take the real Weil representation `realPairWeil γ 0` of the
pair of unitary groups with signs `blockSigns f`, `blockSigns j`, in which `(x, y)` is twisted by
`∏_τ (det y_τ) ^ γ τ` and not by `det x`. For `k` in U(`m`) at each place, the point
`posBlockEmb j k`, its image in the positive block of the second group, carries the Fock vector
(`polyVector`) of `matchedPoly` for `η` to that for `η * kᵀ`, times the factor
`∏_τ (det k_τ) ^ (- card (ι τ))`. -/
lemma realPairWeil_matchedPoly [DecidableEq b] {γ : InfinitePlace E → ℤ}
    (hγ : γ = fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ))
    (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (k : GInf E (1 : m → ℤˣ)) :
    realPairWeil (s := blockSigns f) γ 0 (1, posBlockEmb j k)
        (polyVector (realSigns E (homSigns (blockSigns f) (blockSigns j))) (matchedPoly f j η)) =
      (∏ τ : InfinitePlace E, (k τ : Matrix m m ℂ).det ^ card (ι τ))⁻¹ •
        polyVector (realSigns E (homSigns (blockSigns f) (blockSigns j)))
          (matchedPoly f j fun (τ : InfinitePlace E) (i : ι τ) ↦
            η τ i * (k τ : Matrix m m ℂ)ᵀ) := by
  -- The vacuum character gives `det k ^ (γ τ - card l)`. The substitution fixes the block of
  -- variables with negative signs and multiplies the block `y` with positive signs by `kᵀ`.
  simp [hγ, Matrix.map, reindex_equiv j, ↓posBlockEmb_mem_blockDiagAlg,
    ↓principalMinor_posBlockEmb_eq_det, ↓principalMinor_posBlockEmb_eq_one,
      ↓realPairWeil_polyVector,
    ↓prod_pair, ↓Nat.card_eq_fintype_card, ↓val_posBlockEmb_apply_coe, Matrix.one_apply,
    ↓matchedPoly, ↓variableMinor, ↓pairedDetProd, ↓AlgHom.map_det, ↓prod_ne_zero_iff,
    GeneralLinearGroup.det_ne_zero]
  -- Entry by entry, `η * (kᵀ * y) = (η * kᵀ) * y`.
  congr! with τ _ i _
  refine Matrix.ext fun r s ↦ ?_
  trans ∑ x : m, ∑ x' : m, (η τ i r x * (k τ : Matrix m m ℂ) x' x) • X (τ, j (inl x'), f (inl s))
  · simp [Matrix.mul_apply, ↓C_mul', smul_sum, smul_smul]
  · rw [sum_comm]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, C_mul', sum_smul]

/-- The standard frame `(1 0)` for `m ≃ p ⊕ a`: the `p × m` matrix whose row `k` is the standard
basis vector at `e (inl k)`. -/
def standardFrame : Matrix p m ℂ := (1 : Matrix m m ℂ).submatrix (e ∘ inl) id

variable (E) in
/-- For `|z| = 1`, the point of `U(m)` that is, at every infinite place, the diagonal matrix with
entries `z⁻¹ ^ 2` on `p` and `z⁻¹` on `a`, for `m ≃ p ⊕ a`. -/
def frameTorus (z : Circle) : GInf E (1 : m → ℤˣ) :=
  fun _ : InfinitePlace E ↦ diagTorus 1 fun i : m ↦ z⁻¹ ^ (if (e.symm i).isLeft then 2 else 1)

omit [NumberField E] [DecidableEq a] [DecidableEq p] in
/-- At each place, `frameTorus E e z` has determinant `z⁻¹ ^ (2 * card p + card a)`. -/
lemma det_frameTorus (z : Circle) (τ : InfinitePlace E) :
    (frameTorus E e z τ : Matrix m m ℂ).det = ((z⁻¹ : Circle) : ℂ) ^ (2 * card p + card a) := by
  simp [frameTorus, diagTorus, reindex_equiv e, pow_add, pow_mul]

omit [NumberField E] [Fintype m] in
/-- For the standard frame `(1 0)`, the stacked determinant at `τ` is the minor of the variables in
the columns `e ∘ inr`. -/
lemma stackedDet_standardFrame (τ : InfinitePlace E) :
    stackedDet τ (standardFrame e) e = variableMinor τ id (e ∘ inr) := by
  trans det (fromBlocks 1 0 (of fun i k ↦ X (τ, i, e (inl k))) (of fun i k ↦ X (τ, i, e (inr k))))
  · refine congrArg det (Matrix.ext ?_)
    rintro (i | i) (k | k) <;> simp [standardFrame, Matrix.one_apply, apply_ite C]
  · simp [variableMinor]

end Blocks

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `γ τ = card l - card (ι τ)` and let `y` lie in `PairFock`, the Fock space of the pair
U(signs on `n`) × U(`a`), on which `(x, u)` acts by the real Weil representation `realPairWeil γ 0`,
twisted by `∏_τ (det u_τ) ^ γ τ` and not by `det x`.

For `|z| = 1`, `frameTorus E e z` is the diagonal point of U(`m`) with entries `z⁻²` on `p` and
`z⁻¹` on `a`, put by `posBlockEmb j` in the positive block, and `diagTorus 1 t` is the diagonal
matrix with entries `t`. The vector `Ω z` is `y` moved by the pair of this point and the scalar
`z⁻¹` in U(`a`), times `z⁻¹ ^ (card a * ∑ τ, card (ι τ))`. There is a number `κ` such that, for
every functional `ℓ` invariant under U(`a`), the mean of `ℓ (Ω z)` over the circle is `κ` times `ℓ`
at the Fock vector (`posFockVector`) of `stackedDetProd e` for the standard frame. -/
lemma exists_mul_eq_circle_mean (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)] {γ : InfinitePlace E → ℤ}
    (hγ : γ = fun τ : InfinitePlace E ↦ (Fintype.card l - Fintype.card (ι τ) : ℤ))
    (y : PairFock E (blockSigns j) (1 : a → ℤˣ))
    {Ω : Circle → PairFock E (blockSigns j) (1 : a → ℤˣ)}
    (hΩ : ∀ z : Circle, Ω z = (z⁻¹ : ℂ) ^ (card a * ∑ τ : InfinitePlace E, card (ι τ)) •
      realPairWeil γ 0 (posBlockEmb j (frameTorus E e z),
        fun _ : InfinitePlace E ↦ diagTorus 1 (const a z⁻¹)) y) :
    ∃ κ : ℂ, ∀ ℓ : PairFock E (blockSigns j) (1 : a → ℤˣ) →L[ℂ] ℂ,
      (∀ (u : GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns j) (1 : a → ℤˣ)),
        ℓ (realPairWeil γ 0 (1, u) w) = ℓ w) →
      κ * ℓ (posFockVector j
          (stackedDetProd e fun (τ : InfinitePlace E) (_ : ι τ) ↦ standardFrame e)) =
        (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π, ℓ (Ω (Circle.exp θ)) := by
  -- `orbit y` is `Ω`, with the scalar written through determinants; `mean y ℓ` is the right side.
  let η (τ : InfinitePlace E) (_ : ι τ) : Matrix p m ℂ := standardFrame e
  let orbit (y : PairFock E (blockSigns j) (1 : a → ℤˣ)) (z : Circle) :
      PairFock E (blockSigns j) 1 :=
    (∏ τ : InfinitePlace E, (diagTorus 1 (const a z⁻¹) : Matrix a a ℂ).det ^ card (ι τ)) •
      realPairWeil γ 0 (posBlockEmb j (frameTorus E e z), fun _ ↦ diagTorus 1 (const a z⁻¹)) y
  obtain rfl : Ω = orbit y := by
    funext z
    simp [hΩ, orbit, diagTorus, pow_mul, prod_pow_eq_pow_sum]
  let cols : a → n := j ∘ inl ∘ e ∘ inr
  let mean (y : PairFock E (blockSigns j) 1)
      (ℓ : {ℓ : PairFock E (blockSigns j) 1 →L[ℂ] ℂ //
        ∀ u w, ℓ (realPairWeil γ 0 (1, u) w) = ℓ w}) : ℂ :=
    (2 * π)⁻¹ • ∫ θ : ℝ in 0..2 * π, ℓ.val (orbit y (Circle.exp θ))
  suffices h_mem : mean y ∈
      Set.range fun κ : ℂ ↦ κ • fun ℓ ↦ ℓ.val (posFockVector j (stackedDetProd e η)) by
    exact h_mem.imp fun κ hκ ℓ hℓ ↦ congrFun hκ ⟨ℓ, hℓ⟩
  -- A line of functions of `ℓ` is closed and `mean` is continuous, so it is enough to treat Fock
  -- vectors of polynomials.
  have h_cont := continuous_posBlockEmb (E := E) j
  have h_cont_torus : Continuous (frameTorus E e) := by fun_prop [frameTorus]
  refine isClosed_property denseRange_polyVector
    ((isClosedMap_smul_left _).isClosed_range.preimage_of_continuous (f := mean)) (fun P ↦ ?_) y
  -- `P₀` is `P` with variables outside the columns `cols` set to zero. Averaged over U(`a`) with
  -- the weight `∏ τ, det (u τ) ^ (-card (ι τ))`, it is `κ` times `∏ τ, det ^ card (ι τ)`.
  let P₀ : MvPolynomial (InfinitePlace E × a × a) ℂ :=
    P.bind₁ fun (τ, i, k) ↦ extend cols (fun k' ↦ X (τ, i, k')) 0 k
  obtain ⟨κ, hκ⟩ := exists_forall_eq_mul_map_det_pow (fun τ ↦ card (ι τ)) P₀
  refine ⟨κ, funext fun ⟨ℓ, hℓ⟩ ↦ ?_⟩
  -- The torus scales the variables outside the columns `cols` by `z`; the result is polynomial in
  -- `z`, so its circle mean is the value `scaled 0`.
  let scaled (s : ℂ) : ℂ :=
    ℓ (polyVector _ (P.bind₁ fun (τ, i, k) ↦ s ^ extend cols 0 1 k • X (τ, i, k)))
  have h_torus (z : Circle) : ℓ (orbit (polyVector _ P) z) = scaled z := by
    simp [orbit, hγ, principalMinor_of_forall, DiscreteSeries.principalMinor_of_forall_not,
      ↓coe_inv_posBlockEmb, ↓posBlockEmb_mem_blockDiagAlg, ↓principalMinor_posBlockEmb_eq_det,
      ↓principalMinor_posBlockEmb_eq_one, ↓realPairWeil_polyVector, ↓prod_pair,
      ↓Nat.card_eq_fintype_card, ↓val_posBlockEmb_apply_coe, ↓prod_ne_zero_iff,
      GeneralLinearGroup.det_ne_zero]
    -- The scalars cancel; it remains to compare the substitutions variable by variable.
    congr
    simp [cols, frameTorus, extend, reindex_equiv j, reindex_equiv e, inv_diagonal, Ring.inverse,
      Pi.isUnit_iff, sq, ↓_root_.funext_iff, ↓diagTorus, ↓diagonal_apply, Matrix.one_apply]
  have h_diff : Differentiable ℂ scaled :=
    differentiable_apply_bind₁_pow_smul (ℓ.toLinearMap ∘ₗ polyVector _) _ P
  have mean_eq : mean (polyVector _ P) ⟨ℓ, hℓ⟩ = scaled 0 := by
    simp [mean, h_torus, ← h_diff.diffContOnCl.circleAverage (c := 0) (R := 1), circleAverage,
      circleMap]
  -- `evalCols` reads a polynomial in square matrices in the columns `cols` and applies `ℓ`. As `ℓ`
  -- is invariant, its value at the translate of `P₀` by `u` is `scaled 0` times powers of `det u`.
  let evalCols : MvPolynomial (InfinitePlace E × a × a) ℂ →ₗ[ℂ] ℂ :=
    ℓ.toLinearMap ∘ₗ polyVector _ ∘ₗ (renameRowsCols id cols).toLinearMap
  have h_average : scaled 0 = κ * evalCols (∏ τ, variableMinor τ id id ^ card (ι τ)) := by
    refine hκ evalCols (scaled 0) fun u ↦ ?_
    unfold scaled
    rw [← hℓ u]
    have h_det : ∏ τ, (u τ : Matrix a a ℂ).det ^ card (ι τ) ≠ 0 :=
      prod_ne_zero_iff.2 fun τ _ ↦ pow_ne_zero _ (GeneralLinearGroup.det_ne_zero _)
    simp [hγ, field, rename_eq_aeval, evalCols, P₀, principalMinor_of_forall,
      DiscreteSeries.principalMinor_of_forall_not, ↓bind₁_bind₁, ↓realPairWeil_polyVector,
      ↓prod_pair, ↓Nat.card_eq_fintype_card, Matrix.one_apply]
    -- Both substitutions keep the columns `cols`, mixed by `u`, and kill the other variables.
    congr
    simp [reindex_equiv j, reindex_equiv e, cols, extend, ↓_root_.funext_iff]
  -- For the standard frame, `det (η; x)` is the minor of `x` in the columns `e ∘ inr`.
  simpa [mean_eq, η, stackedDet_standardFrame, stackedDetProd, det_apply', evalCols, cols,
    ↓variableMinor] using h_average.symm

omit [NumberField E] in
/-- At each point `x` there are an `m × p` matrix `Y` and a number `d` with
`det (ξ; x τ) = d * det (ξ * Y)` for all `p × m` matrices `ξ`; here `ξ` is stacked over `x τ`, with
columns ordered by `e`. -/
lemma exists_eval_stackedDet_eq (e : p ⊕ a ≃ m) (τ : InfinitePlace E)
    (x : InfinitePlace E × a × m → ℂ) :
    ∃ (Y : m → p → ℂ) (d : ℂ), ∀ ξ : Matrix p m ℂ,
      (stackedDet τ ξ e).eval x = d * (ξ * of Y).det := by
  obtain ⟨Z, d, hZ⟩ := exists_det_fromCols_eq_mul_det e.symm fun i k ↦ x (τ, k, i)
  refine ⟨of.symm Zᵀ, d, fun ξ ↦ ?_⟩
  have h_eval : (stackedDet τ ξ e).eval x =
      ((ξ.fromRows (of fun i k ↦ x (τ, i, k))).submatrix id e).det := by
    rw [stackedDet, RingHom.map_det]
    congr 1
    ext (i | i) k <;> simp
  rw [h_eval, Equiv.apply_symm_apply, ← transpose_transpose ξ, ← transpose_mul, ← hZ ξᵀ,
    ← det_transpose, ← det_submatrix_equiv_self e]
  simp [det_apply', fromCols]

omit [DecidableEq n] [Fintype b] in
/-- Let `a` be non-empty and fix `f : p ⊕ l ≃ b`, `j : m ⊕ l ≃ n`, `e : p ⊕ a ≃ m`. For `p × m`
matrices `ξ τ i`, indexed by `ι τ` at each infinite place `τ`, `stackedDetProd e ξ` is the product
of the determinants of `ξ τ i` stacked over an `a × m` matrix of variables, and `matchedPoly f j ξ`
the product of the `det (ξ τ i * y_τ)`, with `y_τ` an `m × p` block of variables, and a fixed
polynomial. Both are finite combinations, with the same coefficients, of the same polynomials for
the unitary translates `frame k τ i = standardFrame e * (k τ)ᵀ` of `standardFrame e`, the `p × m`
matrix `(1 0)`, with `k τ` in U(`m`). -/
lemma exists_stackedDetProd_eq_sum_unitary (f : p ⊕ l ≃ b) (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)] [Nonempty a]
    (ξ : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) :
    let frame (k : GInf E (1 : m → ℤˣ)) (τ : InfinitePlace E) (_ : ι τ) : Matrix p m ℂ :=
      standardFrame e * (k τ : Matrix m m ℂ)ᵀ
    ∃ c : GInf E (1 : m → ℤˣ) →₀ ℂ,
      (stackedDetProd e ξ =
        c.sum fun (k : GInf E (1 : m → ℤˣ)) (z : ℂ) ↦ z • stackedDetProd e (frame k)) ∧
      matchedPoly f j ξ =
        c.sum fun (k : GInf E (1 : m → ℤˣ)) (z : ℂ) ↦ z • matchedPoly f j (frame k) := by
  -- By irreducibility, `∏ det (ξ τ i * Y τ)` is such a combination, the same for all `Y`.
  intro frame
  have h_card : card p < card m := by simp [← card_congr e, Fintype.card_pos]
  obtain ⟨c, hc⟩ : ∃ c : GInf E (1 : m → ℤˣ) →₀ ℂ,
      ∀ (S : Type) [CommRing S] [Algebra ℂ S] (Y : InfinitePlace E → m → p → S),
        pairedDetProd Y ξ = c.sum fun k z ↦ z • pairedDetProd Y (frame k) :=
    exists_pairedDetProd_eq_sum_unitary h_card (e.injective.comp inl_injective) ξ
  refine ⟨c, MvPolynomial.funext fun x ↦ ?_, ?_⟩
  · -- At the point `x`, `stackedDetProd e` is a fixed multiple of the product for complex `Y τ`.
    have h_point (τ : InfinitePlace E) : ∃ (Y : m → p → ℂ) (d : ℂ), ∀ ζ : Matrix p m ℂ,
        (stackedDet τ ζ e).eval x = d * (ζ * of Y).det := exists_eval_stackedDet_eq e τ x
    choose Y d hY using h_point
    have h_eval (ζ : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) :
        (stackedDetProd e ζ).eval x =
          (∏ τ : InfinitePlace E, d τ ^ card (ι τ)) * pairedDetProd Y ζ := by
      simp [stackedDetProd, pairedDetProd, hY, prod_mul_distrib]
    simp [h_eval, hc ℂ Y, Finsupp.sum, mul_sum, mul_left_comm]
  · -- `matchedPoly f j` is a fixed polynomial times the product for the matrices of variables.
    simp only [matchedPoly, hc, Finsupp.mul_sum, mul_smul_comm]

/-- Let `a` be non-empty, fix `f : p ⊕ l ≃ b`, `j : m ⊕ l ≃ n`, which give signs `+1` on `p`, `m`
and `-1` on `l` (`blockSigns`), and `e : p ⊕ a ≃ m`, and let `γ τ = card l - card (ι τ)`.

There is a polynomial `Q₀` such that every vector `v` has a number `κ` with the following property.
Let `ℓ g` be continuous functionals and `ℓ'` a linear form on polynomials such that (a)
`ℓ g (realPairWeil γ 0 (x₁, x₂) w) = ℓ (g x₁) w`; (b) `ℓ x v = ℓ' Q` whenever `x` carries the Fock
vector of `Q₀` to that of a polynomial `Q`. Then `κ * ℓ 1` at the Fock vector of
`stackedDetProd e η` is `ℓ' (matchedPoly f j η)` for all matrices `η`. -/
lemma exists_mul_apply_eq_apply_matchedPoly (f : p ⊕ l ≃ b) (j : m ⊕ l ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)] {γ : InfinitePlace E → ℤ}
    (hγ : γ = fun τ : InfinitePlace E ↦ (Fintype.card l - Fintype.card (ι τ) : ℤ))
    [DecidableEq b] [Nonempty a] :
    ∃ Q₀ : MvPolynomial (InfinitePlace E × n × b) ℂ, ∀ v : PairFock E (blockSigns j) (1 : a → ℤˣ),
      ∃ κ : ℂ,
      ∀ (ℓ : GInf E (blockSigns j) → PairFock E (blockSigns j) (1 : a → ℤˣ) →L[ℂ] ℂ)
        (ℓ' : MvPolynomial (InfinitePlace E × n × b) ℂ →ₗ[ℂ] ℂ),
      -- (a) `ℓ` is equivariant under the first group and invariant under the second
      (∀ (g : GInf E (blockSigns j)) (x : GInf E (blockSigns j) × GInf E (1 : a → ℤˣ))
          (w : PairFock E (blockSigns j) 1),
        ℓ g (realPairWeil γ 0 x w) = ℓ (g * x.1) w) →
      -- (b) `ℓ` at `v` matches `ℓ'` on the polynomial translates of `Q₀`
      (∀ (x : GInf E (blockSigns j)) (Q : MvPolynomial (InfinitePlace E × n × b) ℂ),
        realPairWeil (s := blockSigns f) γ 0 (1, x)
            (polyVector (realSigns E (homSigns (blockSigns f) (blockSigns j))) Q₀) =
          polyVector (realSigns E (homSigns (blockSigns f) (blockSigns j))) Q →
        ℓ x v = ℓ' Q) →
      ∀ η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ,
        κ * ℓ 1 (posFockVector j (stackedDetProd e η)) = ℓ' (matchedPoly (ι := ι) f j η) := by
  -- Take `Q₀ = matchedPoly η` for the standard frame `η`. On functionals invariant under the second
  -- group, the circle mean of `Ω v` is a multiple `κ` of the value at `stackedDetProd η`. This
  -- gives the identity for the unitary translates of `η`, and polarisation
  -- (`exists_stackedDetProd_eq_sum_unitary`) extends it to all matrices.
  let η (τ : InfinitePlace E) (_ : ι τ) : Matrix p m ℂ := standardFrame e
  let t : Circle → GInf E (1 : m → ℤˣ) := frameTorus E e
  let Ω (y : PairFock E (blockSigns j) (1 : a → ℤˣ)) (z : Circle) : PairFock E (blockSigns j) 1 :=
    (z⁻¹ : ℂ) ^ (card a * ∑ τ, card (ι τ)) •
      realPairWeil γ 0 (posBlockEmb j (t z), fun _ ↦ diagTorus 1 (const a z⁻¹)) y
  let c (τ : InfinitePlace E) : ℕ := card (ι τ)
  refine ⟨matchedPoly f j η, fun v ↦
    (exists_mul_eq_circle_mean j e hγ v (Ω := Ω v) fun _ ↦ rfl).imp
      fun κ hκ ℓ ℓ' hℓ h_match ↦ ?_⟩
  -- The identity for the translate of `η` by a unitary `k`.
  have h_unitary (k : GInf E (1 : m → ℤˣ)) :
      let ξ (τ : InfinitePlace E) (i : ι τ) : Matrix p m ℂ := η τ i * (k τ : Matrix m m ℂ)ᵀ
      κ * ℓ 1 (posFockVector j (stackedDetProd e ξ)) = ℓ' (matchedPoly f j ξ) := by
    intro ξ
    -- By `realPairWeil_matchedPoly`, `posBlockEmb j (k * t z)` carries `matchedPoly η` to a
    -- multiple of `matchedPoly (z⁻¹ ^ 2 • ξ)`, so `h_match` applies.
    have h_frame (z : Circle) (τ : InfinitePlace E) (i : ι τ) :
        η τ i * ((k * t z) τ : Matrix m m ℂ)ᵀ = (z⁻¹ : Circle).val ^ 2 • ξ τ i := by
      simp [η, ξ, ← ext_iff, Matrix.mul_apply, t, standardFrame, frameTorus, mul_comm, ↓diagTorus,
        Matrix.one_apply, ↓diagonal_apply]
    have h_transl (z : Circle) : ℓ (posBlockEmb j (k * t z)) v =
        ℓ' ((∏ τ, ((k * t z) τ : Matrix m m ℂ).det ^ c τ)⁻¹ •
          matchedPoly f j fun τ i ↦ (z⁻¹ : Circle).val ^ 2 • ξ τ i) := by
      exact h_match _ _ (by simp only [realPairWeil_matchedPoly f j hγ, h_frame, map_smul, c])
    calc
      _ = κ * ((∏ τ, (k τ : Matrix m m ℂ).det ^ c τ) • ℓ (posBlockEmb j k))
            (posFockVector j (stackedDetProd e η)) := by
        simpa [hℓ, c] using congrArg (fun w ↦ κ * ℓ (posBlockEmb j k) w)
          (realPairWeil_stackedDetProd j e hγ η k⁻¹ 1)
      _ = (2 * π)⁻¹ • ∫ θ in 0..2 * π,
            ((∏ τ, (k τ : Matrix m m ℂ).det ^ c τ) • ℓ (posBlockEmb j k)) (Ω v (.exp θ)) :=
        hκ _ (by simp [hℓ])
      _ = ℓ' (matchedPoly f j ξ) := by
        -- The integrand is constant: the powers of `z` and of `det k` cancel.
        have h_integrand (z : Circle) :
            ((∏ τ, (k τ : Matrix m m ℂ).det ^ c τ) • ℓ (posBlockEmb j k)) (Ω v z) =
              ℓ' (matchedPoly f j ξ) := by
          simp [Ω, hℓ, h_transl, matchedPoly_smul, t, det_frameTorus, c, pow_mul,
            ← prod_pow_eq_pow_sum, ← map_mul, mul_pow, prod_mul_distrib]
          -- What is left is an equation between powers of `z` and of `det k τ ≠ 0`.
          field_simp [↓prod_ne_zero_iff, GeneralLinearGroup.det_ne_zero]
          simp [pow_add, ← pow_mul, mul_pow, prod_mul_distrib, mul_comm, mul_left_comm, mul_assoc]
        simp [field, h_integrand]
  -- Both sides are linear in the polynomials, so the identity passes to combinations.
  intro ξ
  obtain ⟨w, h_stacked, h_matched⟩ := exists_stackedDetProd_eq_sum_unitary f j e ξ
  simp only [h_stacked, h_matched, map_finsuppSum, map_smul, Finsupp.mul_sum, mul_smul_comm]
  exact Finsupp.sum_congr fun k _ ↦ congrArg (w k • ·) (h_unitary k)

end New.Rows

end RealMatching

section ExplicitMatching

open MeasureTheory New WeilData Exchange Fock Fintype Space NumberField

namespace New.Rows

variable {E : Type} [Field E] [CMType E] [WeilData E] {n m a b p l : Type}
  [Fintype n] [DecidableEq n] [Fintype m] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype p] [DecidableEq p] [Fintype l] [DecidableEq l]

/-- Let `I_a` be the positive definite standard space `stdSpace E a` and let `Φ` be a function on
matrices modulo `𝔪`. The theta integral over `U(I_a)` with characters `α`, `β`, at a point `g` of
`U(S)`, is a continuous linear functional of the real part `w` of the datum `modDatum`, whose finite
part is given by `Φ`. -/
lemma exists_clm_eq_thetaIntegral_modDatum {s : n → ℤˣ} (S : Space E n s) (α β : AutChar E)
    {𝔪 : Modulus E} (Φ : Matrix a n 𝔪.ResidueRing → ℂ) :
    ∃ L : G E s → PairFock E s (1 : a → ℤˣ) →L[ℂ] ℂ,
      ∀ (g : G E s) (w : PairFock E s (1 : a → ℤˣ)),
        L g w = thetaIntegral S (stdSpace E a) α β (modDatum S (stdSpace E a) 𝔪 Φ w) g := by
  -- The theta integral is the lift of the constant function `1`, which is of rapid decay on a
  -- definite group; the datum is `w` tensored with a fixed finite part `φ`.
  have h_one : (fun _ : G E (1 : a → ℤˣ) ↦ (1 : ℂ)) ∈ (stdSpace E a).rapidFunctions :=
    (isAutomorphic_const _ 1).mem_rapidFunctions fun _ _ ↦ rfl
  obtain ⟨L, hL⟩ : ∃ L : G E s → 𝒮 (S.hom (stdSpace E a)) →L[ℂ] ℂ, ∀ f g,
      lift (pairThetaKer S (stdSpace E a) α β).swap f (fun _ ↦ (1 : ℂ)) g = L g f :=
    (pairThetaKer S (stdSpace E a) α β).swap.exists_clm_lift h_one
  let φ : 𝒮 (S.hom (stdSpace E a)) :=
    schrodingerOp (S.hom (stdSpace E a)) 𝔪.places (𝔪.liftFn (Φ ∘ vecToMatrix)) (vacElem _)
  refine ⟨fun g ↦ L g ∘L (integrated (S.hom (stdSpace E a))).flip φ, fun g w ↦ ?_⟩
  show L g (integrated _ w φ) = thetaIntegral S (stdSpace E a) α β (integrated _ w φ) g
  simp [← hL, lift, thetaIntegral, pairTheta]

omit [Fintype a] [DecidableEq a] in
/-- Let `𝔪` not be the unit ideal, and let `Φ`, `Ψ` be matched functions for `χ` (`AreMatched`). Fix
`g` in `G E t`. Integrate over the quotient of `G E s` by the rational points of `S`
(`quotMeasure`). The integrand is the theta kernel `modKernel` of `(S, T)` at `(x, g)`, twisted by
`α`, `β`, with data `Ψ`, `Q`. The integral is a linear form `ℓ` in the polynomial `Q`. -/
lemma exists_linearMap_eq_integral_modKernel {s : b → ℤˣ} {t : n → ℤˣ} (S : Space E b s)
    (T : Space E n t) (α β : AutChar E) {𝔪 : Modulus E} (h𝔪 : Nonempty 𝔪.places) {σ : b ⊕ a ≃ n}
    {χ : MulChar 𝔪.ResidueRing ℂ} {Φ : Matrix a n 𝔪.ResidueRing → ℂ}
    {Ψ : Matrix n b 𝔪.ResidueRing → ℂ} (h_matched : AreMatched ⊤ σ χ Φ Ψ) (g : G E t) :
    ∃ ℓ : MvPolynomial (InfinitePlace E × n × b) ℂ →ₗ[ℂ] ℂ,
      ∀ Q : MvPolynomial (InfinitePlace E × n × b) ℂ,
        ℓ Q = ∫ x : G E s, modKernel S T α β 𝔪 Ψ Q x g ∂S.quotMeasure := by
  -- `Ψ` lives on left invertible matrices, so the kernels are rapidly decreasing, hence integrable.
  have hΨ (y : Matrix n b 𝔪.ResidueRing) (hy : Ψ y ≠ 0) : HasLeftInv y := by
    obtain ⟨k, -, rfl⟩ := h_matched.supp_right y hy -- `y` is the matrix of first columns of `k`
    exact ⟨invFirstRows σ k, invFirstRows_mul_firstCols σ k⟩
  have h_int (Q : MvPolynomial (InfinitePlace E × n × b) ℂ) :
      Integrable (fun x : G E s ↦ modKernelBilin S T α β 𝔪 x g Ψ Q) S.quotMeasure :=
    (isRapid_modKernel S T α β h𝔪 hΨ Q g).integrable (by fun_prop [modKernel])
  exact ⟨{ toFun Q := ∫ x : G E s, modKernelBilin S T α β 𝔪 x g Ψ Q ∂S.quotMeasure
           map_add' Q Q' := by simp only [map_add, integral_add (h_int Q) (h_int Q')]
           map_smul' c Q := by simp [integral_const_mul] },
    fun Q ↦ rfl⟩ -- by definition of `modKernelBilin`

/-- Let `W` have `card l` negative signs and let `I_a` be the positive definite standard space
`stdSpace E a`. Let the character `α` be tame for `(𝔪, χ)` of weight `card l - card (ι τ)`. Let `Φ`
have a matched function `Ψ` for `χ⁻¹` (`AreMatched`): for invertible `k` modulo `𝔪` they vanish off
the rows `a` of `k⁻¹` and the columns `b` of `k` respectively, with `Φ = χ⁻¹ (det k) Ψ` there. Take
the theta kernel `modKernel` of `(W, I_a)` with the characters `α`, `1` and the data `Φ`,
`stackedDetProd e η`; `modKernelStdSpace` is its restriction to the finite points `h` of `U(I_a)`.
The integral of the kernel over `U(I_a)` is the class sum of this restriction: the sum of its values
over the double cosets of the rational points and of the integral finite points `stdLevel E a`, each
divided by the number of automorphisms of the class. -/
lemma integral_modKernel_stackedDetProd (j : m ⊕ l ≃ n) (W : Space E n (blockSigns j))
    (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]
    {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ}
    (h_tame : IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ)
    (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ)
    {Φ : Matrix a n 𝔪.ResidueRing → ℂ} {Ψ : Matrix n b 𝔪.ResidueRing → ℂ}
    (h_matched : AreMatched ⊤ σ χ⁻¹ Φ Ψ) (g : G E (blockSigns j)) :
    ∫ h : G E (1 : a → ℤˣ), modKernel W (stdSpace E a) α 1 𝔪 Φ
        (renameRowsCols id (j ∘ Sum.inl) (stackedDetProd e η)) g h ∂(stdSpace E a).quotMeasure =
      stdClassSum (stdLevel E a) fun h : Gf E a ↦
        modKernelStdSpace W α 1 𝔪 Φ (renameRowsCols id (j ∘ Sum.inl) (stackedDetProd e η)) g h := by
  classical
  set Q : MvPolynomial (InfinitePlace E × a × n) ℂ :=
    renameRowsCols id (j ∘ Sum.inl) (stackedDetProd e η)
  set K : G E (1 : a → ℤˣ) → ℂ := modKernel W (stdSpace E a) α 1 𝔪 Φ Q g with hK
  -- The kernel is invariant under right translation by the real points and by `stdLevel E a`, so
  -- its integral is a class sum. `h_weight` is the instance that `pairWeil_integrated_right` reads.
  obtain ⟨ψ, (h_weight : α.HasWeight _ ψ), -⟩ := h_tame.2
  -- The kernel does not depend on the real part of `h`, since `U(I_a)(ℝ)` fixes the vector of `Q`.
  have h_real (u : GInf E (1 : a → ℤˣ)) (h : Gf E a) : K (u, h) = K (1, h) := by
    have h_fixed : realPairWeil (s := blockSigns j)
        (fun τ : InfinitePlace E ↦ (card l - card (ι τ) : ℤ)) 0 (1, u) (polyVector _ Q) =
        polyVector _ Q := by
      simpa using realPairWeil_stackedDetProd j e rfl η 1 u
    simp only [hK, modKernel, modDatum]
    conv_rhs => rw [← h_fixed, ← pairWeil_integrated_right α, ← pairTheta_mul]
    simp
  -- Translation by `k` in `stdLevel E a` replaces `Φ` by `α (det k) Φ (k⁻¹ ·)`, which is `Φ` since
  -- `α (det k) = χ (det k)` and `Φ (k⁻¹ y) = χ (det k)⁻¹ Φ y`.
  have h_level : stdLevel E a ≤ rightStabilizer fun h : Gf E a ↦ K (1, h) := by
    intro k hk h
    have h_datum : ((α.val (detFin (1 : a → ℤˣ) k) : ℂ) •
        fun y : Matrix a n 𝔪.ResidueRing ↦ Φ ((𝔪.reductionGL ⟨k, hk⟩)⁻¹.val * y)) = Φ :=
          funext fun y ↦
      by simpa [h_tame.apply_det ⟨k, hk⟩, χ.inv_apply, Ring.inverse_inverse] using
        h_matched.left_mul (g := (𝔪.reductionGL ⟨k, hk⟩)⁻¹) (x := y) (by simp [mem_intGL])
    simp only [hK, modKernel_mul_stdLevel_right W (stdSpace E a) α 1 𝔪 ⟨k, hk⟩ Φ Q g 1 h, h_datum]
  have h_left : (stdSpace E a).Γ.FixesLeft K := (pairThetaKer W _ α 1).swap.theta_rat_mul
  rw [integral_quotMeasure_eq_classSum h_left (fun h ↦ integral_eq_const (.of_forall (h_real · h)))
    (stdLevel E a) h_level (by fun_prop [modKernel])]
  simp [hK]

/-- Let `W` and `V'` both have `card l` negative signs (`j` and `f` split their bases by sign), let
`I_a` be the positive definite standard space `stdSpace E a` with `a` non-empty, and let `σ` give
`n = b ⊕ a`; `e` orders the columns of the determinants, of which `ι τ` indexes those at the place
`τ`. There is a polynomial `Q₀` such that every real datum `v`, a vector in the Fock space
`PairFock` of `(W, I_a)`, has a number `c'` with the following property. Let the character `α` be
tame for `(𝔪, χ)` of weight `card l - card (ι τ)`, let `Φ`, `Ψ` be matched functions for `χ⁻¹`, and
suppose that at every point the theta integral over `U(I_a)` with datum `Φ`, `v` is `c` times the
integral over `U(V')` of the kernel with data `Ψ`, `Q₀`. Then `c'` times the class sum for `Φ`,
`stackedDetProd e η` is `c` times the integral for `Ψ`, `matchedPoly f j η`. Here
`stackedDetProd e η` is the product of the determinants of the `p × m` matrices `η τ i` stacked over
the variables `a × m`, and `matchedPoly f j η` the product of the `det (η τ i * y_τ)`, with `y_τ`
the block of `n × b` variables with both signs `+1`, and of powers of the determinants of the blocks
with both signs `-1`. The class sum `stdClassSum` runs over the double cosets of the finite points
of `U(I_a)` by the rational points and the integral points `stdLevel E a`, each weighted by the
inverse of its number of automorphisms. -/
lemma exists_stdClassSum_eq_of_exchange (f : p ⊕ l ≃ b) (V' : Space E b (blockSigns f))
    (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m) (j : m ⊕ l ≃ n) (W : Space E n (blockSigns j))
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)] [Nonempty a] :
    ∃ Q₀ : MvPolynomial (InfinitePlace E × n × b) ℂ,
      ∀ v : PairFock E (blockSigns j) (1 : a → ℤˣ), ∃ c' : ℂ,
      ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ →
      ∀ {Φ : Matrix a n 𝔪.ResidueRing → ℂ} {Ψ : Matrix n b 𝔪.ResidueRing → ℂ},
        AreMatched ⊤ σ χ⁻¹ Φ Ψ →
      ∀ c : ℂ,
        (∀ y : G E (blockSigns j),
          thetaIntegral W (stdSpace E a) α 1 (modDatum W (stdSpace E a) 𝔪 Φ v) y =
            c * ∫ x : G E (blockSigns f), modKernel V' W α α 𝔪 Ψ Q₀ x y ∂V'.quotMeasure) →
        ∀ (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (g : G E (blockSigns j)),
          c' * stdClassSum (stdLevel E a) (fun h : Gf E a ↦
              modKernelStdSpace W α 1 𝔪 Φ (renameRowsCols id (j ∘ Sum.inl) (stackedDetProd e η)) g
                h) =
            c * ∫ x : G E (blockSigns f),
              modKernel V' W α α 𝔪 Ψ (matchedPoly f j η) x g ∂V'.quotMeasure := by
  -- Both sides of the hypothesis are functionals of the real datum, so
  -- `exists_mul_apply_eq_apply_matchedPoly` moves it from `v`, `Q₀` to the products of
  -- determinants. The integral over `U(I_a)` is then a class sum.
  classical
  obtain ⟨Q₀, h_match_real⟩ := exists_mul_apply_eq_apply_matchedPoly f j e (ι := ι) rfl
  refine ⟨Q₀, fun v ↦ (h_match_real v).imp fun c' hc' ↦ ?_⟩
  intro 𝔪 α χ h_tame Φ Ψ h_matched c h_exchange η g
  -- The two functionals: `L (g * (y, 1))` of the real datum on the left and `ℓ'` of the polynomial
  -- on the right. `h_weight` is the instance that `pairWeil_integrated` reads.
  obtain ⟨ψ, (h_weight : α.HasWeight _ ψ), -⟩ := h_tame.2
  obtain ⟨L, hL⟩ := exists_clm_eq_thetaIntegral_modDatum (a := a) W α 1 Φ
  obtain ⟨ℓ', hℓ'⟩ := exists_linearMap_eq_integral_modKernel V' W α α h_tame.1 h_matched g
  have h_equivariant (y : GInf E (blockSigns j))
      (z : GInf E (blockSigns j) × GInf E (1 : a → ℤˣ)) (w : PairFock E (blockSigns j) 1) :
      L (g * (y, 1)) (realPairWeil (fun τ ↦ card l - card (ι τ)) 0 z w) =
        L (g * (y * z.1, 1)) w := by
    simp [hL, modDatum, ← pairWeil_integrated W (stdSpace E a) α 1, thetaIntegral_pairWeil,
      mul_assoc]
  have h_match : c' * L (g * (1, 1)) (posFockVector j (stackedDetProd e η)) =
      (c • ℓ') (matchedPoly f j η) := by
    refine hc' (fun y ↦ L (g * (y, 1))) (c • ℓ') h_equivariant (fun y Q hQ ↦ ?_) η
    -- If `y` carries `Q₀` to `Q`, this is the hypothesis at `g * (y, 1)`.
    have h_translate (x : G E (blockSigns f)) :
        modKernel V' W α α 𝔪 Ψ Q₀ x (g * (y, 1)) = modKernel V' W α α 𝔪 Ψ Q x g := by
      simp [modKernel, modDatum, ← hQ, ← pairWeil_integrated_right α α, ← pairTheta_mul]
    show L (g * (y, 1)) v = c * ℓ' Q
    rw [hL, h_exchange, hℓ']
    simp only [h_translate]
  rw [← integral_modKernel_stackedDetProd j W σ e h_tame η h_matched g, ← hℓ']
  rw [hL, Prod.mk_one_one, mul_one] at h_match
  exact h_match

/-- Explicit exchange of theta kernels. Index types stand for their cardinalities. Let `W` of rank
`n` and `V'` of rank `b` both have `l` negative signs (`j : m ⊕ l ≃ n` and `f : p ⊕ l ≃ b` split
their bases by sign), let `I_a` be the positive definite standard space, and let `n = b + a` (by
`σ`), `a = b + 2 d` and `n = 2 l + 2 s₀` with `s₀ ≥ 1`; `e : p ⊕ a ≃ m` orders the columns of the
determinants, of which `ι τ` indexes those at the place `τ`. The kernels carry the standard
characters: `υ ^ l` for `W` and `V'`, and `1` for `I_a`, where `υ` is `upsilonU1`, the character of
the Weil data on `U(1)`.

There are numbers `C > 0` and `c'`, possibly `c' = 0`, such that every character `α` of weight
`-card (ι τ)` that is tamely ramified exactly at the places of `𝔪 ≠ 1`, with character `χ` of the
residue ring, has a number `c` with (a) and (b). (a) `‖c‖² = C * lValueProd 𝔪.places ν⁻¹ d ≠ 0` for
`ν = α / υ ^ s₀`. Here `lValueProd 𝔪.places μ d`, for a character `μ`, is the norm factor
`(∏_{w ∣ 𝔪} Nw) ^ (d ^ 2)` times `∏_{1 ≤ z ≤ d} |L^S(z, μ)| ^ 2`, where `L^S(z, μ)` is the Euler
product at `z` of the base change of `μ` outside the places `S` of `𝔪` and their conjugates.
(b) For all matrices `η`, all `g` and all matched functions `Φ`, `Ψ` for `χ⁻¹` (`AreMatched`: for
invertible `k` modulo `𝔪` they vanish off the rows `a` of `k⁻¹` and the columns `b` of `k`
respectively, with `Φ = χ⁻¹ (det k) Ψ` there), the number `c'` times the class sum at the level
`stdLevel E a` over finite points `h` of `U(I_a)` of `α (det h)` times the kernel of `(W, I_a)` with
data `Φ`, `stackedDetProd e η` (read in the variables `a × n` through `j`) equals `c α (det g)`
times the integral over `x` in `U(V')` of `α (det x)⁻¹` times the kernel of `(V', W)` with data `Ψ`,
`matchedPoly f j η`. The first polynomial is the product of the determinants of `η τ k` stacked over
the `a × m` matrix of variables; the second is the product of the `det (η τ k * y_τ)`, for `y_τ` the
`m × p` block of variables with positive signs, and of powers of the determinants of the `l × l`
blocks with negative signs. -/
theorem exists_stdClassSum_eq_mul_integral_modKernel (j : m ⊕ l ≃ n) (W : Space E n (blockSigns j))
    (f : p ⊕ l ≃ b) (V' : Space E b (blockSigns f)) (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m)
    {d s₀ : ℕ} (hd : card a = card b + 2 * d)
    (hs₀ : card n = 2 * card l + 2 * s₀) (hs₀_pos : 1 ≤ s₀)
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)] :
    ∃ C : ℝ, 0 < C ∧ ∃ c' : ℂ,
      ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ -card (ι τ)) χ →
      ∃ c : ℂ,
        -- (a) the size of `c`
        ‖c‖ ^ 2 = C * lValueProd 𝔪.places (α / upsilonU1 ^ s₀)⁻¹ d ∧
        C * lValueProd 𝔪.places (α / upsilonU1 ^ s₀)⁻¹ d ≠ 0 ∧
        -- (b) the class sum for `I_a` against the integral over the group of `V'`
        ∀ (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (g : G E (blockSigns j))
          (Φ : Matrix a n 𝔪.ResidueRing → ℂ) (Ψ : Matrix n b 𝔪.ResidueRing → ℂ),
            AreMatched ⊤ σ χ⁻¹ Φ Ψ →
          c' * stdClassSum (stdLevel E a) (fun h : Gf E a ↦
              α.val (detFin (1 : a → ℤˣ) h) *
                modKernelStdSpace W (upsilonU1 ^ card l) 1 𝔪 Φ
                  (renameRowsCols id (j ∘ Sum.inl) (stackedDetProd e η)) g h) =
            c * α.val g.det *
              ∫ x : G E (blockSigns f),
                (α.val x.det : ℂ)⁻¹ *
                  modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 Ψ
                    (matchedPoly f j η) x g ∂V'.quotMeasure := by
  -- The exchange identity for the polynomial `Q₀` of `exists_stdClassSum_eq_of_exchange` gives `C`,
  -- a real datum `v` and `c`. That lemma moves it from `v`, `Q₀` to the products of determinants,
  -- at the cost of the factor `c'`.
  classical
  have h_card : card n = card b + card a := by rw [← card_congr σ, card_sum]
  have h_neg : negCount (blockSigns j) = card l := by simp [negCount]
  have h_nonempty : Nonempty a := card_pos_iff.1 (by omega)
  obtain ⟨Q₀, h_transfer⟩ := exists_stdClassSum_eq_of_exchange f V' σ e j W ι
  obtain ⟨C, hC, v, -, h_exch⟩ :=
    exchange_identity W (stdSpace E a) V' σ (by simp [negCount]) hd
      (μ := fun τ : InfinitePlace E ↦ card (ι τ) + s₀) (by omega) (fun τ ↦ by omega)
      fun k : ℕ ↦ fockMoment_polyVector_ne_top k Q₀
  obtain ⟨c', hc'⟩ := h_transfer v
  refine ⟨C, hC, c', fun {𝔪 α χ} hα ↦ ?_⟩
  set ν : AutChar E := α / upsilonU1 ^ s₀ with hν
  have h_tame_inv : IsTameFor 𝔪 ν⁻¹ (fun τ : InfinitePlace E ↦ card (ι τ) + s₀) χ⁻¹ := by
    rw [hν, inv_div, div_eq_inv_mul]
    simpa [Pi.add_def, Pi.neg_def] using hα.inv.mul (hasWeight_upsilonU1_pow s₀)
  obtain ⟨c, hc_norm, h_size_ne, hc⟩ := h_exch 𝔪 ν⁻¹ χ⁻¹ h_tame_inv
  refine ⟨c, hc_norm, h_size_ne, fun η g Φ Ψ h_matched ↦ ?_⟩
  -- In the exchange identity `W` and `V'` have the character `γ = υ ^ l α`, and `I_a` has `1`.
  set γ : AutChar E := upsilonU1 ^ card l * α with hγ
  have h_tame : IsTameFor 𝔪 γ (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ := by
    rw [hγ, mul_comm]
    simpa [Pi.add_def, neg_add_eq_sub] using hα.mul (hasWeight_upsilonU1_pow (card l))
  have h_rank : rankTwist ν⁻¹⁻¹ n = γ := by
    rw [inv_inv, rankTwist, show card n / 2 = s₀ + card l by omega, pow_add, ← mul_assoc, hν,
      div_mul_cancel, mul_comm]
  have h_split : (1 : AutChar E).spaceChar (card a) * γ.spaceChar (card b) = ν⁻¹.baseChange⁻¹ := by
    rw [← map_inv, ← spaceChar_rankTwist (n := n) ⟨card l + s₀, by omega⟩, h_rank, h_card]
    simp [AutChar.spaceChar, pow_add, mul_comm (υ ^ card a)⁻¹, mul_assoc]
  have h_exchange (y : G E (blockSigns j)) :
      thetaIntegral W (stdSpace E a) γ 1 (modDatum W (stdSpace E a) 𝔪 Φ v) y =
        c * ∫ x : G E (blockSigns f), modKernel V' W γ γ 𝔪 Ψ Q₀ x y ∂V'.quotMeasure := by
    simpa only [h_rank, modKernel] using hc 1 γ h_split Φ Ψ h_matched y
  -- Twisting the standard characters by `α` multiplies the kernels by values of `α`.
  have h_left (Q : MvPolynomial (InfinitePlace E × a × n) ℂ) (h : Gf E a) :
      α.val (detFin (1 : a → ℤˣ) h) * modKernelStdSpace W (upsilonU1 ^ card l) 1 𝔪 Φ Q g h =
        modKernelStdSpace W γ 1 𝔪 Φ Q g h := by
    simpa using (modKernel_twist W (stdSpace E a) (upsilonU1 ^ card l) 1 𝔪 α 1 Φ Q g (1, h)).symm
  have h_right (Q : MvPolynomial (InfinitePlace E × n × b) ℂ) (x : G E (blockSigns f)) :
      α.val g.det * ((α.val x.det : ℂ)⁻¹ *
          modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 Ψ Q x g) =
        modKernel V' W γ γ 𝔪 Ψ Q x g := by
    rw [modKernel_twist, div_eq_mul_inv, mul_assoc]
  rw [mul_assoc c, ← integral_const_mul]
  simp only [h_left, h_right]
  exact hc' h_tame h_matched c h_exchange η g

/-- Index types stand for their cardinalities. Let `W` of rank `n` and `V'` of rank `b` both have
`l` negative signs, let `I_a` be the positive definite standard space, and let `n = b + a` (by `σ`),
`a = b + 2 d` and `2 l + 2 ≤ n`; `e : p ⊕ a ≃ m` orders the columns of the determinants. The finite
sets `ι τ` index the determinants at the infinite place `τ`, and `η` gives one `p × m` matrix for
each of them.

There is a number `C`, which may be `0`, with the following property. Every character `α` of weight
`l - card (ι τ)` that is tame for `(𝔪, χ)` has a number `c` with (a) and (b). (a)
`‖c‖² = C / lValueProd 𝔪.places μ d` for `μ = α⁻¹ υ ^ (b + d)`, where `υ` is `upsilonU1`, the
character of the Weil data on `U(1)`, and the denominator, which is non-zero here, is `(∏_{w ∣ 𝔪}
Nw) ^ (d ^ 2) * ∏_{1 ≤ z ≤ d} |L^S(z, μ)| ^ 2`, with `L^S` the Euler product of the base change of
`μ` outside the places `S` of `𝔪` and their conjugates. (b) Let `η`, `β`, `g` be given and let `Φ`,
`Ψ` be matched functions for `χ⁻¹` (`AreMatched`: for invertible `k` modulo `𝔪` they vanish off the
rows `a` of `k⁻¹` and the columns `b` of `k` respectively, with `Φ = χ⁻¹ (det k) Ψ` there). Then `c`
times the class sum over `U(I_a)` of the kernel of `(W, I_a)` with characters `α`, `β` and data `Φ`,
`stackedDetProd e η` equals the integral over `U(V')` of the kernel of `(V', W)` with characters
`α / β`, `α` and data `Ψ`, `matchedPoly f j η`. -/
lemma exists_mul_stdClassSum_eq_integral_modKernel {s : n → ℤˣ} (W : Space E n s) (f : p ⊕ l ≃ b)
    (V' : Space E b (blockSigns f)) (σ : b ⊕ a ≃ n) (e : p ⊕ a ≃ m) (j : m ⊕ l ≃ n)
    (hj : s = blockSigns j) {d : ℕ} (hd : card a = card b + 2 * d) (hn : 2 * card l + 2 ≤ card n)
    (ι : InfinitePlace E → Type) [∀ τ : InfinitePlace E, Fintype (ι τ)] :
    ∃ C : ℝ,
      ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ card l - card (ι τ)) χ →
      ∃ c : ℂ,
        -- (a) the size of the constant
        ‖c‖ ^ 2 = C / lValueProd 𝔪.places (α⁻¹ * upsilonU1 ^ (card b + d)) d ∧
        -- (b) `c` times the class sum for `I_a` is the integral over the group of `V'`
        ∀ (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ)
          {Φ : Matrix a n 𝔪.ResidueRing → ℂ} {Ψ : Matrix n b 𝔪.ResidueRing → ℂ},
            AreMatched ⊤ σ χ⁻¹ Φ Ψ →
          ∀ (β : AutChar E) (g : G E s),
          c * stdClassSum (stdLevel E a) (fun h : Gf E a ↦
              modKernelStdSpace W α β 𝔪 Φ (renameRowsCols id (j ∘ Sum.inl) (stackedDetProd e η)) g
                h) =
            ∫ x : G E (blockSigns f),
              modKernel V' W (α / β) α 𝔪 Ψ (matchedPoly f j η) x g ∂V'.quotMeasure := by
  -- Apply `exists_stdClassSum_eq_mul_integral_modKernel` to `α₀ = α / υ ^ l` and divide by `c₀`;
  -- both kernels differ from the standard ones by values of `α₀` and by `β (det g)⁻¹`.
  subst hj
  have h_card : card n = card b + card a := by rw [← card_congr σ, card_sum]
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, card b + d = s₀ + card l := ⟨card b + d - card l, by omega⟩
  obtain ⟨C, -, c', h_data⟩ :=
    exists_stdClassSum_eq_mul_integral_modKernel j W f V' σ e hd (s₀ := s₀) (by omega) (by omega) ι
  refine ⟨‖c'‖ ^ 2 / C, fun {𝔪 α χ} hα ↦ ?_⟩
  obtain ⟨α₀, rfl⟩ : ∃ α₀, α = upsilonU1 ^ card l * α₀ := ⟨_, (mul_inv_cancel_left _ α).symm⟩
  have h_tame : IsTameFor 𝔪 α₀ (fun τ : InfinitePlace E ↦ -card (ι τ)) χ := by
    -- Multiplying `α` by `υ ^ (-l)` lowers its weight by `l` and leaves the tame part.
    simpa [Pi.add_def, sub_add_eq_add_sub, zpow_neg, mul_comm (upsilonU1 ^ card l) α₀] using
      hα.mul (hasWeight_upsilonU1_zpow (-card l))
  obtain ⟨c₀, hc₀_norm, h_size_ne, hc₀⟩ := h_data h_tame
  have h_char : (upsilonU1 ^ card l * α₀)⁻¹ * upsilonU1 ^ (card b + d) =
      (α₀ / upsilonU1 ^ s₀)⁻¹ := by
    rw [hs₀, pow_add, inv_div, mul_inv, mul_comm (upsilonU1 ^ s₀), mul_mul_mul_comm,
      inv_mul_cancel, one_mul, div_eq_inv_mul]
  have hc₀_ne : c₀ ≠ 0 := fun h_zero ↦ h_size_ne (hc₀_norm.symm.trans (by simp [h_zero]))
  refine ⟨c' / c₀, ?_, fun η Φ Ψ h_matched β g ↦ ?_⟩
  · rw [norm_div, div_pow, hc₀_norm, div_div, h_char]
  have h_left (Q : MvPolynomial (InfinitePlace E × a × n) ℂ) (h : Gf E a) :
      modKernelStdSpace W (upsilonU1 ^ card l * α₀) β 𝔪 Φ Q g h =
        (β.val g.det : ℂ)⁻¹ *
          (α₀.val (detFin (1 : a → ℤˣ) h) * modKernelStdSpace W (upsilonU1 ^ card l) 1 𝔪 Φ Q g
            h) := by
    simpa [div_eq_inv_mul, mul_assoc] using
      modKernel_twist W (stdSpace E a) (upsilonU1 ^ card l) 1 𝔪 α₀ β Φ Q g (1, h)
  have h_right (Q : MvPolynomial (InfinitePlace E × n × b) ℂ) (x : G E (blockSigns f)) :
      modKernel V' W (upsilonU1 ^ card l * α₀ / β) (upsilonU1 ^ card l * α₀) 𝔪 Ψ Q x g =
        (β.val g.det : ℂ)⁻¹ * α₀.val g.det * ((α₀.val x.det : ℂ)⁻¹ *
          modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 Ψ Q x g) := by
    rw [mul_div_assoc, modKernel_twist, div_eq_mul_inv]
    simp [div_eq_inv_mul, mul_assoc]
  simp only [h_left, h_right, ← mul_classSum, integral_const_mul]
  -- By `hc₀` the class sum, times `c'`, is `c₀ α₀ (det g)` times the integral, and `c₀` cancels.
  calc
    _ = (β.val g.det : ℂ)⁻¹ / c₀ * (c' * classSum (stdSpace E a).Γf (stdLevel E a) fun h : Gf E a ↦
          α₀.val (detFin (1 : a → ℤˣ) h) * modKernelStdSpace W (upsilonU1 ^ card l) 1 𝔪 Φ
            (renameRowsCols id (j ∘ Sum.inl) (stackedDetProd e η)) g h) := by ring
    _ = (β.val g.det : ℂ)⁻¹ / c₀ * (c₀ * α₀.val g.det * ∫ x : G E (blockSigns f),
          (α₀.val x.det : ℂ)⁻¹ * modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 Ψ
            (matchedPoly f j η) x g ∂V'.quotMeasure) := by rw [hc₀ η g Φ Ψ h_matched]
    _ = _ := by field_simp

/-- Let `b` be empty, so that `σ` identifies `a` with `n`. The functions `χ ∘ det` on `a × n`
matrices and `1` on `n × b` matrices are matched functions for `χ⁻¹` (`AreMatched`): they live on
the rows of the inverses and on the columns of invertible matrices, with values differing by `χ⁻¹`
of the determinant. -/
lemma areMatched_det_one [IsEmpty b] (σ : b ⊕ a ≃ n) {R : Type} [CommRing R] (χ : MulChar R ℂ) :
    AreMatched ⊤ σ χ⁻¹ (fun x : Matrix a n R ↦ χ (x.submatrix id (σ ∘ Sum.inr)).det)
      (1 : Matrix n b R → ℂ) := by
  -- These are the matched functions of `areMatched_block` for the constant function `1`.
  have h_row : (fun x : Matrix a n R ↦ χ (x.submatrix id (σ ∘ Sum.inr)).det) =
      blockRowDatum σ χ⁻¹ 1 := by
    simp [funext_iff, blockRowDatum, Matrix.toCols₂, Matrix.submatrix]
  have h_col : (1 : Matrix n b R → ℂ) = blockColDatum σ χ⁻¹ 1 := by
    simp [funext_iff, blockColDatum, Matrix.det_isEmpty]
  simpa only [h_row, h_col] using areMatched_block σ χ⁻¹ 1

omit [WeilData E] in
/-- Let `V'` be a hermitian space over the CM field `E` of rank zero (`b` is empty), with signs `t`
at the infinite places. The quotient of its adelic unitary group `G E t` by the rational points,
with the measure `quotMeasure`, has volume `1`. -/
lemma integral_one_quotMeasure_of_isEmpty [IsEmpty b] {t : b → ℤˣ} (V' : Space E b t) :
    ∫ _ : G E t, (1 : ℂ) ∂V'.quotMeasure = 1 := by
  -- The space is definite, so the volume is a class sum; the group is trivial, so there is one
  -- class, with one automorphism.
  obtain rfl : t = 1 := Subsingleton.elim t 1
  have h_sub : Subsingleton (DoubleCoset.Quotient (V'.Γf : Set (Gf E b)) (stdLevel E b)) :=
    Quotient.mk''_surjective.subsingleton
  have h_class : Unique (DoubleCoset.Quotient (V'.Γf : Set (Gf E b)) (stdLevel E b)) :=
    uniqueOfSubsingleton (DoubleCoset.mk V'.Γf (stdLevel E b) 1)
  have h_left : V'.Γ.FixesLeft (fun _ : G E (1 : b → ℤˣ) ↦ (1 : ℂ)) := fun _ _ _ ↦ rfl
  have h_level : stdLevel E b ≤ rightStabilizer fun _ : Gf E b ↦ (1 : ℂ) := fun _ _ _ ↦ rfl
  rw [integral_quotMeasure_eq_classSum h_left (by simp) (stdLevel E b) h_level
    continuous_const, classSum, finsum_unique, Nat.card_unique]
  simp

omit [WeilData E] [DecidableEq n] [Fintype b] [DecidableEq b] in
/-- For `b` empty the polynomial `matchedPoly` is `1`, being a product of empty determinants. -/
lemma matchedPoly_of_isEmpty [IsEmpty b] (f : p ⊕ l ≃ b) (j : m ⊕ l ≃ n)
    {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]
    (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) :
    matchedPoly f j η = 1 := by
  have hp : IsEmpty p := Function.isEmpty (f ∘ Sum.inl)
  have hl : IsEmpty l := Function.isEmpty (f ∘ Sum.inr)
  simp [matchedPoly, pairedDetProd, variableMinor, Matrix.det_isEmpty]

/-- Let `V'`, `W` be hermitian spaces over the CM field `E` with signs `t`, `s` at the infinite
places, and let `V'` have rank zero. The theta kernel `modKernel` of `(V', W)` twisted by the
characters `α`, `β` of the norm-one ideles, for the constant function `1` modulo `𝔪` and the
constant polynomial `1`, takes the value `α (det g)` at `(x, g)`: the theta series is a sum over
the zero space. -/
lemma modKernel_one_of_isEmpty [IsEmpty b] {t : b → ℤˣ} {s : n → ℤˣ} (V' : Space E b t)
    (W : Space E n s) (α β : AutChar E) (𝔪 : Modulus E) (x : G E t) (g : G E s) :
    modKernel V' W α β 𝔪 1 1 x g = α.val g.det := by
  obtain rfl : x = 1 := Subsingleton.eq_one x
  have h_triv : G.onHom ((1 : G E t), g) = 1 := Subsingleton.eq_one _
  have h_coe (z : Circle) : Circle.coeHom z = (z : ℂ) := rfl
  have h_char : pairChar α β ((1 : G E t), g) = (α.val g.det : ℂ) := by
    simp [pairChar, h_coe]
  -- The datum is the vacuum, and the only lattice vector is `0`.
  have h_vac : (V'.hom W).vacElem 0 = 1 := by
    simp [vacElem_apply_eq_prod_lineTheta, funext_iff, Fintype.prod_empty]
  simp [modKernel, modDatum, pairTheta, pairWeil, h_triv, h_vac, Modulus.liftFn_one,
    schrodingerOp_boxIndicator, Modulus.isConjDisjoint_places]

/-- For a space `V'` of rank zero and a hermitian space `W` with signs `s`, the integral over the
quotient of `U(V')` by its rational points (`quotMeasure`) of `α (det x)⁻¹` times the theta kernel
`modKernel` of `(V', W)` at `(x, g)`, with both characters `υ ^ l` (`upsilonU1` is `υ`) and data the
constant function `1` modulo `𝔪` and `matchedPoly f j η` (here the constant polynomial `1`), is
`1`. -/
lemma integral_modKernel_matchedPoly_of_isEmpty [IsEmpty b] {s : n → ℤˣ} (W : Space E n s)
    (f : p ⊕ l ≃ b) (V' : Space E b (blockSigns f)) (j : m ⊕ l ≃ n) {𝔪 : Modulus E}
    (α : AutChar E) {ι : InfinitePlace E → Type} [∀ τ : InfinitePlace E, Fintype (ι τ)]
    (η : (τ : InfinitePlace E) → ι τ → Matrix p m ℂ) (g : G E s) :
    ∫ x : G E (blockSigns f),
        (α.val x.det : ℂ)⁻¹ *
          modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 1 (matchedPoly f j η) x g
        ∂V'.quotMeasure = 1 := by
  have hl : IsEmpty l := Function.isEmpty (f ∘ Sum.inr)
  have h_integrand (x : G E (blockSigns f)) : (α.val x.det : ℂ)⁻¹ *
      modKernel V' W (upsilonU1 ^ card l) (upsilonU1 ^ card l) 𝔪 1 (matchedPoly f j η) x g = 1 := by
    simp [matchedPoly_of_isEmpty, modKernel_one_of_isEmpty, Subsingleton.eq_one x]
  simpa only [h_integrand] using integral_one_quotMeasure_of_isEmpty V'

end New.Rows

end ExplicitMatching

end

end GrhPort3

-- New.OneLift.ComparisonOperator.GluedLattices
section GrhPort4

/-!
# Gluing: residue rings, divided lattices, the congruence group and glued lattices

This file sets up the change of lattice at the chosen places for a divided splitting
`V : New.Rows.DividedSplitting N m a O z` of `V = V″ ⊕ V°`. It introduces the residue rings
modulo `ϖ²` and `ϖ²Q`, the conjugate kernel vector and the kernel summed over classes. It then
defines divided lattices, the congruence group of matrices that are `1` modulo `ϖ`, and product
forms. It constructs, for every matrix `s` modulo `ϖ²`, a lattice glued for `s`, and writes the
datum of the lift at `γ⁻¹ x` as a sum over the congruence group.

Here `O` is a descent pair with the space `W = O.W` of rank `r`. `N` indexes `V″`, `m` indexes
`V°`, `z : r ↪ m` marks `r` basis vectors of `V°`, and `a` indexes the rows of a matrix `s` modulo
`ϖ²`, the linear forms on `V″` on which a finer congruence is imposed. The idele `ϖ = O.genIdele`
generates the product of the chosen places `O.chosenPlace i`, and `Q` is the product of the places
`O.twistPlace i`. We write `(1; 0)` for an inclusion matrix `New.inclMatrix` with `r` columns.
The datum of the theta lift from `W` to `V` asks for `x ≡ (1; 0)` modulo `ϖ`. A product datum asks
for conditions modulo `ϖ²` on the two blocks of `x`. The lattice that connects them is spanned by
the columns of the matrix that is `(1; 0)` on both summands, by `L″_s = {u | s u ≡ 0 modulo ϖ}` in
`V″` and by `ϖ` times the standard lattice of `V°`. The matrix of a basis is called `γ`, and it is
handled through the integral matrix `ϖ γ⁻¹`.

## Main definitions and results

* `New.Rows.DividedLattice`, `New.Rows.DividedLattice.reducedInverse`: a point `γ` of G_f supported
  at the chosen places such that `ϖ γ⁻¹` is integral, and the reduction of `ϖ γ⁻¹` modulo `ϖ²`.
* `New.Rows.DividedSplitting.congruenceGroup`: the invertible `r × r` matrices modulo `ϖ²` that are
  `1` modulo `ϖ`.
* `New.Rows.DividedSplitting.productForm`: the form supported on the class of `(h, h°) γ` with the
  product of two vectors as its value. The product of vectors is `New.Rows.cartanProduct`.
* The datum. `New.Rows.DividedSplitting.exists_isGlued`: for every `s` there is a lattice glued for
  `s`. `New.Rows.DividedSplitting.IsGlued.indicator_eq_sum`: the datum of the lift at `γ⁻¹ x` is the
  sum of the translates of the product datum under the congruence group.

Notions from other files:
* `New.DescentPair`: A descent pair: chosen places and twist places, a space W of rank r with
  numbered basis vectors, an embedding of indices into n > r, two diagrams given by their numbers of
  columns of each height, and a character μ whose tame part, a character `O.tamePart w` of the
  residue field at each place w, is trivial off these places.
* `New.LevelPlaces.levelModulus`: `levelModulus c` is the modulus ϖ^c·Q, and `levelModulus c false`
  is ϖ^c.
* `New.inclMatrix`: For a map u: m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.
* `New.Rows.liftMod`: A chosen lift of an invertible matrix modulo an ideal to an integral point of
  G_f that is 1 outside the places dividing the ideal and their conjugates.
-/

noncomputable section

namespace New.Rows

/-!
## Residue rings modulo ϖ² and ϖ²Q and the divided splitting

* `New.Rows.DividedSplitting.genResidue_smul_eq_inclMatrix_iff`: a matrix agrees with an inclusion
  matrix modulo `ϖ²` after multiplication by `ϖ` exactly when they agree at every chosen place.
-/

section DividedSplitting

open Matrix NumberField Ideal Modulus Set Gf Sum LevelPlaces Quotient

section

variable {E r n N m a : Type} [Field E] [NumberField E] [IsCMField E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] [Fintype N] [Fintype m] {S : LevelPlaces E}

/-- The modulus `ϖ²`, the square of the product of the chosen places of `S`. -/
abbrev _root_.New.LevelPlaces.chosenModulusSq (S : LevelPlaces E) : Modulus E :=
  S.levelModulus 2 false

/-- The block diagonal matrix of two integral unitary matrices, reindexed by `ε`, is integral. Its
reduction along a homomorphism `f` from the integral finite adeles is the block diagonal matrix of
the two reductions. -/
lemma map_block_eq_blockGL [DecidableEq m] [DecidableEq N] {R : Type*} [CommRing R] (f : Ô E →+* R)
    (ε : N ⊕ m ≃ n) (k : stdLevel E N) (l : stdLevel E m) :
    ∃ h, stdLevel.map (S := R) n f ⟨U.block ε (k, l), h⟩ =
      reindexGL ε (blockGL (stdLevel.map N f k, stdLevel.map m f l)) := by
  -- Compare entries, indexed through `ε` by the indices of the two blocks.
  refine ⟨?_, ?_⟩
  · simp [mem_stdLevel, mem_stdLevel.1, reindex_equiv ε]
  · simp [Units.ext_iff, ← ext_iff, reindex_equiv ε, ← ZeroMemClass.zero_def]

/-- The ideal `ϖ² Q` is contained in `ϖ²`, where `ϖ` generates the product of the chosen places
and `Q` is the product of the twist places of `S`. -/
lemma levelModulus_ideal_le : (S.levelModulus 2).ideal ≤ S.chosenModulusSq.ideal :=
  mul_mono_right (by simp)

/-- For `c ≠ 0`, the places dividing the `c`-th power of the product of the chosen places of `S`
are the chosen places. -/
lemma places_levelModulus_false {c : ℕ} [NeZero c] :
    (S.levelModulus c false).places = range S.chosenPlace := by
  ext w
  simp [Modulus.places, levelModulus, IsPrime.pow_le_iff, NeZero.ne, prod_places_le_iff]

/-- The reduction homomorphism from the residue ring modulo `ϖ² Q` to that modulo `ϖ²`. -/
abbrev reduceToChosenModulusSq : (S.levelModulus 2).ResidueRing →+* S.chosenModulusSq.ResidueRing :=
  factor levelModulus_ideal_le

/-- The chosen lift `liftMod B` to G_f of an invertible matrix `B` modulo `ϖ²` is supported at the
chosen places of `S`, whose product `ϖ` generates. -/
lemma liftMod_mem_supportedOn (B : GL n S.chosenModulusSq.ResidueRing) :
    ↑(liftMod B) ∈ supportedOn n (range S.chosenPlace) := by
  grind [places_levelModulus_false, liftMod]

end

variable {E r n : Type} (N m a : Type) [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [Fintype N] [Fintype m] {S : LevelPlaces E} (O : DescentPair E r n)

/-- A point `k` of G_f supported at the chosen places of `S` is `1` at every twist place of `S`. -/
lemma atPlace_twistPlace_eq_one [DecidableEq n]
    {k : Gf E n} (hk : k ∈ supportedOn n (range S.chosenPlace))
    (i : S.TwistIndex) : k.atPlace (S.twistPlace i) = 1 := by
  obtain ⟨h_inj, h_conj⟩ := S.apart
  -- Neither `S.twistPlace i` nor its conjugate is one of the places `S.chosenPlace j`.
  have h_ne (j : S.ChosenIndex) :
      S.chosenPlace j ≠ S.twistPlace i ∧ S.chosenPlace j ≠ star (S.twistPlace i) :=
    ⟨fun h ↦ Sum.inl_ne_inr (h_inj (a₁ := inl j) (a₂ := inr i) h),
      (h_conj (inr i) (inl j)).symm⟩
  simp_all

/-! ### The splitting and the generator `ϖ` -/

/-- A splitting `N ⊕ m ≃ n` of the indices of `V = V″ ⊕ V°` with embeddings of `r` and of `a` in
`N`, with `O.incl` landing in `N` through the embedding of `r`. The diagram `O.colsPlus` for `V″`
and the diagram `O.colsMinus` for `V°` satisfy `New.Rows.HasColumnsBelow`: each column of height
below the rank of `V` has height below the rank of the summand. -/
structure DividedSplitting (z : r ↪ m) extends ε : N ⊕ m ≃ n where
  /-- The `r` indices of `V″` that form the top block of a datum. -/
  fixedEmb : r ↪ N
  /-- The embedding `O.incl` lands in `V″`, where it is given by `fixedEmb`. -/
  equiv_inl_fixedEmb (i : r) : ε (inl (fixedEmb i)) = O.incl i
  /-- As many indices of `V″` as `a` has elements. After a change of basis these are the directions
  in which the lattice of `V″` is made smaller. -/
  dividedEmb : a ↪ N
  /-- The diagram `O.colsPlus` has no column of a height `h` with `#N ≤ h < #n`, and `O.colsMinus`
  none with `#m ≤ h < #n`. -/
  hasColumnsBelow : HasColumnsBelow n N O.colsPlus ∧ HasColumnsBelow n m O.colsMinus

/-- The integral idele `ϖ` that generates the product of the chosen places of `O`. It equals `1` at
all other places. -/
def _root_.New.DescentPair.genIdele : (𝔸f E)ˣ := (O.levelModulus 1 false).generator

/-- The idele `ϖ = O.genIdele` as an element of the ring `Ô E` of integral finite adeles. -/
abbrev _root_.New.DescentPair.genIntAdele : Ô E :=
  ⟨O.genIdele, (generator_spec (O.levelModulus 1 false)).1⟩

variable {N m a O} {z : r ↪ m}

lemma genIdele_apply_of_notMem {w : FinPlace E} (hw : w ∉ range O.chosenPlace) :
    O.genIdele.val w = 1 := by
  obtain ⟨-, h_one, -⟩ := generator_spec (O.levelModulus 1 false)
  exact h_one w (by rwa [places_levelModulus_false])

/-- An integral finite adele `x` is `0` modulo the `c`-th power of the product of the chosen places
(the modulus `O.levelModulus c false`, where `false` leaves out the twist places) if and only if
`ϖ⁻¹ ^ c * x` is integral, where `ϖ = O.genIdele` generates that product. -/
lemma reduction_levelModulus_eq_zero_iff {c : ℕ} {x : Ô E} :
    (O.levelModulus c false).reduction x = 0 ↔ O.genIdele⁻¹.val ^ c * x ∈ Ô E := by
  obtain ⟨-, -, h_reduction⟩ := generator_spec (O.levelModulus c false)
  -- The product `I` of the chosen places is not `0`, as `I Q ≠ 0`. So the multiplicity of a prime
  -- in `I ^ c` is `c` times that in `I`.
  have h_val (w : FinPlace E) : Valued.v ((O.levelModulus c false).generator⁻¹.val w) =
      Valued.v (O.genIdele⁻¹.val w) ^ c := by
    have h_mult : multiplicity w.asIdeal (O.levelModulus c false).ideal =
        c * multiplicity w.asIdeal (O.levelModulus 1 false).ideal := by
      have := (O.levelModulus 1).ne_bot
      simp_all [levelModulus, FiniteMultiplicity.multiplicity_pow,
        FiniteMultiplicity.of_prime_left, w.prime]
    simp [DescentPair.genIdele, idele_inv_apply_and_ne_zero, valued_generator, h_mult]
  simp [h_reduction, mem_Ô, h_val]

namespace DividedSplitting

/-- The class modulo `ϖ²` of the idele `ϖ = O.genIdele`, which generates the product of the places
`O.chosenPlace i`. It depends on `O` only. The argument allows the notation `V.genResidue`. -/
abbrev genResidue (_ : DividedSplitting N m a O z) : O.chosenModulusSq.ResidueRing :=
  O.chosenModulusSq.reduction O.genIntAdele

/-- Let `T` be a matrix modulo `ϖ² Q = O.levelModulus 2`, with `Q` the product of the twist places,
and let `inclMatrix _ u` be the matrix whose `j`-th column is the basis vector `u j`. Then `ϖ T` and
`ϖ • inclMatrix _ u` agree modulo `ϖ²` if and only if `T` reduces to that inclusion matrix in the
residue field of every chosen place, the place of index `inl i` among the chosen and the twist
places. -/
lemma genResidue_smul_eq_inclMatrix_iff (V : DividedSplitting N m a O z) [DecidableEq n]
    {k c : Type} [DecidableEq k] (T : Matrix k c (O.levelModulus 2).ResidueRing) (u : c → k) :
    V.genResidue • T.map reduceToChosenModulusSq =
        V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing u ↔
      ∀ i : O.ChosenIndex,
        T.map (levelResidueAt (inl i)) =
          inclMatrix (ResField ((O.chosenPlace ⊕ᵥ O.twistPlace) (inl i))) u := by
  -- Write `T = inclMatrix u + X` with `X` integral.
  choose X hX using show ∀ (a : k) (b : c), ∃ x : Ô E,
      inclMatrix (O.levelModulus 2).ResidueRing u a b + (O.levelModulus 2).reduction x = T a b from
    fun a b ↦ ((add_left_surjective _).comp (reduction_surjective _)) (T a b)
  -- Chinese remainder theorem: `X ≡ 0` modulo `ϖ` iff `X` vanishes at every place
  -- `O.chosenPlace i`.
  have h_crt : (∀ a b, (O.levelModulus 1 false).reduction (X a b) = 0) ↔
      ∀ i a b, Valued.v ((X a b).val (O.chosenPlace i)) < 1 := by
    simpa [← ext_iff] using matrix_eq_iff_map_modulusResidue_eq O.isConjApart_chosenPlace.injective
      O.ideal_levelModulus_one_false (x := (of X).map (O.levelModulus 1 false).reduction) (y := 0)
  -- Both `ϖ X ≡ 0` modulo `ϖ²` and `X ≡ 0` modulo `ϖ` say that `ϖ⁻¹ X` is integral.
  have h_smul_iff :
      V.genResidue • T.map reduceToChosenModulusSq =
          V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing u ↔
        ∀ a b, (O.levelModulus 1 false).reduction (X a b) = 0 := by
    simp [inclMatrix, apply_ite reduceToChosenModulusSq, ← ext_iff, ← hX, ← map_mul,
      reduction_levelModulus_eq_zero_iff, sq, mul_add, mul_assoc, Matrix.one_apply]
  have h_levelResidueAt_iff (i : O.ChosenIndex) :
      T.map (levelResidueAt (inl i)) =
          inclMatrix (ResField ((O.chosenPlace ⊕ᵥ O.twistPlace) (inl i))) u ↔
        ∀ a b, Valued.v ((X a b).val (O.chosenPlace i)) < 1 := by
    simp [inclMatrix, apply_ite (levelResidueAt (inl i)), ← ext_iff, ← hX, Matrix.one_apply,
      -elim_inl]
    -- The place at the index `inl i` is `O.chosenPlace i` by definition.
    rfl
  simp only [h_smul_iff, h_crt, h_levelResidueAt_iff]

end DividedSplitting

end DividedSplitting

/-!
## The conjugate kernel vector and the kernel summed over classes

The theta kernels (`New.modKernelStdSpace`) of the space `O.W` of a descent pair `O`
(`New.DescentPair`) with the standard definite space `I_m` on the indices `m` are packaged in two
ways.

* `New.Rows.kernelVector`: the vector of conjugate kernels for a basis of polynomials in the columns
  of sign `-1`. It is used for `V°`.
* `New.Rows.kernelClassSum`: the kernel with the polynomial of a vector `y h` in the columns of sign
  `1`, summed over the classes `h` of level `New.Rows.rowFixingLevel`. It is used for `V″`.

`New.fockLetters` and `New.letterPoly` substitute for each variable the sum of the variables at the
basis vectors of `O.W` of a given sign and number.
-/

section MemberKernels

variable {E r n m : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n] [Fintype m]
  [DecidableEq m] [WeilData E] (O : DescentPair E r n) (b : AutChar E)

/-- The vector whose i-th coordinate is the conjugate theta kernel of (W, I_m) at (g, h), with
datum Ψ modulo 𝔪 and the basis polynomial `nablaBasis ℂ _ κ i` of weight κ put into the columns of
sign `-1`. The characters `O.charW` and `b` of U(1)(𝔸) are those that the kernel takes for W and for
I_m. -/
def kernelVector (𝔪 : Modulus E) (Ψ : Matrix m r 𝔪.ResidueRing → ℂ)
    (κ : NumberField.InfinitePlace E → ℕ → ℕ) (g : G E O.signs) (h : Gf E m)
    (i : WeylIndex m κ) : ℂ :=
  star (modKernelStdSpace O.W O.charW b 𝔪 Ψ
    (fockLetters O.signs O.numbering (-1) (nablaBasis ℂ _ κ i))
    g h)

/-- The level that fixes the rows `w`: the integral points (elements of `stdLevel E m`) whose
reduction modulo `ϖ² Q` has the columns of the identity matrix off `e`, and whose reduction `A`
modulo `ϖ²` satisfies `w A = w`. Here `ϖ` generates the product of the chosen places of `S`, and `Q`
is the product of its twist places. -/
abbrev rowFixingLevel {c : Type} (S : LevelPlaces E) (w : Matrix c m S.chosenModulusSq.ResidueRing)
    (e : r ↪ m) : Subgroup (Gf E m) :=
  (S.levelModulus 2).levelOfSubgroup (rowStabilizer reduceToChosenModulusSq w e)

/-- The sum, over the classes h of level `New.Rows.rowFixingLevel` for `w` and `e`, of the theta
kernel of (W, I_m) at (g, h), with the characters `O.charW` of W and `b` of I_m. The polynomial is
that of y(h) in the columns of sign `1`. The datum `columnDatum` at `σ` modulo `ϖ² Q` is
`χ (det of the rows e of σ)` if `w σ ≡ w (1; 0)` modulo `ϖ²` and `0` otherwise, where `χ`, the
`charOfTamePart`, is the product of the characters `O.tamePart w` of the residue fields at the
places. -/
def kernelClassSum {c : Type} (w : Matrix c m O.chosenModulusSq.ResidueRing) (e : r ↪ m)
    (y : Gf E m → WeylIndex m O.colsPlus → ℂ) (g : G E O.signs) : ℂ :=
  stdClassSum (rowFixingLevel O.toLevelPlaces w e) fun h ↦
    modKernelStdSpace O.W O.charW b (O.levelModulus 2)
      (columnDatum (Modulus.charOfTamePart (O.levelModulus 2) O.tamePart) reduceToChosenModulusSq w
        e)
      (letterPoly O.signs O.numbering 1 O.colsPlus (y h)) g h

end MemberKernels

/-! ## Divided lattice points, the congruence group and product forms -/

section GluedForms

open Matrix Sum Set Finset Gf Units Modulus

variable {E r n N m a : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
  {O : DescentPair E r n} {z : r ↪ m}

variable (O) in
/-- A lattice `γ 𝒪ⁿ`, where `γ` is the field `point`, with `ϖ 𝒪ⁿ ⊆ γ 𝒪ⁿ ⊆ 𝒪ⁿ` at the chosen places,
where `ϖ = O.genIdele`. The one condition, that `ϖ γ⁻¹` is integral, gives the first inclusion; read
at the conjugate places, it gives the second by unitarity. -/
structure DividedLattice where
  /-- The point of G_f. -/
  point : Gf E n
  /-- The point is supported on the chosen places. -/
  mem_supportedOn : point ∈ supportedOn n (Set.range O.chosenPlace)
  /-- The entries of `ϖ γ⁻¹` are integral. -/
  mul_inv_mem (a b : n) : O.genIdele * point⁻¹.val.val a b ∈ Ô E

/-- The reduction modulo `ϖ²` of the integral matrix `ϖ γ⁻¹`. -/
def DividedLattice.reducedInverse (L : DividedLattice O) :
    Matrix n n O.chosenModulusSq.ResidueRing :=
  of fun a b : n ↦ O.chosenModulusSq.reduction
    ⟨O.genIdele * L.point⁻¹.val.val a b, L.mul_inv_mem a b⟩

/-- The scalar `c_γ = χ(δ) / √|δ| ^ r` by which the matrix `γ` of the lattice multiplies the finite
datum. Here `δ` is the determinant of `γ` at the chosen places, `χ` the character that `O.charW`
attaches to a space of rank `r`, and `r` the rank of `O.W`. -/
def DividedLattice.weilScalar [WeilData E] (L : DividedLattice O) : ℂ :=
  let δ : (𝔸 E)ˣ := detOn (Set.range O.chosenPlace) L.point.val
  (O.charW.spaceChar (Fintype.card r)).val δ / √(ideleAbs δ) ^ Fintype.card r

section

/-- Let `ϖ = O.genIdele` generate the product of the chosen places, and let `γ = L.point` be a point
of the finite adelic unitary group, supported at the chosen places, with `ϖ γ⁻¹` integral (a
`DividedLattice`). If the integral point `j` is `1` modulo `ϖ²`, then `γ⁻¹ j γ` is integral and
reduces to `1` at every chosen place. -/
lemma DividedLattice.reduceAt_conj_eq_one (L : DividedLattice O) (j : stdLevel E n)
    (hj : O.chosenModulusSq.reductionGL j = 1) :
    ∃ h : L.point⁻¹ * j.val * L.point ∈ stdLevel E n, ∀ i : O.ChosenIndex,
      stdLevel.reduceAt (O.chosenPlace i) ⟨L.point⁻¹ * j.val * L.point, h⟩ = 1 := by
  -- Write `γ⁻¹ j γ - 1 = γ⁻¹ (j - 1) γ`. At a chosen place `γ` and `ϖ γ⁻¹` are integral and
  -- `j - 1` is divisible by `ϖ²`. To cover the conjugate places as well, use that `ϖ γ⁻¹` and
  -- `conj ϖ • γ` are integral everywhere and that `j - 1` is divisible by `ϖ² conj ϖ`.
  have h_sq (k : stdLevel E n) (hk : O.chosenModulusSq.reductionGL k = 1) (c d : n) :
      O.genIdele⁻¹.val ^ 2 * (k.val.val.val - 1) c d ∈ Ô E := by
    simpa using reduction_levelModulus_eq_zero_iff.1 ((stdLevel.map_eq_one n).1 hk c d)
  -- As `j⁻¹ = jᴴ` is also `1` modulo `ϖ`, the matrix `j - 1` is divisible by `conj ϖ`.
  have h_star (c d : n) : star O.genIdele⁻¹.val * (j.val.val.val - 1) c d ∈ Ô E := by
    have h_inv : O.genIdele.val * (O.genIdele⁻¹.val ^ 2 * ((j⁻¹).val.val.val - 1) d c) ∈ Ô E :=
      mul_mem O.genIntAdele.2 (h_sq j⁻¹ (by simp [hj]) d c)
    rw [Subgroup.coe_inv, U.inv_val_eq_conjTranspose] at h_inv
    simpa [sq, mul_assoc, Matrix.one_apply, apply_ite star, @eq_comm n] using star_mem_Ô h_inv
  have h_div (c d : n) :
      star O.genIdele⁻¹.val * (O.genIdele⁻¹.val ^ 2 * (j.val.val.val - 1) c d) ∈ Ô E := by
    refine mem_Ô.2 fun w ↦ ?_
    have := mem_Ô.1 (h_star c d) w
    have := mem_Ô.1 (h_sq j hj c d) w
    -- At the place `w` one of `ϖ` and `conj ϖ` is `1`.
    have h_one {w : FinPlace E} (hw : w ∉ O.chosenModulusSq.places) : O.genIdele.val w = 1 :=
      genIdele_apply_of_notMem (by rwa [← places_levelModulus_false (c := 2)])
    obtain hw | hw : O.genIdele.val w = 1 ∨ O.genIdele.val (star w) = 1 :=
      (imp_iff_not_or.1 (disjoint_left.1 O.chosenModulusSq.isConjDisjoint_places ·)).imp h_one h_one
    <;> simp_all [idele_inv_apply_and_ne_zero]
  have h_div_conj (a b : n) :
      O.genIdele⁻¹.val * ((L.point⁻¹ * j * L.point).val.val - 1) a b ∈ Ô E := by
    have h_conj : (L.point⁻¹ * j * L.point).val.val - 1 =
        L.point⁻¹.val.val * (j.val.val.val - 1) * L.point.val.val := by simp [mul_sub, sub_mul]
    have h_int (d : n) : star O.genIdele.val * L.point.val.val d b ∈ Ô E := by
      have h_adj := star_mem_Ô (L.mul_inv_mem b d)
      rw [U.inv_val_eq_conjTranspose] at h_adj
      simpa using h_adj
    -- Each term is a product of the three integral factors above.
    have h_sum : ∑ d : n, ∑ c : n,
          O.genIdele.val * L.point⁻¹.val.val a c *
              (star O.genIdele⁻¹.val * (O.genIdele⁻¹.val ^ 2 * (j.val.val.val - 1) c d)) *
            (star O.genIdele.val * L.point.val.val d b) ∈ Ô E :=
      sum_mem fun d _ ↦ sum_mem fun c _ ↦
        mul_mem (mul_mem (L.mul_inv_mem a c) (h_div c d)) (h_int d)
    rw [h_conj]
    simpa [Matrix.mul_apply, sum_mul, mul_sum, sq, mul_assoc, mul_left_comm, ← Units.coe_star,
      -coe_star_inv] using h_sum
  refine ⟨mem_stdLevel.2 fun a b ↦ ?_, fun i ↦ (stdLevel.map_eq_one _).2 fun a b ↦ ?_⟩
  · simpa [sub_eq_add_neg, add_mem_cancel_right, ite_mem, Matrix.one_apply] using
      mul_mem O.genIntAdele.2 (h_div_conj a b)
  · -- Reduction at `O.chosenPlace i` factors through reduction modulo `ϖ`, which kills every
    -- entry of `γ⁻¹ j γ - 1`.
    rw [← modulusResidue_reduction (O.levelModulus 1 _) (places_levelModulus_false.ge ⟨i, rfl⟩),
      reduction_levelModulus_eq_zero_iff.2 (by simpa using h_div_conj a b), map_zero]

/-- If integral matrices C and G satisfy `C * G = ϖ • 1`, where `ϖ = O.genIntAdele` generates the
product of the chosen places, then some divided lattice (a point γ of G_f at the chosen places with
`ϖ γ⁻¹` integral) has `ϖ γ⁻¹ ≡ G` modulo `ϖ²`. -/
lemma DividedLattice.exists_reducedInverse_eq (C G : Matrix n n (Ô E))
    (hCG : C * G = O.genIntAdele • 1) :
    ∃ L : DividedLattice O, L.reducedInverse = G.map O.chosenModulusSq.reduction := by
  classical
  have hC : C.map (Ô E).subtype * O.genIdele⁻¹.1 • G.map (Ô E).subtype = 1 := by
    ext
    simp [← Matrix.map_mul, hCG, apply_ite, -Subring.coe_subtype, Matrix.one_apply]
  let c : GL n (𝔸f E) :=
    cutGL (idem_mul_self O.chosenModulusSq.places) ⟨_, _, hC, mul_eq_one_comm.1 hC⟩
  set e := idem O.chosenModulusSq.places with he
  -- No chosen place is conjugate to a chosen place, so `c` and `cᴴ` commute and `γ` is unitary.
  have h_disj : e * star e = 0 := idem_mul_star O.chosenModulusSq.isConjDisjoint_places
  have h_comm : Commute (star c) c := Units.ext <| by
    -- Since `e * star e = 0`, both products are the same combination of `C`, `Cᴴ` and `1`.
    simp [c, cutGL, mul_add, add_mul, smul_smul, h_disj, mul_comm, ← he]
    ac_rfl
  let γ : Gf E n := ⟨star c⁻¹ * c, val_inj.2 <|
    show star (star c⁻¹ * c) * 1 * (star c⁻¹ * c) = 1 by simp [h_comm.inv_right.eq]⟩
  -- `ϖ γ⁻¹` is `G` at the chosen places, `ϖ Cᴴ` at their conjugates and `ϖ` elsewhere.
  have h_entry (a b : n) : O.genIdele * γ⁻¹.1.1 a b =
      e * G a b + star e * (O.genIdele * star (C b a).1) +
        if a = b then (1 - e - star e) * O.genIdele else 0 := by
    simp [γ, c, cutGL, mul_add, add_mul, h_disj, mul_left_comm O.genIdele.1, ← mul_assoc (star _),
      mul_comm (star _), ← he, Matrix.one_apply]
    -- The remaining identity follows from `e * star e = 0`.
    grind
  have h_support : γ ∈ supportedOn n (Set.range O.chosenPlace) := by
    simp +contextual [atPlace, γ, c, map_evalAt_cutGL, Units.ext_iff, evalAt_star_GL (star_star _),
      places_levelModulus_false]
  refine ⟨⟨γ, h_support, fun a b ↦ ?_⟩, ext fun a b ↦ reduction_congr _ fun w hw ↦ ?_⟩
  · rw [h_entry]
    simp (maxDischargeDepth := 5) [e, star_mem_Ô, O.genIntAdele.2, add_mem, mul_mem, sub_mem,
      ite_mem]
  -- At a chosen place `e` is `1` and its conjugate is `0`.
  have h_star : star e w = 0 := by
    simpa [e, idem_apply, hw] using congrArg (fun x : 𝔸f E ↦ x w) h_disj
  change (O.genIdele * γ⁻¹.1.1 a b) w = (G a b).1 w
  rw [h_entry]
  split_ifs <;> simp [h_star, e, hw, -finAdele_star_apply]

/-- The rows of `s`, indexed by `a`, stacked above the rows of `ϖ • 1`, indexed by `N`. With this
matrix `w`, the one equation `w x = w x'` modulo `ϖ²` says that `s x ≡ s x'` modulo `ϖ²` and
`x ≡ x'` modulo `ϖ`. -/
def DividedSplitting.stackOverGenScalar (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    Matrix (a ⊕ N) N O.chosenModulusSq.ResidueRing :=
  fromRows s (V.genResidue • 1 : Matrix N N O.chosenModulusSq.ResidueRing)

omit [DecidableEq m] [Fintype a] in
/-- Let `V` split the indices `n` as `N ⊕ m`, with the embedding `V.fixedEmb : r ↪ N`, and let `s`
be an `a × N` matrix modulo `ϖ²`. Consider the integral unitary `N × N` matrices whose reduction
fixes the rows `V.stackOverGenScalar s` modulo `ϖ²` and has the columns of the identity off
`V.fixedEmb` modulo `ϖ² Q` (`rowFixingLevel`). Each of them reduces to `1` at every chosen place,
that is, lies in the level `levelOf O.chosenPlace ⊥`. -/
lemma rowFixingLevel_le_levelOf (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar s) V.fixedEmb ≤
      levelOf O.chosenPlace ⊥ := by
  rintro _ ⟨k, ⟨-, h_rows⟩, rfl⟩
  -- The lower rows of `V.stackOverGenScalar s` are `genResidue • 1`, and they are fixed by the
  -- reduction of `k`.
  have h_fix :
      V.genResidue • ((O.levelModulus 2).reductionGL k).val.map reduceToChosenModulusSq =
        V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing id := by
    simpa [DividedSplitting.stackOverGenScalar, inclMatrix, -factor_reductionGL] using
      congrArg toRows₂ h_rows
  -- It remains that `k` reduces to `1` at each chosen place.
  refine ⟨k, funext fun i ↦ ext ?_, rfl⟩
  exact (reductionGL_map_modulusResidue ..).symm.trans
    ((V.genResidue_smul_eq_inclMatrix_iff _ id).1 h_fix i)

end

namespace DividedSplitting

/-- The subgroup Γ of GL_r(`O.chosenModulusSq.ResidueRing`) of matrices that are 1 modulo ϖ. It is
defined as the stabiliser of the scalar matrix `V.genResidue • 1` under multiplication. -/
def congruenceGroup (V : DividedSplitting N m a O z) :
    Subgroup (GL r O.chosenModulusSq.ResidueRing) :=
  MulAction.stabilizer (GL r O.chosenModulusSq.ResidueRing)
    (V.genResidue • 1 : Matrix r r O.chosenModulusSq.ResidueRing)

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- An invertible matrix `A` lies in `V.congruenceGroup` exactly when
`V.genResidue • A = V.genResidue • 1`. Here `V.genResidue` is the class of `ϖ = O.genIdele` modulo
`ϖ²`, so this says that `A` is `1` modulo `ϖ`. -/
lemma mem_congruenceGroup_iff (V : DividedSplitting N m a O z)
    (A : GL r O.chosenModulusSq.ResidueRing) :
    A ∈ V.congruenceGroup ↔ V.genResidue • A.val = V.genResidue • 1 := by
  simp [congruenceGroup, MulAction.mem_stabilizer_iff, Units.smul_def]

omit [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- The lift of an element of the congruence group (the matrices that are `1` modulo `ϖ`) reduces to
`1` at every chosen place. -/
lemma reduceAt_liftMod_congruenceGroup (V : DividedSplitting N m a O z) (Y : V.congruenceGroup)
    (i : O.ChosenIndex) :
    stdLevel.reduceAt (O.placeAt (inl i)) (liftMod Y.val) = 1 := by
  -- The equation `genResidue • Y = genResidue • 1` says that the lift of `Y` is `1` modulo each
  -- chosen place.
  have hY :
      V.genResidue • ((O.levelModulus 2).reductionGL (liftMod Y.val)).val.map
        reduceToChosenModulusSq =
        V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing id := by
    simpa [inclMatrix] using (V.mem_congruenceGroup_iff _).1 Y.2
  exact ext ((reductionGL_map_modulusResidue ..).symm.trans
    ((V.genResidue_smul_eq_inclMatrix_iff _ id).1 hY i))

/-- The two conditions on the blocks of a matrix `x`: its block on `V°` is `(1; 0)` modulo `ϖ²`, and
its block on `V″` lies in `(1; 0) + ϖ L″_s`, where `L″_s` consists of the `u` with `s u ≡ 0` modulo
`ϖ`. Here the `1` of `(1; 0)` stands in the rows `z` of `V°` and in the rows `V.fixedEmb` of `V″`,
which are the rows `O.incl` of `V`. -/
def IsBlockNormalised (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) : Prop :=
  x.submatrix (V.ε ∘ inr) id = inclMatrix O.chosenModulusSq.ResidueRing z ∧
    V.stackOverGenScalar s * x.submatrix (V.ε ∘ inl) id =
      V.stackOverGenScalar s * inclMatrix O.chosenModulusSq.ResidueRing V.fixedEmb

/-- `L` is glued for `s`. With `γ = L.point`, the congruence `γ⁻¹ x ≡ (1; 0)` modulo `ϖ`, written as
`(ϖ γ⁻¹) x ≡ ϖ (1; 0)` modulo `ϖ²`, holds exactly when `x Y` satisfies the conditions on the two
blocks (`IsBlockNormalised`) for some `Y` in the congruence group, and this `Y` is then unique.
Moreover `γ⁻¹` is integral at the chosen places on all vectors of a suitable basis of `V″`, apart
from those indexed by `V.dividedEmb`, the chosen copy of the index set `a` of the rows of `s` in the
index set `N` of `V″`. -/
structure IsGlued (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) (L : DividedLattice O) : Prop where
  /-- If `γ⁻¹ x ≡ (1; 0)` modulo `ϖ`, then for exactly one `Y` that is `1` modulo `ϖ` the translate
  `x Y` satisfies the conditions on the two blocks. -/
  existsUnique (x : Matrix n r O.chosenModulusSq.ResidueRing)
    (hx : L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl) :
    ∃! Y : V.congruenceGroup, V.IsBlockNormalised s
      (x * ((Y : GL r O.chosenModulusSq.ResidueRing) : Matrix r r O.chosenModulusSq.ResidueRing))
  /-- Conversely, a matrix with such a translate satisfies the congruence. -/
  mul_eq_of_isBlockNormalised (x : Matrix n r O.chosenModulusSq.ResidueRing) (Y : V.congruenceGroup)
    (hY : V.IsBlockNormalised s
      (x * ((Y : GL r O.chosenModulusSq.ResidueRing) : Matrix r r O.chosenModulusSq.ResidueRing))) :
    L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl
  /-- After a column operation, the columns of `ϖ γ⁻¹` in `V″` vanish modulo `ϖ` outside
  `V.dividedEmb`. -/
  exists_cols_eq_zero : ∃ K : GL N O.chosenModulusSq.ResidueRing, ∀ x : n,
    ∀ y : N, y ∉ univ.map V.dividedEmb →
    V.genResidue * (L.reducedInverse.submatrix id (V.ε ∘ inl) * K.val) x y = 0

open scoped Classical in
/-- As `L` is glued for `s` (`IsGlued`), the congruence `(ϖ γ⁻¹) x ≡ ϖ • inclMatrix _ O.incl` modulo
`ϖ²` holds exactly when `x Y` is block normalised for some `Y` in `V.congruenceGroup`, and this `Y`
is unique. So the indicator of the congruence is the sum over `Y` of the indicators that `x Y` is
block normalised. -/
lemma IsGlued.indicator_eq_sum {V : DividedSplitting N m a O z}
    {s : Matrix a N O.chosenModulusSq.ResidueRing} {L : DividedLattice O} (hL : V.IsGlued s L)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) (c : ℂ) :
    (if L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl then c
      else 0) =
      ∑ Y : V.congruenceGroup,
        if V.IsBlockNormalised s (x * ((Y : GL r O.chosenModulusSq.ResidueRing) :
          Matrix r r O.chosenModulusSq.ResidueRing))
        then c else 0 := by
  split_ifs with hx
  · -- Exactly one `Y` contributes to the sum.
    obtain ⟨Y, hY, h_unique⟩ := hL.existsUnique x hx
    rw [Fintype.sum_eq_single Y fun Y' h_ne ↦ ite_eq_right (mt (h_unique Y') h_ne), ite_eq_left hY]
  · -- No `Y` contributes to the sum.
    rw [sum_eq_zero fun Y _ ↦ ite_eq_right (mt (hL.mul_eq_of_isBlockNormalised x Y) hx)]

/-! ### Product forms and the construction of glued lattices -/

/-- For a pair `h = (h.1, h.2)` of points on `V″` and `V°` and a vector `y` of weight `O.colsPlus`
on `V″`, the linear map sending a vector `η` of weight `O.colsMinus` on `V°` to the form on `V` that
is supported on the class of `U.block V.ε h * γ`, the block diagonal point of `h` times the matrix
of the lattice `L`. Its value there (`classForm`) is the product `cartanProduct V.ε 1 y η` of `y`
and `η`, moved by the identity. -/
def productForm (V : DividedSplitting N m a O z) (L : DividedLattice O) (h : Gf E N × Gf E m)
    (y : WeylIndex N O.colsPlus → ℂ) :
    (WeylIndex m O.colsMinus → ℂ) →ₗ[ℂ] O.FormV :=
  classForm O (U.block V.ε h * L.point) ∘ₗ cartanProduct V.ε 1 y

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- Let `ϖ` generate the product of the chosen places of `O`, with class `V.genResidue` in the
residue ring modulo `ϖ²`. If an `r × r` matrix `Y` has `ϖ Y = 0` modulo `ϖ²`, then `1 - Y` is the
inverse of an element of `V.congruenceGroup`, the invertible matrices modulo `ϖ²` that are `1`
modulo `ϖ`. -/
lemma exists_congruenceGroup_inv_eq_one_sub (V : DividedSplitting N m a O z)
    {Y : Matrix r r O.chosenModulusSq.ResidueRing} (hY : V.genResidue • Y = 0) :
    ∃ A : V.congruenceGroup, A⁻¹.val.val = 1 - Y := by
  -- `ϖ Y = 0` modulo `ϖ²` says that every entry of `Y` is divisible by `ϖ`. So `Y² = 0`, and
  -- `1 - Y` is a unit that fixes `ϖ • 1`.
  have h_sq : Y ^ 2 = 0 := by
    choose X hX using fun i j ↦ reduction_surjective O.chosenModulusSq (Y i j)
    have h_div (i j : r) : O.genIdele⁻¹.val * (X i j).val ∈ Ô E := by
      have h_zero : O.chosenModulusSq.reduction (O.genIntAdele * X i j) = 0 := by
        simpa [hX] using congrFun₂ hY i j
      simpa [sq, mul_assoc] using reduction_levelModulus_eq_zero_iff.1 h_zero
    have h_mul (i j k : r) : O.chosenModulusSq.reduction (X i j * X j k) = 0 :=
      reduction_levelModulus_eq_zero_iff.2
        (by simpa [sq, mul_mul_mul_comm] using mul_mem (h_div i j) (h_div j k))
    ext i k
    simp [sq, Matrix.mul_apply, ← hX, ← map_mul, h_mul]
  obtain ⟨A, hA⟩ : IsUnit (1 - Y) := IsNilpotent.isUnit_one_sub ⟨2, h_sq⟩
  exact ⟨⟨A, by simp [V.mem_congruenceGroup_iff, hA, hY, smul_sub]⟩⁻¹, by simp [hA]⟩

variable (O z) in
/-- The matrix with the blocks `D`, `-D ι_e ι_zᵀ`, `0` and the diagonal matrix that is `ϖ` on the
range of `z` and `1` elsewhere, where `ι_e` and `ι_z` are the inclusion matrices (`inclMatrix`) of
`e` and `z`. For suitable `D` and `e` it is `ϖ γ⁻¹` at the chosen places, up to the order of the
rows, for the lattice of `exists_isGlued`. -/
def glueMatrix (e : r ↪ N) (D : Matrix N N (Ô E)) : Matrix (N ⊕ m) (N ⊕ m) (Ô E) :=
  fromBlocks D (-D.submatrix id e * (inclMatrix (Ô E) z)ᵀ) 0
    (.diagonal fun i ↦ if i ∈ range z then O.genIntAdele else 1)

omit [DecidableEq n] [Fintype a] in
/-- Let `V.ε : N ⊕ m ≃ n` split the indices, let `ϖ` generate the product of the chosen places, with
class `V.genResidue` modulo `ϖ²`, and let `w = V.stackOverGenScalar s` be `s` stacked above `ϖ • 1`.
Write `ι_e` for the inclusion matrix of `e`, whose `j`-th column is the basis vector `e j`. A matrix
`x` modulo `ϖ²` is block normalised if its rows in `m` form `ι_z` and its rows `u` in `N` satisfy
`w u = w ι_e`, for `e = V.fixedEmb : r ↪ N`. Let the integral matrix `D` impose the same equations
as `w` modulo `ϖ²`, and let `glueMatrix` have the blocks `D`, `-D ι_e ι_zᵀ`, `0` and the diagonal
matrix that is `ϖ` on the range of `z` and `1` elsewhere. Then `x` is block normalised if and only
if its rows `z` in `m` form the identity matrix and `glueMatrix` takes `x` to `ϖ ι_{inr ∘ z}`. -/
lemma isBlockNormalised_iff (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) {D : Matrix N N (Ô E)}
    (h_rows : ∀ X Y : Matrix N r O.chosenModulusSq.ResidueRing,
      V.stackOverGenScalar s * X = V.stackOverGenScalar s * Y ↔
        D.map O.chosenModulusSq.reduction * X = D.map O.chosenModulusSq.reduction * Y)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) :
    V.IsBlockNormalised s x ↔ x.submatrix (V.ε ∘ inr ∘ z) id = 1 ∧
      (glueMatrix O z V.fixedEmb D).map O.chosenModulusSq.reduction * x.submatrix V.ε id =
        V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing (inr ∘ z) := by
  -- Read the last equation by blocks: the rows of `V″` give the condition with `D`, and the rows
  -- of `V°` say that the block on `V°` is the inclusion of `z`.
  let X : Matrix N r O.chosenModulusSq.ResidueRing := x.submatrix (V.ε ∘ inl) id
  let X' : Matrix m r O.chosenModulusSq.ResidueRing := x.submatrix (V.ε ∘ inr) id
  let D' : Matrix N N O.chosenModulusSq.ResidueRing := D.map O.chosenModulusSq.reduction
  let Δ : Matrix m m O.chosenModulusSq.ResidueRing :=
    .diagonal fun i ↦ if i ∈ range z then V.genResidue else 1
  have h_split :
      (glueMatrix O z V.fixedEmb D).map O.chosenModulusSq.reduction * x.submatrix V.ε id =
          V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing (inr ∘ z) ↔
        D' * X = D'.submatrix id V.fixedEmb * X'.submatrix z id ∧
          Δ * X' = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing z := by
    simp [glueMatrix, D', X, X', Δ, inclMatrix, apply_ite O.chosenModulusSq.reduction,
      diagonal_apply, sum_mul, sum_comm (γ := m), add_neg_eq_zero,
      ← ext_iff, Matrix.mul_apply, Matrix.one_apply]
  have h_diag_mul_eq_iff (h_top : X'.submatrix z id = 1) :
      Δ * X' = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing z ↔
        X' = inclMatrix O.chosenModulusSq.ResidueRing z := by
    simp only [← ext_iff, Δ, X', diagonal_mul, inclMatrix, Matrix.smul_apply, Matrix.submatrix_apply,
      id_eq, Function.comp_apply, _root_.smul_eq_mul, mul_ite, mul_one, mul_zero,
      Matrix.one_apply] at h_top ⊢
    grind
  rw [IsBlockNormalised, h_rows, mul_inclMatrix, h_split]
  constructor
  · rintro ⟨h_m : X' = inclMatrix O.chosenModulusSq.ResidueRing z, h_N⟩
    have h_top : X'.submatrix z id = 1 := by
      simp [h_m, inclMatrix]
    exact ⟨h_top, by rwa [h_top, Matrix.mul_one], (h_diag_mul_eq_iff h_top).2 h_m⟩
  · rintro ⟨h_top : X'.submatrix z id = 1, h_N, h_m⟩
    exact ⟨(h_diag_mul_eq_iff h_top).1 h_m, by rwa [h_top, Matrix.mul_one] at h_N⟩

omit [Fintype a] in
/-- Let `ϖ` generate the product of the chosen places, with class `V.genResidue` modulo `ϖ²`, and
let `L.reducedInverse` be `ϖ γ⁻¹` modulo `ϖ²` for the point `γ` of the lattice `L`. Suppose that it
is the reduction of an integral matrix `G` whose rows are ordered by `ε'` and whose columns are
ordered by the splitting `V.ε : N ⊕ m ≃ n`, where `ε'` takes the indices `z : r ↪ m` to the indices
`O.incl : r ↪ n`. Then `(ϖ γ⁻¹) x` is `ϖ` times the inclusion matrix of `O.incl` if and only if `G`
takes `x`, with its rows ordered by `V.ε`, to `ϖ` times the inclusion matrix of `inr ∘ z`. -/
lemma reducedInverse_mul_eq_iff (V : DividedSplitting N m a O z) {L : DividedLattice O}
    {G : Matrix (N ⊕ m) (N ⊕ m) (Ô E)} {ε' : N ⊕ m ≃ n}
    (hε' : ∀ i : r, ε' (inr (z i)) = O.incl i)
    (hL : L.reducedInverse = (reindex ε' V.ε G).map O.chosenModulusSq.reduction)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) :
    L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl ↔
      G.map O.chosenModulusSq.reduction * x.submatrix V.ε id =
        V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing (inr ∘ z) := by
  rw [hL, ← (reindex ε'.symm (.refl r)).injective.eq_iff]
  have h_reindex_mul :
      reindex ε'.symm (.refl r) ((reindex ε' V.ε G).map O.chosenModulusSq.reduction * x) =
      G.map O.chosenModulusSq.reduction * x.submatrix V.ε id := by
    ext i j
    simp [Matrix.mul_apply, ← V.ε.sum_comp]
  have h_reindex_incl : reindex ε'.symm (.refl r)
      (V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl) =
        V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing (inr ∘ z) := by
    ext i j
    simp [inclMatrix, ← hε', Matrix.one_apply]
  rw [h_reindex_mul, h_reindex_incl]

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- Right multiplication by an element of the congruence group, whose elements fix `ϖ • 1`, does not
change whether a matrix equals `ϖ B` modulo `ϖ²`. -/
lemma mul_congruenceGroup_eq_smul_iff (V : DividedSplitting N m a O z)
    (A B : Matrix n r O.chosenModulusSq.ResidueRing) (Y : V.congruenceGroup) :
    A * Y.val.val = V.genResidue • B ↔ A = V.genResidue • B := by
  have hY : V.genResidue • Y.val.val = V.genResidue • 1 := (V.mem_congruenceGroup_iff _).1 Y.2
  have h_fix : V.genResidue • B * Y.val.val = V.genResidue • B := by
    rw [smul_mul, ← Matrix.mul_smul, hY, Matrix.mul_smul, Matrix.mul_one]
  nth_rw 1 [← h_fix]
  exact Matrix.mul_left_inj_of_invertible (m := n) Y.val.val

omit [Fintype a] in
/-- Let `V.ε : N ⊕ m ≃ n` split the indices, let `ϖ` generate the product of the chosen places, and
let the integral matrix `D` impose modulo `ϖ²` the same equations as `w = V.stackOverGenScalar s`,
which is `s` stacked above `ϖ • 1`. Write `ι_e` for the inclusion matrix of `e`. Suppose that
`L.reducedInverse`, the matrix `ϖ γ⁻¹` modulo `ϖ²` for the point `γ` of `L`, is `glueMatrix`, with
rows ordered by an `ε'` taking `z` to `O.incl`. Let `Y` be invertible and `1` modulo `ϖ`. Then `x Y`
is block normalised if and only if the rows `z` of `x` in `m` form `Y⁻¹` and
`(ϖ γ⁻¹) x ≡ ϖ ι_{O.incl}` modulo `ϖ²`. -/
lemma isBlockNormalised_mul_iff (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) {L : DividedLattice O} {D : Matrix N N (Ô E)}
    {ε' : N ⊕ m ≃ n} (hε' : ∀ i : r, ε' (inr (z i)) = O.incl i)
    (hL : L.reducedInverse =
      (reindex ε' V.ε (glueMatrix O z V.fixedEmb D)).map O.chosenModulusSq.reduction)
    (h_rows : ∀ X Y : Matrix N r O.chosenModulusSq.ResidueRing,
      V.stackOverGenScalar s * X = V.stackOverGenScalar s * Y ↔
        D.map O.chosenModulusSq.reduction * X = D.map O.chosenModulusSq.reduction * Y)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) (Y : V.congruenceGroup) :
    V.IsBlockNormalised s (x * Y.val.val) ↔
      x.submatrix (V.ε ∘ inr ∘ z) id = Y⁻¹.val.val ∧
        L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl := by
  -- The rows `z` of `x` form `Y⁻¹` exactly when those of `x Y` form `1`, and right multiplication
  -- by `Y` does not change the congruence.
  have h_top : x.submatrix (V.ε ∘ inr ∘ z) id = Y⁻¹.val.val ↔
      (x * Y.val.val).submatrix (V.ε ∘ inr ∘ z) id = 1 := Y.val.mul_eq_one_iff_eq_inv.symm
  rw [h_top, V.isBlockNormalised_iff s h_rows, ← V.reducedInverse_mul_eq_iff hε' hL,
    ← Matrix.mul_assoc, V.mul_congruenceGroup_eq_smul_iff]

omit [DecidableEq n] [DecidableEq m] in
/-- Let `ϖ = O.genIntAdele` be the integral finite adele (element of `Ô E`) that generates the
product of the chosen places of `O`, and let `s` be an `a × N` matrix over the residue ring modulo
`ϖ²`. There are integral `N × N` matrices `B` and `D` with `B D = ϖ • 1` such that, modulo `ϖ²`,
each of `D` and `V.stackOverGenScalar s` is a left multiple of the other. -/
lemma exists_divisor_assoc_stackOverGenScalar (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    ∃ (B D : Matrix N N (Ô E)) (P : Matrix (a ⊕ N) N O.chosenModulusSq.ResidueRing)
      (Q : Matrix N (a ⊕ N) O.chosenModulusSq.ResidueRing),
      B * D = O.genIntAdele • 1 ∧
      V.stackOverGenScalar s = P * D.map O.chosenModulusSq.reduction ∧
      D.map O.chosenModulusSq.reduction = Q * V.stackOverGenScalar s := by
  classical
  -- Lift `s` to a matrix `t` over `Ô E`, take a Hermite form of `t` stacked over `ϖ`, and reduce.
  obtain ⟨t, rfl⟩ : ∃ t : Matrix a N (Ô E), t.map O.chosenModulusSq.reduction = s := by
    choose t ht using fun i j ↦ reduction_surjective O.chosenModulusSq (s i j)
    exact ⟨of t, ext ht⟩
  obtain ⟨U, -, D, -, hP, hQ⟩ :=
    isValuationPair_Ô.top.hermite .inr (fromRows t (O.genIntAdele • 1 : Matrix N N (Ô E)))
  -- Reduction takes `t` stacked over `ϖ` to the matrix `V.stackOverGenScalar s`.
  have h_stack : (fromRows t (O.genIntAdele • 1 : Matrix N N (Ô E))).map
      O.chosenModulusSq.reduction = V.stackOverGenScalar (t.map O.chosenModulusSq.reduction) := by
    simp [stackOverGenScalar, map_smul', fromRows_map]
  refine ⟨U.val.toBlocks₂₂, D, (U.val.submatrix id inr).map O.chosenModulusSq.reduction,
    (U⁻¹.val.submatrix inr id).map O.chosenModulusSq.reduction, (congrArg toRows₂ hP).symm, ?_, ?_⟩
  · rw [← h_stack, ← Matrix.map_mul]
    exact congrArg (fun X ↦ X.map O.chosenModulusSq.reduction) hP
  · rw [← h_stack, ← Matrix.map_mul]
    exact (congrArg (fun X ↦ X.map O.chosenModulusSq.reduction) hQ).symm

omit [DecidableEq n] [DecidableEq m] in
/-- There is an invertible `K` such that the columns of `V.stackOverGenScalar s * K` outside
`V.dividedEmb` vanish modulo `ϖ`, that is, are killed by `V.genResidue` modulo `ϖ²`. -/
lemma exists_genResidue_mul_stackOverGenScalar_eq_zero (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    ∃ K : GL N O.chosenModulusSq.ResidueRing, ∀ i : a ⊕ N, ∀ y ∉ range V.dividedEmb,
      V.genResidue * (V.stackOverGenScalar s * K.val) i y = 0 := by
  -- `K` clears the columns of `s` outside `V.dividedEmb`, and `ϖ` kills the rows `ϖ K`.
  obtain ⟨K, -, hK⟩ := (isValuationPair_residueRing _).exists_mul_clear_cols s V.dividedEmb
  have h_sq : V.genResidue * V.genResidue = 0 := by
    simp [← map_mul, reduction_levelModulus_eq_zero_iff, sq, mul_assoc]
  refine ⟨K, fun i y hy ↦ ?_⟩
  cases i with
  | inl i => simp [stackOverGenScalar, hK i y hy]
  | inr i => simp [stackOverGenScalar, ← mul_assoc, h_sq]

omit [DecidableEq n] [Fintype a] in
/-- Let `ϖ = O.genIntAdele` be the integral finite adele that generates the product of the chosen
places, and let `e = V.fixedEmb : r ↪ N` and `z : r ↪ m` be the
embeddings. If `B D = ϖ • 1` for integral `B` and `D`, then some integral matrix `C` satisfies
`C * glueMatrix O z e D = ϖ • 1`. -/
lemma exists_mul_glueMatrix_eq (V : DividedSplitting N m a O z) {B D : Matrix N N (Ô E)}
    (hBD : B * D = O.genIntAdele • 1) :
    ∃ C : Matrix (N ⊕ m) (N ⊕ m) (Ô E),
      C * glueMatrix O z V.fixedEmb D = O.genIntAdele • 1 := by
  classical
  -- `C` has the blocks `B`, `ι_e ι_zᵀ`, `0` and the diagonal matrix with `ϖ` off the range of `z`.
  refine ⟨fromBlocks B (inclMatrix (Ô E) V.fixedEmb * (inclMatrix (Ô E) z)ᵀ) 0
    (.diagonal fun i ↦ if i ∈ range z then 1 else O.genIntAdele), ?_⟩
  -- Only the top right block needs an argument: the rows `z` of the diagonal block of
  -- `glueMatrix` are `ϖ` times those of `1`.
  have h_diag :
      inclMatrix (Ô E) V.fixedEmb *
          (Matrix.diagonal fun i : m ↦ if ∃ y : r, z y = i then O.genIntAdele else 1).submatrix
            z id =
        O.genIntAdele • (inclMatrix (Ô E) V.fixedEmb * (inclMatrix (Ô E) z)ᵀ) := by
    rw [← Matrix.mul_smul]
    congr 1
    ext i j
    simp [inclMatrix, diagonal_apply, Matrix.one_apply, eq_comm]
  rw [glueMatrix, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj]
  refine ⟨by simp [hBD], ?_, by simp, ?_⟩
  · rw [Matrix.mul_assoc _ _ᵀ, inclMatrix_transpose_mul]
    simp [← mul_inclMatrix, ← B.mul_assoc, hBD, h_diag]
  · ext i j
    by_cases i ∈ Set.range z <;> simp_all [diagonal_apply, Matrix.one_apply]

/-- Let `V.ε : N ⊕ m ≃ n` split the indices, let `ϖ` generate the product of the chosen places of
`O`, and write `ι_e` for the inclusion matrix of `e`. For every `a × N` matrix `s` modulo `ϖ²` there
is a divided lattice `L` (a unitary point `γ` at the chosen places with `ϖ γ⁻¹` integral) that is
glued for `s`. This means two things. First, an `n × r` matrix `x` modulo `ϖ²` satisfies
`(ϖ γ⁻¹) x ≡ ϖ ι_{O.incl}` if and only if `x Y` is block normalised for some invertible `Y ≡ 1`
modulo `ϖ`, and this `Y` is unique. Block normalised means that the rows in `m` form `ι_z` and the
rows `u` in `N` have `s u ≡ s ι_e` modulo `ϖ²` and `u ≡ ι_e` modulo `ϖ`, for `e = V.fixedEmb`.
Second, for some invertible `N × N` matrix `K`, the columns of `ϖ γ⁻¹` in `N`, multiplied by `K` on
the right, vanish modulo `ϖ` outside the range of `V.dividedEmb : a ↪ N`. -/
lemma exists_isGlued (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    ∃ L : DividedLattice O, V.IsGlued s L := by
  classical
  -- Take a Hermite form `D` of `V.stackOverGenScalar s`. At the chosen places `ϖ γ⁻¹` will be
  -- `glueMatrix` for `D`, up to the order of the rows, and `γ` the matrix `C` below, up to the
  -- order of the columns.
  obtain ⟨B, D, P, Q, hBD, hP, hQ⟩ := V.exists_divisor_assoc_stackOverGenScalar s
  have h_rows (X Y : Matrix N r O.chosenModulusSq.ResidueRing) :
      V.stackOverGenScalar s * X = V.stackOverGenScalar s * Y ↔
        D.map O.chosenModulusSq.reduction * X = D.map O.chosenModulusSq.reduction * Y :=
    ⟨fun h ↦ by rw [hQ, Matrix.mul_assoc, h, Matrix.mul_assoc],
      fun h ↦ by rw [hP, Matrix.mul_assoc, h, Matrix.mul_assoc]⟩
  let G : Matrix (N ⊕ m) (N ⊕ m) (Ô E) := glueMatrix O z V.fixedEmb D
  obtain ⟨C, hCG⟩ : ∃ C : Matrix (N ⊕ m) (N ⊕ m) (Ô E), C * G = O.genIntAdele • 1 :=
    V.exists_mul_glueMatrix_eq hBD
  -- Reorder the basis of the lattice so that the indices `z` of `V°` go to the indices `O.incl`.
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (f := V.ε ∘ inr ∘ z) (g := O.incl)
    (V.ε.injective.comp (inr_injective.comp z.injective)) O.incl.injective
  let ε' : N ⊕ m ≃ n := V.ε.trans σ
  have hε' : ∀ i : r, ε' (inr (z i)) = O.incl i := hσ

  obtain ⟨L, hL⟩ : ∃ L : DividedLattice O,
      L.reducedInverse = (reindex ε' V.ε G).map O.chosenModulusSq.reduction :=
    DividedLattice.exists_reducedInverse_eq (reindex V.ε ε' C) _ (by simp [hCG, submatrix_smul])
  have h_blockNormalised_iff (x : Matrix n r O.chosenModulusSq.ResidueRing)
      (Y : V.congruenceGroup) :
      V.IsBlockNormalised s (x * Y.val.val) ↔
        x.submatrix (V.ε ∘ inr ∘ z) id = Y⁻¹.val.val ∧
          L.reducedInverse * x = V.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl :=
    V.isBlockNormalised_mul_iff s hε' hL h_rows x Y
  refine ⟨L,
    { existsUnique := fun x hx ↦ ?_
      mul_eq_of_isBlockNormalised := fun x Y hY ↦ ((h_blockNormalised_iff x Y).1 hY).2
      exists_cols_eq_zero := ?_ }⟩
  · -- The rows `z` show that the top block of `x` on `V°` is `1` modulo `ϖ`; `Y` is its inverse,
    -- and this determines it.
    have h_one : V.genResidue • (1 - x.submatrix (V.ε ∘ inr ∘ z) id) = 0 := by
      ext i j
      simpa [G, glueMatrix, apply_ite, Matrix.mul_apply, inclMatrix, diagonal_apply, mul_sub,
        Matrix.one_apply, sub_eq_zero] using
        congrFun₂ ((V.reducedInverse_mul_eq_iff hε' hL x).1 hx).symm (inr (z i)) j
    obtain ⟨Y, hY⟩ : ∃ Y : V.congruenceGroup,
        Y⁻¹.val.val = x.submatrix (V.ε ∘ inr ∘ z) id := by
      simpa only [sub_sub_cancel] using V.exists_congruenceGroup_inv_eq_one_sub h_one
    refine ⟨Y, (h_blockNormalised_iff x Y).2 ⟨hY.symm, hx⟩,
      fun Y' hY' ↦ inv_injective (Subtype.ext (Units.ext ?_))⟩
    rw [hY, ((h_blockNormalised_iff x Y').1 hY').1]
  · -- The columns of `glueMatrix` in `V″` are `(D; 0)`, and `D` is a left multiple of the stacked
    -- rows.
    obtain ⟨K, hK⟩ := V.exists_genResidue_mul_stackOverGenScalar_eq_zero s
    have h_cols (x y : N) (hy : y ∉ range V.dividedEmb) :
        V.genResidue * (D.map O.chosenModulusSq.reduction * K.val) x y = 0 := by
      rw [hQ, Matrix.mul_assoc, Matrix.mul_apply]
      simp [mul_add, mul_sum, mul_left_comm V.genResidue, hK _ y hy]
    refine ⟨K, ?_⟩
    simpa [hL, G, glueMatrix, ← submatrix_map, ε'.surjective.forall, Matrix.mul_apply, -Matrix.map_apply,
      fromBlocks_map] using h_cols

end DividedSplitting

end GluedForms

end New.Rows

end

end GrhPort4

-- New.OneLift.ComparisonOperator.LineCoordinates
section GrhPort5

/-!
# The polynomial map ζ, the datum Ψ^add and the series Υ; norm, degree and denominator of ζ

Fix admissible data `D`, a tame character `ϑ` and an index `1 ≤ j ≤ m`. Write `E^n` for the standard
definite space of rank `n`, V″ for the one on `New.Data.FirstFactorIndex` and
W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m} for the one on `New.Data.AddedIndex`. Throughout, k = `D.k`,
m = `D.m`, M = `D.M`, and W_j is the space on `D.RowIndex` with r₊ = `D.posRank j` = k + j − 1 plus
signs. This file defines the constant rows 𝖼, the datum Ψ^add and the series Υ, which is built from
theta kernels of definite spaces. It also defines the polynomial map ζ to the Weyl module of μ⁺ with
P_V = P_{ζ(z)}(X). Here P_V has one determinant det(𝖼; X z) for each column of μ⁺, with variables X
in the positive basis vectors of W_j and variables z in W^add. This file bounds the norm, the degree
and the denominator of ζ.

## Main definitions and results

* `New.HasWeightNormSqLe`, `New.HasWeightNormSqLeIf`: "F has weight κ and squared norm at most b",
  outright or under a condition. Under finite products the weights add and the bounds multiply.
* `New.Data.constantRows`, `New.Data.stackedDetProdCoords`: the matrices 𝖼 of 2m constant rows, one
  for each column of μ⁺ at each infinite place (`New.Data.DetIndex`), and the coordinates of ζ.
* `New.Data.addedDatum`, `New.Data.leftSideSeries`: the datum Ψ^add on W^add and the series Υ.
* `New.Data.toPoly_stackedDetProdCoords`, `New.Data.weylNormSq_comp_eval_stackedDetProdCoords_le`:
  P_V is the polynomial of ζ, and when the entries of Y and the values of z are small, the squared
  norm of ζ(z) is bounded.
* `New.Data.exists_isHomogeneousOverEntries_smul_stackedDetProdCoords`: ζ is homogeneous of one
  degree `d`, and one integer `H ≤ (d ^ d) ^ 3` clears its denominators.

Notions from other files:
* `New.toPoly`, `New.weylNormSq`: the polynomial of a coordinate vector of weight κ, and the squared
  norm of the vector for the Gram matrix of κ. Here `κ τ h` counts the columns of height `h` at `τ`.
* `New.Data.DetIndex`: the columns of μ⁺ at the place τ. The number of those of height h < r₊ is
  `(untwistedDescentPair j).colsPlus τ h`, and Δ′ = `D.reducedHalfGap` have height r₊.
* `New.Data.FirstFactorIndex`: the indices of W_j, (E^j)⁻, E^{3m−j} and W♭ = E^{6m+1}.
* `New.Data.ChoiceIndex`: the choices, each a matrix Λ modulo ϖ² with a class h♭ of U(W♭) and rows
  for the columns of height r₊ (`New.Data.RowChoice`).
* `New.Data.TameChar`, `New.Data.twistModulus`: a character `ϑ` of U(1)(𝔸) of weight 0 with tame
  part on a finite set Q = `ϑ.Q` of places, and the moduli ϖ^c Q.

## Relation to the literature

See `New.OneLift.ComparisonOperator.FirstFactors` for related work.
-/

noncomputable section

/-! ## Norm bounds for products of semi-invariants -/

section SemiInvariantNorm

variable {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]

/-- `F` is the polynomial (`toPoly`) of a coordinate vector `ξ` of weight `κ` whose squared norm for
the Gram matrix of `κ` (`weylNormSq`) is at most `b`. -/
def New.HasWeightNormSqLe (κ : Φ → ℕ → ℕ) (F : MatrixPoly (Σ _ : Φ, n) ℂ) (b : ℝ) : Prop :=
  ∃ ξ : WeylIndex n κ → ℂ, toPoly (fun _ : Φ ↦ n) κ ξ = F ∧ weylNormSq ξ ≤ b

/-- A bound on the squared norm of a coordinate vector is nonnegative. -/
lemma New.HasWeightNormSqLe.nonneg {κ : Φ → ℕ → ℕ} {F : MatrixPoly (Σ _ : Φ, n) ℂ} {b : ℝ}
    (hF : HasWeightNormSqLe κ F b) : 0 ≤ b := by
  obtain ⟨ξ, -, hξ_le⟩ := hF
  exact (weylNormSq_nonneg ξ).trans hξ_le

lemma New.HasWeightNormSqLe.one :
    HasWeightNormSqLe (0 : Φ → ℕ → ℕ) (1 : MatrixPoly (Σ _ : Φ, n) ℂ) 1 := by
  -- The coordinate vector is evaluation at `0`; its polynomial is an empty product of minors.
  have h_kernel : weylKernel (fun _ : Φ ↦ n) 0 (0 : (Σ _ : Φ, n) × ℕ → ℂ) = 1 := by
    simp [weylKernel, highestPoly, tableauPoly]
  refine ⟨weylEval (fun _ ↦ n) 0 0, by rw [toPoly_weylEval, h_kernel], ?_⟩
  simp [weylNormSq, GL.star_weylEval, h_kernel]

/-- If `F` is the polynomial of a vector of the Weyl module of weight `κ` with squared norm for the
Gram matrix at most `b` (`HasWeightNormSqLe`), and likewise `G` for `κ'` and `c`, then `F * G` has
weight `κ + κ'` and squared norm at most `b * c`. -/
lemma New.HasWeightNormSqLe.mul {κ κ' : Φ → ℕ → ℕ} {F G : MatrixPoly (Σ _ : Φ, n) ℂ} {b c : ℝ}
    (hF : HasWeightNormSqLe κ F b) (hG : HasWeightNormSqLe κ' G c) :
    HasWeightNormSqLe (κ + κ') (F * G) (b * c) := by
  obtain ⟨ξ, hξ, hξ_le⟩ := hF
  obtain ⟨η, hη, hη_le⟩ := hG
  -- The product of two semi-invariants is a semi-invariant of the sum of the weights.
  have hFG_mem : F * G ∈ nablaFamily ℂ (fun _ : Φ ↦ n) (κ + κ') := by
    rw [nablaFamily, diagramWeight_add]
    exact SetLike.mul_mem_graded (range_toPoly.le ⟨ξ, hξ⟩) (range_toPoly.le ⟨η, hη⟩)
  obtain ⟨ζ, hζ : toPoly (fun _ ↦ n) (κ + κ') ζ = F * G⟩ := range_toPoly.ge hFG_mem
  have hζ_le : weylNormSq ζ ≤ weylNormSq ξ * weylNormSq η :=
    weylNormSq_le_mul_of_toPoly_eq (by rw [hζ, hξ, hη])
  exact ⟨ζ, hζ, hζ_le.trans
    (mul_le_mul hξ_le hη_le (weylNormSq_nonneg η) ((weylNormSq_nonneg ξ).trans hξ_le))⟩

/-- Under a finite product the weights add and the bounds on the squared norm multiply. -/
lemma New.HasWeightNormSqLe.prod {ι : Type*} {s : Finset ι} {κ : ι → Φ → ℕ → ℕ}
    {F : ι → MatrixPoly (Σ _ : Φ, n) ℂ} {b : ι → ℝ}
    (hF : ∀ i ∈ s, HasWeightNormSqLe (κ i) (F i) (b i)) :
    HasWeightNormSqLe (∑ i ∈ s, κ i) (∏ i ∈ s, F i) (∏ i ∈ s, b i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using HasWeightNormSqLe.one
  | cons i s hi ih => simpa using (hF i (by simp)).mul (ih fun j hj ↦ hF j (by simp [hj]))

/-- `F` is the polynomial of a coordinate vector `ξ` of weight `κ`, and if the condition `p` holds,
the squared norm of `ξ` is at most `b`. -/
def New.HasWeightNormSqLeIf (p : Prop) (κ : Φ → ℕ → ℕ) (F : MatrixPoly (Σ _ : Φ, n) ℂ) (b : ℝ) :
    Prop :=
  ∃ ξ : WeylIndex n κ → ℂ, toPoly (fun _ : Φ ↦ n) κ ξ = F ∧ (p → weylNormSq ξ ≤ b)

/-- `F` has weight `κ` and, under `p`, squared norm at most `b` exactly when it has weight `κ` and
squared norm at most some `c` with `c ≤ b` under `p`. -/
lemma New.hasWeightNormSqLeIf_iff {p : Prop} {κ : Φ → ℕ → ℕ} {F : MatrixPoly (Σ _ : Φ, n) ℂ}
    {b : ℝ} :
    HasWeightNormSqLeIf p κ F b ↔ ∃ c : ℝ, HasWeightNormSqLe κ F c ∧ (p → c ≤ b) :=
  ⟨fun ⟨ξ, hξ, hξ_le⟩ ↦ ⟨weylNormSq ξ, ⟨ξ, hξ, le_rfl⟩, hξ_le⟩,
    fun ⟨_, ⟨ξ, hξ, hξ_le⟩, hc_le⟩ ↦ ⟨ξ, hξ, fun hp ↦ hξ_le.trans (hc_le hp)⟩⟩

/-- If each `F i` has weight `κ i` and, under `p`, squared norm at most `b i`, then the product has
weight `∑ κ i` and, under `p`, squared norm at most `∏ b i`. -/
lemma New.HasWeightNormSqLeIf.prod {p : Prop} {ι : Type*} {s : Finset ι} {κ : ι → Φ → ℕ → ℕ}
    {F : ι → MatrixPoly (Σ _ : Φ, n) ℂ} {b : ι → ℝ}
    (hF : ∀ i ∈ s, HasWeightNormSqLeIf p (κ i) (F i) (b i)) :
    HasWeightNormSqLeIf p (∑ i ∈ s, κ i) (∏ i ∈ s, F i) (∏ i ∈ s, b i) := by
  -- Each factor has an unconditional bound `c i`, and `c i ≤ b i` under `p`.
  choose! c hc hc_le using fun i hi ↦ hasWeightNormSqLeIf_iff.1 (hF i hi)
  refine hasWeightNormSqLeIf_iff.2 ⟨∏ i ∈ s, c i, HasWeightNormSqLe.prod hc, fun hp ↦ ?_⟩
  exact Finset.prod_le_prod₀ (fun i hi ↦ (hc i hi).nonneg) fun i hi ↦ hc_le i hi hp

open Matrix in
/-- For the weight with one column of height `h < card N` at `τ`, the kernel `weylKernel` at `y`
(the highest weight polynomial at `yᵀ x`) is the leading `h × h` minor of `yᵀ x` in block `τ`. -/
lemma New.eval_weylKernel_single_eq_det {N : Type} [Fintype N] [DecidableEq N] (τ : Φ) {h : ℕ}
    (h_lt : h < Fintype.card N) (y x : (Σ _ : Φ, N) × ℕ → ℂ) :
    (weylKernel (fun _ : Φ ↦ N) (Pi.single τ (Pi.single h 1)) y).eval x =
      (of fun a b : Fin h ↦ ∑ u : N, y (⟨τ, u⟩, a) * x (⟨τ, u⟩, b)).det := by
  -- Of the leading minors in `highestPoly`, only the one of size `h` at `τ` has nonzero exponent.
  simp [weylKernel, highestPoly, tableauPoly, minor, det_apply, rowSubst,
    Fin.val_eq_val _ ⟨h, h_lt⟩, Pi.single_apply, ite_apply, apply_ite]

open Matrix in
/-- Let a function `F` of `h` columns be the sum, over the `h`-subsets `S` of `N`, of the minor on
`S` times the value of `F` at the unit columns on `S`. Take the weight whose diagram is one column
of height `h < card N` at the place `τ` in `Φ` and is empty at the other places; `WeylIndex` indexes
a basis of its Weyl module. Then `F` is the polynomial `toPoly ξ` = ∑ (G ξ)ᵢ bᵢ of a vector `ξ`,
where G is the Gram matrix and the bᵢ are the basis products of minors, and the squared norm
`weylNormSq ξ` = ξ* G ξ is the sum of the squared moduli of these values. -/
lemma New.exists_toPoly_single_eq {N : Type} [Fintype N] [LinearOrder N] [DecidableEq N]
    (τ : Φ) {h : ℕ} (h_lt : h < Fintype.card N) (F : Matrix N (Fin h) ℂ → ℂ)
    (h_expand : ∀ X : Matrix N (Fin h) ℂ, F X = ∑ S : Set.powersetCard N h,
      (X.submatrix (enumSubset S) id).det * F ((1 : Matrix N N ℂ).submatrix id (enumSubset S))) :
    ∃ ξ : WeylIndex N (Pi.single τ (Pi.single h 1) : Φ → ℕ → ℕ) → ℂ,
      (∀ x : (Σ _ : Φ, N) × ℕ → ℂ,
        (toPoly (fun _ : Φ ↦ N) (Pi.single τ (Pi.single h 1)) ξ).eval x =
          F (.of fun (u : N) (a : Fin h) ↦ x (⟨τ, u⟩, a))) ∧
      weylNormSq ξ = ∑ S : Set.powersetCard N h,
        ‖F ((1 : Matrix N N ℂ).submatrix id (enumSubset S))‖ ^ 2 := by
  -- `unit S` is the array of the unit columns on `S`; evaluation at it has the minor on `S` as its
  -- polynomial. The vector `ξ` combines these evaluations with the values `c S` of `F`.
  let κ : Φ → ℕ → ℕ := Pi.single τ (Pi.single h 1)
  let unit (S : Set.powersetCard N h) : (Σ _ : Φ, N) × ℕ → ℂ := fun (⟨_, u⟩, a) ↦
    if ha : a < h then (1 : Matrix N N ℂ) u (enumSubset S ⟨a, ha⟩) else 0
  have h_minor (S : Set.powersetCard N h) (x : (Σ _ : Φ, N) × ℕ → ℂ) :
      (weylKernel (fun _ ↦ N) κ (unit S)).eval x =
        ((of fun u (a : Fin h) ↦ x (⟨τ, u⟩, a)).submatrix (enumSubset S) id).det := by
    rw [eval_weylKernel_single_eq_det τ h_lt]
    simp [unit, Matrix.one_apply, Matrix.submatrix]
  let c (S : Set.powersetCard N h) : ℂ := F ((1 : Matrix N N ℂ).submatrix id (enumSubset S))
  let ξ : WeylIndex N κ → ℂ := ∑ S, c S • weylEval (fun _ ↦ N) κ (unit S)
  have h_eval (x : (Σ _ : Φ, N) × ℕ → ℂ) :
      (toPoly (fun _ ↦ N) κ ξ).eval x = F (.of fun u a ↦ x (⟨τ, u⟩, a)) := by
    rw [h_expand]
    simp [ξ, c, toPoly_weylEval, MvPolynomial.smul_eval, h_minor, mul_comm]
  refine ⟨ξ, h_eval, ?_⟩
  -- The pairing of `ξ` with evaluation at `unit S` is the value `c S` of its polynomial there.
  have h_pair (S : Set.powersetCard N h) :
      weylEval (fun _ ↦ N) κ (unit S) ⬝ᵥ (weylGram (fun _ ↦ N) κ).map (↑) *ᵥ ξ = c S := by
    simp [← GL.eval_toPoly, h_eval, c, unit, Matrix.submatrix, Matrix.one_apply]
  have h_unit (S : Set.powersetCard N h) : star (unit S) = unit S := by
    ext ⟨⟨τ', u⟩, a⟩
    simp [unit, Matrix.one_apply, apply_dite (starRingEnd ℂ), apply_ite (starRingEnd ℂ)]
  have h_star : star ξ = ∑ S, star (c S) • weylEval (fun _ ↦ N) κ (unit S) := by
    simp_rw [ξ, star_sum, star_smul, GL.star_weylEval, h_unit]
  have h_sum : star ξ ⬝ᵥ (weylGram (fun _ ↦ N) κ).map (↑) *ᵥ ξ = ∑ S, star (c S) * c S := by
    simp_rw [h_star, sum_dotProduct, smul_dotProduct, h_pair, smul_eq_mul]
  rw [weylNormSq, h_sum]
  simp [c, Complex.conj_mul', ← Complex.ofReal_pow]

open Matrix in
/-- Take the weight whose diagram is one column of height `h < card N` at the place `τ` in `Φ` and
is empty at the other places; `WeylIndex` indexes a basis of its Weyl module. The determinant of the
matrix `((0; X) | Z)`, with variables `X` in `h` columns and with columns indexed through `e`, is
the polynomial `toPoly ξ` = ∑ (G ξ)ᵢ bᵢ of a vector `ξ`, where G is the Gram matrix and the bᵢ are
the basis products of minors. The squared norm `weylNormSq ξ` = ξ* G ξ is at most the product of the
squared lengths of the columns of `Z`. -/
lemma New.exists_toPoly_eq_det_and_weylNormSq_le {a N c : Type} [Fintype a] [DecidableEq a]
    [Fintype N] [DecidableEq N] [Fintype c] (τ : Φ) {h : ℕ} (h_lt : h < Fintype.card N)
    (e : a ⊕ N ≃ Fin h ⊕ c) (Z : Matrix (a ⊕ N) c ℂ) :
    ∃ ξ : WeylIndex N (Pi.single τ (Pi.single h 1) : Φ → ℕ → ℕ) → ℂ,
      (∀ x : (Σ _ : Φ, N) × ℕ → ℂ,
        (toPoly (fun _ : Φ ↦ N) (Pi.single τ (Pi.single h 1)) ξ).eval x =
          (((fromRows 0 (of fun (u : N) (b : Fin h) ↦ x (⟨τ, u⟩, b))).fromCols Z).submatrix
            id e).det) ∧
      weylNormSq ξ ≤ ∏ b : c, ∑ x : a ⊕ N, ‖Z x b‖ ^ 2 := by
  -- Expand along the first `h` columns. Up to sign the coordinates are the complementary minors;
  -- the Cauchy–Binet formula and Hadamard's inequality bound the sum of their squared moduli.
  let _ : LinearOrder N := .lift' (Fintype.equivFin N) (Equiv.injective _)
  let one : Matrix (a ⊕ N) (a ⊕ N) ℂ := 1
  let F (X : Matrix N (Fin h) ℂ) : ℂ :=
    ((fromCols (one.submatrix id Sum.inr * X) Z).submatrix id e).det
  have h_rows (X : Matrix N (Fin h) ℂ) : one.submatrix id Sum.inr * X = fromRows 0 X := by
    ext (u | u) b <;> simp [one, Matrix.mul_apply, Matrix.one_apply]
  have h_unit (S : Set.powersetCard N h) :
      one.submatrix id Sum.inr * (1 : Matrix N N ℂ).submatrix id (enumSubset S) =
        one.submatrix id (Sum.inr ∘ enumSubset S) := by
    ext
    simp [Matrix.mul_apply, Matrix.one_apply]
  have h_expand (X : Matrix N (Fin h) ℂ) : F X = ∑ S : Set.powersetCard N h,
      (X.submatrix (enumSubset S) id).det *
        F ((1 : Matrix N N ℂ).submatrix id (enumSubset S)) := by
    simp only [F, h_unit]
    exact det_fromCols_eq_sum_minors e Sum.inr X Z
  obtain ⟨ξ, h_eval, h_norm⟩ := exists_toPoly_single_eq τ h_lt F h_expand
  refine ⟨ξ, fun x ↦ by simp only [h_eval, F, h_rows], ?_⟩
  calc weylNormSq ξ = ∑ S : Set.powersetCard N h,
        ‖((fromCols (one.submatrix id (Sum.inr ∘ enumSubset S)) Z).submatrix id e).det‖ ^ 2 := by
        simp only [h_norm, F, h_unit]
    _ ≤ ∏ b, ∑ x, ‖Z x b‖ ^ 2 := sum_norm_det_fromCols_sq_le e .inr Z

end SemiInvariantNorm

namespace New.Data

/-!
## Index sets, constant rows, datum and series

`modKernelStdSpace S a b 𝔪 Ψ P` is the theta kernel of a space `S` and a standard definite space,
with characters `a`, `b`, a function `Ψ` on matrices modulo `𝔪` and a polynomial `P`.
`New.stdClassSum K` is the class sum of level `K` on a standard definite space. `New.inclMatrix` is
the matrix of a map of index sets.
-/

section LineDefs

open Matrix Rows WeilData Fintype U Sum Equiv

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (j : D.LiftIndex)

/-- The chosen representative h♭ in U(W♭)(𝔸_f) of the class in `i`. -/
abbrev RowChoice.classRep (i : D.RowChoice) : Gf D.E D.FlatIndex := i.1.out

/-- The row indices chosen in `i`: `i.rows τ k` is the k-th list of 2m rows at the place τ. -/
abbrev RowChoice.rows (i : D.RowChoice) :
    D.Φ → Fin D.reducedHalfGap → Fin (2 * D.m) → D.FlatIndex := i.2

/-- The matrix Λ modulo ϖ² of the choice `i`. -/
abbrev ChoiceIndex.matrix {j : D.LiftIndex} (i : ChoiceIndex j) :
    Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing := i.1

/-- The class h♭ and the rows of the choice `i`. -/
abbrev ChoiceIndex.rowChoice {j : D.LiftIndex} (i : ChoiceIndex j) : D.RowChoice := i.2

/-- The index set of the definite space W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m}, with W♭ = E^{6m+1}. -/
abbrev AddedIndex : Type := Fin (2 * D.m + (D.m - j)) ⊕ D.FlatIndex ⊕ D.CarrierIndex

/-- The two groupings of the summands of W: as W_j ⊕ (E^j)⁻ ⊕ W^add, and as E^{3m} ⊕ W′, where
E^{3m} is on `D.CarrierIndex` and W′ = W_j ⊕ (E^j)⁻ ⊕ E^{3m−j} ⊕ W♭ is on `D.FirstFactorIndex j`. -/
def regroupEquiv : D.RowIndex ⊕ Fin j ⊕ AddedIndex j ≃ D.CarrierIndex ⊕ FirstFactorIndex j :=
  -- the inverse moves `D.CarrierIndex` to the end and reassociates
  ((sumComm ..).trans ((sumAssoc ..).trans
    ((sumAssoc ..).trans (sumCongr (Equiv.refl D.RowIndex) (sumAssoc ..))))).symm

/-- A bijection, chosen from equality of cardinalities, from 2m indices together with those of V″
to `D.posRank j = k + j − 1` indices together with those of W^add. -/
def posEquiv : Fin (2 * D.m) ⊕ FirstFactorIndex j ≃ Fin (D.posRank j) ⊕ AddedIndex j :=
  equivOfCardEq <| by
    -- `↓` counts `D.RowIndex` as a whole; what is left is `D.r + j = D.posRank j + D.m`
    simp [↓card_rowIndex]
    grind

/-- The constant rows: a matrix 𝖼 with 2m rows for each column of μ⁺ at the place τ
(`DetIndex j τ`). Its columns are the r₊ = `D.posRank j` positive indices of W_j and the indices of
W^add. For a column of height h < r₊, row a is the basis vector of W_j at the positive index h + a
if h + a < r₊, and the basis vector number a of E^{3m−j} otherwise. For the l-th column of height
r₊, the rows are the rows `i.rows τ l` of τ(Y), placed in the columns of W♭. -/
def constantRows (i : D.RowChoice) (Y : Matrix D.FlatIndex D.FlatIndex D.E)
    (τ : NumberField.InfinitePlace D.E) :
    DetIndex j τ → Matrix (Fin (2 * D.m)) (Fin (D.posRank j) ⊕ AddedIndex j) ℂ :=
  (fun h ↦ (inclMatrix ℂ fun a : Fin (2 * D.m) ↦
      if ha : (h.1 + a : ℕ) < D.posRank j then Sum.inl ⟨h.1 + a, ha⟩
      else inr (Sum.inl (a.castAdd (D.m - j))))ᵀ) ⊕ᵥ
    fun k : Fin D.reducedHalfGap ↦
      fromCols 0 (fromCols 0 (fromCols ((Y.map (Φ τ)).submatrix (i.rows τ k) id) 0))

/-- The polynomial map ζ: the coordinates, in the columns X at the positive indices of W_j
(`firstColsCoord`), of the product P_V of the determinants det(𝖼; X z), with 𝖼 from
`constantRows j i Y` and the rows of variables indexed by V″. Here `firstColsCoord` reads P_V as a
polynomial in X with coefficients in z (`inFirstCols`) and takes its coordinate at a basis index of
weight μ⁺ (`WeylIndexFamily`). So each coordinate is a polynomial in the variables z in the columns
of W^add. -/
abbrev stackedDetProdCoords (i : D.RowChoice) (Y : Matrix D.FlatIndex D.FlatIndex D.E) :
    WeylIndexFamily (fun _ : NumberField.InfinitePlace D.E ↦ FirstFactorIndex j)
      (untwistedDescentPair j).colsPlus →
      MvPolynomial (NumberField.InfinitePlace D.E × FirstFactorIndex j × AddedIndex j) ℂ :=
  firstColsCoord (untwistedDescentPair j).colsPlus
    (stackedDetProd (posEquiv j) (constantRows j i Y))

/-- The reduction homomorphism O_E/ϖ²Q → O_E/ϖ², where ϖ is the product of the chosen places and Q
the product of the places in `ϑ.Q`. -/
abbrev forgetTwist : (D.twistModulus ϑ 2).ResidueRing →+* (D.untwistedModulus 2).ResidueRing :=
  reduceToChosenModulusSq

/-- The datum Ψ^add on matrices `z` modulo ϖ²Q with columns in W^add, for the matrix Λ = `u` modulo
ϖ² (`D.untwistedModulus 2`, ϖ the product of the chosen places). It is `0` unless
the columns on E^{3m−j} and W♭ are those of the identity matrix on `FirstFactorIndex j`. In that
case it is ψ_Λ^inv(z′), the sum over `g` in GL_{3m}(O_E/ϖ²) of ψ_Λ (`New.Rows.traceChar u`,
y ↦ ψ(tr(y Λ)) for a primitive additive character ψ) at z′ g, where z′ consists of the columns on
E^{3m} modulo ϖ². -/
def addedDatum (u : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
    (z : Matrix (FirstFactorIndex j) (AddedIndex j) (D.twistModulus ϑ 2).ResidueRing) : ℂ :=
  if z.submatrix id (Sum.map id Sum.inl) = inclMatrix (D.twistModulus ϑ 2).ResidueRing
    (.map (inr ∘ inr) id)
    then
    ∑ g : GL D.CarrierIndex _, traceChar u (z.toCols₂.toCols₂.map (forgetTwist ϑ) * g.1)
  else 0

/-- The coordinate l of the series Υ at h, for the choice `i`: the kernel of ((E^j)⁻, V″)
at (1, h), whose datum is the indicator of the columns of the identity matrix, times the class sum
over h′ in U(E^{3m}) of 𝖺(h′) χ′(h′) 𝖪[ζ_l]((1, h♭, h′), h). Here 𝖺χ′ is `New.Rows.carrierCoeff` at
the character χ′ = χ^j ϑ (`twistedChiMPow`), a class sum of theta kernels of (E^m, E^{3m}). 𝖪 is the
kernel of (W^add, V″) with both characters ν″ = `firstFactorChar` and the datum Ψ^add =
`New.Data.addedDatum` for the matrix Λ of `i`, and ζ = `New.Data.stackedDetProdCoords` is formed
with the short basis `D.shortRows` at the class h♭ of `i`. The first kernel has characters
`upsilonU1 ^ j` (υ on the norm-one ideles) and ν″, and `blockSumOne` forms the block diagonal point
(1, h♭, h′). -/
def leftSideSeries (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j))
    (l : WeylIndexFamily (fun _ : NumberField.InfinitePlace D.E ↦ FirstFactorIndex j)
      (untwistedDescentPair j).colsPlus) : ℂ :=
  modKernelStdSpace (stdSpace D.E (Fin j)).neg (upsilonU1 ^ j.val) (firstFactorChar ϑ j)
    (D.twistModulus ϑ 2)
      (Pi.single (inclMatrix (D.twistModulus ϑ 2).ResidueRing (Sum.inl ∘ inr ∘ Sum.inl)) 1) 1 1 h *
    stdClassSum (stdLevel D.E D.CarrierIndex) fun c : Gf D.E D.CarrierIndex ↦
      carrierCoeff D.m (twistedChiMPow ϑ j) c *
        modKernelStdSpace (stdSpace D.E (AddedIndex j)) (firstFactorChar ϑ j) (firstFactorChar ϑ j)
          (D.twistModulus ϑ 2)
          (addedDatum ϑ j i.matrix) (stackedDetProdCoords j i.rowChoice (D.shortRows i.rowChoice) l)
          (1, blockSumOne (1, blockSumOne (i.rowChoice.classRep, c))) h

end LineDefs

/-!
## The polynomial map ζ

The polynomial P_V, which is `New.Rows.stackedDetProd` for the constant rows at `j`, `i` and `Y`, is
a product of determinants det(𝖼; X z). Each has `2 m` constant rows `𝖼` stacked over rows of
variables, one row for each index in `D.FirstFactorIndex j`.
-/

section LineCoordinates

open Matrix MvPolynomial Rows Fintype «GL» ComplexOrder Norms.L2Operator Complex Matrix.Module
open Finset hiding map

variable {P : Parameters} {D : Data P}

/-- Let μ⁺ be the diagram with `(untwistedDescentPair j).colsPlus τ h` columns of height `h` at the
infinite place `τ`, from the data of the `j`-th theta lift of `D`. The set `DetIndex j τ`, which
indexes the determinants at `τ`, has one element for each column of μ⁺: its cardinality is the sum
of the column counts over the heights below the rank `card (FirstFactorIndex j)` of V″. -/
lemma card_detIndex_eq_sum (j : D.LiftIndex) (τ : NumberField.InfinitePlace D.E) :
    Fintype.card (DetIndex j τ) =
      ∑ h ∈ range (Fintype.card (FirstFactorIndex j)), (untwistedDescentPair j).colsPlus τ h := by
  -- The weight is `D.reducedHalfGap` at the height `D.posRank j` and vanishes beyond.
  have h_lt : D.posRank j < Fintype.card (FirstFactorIndex j) := by
    grind [card_sum, Fintype.card_fin, card_rowIndex, targetParameter_eq]
  have h_zero : ∀ h ≥ D.posRank j + 1, (untwistedDescentPair j).colsPlus τ h = 0 := by
    grind [descentPair]
  have h_top : (untwistedDescentPair j).colsPlus τ (D.posRank j) = D.reducedHalfGap := by
    grind [descentPair, reducedHalfGap, targetParameter_eq]
  calc Fintype.card (DetIndex j τ)
    _ = ∑ h ∈ range (D.posRank j), (untwistedDescentPair j).colsPlus τ h + D.reducedHalfGap := by
        simp [← sum_range]
    _ = ∑ h ∈ range (D.posRank j + 1), (untwistedDescentPair j).colsPlus τ h := by
        rw [sum_range_succ, h_top]
    _ = ∑ h ∈ range (Fintype.card (FirstFactorIndex j)), (untwistedDescentPair j).colsPlus τ h :=
        (eventually_constant_sum h_zero h_lt).symm

/-- The number of determinants at the infinite place `τ` is at most `natB + offWeight + Δ + m Δ`:
`D.natB` is the weight b at the b-places as a natural number, `D.offWeight` the weight at the other
places, and Δ = `D.gap` = 2 r⁸ the gap of the data. -/
lemma card_detIndex_le (j : D.LiftIndex) (τ : NumberField.InfinitePlace D.E) :
    Fintype.card (DetIndex j τ) ≤ D.natB + D.offWeight + D.gap + D.m * D.gap := by
  -- By `card_detIndex_add_firstFactorCharExp` the count is at most the weight `D.liftWeight j τ`,
  -- and `j ≤ m`.
  have h_mul : j * D.gap ≤ D.m * D.gap := mul_le_mul_left j.2.2 D.gap
  grind [card_detIndex_add_firstFactorCharExp j τ, D.weight_le_natB_add_offWeight τ]

/-- The number `card (DetIndex j τ)` of determinants at the infinite place `τ` is the number of
columns of μ⁺. This is the sum of `(untwistedDescentPair j).colsPlus τ h` over heights
`h < card (FirstFactorIndex j)`. It is at most `D.natB + D.offWeight + D.gap + D.m * D.gap`. -/
lemma card_detIndex (j : D.LiftIndex) (τ : NumberField.InfinitePlace D.E) :
    Fintype.card (DetIndex j τ) =
        ∑ h ∈ range (Fintype.card (FirstFactorIndex j)), (untwistedDescentPair j).colsPlus τ h ∧
      Fintype.card (DetIndex j τ) ≤ D.natB + D.offWeight + D.gap + D.m * D.gap :=
  ⟨card_detIndex_eq_sum j τ, card_detIndex_le j τ⟩

/-- Let `Z` have the `2 m + card (FirstFactorIndex j)` rows of a determinant det(𝖼; X z) at `j`, and
as columns the last `D.posRank j - h ≤ j` of the `D.posRank j` positive indices of W_j and the
indices `AddedIndex j` of W^add = E^{3m−j} ⊕ W♭ ⊕ E^{3m}, at most `12 m + 1` columns in all. If its
entries are at most `M ^ 4`, for the integers `m = D.m` and `M = D.M` of the data, the product of
the squared lengths of its columns is at most `(M ^ 9) ^ (12 m + 1)`. -/
lemma prod_sum_norm_sq_le_M_pow (j : D.LiftIndex) {h : ℕ} (h_rest : D.posRank j - h ≤ j)
    {Z : Matrix (Fin (2 * D.m) ⊕ FirstFactorIndex j) (Fin (D.posRank j - h) ⊕ AddedIndex j) ℂ}
    (hZ : ∀ (a : Fin (2 * D.m) ⊕ FirstFactorIndex j) (b : Fin (D.posRank j - h) ⊕ AddedIndex j),
      ‖Z a b‖ ≤ D.M ^ 4) :
    ∏ b : Fin (D.posRank j - h) ⊕ AddedIndex j,
      ∑ a : Fin (2 * D.m) ⊕ FirstFactorIndex j, ‖Z a b‖ ^ 2 ≤
      (↑(D.M ^ 9) : ℝ) ^ (12 * D.m + 1) := by
  have h_rows : card (Fin (2 * D.m) ⊕ FirstFactorIndex j) = D.r + 11 * D.m + 1 := by
    grind [card_sum, Fintype.card_fin, card_rowIndex]
  have h_cols : card (Fin (D.posRank j - h) ⊕ AddedIndex j) ≤ 12 * D.m + 1 := by
    grind [card_sum, Fintype.card_fin]
  -- Each column has squared length at most `(r + 11 m + 1) M ^ 8 ≤ M ^ 9`.
  have h_col (b : Fin (D.posRank j - h) ⊕ AddedIndex j) :
      ∑ a, ‖Z a b‖ ^ 2 ≤ (D.M ^ 9 : ℝ) := calc
    _ ≤ ∑ _a : Fin (2 * D.m) ⊕ FirstFactorIndex j, (D.M ^ 4 : ℝ) ^ 2 :=
        sum_le_sum fun a _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hZ a b) 2
    _ = (D.r + 11 * D.m + 1 : ℕ) * (D.M ^ 4 : ℝ) ^ 2 := by
        rw [sum_const, card_univ, h_rows, nsmul_eq_mul]
    _ ≤ D.M ^ 9 := D.le_of_hasLogBound
  refine (prod_le_prod₀ (fun b _ ↦ by positivity) fun b _ ↦ h_col b).trans ?_
  simpa using pow_le_pow_right₀ (D.le_of_hasLogBound : (1 : ℝ) ≤ D.M ^ 9) h_cols

/-- The entries that a specialisation by `z` and `φ` puts into the determinants have norm at most
`M ^ 4`, where `M = D.M`. -/
structure IsSmallSpecialization (j : D.LiftIndex) (Y : Matrix D.FlatIndex D.FlatIndex D.E)
    (φ : ℂ →+* ℂ) (z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ) : Prop where
  /-- `φ` of every conjugate of an entry of `Y` has norm at most `M ^ 4`. -/
  norm_entry_le (τ : D.Φ) (a b : D.FlatIndex) : ‖φ (Φ τ (Y a b))‖ ≤ D.M ^ 4
  /-- `φ` of every value of `z` has norm at most `M ^ 4`. -/
  norm_value_le (x : D.Φ × FirstFactorIndex j × AddedIndex j) : ‖φ (z x)‖ ≤ D.M ^ 4

/-- Let `l` be a column of μ⁺ and `h` its height. The factor `stackedDet` for `l` is the determinant
of the constant rows `constantRows j i Y τ l` stacked over rows of variables, with `posEquiv j`
matching rows and columns; `inFirstCols` reads it as a polynomial in the first r₊ columns X with
coefficients in the others, z. Specialised by `z` and `φ`, it is the polynomial of a vector whose
weight is one column of height `h` at `τ`, and the squared norm of this vector is at most
`(M ^ 9) ^ (12 m + 1)` if the values of `φ` at the conjugates of the entries of `Y` and at the
values of `z` are at most `M ^ 4`. -/
lemma hasWeightNormSqLeIf_stackedDet (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) (φ : ℂ →+* ℂ)
    (z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ) (τ : D.Φ) (l : DetIndex j τ) {h : ℕ}
    (h_height : Sum.elim
      (fun x : Σ a : Fin (D.posRank j), Fin ((untwistedDescentPair j).colsPlus τ a) ↦ (x.fst : ℕ))
      (fun _ : Fin D.reducedHalfGap ↦ D.posRank j) l = h) :
    HasWeightNormSqLeIf (n := FirstFactorIndex j) (IsSmallSpecialization j Y φ z)
      (Pi.single τ (Pi.single h 1))
      (.map (φ.comp (eval z)) (inFirstCols (stackedDet τ (constantRows j i Y τ l) (posEquiv j))))
      (↑(D.M ^ 9) ^ (12 * D.m + 1)) := by
  classical
  -- Clear the columns of `X` after the first `h` by their unit rows, and apply
  -- `exists_toPoly_eq_det_and_weylNormSq_le` to the cleared matrix.
  have h_le : h ≤ D.posRank j := by cases l <;> grind [descentPair]
  have h_rest : D.posRank j - h ≤ j := by
    cases l <;> grind [Fin, Sigma, descentPair, targetParameter_eq]
  have h_lt : h < card (FirstFactorIndex j) := by
    grind [card_sum, Fintype.card_fin, card_rowIndex, targetParameter_eq]
  -- `colSplit` splits off the first `h` columns; `Z` is the rest after clearing.
  let firstCols : Fin (D.posRank j) ≃ Fin h ⊕ Fin (D.posRank j - h) :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h_le))).symm
  let colSplit : Fin (D.posRank j) ⊕ AddedIndex j ≃ Fin h ⊕ Fin (D.posRank j - h) ⊕ AddedIndex j :=
    (firstCols.sumCongr (.refl _)).trans (.sumAssoc ..)
  let Z : Matrix (Fin (2 * D.m) ⊕ FirstFactorIndex j) (Fin (D.posRank j - h) ⊕ AddedIndex j) ℂ :=
    of fun a b ↦
      φ ((constantRows j i Y τ l).fromRows (fromCols 0 (of fun u c ↦ z (τ, u, c))) a
        (colSplit.symm (.inr b)))
  have h_clear (x : (Σ _ : D.Φ, FirstFactorIndex j) × ℕ → ℂ) :
      eval x (MvPolynomial.map (φ.comp (eval z))
        (inFirstCols (stackedDet τ (constantRows j i Y τ l) (posEquiv j)))) =
      (((fromRows 0 (of fun u (c : Fin h) ↦ x (⟨τ, u⟩, c))).fromCols Z).submatrix id
        ((posEquiv j).trans colSplit)).det := by
    simp [stackedDet, AlgHom.map_det, RingHom.map_det, ↓ constantRows, ↓ inclMatrix]
    -- The two matrices differ by the unipotent factor (1 0; T 1), where T holds the cleared
    -- variables: it adds multiples of the upper rows.
    let T : Matrix (FirstFactorIndex j) (Fin (2 * D.m)) ℂ :=
      of fun u a ↦ if h + a < D.posRank j then x (⟨τ, u⟩, h + a) else 0
    refine det_eq_of_eq_det_one_mul (fromBlocks 1 0 T 1) (by simp)
      (ext fun a ↦ ((posEquiv j).trans colSplit).forall_congr_left.mpr ?_)
    -- Compare entries, by the kind of the factor and of the row.
    cases l <;> cases a
    all_goals
      simp [T, Z, Matrix.one_apply, ↓ Matrix.mul_apply, ↓ constantRows, ↓ inclMatrix,
        fromCols_map] at h_height ⊢
      simp +contextual [colSplit, firstCols, inFirstCols, h_height, Fin.cast]
    · -- an upper row vanishes in the first `h` columns
      lia
    · -- in a cleared column the sum over the upper rows has a single nonzero term
      intro b
      have hb_lt : (b : ℕ) < 2 * D.m := by grind
      have hb_pos : h + b < D.posRank j := by lia
      rw [Fintype.sum_eq_single ⟨b, hb_lt⟩]
      · simp [hb_pos]
      · intro a ha
        simp [Fin.val_ne_of_ne ha]
    · -- if `h = posRank j` there is no cleared column
      lia
  obtain ⟨ξ, h_eval, h_norm⟩ := exists_toPoly_eq_det_and_weylNormSq_le τ h_lt
    ((posEquiv j).trans colSplit) Z
  refine ⟨ξ, funext fun x ↦ by rw [h_eval, h_clear], ?_⟩
  rintro ⟨hY_small, hz_small⟩
  have hZ : ∀ a b, ‖Z a b‖ ≤ D.M ^ 4 := by
    -- Each entry is `0`, `1`, an entry of `Y` or a value of `z`.
    cases l <;> simp [Z, colSplit, firstCols, apply_ite, hY_small, hz_small, NeZero.one_le,
      one_le_pow₀, ↓ constantRows, ↓ inclMatrix, Matrix.one_apply, ↓ ite_apply]
  exact h_norm.trans (prod_sum_norm_sq_le_M_pow j h_rest hZ)

/-- At the `j`-th lift, take the product of the determinants of the constant rows
`constantRows j i Y` stacked over variables with rows `FirstFactorIndex j`, as a polynomial in the
first `D.posRank j` columns. Specialise the columns on `AddedIndex j` by `z` and apply `φ`. The
result is the polynomial of a vector of weight μ⁺, the diagram with
`(untwistedDescentPair j).colsPlus τ h` columns of height `h` at `τ`, whose squared norm is at most
`(M ^ 9) ^ ((12 m + 1) N)` if the specialised entries of `Y` and `z` are at most `M ^ 4`. Here `i`
chooses the rows of `Y`, `M = D.M`, and `N` is the total number of determinants over all places. -/
lemma hasWeightNormSqLeIf_stackedDetProd (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) (φ : ℂ →+* ℂ)
    (z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ) :
    HasWeightNormSqLeIf (n := FirstFactorIndex j) (IsSmallSpecialization j Y φ z)
      (untwistedDescentPair j).colsPlus
      (.map (φ.comp (eval z)) (inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y))))
      (↑(D.M ^ 9) ^ ((12 * D.m + 1) * ∑ τ : D.Φ, card (DetIndex j τ))) := by
  -- `stackedDetProd` is a product of determinants; `HasWeightNormSqLeIf.prod` adds their weights
  -- and multiplies the bounds.
  let height (τ : D.Φ) : DetIndex j τ → ℕ := Sum.elim (fun x ↦ (x.fst : ℕ)) fun _ ↦ D.posRank j
  have h_factors : HasWeightNormSqLeIf (n := FirstFactorIndex j) (IsSmallSpecialization j Y φ z)
      (∑ τ, ∑ l, Pi.single τ (Pi.single (height τ l) 1))
      (∏ τ, ∏ l,
        .map (φ.comp (eval z)) (inFirstCols (stackedDet τ (constantRows j i Y τ l) (posEquiv j))))
      (∏ τ : D.Φ, ∏ _l : DetIndex j τ, ↑(D.M ^ 9) ^ (12 * D.m + 1)) :=
    .prod fun τ _ ↦ .prod fun l _ ↦ hasWeightNormSqLeIf_stackedDet j i Y φ z τ l rfl
  -- The columns of all the factors together make up the diagram
  -- `(untwistedDescentPair j).colsPlus`.
  have h_weight : (∑ τ : D.Φ, ∑ l : DetIndex j τ, Pi.single τ (Pi.single (height τ l) 1)) =
      (untwistedDescentPair j).colsPlus := by
    -- Below `posRank j` a height occurs once for each such column; at `posRank j` it occurs
    -- `reducedHalfGap` times, which is the column count of the descent pair there.
    simp [height, funext_iff, Fintype.sum_sigma, sum_fin_eq_sum_range, ← mem_range,
      sum_add_distrib, Pi.single_apply]
    grind [descentPair, reducedHalfGap, targetParameter_eq]
  rw [h_weight] at h_factors
  simpa [stackedDetProd, map_prod, mul_sum, ← prod_pow_eq_pow_sum, pow_mul] using h_factors

/-- Take the product of the determinants of the constant rows `constantRows j i Y`, some of them
rows of the matrix `Y` chosen by `i`, stacked over rows of variables. Its coordinates in the first
`D.posRank j` columns of variables form the vector `stackedDetProdCoords j i Y` of polynomials in
the other columns. Give these other variables the values `z` and apply the ring map `φ`. If the
product becomes the polynomial (`toPoly`) of a vector `ξ`, then the vector of coordinates becomes
`ξ`. -/
lemma comp_eval_stackedDetProdCoords_eq_of_toPoly_eq (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) {φ : ℂ →+* ℂ}
    {z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ}
    {ξ : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ}
    (hξ : toPoly (fun _ : D.Φ ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus ξ =
      .map (φ.comp (eval z)) (inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y)))) :
    φ ∘ eval z ∘ stackedDetProdCoords j i Y = ξ := by
  -- Coordinates commute with `φ` and with evaluation at `z`, and those of the polynomial of `ξ`
  -- are `ξ`.
  simp [funext_iff, firstColsCoord, map_fockPairing, MvPolynomial.map_map, ← hξ]

/-- Specialise the coordinates `stackedDetProdCoords j i Y` by values `z` for the remaining
variables and a ring map `φ`. The polynomial of the result is the specialised product of
determinants. -/
lemma toPoly_comp_eval_stackedDetProdCoords (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) (φ : ℂ →+* ℂ)
    (z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ) :
    toPoly (fun _ : D.Φ ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus
        (φ ∘ eval z ∘ stackedDetProdCoords j i Y) =
      .map (φ.comp (eval z)) (inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y))) := by
  obtain ⟨ξ, hξ, -⟩ := hasWeightNormSqLeIf_stackedDetProd j i Y φ z
  rw [comp_eval_stackedDetProdCoords_eq_of_toPoly_eq j i Y hξ, hξ]

/-- Specialise the coordinates `stackedDetProdCoords j i Y` by values `z` for the remaining
variables and a ring map `φ`. Suppose `φ` of every image `Φ τ (Y a b)` of an entry of `Y` and of
every value `z x` has norm at most `M ^ 4`. Then the squared norm `weylNormSq` of the result is at
most `(M ^ 9) ^ ((12 m + 1) · ∑ τ, card (DetIndex j τ))`. -/
lemma weylNormSq_comp_eval_stackedDetProdCoords_le (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) {φ : ℂ →+* ℂ}
    {z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ}
    (hY_small : ∀ (τ : D.Φ) (a b : D.FlatIndex), ‖φ (Φ τ (Y a b))‖ ≤ D.M ^ 4)
    (hz_small : ∀ x : D.Φ × FirstFactorIndex j × AddedIndex j, ‖φ (z x)‖ ≤ D.M ^ 4) :
    weylNormSq (φ ∘ eval z ∘ stackedDetProdCoords j i Y) ≤
      ↑(D.M ^ 9) ^ ((12 * D.m + 1) * ∑ τ : D.Φ, card (DetIndex j τ)) := by
  obtain ⟨ξ, hξ, h_norm⟩ := hasWeightNormSqLeIf_stackedDetProd j i Y φ z
  rw [comp_eval_stackedDetProdCoords_eq_of_toPoly_eq j i Y hξ]
  exact h_norm ⟨hY_small, hz_small⟩

/-- Specialise the coordinates `stackedDetProdCoords j i Y` by values `z` for the remaining
variables and a ring map `φ`. Then `toPoly` of the result is the specialised product of
determinants. Assume `IsSmallSpecialization j Y φ z`: the images under `φ` of the conjugates of the
entries of `Y`, and of the values of `z`, are at most `M ^ 4` in size. Then `weylNormSq` of the
result is at most `(M ^ 9) ^ ((12 D.m + 1) N)`, where `N` is the sum over `τ` of
`card (DetIndex j τ)`, the total number of determinants. -/
lemma weylNormSq_stackedDetProdCoords_le (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) (φ : ℂ →+* ℂ)
    (z : D.Φ × FirstFactorIndex j × AddedIndex j → ℂ) :
    toPoly (fun _ : D.Φ ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus
        (φ ∘ eval z ∘ stackedDetProdCoords j i Y) =
      .map (φ.comp (eval z)) (inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y))) ∧
    (IsSmallSpecialization j Y φ z → weylNormSq (φ ∘ eval z ∘ stackedDetProdCoords j i Y) ≤
      ↑(D.M ^ 9) ^ ((12 * D.m + 1) * ∑ τ : D.Φ, card (DetIndex j τ))) :=
  ⟨toPoly_comp_eval_stackedDetProdCoords j i Y φ z, fun h_small ↦
    weylNormSq_comp_eval_stackedDetProdCoords_le j i Y h_small.norm_entry_le h_small.norm_value_le⟩

/-- Take the product of the determinants of the constant rows `constantRows j i Y`, some of them
rows of the matrix `Y` chosen by `i`, stacked over rows of variables (`stackedDetProd`). Read it as
a polynomial in the first `D.posRank j` columns of variables, with coefficients polynomials in the
other columns (`inFirstCols`). It is the polynomial (`toPoly`) of its vector of coordinates
`stackedDetProdCoords j i Y`, of weight `(untwistedDescentPair j).colsPlus`. -/
lemma toPoly_stackedDetProdCoords (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) :
    toPoly (fun _ : D.Φ ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus
      (stackedDetProdCoords j i Y) =
      inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y)) := by
  -- Compare coefficients at every point `z`, using `toPoly_comp_eval_stackedDetProdCoords` for the
  -- identity of `ℂ`.
  refine MvPolynomial.ext _ _ fun d ↦ MvPolynomial.funext fun z ↦ ?_
  have h_spec : toPoly (fun _ : D.Φ ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus
      (eval z ∘ stackedDetProdCoords j i Y) =
      MvPolynomial.map (eval z) (inFirstCols
        (stackedDetProd (posEquiv j) (constantRows j i Y))) := by
    simpa using toPoly_comp_eval_stackedDetProdCoords j i Y (RingHom.id ℂ) z
  rw [← coeff_map, ← coeff_map, map_toPoly, h_spec]

/-- Replacing the variables `x` by `c • x` multiplies each coordinate `stackedDetProdCoords j i Y l`
at the `j`-th lift by `c ^ d` for the degree `d = ∑ τ, ∑ h, (N - h) κ(τ, h)`, where `N` is the
number of rows of variables, indexed by `FirstFactorIndex j`, and `κ` the weight
`(untwistedDescentPair j).colsPlus`. -/
lemma aeval_smul_X_stackedDetProdCoords (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E)
    (l : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus) {c : ℂ} (hc : c ≠ 0) :
    aeval (fun x : D.Φ × FirstFactorIndex j × AddedIndex j ↦ c • MvPolynomial.X x)
        (stackedDetProdCoords j i Y l) =
      c ^ (∑ τ : D.Φ, ∑ h ∈ range (card (FirstFactorIndex j)),
          (card (FirstFactorIndex j) - h) * (untwistedDescentPair j).colsPlus τ h) •
        stackedDetProdCoords j i Y l := by
  -- The product of determinants is multiplied by `c ^ (N ∑ κ(h))` and the Schur matrix of `c • 1`
  -- is the scalar `c ^ ∑ h κ(h)`; the quotient of the two is `c ^ d`.
  let κ : D.Φ → ℕ → ℕ := (untwistedDescentPair j).colsPlus
  let N : ℕ := card (FirstFactorIndex j)
  have h_schur : schur (n := fun _ ↦ FirstFactorIndex j) (n' := fun _ ↦ FirstFactorIndex j) κ
      (c • 1 : D.Φ → Matrix (FirstFactorIndex j) (FirstFactorIndex j) ℂ) =
      c ^ (∑ τ, ∑ h ∈ range N, h * κ τ h) • 1 := by
    simp [Pi.smul_def, schur_smul, prod_pow_eq_pow_sum, rankAt, N]
  have h_subst : c ^ (∑ τ, ∑ h ∈ range N, h * κ τ h) •
      aeval (fun x ↦ c • MvPolynomial.X x) (stackedDetProdCoords j i Y l) =
      c ^ (∑ τ, ∑ h ∈ range N, N * κ τ h) • stackedDetProdCoords j i Y l := by
    simpa [h_schur, ↓ card_detIndex_eq_sum, -card_sum, prod_pow_eq_pow_sum, mul_sum, ← pow_mul,
      Matrix.one_apply, N, κ] using
      twoSidedSubst_firstColsCoord (c • 1) 1
        (twoSidedSubst_stackedDetProd (posEquiv j) (constantRows j i Y) ..) κ l
  have h_exp : ∑ τ, ∑ h ∈ range N, N * κ τ h =
      (∑ τ, ∑ h ∈ range N, h * κ τ h) + ∑ τ, ∑ h ∈ range N, (N - h) * κ τ h := by
    simp_rw [← sum_add_distrib, ← add_mul]
    exact sum_congr rfl fun τ _ ↦ sum_congr rfl fun h hh ↦ by grind
  rw [h_exp, pow_add, mul_smul] at h_subst
  exact smul_right_injective _ (pow_ne_zero _ hc) h_subst

/-- Take the product of the determinants of the constant rows `constantRows j i Y` stacked over
variables, with `posEquiv j` matching rows and columns. Read as a polynomial in the first
`D.posRank j` columns over the polynomials in the others (`inFirstCols`), it has coefficients in
every subring `A` of `ℂ` that contains all the conjugates `Φ τ (Y a b)`. -/
lemma inFirstCols_stackedDetProd_mem_range (j : D.LiftIndex) (i : D.RowChoice)
    (Y : Matrix D.FlatIndex D.FlatIndex D.E) {A : Subring ℂ}
    (hA : ∀ (τ : D.Φ) (a b : D.FlatIndex), Φ τ (Y a b) ∈ A) :
    inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y)) ∈
      (MvPolynomial.map (MvPolynomial.map A.subtype)).range := by
  suffices stackedDetProd (posEquiv j) (constantRows j i Y) ∈
      (MvPolynomial.map (MvPolynomial.map A.subtype)).range.comap inFirstCols.toRingHom from this
  refine prod_mem fun τ _ ↦ prod_mem fun k _ ↦ IsIntMatrix.det_mem fun a b ↦ ?_
  rcases a with a | a
  · -- a row of constants
    have h_entry : ∀ u : Fin (D.posRank j) ⊕ AddedIndex j, constantRows j i Y τ k a u ∈ A := by
      cases k <;> simp [apply_ite, hA, ↓ constantRows, ↓ inclMatrix, Matrix.one_apply]
    exact ⟨C (C ⟨_, h_entry (posEquiv j b)⟩), by simp [inFirstCols]⟩
  · -- a row of variables
    simp only [AlgHom.toRingHom_eq_coe, Subring.mem_comap, Matrix.submatrix_apply]
    rcases posEquiv j b with b | b
    · exact ⟨MvPolynomial.X (⟨τ, a⟩, b.val), by simp [inFirstCols]⟩
    · exact ⟨C (MvPolynomial.X (τ, a, b)), by simp [inFirstCols]⟩

/-- The polynomial `Q` in the variables of the columns of W^add is homogeneous of degree `d`, and
its coefficients lie in the ring generated by the conjugates of the entries of `Y`. -/
structure IsHomogeneousOverEntries (j : D.LiftIndex) (Y : Matrix D.FlatIndex D.FlatIndex D.E)
    (d : ℕ) (Q : MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) ℂ) : Prop where
  /-- `Q` is multiplied by `c ^ d` when the variables are multiplied by `c ≠ 0`. -/
  aeval_smul_X (c : ℂ) (hc : c ≠ 0) :
    aeval (fun x : D.Φ × FirstFactorIndex j × AddedIndex j ↦ c • MvPolynomial.X x) Q = c ^ d • Q
  /-- `Q` has its coefficients in every subring of `ℂ` that contains all the `Φ τ (Y a b)`. -/
  mem_range (A : Subring ℂ) (hA : ∀ (τ : D.Φ) (a b : D.FlatIndex), Φ τ (Y a b) ∈ A) :
    Q ∈ (MvPolynomial.map A.subtype).range

/-- There are a degree `d`, at most `10 m + 1` times the number of determinants over the infinite
places `D.Φ` of the CM field `D.E`, and an integer `0 < H ≤ (d ^ d) ^ 3`, both independent of `i`
and `Y`, such that every `H • stackedDetProdCoords j i Y l` is homogeneous of degree `d` and has its
coefficients in every subring of `ℂ` that contains all the conjugates `Φ τ (Y a b)`. -/
lemma exists_isHomogeneousOverEntries_smul_stackedDetProdCoords (j : D.LiftIndex) :
    ∃ d : ℕ, d ≤ (10 * D.m + 1) * ∑ τ : D.Φ, Fintype.card (DetIndex j τ) ∧
      ∃ H : ℤ, 0 < H ∧ H ≤ (d ^ d) ^ 3 ∧
        ∀ (i : D.RowChoice) (Y : Matrix D.FlatIndex D.FlatIndex D.E)
          (l : WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus),
          IsHomogeneousOverEntries j Y d (H • stackedDetProdCoords j i Y l) := by
  -- Let `N` be the number of rows of variables and `κ` the weight. The degree is
  -- `d = ∑ (N - h) κ(h)`, and `H` is the hook number of the complementary diagram `h ↦ κ(N - h)`,
  -- which has at most `d` boxes.
  let N : ℕ := card (FirstFactorIndex j)
  let κ : D.Φ → ℕ → ℕ := (untwistedDescentPair j).colsPlus
  let d : ℕ := ∑ τ, ∑ h ∈ range N, (N - h) * κ τ h
  let H : ℤ := hookNumber (fun τ h ↦ κ τ (N - h)) fun _ ↦ N
  have h_factor (τ : D.Φ) (h : ℕ) : (N - h) * κ τ h ≤ (10 * D.m + 1) * κ τ h := by
    -- `N - h ≤ 10 m + 1` whenever `κ(h) ≠ 0`.
    simp only [card_sum, ↓card_rowIndex, Fintype.card_fin, N, κ]
    grind [Nat.mul_lt_mul_right, descentPair, targetParameter]
  have hd_le : d ≤ (10 * D.m + 1) * ∑ τ : D.Φ, card (DetIndex j τ) := by
    simp only [↓card_detIndex_eq_sum, mul_sum]
    exact sum_le_sum fun τ _ ↦ sum_le_sum fun h _ ↦ h_factor τ h
  have hH_le : H ≤ (d ^ d) ^ 3 := by
    -- Count the boxes at each place, reversing the order of summation.
    refine hookNumber_le (sum_mono fun τ ↦ ?_)
    calc
      _ ≤ ∑ h ∈ range (N + 1), h * κ τ (N - h) := by
        grw [range_mono le_self_add]
      _ = ∑ h ∈ range (N + 1), (N - h) * κ τ (N - (N - h)) := by
        rw [← sum_flip]
      _ ≤ ∑ h ∈ range N, (N - h) * κ τ h := by
        grind only [sum_range_succ]
  refine ⟨d, hd_le, H, hookNumber_pos, hH_le, fun i Y l ↦ ⟨fun c hc ↦ ?_, fun A hA ↦ ?_⟩⟩
  · -- Homogeneity.
    rw [map_zsmul, aeval_smul_X_stackedDetProdCoords j i Y l hc, smul_comm]
  · -- Integrality: the product of determinants has coefficients in `A`, hence so have its
    -- coordinates `c` in the basis of products of minors.
    obtain ⟨F, hF : map (map A.subtype) F =
        inFirstCols (stackedDetProd (posEquiv j) (constantRows j i Y))⟩ :=
      inFirstCols_stackedDetProd_mem_range j i Y hA
    have h_coord (k : WeylIndex (FirstFactorIndex j) κ) :
        (weylGramOver *ᵥ stackedDetProdCoords j i Y) k ∈ (map A.subtype).range := by
      refine coord_mem_of_coeff_mem (map A.subtype).range.toAddSubgroup 0
        (f := map (map A.subtype) F) ?_ (by simp [coeff_map]) k
      rw [hF, ← toPoly_stackedDetProdCoords j i Y, ← nablaCombination_weylGramOver_mulVec]
      simp [detPow, Fintype.linearCombination_apply, κ]
    choose c hc using h_coord
    -- Over the polynomials with coefficients in `A`, the combination with coordinates `c`, times
    -- `H`, is the polynomial of a vector `ζ`.
    obtain ⟨ζ, hζ⟩ : ∃ ζ : WeylIndex (FirstFactorIndex j) κ →
        MvPolynomial (D.Φ × FirstFactorIndex j × AddedIndex j) A,
        toPoly (fun _ ↦ FirstFactorIndex j) κ ζ = H • nablaCombination κ c :=
      exists_toPoly_eq_hookNumber_dual_smul (fun _ _ _ ↦ rfl) (range_nablaCombination.le ⟨c, rfl⟩)
    have h_map : map (map A.subtype) (nablaCombination κ c) =
        toPoly (fun _ ↦ FirstFactorIndex j) κ (stackedDetProdCoords j i Y) := by
      rw [← nablaCombination_weylGramOver_mulVec, ← funext hc]
      simp [Fintype.linearCombination_apply, ← C_mul']
    -- A vector is determined by its polynomial, so `ζ` maps to `H • stackedDetProdCoords`.
    have h_eq : map A.subtype ∘ ζ = H • stackedDetProdCoords j i Y :=
      toPoly_injective (by rw [← map_toPoly, hζ, map_zsmul, h_map, map_zsmul])
    exact ⟨ζ l, congrFun h_eq l⟩

end LineCoordinates

end New.Data

end

end GrhPort5

-- Lib.General.Algebra.SeriesCongruences
section GrhPort6

/-!
# Power series with prime power exponents, congruences and convergent sums

This file studies power series of the form `∑_{i ∈ I} z ^ p ^ i` and congruences between power
series modulo a constant `π`, with the facts on continuity and convergent sums that are needed to
work with such congruences.

## Main definitions and results

* `New.primePowerSeries`: the series `∑_{i ∈ I} z ^ p ^ i`.
* `New.primePowerSeries_even_pow`: in characteristic `p` the `p`-th power of `∑_{i even} z ^ p ^ i`
  is `∑_{i odd} z ^ p ^ i`.
* `New.exists_eq_pow_add_pow_of_coeff_mul_ne_zero`: a product of two series `∑_{i ∈ I} z ^ p ^ i`
  has only terms of the degrees `p ^ i + p ^ j`.
* `New.dvd_sum_pow_sub_sum`: for a prime `p` the `p ^ j`-th powers are additive modulo a divisor of
  `p`.
* `New.continuous_subst_of_constantCoeff_eq_zero`, `New.continuous_pderiv`: substitution of finitely
  many series without constant term and differentiation are continuous.
* `New.C_dvd_of_hasSum`: over the valuation ring of `ℂ_[p]` a convergent sum of power series
  divisible by `π` is divisible by `π`.

Power series carry the topology of coefficientwise convergence.

## Relation to the literature

Known result: elementary facts on power series in characteristic `p`.

Known result: elementary facts on formal power series with the topology of coefficientwise
convergence. Source: Bourbaki, Algebra II, Chapter IV.
-/

/-! ## Series with prime power exponents -/

section PrimePowerSeries

open PowerSeries Finset

namespace New
variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] {I J : Set ℕ}

variable (R p I) in
open Classical in
/-- The series `∑_{i ∈ I} z ^ p ^ i` over `R`: its coefficient of degree `n` is `1` if `n = p ^ i`
for some `i ∈ I`, and `0` otherwise. -/
noncomputable def primePowerSeries : R⟦X⟧ :=
  mk fun n : ℕ ↦ if ∃ i ∈ I, n = p ^ i then 1 else 0

omit [Fact p.Prime] in
lemma map_primePowerSeries {S : Type*} [CommRing S] (f : R →+* S) :
    (primePowerSeries R p I).map f = primePowerSeries S p I := by
  ext n
  simp only [primePowerSeries, coeff_map, coeff_mk, apply_ite f, map_one, map_zero]

/-- In characteristic `p` the `p`-th power of `∑_{i even} z ^ p ^ i` is `∑_{i odd} z ^ p ^ i`. Here
`primePowerSeries R p I` is the series `∑_{i ∈ I} z ^ p ^ i`. -/
lemma primePowerSeries_even_pow [CharP R p] :
    primePowerSeries R p {i : ℕ | Even i} ^ p = primePowerSeries R p {i : ℕ | Odd i} := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_frob : (expand p hp (primePowerSeries R p {i : ℕ | Even i})).map (frobenius R p) =
      primePowerSeries R p {i : ℕ | Even i} ^ p := MvPowerSeries.map_frobenius_expand p hp
  have h_exp (n : ℕ) :
      (p ∣ n ∧ ∃ i : ℕ, Even i ∧ n / p = p ^ i) ↔ ∃ i : ℕ, Odd i ∧ n = p ^ i := by
    constructor
    · rintro ⟨⟨k, rfl⟩, i, hi, hk⟩
      exact ⟨i + 1, hi.add_one, by rw [pow_succ', ← hk, Nat.mul_div_cancel_left k hp.bot_lt]⟩
    · rintro ⟨i, ⟨k, rfl⟩, rfl⟩
      exact ⟨dvd_pow_self p (by omega), 2 * k, even_two_mul k, by simp [pow_succ, hp]⟩
  ext n
  rw [← h_frob, coeff_map, coeff_expand]
  simp only [primePowerSeries, coeff_mk, Set.mem_ofPred_eq, ← h_exp, ← ite_and,
    apply_ite (frobenius R p), map_one, map_zero]

omit [Fact p.Prime] in
/-- The product of `primePowerSeries R p I = ∑_{i ∈ I} z ^ p ^ i` and
`primePowerSeries R p J = ∑_{j ∈ J} z ^ p ^ j` has only terms of the degrees `p ^ i + p ^ j` with
`i ∈ I` and `j ∈ J`. -/
lemma exists_eq_pow_add_pow_of_coeff_mul_ne_zero {n : ℕ}
    (h_coeff : coeff n (primePowerSeries R p I * primePowerSeries R p J) ≠ 0) :
    ∃ i ∈ I, ∃ j ∈ J, n = p ^ i + p ^ j := by
  have h_support {K : Set ℕ} {a : ℕ} (ha : coeff a (primePowerSeries R p K) ≠ 0) :
      ∃ i ∈ K, a = p ^ i := by_contra fun h_not ↦ ha (by simp [primePowerSeries, h_not])
  rw [coeff_mul] at h_coeff
  obtain ⟨⟨a, b⟩, hab, h_ne⟩ := exists_ne_zero_of_sum_ne_zero h_coeff
  obtain ⟨i, hi, rfl⟩ := h_support (left_ne_zero_of_mul h_ne)
  obtain ⟨j, hj, rfl⟩ := h_support (right_ne_zero_of_mul h_ne)
  exact ⟨i, hi, j, hj, (mem_antidiagonal.1 hab).symm⟩

/-- The number `p ^ i + p ^ i'` has the form `(p ^ e + 1) p ^ j` where `e` has the parity of
`i + i'`. -/
lemma exists_pow_add_pow_eq (p i i' : ℕ) :
    ∃ e j : ℕ, (Odd e ↔ Odd (i + i')) ∧ p ^ i + p ^ i' = (p ^ e + 1) * p ^ j := by
  wlog h : i' ≤ i generalizing i i' with h_symm
  · simpa only [add_comm] using h_symm i' i (le_of_not_ge h)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨e, i', by grind, by ring⟩

/-- For an odd prime `p` the numbers `e` and `j` are determined by `(p ^ e + 1) p ^ j`. -/
lemma injective_pow_add_one_mul_pow (hp : p ≠ 2) :
    Function.Injective fun x : ℕ × ℕ ↦ (p ^ x.1 + 1) * p ^ x.2 := by
  have h_prime : p.Prime := Fact.out
  have h_not_dvd (e : ℕ) : ¬p ∣ p ^ e + 1 := by
    rcases e.eq_zero_or_pos with rfl | he
    · simpa [Nat.prime_dvd_prime_iff_eq h_prime Nat.prime_two] using hp
    · simpa [Nat.dvd_add_right (dvd_pow_self p he.ne')] using h_prime.ne_one
  have h_val (e j : ℕ) : multiplicity p ((p ^ e + 1) * p ^ j) = j := by
    rw [Nat.multiplicity_mul (by positivity) (pow_ne_zero _ h_prime.ne_zero),
      multiplicity_eq_zero_of_not_dvd (h_not_dvd e), Nat.multiplicity_prime_pow, zero_add]
  rintro ⟨e, j⟩ ⟨e', j'⟩ (h : (p ^ e + 1) * p ^ j = (p ^ e' + 1) * p ^ j')
  obtain rfl : j = j' := by rw [← h_val e j, h, h_val]
  have h_pow : p ^ e = p ^ e' := by simpa [h_prime.ne_zero] using h
  rw [Nat.pow_right_injective h_prime.two_le h_pow]

/-- For an odd prime `p` one has `p ^ i + p ^ i' = (p ^ e + 1) p ^ j` exactly if `j` is the smaller
and `e + j` the larger of the numbers `i` and `i'`. -/
lemma pow_add_pow_eq_iff (hp : p ≠ 2) {i i' e j : ℕ} :
    p ^ i + p ^ i' = (p ^ e + 1) * p ^ j ↔ (i, i') = (e + j, j) ∨ (i, i') = (j, e + j) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> ring⟩
  wlog h_le : i' ≤ i generalizing i i' with h_symm
  · simpa [and_comm, or_comm] using h_symm ((add_comm _ _).trans h) (le_of_not_ge h_le)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + i' := Nat.exists_eq_add_of_le' h_le
  have h_mul : (p ^ k + 1) * p ^ i' = (p ^ e + 1) * p ^ j := by grind
  obtain ⟨⟩ : (k, i') = (e, j) := injective_pow_add_one_mul_pow hp h_mul
  exact .inl rfl

open scoped Classical in
/-- For an odd prime `p` the coefficient of degree `(p ^ e + 1) p ^ j` in the product of
`primePowerSeries R p I = ∑_{i ∈ I} z ^ p ^ i` and `primePowerSeries R p J = ∑_{i' ∈ J} z ^ p ^ i'`
counts the pairs `(i, i') ∈ I × J` among `(e + j, j)` and `(j, e + j)`. -/
lemma coeff_primePowerSeries_mul (hp : p ≠ 2) (e j : ℕ) :
    coeff ((p ^ e + 1) * p ^ j) (primePowerSeries R p I * primePowerSeries R p J) =
      ∑ x ∈ ({(e + j, j), (j, e + j)} : Finset (ℕ × ℕ)), if x.1 ∈ I ∧ x.2 ∈ J then 1 else 0 := by
  have h_inj : Function.Injective fun i : ℕ ↦ p ^ i :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le
  have h_mem {i i' : ℕ} : (p ^ i, p ^ i') ∈ antidiagonal ((p ^ e + 1) * p ^ j) ↔
      (i, i') ∈ ({(e + j, j), (j, e + j)} : Finset (ℕ × ℕ)) := by
    simp [pow_add_pow_eq_iff hp]
  rw [coeff_mul]
  refine (sum_of_injOn (fun x : ℕ × ℕ ↦ (p ^ x.1, p ^ x.2)) (h_inj.prodMap h_inj).injOn
    (fun x hx ↦ h_mem.2 hx) ?_ fun x _ ↦ ?_).symm
  · rintro ⟨a, b⟩ hab h_not
    simp only [primePowerSeries, coeff_mk, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
    rintro ⟨i', -, rfl⟩ ⟨i, -, rfl⟩
    exact absurd ⟨(i, i'), h_mem.1 hab, rfl⟩ h_not
  · simp only [primePowerSeries, coeff_mk, h_inj.eq_iff, exists_eq_right', ite_zero_mul_ite_zero,
      mul_one]

/-- For an odd prime `p` and odd `e` the product of `∑_{i odd} z ^ p ^ i` and `∑_{i even} z ^ p ^ i`
has coefficient `1` in degree `(p ^ e + 1) p ^ j`. -/
lemma coeff_primePowerSeries_odd_mul_even (hp : p ≠ 2) {e : ℕ} (he : Odd e) (j : ℕ) :
    coeff ((p ^ e + 1) * p ^ j)
      (primePowerSeries R p {i : ℕ | Odd i} * primePowerSeries R p {i : ℕ | Even i}) = 1 := by
  have h_ne : (e + j, j) ≠ (j, e + j) := by simpa using he.pos.ne'
  rw [coeff_primePowerSeries_mul hp, sum_pair h_ne]
  rcases j.even_or_odd with hj | hj
  · simp [hj, he.add_even hj, Nat.not_odd_iff_even.2 hj]
  · simp [hj, he.add_odd hj, Nat.not_even_iff_odd.2 hj]

/-- For an odd prime `p` the square of `primePowerSeries R p Set.univ = ∑_i z ^ p ^ i` has in degree
`(p ^ e + 1) p ^ j` the coefficient `1` if `e = 0`, and `2` otherwise. -/
lemma coeff_primePowerSeries_univ_sq (hp : p ≠ 2) (e j : ℕ) :
    coeff ((p ^ e + 1) * p ^ j) (primePowerSeries R p Set.univ ^ 2) = if e = 0 then 1 else 2 := by
  rw [sq, coeff_primePowerSeries_mul hp]
  split_ifs with he <;> simp [he]

section Sums
open WithPiTopology
variable [TopologicalSpace R]

/-- Let `p` be an odd prime. A series `f` that has terms only in the degrees `(p ^ e + 1) p ^ j`
with `e ∈ S`, with coefficients `l e j`, is the sum of the `l e j • (z ^ p ^ e z) ^ p ^ j` in the
topology of coefficientwise convergence. -/
lemma hasSum_smul_X_pow_mul_X_pow (hp : p ≠ 2) {S : Set ℕ} {l : ℕ → ℕ → R} {f : R⟦X⟧}
    (h_coeff : ∀ e ∈ S, ∀ j : ℕ, coeff ((p ^ e + 1) * p ^ j) f = l e j)
    (h_support : ∀ n : ℕ, coeff n f ≠ 0 → ∃ e ∈ S, ∃ j : ℕ, n = (p ^ e + 1) * p ^ j) :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2) f := by
  let deg (x : S × ℕ) : ℕ := (p ^ (x.1 : ℕ) + 1) * p ^ x.2
  have h_inj : Function.Injective deg :=
    (injective_pow_add_one_mul_pow hp).comp (Subtype.val_injective.prodMap Function.injective_id)
  have h_zero (n : ℕ) (hn : n ∉ Set.range deg) : monomial n (coeff n f) = 0 := by
    by_contra h_ne
    obtain ⟨e, he, j, rfl⟩ := h_support n fun h ↦ h_ne (by simp [h])
    exact hn ⟨(⟨e, he⟩, j), rfl⟩
  have h_term (x : S × ℕ) : l x.1 x.2 • (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2 =
      monomial (deg x) (coeff (deg x) f) := by
    rw [h_coeff _ x.1.property, ← pow_succ, ← pow_mul, X_pow_eq, ← map_smul, smul_eq_mul, mul_one]
  simpa only [h_term, Function.comp_def] using
    (h_inj.hasSum_iff h_zero).2 (hasSum_of_monomials_self f)

/-- For an odd prime `p` and `l ∈ R` the series `l (∑_{i odd} z ^ p ^ i) (∑_{i even} z ^ p ^ i)` is
the sum of the `l (z ^ p ^ e z) ^ p ^ j` over the odd `e` and all `j`. -/
lemma hasSum_primePowerSeries_odd_mul_even (hp : p ≠ 2) (l : R) :
    HasSum (fun x : {e : ℕ | Odd e} × ℕ ↦ l • (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2)
      (l • (primePowerSeries R p {i : ℕ | Odd i} * primePowerSeries R p {i : ℕ | Even i})) := by
  refine hasSum_smul_X_pow_mul_X_pow hp (l := fun _ _ ↦ l) (fun e he j ↦ ?_) fun n hn ↦ ?_
  · simp [coeff_primePowerSeries_odd_mul_even hp he]
  · rw [coeff_smul] at hn
    obtain ⟨i, hi, i', hi', rfl⟩ :=
      exists_eq_pow_add_pow_of_coeff_mul_ne_zero (right_ne_zero_of_smul hn)
    obtain ⟨e, j, he, h_eq⟩ := exists_pow_add_pow_eq p i i'
    exact ⟨e, he.2 (Odd.add_even hi hi'), j, h_eq⟩

/-- Let `p` be an odd prime, let `half` be an inverse of `2` in `R`, let `l ∈ R` and
`P = primePowerSeries R p Set.univ = ∑_i z ^ p ^ i`. Then `l (P ^ 2 - z ^ 2 / 2)` is the sum of the
`l_{e j} (z ^ p ^ e z) ^ p ^ j` over all `e` and `j`, where `l_{0 0} = l / 2`, `l_{0 j} = l` for
`j ≥ 1`, and `l_{e j} = 2 l` for `e ≥ 1`. -/
lemma hasSum_primePowerSeries_univ_sq_sub (hp : p ≠ 2) {half : R} (h_half : 2 * half = 1) (l : R) :
    HasSum (fun x : ↥(Set.univ : Set ℕ) × ℕ ↦
        (if (x.1 : ℕ) = 0 then if x.2 = 0 then l * half else l else 2 * l) •
          (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2)
      (l • (primePowerSeries R p Set.univ ^ 2 - half • X ^ 2)) := by
  have h_two {e j : ℕ} : (p ^ e + 1) * p ^ j = 2 ↔ e = 0 ∧ j = 0 := by
    simpa using (injective_pow_add_one_mul_pow hp).eq_iff (a := (e, j)) (b := (0, 0))
  refine hasSum_smul_X_pow_mul_X_pow hp
    (l := fun e j ↦ if e = 0 then if j = 0 then l * half else l else 2 * l)
    (fun e _ j ↦ ?_) fun n hn ↦ ?_
  · simp only [coeff_smul, map_sub, coeff_primePowerSeries_univ_sq hp, coeff_X_pow, h_two,
      smul_eq_mul, ite_and]
    split_ifs <;> grind
  · obtain rfl | h_ne := eq_or_ne n 2
    · exact ⟨0, Set.mem_univ 0, 0, (h_two.2 ⟨rfl, rfl⟩).symm⟩
    rw [coeff_smul, map_sub, coeff_smul, coeff_X_pow, ite_eq_right h_ne, smul_zero, sub_zero,
      sq] at hn
    obtain ⟨i, -, i', -, rfl⟩ :=
      exists_eq_pow_add_pow_of_coeff_mul_ne_zero (right_ne_zero_of_smul hn)
    obtain ⟨e, j, -, h_eq⟩ := exists_pow_add_pow_eq p i i'
    exact ⟨e, Set.mem_univ e, j, h_eq⟩

end Sums

end New

end PrimePowerSeries

/-! ## Congruences and infinite sums of power series -/

section SeriesCongruences

open MvPowerSeries WithPiTopology

namespace New

variable {R σ τ ι : Type*} [CommRing R]

/-- If `π` divides the prime `p` in `R`, then `p ^ j`-th powers are additive modulo `π`. -/
lemma dvd_sum_pow_sub_sum {p : ℕ} [Fact p.Prime] {π : R} (hπ : π ∣ (p : R)) (t : Finset ι)
    (f : ι → R) (j : ℕ) : π ∣ (∑ i ∈ t, f i) ^ p ^ j - ∑ i ∈ t, f i ^ p ^ j := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  nontriviality R ⧸ Ideal.span {π}
  have h_char : CharP (R ⧸ Ideal.span {π}) p := by
    rwa [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (Ideal.Quotient.mk _),
      Ideal.Quotient.eq_zero_iff_dvd]
  simp only [map_pow, map_sum, sum_pow_char_pow]

lemma C_dvd_iff_forall_dvd_coeff {π : R} {F : MvPowerSeries σ R} :
    C π ∣ F ↔ ∀ d : σ →₀ ℕ, π ∣ coeff d F := by
  refine ⟨fun ⟨G, hG⟩ d ↦ ⟨coeff d G, by rw [hG, coeff_C_mul]⟩, fun h ↦ ?_⟩
  choose g hg using (h : ∀ d : σ →₀ ℕ, ∃ c : R, coeff d F = π * c)
  exact ⟨g, MvPowerSeries.ext fun d ↦ (hg d).trans (coeff_C_mul d g π).symm⟩

/-- If the series `Z x` have no constant term, then the monomial `∏_x Z x ^ d x` has order at least
the total degree of `d`. -/
lemma degree_le_order_prod_pow {Z : σ → MvPowerSeries τ R}
    (hZ : ∀ x : σ, constantCoeff (Z x) = 0) (d : σ →₀ ℕ) :
    (d.degree : ℕ∞) ≤ (d.prod fun (x : σ) (k : ℕ) ↦ Z x ^ k).order :=
  calc (d.degree : ℕ∞) = ∑ x ∈ d.support, (d x : ℕ∞) := by simp [Finsupp.degree_apply]
    _ ≤ ∑ x ∈ d.support, (Z x ^ d x).order :=
        Finset.sum_le_sum fun x _ ↦ le_order_pow_of_constantCoeff_eq_zero (d x) (hZ x)
    _ ≤ (∏ x ∈ d.support, Z x ^ d x).order := le_order_prod _ _

/-- Substitution of series `Z x` without constant term for finitely many variables `x` is continuous
in the topology of coefficientwise convergence. -/
lemma continuous_subst_of_constantCoeff_eq_zero [Finite σ] [TopologicalSpace R]
    [IsTopologicalRing R] {Z : σ → MvPowerSeries τ R} (hZ : ∀ x : σ, constantCoeff (Z x) = 0) :
    Continuous fun F : MvPowerSeries σ R ↦ F.subst Z := by
  -- Each coefficient of `F.subst Z` is a linear form in finitely many coefficients of `F`.
  have h_fin (n : ℕ) : {d : σ →₀ ℕ | d.degree ≤ n}.Finite := Finsupp.finite_of_degree_le n
  have h_coeff (m : τ →₀ ℕ) (F : MvPowerSeries σ R) : coeff m (F.subst Z) =
      ∑ d ∈ (h_fin m.degree).toFinset, coeff d F * coeff m (d.prod fun x k ↦ Z x ^ k) := by
    rw [coeff_subst (hasSubst_of_constantCoeff_zero hZ)]
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    by_contra h_not_mem
    have h_lt : m.degree < d.degree := by simpa using h_not_mem
    have h_zero : coeff m (d.prod fun x k ↦ Z x ^ k) = 0 :=
      coeff_of_lt_order ((Nat.cast_lt.2 h_lt).trans_le (degree_le_order_prod_pow hZ d))
    exact hd (by simp only [h_zero, smul_zero])
  refine continuous_pi fun m ↦ (continuous_congr (h_coeff m)).2 ?_
  exact continuous_finsetSum _ fun d _ ↦ (continuous_coeff R d).mul continuous_const

/-- Partial differentiation of power series is continuous in the topology of coefficientwise
convergence. -/
lemma continuous_pderiv [TopologicalSpace R] [IsTopologicalRing R] (y : σ) :
    Continuous (pderiv y : MvPowerSeries σ R → MvPowerSeries σ R) := by
  refine continuous_pi fun d ↦ ?_
  change Continuous fun F : MvPowerSeries σ R ↦ coeff d (pderiv y F)
  simp only [coeff_pderiv]
  exact (continuous_coeff R _).mul continuous_const

/-- A family of power series is summable, in the topology of coefficientwise convergence, if for
each `n` only finitely many of its members have order at most `n`. -/
lemma summable_of_finite_order_le [TopologicalSpace R] {f : ι → MvPowerSeries σ R}
    (hf : ∀ n : ℕ, {i : ι | (f i).order ≤ n}.Finite) : Summable f :=
  summable_iff_summable_coeff.2 fun d ↦
    summable_of_hasFiniteSupport ((hf d.degree).subset fun _ hi ↦ order_le hi)

/-- The family `l e j • G e ^ p ^ j`, indexed by `e ∈ S` and `j ∈ ℕ`, is summable if `1 < p` and
each `G e` has order at least `p ^ e + 1`. -/
lemma summable_smul_pow_pow [TopologicalSpace R] {p : ℕ} (hp : 1 < p) {G : ℕ → MvPowerSeries σ R}
    (hG : ∀ e : ℕ, ((p ^ e + 1 : ℕ) : ℕ∞) ≤ (G e).order) (S : Set ℕ) (l : ℕ → ℕ → R) :
    Summable fun x : S × ℕ ↦ l x.1 x.2 • G x.1 ^ p ^ x.2 := by
  have h_fin (n : ℕ) : {x : S × ℕ | (x.1 : ℕ) ≤ n ∧ x.2 ≤ n}.Finite :=
    ((Set.finite_Iic n).preimage Subtype.val_injective.injOn).prod (Set.finite_Iic n)
  refine summable_of_finite_order_le fun n ↦ (h_fin n).subset ?_
  rintro ⟨⟨e, he⟩, j⟩ (hx : (l e j • G e ^ p ^ j).order ≤ n)
  have h_order : ((p ^ j * (p ^ e + 1) : ℕ) : ℕ∞) ≤ n :=
    calc ((p ^ j * (p ^ e + 1) : ℕ) : ℕ∞) = p ^ j • ((p ^ e + 1 : ℕ) : ℕ∞) := by simp [mul_add]
      _ ≤ p ^ j • (G e).order := by grw [hG e]
      _ ≤ (G e ^ p ^ j).order := by grw [← le_order_pow]
      _ ≤ n := le_order_smul.trans hx
  have h_degree : p ^ j * (p ^ e + 1) ≤ n := Nat.cast_le.1 h_order
  have he_lt : e < p ^ e := Nat.lt_pow_self hp
  have hj_lt : j < p ^ j := Nat.lt_pow_self hp
  exact ⟨show e ≤ n by nlinarith, show j ≤ n by nlinarith⟩

variable {p : ℕ} [Fact p.Prime]

/-- In the valuation ring of `ℂ_[p]` the element `x` divides `y` exactly if `‖y‖ ≤ ‖x‖`. -/
lemma dvd_iff_norm_le {x y : valRingCp p} : x ∣ y ↔ ‖(y : ℂ_[p])‖ ≤ ‖(x : ℂ_[p])‖ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨z, rfl⟩
    simpa using mul_le_of_le_one_right (norm_nonneg _) z.property
  obtain rfl | hx := eq_or_ne x 0
  · simpa using h
  have h_div : ‖(y / x : ℂ_[p])‖ ≤ 1 := by simpa using div_le_one_of_le₀ h (norm_nonneg _)
  exact ⟨⟨y / x, h_div⟩, Subtype.ext (mul_div_cancel₀ _ (by simpa using hx)).symm⟩

/-- In the valuation ring of `ℂ_[p]` the sum of a convergent family of multiples of `π` is a
multiple of `π`. -/
lemma dvd_of_hasSum {π a : valRingCp p} {f : ι → valRingCp p} (h_sum : HasSum f a)
    (hf : ∀ i : ι, π ∣ f i) : π ∣ a := by
  have h_closed : IsClosed {y : valRingCp p | π ∣ y} := by
    simpa only [dvd_iff_norm_le] using isClosed_le continuous_subtype_val.norm continuous_const
  exact h_closed.mem_of_tendsto h_sum (.of_forall fun t ↦ Finset.dvd_sum fun i _ ↦ hf i)

/-- A convergent sum of power series over the valuation ring `valRingCp p` of `ℂ_[p]`, each
divisible by the constant `π`, is divisible by `π`. -/
lemma C_dvd_of_hasSum {π : valRingCp p} {F : MvPowerSeries σ (valRingCp p)}
    {f : ι → MvPowerSeries σ (valRingCp p)} (h_sum : HasSum f F) (hf : ∀ i : ι, C π ∣ f i) :
    C π ∣ F :=
  C_dvd_iff_forall_dvd_coeff.2 fun d ↦ dvd_of_hasSum (hasSum_iff_hasSum_coeff.1 h_sum d) fun i ↦
    C_dvd_iff_forall_dvd_coeff.1 (hf i) d

end New

end SeriesCongruences

/-! ## Congruences in one variable -/

section OneVariable

open PowerSeries

namespace New

lemma C_dvd_iff_dvd_coeff {R : Type*} [CommRing R] {π : R} {F : R⟦X⟧} :
    C π ∣ F ↔ ∀ n : ℕ, π ∣ coeff n F := by
  refine C_dvd_iff_forall_dvd_coeff.trans ⟨fun h n ↦ h (Finsupp.single () n), fun h m ↦ ?_⟩
  -- A multi-index `m` in one variable is the degree `m ()`.
  simpa only [coeff_def (s := m) rfl] using h (m ())

/-- If `F ≡ l G` and `G ≡ H` modulo `D`, then `F ≡ l H` modulo `D`. -/
lemma dvd_sub_smul_of_dvd_sub {R : Type*} [CommRing R] {l : R} {D F G H : R⟦X⟧}
    (hF : D ∣ F - l • G) (hG : D ∣ G - H) : D ∣ F - l • H := by
  have h_eq : F - l • H = (F - l • G) + l • (G - H) := by module
  rw [h_eq, smul_eq_C_mul (G - H)]
  exact hF.add (hG.mul_left _)

/-- In `ℂ_[p]` let `‖t‖ ≤ ‖π‖ < 1` and `‖a‖ ≤ 1`. If `(1 - t) x ≡ a` modulo `π`, then `x ≡ a` modulo
`π`, where `y ≡ y'` means `‖y - y'‖ ≤ ‖π‖`. -/
lemma norm_sub_le_of_norm_one_sub_mul_sub_le {p : ℕ} [Fact p.Prime] {π t x a : ℂ_[p]}
    (hπ : ‖π‖ < 1) (ht : ‖t‖ ≤ ‖π‖) (ha : ‖a‖ ≤ 1) (hx : ‖(1 - t) * x - a‖ ≤ ‖π‖) :
    ‖x - a‖ ≤ ‖π‖ := by
  have h_lt : ‖-t‖ < ‖(1 : ℂ_[p])‖ := by simpa using ht.trans_lt hπ
  have h_unit : ‖1 - t‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_lt.ne',
      max_eq_left h_lt.le, norm_one]
  have h_mul : ‖t * a‖ ≤ ‖π‖ := by grw [norm_mul, ha, mul_one, ht]
  calc ‖x - a‖ = ‖(1 - t) * (x - a)‖ := by rw [norm_mul, h_unit, one_mul]
    _ = ‖((1 - t) * x - a) + t * a‖ := by ring_nf
    _ ≤ ‖π‖ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx h_mul)

end New

end OneVariable

end GrhPort6

-- New.Derivatives.Divisibility.NullFrames
section GrhPort7

/-!
# The change of directions

This file gives matrices over the integers of `ℂ_p`, one for each place and height, that change
given directions. For a divisor `π` of `p`, the pairings `∑ β_a ^ p ^ e * β'_a` of new directions at
a place and at its partner become divisible by `π`, apart from the exempt pairs of heights, which
involve a marked place. The valuations of the determinants, one for each column, add up to at most
the deduction: `v(π)` times the sum of the numbers `New.deductionTerm`.

## Main definitions and results

* `New.deductionTerm`: the term of the deduction for a place, a partner and an exponent `e`.
* `New.CongruenceChoice`, `New.exists_congruenceChoice_cost_eq_and_covers`: which congruences are
  imposed for a place and a partner; a choice of cost `New.deductionTerm` covers the pairs of
  heights that are not exempt (`New.IsExemptPair`).
* `New.newDirection`, `New.exists_newDirection_dvd`: integral changes of direction at each place
  and height that make the pairings that are not exempt divisible by `π`, and whose determinants
  cost at most the deduction.

Notions from other files:
* `New.valRingCp p`: the integers of `ℂ_p`.
-/

/-!
## Changing the directions

Finitely many congruences on the rows of one matrix are met by elimination, at the price of the
product of the moduli.
-/

section NullFrames

open Finset Matrix

/-- One step of elimination over the integers `valRingCp p` of `ℂ_p`. Given the values `a k` of a
linear form on the rows of a matrix and a modulus `α`, there are row operations `u`, with
determinant dividing `α`, after which `α` divides all values. -/
lemma New.exists_det_dvd_and_dvd_mulVec {p : ℕ} [Fact p.Prime] {m : ℕ} (a : Fin m → valRingCp p)
    (α : valRingCp p) :
    ∃ u : Matrix (Fin m) (Fin m) (valRingCp p), u.det ∣ α ∧ ∀ k : Fin m, α ∣ (u *ᵥ a) k := by
  obtain h_empty | h_nonempty := isEmpty_or_nonempty (Fin m)
  · exact ⟨1, by simp, fun k ↦ h_empty.elim k⟩
  -- Take a row `k₀` of least valuation, subtract multiples of it from the other rows so that their
  -- values vanish, and multiply it by `α`.
  obtain ⟨k₀, h_max⟩ := Finite.exists_max fun k ↦ ‖(a k : ℂ_[p])‖
  have h_dvd (k : Fin m) : ∃ c : valRingCp p, a k = a k₀ * c := dvd_iff_norm_le.2 (h_max k)
  choose c hc using h_dvd
  let b (k : Fin m) : valRingCp p := if k = k₀ then α else -c k
  let u : Matrix (Fin m) (Fin m) (valRingCp p) := updateCol 1 k₀ b
  have h_det : u.det = α := by simp [u, b, ← cramer_apply, cramer_one]
  have h_value (k : Fin m) : (u *ᵥ a) k = b k * a k₀ + if k = k₀ then 0 else a k := by
    have h_rest : ∑ l ∈ univ.erase k₀, u k l * a l =
        ∑ l ∈ univ.erase k₀, if k = l then a l else 0 :=
      sum_congr rfl fun l hl ↦ by simp [u, ne_of_mem_erase hl, Matrix.one_apply]
    rw [mulVec, dotProduct, ← add_sum_erase univ _ (mem_univ k₀), h_rest]
    simp [u]
  refine ⟨u, h_det.dvd, fun k ↦ ?_⟩
  obtain rfl | hk := eq_or_ne k k₀
  · simp [h_value, b]
  · simp [h_value, b, hk, hc k, mul_comm]

/-- For finitely many linear forms with coefficient vectors `A i` and moduli `α i` over the integers
`valRingCp p` of `ℂ_p`, there is a square matrix `g`, with determinant dividing the product of the
moduli, such that `α i` divides the value of the `i`-th form on every row of `g`. -/
lemma New.exists_det_dvd_prod_and_dvd_mulVec {p : ℕ} [Fact p.Prime] {ι : Type*} {m : ℕ}
    (t : Finset ι) (A : ι → Fin m → valRingCp p) (α : ι → valRingCp p) :
    ∃ g : Matrix (Fin m) (Fin m) (valRingCp p),
      g.det ∣ ∏ i ∈ t, α i ∧ ∀ i ∈ t, ∀ k : Fin m, α i ∣ (g *ᵥ A i) k := by
  -- Start from the identity matrix and treat the forms one after the other.
  induction t using Finset.cons_induction with
  | empty => exact ⟨1, by simp, by simp⟩
  | cons i t hi ih =>
    obtain ⟨g, hg_det, hg_dvd⟩ := ih
    obtain ⟨u, hu_det, hu_dvd⟩ := exists_det_dvd_and_dvd_mulVec (g *ᵥ A i) (α i)
    refine ⟨u * g, ?_, fun j hj k ↦ ?_⟩
    · simpa only [det_mul, prod_cons] using mul_dvd_mul hu_det hg_det
    · rw [← mulVec_mulVec]
      obtain rfl | hj_old := mem_cons.1 hj
      · exact hu_dvd k
      · -- The new rows are integral combinations of the old ones.
        rw [mulVec, dotProduct]
        exact dvd_sum fun l _ ↦ (hg_dvd j hj_old l).mul_left (u k l)

/-- Let `π` divide `p`, and let `root x` be a `p ^ e`-th root of `x`. If `root π` divides the linear
form `∑ root (y' a) * β a`, then `π` divides the pairing `∑ β a ^ p ^ e * y' a`, as `p ^ e`-th
powers are additive modulo `p`. -/
lemma New.dvd_sum_pow_mul_of_root_dvd {p : ℕ} [Fact p.Prime] {O n : Type*} [CommRing O] [Fintype n]
    {π : O} (hπ : π ∣ (p : O)) {e : ℕ} {root : O → O} (h_root : ∀ x : O, root x ^ p ^ e = x)
    {β y' : n → O} (h_dvd : root π ∣ ∑ a : n, root (y' a) * β a) :
    π ∣ ∑ a : n, β a ^ p ^ e * y' a := by
  have h_pow : π ∣ (∑ a, root (y' a) * β a) ^ p ^ e := by
    simpa only [h_root] using pow_dvd_pow_of_dvd h_dvd (p ^ e)
  have h_additive : π ∣ (∑ a, root (y' a) * β a) ^ p ^ e - ∑ a, β a ^ p ^ e * y' a := by
    simpa only [mul_pow, h_root, mul_comm] using
      dvd_sum_pow_sub_sum hπ univ (fun a ↦ root (y' a) * β a) e
  exact (dvd_sub_right h_pow).1 h_additive

/-- The value of the form with coefficients `∑ a, x a * y a k` on a row `u` is the pairing of `x`
with the combination of the vectors `y · k` given by `u`. -/
lemma New.dotProduct_sum_mul {O n : Type*} [CommRing O] [Fintype n] {h : ℕ} (u : Fin h → O)
    (x : n → O) (y : n → ℕ → O) :
    (u ⬝ᵥ fun k : Fin h ↦ ∑ a : n, x a * y a k) =
      ∑ a : n, x a * (u ⬝ᵥ fun k : Fin h ↦ y a k) := by
  simp only [dotProduct, mul_sum, mul_left_comm]
  exact sum_comm

/-- The term of the deduction, in units of `v(π)`, for a place `σ`, a partner `σ'` and an exponent
`e`, when `κ σ h` is the number of columns of height `h` at `σ`, counted only for `h < n'`, and
`ev` is the set of marked places. Let `t σ` be the number of columns of height one (`0` if `σ` is
marked), `r σ` the number of columns of height other than one, and `B σ` the sum of their heights,
that is, their number of boxes. The term is the real number
`min (t σ / p ^ e) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e) (B σ')`. -/
noncomputable def New.deductionTerm {Φ : Type*} [DecidableEq Φ] (p : ℕ) (κ : Φ → ℕ → ℕ) (n' : ℕ)
    (ev : Finset Φ) (σ σ' : Φ) (e : ℕ) : ℝ :=
  let t (σ : Φ) : ℕ := ∑ h ∈ range n', if h = 1 ∧ σ ∉ ev then κ σ h else 0
  let r (σ : Φ) : ℕ := ∑ h ∈ range n', if h = 1 then 0 else κ σ h
  let B (σ : Φ) : ℕ := ∑ h ∈ range n', h * if h = 1 then 0 else κ σ h
  min (t σ / p ^ e : ℝ) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e : ℝ) (B σ')

/-- The pair of heights `h` at the place `σ` and `h'` at the place `σ'` is exempt for the set `ev`
of marked places: `h = 1`, and either `σ` is marked or `h' = 1` and `σ'` is marked. -/
def New.IsExemptPair {Φ : Type*} (ev : Finset Φ) (σ σ' : Φ) (h h' : ℕ) : Prop :=
  h = 1 ∧ (σ ∈ ev ∨ h' = 1 ∧ σ' ∈ ev)

/-- A choice of congruences for a place (the source) and its partner: for each height `h`, which
of four kinds of congruence are imposed on the rows of height `h`. -/
structure New.CongruenceChoice where
  /-- Congruences on all `h` entries of each row at the source. -/
  sourceEntries : ℕ → Bool
  /-- One congruence on the pairing of each row at the source with direction `0` at the partner. -/
  sourcePairing : ℕ → Bool
  /-- Congruences on all `h` entries of each row at the partner. -/
  partnerEntries : ℕ → Bool
  /-- One congruence on the pairing of each row at the partner with direction `0` at the source. -/
  partnerPairing : ℕ → Bool

/-- The two sides of a pairing from a place to its partner. -/
inductive New.PairingSide
  /-- The side of the place itself. -/
  | source
  /-- The side of the partner. -/
  | partner
  deriving DecidableEq

namespace New.PairingSide

instance : Fintype PairingSide where
  elems := {source, partner}
  complete side := by cases side <;> simp

/-- The place of a side, for a pairing from `σ` to `σ'`. -/
def place {Φ : Type*} (side : PairingSide) (σ σ' : Φ) : Φ :=
  match side with
  | source => σ
  | partner => σ'

/-- For a pairing at the exponent `e`, congruences on a side are taken modulo a `p ^ r`-th root of
`π`, where `r` is this number: `e` at the source and `0` at the partner. -/
def rootExponent (side : PairingSide) (e : ℕ) : ℕ :=
  match side with
  | source => e
  | partner => 0

lemma sum_univ {M : Type*} [AddCommMonoid M] (f : PairingSide → M) :
    ∑ side : PairingSide, f side = f source + f partner :=
  sum_pair (by decide : source ≠ partner)

end New.PairingSide

namespace New.CongruenceChoice

/-- The number of congruences on a row of height `h` at the source. -/
def sourceCount (c : CongruenceChoice) (h : ℕ) : ℕ :=
  (if c.sourcePairing h then 1 else 0) + h * if c.sourceEntries h then 1 else 0

/-- The number of congruences on a row of height `h` at the partner. -/
def partnerCount (c : CongruenceChoice) (h : ℕ) : ℕ :=
  (if c.partnerPairing h then 1 else 0) + h * if c.partnerEntries h then 1 else 0

/-- The number of congruences on the heights `h < N`, counted once for each of the `κ h` columns
at the source, with weight `1 / p ^ e`, and once for each of the `κ' h` columns at the partner. -/
noncomputable def cost (c : CongruenceChoice) (p e N : ℕ) (κ κ' : ℕ → ℕ) : ℝ :=
  ∑ h ∈ range N, (c.sourceCount h * κ h / p ^ e + c.partnerCount h * κ' h : ℝ)

/-- The pair of heights `h` at the source and `h'` at the partner is covered by one of the four
kinds of congruence. A congruence on a pairing counts only if the height on the other side is
one. -/
def Covers (c : CongruenceChoice) (h h' : ℕ) : Prop :=
  c.partnerPairing h' ∧ h = 1 ∨ c.partnerEntries h' ∨
    c.sourcePairing h ∧ h' = 1 ∨ c.sourceEntries h

/-- Whether a congruence is imposed on the rows of height `h` on the given side, on the pairing
(`none`) or on the entry `k` (`some k`). -/
def imposes (c : CongruenceChoice) (h : ℕ) : PairingSide → Option (Fin h) → Bool
  | .source, none => c.sourcePairing h
  | .source, some _ => c.sourceEntries h
  | .partner, none => c.partnerPairing h
  | .partner, some _ => c.partnerEntries h

lemma sum_imposes_source (c : CongruenceChoice) (h : ℕ) :
    ∑ form : Option (Fin h), (if c.imposes h .source form then 1 else 0) = c.sourceCount h :=
  calc _ = (if c.sourcePairing h then 1 else 0) +
        ∑ _k : Fin h, if c.sourceEntries h then 1 else 0 := Fintype.sum_option _
    _ = c.sourceCount h := by rw [sourceCount, Fin.sum_const, smul_eq_mul]

lemma sum_imposes_partner (c : CongruenceChoice) (h : ℕ) :
    ∑ form : Option (Fin h), (if c.imposes h .partner form then 1 else 0) = c.partnerCount h :=
  calc _ = (if c.partnerPairing h then 1 else 0) +
        ∑ _k : Fin h, if c.partnerEntries h then 1 else 0 := Fintype.sum_option _
    _ = c.partnerCount h := by rw [partnerCount, Fin.sum_const, smul_eq_mul]

end New.CongruenceChoice

/-- For a place `σ`, a partner `σ'` and an exponent `e` there is a choice of congruences
(`CongruenceChoice`): for each height, whether a row at `σ`, and a row at `σ'`, gets one congruence
on its pairing with direction `0` at the other place, one on each entry, or both. Its `cost`, the
number of congruences on all columns with those at `σ` weighted by `1 / p ^ e`, equals
`deductionTerm`. Each pair of heights `h` at `σ` and `h'` at `σ'` that is not exempt is covered
(`Covers`): there are congruences on the entries of one of the two rows, or on the pairing of one of
them and the other height is one. -/
lemma New.exists_congruenceChoice_cost_eq_and_covers {Φ : Type*} [DecidableEq Φ] (p : ℕ)
    (κ : Φ → ℕ → ℕ) (N : ℕ) (marked : Finset Φ) (σ σ' : Φ) (e : ℕ) :
    ∃ c : CongruenceChoice,
      c.cost p e N (κ σ) (κ σ') = deductionTerm p κ N marked σ σ' e ∧
      ∀ h h' : ℕ, ¬IsExemptPair marked σ σ' h h' → c.Covers h h' := by
  -- The choice always pays for the columns of height other than one at `σ`, and takes the cheaper
  -- side in two comparisons.
  let oneCols (τ : Φ) : ℕ := ∑ h ∈ range N, if h = 1 ∧ τ ∉ marked then κ τ h else 0
  let neOneCols (τ : Φ) : ℕ := ∑ h ∈ range N, if h = 1 then 0 else κ τ h
  let neOneBoxes (τ : Φ) : ℕ := ∑ h ∈ range N, h * if h = 1 then 0 else κ τ h
  have h_deduction : deductionTerm p κ N marked σ σ' e =
      min (oneCols σ / p ^ e : ℝ) (neOneCols σ' + oneCols σ') + neOneCols σ / p ^ e +
        min (neOneBoxes σ / p ^ e : ℝ) (neOneBoxes σ') := rfl
  -- The first minimum decides between the entries of height one at `σ` and the pairings at `σ'`,
  -- the second between the entries of the heights other than one at `σ` and at `σ'`.
  let oneAtSource : Prop := (oneCols σ / p ^ e : ℝ) ≤ neOneCols σ' + oneCols σ'
  let neOneAtSource : Prop := (neOneBoxes σ / p ^ e : ℝ) ≤ neOneBoxes σ'
  let c : CongruenceChoice :=
    { sourceEntries h := decide (if h = 1 then σ ∉ marked ∧ oneAtSource else neOneAtSource)
      sourcePairing h := decide (h ≠ 1)
      partnerEntries h := decide (h ≠ 1 ∧ ¬neOneAtSource)
      partnerPairing h := decide (¬oneAtSource ∧ (h = 1 → σ' ∉ marked)) }
  -- The number of congruences on all columns at `σ` and at `σ'`, computed height by height.
  have source_sum : ∑ h ∈ range N, c.sourceCount h * κ σ h =
      (if oneAtSource then oneCols σ else 0) + neOneCols σ +
        if neOneAtSource then neOneBoxes σ else 0 := by
    simp only [oneCols, neOneCols, neOneBoxes, ite_sum_zero, ← sum_add_distrib]
    refine sum_congr rfl fun h _ ↦ ?_
    by_cases h_one : h = 1 <;> by_cases hσ : σ ∈ marked <;>
      simp [c, CongruenceChoice.sourceCount, h_one, hσ, add_mul]
  have partner_sum : ∑ h ∈ range N, c.partnerCount h * κ σ' h =
      (if oneAtSource then 0 else neOneCols σ' + oneCols σ') +
        if neOneAtSource then 0 else neOneBoxes σ' := by
    simp only [oneCols, neOneCols, neOneBoxes, ite_zero_sum, ← sum_add_distrib]
    refine sum_congr rfl fun h _ ↦ ?_
    by_cases h_one : h = 1 <;> simp [c, CongruenceChoice.partnerCount, h_one, ite_and, add_mul]
  refine ⟨c, ?_, fun (h h' : ℕ) not_exempt ↦ ?_⟩
  · have h_cost : c.cost p e N (κ σ) (κ σ') =
        (∑ h ∈ range N, c.sourceCount h * κ σ h : ℕ) / p ^ e +
          (∑ h ∈ range N, c.partnerCount h * κ σ' h : ℕ) := by
      simp [CongruenceChoice.cost, sum_add_distrib, Finset.sum_div]
    rw [h_cost, source_sum, partner_sum, h_deduction, min_def, min_def]
    push_cast
    -- In each case of the two minima, both sides are the same sum.
    split_ifs <;> ring
  · -- A height `h = 1` is covered by the first minimum, since the places concerned are not marked;
    -- otherwise `h' = 1` is covered by the pairing at `σ`, and `h' ≠ 1` by the second minimum.
    simp only [c, CongruenceChoice.Covers, decide_eq_true_eq]
    grind [IsExemptPair]

/-- The moduli of the congruences on the rows of height `h` at the place `τ`, when `c e σ` is the
choice of congruences for the place `σ` and its partner `pr e σ` at the exponent `e ∈ S`. They are
indexed by `e`, `σ`, the side of the pairing from `σ` to `pr e σ` and the form (`none` for the
pairing, `some k` for an entry). If `τ` is the place of that side and `c e σ` imposes the
congruence, the modulus is `root e` at `σ` and `root 0` at `pr e σ`; otherwise it is `1`. -/
def New.congruenceModulus {O Φ : Type*} [One O] [DecidableEq Φ] (pr : ℕ → Φ → Φ) (S : Finset ℕ)
    (root : ℕ → O) (c : ℕ → Φ → CongruenceChoice) (τ : Φ) (h : ℕ) :
    S × Φ × PairingSide × Option (Fin h) → O :=
  fun (e, σ, side, form) ↦
    if side.place σ (pr e σ) = τ ∧ (c e σ).imposes h side form then root (side.rootExponent e)
    else 1

/-- Let `c e σ` be a choice of congruences for each exponent `e ∈ S`, place `σ` and partner
`pr e σ`, let `κ τ h` be the number of columns of height `h` at the place `τ`, and let `root e` be a
`p ^ e`-th root of `π`. The modulus `congruenceModulus` of the congruence indexed by
`(e, σ, side, form)`, on the rows of height `h` at `τ`, is `root e` at the side `σ` and `root 0` at
the side `pr e σ`, if that side is the place `τ` and the congruence is imposed; otherwise it is `1`.
The product of all moduli, over all `τ` and `h < N` and once for each of the `κ τ h` columns, has
norm `‖π‖` raised to the sum over `e` and `σ` of the `cost` of `c e σ`: the number of congruences
imposed on all columns of height less than `N` at `σ`, divided by `p ^ e`, plus the number of those
at `pr e σ`. -/
lemma New.norm_rpow_sum_cost_eq_prod_congruenceModulus {p : ℕ} [Fact p.Prime] {Φ : Type*}
    [Fintype Φ]
    [DecidableEq Φ] (pr : ℕ → Φ → Φ) (S : Finset ℕ) (N : ℕ) (κ : Φ → ℕ → ℕ) {π : valRingCp p}
    {root : ℕ → valRingCp p} (h_root : ∀ e : ℕ, root e ^ p ^ e = π)
    (c : ℕ → Φ → CongruenceChoice) :
    ‖π‖ ^ ∑ e ∈ S, ∑ σ : Φ, (c e σ).cost p e N (κ σ) (κ (pr e σ)) =
      ∏ τ : Φ, ∏ h : Fin N,
        ‖∏ i : S × Φ × PairingSide × Option (Fin h), congruenceModulus pr S root c τ h i‖ ^
          κ τ h := by
  have norm_root (e : ℕ) : ‖root e‖ = ‖π‖ ^ (p ^ e : ℝ)⁻¹ := by
    rw [← h_root e, norm_pow, ← Nat.cast_pow,
      Real.pow_rpow_inv_natCast (norm_nonneg _) (pow_ne_zero e (Fact.out : p.Prime).ne_zero)]
  -- The number of congruences on a row of height `h` on one side of the pairing from `σ`.
  let count (e : ℕ) (σ : Φ) (side : PairingSide) (h : ℕ) : ℕ :=
    ∑ form : Option (Fin h), if (c e σ).imposes h side form then 1 else 0
  -- The exponent of `‖π‖` in the product of their moduli, if `τ` is the place of that side.
  let weight (τ : Φ) (h e : ℕ) (σ : Φ) (side : PairingSide) : ℝ :=
    if side.place σ (pr e σ) = τ then count e σ side h / p ^ side.rootExponent e else 0
  have norm_side (τ : Φ) (h : ℕ) (e : S) (σ : Φ) (side : PairingSide) :
      ∏ form : Option (Fin h), ‖congruenceModulus pr S root c τ h (e, σ, side, form)‖ =
        ‖π‖ ^ weight τ h e σ side := by
    by_cases hτ : side.place σ (pr e σ) = τ
    · calc _ = ‖root (side.rootExponent e)‖ ^ count e σ side h := by
            simp only [congruenceModulus, hτ, true_and, ← pow_boole, norm_pow, prod_pow_eq_pow_sum,
              count]
        _ = ‖π‖ ^ weight τ h e σ side := by
            simp only [norm_root, ← Real.rpow_mul_natCast (norm_nonneg π), weight, hτ, ite_true,
              div_eq_inv_mul]
    · simp [congruenceModulus, weight, hτ]
  have weight_sum (τ : Φ) (h e : ℕ) (σ : Φ) : ∑ side : PairingSide, weight τ h e σ side =
      (if σ = τ then ((c e σ).sourceCount h / p ^ e : ℝ) else 0) +
        if pr e σ = τ then ((c e σ).partnerCount h / p ^ 0 : ℝ) else 0 := by
    rw [← CongruenceChoice.sum_imposes_source, ← CongruenceChoice.sum_imposes_partner]
    exact PairingSide.sum_univ (weight τ h e σ)
  -- The exponent of `‖π‖` in the product of all moduli at `τ` and height `h`.
  let exponent (τ : Φ) (h : ℕ) : ℝ := ∑ e : S, ∑ σ : Φ, ∑ side : PairingSide, weight τ h e σ side
  have norm_moduli (τ : Φ) (h : ℕ) :
      ‖∏ i, congruenceModulus pr S root c τ h i‖ = ‖π‖ ^ exponent τ h := by
    simp only [norm_prod, Fintype.prod_prod_type, norm_side]
    simp (disch := exact fun _ _ ↦ by positivity) only [exponent, weight,
      Real.rpow_sum_of_nonneg (norm_nonneg π)]
  have total_cost : ∑ e ∈ S, ∑ σ : Φ, (c e σ).cost p e N (κ σ) (κ (pr e σ)) =
      ∑ τ : Φ, ∑ h : Fin N, exponent τ h * κ τ h := by
    rw [← Fintype.sum_prod_type']
    simp only [exponent, weight_sum, ← S.sum_coe_sort, sum_mul,
      sum_comm (s := (univ : Finset (Φ × Fin N)))]
    congr! with e _ σ
    simp [CongruenceChoice.cost, Fintype.sum_prod_type, sum_range, sum_add_distrib, add_mul,
      div_mul_eq_mul_div]
  simp (disch := exact fun _ _ ↦ by positivity) only [total_cost, norm_moduli,
    ← Real.rpow_mul_natCast (norm_nonneg π), Real.rpow_sum_of_nonneg (norm_nonneg π)]

/-- Coordinate `a` of the new direction `k` for the place `τ` and the height `h`: the combination
`∑ k' : Fin h, g τ h k k' * y τ a k'` of the given directions `y τ · k'`. -/
def New.newDirection {Φ n R : Type} [CommRing R] (g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) R)
    (y : Φ → n → ℕ → R) (τ : Φ) (h : ℕ) (k : Fin h) (a : n) : R :=
  g τ h k ⬝ᵥ fun k' : Fin h ↦ y τ a k'

/-- **Changing the directions.** Let `π` divide `p` in the integers `valRingCp p` of `ℂ_p`, and let
`y τ a k'` be coordinate `a` of direction `k'` at the place `τ`. There are square matrices `g τ h`,
one for each place and height, such that the new directions `newDirection g y τ h k a = ∑ k' : Fin
h, g τ h k k' * y τ a k'` have two properties. First, for `e ∈ S`, the pairing
`∑ a, β a ^ p ^ e * β' a` of a new direction `β` of height `h` at `τ` with a new direction `β'` of
height `h'` at the partner `pr e τ` is divisible by `π`, unless the pair of heights is exempt.
Second, the determinants of the `g τ h`, one for each of the `κ τ h` columns of height `h < N`, have
total valuation at most `v(π)` times the sum of `deductionTerm` over `e ∈ S` and places `τ`. -/
lemma New.exists_newDirection_dvd {p : ℕ} [Fact p.Prime] {Φ n : Type} [Fintype Φ] [DecidableEq Φ]
    [Fintype n] {π : valRingCp p} (hπ : π ∣ p) (pr : ℕ → Φ → Φ) (S : Finset ℕ) (N : ℕ)
    (κ : Φ → ℕ → ℕ) (marked : Finset Φ) (y : Φ → n → ℕ → valRingCp p) :
    ∃ g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) (valRingCp p),
      (∀ e ∈ S, ∀ (τ : Φ) (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
        ¬IsExemptPair marked τ (pr e τ) h h' →
          π ∣ ∑ a : n, newDirection g y τ h k a ^ p ^ e * newDirection g y (pr e τ) h' k' a) ∧
      ‖(π : ℂ_[p])‖ ^ ∑ e ∈ S, ∑ τ : Φ, deductionTerm p κ N marked τ (pr e τ) e ≤
        ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
  -- A pairing from `σ` to `pr e σ` is made divisible by congruences on the rows of `g`, either at
  -- `σ` modulo a `p ^ e`-th root of `π` or at `pr e σ` modulo `π`. The forms depend on `y` only,
  -- so all congruences on one matrix are collected and imposed together.
  have exists_root (e : ℕ) (x : valRingCp p) : ∃ r : valRingCp p, r ^ p ^ e = x :=
    (Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[p]).exists_pow_eq (p ^ e) x
  choose root h_root using exists_root
  have exists_choice (e : ℕ) (σ : Φ) : ∃ c : CongruenceChoice,
      c.cost p e N (κ σ) (κ (pr e σ)) = deductionTerm p κ N marked σ (pr e σ) e ∧
      ∀ h h' : ℕ, ¬IsExemptPair marked σ (pr e σ) h h' → c.Covers h h' :=
    exists_congruenceChoice_cost_eq_and_covers p κ N marked σ (pr e σ) e
  choose c cost_eq cover using exists_choice
  let α (τ : Φ) (h : ℕ) : S × Φ × PairingSide × Option (Fin h) → valRingCp p :=
    congruenceModulus pr S (fun e : ℕ ↦ root e π) c τ h
  -- The forms on these rows: the pairing with direction `0` at the other place, or a single entry.
  let A (τ : Φ) (h : ℕ) : S × Φ × PairingSide × Option (Fin h) → Fin h → valRingCp p
    | (e, σ, .source, none) => fun k ↦ ∑ a : n, root e (y (pr e σ) a 0) * y τ a k
    | (e, σ, .partner, none) => fun k ↦ ∑ a : n, y σ a 0 ^ p ^ (e : ℕ) * y τ a k
    | (_, _, _, some l) => Pi.single l 1
  have exists_matrix (τ : Φ) (h : ℕ) : ∃ g : Matrix (Fin h) (Fin h) (valRingCp p),
      g.det ∣ ∏ i, α τ h i ∧ ∀ i ∈ univ, ∀ k : Fin h, α τ h i ∣ (g *ᵥ A τ h i) k :=
    exists_det_dvd_prod_and_dvd_mulVec univ (A τ h) (α τ h)
  choose g det_dvd row_dvd using exists_matrix
  refine ⟨g, fun e he τ h k h' k' not_exempt ↦ ?_, ?_⟩
  · let β : n → valRingCp p := newDirection g y τ h k
    let β' : n → valRingCp p := newDirection g y (pr e τ) h' k'
    change π ∣ ∑ a : n, β a ^ p ^ e * β' a
    have source_dvd (form : Option (Fin h)) (h_imposed : (c e τ).imposes h .source form) :
        root e π ∣ g τ h k ⬝ᵥ A τ h (⟨e, he⟩, τ, .source, form) := by
      simpa [α, congruenceModulus, PairingSide.place, PairingSide.rootExponent, h_imposed,
        mulVec] using row_dvd τ h (⟨e, he⟩, τ, .source, form) (mem_univ _) k
    have partner_dvd (form : Option (Fin h')) (h_imposed : (c e τ).imposes h' .partner form) :
        π ∣ g (pr e τ) h' k' ⬝ᵥ A (pr e τ) h' (⟨e, he⟩, τ, .partner, form) := by
      have h_root_zero : root 0 π = π := by simpa using h_root 0 π
      simpa [α, congruenceModulus, PairingSide.place, PairingSide.rootExponent, h_imposed,
        h_root_zero, mulVec] using row_dvd (pr e τ) h' (⟨e, he⟩, τ, .partner, form) (mem_univ _) k'
    obtain ⟨h_imposed, rfl⟩ | h_imposed | ⟨h_imposed, rfl⟩ | h_imposed :=
      cover e τ h h' not_exempt
    · -- `β` is a multiple of the first direction at `τ`, and `π` divides its pairing with `β'`.
      have h_pair : π ∣ ∑ a, y τ a 0 ^ p ^ e * β' a := by
        simpa only [A, β', newDirection, dotProduct_sum_mul] using partner_dvd none h_imposed
      have h_factor : ∑ a, β a ^ p ^ e * β' a =
          g τ 1 k 0 ^ p ^ e * ∑ a, y τ a 0 ^ p ^ e * β' a := by
        simp [β, newDirection, dotProduct, mul_pow, mul_sum, mul_assoc]
      simpa only [h_factor] using h_pair.mul_left _
    · -- All entries of the row at the partner are divisible by `π`, hence so is `β'`.
      have h_entry (j : Fin h') : π ∣ g (pr e τ) h' k' j := by
        simpa [A] using partner_dvd (some j) h_imposed
      have h_direction (a : n) : π ∣ β' a := by
        simpa only [β', newDirection, dotProduct] using dvd_sum fun j _ ↦ (h_entry j).mul_right _
      exact dvd_sum fun a _ ↦ (h_direction a).mul_left _
    · -- `β'` is a multiple of the first direction at the partner, and its pairing with `β` is
      -- divisible by `π` through one congruence modulo the root of `π`.
      have h_form : root e π ∣ ∑ a, root e (y (pr e τ) a 0) * β a := by
        simpa only [A, β, newDirection, dotProduct_sum_mul] using source_dvd none h_imposed
      have h_pair : π ∣ ∑ a, β a ^ p ^ e * y (pr e τ) a 0 :=
        dvd_sum_pow_mul_of_root_dvd hπ (h_root e) h_form
      have h_factor : ∑ a, β a ^ p ^ e * β' a =
          g (pr e τ) 1 k' 0 * ∑ a, β a ^ p ^ e * y (pr e τ) a 0 := by
        simp [β', newDirection, dotProduct, mul_sum, mul_left_comm]
      simpa only [h_factor] using h_pair.mul_left _
    · -- All entries of the row at `τ` are divisible by the root of `π`, hence so is `β`.
      have h_entry (j : Fin h) : root e π ∣ g τ h k j := by
        simpa [A] using source_dvd (some j) h_imposed
      have h_direction (a : n) : root e π ∣ β a := by
        simpa only [β, newDirection, dotProduct] using dvd_sum fun j _ ↦ (h_entry j).mul_right _
      have h_pow (a : n) : π ∣ β a ^ p ^ e := by
        simpa only [h_root] using pow_dvd_pow_of_dvd (h_direction a) (p ^ e)
      exact dvd_sum fun a _ ↦ (h_pow a).mul_right _
  · -- The cost: `det (g τ h)` divides the product of the moduli, whose norm is known.
    calc ‖π‖ ^ ∑ e ∈ S, ∑ τ : Φ, deductionTerm p κ N marked τ (pr e τ) e
        = ∏ τ : Φ, ∏ h : Fin N, ‖∏ i, α τ h i‖ ^ κ τ h := by
          simp only [← cost_eq]
          exact norm_rpow_sum_cost_eq_prod_congruenceModulus pr S N κ (fun e : ℕ ↦ h_root e π) c
      _ ≤ ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
        gcongr with τ _ h
        exact dvd_iff_norm_le.1 (det_dvd τ h)

end NullFrames

end GrhPort7
