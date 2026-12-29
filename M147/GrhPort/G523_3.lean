module

public import GrhPort.G515_8
public import GrhPort.G498_9

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- New.Spanning.Unfolding.AmplitudeSums
section GrhPort0

/-!
# Sums of amplitudes over blocks

This file proves convergence, change of weight and the behaviour under the Bessel subgroup of the
block sums `S.amplitudeSum side T c s c'`. The block is the sum, over the rational `γ ∈ T` that lie
over `(c, s, c')` (`New.Filling.termsOver`), of the amplitudes
`∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy`. Here `β_c = S.classCutoff c` is a cutoff for the group
`S.classUnipotent c`, the argument `side : FullOrCut` selects the full or the cut Bessel function
`W`, and `ν = New.Filling.unipotentCovolume`. The listed results assume that `S` is admissible
(`New.Filling.IsAdmissible`).

## Main definitions and results

* `New.Filling.exists_tsum_classCutoff_mul_prod_enorm_le`,
  `New.Filling.tsum_amplitudeMajorant_lt_top`,
  `New.Filling.tsum_lintegral_enorm_besselKernel_sub_cut_le`: the sums are bounded and converge
  absolutely, and cutting `W` changes them little.
* `New.Filling.hasSum_amplitudeSum_of_cutoff`: for stable `T`, any measurable weight with orbit sums
  `1` may replace the product of the cutoffs `S.classCutoff c` and `S.classCutoff c'`.
* `New.Filling.amplitudeSum_mul_mul_inv`, `New.Filling.amplitudeSum_besselU_mul`: moving a block by
  the Bessel subgroup; the unipotent part acts through the character `New.Filling.unipotentChar`.
* `New.Filling.amplitudeSum_eq_zero_of_not_agrees`: the block of a stable set vanishes unless `s`
  agrees.
* `New.Filling.amplitudeSum_besselS_one_eq_ite`: for the full Bessel function only, at `s = 1` the
  Bessel subgroup contributes `S.unipotentCovolume` times the identity if `c = c'`, and `0`
  otherwise.

Notions from other files:
* `New.Filling.latticeStabilizer`, `New.Filling.reduction`, `New.Filling.ResidueGL`: the group K of
  integral elements of the finite adelic unitary group, and its reduction modulo the chosen places
  above p₀ and p₁, with values in the product `ResidueGL` of the general linear groups over the
  residue fields. The kernel is K(M) = `New.Filling.principalLevel`.
* `New.Filling.termsOver`: a rational `γ` is a term over `(c, s, c')` if h_c⁻¹ γ h_c' lies in K and
  has reduction `s`; here h_c = `S.classRep c` represents the class `c`.
* `New.Shape.Form.besselU`, `New.Shape.Form.besselS`, `New.Filling.IsStable`: the group 𝖴 of block
  upper unitriangular isometries, and the Bessel subgroup, which 𝖴 generates together with the
  unitary group of the standard form on κ; a set `T` of rational elements is stable if
  multiplication on either side by rational points of 𝖴 does not affect membership in `T`.
* `New.Filling.IsAdmissible`: the standing hypotheses. The level `sourceLevel` is the preimage of
  K(M), `reduction` is onto, and size inequalities hold between b, M and ϖ, κ_v, N, the second
  moments, the number of Bessel coordinates, an index and the constant `scaledSiegelConst`.
* `New.Filling.classUnipotent`, `New.Filling.unipotentCovolume`: the rational points u of 𝖴 with
  h_c⁻¹ u h_c in the principal congruence subgroup K(M); an explicit positive number built from M,
  N, |κ|, ϱ, the discriminant of E and the scales of the frame at the infinite places.

## Relation to the literature

The results on block sums belong to two steps: the bound for the second moment of the Poincaré
series (`New.Spanning.Unfolding.Moments`, which lists related work) and the bound for degenerate
terms and pairs with different links (`New.Spanning.RemainingTerms.Sum`).
-/

section AmplitudeSums

open NumberField MeasureTheory Measure Complex ENNReal Finset Fintype

namespace New.Filling

section GeneralBlocks

variable {E : Type} [Field E] [CMType E]
  {𝔰 : Shape} {S : Filling E 𝔰} {side : FullOrCut}

/-! ### Preliminaries on cutoffs, the kernel, sums by layers and majorants -/

/-- The rational points of the Bessel subgroup `besselS` form a stable set: multiplying on either
side by rational points of `besselU` does not affect membership in `besselS`. -/
lemma isStable_besselS : S.IsStable (S.ratMiddle E).besselS := by
  simp +contextual [IsStable, mul_mem_cancel_right, mul_mem_cancel_left]

/-- The quotient measure of a unimodular Haar measure `ν` on a subgroup of `G₁` is σ-finite, as its
density, a chosen cutoff for `ν`, is almost everywhere finite. -/
instance sigmaFinite_orbitMeasure
    {A : Subgroup 𝔰.G₁} (ν : Measure A) [h : RealPlace.IsUnimodularHaar ν] :
    SigmaFinite (orbitMeasure ν (@volume 𝔰.G₁ _)) :=
  have h_cutoff : IsCutoff ν (chosenCutoff ν) := Classical.epsilon_spec h.out
  .withDensity_of_ne_top (h_cutoff.ae_cutoff_lt_top.mono fun _ hy ↦ hy.ne)

/-- Unfolding at several places: if `ν` is a unimodular Haar measure on a subgroup of `G₁`, then
`(x, u) ↦ (u v * x v)_v` carries the product of the quotient measures and of the copies of `ν` to
the Haar measure on `P → G₁`, for a finite type `P`. -/
lemma measurePreserving_pi_orbitMeasure {A : Subgroup 𝔰.G₁} (ν : Measure A)
    [RealPlace.IsUnimodularHaar ν] {P : Type*} [Fintype P] :
    MeasurePreserving (fun p : (P → 𝔰.G₁) × (P → A) ↦ (fun v : P ↦ (p.2 v).1) * p.1)
      ((Measure.pi fun _ : P ↦ orbitMeasure ν (volume : Measure 𝔰.G₁)).prod
        (Measure.pi fun _ : P ↦ ν))
      (volume : Measure (P → 𝔰.G₁)) :=
  (measurePreserving_pi _ _ fun _ : P ↦
      measurePreserving_orbitMeasure (ν := ν) (μ := (volume : Measure 𝔰.G₁))).comp
    (measurePreserving_arrowProdEquivProdArrow ..).symm

/-- Let `g j`, for `j` in a countable index set `J`, be measurable functions with values in a
finite-dimensional space `EuclideanSpace ℂ I`, and let the sum over `j` of the integrals of `‖g j‖`
be finite. Then the `i`-th coordinate of `∑' j, ∫ g j` equals the integral of `∑' j, (g j x) i`. -/
lemma tsum_integral_apply {X J I : Type*} [MeasurableSpace X] {μ : Measure X} [Countable J]
    [Fintype I] {g : J → X → EuclideanSpace ℂ I} (hg_meas : ∀ j : J, Measurable (g j))
    (hg_fin : ∑' j : J, ∫⁻ x : X, ‖g j x‖ₑ ∂μ < ∞) (i : I) :
    (∑' j : J, ∫ x : X, g j x ∂μ) i = ∫ x : X, ∑' j : J, g j x i ∂μ := by
  -- Take the `i`-th coordinate through the sum and the integral, then exchange the two.
  have h_integrable (j) : Integrable (g j) μ := ⟨by fun_prop, (ENNReal.le_tsum j).trans_lt hg_fin⟩
  have h_coord_fin : ∑' j, ∫⁻ x, ‖g j x i‖ₑ ∂μ < ∞ := by grw [PiLp.enorm_apply_le, hg_fin]
  have h_summable : Summable fun j ↦ ∫ x, g j x ∂μ :=
    .of_enorm (ne_of_lt (by grw [enorm_integral_le_lintegral_enorm, hg_fin]))
  calc
    _ = ∑' j, (∫ x, g j x ∂μ) i := (EuclideanSpace.proj i).map_tsum h_summable
    _ = ∑' j, ∫ x, g j x i ∂μ := tsum_congr fun j ↦ eval_integral_piLp (h_integrable j).eval_piLp i
    _ = ∫ x, ∑' j, g j x i ∂μ := (integral_tsum (by fun_prop) h_coord_fin.ne).symm

/-- The group `S.ResidueGL`, a finite product of general linear groups over finite residue fields,
is finite. -/
noncomputable instance : Fintype S.ResidueGL := .ofFinite _

/-- The Bessel function `S.besselFn side` is invariant under left translation by the image at the
infinite places of the group `S.classUnipotent c` of a class `c`. -/
lemma besselFn_mul_of_mem_classUnipotent {c : S.Classes} (u : S.classUnipotent c)
    (y : InfinitePlace E → 𝔰.G₁) :
    S.besselFn side (S.ratToInf u * y) = S.besselFn side y := by
  -- `besselFn` changes by the inverse of `unipotentChar`. The conjugate of `u` by the
  -- representative of `c` lies in `S.principalLevel`, so the character has at `u` its value at `1`.
  obtain ⟨hu_besselU, hu_level⟩ := u.2
  have h_char : S.unipotentChar (S.ratToFin u) = 1 := by
    simp_all [unipotentChar_eq_of_mem_principalLevel (one_mem _) _ c.out]
  simp [besselFn_ratToInf_mul hu_besselU, h_char]

/-- Let `besselKernel γ y` be the tensor `besselFn(y) ⊗ besselFn(γ⁻¹ y)^*` of Bessel functions. Let
`u`, `u'` lie in the unipotent subgroup `besselU` of `(S.ratMiddle E).G`, the group `S.G E` of
rational isometries of the form with middle Gram matrix `S.ratMiddle E`. Then the kernel at
`(u γ u'⁻¹, u y)` is `ψ(u)⁻¹ ψ(u')` times the kernel at `(γ, y)`. Here `ψ` is `unipotentChar`
applied to the finite-adelic images `ratToFin u` and `ratToFin u'`. -/
lemma besselKernel_besselU_mul {u u' : (S.ratMiddle E).G} (hu : u ∈ besselU) (hu' : u' ∈ besselU)
    (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) :
    S.besselKernel side (u * γ * u'⁻¹) (S.ratToInf u * y) =
      ((S.unipotentChar (S.ratToFin u))⁻¹ * S.unipotentChar (S.ratToFin u')) •
        S.besselKernel side γ y := by
  -- Apply `besselFn_ratToInf_mul` in both factors; conjugation inverts the second character, of
  -- modulus `1`.
  ext p
  have h_arg : (S.ratToInf (u * γ * u'⁻¹))⁻¹ * (S.ratToInf u * y) =
      S.ratToInf u' * ((S.ratToInf γ)⁻¹ * y) := by
    simp [mul_assoc]
  have h_conj : starRingEnd ℂ (S.unipotentChar (S.ratToFin u')) =
      (S.unipotentChar (S.ratToFin u'))⁻¹ := by simp [unipotentChar, ← inv_eq_conj]
  simp only [besselKernel, PiLp.smul_apply, h_arg, besselFn_ratToInf_mul hu,
    besselFn_ratToInf_mul hu']
  simp [h_conj]
  ring

/-- Unfolding: let each `w v` be measurable and left invariant under the unipotent group `besselU`
(`FixesLeft`). Then the integral of the cutoff `S.classCutoff c y` of the class `c` times
`∏ v, w v (y v)` is the covolume `S.unipotentCovolume` times the product of the integrals of the
`w v` for the quotient measure `besselQuotMeasure` on `𝖴 \ G₁`. -/
lemma lintegral_classCutoff_mul_prod [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    {w : InfinitePlace E → 𝔰.G₁ → ℝ≥0∞} (hw_meas : ∀ v : InfinitePlace E, Measurable (w v))
    (hw_inv : ∀ v : InfinitePlace E, besselU.FixesLeft (w v)) (c : S.Classes) :
    ∫⁻ y : InfinitePlace E → 𝔰.G₁, S.classCutoff c y * ∏ v : InfinitePlace E, w v (y v) =
      .ofReal S.unipotentCovolume *
        ∏ v : InfinitePlace E, ∫⁻ y : 𝔰.G₁, w v y ∂besselQuotMeasure := by
  -- Unfold `y = u * x` with `u` in the product of the groups `besselU`: the factors `w v` do not
  -- see `u`, and the integral of `S.classCutoff c` over `u` is `S.unipotentCovolume`.
  calc
    _ = ∫⁻ x, (∫⁻ u, S.classCutoff c (fun v ↦ ((u v).1 : 𝔰.G₁) * x v)
          ∂(Measure.pi fun _ : InfinitePlace E ↦ 𝔰.besselHaar)) *
        ∏ v, w v (x v) ∂(Measure.pi fun _ : InfinitePlace E ↦ besselQuotMeasure) := by
      simp (disch := measurability) [lintegral_prod, Pi.mul_def, hw_inv, lintegral_mul_const,
        ← (measurePreserving_pi_orbitMeasure 𝔰.besselHaar).lintegral_comp]
    _ = .ofReal S.unipotentCovolume *
        ∫⁻ x, ∏ v, w v (x v) ∂(.pi fun _ : InfinitePlace E ↦ besselQuotMeasure) := by
      simp only [lintegral_classCutoff_eq_unipotentCovolume]
      exact lintegral_const_mul' _ _ ofReal_ne_top
    _ = _ := by simp (disch := measurability) [lintegral_pi_prod]

/-- Summation by layers. Let `u ≥ 1` and `K ≥ 0`. If the points with `u p ≤ R` have total weight at
most `(K R ^ e) ^ d` for all `R ≥ 1`, then the weighted sum of `u p ^ (-i)` is at most `2 K ^ d` as
soon as `2 e d < i`. -/
lemma tsum_mul_inv_pow_le_of_layers {α : Type*} {w : α → ℝ≥0∞} {u : α → ℝ} {K : ℝ} {e d i : ℕ}
    (hu : ∀ p : α, 1 ≤ u p) (hK : 0 ≤ K)
    (h_count : ∀ R ≥ (1 : ℝ), ∑' p : α, {p : α | u p ≤ R}.indicator w p ≤ .ofReal ((K * R ^ e) ^ d))
    (hi : 2 * (e * d) < i) :
    ∑' p : α, w p * .ofReal ((u p)⁻¹ ^ i) ≤ .ofReal (2 * K ^ d) := by
  -- Apply the layer cake bound to the measure with mass `w p` at the point `p`.
  let : MeasurableSpace α := ⊤
  let μ : Measure α := Measure.count.withDensity w
  have hi_real : 2 * ((e : ℝ) * d) < i := mod_cast hi
  have h_ed : 0 ≤ (e : ℝ) * d := by positivity
  have h_vol (R : ℝ) (hR : R ≥ 1) : μ {p | u p ≤ R} ≤ .ofReal ((K * R ^ e) ^ d) * 1 := by
    rw [withDensity_apply _ MeasurableSpace.measurableSet_top,
      ← lintegral_indicator MeasurableSpace.measurableSet_top, lintegral_count, mul_one]
    exact h_count R hR
  calc
    _ = ∫⁻ p, .ofReal (u p ^ (-i : ℝ)) ∂μ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ measurable_from_top measurable_from_top,
        lintegral_count]
      simp only [Pi.mul_apply, Real.rpow_neg (zero_le_one.trans (hu _)), Real.rpow_natCast, inv_pow]
    _ ≤ .ofReal (K ^ d * 2) * 1 :=
      lintegral_rpow_neg_le_of_measure_sublevel_le measurable_from_top hu hK h_vol (by linarith)
        (by linarith)
    _ = .ofReal (2 * K ^ d) := by rw [mul_one, mul_comm]

variable (S) in
/-- The product over the infinite places `v` of the scaled lengths of `y v`, each of which is
`max 1 (besselLength (y v) / b ^ (6 n))`. Here `besselLength x` is the infimum of `‖s x‖ + 1` over
`s` in the Bessel subgroup `besselS`, `b = S.b` and `n = ϱ + 1`. -/
noncomputable def scaledBesselLengthProd (y : InfinitePlace E → 𝔰.G₁) : ℝ :=
  ∏ v : InfinitePlace E, scaledBesselLength (y v) S.b

/-- The product of the scaled lengths over the infinite places is at least one. -/
lemma one_le_scaledBesselLengthProd (y : InfinitePlace E → 𝔰.G₁) : 1 ≤ S.scaledBesselLengthProd y :=
  Finset.one_le_prod₀ fun v _ ↦ one_le_scaledBesselLength (y v) S.b

/-- The scaled length at one infinite place is at most the product of all of them. -/
lemma scaledBesselLength_le_scaledBesselLengthProd (y : InfinitePlace E → 𝔰.G₁)
    (v : InfinitePlace E) :
    scaledBesselLength (y v) S.b ≤ S.scaledBesselLengthProd y := by
  rw [scaledBesselLengthProd, ← mul_prod_erase _ _ (mem_univ v)]
  exact le_mul_of_one_le_right (zero_le_one.trans (one_le_scaledBesselLength ..))
    (Finset.one_le_prod₀ fun w _ ↦ one_le_scaledBesselLength (y w) S.b)

/-- Let `S` be admissible, `T` a set of rational elements, `c` a class and `s` an element of the
finite group `S.ResidueGL`. Write `γ⁻¹ y` for `(S.ratToInf γ)⁻¹ * y`. Over all classes `d` and all
`γ` in `T ∩ S.termsOver c s d`, the cutoff `S.classCutoff d` at `γ⁻¹ y` times
`S.scaledBesselLengthProd (γ⁻¹ y) ^ (-(r ^ 3 * f))` adds up to at most `2 b ^ (12 n ^ 3 r f)`. Here
`b = S.b` is the real size parameter of `S`, `f` is the number of infinite places, `n = ϱ + 1` and
`r` is the rank of `G₁`. -/
lemma tsum_classCutoff_mul_inv_pow_le [HasPrimitiveRoot5040 E] [S.IsAdmissible]
    (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) (y : InfinitePlace E → 𝔰.G₁) :
    ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
        .ofReal ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)) ≤
      .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E)) := by
  -- Sort the terms by the product `S.scaledBesselLengthProd` of the scaled lengths of `γ⁻¹ y` over
  -- the infinite places. Packing in the space of tuples of vectors, of real dimension `2 n r f`,
  -- bounds the total weight of the terms for which this product is at most `R`.
  have hb : 1 ≤ S.b := S.one_le_b
  let z (p : Σ d : S.Classes, ↥(T ∩ S.termsOver c s d)) : InfinitePlace E → 𝔰.G₁ :=
    (S.ratToInf p.2)⁻¹ * y
  let weight (p : Σ d : S.Classes, ↥(T ∩ S.termsOver c s d)) : ℝ≥0∞ :=
    S.classCutoff p.1 (z p)
  have h_dim : Module.finrank ℝ (⊤ : Submodule ℝ
      (InfinitePlace E → Fin (𝔰.ϱ + 1) → EuclideanSpace ℂ 𝔰.BesselIndex)) =
      2 * 𝔰.n * 𝔰.r * numInfPlaces E := by
    simp [finrank_top, Module.finrank_pi_fintype, finrank_real_of_complex]
    ring
  have h_count (R : ℝ) (hR : R ≥ 1) :
      ∑' p, {p | S.scaledBesselLengthProd (z p) ≤ R}.indicator weight p ≤
        .ofReal ((S.b ^ (6 * 𝔰.n ^ 2) * R ^ 2) ^ (2 * 𝔰.n * 𝔰.r * numInfPlaces E)) := by
    have h_size (p) (hp : p ∈ ({p | S.scaledBesselLengthProd (z p) ≤ R}.indicator weight).support)
        (v : InfinitePlace E) : besselLength (z p v) ≤ S.b ^ (6 * 𝔰.n + 2) * R := by
      have h_scaled : besselLength (z p v) / S.b ^ (6 * 𝔰.n) ≤ R :=
        (le_max_right ..).trans ((scaledBesselLength_le_scaledBesselLengthProd (z p) v).trans
          (Set.mem_of_indicator_ne_zero (s := {p | S.scaledBesselLengthProd (z p) ≤ R}) hp))
      grw [(div_le_iff₀' (by positivity)).1 h_scaled,
        pow_le_pow_right₀ hb (Nat.le_add_right (6 * 𝔰.n) 2)]
    rw [← h_dim, ← mul_one (ENNReal.ofReal _)]
    exact tsum_le_of_le_classCutoff_mul (y := y)
      (k := fun p : Σ d, ↥(T ∩ S.termsOver c s d) ↦ p.1) (γ := fun p ↦ p.2) hR Sigma.subtype_ext
      (fun p _ ↦ p.2.property.2) h_size
      (fun p _ ↦ (Set.indicator_le_self _ _ p).trans_eq (mul_one _).symm)
      fun _ _ _ _ ↦ Submodule.mem_top
  -- The exponent `r ^ 3 f` exceeds four times the dimension, as `8 n < r ^ 2`.
  have h_exp : 2 * (2 * (2 * 𝔰.n * 𝔰.r * numInfPlaces E)) < 𝔰.r ^ 3 * numInfPlaces E := by
    have hϱ := S.ten_pow_five_le_varrho
    have hr : 2 * 𝔰.ϱ + 1 ≤ 𝔰.r := by simp; lia
    have h_rank : 8 * 𝔰.n < 𝔰.r ^ 2 := by nlinarith
    nlinarith [show 0 < 𝔰.r * numInfPlaces E by positivity]
  calc
    _ = ∑' p, weight p *
        .ofReal ((S.scaledBesselLengthProd (z p))⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)) :=
      (ENNReal.tsum_sigma' _).symm
    _ ≤ .ofReal (2 * (S.b ^ (6 * 𝔰.n ^ 2)) ^ (2 * 𝔰.n * 𝔰.r * numInfPlaces E)) :=
      tsum_mul_inv_pow_le_of_layers (fun p ↦ one_le_scaledBesselLengthProd (z p)) (by positivity)
        h_count h_exp
    _ = _ := by rw [← pow_mul]; ring_nf

/-- Let `besselKernel γ y` be the tensor `besselFn(y) ⊗ besselFn(γ⁻¹ y)^*` of Bessel functions.
Where the kernel chosen by `side` differs from the cut kernel, the full and the cut Bessel function
differ at some place, at `y` or at `γ⁻¹ y`; so the product of the scaled lengths
(`scaledBesselLengthProd`) of the two points is at least the size parameter `S.b`. -/
lemma le_scaledBesselLengthProd_mul {γ : S.G E} {y : InfinitePlace E → 𝔰.G₁}
    (h_ne : S.besselKernel side γ y ≠ S.besselKernel .cut γ y) :
    S.b ≤ S.scaledBesselLengthProd y * S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y) := by
  by_contra h_near
  have h_eq (z : InfinitePlace E → 𝔰.G₁) (hz : ¬S.b ≤ S.scaledBesselLengthProd z)
    (v : InfinitePlace E) :
      (S.besselSystem v).besselFn .cut (z v) = (S.besselSystem v).besselFn .full (z v) := by
    by_contra h_cut
    have h_size : S.b ≤ scaledBesselLength (z v) S.b :=
      le_scaledBesselLength (by linarith [S.thousand_le_b])
        ((S.besselSystem v).isCutPair.lt_besselLength_of_ne _ h_cut)
    exact hz (h_size.trans (scaledBesselLength_le_scaledBesselLengthProd z v))
  have h_one_y : 1 ≤ S.scaledBesselLengthProd y := one_le_scaledBesselLengthProd y
  have h_one_z : 1 ≤ S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y) :=
    one_le_scaledBesselLengthProd _
  have h_left : ∀ v,
      (S.besselSystem v).besselFn .cut (y v) = (S.besselSystem v).besselFn .full (y v) :=
    h_eq y fun h ↦ h_near (h.trans (le_mul_of_one_le_right (by linarith) h_one_z))
  have h_right : ∀ v, (S.besselSystem v).besselFn .cut (((S.ratToInf γ)⁻¹ * y) v) =
      (S.besselSystem v).besselFn .full (((S.ratToInf γ)⁻¹ * y) v) :=
    h_eq _ fun h ↦ h_near (h.trans (le_mul_of_one_le_left (by linarith) h_one_y))
  -- For the full kernel this gives equality; for the cut kernel there is nothing to prove.
  cases side with
  | full => exact h_ne (by simp only [besselKernel, besselFn, h_left, h_right])
  | cut => exact h_ne rfl

section Majorant

variable {w : InfinitePlace E → 𝔰.G₁ → ℝ≥0∞} {a : InfinitePlace E → ℝ≥0∞}

/-- Let `hw` say that at each infinite place `v` the function `w v` is a decay majorant
(`IsDecayMajorant`, with constants `S.b` and `a v`) of the Bessel functions
`(S.besselSystem v).besselFn`. That is, `w v` bounds their norms times the scaled length
`max 1 (besselLength x / b ^ (6 n))` to the power `3 * r ^ 3 * f`. Here `b = S.b`, `n = ϱ + 1`, `r`
is the rank of `G₁` and `f = numInfPlaces E`. Then for every `y`, the product over `v` of the norms
`‖besselFn side (y v)‖`, times `scaledBesselLengthProd y` to the power
`r ^ 3 * f + 2 * (r ^ 3 * f)`, is at most the product over `v` of `w v (y v)`. -/
lemma pow_mul_pow_mul_prod_enorm_le
    (hw : ∀ v : InfinitePlace E,
      IsDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn (w v) (a v))
    (y : InfinitePlace E → 𝔰.G₁) :
    ENNReal.ofReal (S.scaledBesselLengthProd y) ^ (𝔰.r ^ 3 * numInfPlaces E) *
      (ENNReal.ofReal (S.scaledBesselLengthProd y) ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)) *
        ∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (y v)‖ₑ) ≤
      ∏ v : InfinitePlace E, w v (y v) := by
  have h_nonneg (v : InfinitePlace E) : 0 ≤ scaledBesselLength (y v) S.b :=
    zero_le_one.trans (one_le_scaledBesselLength ..)
  calc
    _ = ∏ v, ENNReal.ofReal (scaledBesselLength (y v) S.b ^ (3 * 𝔰.r ^ 3 * numInfPlaces E)) *
        ‖(S.besselSystem v).besselFn side (y v)‖ₑ := by
      simp only [scaledBesselLengthProd, ofReal_prod_of_nonneg fun v _ ↦ h_nonneg v,
        ofReal_pow (h_nonneg _), prod_mul_distrib, prod_pow]
      ring
    _ ≤ _ := prod_le_prod fun v _ ↦ (hw v).pow_mul_enorm_le side (y v)

/-- At each infinite place `v` let the function `w v` be a decay majorant (`IsDecayMajorant`) of the
Bessel functions: it bounds their norm times the scaled length to the power `3 * r ^ 3 * f`, where
`r` is the rank of `G₁` and `f` the number of infinite places. Then the product over the places of
the norms, times the product `scaledBesselLengthProd` of the scaled lengths to the power
`2 * (r ^ 3 * f)`, is at most the product of the `w v`. -/
lemma pow_mul_prod_enorm_le_majorant
    (hw : ∀ v : InfinitePlace E,
      IsDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn (w v) (a v))
    (y : InfinitePlace E → 𝔰.G₁) :
    ENNReal.ofReal (S.scaledBesselLengthProd y) ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)) *
      ∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (y v)‖ₑ ≤
      ∏ v : InfinitePlace E, w v (y v) := by
  refine (le_mul_of_one_le_left' (one_le_pow₀ ?_)).trans (pow_mul_pow_mul_prod_enorm_le hw y)
  exact one_le_ofReal.2 (one_le_scaledBesselLengthProd y)

/-- At each infinite place `v` let the function `w v`, bounded by the constant `a v`, be a decay
majorant (`IsDecayMajorant`) of the Bessel functions: it bounds their norm times the scaled length
to the power `3 * r ^ 3 * f`, where `r` is the rank of `G₁` and `f` the number of infinite places.
Then the product of the norms, times the product `scaledBesselLengthProd` of the scaled lengths to
the power `2 * (r ^ 3 * f)`, is at most the product of the `a v` times `scaledBesselLengthProd` to
the power `-(r ^ 3 * f)`. -/
lemma pow_mul_prod_enorm_le_bound
    (hw : ∀ v : InfinitePlace E,
      IsDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn (w v) (a v))
    (y : InfinitePlace E → 𝔰.G₁) :
    ENNReal.ofReal (S.scaledBesselLengthProd y) ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)) *
        ∏ v : InfinitePlace E, ‖(S.besselSystem v).besselFn side (y v)‖ₑ ≤
      (∏ v : InfinitePlace E, a v) *
        .ofReal ((S.scaledBesselLengthProd y)⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)) := by
  have h_pos : 0 < S.scaledBesselLengthProd y := one_pos.trans_le (one_le_scaledBesselLengthProd y)
  -- Move the power `-(r ^ 3 * f)` to the left side.
  rw [mul_comm (∏ v, a v), ofReal_pow (inv_pos.2 h_pos).le, ofReal_inv_of_pos h_pos,
    ← ENNReal.inv_pow, ← mul_le_iff_le_inv (pow_ne_zero _ (ofReal_pos.2 h_pos).ne')
      (pow_ne_top ofReal_ne_top)]
  exact (pow_mul_pow_mul_prod_enorm_le hw y).trans (prod_le_prod fun v _ ↦ (hw v).le_bound (y v))

/-- At each infinite place `v` there are a Bessel function W and its cut W♭, of bounded support
modulo the Bessel subgroup. Let the function `w v`, bounded by the constant `a v`, be a decay
majorant (`IsDecayMajorant`): it bounds the norms of W and W♭ times the scaled length
`max 1 (besselLength / b ^ (6 n))` to the power `3 * r ^ 3 * f`. Then the kernel
`W(y) ⊗ W(γ⁻¹ y)^*`, built from W or W♭ as `side` says, and the kernel built from W♭ differ by at
most `2 * b ^ (-(2 * (r ^ 3 * f)))` times the product of the `w v` at `y`, the product of the `a v`
and the product of the scaled lengths of `γ⁻¹ y` (`scaledBesselLengthProd`) to the power
`-(r ^ 3 * f)`. Here `b = S.b`, `n = ϱ + 1`, `r` is the rank of `G₁` and `f` the number of infinite
places. -/
lemma enorm_besselKernel_sub_cut_le
    (hw : ∀ v : InfinitePlace E,
      IsDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn (w v) (a v))
    (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) :
    ‖S.besselKernel side γ y - S.besselKernel .cut γ y‖ₑ ≤
      (ENNReal.ofReal (S.b ^ (2 * (𝔰.r ^ 3 * numInfPlaces E))))⁻¹ *
        (2 * ((∏ v : InfinitePlace E, w v (y v)) * ((∏ v : InfinitePlace E, a v) *
          .ofReal ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^
            (𝔰.r ^ 3 * numInfPlaces E))))) := by
  rcases eq_or_ne (S.besselKernel side γ y) (S.besselKernel .cut γ y) with h_eq | h_ne
  · simp [h_eq]
  have hb : 0 < S.b := one_pos.trans_le S.one_le_b
  set z : InfinitePlace E → 𝔰.G₁ := (S.ratToInf γ)⁻¹ * y
  let gain : ℝ≥0∞ := .ofReal (S.b ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)))
  -- The cut acts at one of the two points, so the spare powers of the scaled lengths pay for the
  -- gain.
  have h_gain : gain ≤ ENNReal.ofReal (S.scaledBesselLengthProd y) ^
    (2 * (𝔰.r ^ 3 * numInfPlaces E)) *
      ENNReal.ofReal (S.scaledBesselLengthProd z) ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)) := by
    have h_far : S.b ≤ S.scaledBesselLengthProd y * S.scaledBesselLengthProd z :=
      le_scaledBesselLengthProd_mul h_ne
    rw [← mul_pow, ← ofReal_mul (zero_le_one.trans (one_le_scaledBesselLengthProd y)),
      ← ofReal_pow (hb.le.trans h_far)]
    exact ofReal_le_ofReal (pow_le_pow_left₀ hb.le h_far _)
  have h_kernel (τ : FullOrCut) : gain * ‖S.besselKernel τ γ y‖ₑ ≤ (∏ v, w v (y v)) *
      ((∏ v, a v) * .ofReal ((S.scaledBesselLengthProd z)⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E))) := by
    grw [h_gain, enorm_besselKernel, mul_mul_mul_comm, pow_mul_prod_enorm_le_majorant hw,
      pow_mul_prod_enorm_le_bound hw]
  rw [← mul_le_iff_le_inv (by positivity) ofReal_ne_top]
  grw [enorm_sub_le, mul_add, h_kernel, h_kernel, two_mul]

end Majorant

variable [S.IsAdmissible]

/-- For 12 n³ + 500 ≤ k < r and f ≥ 1, the exponent 12 n³ r f + 1 + 400 r² f + 2 k f of the
losses in the tail bound plus the saving k³ f is at most the gain 2 r³ f. -/
lemma cut_exponent_le {n r k f : ℕ} (hk : 12 * n ^ 3 + 500 ≤ k) (hr : k + 1 ≤ r) (hf : 1 ≤ f) :
    12 * n ^ 3 * r * f + 1 + 400 * r ^ 2 * f + 2 * k * f + k ^ 3 * f ≤ 2 * (r ^ 3 * f) := by
  have h_count : 12 * n ^ 3 * r ≤ r ^ 2 := by grw [sq, show 12 * n ^ 3 ≤ r by lia]
  have h_dim : 2 * k + 1 ≤ r ^ 2 := by nlinarith
  have h_small : 402 * r ^ 2 ≤ r ^ 3 := by grw [pow_succ' r 2, show 402 ≤ r by lia]
  have h_cube : k ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left (by lia) 3
  calc
    _ ≤ (12 * n ^ 3 * r + 400 * r ^ 2 + (2 * k + 1) + k ^ 3) * f := by nlinarith
    _ ≤ 2 * r ^ 3 * f := Nat.mul_le_mul_right f (by lia)
    _ = _ := mul_assoc ..

/-- Let `E` contain a primitive 5040th root of unity, let `S` be admissible and let `T` be a set of
rational elements. Sum, over all classes `d` and all `γ ∈ T` that are terms over `(c, s, d)`
(`termsOver`), the cutoff of `d` at `γ⁻¹ y` times `A` times the product of the scaled lengths of
`γ⁻¹ y` (`scaledBesselLengthProd`) to the power `-(r ^ 3 * f)`. The sum is at most
`A * 2 b ^ (12 n ^ 3 r f)`. Here `b = S.b` is the size parameter of `S`, `f` is the number of
infinite places, `n = ϱ + 1` and `r` is the rank of the hermitian space of `G₁`. -/
lemma tsum_classCutoff_mul_const_mul_inv_pow_le [HasPrimitiveRoot5040 E]
    (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) (A : ℝ≥0∞) (y : InfinitePlace E → 𝔰.G₁) :
    ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
        (A * .ofReal ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^
          (𝔰.r ^ 3 * numInfPlaces E))) ≤
      A * .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E)) := by
  simp only [mul_left_comm _ A, ENNReal.tsum_mul_left]
  exact mul_le_mul_right (tsum_classCutoff_mul_inv_pow_le T c s y) _

/-- Let `S` be admissible and `T` a set of rational elements. At each infinite place `v` let `w v`
be a decay majorant of the Bessel functions (`IsDecayMajorant`); what is used is that `w v` is
measurable and left invariant under the unipotent group `besselU`, and that the constant `a v` times
the integral of `w v` over `𝖴 \ G₁` is at most `b ^ (400 r ^ 2)` times the dimension of the value
space. Let `d` run over all classes and `γ` over the terms of `T` over `(c, s, d)`. Then the sum of
the integrals of `β_c(y) β_d(γ⁻¹ y)` times the product of the `w v` at `y`, the product of the `a v`
and `scaledBesselLengthProd (γ⁻¹ y)` to the power `-(r ^ 3 * f)` is at most `ν * 2 b ^ (12 n ^ 3 r
f) * b ^ (400 r ^ 2 f) * card S.BesselCoord`. Here `β_c = S.classCutoff c`,
`ν = S.unipotentCovolume`, `b` is the size parameter of `S`, `f` is the number of infinite places,
`n = ϱ + 1` and `r` is the rank of `G₁`. -/
lemma tsum_lintegral_classCutoff_mul_majorant_le [HasPrimitiveRoot5040 E]
    (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL)
    {w : InfinitePlace E → 𝔰.G₁ → ℝ≥0∞} {a : InfinitePlace E → ℝ≥0∞}
    (hw : ∀ v : InfinitePlace E,
      IsDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn (w v) (a v)) :
    ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), ∫⁻ y : InfinitePlace E → 𝔰.G₁,
        S.classCutoff c y * S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
          ((∏ v : InfinitePlace E, w v (y v)) * ((∏ v : InfinitePlace E, a v) * .ofReal
            ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)))) ≤
      .ofReal S.unipotentCovolume * .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E)) *
        (.ofReal (S.b ^ (400 * 𝔰.r ^ 2)) ^ numInfPlaces E * card S.BesselCoord) := by
  -- Multiply the sum over the terms by `β_c * ∏ v, w v`, integrate, and unfold over `besselU`.
  let countBound : ℝ≥0∞ := .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E))
  have hw_meas (v : InfinitePlace E) : Measurable (w v) := (hw v).measurable
  have hw_inv (v : InfinitePlace E) : besselU.FixesLeft (w v) :=
    fun u hu ↦ (hw v).fixesLeft u (mem_partialUnitriangularGroup_of_mem_besselU hu)
  have h_size : Measurable S.scaledBesselLengthProd := by
    fun_prop [scaledBesselLengthProd, scaledBesselLength]
  calc
    _ = ∫⁻ y, S.classCutoff c y * (∏ v, w v (y v)) * ∑' (d : S.Classes)
        (γ : ↥(T ∩ S.termsOver c s d)), S.classCutoff d ((S.ratToInf γ)⁻¹ * y) * ((∏ v, a v) *
          .ofReal ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^
            (𝔰.r ^ 3 * numInfPlaces E))) := by
      simp (disch := fun_prop) only [← ENNReal.tsum_mul_left, lintegral_tsum,
        mul_mul_mul_comm _ _ (classCutoff ..)]
    _ ≤ ∫⁻ y, S.classCutoff c y * (∏ v, w v (y v)) * ((∏ v, a v) * countBound) := by
      grw [tsum_classCutoff_mul_const_mul_inv_pow_le]
    _ = .ofReal S.unipotentCovolume * countBound * ∏ v, a v * ∫⁻ y, w v y ∂besselQuotMeasure := by
      rw [lintegral_mul_const _ (by fun_prop), lintegral_classCutoff_mul_prod hw_meas hw_inv,
        mul_comm _ countBound, mul_mul_mul_comm, mul_comm (univ.prod _), ← prod_mul_distrib]
    _ ≤ _ := by
      grw [prod_le_prod fun v _ ↦ (hw v).bound_mul_lintegral_le]
      simp [countBound, prod_mul_distrib, Fintype.card_pi]

/-- For admissible `S`, twice the product of `ν`, `2 b ^ (12 n ^ 3 r f)`, `b ^ (400 r ^ 2 f)` and
the number `card S.BesselCoord` of Bessel coordinates, divided by `b ^ (2 r ^ 3 f)`, is at most
`ν b ^ (-k³ f) / 2`. Here `b` is the size parameter of `S`, `f` the number of infinite places,
`ν = S.unipotentCovolume`, `k = 𝔰.k`, `n = ϱ + 1` and `r` is the rank of `G₁`. -/
lemma inv_pow_mul_unipotentCovolume_mul_card_le :
    (ENNReal.ofReal (S.b ^ (2 * (𝔰.r ^ 3 * numInfPlaces E))))⁻¹ * 2 *
      (.ofReal S.unipotentCovolume * .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E)) *
        (.ofReal (S.b ^ (400 * 𝔰.r ^ 2)) ^ numInfPlaces E * card S.BesselCoord)) ≤
      .ofReal (S.unipotentCovolume * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ / 2) := by
  have hν : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  have hb : 1 ≤ S.b := S.one_le_b
  have hk : 12 * 𝔰.n ^ 3 + 500 ≤ 𝔰.k := by
    have h_large : 1000 * (2 * 𝔰.ϱ + 2) ^ 3 ≤ 𝔰.k := S.pow_le_k.trans' (by gcongr; simp)
    rw [show 2 * 𝔰.ϱ + 2 = 2 * 𝔰.n by ring, mul_pow] at h_large
    linarith [Nat.one_le_pow 3 𝔰.n 𝔰.ϱ.succ_pos]
  have h_rank : 𝔰.k + 1 ≤ 𝔰.r := by simp +arith
  have h_pow : S.b * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E) *
      (S.b ^ (400 * 𝔰.r ^ 2)) ^ numInfPlaces E * S.b ^ (2 * 𝔰.k * numInfPlaces E) *
        S.b ^ (𝔰.k ^ 3 * numInfPlaces E) ≤ S.b ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)) := by
    simp only [← pow_mul, ← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ hb (cut_exponent_le hk h_rank Fintype.card_pos)
  rw [le_ofReal_iff_toReal_le (by finiteness) (by positivity)]
  -- Clear the denominators and cancel `unipotentCovolume`; the constant `8` is at most `b`, and the
  -- number of coordinates is at most `b ^ (2 k f)`.
  simp (disch := positivity) only [toReal_mul, toReal_inv, toReal_pow, toReal_ofReal,
    toReal_ofNat, toReal_natCast, fieldLe]
  change (2 : ℝ) ^ 3 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E) *
      (S.b ^ (400 * 𝔰.r ^ 2)) ^ numInfPlaces E * (card S.BesselCoord : ℝ) *
        S.b ^ (𝔰.k ^ 3 * numInfPlaces E) ≤ S.b ^ (2 * (𝔰.r ^ 3 * numInfPlaces E))
  have h_card : (card S.BesselCoord : ℝ) ≤ S.b ^ (2 * 𝔰.k * numInfPlaces E) :=
    IsAdmissible.card_besselCoord_le
  grw [h_card, show (2 : ℝ) ^ 3 ≤ S.b by linarith [S.thousand_le_b]]
  exact h_pow

/-! ### Convergence and the tail bound -/

/-! At each place the Bessel functions lie below an invariant majorant `w v`, bounded by a constant
`a v`, with the power `3 i` of the scaled length to spare, `i = r ^ 3 f`. At `γ⁻¹ y` the power `i`
makes the sum over `γ` converge; at `y` we unfold `classCutoff c` and integrate `w`. The power `2 i`
that is left at both points gains `b ^ (-2 i)` where the cut acts, and this beats all the losses. -/

omit [S.IsAdmissible] in
/-- A power of the product of the scaled lengths is at least `1`, so it may be inserted as a
factor. -/
lemma le_scaledBesselLengthProd_pow_mul (y : InfinitePlace E → 𝔰.G₁) (i : ℕ) (x : ℝ≥0∞) :
    x ≤ ENNReal.ofReal (S.scaledBesselLengthProd y) ^ i * x :=
  le_mul_of_one_le_left' (one_le_pow₀ (one_le_ofReal.2 (one_le_scaledBesselLengthProd y)))

variable [HasPrimitiveRoot5040 E]

/-- Let the CM field `E` contain a primitive 5040th root of unity, and let the data `S` satisfy the
standing hypotheses `IsAdmissible`. Let `d` run over all classes and `γ` over the elements of `T`
that are terms over `(c, s, d)`. Then the sum of `β_d(γ⁻¹ y) ∏_v ‖W_v((γ⁻¹ y)_v)‖` is at most a
finite constant `C` that does not depend on the point `y` of G_∞, the product of one copy of `G₁`
for each infinite place `v`. -/
theorem exists_tsum_classCutoff_mul_prod_enorm_le {E : Type} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : Filling E 𝔰} {side : FullOrCut} [S.IsAdmissible]
    (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) :
    ∃ C : NNReal, ∀ y : InfinitePlace E → 𝔰.G₁,
      ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)),
          S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
            ∏ v : InfinitePlace E,
              ‖(S.besselSystem v).besselFn side (((S.ratToInf γ)⁻¹ * y) v)‖ₑ ≤
        C := by
  -- The Bessel functions decay in the scaled lengths, and this decay makes the sum converge.
  have h_majorant (v : InfinitePlace E) : ∃ (w : 𝔰.G₁ → ℝ≥0∞) (a : ℝ≥0∞),
      IsDecayMajorant S.b (numInfPlaces E) (S.besselSystem v).besselFn w a :=
    (S.besselSystem v).isCutPair.exists_majorant
  choose w a hw using h_majorant
  have h_decay (z : InfinitePlace E → 𝔰.G₁) : ∏ v, ‖(S.besselSystem v).besselFn side (z v)‖ₑ ≤
      (∏ v, a v) * .ofReal ((S.scaledBesselLengthProd z)⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)) :=
    (le_scaledBesselLengthProd_pow_mul z _ _).trans (pow_mul_prod_enorm_le_bound hw z)
  let bound : ℝ≥0∞ :=
    (∏ v, a v) * .ofReal (2 * S.b ^ (12 * 𝔰.n ^ 3 * 𝔰.r * numInfPlaces E))
  have h_bound_fin : bound ≠ ∞ :=
    mul_ne_top (prod_ne_top fun v _ ↦ (hw v).bound_ne_top) ofReal_ne_top
  refine ⟨bound.toNNReal, fun y ↦ ?_⟩
  -- The application of `tsum_classCutoff_mul_const_mul_inv_pow_le` is kept out of a `calc` step: with
  -- a concrete left-hand side in the expected type the elaboration of its implicit arguments
  -- diverges (`timeout at whnf`).
  rw [coe_toNNReal h_bound_fin]
  refine le_trans ?_ (tsum_classCutoff_mul_const_mul_inv_pow_le T c s (∏ v, a v) y)
  grw [h_decay]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `S` be admissible, and let `γ` run over the elements of `T` that are terms over `(c, s, d)`,
for all classes `d`. The sum of the integrals `∫ β_c(y) β_d(γ⁻¹ y) ‖W(y) ⊗ W(γ⁻¹ y)^*‖ dy`
(`amplitudeMajorant`) is finite. -/
theorem tsum_amplitudeMajorant_lt_top (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) :
    ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), S.amplitudeMajorant side c d γ < ∞ := by
  choose w a hw using fun v : InfinitePlace E ↦ (S.besselSystem v).isCutPair.exists_majorant
  have h_majorant (y : InfinitePlace E → 𝔰.G₁) :
      ∏ v, ‖(S.besselSystem v).besselFn side (y v)‖ₑ ≤ ∏ v, w v (y v) :=
    (le_scaledBesselLengthProd_pow_mul y _ _).trans (pow_mul_prod_enorm_le_majorant hw y)
  have h_decay (z : InfinitePlace E → 𝔰.G₁) : ∏ v, ‖(S.besselSystem v).besselFn side (z v)‖ₑ ≤
      (∏ v, a v) * .ofReal ((S.scaledBesselLengthProd z)⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)) :=
    (le_scaledBesselLengthProd_pow_mul z _ _).trans (pow_mul_prod_enorm_le_bound hw z)
  -- As above, `tsum_lintegral_classCutoff_mul_majorant_le` is applied with a metavariable as the
  -- left-hand side of the expected type.
  refine lt_of_le_of_lt (le_trans ?_ (tsum_lintegral_classCutoff_mul_majorant_le T c s hw)) ?_
  · simp_rw [amplitudeMajorant, enorm_besselKernel]
    grw [h_majorant, h_decay]
  · finiteness

/-- Let `S` be admissible, let `d` run over all classes and `γ` over the elements of `T` that are
terms over `(c, s, d)`. The kernel `besselKernel side γ y` is `W(y) ⊗ W(γ⁻¹ y)^*`. The sum of the
integrals of `β_c(y) β_d(γ⁻¹ y)` times the norm of the difference between this kernel and the one
built from the cut function is at most `ν b ^ (-k³ f) / 2`. Here `ν = S.unipotentCovolume`,
`β_d = S.classCutoff d`, `k + 1` is the size of the middle block of the basis (`k = 𝔰.k`), `f` is
the number of infinite places and `b` is the size parameter of `S`. -/
theorem tsum_lintegral_enorm_besselKernel_sub_cut_le (T : Set (S.G E)) (c : S.Classes)
    (s : S.ResidueGL) :
    ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)),
      ∫⁻ y : InfinitePlace E → 𝔰.G₁, S.classCutoff c y * S.classCutoff d ((S.ratToInf γ)⁻¹ * y) *
        ‖S.besselKernel side γ y - S.besselKernel .cut γ y‖ₑ ≤
      .ofReal (S.unipotentCovolume * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ / 2) := by
  choose w a hw using fun v : InfinitePlace E ↦ (S.besselSystem v).isCutPair.exists_majorant
  let gain : ℝ≥0∞ := .ofReal (S.b ^ (2 * (𝔰.r ^ 3 * numInfPlaces E)))
  have hb : 1 ≤ S.b := S.one_le_b
  have h_gain_fin : gain⁻¹ ≠ ∞ := inv_ne_top.2 (by positivity)
  let majorant (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) : ℝ≥0∞ :=
    (∏ v, w v (y v)) * ((∏ v, a v) * .ofReal
      ((S.scaledBesselLengthProd ((S.ratToInf γ)⁻¹ * y))⁻¹ ^ (𝔰.r ^ 3 * numInfPlaces E)))
  calc
    _ ≤ ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)), ∫⁻ y, S.classCutoff c y *
          S.classCutoff d ((S.ratToInf γ)⁻¹ * y) * (gain⁻¹ * (2 * majorant γ y)) := by
      grw [enorm_besselKernel_sub_cut_le hw]
    _ = gain⁻¹ * 2 * ∑' (d : S.Classes) (γ : ↥(T ∩ S.termsOver c s d)),
          ∫⁻ y, S.classCutoff c y * S.classCutoff d ((S.ratToInf γ)⁻¹ * y) * majorant γ y := by
      simp (disch := finiteness) only [← mul_assoc gain⁻¹, mul_left_comm _ (gain⁻¹ * _),
        lintegral_const_mul', ENNReal.tsum_mul_left]
    _ ≤ _ := (mul_le_mul_right (tsum_lintegral_classCutoff_mul_majorant_le T c s hw) _).trans
      inv_pow_mul_unipotentCovolume_mul_card_le

/-- For admissible `S`, the amplitudes of the elements of `T` over `(c, s, c')` are summable. -/
lemma summable_amplitude (T : Set (S.G E)) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    Summable fun γ : ↥(T ∩ S.termsOver c s c') ↦ S.amplitude side c c' γ := by
  refine .of_enorm (ne_of_lt ?_)
  grw [enorm_amplitude_le]
  exact (ENNReal.le_tsum c').trans_lt (tsum_amplitudeMajorant_lt_top T c s)

variable {T : Set (S.G E)}

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
/-- If `σ` is a term over `(c, t, c₁)` and `σ'` one over `(c', t', c₁')`, then `γ` is a term over
`(c₁, s, c₁')` if and only if `σ γ σ'⁻¹` is one over `(c, t s t'⁻¹, c')`. -/
lemma mem_termsOver_iff_mul_mul_inv_mem {c c₁ c' c₁' : S.Classes} {t t' s : S.ResidueGL}
    {σ σ' γ : S.G E} (hσ_over : σ ∈ S.termsOver c t c₁) (hσ'_over : σ' ∈ S.termsOver c' t' c₁') :
    γ ∈ S.termsOver c₁ s c₁' ↔ σ * γ * σ'⁻¹ ∈ S.termsOver c (t * s * t'⁻¹) c' :=
  ⟨fun hγ ↦ termsOver.mul (termsOver.mul hσ_over hγ) (termsOver.inv hσ'_over),
    fun hγ ↦ by simpa [mul_assoc] using
      termsOver.mul (termsOver.mul (termsOver.inv hσ_over) hγ) hσ'_over⟩

/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. Let `σ` be a
rational isometry of the form with middle Gram matrix `S.ratMiddle E`. Assume that `σ` lies in the
Bessel subgroup `besselS`, generated by the unipotent group `besselU` and U(X₀), and is a term over
`(c, t, c₁)` (`termsOver`). Then `y ↦ S.classCutoff c (σ y)` has orbit sums `1` under
`S.classUnipotent c₁`, the rational points `u` of `besselU` with h_c₁⁻¹ u h_c₁ in the principal
congruence subgroup of level `S.M`. -/
lemma tsum_classCutoff_ratToInf_mul_eq_one {c c₁ : S.Classes} {t : S.ResidueGL}
    {σ : (S.ratMiddle E).G} (hσ : σ ∈ (S.ratMiddle E).besselS) (hσ_over : σ ∈ S.termsOver c t c₁)
    (y : InfinitePlace E → 𝔰.G₁) :
    ∑' u : S.classUnipotent c₁, S.classCutoff c (S.ratToInf σ * (S.ratToInf u * y)) = 1 := by
  -- Conjugation by `σ` carries `S.classUnipotent c₁` onto `S.classUnipotent c`.
  have conj_mem (γ : (S.ratMiddle E).G) :
      γ ∈ S.classUnipotent c₁ ↔ MulAut.conj σ γ ∈ S.classUnipotent c := by
    refine ((besselS_le_normalizer_besselU hσ γ).and
      (mem_termsOver_iff_mul_mul_inv_mem (s := 1) hσ_over hσ_over)).trans ?_
    simp only [MulAut.conj_apply, mul_one, mul_inv_cancel, mul_assoc]
    rfl
  simpa [mul_assoc] using (((MulAut.conj σ).subtypeEquiv conj_mem).tsum_eq _).trans
    (tsum_classCutoff_eq_one c (S.ratToInf σ * y))

/-- For admissible `S`, every class `c` and archimedean point `x`, the integral of `u ↦ β_c(u x)`,
`β_c = S.classCutoff c`, read as a complex function, over the product of the groups `besselU` is
`S.unipotentCovolume`. -/
lemma integral_classCutoff_eq_unipotentCovolume (c : S.Classes) (x : InfinitePlace E → 𝔰.G₁) :
    ∫ u : InfinitePlace E → besselU (T := 𝔰.middleGram (1 : ℂ)),
      ((S.classCutoff c fun v : InfinitePlace E ↦ u v * x v).toReal : ℂ)
        ∂(.pi fun _ : InfinitePlace E ↦ 𝔰.besselHaar) = S.unipotentCovolume := by
  rw [integral_complex_ofReal, integral_toReal (Measurable.aemeasurable (by fun_prop))
      (ae_lt_top (by fun_prop) (by simp [lintegral_classCutoff_eq_unipotentCovolume])),
    lintegral_classCutoff_eq_unipotentCovolume, toReal_ofReal S.unipotentCovolume_pos.le]

/-! ### Change of weight and moving blocks -/

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
/-- Let `S` be a filling of shape `𝔰` over the CM field `E`. For stable `T`, the set of terms of `T`
over `(c, s, c')` is stable under `γ ↦ u γ u'⁻¹` for `u` in `S.classUnipotent c` and `u'` in
`S.classUnipotent c'`. -/
lemma mul_mul_inv_mem_inter_termsOver (hT : S.IsStable T) {c : S.Classes} {s : S.ResidueGL}
    {c' : S.Classes} (u : S.classUnipotent c) (u' : S.classUnipotent c') {γ : S.G E}
    (hγ_mem : γ ∈ T ∩ S.termsOver c s c') : u.1 * γ * u'.1⁻¹ ∈ T ∩ S.termsOver c s c' := by
  obtain ⟨hu, hu_over⟩ := u.2
  obtain ⟨hu', hu'_over⟩ := (u'⁻¹).2
  exact ⟨by simpa using (hT u.1⁻¹ (inv_mem hu) u'.1⁻¹ hu' γ).2 hγ_mem.1,
    by simpa [mul_assoc] using termsOver.mul (termsOver.mul hu_over hγ_mem.2) hu'_over⟩

/-- Let the group `H`, with an s-finite inversion invariant measure `η`, act measurably on `Z` and
preserve the s-finite measure `μ`. A cutoff (`IsCutoff η β`) is a measurable `β : Z → [0, ∞]` with
`∫ β (u • p) dη(u) = 1` for every `p`. Two cutoffs `β`, `β'` give every invariant measurable `F` the
same integral: `∫ β F dμ = ∫ β' F dμ`. -/
lemma lintegral_mul_eq_of_isCutoff {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z] [Group H]
    [MulAction H Z] [MeasurableInv H] [MeasurableSMul₂ H Z] {η : Measure H} [SFinite η]
    [IsInvInvariant η] {μ : Measure Z} [SFinite μ] [SMulInvariantMeasure H Z μ] {β β' F : Z → ℝ≥0∞}
    (hβ : IsCutoff η β) (hβ' : IsCutoff η β') (hF : Measurable F)
    (h_inv : ∀ (u : H) (p : Z), F (u • p) = F p) :
    ∫⁻ p : Z, β p * F p ∂μ = ∫⁻ p : Z, β' p * F p ∂μ := by
  -- Under both weighted measures `F` has the law it has on the quotient.
  simpa [lintegral_withDensity_eq_lintegral_mul μ hβ.1 hF,
    lintegral_withDensity_eq_lintegral_mul μ hβ'.1 hF] using
    ((identDistrib_orbitMeasure (μ := μ) hβ hF h_inv).symm.trans
      (identDistrib_orbitMeasure hβ' hF h_inv)).lintegral_eq

/-- Let `S` be admissible and `T` stable. Let `X` be the set of `γ ∈ T` with h_c⁻¹ γ h_c' integral
of reduction `s` (`termsOver`). Let `φ γ y ∈ [0, ∞]` be measurable in `y` with sum `1` on each orbit
`(u γ u'⁻¹, u y)`, `γ ∈ X`, of `classUnipotent c × classUnipotent c'`; the first factor is the group
of rational `u` in `besselU` with h_c⁻¹ u h_c in the principal congruence subgroup of level `S.M`.
Then (a) the integrals `∫ φ γ y • besselKernel side γ y dy`, `γ ∈ X`, sum to the block; (b) each
integrand is integrable; (c) `∑_γ ∫ φ ‖kernel - cut kernel‖` is at most `ν b ^ (-k³ f) / 2`. Here
`ν = S.unipotentCovolume`, `b` is the size parameter of `S`, `k + 1` is the size of the middle block
of the basis (`k = 𝔰.k`) and `f` is the number of infinite places. -/
lemma hasSum_amplitudeSum_of_cutoff (hT : S.IsStable T) (c : S.Classes) (s : S.ResidueGL)
    (c' : S.Classes) (φ : S.G E → (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞)
    (h_sum : ∀ γ ∈ T ∩ S.termsOver c s c', ∀ y : InfinitePlace E → 𝔰.G₁,
      ∑' u : S.classUnipotent c × S.classUnipotent c', φ (u.1 * γ * u.2⁻¹) (S.ratToInf u.1 * y) = 1)
    (hφ_meas : ∀ γ : S.G E, Measurable (φ γ)) :
    -- (a)
    HasSum (fun γ : ↥(T ∩ S.termsOver c s c') ↦
        ∫ y : InfinitePlace E → 𝔰.G₁, (φ γ y).toReal • S.besselKernel side γ y)
      (S.amplitudeSum side T c s c') ∧
    -- (b)
    (∀ γ : ↥(T ∩ S.termsOver c s c'),
      Integrable fun y : InfinitePlace E → 𝔰.G₁ ↦ (φ γ y).toReal • S.besselKernel side γ y) ∧
    -- (c)
    ∑' γ : ↥(T ∩ S.termsOver c s c'), ∫⁻ y : InfinitePlace E → 𝔰.G₁,
      φ γ y * ‖S.besselKernel side γ y - S.besselKernel .cut γ y‖ₑ ≤
      .ofReal (S.unipotentCovolume * (S.b ^ (𝔰.k ^ 3 * numInfPlaces E))⁻¹ / 2) := by
  -- `Δ = S.classUnipotent c × S.classUnipotent c'` acts on pairs `(γ, y)` by `(u γ u'⁻¹, u y)`,
  -- keeping the measure `ρ` and the kernel. Both `β₀ = β_c β_c'` and `φ` are cutoffs for this
  -- action, so they give an invariant function the same integral; the convergence and the tail
  -- bound for `β₀` pass to `φ`.
  let X : Set (S.G E) := T ∩ S.termsOver c s c'
  let Δ : Type := S.classUnipotent c × S.classUnipotent c'
  let Y : Type := InfinitePlace E → 𝔰.G₁
  let : MeasurableSpace (S.G E) := ⊤
  let : MulAction Δ X :=
    { smul u γ := ⟨u.1 * γ * u.2⁻¹, mul_mul_inv_mem_inter_termsOver hT u.1 u.2 γ.2⟩
      one_smul := by simp [HSMul.hSMul, Δ]
      mul_smul := by simp [HSMul.hSMul, Δ, mul_assoc] }
  -- The first component of `u` acts on `y` by left translation.
  let action : MulAction Δ Y := .compHom _ ((S.ratToInf.domRestrict _).comp (.fst _ _))
  let : SMul Δ Y := action.toSMul
  let ρ : Measure (X × Y) := Measure.count.prod volume
  have preserving (u : Δ) : MeasurePreserving (u • ·) ρ ρ :=
    (measurePreserving_count (MulAction.toPerm u)).prod (measurePreserving_mul_left ..)
  have : MeasurableSMul₂ Δ (X × Y) :=
    ⟨measurable_from_prod_countable_right fun u ↦ (preserving u).measurable⟩
  have : SMulInvariantMeasure Δ (X × Y) ρ :=
    ((smulInvariantMeasure_tfae Δ ρ).out 7 1).1 preserving
  let kernel (τ : FullOrCut) (p : X × Y) : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) :=
    S.besselKernel τ p.1 p.2
  have kernel_smul (τ : FullOrCut) (u : Δ) (p : X × Y) : kernel τ (u • p) = kernel τ p := by
    simp +zetaDelta [besselKernel, HSMul.hSMul, besselFn_mul_of_mem_classUnipotent, mul_assoc,
      SMul.smul]
  have kernel_meas (τ : FullOrCut) : Measurable (kernel τ) := by fun_prop [besselKernel]
  let β₀ (p : X × Y) : ℝ≥0∞ := S.classCutoff c p.2 * S.classCutoff c' ((S.ratToInf p.1)⁻¹ * p.2)
  have β₀_cutoff : IsCutoff (count : Measure Δ) β₀ := by
    refine ⟨by fun_prop, fun p ↦ ?_⟩
    simp +zetaDelta [HSMul.hSMul, tsum_classCutoff_eq_one, mul_assoc, lintegral_count,
      ENNReal.tsum_prod', ENNReal.tsum_mul_left, SMul.smul]
  have φ_cutoff : IsCutoff (count : Measure Δ) fun p : X × Y ↦ φ p.1 p.2 :=
    ⟨measurable_from_prod_countable_right fun γ ↦ hφ_meas γ,
      fun p ↦ (lintegral_count _).trans (h_sum p.1 p.1.2 p.2)⟩
  -- The integral of an invariant `F` against any cutoff is at most the sum of integrals for `β₀`.
  have lintegral_le {β F : X × Y → ℝ≥0∞} (hβ : IsCutoff (count : Measure Δ) β)
      (hF : Measurable F) (h_inv : ∀ (u : Δ) (p : X × Y), F (u • p) = F p) :
      ∫⁻ p, β p * F p ∂ρ ≤ ∑' γ : X, ∫⁻ y, β₀ (γ, y) * F (γ, y) :=
    (lintegral_mul_eq_of_isCutoff hβ β₀_cutoff hF h_inv).le.trans
      ((lintegral_prod_le _).trans_eq (lintegral_count _))
  have integrable {β : X × Y → ℝ≥0∞} (hβ : IsCutoff (count : Measure Δ) β) :
      Integrable (fun p ↦ (β p).toReal • kernel side p) ρ :=
    integrable_toReal_smul hβ.1 (kernel_meas side).aestronglyMeasurable
      ((lintegral_le hβ (kernel_meas side).enorm (by simp [kernel_smul])).trans_lt
        ((ENNReal.le_tsum c').trans_lt (tsum_amplitudeMajorant_lt_top T c s)))
  -- Fubini: for every cutoff the integrals over `y` sum to that of the kernel over the quotient.
  have hasSum {β : X × Y → ℝ≥0∞} (hβ : IsCutoff (count : Measure Δ) β) :
      HasSum (fun γ : X ↦ ∫ y, (β (γ, y)).toReal • S.besselKernel side γ y)
        (∫ p, kernel side p ∂orbitMeasure (count : Measure Δ) ρ) := by
    rw [hβ.integral_orbitMeasure (kernel_smul side) (kernel_meas side),
      integral_prod _ (integrable hβ)]
    exact (hasSum_integral_measure (integrable hβ).integral_prod_left).congr_fun
      (by simp [kernel, Y])
  have block_eq :
      S.amplitudeSum side T c s c' = ∫ p, kernel side p ∂orbitMeasure (count : Measure Δ) ρ :=
    (hasSum β₀_cutoff).tsum_eq
  refine ⟨by simpa only [block_eq] using hasSum φ_cutoff,
    ae_count_iff.1 (integrable φ_cutoff).prod_right_ae, ?_⟩
  have diff_meas : Measurable fun p ↦ ‖kernel side p - kernel .cut p‖ₑ := by fun_prop
  calc
    _ = ∫⁻ p, φ p.1 p.2 * ‖kernel side p - kernel .cut p‖ₑ ∂ρ :=
      ((lintegral_prod _ (φ_cutoff.1.mul diff_meas).aemeasurable).trans (lintegral_count _)).symm
    _ ≤ ∑' γ : X, ∫⁻ y, β₀ (γ, y) * ‖kernel side (γ, y) - kernel .cut (γ, y)‖ₑ :=
      lintegral_le φ_cutoff diff_meas (by simp [kernel_smul])
    _ ≤ _ := (ENNReal.le_tsum c').trans (tsum_lintegral_enorm_besselKernel_sub_cut_le T c s)

/-- Moving a block. Let `S` be admissible and `T` stable. Let `σ` over `(c, t, c₁)` and `σ'` over
`(c', t', c₁')` be rational elements (`(S.ratMiddle E).G` is the group `S.G E`) of the Bessel
subgroup `besselS`. Suppose that `γ ∈ T ↔ σ γ σ'⁻¹ ∈ T`. If a continuous linear map `L` takes the
kernel at `(γ, y)` to the kernel at `(σ γ σ'⁻¹, σ y)`, then `L` takes the block over `(c₁, s, c₁')`
to that over `(c, t s t'⁻¹, c')`. -/
lemma amplitudeSum_mul_mul_inv (hT : S.IsStable T) {c : S.Classes} {t : S.ResidueGL}
    {c₁ : S.Classes} {σ : (S.ratMiddle E).G} {c' : S.Classes} {t' : S.ResidueGL} {c₁' : S.Classes}
    {σ' : (S.ratMiddle E).G} (hσ : σ ∈ besselS) (hσ_over : σ ∈ S.termsOver c t c₁)
    (hσ' : σ' ∈ besselS) (hσ'_over : σ' ∈ S.termsOver c' t' c₁')
    (hT_iff : ∀ γ : S.G E, γ ∈ T ↔ σ * γ * σ'⁻¹ ∈ T)
    (L : EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord) →L[ℂ]
      EuclideanSpace ℂ (S.BesselCoord × S.BesselCoord))
    (hL : ∀ (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁),
      S.besselKernel side (σ * γ * σ'⁻¹) (S.ratToInf σ * y) = L (S.besselKernel side γ y))
    (s : S.ResidueGL) :
    S.amplitudeSum side T c (t * s * t'⁻¹) c' = L (S.amplitudeSum side T c₁ s c₁') := by
  -- The weight `β_c(σ y) β_c'(σ' γ⁻¹ y)` has orbit sums `1`, so
  -- `hasSum_amplitudeSum_of_cutoff` computes the right side with it; then substitute
  -- `γ ↦ σ γ σ'⁻¹` and `y ↦ σ y`.
  let φ (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) : ℝ≥0∞ :=
    S.classCutoff c (S.ratToInf σ * y) * S.classCutoff c' (S.ratToInf σ' * ((S.ratToInf γ)⁻¹ * y))
  -- The orbit sums of `φ` are products of those of the two translated cutoffs, hence `1`.
  have φ_sum (γ : S.G E) (y : InfinitePlace E → 𝔰.G₁) :
      ∑' u : S.classUnipotent c₁ × S.classUnipotent c₁',
        φ (u.1 * γ * u.2⁻¹) (S.ratToInf u.1 * y) = 1 := by
    simp [φ, tsum_classCutoff_ratToInf_mul_eq_one hσ hσ_over,
      tsum_classCutoff_ratToInf_mul_eq_one hσ' hσ'_over,
      mul_assoc, ENNReal.tsum_prod', ENNReal.tsum_mul_left]
  have φ_meas (γ : S.G E) : Measurable (φ γ) := by fun_prop
  obtain ⟨hasSum, integrable, -⟩ :=
    hasSum_amplitudeSum_of_cutoff (side := side) hT c₁ s c₁' φ (fun γ _ ↦ φ_sum γ) φ_meas
  let move : ↥(T ∩ S.termsOver c₁ s c₁') ≃ ↥(T ∩ S.termsOver c (t * s * t'⁻¹) c') :=
    ((Equiv.mulLeft σ).trans (.mulRight σ'⁻¹)).subtypeEquiv fun γ ↦
      (hT_iff γ).and (mem_termsOver_iff_mul_mul_inv_mem hσ_over hσ'_over)
  refine (move.hasSum_iff.1 ((hasSum.mapL L).congr_fun fun γ ↦ ?_)).tsum_eq
  change S.amplitude side c c' (σ * γ * σ'⁻¹) = L (∫ y, (φ γ y).toReal • S.besselKernel side γ y)
  rw [← L.integral_comp_comm (integrable γ), amplitude,
    ← integral_mul_left_eq_self _ (S.ratToInf σ)]
  simp [φ, ← hL, mul_assoc]

/-- Let `S` be admissible and `T` stable (`IsStable`), and let `side` choose the full or the cut
Bessel function. Let `u`, `u'` in `besselU` be integral finite adelic elements
(`latticeStabilizer`), with reductions `ū`, `ū'` modulo the chosen places (`S.reduction`). Then the
block at `ū s ū'⁻¹` is `ψ(u)⁻¹ ψ(u')` times the block at `s`. Here `ψ = S.unipotentChar` is the
additive character `S.selfDualChar` at the sum of the entries just above the diagonal on the frame
(`simpleRootSum`), divided by the level `S.M`. -/
lemma amplitudeSum_besselU_mul (hT : S.IsStable T) {u u' : S.latticeStabilizer}
    (hu : u.1 ∈ besselU) (hu' : u'.1 ∈ besselU) (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes) :
    S.amplitudeSum side T c (S.reduction u * s * (S.reduction u')⁻¹) c' =
      ((S.unipotentChar u)⁻¹ * S.unipotentChar u') • S.amplitudeSum side T c s c' := by
  -- Approximate `u`, `u'` modulo `S.principalLevel` by rational `x`, `x'` in `besselU` with the
  -- same character; they lie over `(c, ū, c)` and `(c', ū', c')`. Move the block by them.
  obtain ⟨x, hx, ⟨k, hk⟩, hψ⟩ := exists_rat_approx_unipotentChar_eq c hu
  obtain ⟨x', hx', ⟨k', hk'⟩, hψ'⟩ := exists_rat_approx_unipotentChar_eq c' hu'
  -- `h_c⁻¹ x h_c` is `u` times an element of the kernel of the reduction, and likewise for `x'`.
  have hx_over : x ∈ S.termsOver c (S.reduction u) c := ⟨u * k, by simp_all⟩
  have hx'_over : x' ∈ S.termsOver c' (S.reduction u') c' := ⟨u' * k', by simp_all⟩
  -- The kernel changes by the scalar `ψ(x)⁻¹ ψ(x')`, and so does the block.
  simpa [hψ, hψ'] using amplitudeSum_mul_mul_inv hT
    (mem_partialUnitriangularGroup_of_mem_besselU hx) hx_over
    (mem_partialUnitriangularGroup_of_mem_besselU hx') hx'_over
    (fun γ ↦ (hT x⁻¹ (inv_mem hx) _ (inv_mem hx') γ).symm) (.lsmul ℂ ℂ _)
    (besselKernel_besselU_mul hx hx') s

/-- Let `S` be admissible. If `T` is stable (`S.IsStable T`) and `s` does not agree, that is
`unipotentChar u ≠ unipotentChar u'` for some integral unipotent `u`, `u'` whose reductions satisfy
`ū s = s ū'`, then the amplitude sum `S.amplitudeSum side T c s c'` of the elements of `T` over
`(c, s, c')` vanishes. -/
lemma amplitudeSum_eq_zero_of_not_agrees (c : S.Classes) (s : S.ResidueGL) (c' : S.Classes)
    (hT : S.IsStable T) (hs : ¬S.Agrees s) :
    S.amplitudeSum side T c s c' = 0 := by
  -- For `ū s = s ū'`, `amplitudeSum_besselU_mul` multiplies the block at `s` by `ψ(u)⁻¹ ψ(u')`
  -- without changing it; a nonzero block forces this scalar to be `1`.
  by_contra h_ne
  refine hs fun u u' hu hu' huu' ↦ eq_of_inv_mul_eq_one (smul_left_injective ℂ h_ne ?_)
  simp [← amplitudeSum_besselU_mul hT hu hu', huu']

end GeneralBlocks

/-! ### The identity block -/

open scoped Classical in
/-- Let `E` contain a primitive 5040th root of unity and let `S` be admissible. Let `c`, `c'` be
classes, and let `i`, `j` be tuples of one coordinate index of the Bessel function at each infinite
place (`BesselCoord`). Sum, over the rational points `γ` of the Bessel subgroup `besselS` with h_c⁻¹
γ h_c' integral of reduction `1` (`termsOver`), the integrals
`∫ β_c(y) β_c'(γ⁻¹ y) W(y) ⊗ W(γ⁻¹ y)^* dy`, with `W` the full Bessel function and
`β_c = S.classCutoff c`. The `(i, j)` entry of this sum (`amplitudeSum`) is `S.unipotentCovolume`,
the covolume of `S.classUnipotent c` in the real unipotent group, if `c = c'` and `i = j`, and `0`
otherwise. -/
lemma amplitudeSum_besselS_one_eq_ite {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
    [S.IsAdmissible] [HasPrimitiveRoot5040 E] (c c' : S.Classes) (i j : S.BesselCoord) :
    S.amplitudeSum .full (S.ratMiddle E).besselS c 1 c' (i, j) =
      (if c = c' ∧ i = j then S.unipotentCovolume else 0 : ℝ) := by
  -- Only `γ ∈ S.classUnipotent c` with `c = c'` contribute
  -- (`eq_and_mem_classUnipotent_of_besselS`). By `hasSum_amplitudeSum_of_cutoff` the whole
  -- weight `classCutoff c` may be put on the one term `γ = 1`; unfolding over `besselU` at every
  -- place then leaves `unipotentCovolume` times the product of the local inner products on
  -- `𝖴 \ G₁`.
  obtain hne | rfl := ne_or_eq c c'
  · have : IsEmpty ↥(↑(S.ratMiddle E).besselS ∩ S.termsOver c 1 c') :=
      ⟨fun ⟨_, hγ, hγ_over⟩ ↦ hne (eq_and_mem_classUnipotent_of_besselS hγ hγ_over).1⟩
    simp [amplitudeSum, tsum_empty, hne]
  let φ (γ : S.G E) : (InfinitePlace E → 𝔰.G₁) → ℝ≥0∞ := if 1 = γ then S.classCutoff c else 0
  have φ_sum : ∀ γ ∈ ↑(S.ratMiddle E).besselS ∩ S.termsOver c 1 c,
      ∀ y : InfinitePlace E → 𝔰.G₁, ∑' u : S.classUnipotent c × S.classUnipotent c,
        φ (u.1 * γ * u.2⁻¹) (S.ratToInf u.1 * y) = 1 := by
    rintro γ ⟨hγ, hγ_over⟩ y
    lift γ to S.classUnipotent c using (eq_and_mem_classUnipotent_of_besselS hγ hγ_over).2
    simp only [φ]
    norm_cast
    -- The default instance size is too small for the two copies of `S.classUnipotent c`.
    set_option synthInstance.maxSize 512 in
      simp [ite_apply, ↓eq_mul_inv_iff_mul_eq, tsum_classCutoff_eq_one, ENNReal.tsum_prod']
  have φ_meas (γ : S.G E) : Measurable (φ γ) := by measurability
  obtain ⟨hasSum, integrable, -⟩ :=
    hasSum_amplitudeSum_of_cutoff (side := .full) isStable_besselS c 1 c φ φ_sum φ_meas
  let F (v : InfinitePlace E) (y : 𝔰.G₁) : ℂ :=
    (S.besselSystem v).besselFn .full y (i v) * starRingEnd ℂ
      ((S.besselSystem v).besselFn .full y (j v))
  have ker_one (y : InfinitePlace E → 𝔰.G₁) :
      S.besselKernel .full 1 y (i, j) = ∏ v, F v (y v) := by
    simp [besselKernel, besselFn, F, prod_mul_distrib]
  -- The character by which `besselU` acts has modulus `1`, so it cancels in `F`.
  have F_mul (v : InfinitePlace E) (u : 𝔰.G₁) (hu : u ∈ besselU) (y : 𝔰.G₁) :
      F v (u * y) = F v y := by
    simp [F, ((S.besselSystem v).isCutPair.isBesselFunction _).map_unipotent_mul u hu, mul_conj',
      mul_mul_mul_comm _ _ (starRingEnd _ _)]
  have one_term : 1 ∈ ↑(S.ratMiddle E).besselS ∩ S.termsOver c 1 c :=
    ⟨besselS.one_mem, (S.classUnipotent c).one_mem.2⟩
  have others (γ : ↥(↑(S.ratMiddle E).besselS ∩ S.termsOver c 1 c)) (hγ : γ ≠ ⟨1, one_term⟩) :
      ∫ y, (φ γ.1 y).toReal • S.besselKernel .full γ y = 0 := by
    simp [φ, show 1 ≠ γ.1 from fun h ↦ hγ (Subtype.ext h.symm)]
  have h_int_prod : Integrable fun y : InfinitePlace E → 𝔰.G₁ ↦
      (S.classCutoff c y).toReal * ∏ v, F v (y v) := by
    simpa [φ, ker_one] using (integrable ⟨1, one_term⟩).eval_piLp (i, j)
  calc
    _ = ∫ y, (S.classCutoff c y).toReal * ∏ v, F v (y v) := by
      rw [hasSum.unique (hasSum_single ⟨1, one_term⟩ others),
        eval_integral_piLp (integrable ⟨1, one_term⟩).eval_piLp]
      simp [φ, ker_one]
    _ = ∫ x, S.unipotentCovolume * ∏ v, F v (x v) ∂.pi fun _ ↦ besselQuotMeasure := by
      rw [← (measurePreserving_pi_orbitMeasure 𝔰.besselHaar).integral_integral_comp h_int_prod]
      simp [Pi.mul_def, F_mul, integral_mul_const, integral_const_mul,
        integral_classCutoff_eq_unipotentCovolume]
    _ = S.unipotentCovolume * ∏ v, if i v = j v then 1 else 0 := by
      rw [integral_const_mul, integral_fintype_prod_eq_prod]
      exact congrArg _ (prod_congr rfl fun v _ ↦ (S.besselSystem v).orthonormal (i v) (j v))
    _ = _ := by simp [Fintype.prod_boole, funext_iff, apply_ite ofReal]

end New.Filling

end AmplitudeSums

end GrhPort0

-- New.Spanning.RemainingTerms.SchurTest
section GrhPort1

/-!
# Schur's test: Cauchy–Schwarz and integration in stages

The amplitude majorant of a term is bounded by Cauchy–Schwarz with a weight that is inverted when
the two frames are exchanged. The resulting integrals are bounded by a mean over the unipotent
elements that fix the frame. The frame is the list of basis vectors e₁, …, e_ϱ, z of the hermitian
space: one isotropic vector from each hyperbolic plane and the vector z of negative norm.

## Main definitions and results

* `New.Filling.boxCutoff`: the cutoff restricted to the set `New.Filling.boxedPoints`.
* `New.Filling.besselCutNormSq`: the squared norm of the cut Bessel function.
* `New.Filling.amplitudeMajorant_sq_le`: Cauchy–Schwarz with the weight `New.Filling.schurWeight`, a
  boxed cutoff times powers of `New.volumeRatio`, bounds the square of
  `New.Filling.amplitudeMajorant` by a product of two integrals `New.Filling.schurIntegral`.
* `New.Filling.lintegral_boxCutoff_le_of_average`: integration in stages.

Notions from other files:
* `New.Filling.classCutoff`: the cutoff of a class at the infinite places.
* `besselU0`: the unipotent elements that fix the frame; `classUnipotent₀ c` is the group of
  rational such elements in the class `c`.
-/

noncomputable section

open MeasureTheory Fintype Subgroup

namespace New.Filling

variable {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] {𝔰 : Shape}

/-- The cutoff of the class `c` at the infinite places, restricted to the boxed points: the reduced
points with every component in the cut. -/
def boxCutoff (S : Filling E 𝔰) (c : S.Classes) :
    (NumberField.InfinitePlace E → 𝔰.G₁) → ENNReal :=
  S.boxedPoints.indicator (S.classCutoff c)

/-- The squared norm of the cut Bessel function at a point `y` at the infinite places: the product
over the places `v` of the squared norms of the local cut Bessel functions at `y v`. -/
def besselCutNormSq (S : Filling E 𝔰) (y : NumberField.InfinitePlace E → 𝔰.G₁) : ENNReal :=
  ∏ v : NumberField.InfinitePlace E, ‖(S.besselSystem v).besselFn .cut (y v)‖ₑ ^ 2

/-- The weight of Schur's test for the class `c` and the rational element `γ`: the product over the
places `v` of `ν_v ^ (-(k + i))`, where `ν_v` is the ratio of the volumes of the projections of
the frame of `γ` and of the standard frame to the negative space of `y v`, times the boxed cutoff of
`c` at `γ⁻¹ y`. The natural number `i`, the shift, only changes this exponent. -/
def schurWeight (S : Filling E 𝔰) (c : S.Classes) (γ : S.G E) (i : ℕ)
    (y : NumberField.InfinitePlace E → 𝔰.G₁) : ENNReal :=
  S.boxCutoff c ((S.ratToInf γ)⁻¹ * y) *
    ∏ v : NumberField.InfinitePlace E,
      ENNReal.ofReal ((volumeRatio (S.ratToInf γ v) (y v))⁻¹ ^ (𝔰.k + i))

/-- One of the two factors that the Cauchy–Schwarz inequality gives in Schur's test: the integral
of the boxed cutoff of `c`, the squared norm of the cut Bessel function and the weight for `c'`
and `γ` with shift `i`. -/
def schurIntegral (S : Filling E 𝔰) (c c' : S.Classes) (γ : S.G E) (i : ℕ) : ENNReal :=
  ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁,
    S.boxCutoff c y * S.besselCutNormSq y * S.schurWeight c' γ i y

variable {S : Filling E 𝔰}

omit [HasPrimitiveRoot5040 E] in
/-- Let `S` be data of the filling theorem over the CM field `E`, let `γ` be a rational element of
the unitary group and `y` a point at the infinite places. If the cut Bessel kernel of `γ`, the
tensor of the cut Bessel functions at `y` and at `γ⁻¹ y`, is nonzero, then at every infinite place
`v` both components lie in the cut. By definition `InCut g b` says exactly that
`besselLength g ≤ b ^ (6 * 𝔰.n + 2)`. -/
lemma inCut_of_besselKernel_ne_zero {γ : S.G E} {y : NumberField.InfinitePlace E → 𝔰.G₁}
    (h_kernel : S.besselKernel .cut γ y ≠ 0) (v : NumberField.InfinitePlace E) :
    InCut (y v) S.b ∧ InCut (((S.ratToInf γ)⁻¹ * y) v) S.b := by
  -- All local factors at `y` and at `γ⁻¹ y` are nonzero, and each vanishes outside the cut.
  rw [← enorm_ne_zero, enorm_besselKernel, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.prod_ne_zero_iff] at h_kernel
  obtain ⟨h_at_y, h_at_γy⟩ := h_kernel
  have h_factors : (S.besselSystem v).besselFn .cut (y v) ≠ 0 ∧
      (S.besselSystem v).besselFn .cut (((S.ratToInf γ)⁻¹ * y) v) ≠ 0 :=
    ⟨enorm_ne_zero.1 (h_at_y v (Finset.mem_univ v)),
      enorm_ne_zero.1 (h_at_γy v (Finset.mem_univ v))⟩
  exact h_factors.imp ((S.besselSystem v).isCutPair.inCut_of_ne_zero _)
    ((S.besselSystem v).isCutPair.inCut_of_ne_zero _)

@[fun_prop]
lemma measurable_boxCutoff {c : S.Classes} [S.IsAdmissible] : Measurable (S.boxCutoff c) :=
  (measurable_classCutoff c).indicator measurableSet_boxedPoints

omit [HasPrimitiveRoot5040 E] in
@[fun_prop]
lemma measurable_besselCutNormSq : Measurable S.besselCutNormSq := by
  fun_prop [besselCutNormSq]

/-- The weight of Schur's test is measurable. -/
@[fun_prop]
lemma measurable_schurWeight {c : S.Classes} {γ : S.G E} [S.IsAdmissible] (shift : ℕ) :
    Measurable (S.schurWeight c γ shift) := by
  fun_prop [schurWeight]

/-- **Cauchy–Schwarz.** Let `S` be data of the filling theorem over the CM field `E`, which contains
a primitive root of unity of order `5040`, and let `S` be admissible: its level is the preimage of
the principal congruence subgroup, reduction is onto, and the size inequalities hold. Let `c`, `c'`
be classes and `γ` a rational element of the unitary group. The square of the amplitude majorant
(the integral of the cutoffs of `c` at `y` and of `c'` at `γ⁻¹ y` against the norm of the cut Bessel
kernel) is at most the product of the Schur integrals for `(c, c', γ)` and `(c', c, γ⁻¹)`. -/
lemma amplitudeMajorant_sq_le {c c' : S.Classes} {γ : S.G E} [S.IsAdmissible] (shift : ℕ) :
    S.amplitudeMajorant .cut c c' γ ^ 2 ≤
      S.schurIntegral c c' γ shift * S.schurIntegral c' c γ⁻¹ shift := by
  -- Cauchy–Schwarz, after the substitution `y ↦ γ⁻¹y` in `S.schurIntegral c' c γ⁻¹`.
  rw [mul_comm, schurIntegral, ← lintegral_mul_left_eq_self _ (S.ratToInf γ⁻¹)]
  -- It is enough to bound the square of the integrand at each `y`.
  refine sq_lintegral_le (by fun_prop) (by fun_prop) fun y ↦ ?_
  by_cases h_zero :
      S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y) * ‖S.besselKernel .cut γ y‖ₑ = 0
  · simp [h_zero]
  simp only [mul_eq_zero, enorm_eq_zero, not_or] at h_zero
  obtain ⟨⟨h_cutoff, h_cutoff'⟩, h_ker⟩ := h_zero
  -- Where the integrand is nonzero, `y` and `γ⁻¹y` lie in `S.boxedPoints`, so there `boxCutoff`
  -- equals `classCutoff`.
  have h_box {d : S.Classes} {z : NumberField.InfinitePlace E → 𝔰.G₁}
      (hz : S.classCutoff d z ≠ 0) (h_cut : ∀ v : NumberField.InfinitePlace E, InCut (z v) S.b) :
      S.boxCutoff d z = S.classCutoff d z :=
    Set.indicator_of_mem (mem_boxedPoints_of_classCutoff_ne_zero hz h_cut) _
  have h_box_y : S.boxCutoff c y = S.classCutoff c y :=
    h_box h_cutoff fun v ↦ (inCut_of_besselKernel_ne_zero h_ker v).1
  have h_box_γy :
      S.boxCutoff c' ((S.ratToInf γ)⁻¹ * y) = S.classCutoff c' ((S.ratToInf γ)⁻¹ * y) :=
    h_box h_cutoff' fun v ↦ (inCut_of_besselKernel_ne_zero h_ker v).2
  -- The volume ratios in the two weights `schurWeight` are inverse to each other, so the product of
  -- the two integrands is exactly the square of the integrand of `amplitudeMajorant`.
  have h_cancel :
      (∏ v : NumberField.InfinitePlace E,
          ENNReal.ofReal ((volumeRatio (S.ratToInf γ v) (y v))⁻¹ ^ (𝔰.k + shift))) *
        ∏ v : NumberField.InfinitePlace E, ENNReal.ofReal ((volumeRatio (S.ratToInf γ v)⁻¹
          ((S.ratToInf γ v)⁻¹ * y v))⁻¹ ^ (𝔰.k + shift)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    have h_pos : 0 < volumeRatio (S.ratToInf γ v) (y v) := volumeRatio_pos _ _
    rw [volumeRatio_inv, inv_inv, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      inv_mul_cancel₀ h_pos.ne', one_pow, ENNReal.ofReal_one]
  refine le_of_eq ?_
  -- Insert the product `h_cancel`, equal to one, on the left; both sides then have equal factors.
  rw [← mul_one (_ ^ 2), ← h_cancel]
  simp only [enorm_besselKernel, schurWeight, besselCutNormSq, map_inv, inv_inv,
    mul_inv_cancel_left, Finset.prod_pow, Pi.mul_apply, Pi.inv_apply, h_box_y, h_box_γy]
  ring

/-- On a unimodular group `G`, let a countable group `Γ` act on the left through `i`, let `p` be a
cutoff, that is, a function whose translates under `Γ` sum to one, and let `F` be invariant under
`Γ`. The integral of `F` against `p` does not change when `F` is translated on the right. -/
lemma lintegral_cutoff_mul_eq_mul_right {G Γ : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [Group Γ] [Countable Γ] (ν : Measure G) [ν.IsMulLeftInvariant]
    [ν.IsMulRightInvariant] (i : Γ →* G) {p F : G → ENNReal} (p_meas : Measurable p)
    (F_meas : Measurable F) (p_sum : ∀ u : G, ∑' k : Γ, p (i k * u) = 1)
    (F_inv : ∀ (k : Γ) (u : G), F (i k * u) = F u) (t : G) :
    ∫⁻ u : G, p u * F u ∂ν = ∫⁻ u : G, F (u * t) * p u ∂ν := by
  -- Translate by `t`, insert the sum of the translates of `p` at `u`, substitute `u ↦ i k * u` in
  -- the `k`-th term and sum the first factor `p` over `k`.
  have p_sum_inv (u : G) : ∑' k : Γ, p ((i k)⁻¹ * u) = 1 := by
    simpa [p_sum] using (Equiv.inv Γ).tsum_eq fun k ↦ p (i k * u)
  calc
    _ = ∫⁻ u, p (u * t) * F (u * t) ∂ν := (lintegral_mul_right_eq_self _ t).symm
    _ = ∑' k : Γ, ∫⁻ u, p (u * t) * F (u * t) * p ((i k)⁻¹ * u) ∂ν := by
      simp (disch := fun_prop) [← lintegral_tsum, ENNReal.tsum_mul_left, p_sum_inv]
    _ = ∑' k : Γ, ∫⁻ u, p (i k * (u * t)) * (F (u * t) * p u) ∂ν := by
      refine tsum_congr fun k ↦ ?_
      rw [← lintegral_mul_left_eq_self _ (i k)]
      simp only [mul_assoc, F_inv, inv_mul_cancel_left]
    _ = _ := by simp (disch := fun_prop) [← lintegral_tsum, ENNReal.tsum_mul_right, p_sum]

/-- On a unimodular group `G`, let `p` be a cutoff for a countable group `Γ` acting on the left
through `i` and let `F` be invariant under `Γ`. If the mean of `F (u * t x)` over `x ∈ B` is at most
`C` for all `u`, then the integral of `F` against `p` is at most `C` times that of `p`. -/
lemma lintegral_cutoff_mul_le_of_average {G Γ Y : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [Group Γ] [Countable Γ] [MeasurableSpace Y] (ν : Measure G) [SFinite ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (i : Γ →* G) {p F : G → ENNReal}
    (p_meas : Measurable p) (F_meas : Measurable F) (p_sum : ∀ u : G, ∑' k : Γ, p (i k * u) = 1)
    (F_inv : ∀ (k : Γ) (u : G), F (i k * u) = F u) (m : Measure Y) [SFinite m]
    {t : Y → G} (t_meas : Measurable t) {B : Set Y} (h_pos : m B ≠ 0) (h_finite : m B ≠ ⊤)
    {C : ENNReal} (h_bound : ∀ u : G, ∫⁻ x in B, F (u * t x) ∂m ≤ m B * C) :
    ∫⁻ u, p u * F u ∂ν ≤ ∫⁻ u, C * p u ∂ν := by
  rw [← ENNReal.mul_le_mul_iff_right h_pos h_finite]
  calc
    _ = ∫⁻ _ in B, ∫⁻ u, p u * F u ∂ν ∂m := by rw [setLIntegral_const, mul_comm]
    _ = ∫⁻ x in B, ∫⁻ u, F (u * t x) * p u ∂ν ∂m := by
      simp only [← lintegral_cutoff_mul_eq_mul_right ν i p_meas F_meas p_sum F_inv]
    _ = ∫⁻ u, (∫⁻ x in B, F (u * t x) ∂m) * p u ∂ν := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      simp (disch := fun_prop) only [lintegral_mul_const]
    _ ≤ ∫⁻ u, m B * C * p u ∂ν := lintegral_mono fun u ↦ mul_le_mul_left (h_bound u) (p u)
    _ = _ := by simp only [mul_assoc, lintegral_const_mul' _ _ h_finite]

omit [HasPrimitiveRoot5040 E] in
/-- The norm of the cut Bessel function is left invariant under the unipotent group `besselU`,
which acts on the function by a unitary character. -/
lemma enorm_besselSystem_cut_mul (v : NumberField.InfinitePlace E) {u : 𝔰.G₁} (hu : u ∈ besselU)
    (y : 𝔰.G₁) :
    ‖(S.besselSystem v).besselFn .cut (u * y)‖ₑ = ‖(S.besselSystem v).besselFn .cut y‖ₑ := by
  obtain ⟨_, h_equivariant⟩ := (S.besselSystem v).isCutPair.isBesselFunction .cut
  simp [← ofReal_norm, norm_smul, h_equivariant, hu]

/-- Let `S` be data of the filling theorem over the CM field `E`, which contains a primitive root of
unity of order `5040`, and let `S` be admissible. For every class `c`, the integral over the
archimedean points `y` of `S.classCutoff c y` times `S.besselCutNormSq y` is at most
`S.unipotentCovolume`, the common covolume of the unipotent groups of the classes, times the number
`card S.BesselCoord` of Bessel coordinates. -/
lemma lintegral_classCutoff_mul_sq_le [S.IsAdmissible] (c : S.Classes) :
    ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁, S.classCutoff c y * S.besselCutNormSq y ≤
      ENNReal.ofReal S.unipotentCovolume * card S.BesselCoord := by
  have h_invariant (v : NumberField.InfinitePlace E) (u : 𝔰.G₁) (hu : u ∈ besselU) (y : 𝔰.G₁) :
      ‖(S.besselSystem v).besselFn .cut (u * y)‖ₑ ^ 2 =
        ‖(S.besselSystem v).besselFn .cut y‖ₑ ^ 2 := by
    rw [enorm_besselSystem_cut_mul v hu]
  calc
    _ = ENNReal.ofReal S.unipotentCovolume * ∏ v : NumberField.InfinitePlace E,
          ∫⁻ y, ‖(S.besselSystem v).besselFn .cut y‖ₑ ^ 2 ∂besselQuotMeasure :=
      lintegral_classCutoff_mul_prod (fun v ↦ by fun_prop) h_invariant c
    _ ≤ ENNReal.ofReal S.unipotentCovolume *
          ∏ v : NumberField.InfinitePlace E, (card (S.besselSystem v).Index : ENNReal) := by
      gcongr with v
      exact (S.besselSystem v).isCutPair.lintegral_sq_cut_le
    _ = _ := by rw [card_pi, Nat.cast_prod]

omit [HasPrimitiveRoot5040 E] in
/-- Let `𝔰.G₁` be the complex unitary group of the shape `𝔰`. Let `f` be measurable on the product
of its copies at the infinite places of the CM field `E`. The integral of `f` is an iterated
integral. The inner one runs over the orbit of `a` under `besselU0`, the unipotent elements that fix
the frame vectors e₁, …, e_ϱ, z, with the measure `𝔰.besselHaar₀` at each place. The outer one runs
over `a`, with `orbitMeasure 𝔰.besselHaar₀ volume` at each place: `volume` weighted by a cutoff, a
function with integral one over each orbit. -/
lemma lintegral_eq_lintegral_orbit
    {f : (NumberField.InfinitePlace E → 𝔰.G₁) → ENNReal} (hf : Measurable f) :
    ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁, f y =
      ∫⁻ a : NumberField.InfinitePlace E → 𝔰.G₁,
          ∫⁻ u : NumberField.InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU0,
            f ((fun v : NumberField.InfinitePlace E ↦ (u v : 𝔰.G₁)) * a) ∂Measure.pi
              fun _ ↦ 𝔰.besselHaar₀
        ∂Measure.pi fun _ ↦ orbitMeasure 𝔰.besselHaar₀ volume := by
  rw [← (measurePreserving_pi_orbitMeasure 𝔰.besselHaar₀).lintegral_comp hf,
    lintegral_prod _ (by fun_prop)]

/-- **Integration in stages.** Let `S` be data of the filling theorem over the CM field `E`, which
contains a primitive root of unity of order `5040`, and let `S` be admissible. Let `F` be measurable
and left invariant under `S.classUnipotent₀ c`, the rational unipotent elements of the class `c`
that fix the frame vectors e₁, …, e_ϱ, z. Let `s` be measurable with components in `besselU0`, the
unipotent elements that fix these vectors, and let `B` have finite positive measure. If for all `u`
with components in `besselU0` and all boxed points `y` the integral of `F (u * s x * y)` over
`x ∈ B` is at most `m B * C`, then the integral of `F` against the boxed cutoff and
`S.besselCutNormSq`, the product of the squared norms of the local cut Bessel functions, is at most
`C` times `S.unipotentCovolume` times the cardinality of `S.BesselCoord`. -/
lemma lintegral_boxCutoff_le_of_average {X : Type*} [MeasurableSpace X] [S.IsAdmissible]
    (c : S.Classes) (m : Measure X) [SFinite m]
    {s : X → NumberField.InfinitePlace E → 𝔰.G₁} (s_meas : Measurable s)
    (hs : ∀ (x : X) (v : NumberField.InfinitePlace E), s x v ∈ besselU0)
    {F : (NumberField.InfinitePlace E → 𝔰.G₁) → ENNReal} (F_meas : Measurable F)
    (hF : ∀ u ∈ S.classUnipotent₀ c, ∀ y : NumberField.InfinitePlace E → 𝔰.G₁,
      F (S.ratToInf u * y) = F y)
    (B : Set X) (h_pos : m B ≠ 0) (h_finite : m B ≠ ⊤) {C : ENNReal}
    (h_bound : ∀ u : NumberField.InfinitePlace E → 𝔰.G₁,
      (∀ v : NumberField.InfinitePlace E, u v ∈ besselU0) →
      ∀ y ∈ S.boxedPoints, ∫⁻ x in B, F (u * s x * y) ∂m ≤ m B * C) :
    ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁, S.boxCutoff c y * S.besselCutNormSq y * F y ≤
      C * (ENNReal.ofReal S.unipotentCovolume * card S.BesselCoord) := by
  -- Unfold both sides along `G`, the group `besselU0` at the infinite places. On an orbit in
  -- `S.boxedPoints` the Bessel norms and all factors of the boxed cutoff are constant, except the
  -- cutoff `p` for `S.classUnipotent₀ c`. The `p`-weighted integral of `F` does not change when
  -- `u ∈ G` is replaced by `u * s x` in `F`: average over `x ∈ B`.
  let Γ : Subgroup (S.classUnipotent c) := (S.classUnipotent₀ c).subgroupOf (S.classUnipotent c)
  let ω : (NumberField.InfinitePlace E → 𝔰.G₁) → ENNReal := S.reducedIndicator
  obtain ⟨p, h_cutoff, p_meas, p_sum⟩ : ∃ p : (NumberField.InfinitePlace E → 𝔰.G₁) → ENNReal,
      S.classCutoff c = p * ω ∧ Measurable p ∧
        ∀ y : NumberField.InfinitePlace E → 𝔰.G₁, ∑' k : Γ, p (S.ratToInf k * y) = 1 :=
    S.exists_classCutoff_eq_mul c
  let G : Type := NumberField.InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU0
  let ν : Measure G := .pi fun _ ↦ 𝔰.besselHaar₀
  let i : Γ →* G :=
    MonoidHom.mk' (fun k v ↦ ⟨S.ratToInf ((k : S.classUnipotent c) : S.G E) v,
        ratToInf_mem_besselU0 (Subgroup.mem_inf.1 (mem_subgroupOf.1 k.2)).2 v⟩)
      fun k k' ↦ funext fun v ↦ Subtype.ext <| congrFun (map_mul S.ratToInf _ _) v
  let ι (u : G) : NumberField.InfinitePlace E → 𝔰.G₁ := fun v ↦ u v
  have ι_mul (k : Γ) (u : G) : ι (i k * u) = S.ratToInf k * ι u := rfl
  -- The `p`-weighted integral over an orbit is bounded by averaging over the translations `s x`.
  have h_orbit (a : NumberField.InfinitePlace E → 𝔰.G₁) (ha : a ∈ S.boxedPoints) :
      ∫⁻ u, p (ι u * a) * F (ι u * a) ∂ν ≤ ∫⁻ u, C * p (ι u * a) ∂ν := by
    refine lintegral_cutoff_mul_le_of_average ν i (t := fun x v ↦ ⟨s x v, hs x v⟩)
      (by fun_prop) (by fun_prop) ?_ ?_ m (by fun_prop) h_pos h_finite ?_
    · simp only [ι_mul, mul_assoc, p_sum, implies_true]
    · intro k u
      rw [ι_mul, mul_assoc, hF _ (mem_subgroupOf.1 k.2)]
    · exact fun u ↦ h_bound (ι u) (fun v ↦ (u v).2) a ha
  -- Write both integrals as integrals of orbit integrals and compare orbit by orbit.
  grw [← lintegral_classCutoff_mul_sq_le c]
  rw [← lintegral_const_mul C (by fun_prop), lintegral_eq_lintegral_orbit (by fun_prop),
    lintegral_eq_lintegral_orbit (by fun_prop)]
  gcongr 1 with a
  change ∫⁻ u, S.boxCutoff c (ι u * a) * S.besselCutNormSq (ι u * a) * F (ι u * a) ∂ν ≤
    ∫⁻ u, C * (S.classCutoff c (ι u * a) * S.besselCutNormSq (ι u * a)) ∂ν
  -- On the orbit of `a` only the factor `p` of `S.classCutoff c` varies, and `S.boxedPoints` is
  -- `G`-stable.
  have hω : S.IsBoxPartitionOfUnity c ω := isBoxPartitionOfUnity_reducedIndicator c
  have cutoff_orbit (u : G) : S.classCutoff c (ι u * a) = p (ι u * a) * ω a := by
    rw [h_cutoff, Pi.mul_apply,
      hω.besselFixer_invariant (ι u) a fun v ↦ mem_besselFixer_of_mem_besselU0 (u v).2]
  have norm_orbit (u : G) : S.besselCutNormSq (ι u * a) = S.besselCutNormSq a := by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [Pi.mul_apply, enorm_besselSystem_cut_mul v (Subgroup.mem_inf.1 (u v).2).1]
  have box_orbit (u : G) : ι u * a ∈ S.boxedPoints ↔ a ∈ S.boxedPoints :=
    mul_mem_boxedPoints_iff fun v ↦ (u v).2
  by_cases ha : a ∈ S.boxedPoints
  · -- Pull the constant `K` out of both orbit integrals; `h_orbit` remains.
    let K : ENNReal := ω a * S.besselCutNormSq a
    calc
      _ = (∫⁻ u, p (ι u * a) * F (ι u * a) ∂ν) * K := by
        rw [← lintegral_mul_const K (by fun_prop)]
        simp only [boxCutoff, Set.indicator_of_mem ((box_orbit _).2 ha), cutoff_orbit, norm_orbit,
          K]
        exact lintegral_congr fun u ↦ by ring
      _ ≤ (∫⁻ u, C * p (ι u * a) ∂ν) * K := by grw [h_orbit a ha]
      _ = _ := by
        rw [← lintegral_mul_const K (by fun_prop)]
        simp only [cutoff_orbit, norm_orbit, mul_assoc, K]
  · simp [boxCutoff, box_orbit, ha]

end New.Filling

end

end GrhPort1

-- New.Spanning.RemainingTerms.SchurOrbit
section GrhPort2

/-!
# Schur's test for one orbit

A term is a rational point `γ` of the unitary group with
`S.translateByClassReps c c' γ = h_c⁻¹ γ h_c'` integral. Its orbit is the double coset of `γ` under
the groups `New.Filling.classUnipotent₀` of unipotent elements of level `M = S.M` that fix the
frame. The amplitude majorants of the terms of an orbit are summed by Schur's test: the mean of the
sum of the weights over the orbit is reduced to a sum over a lattice, and then to the integral of a
kernel divided by the covolume of the lattice.

Throughout, `Λ` is the lattice of the class `c`, `A` is the isotropic space spanned by `e₁, …, e_ϱ`,
and `X₀` is the positive definite part of dimension `k`. For a term of cell rank `j`
(`New.Filling.HasCellRank`) put `i = min ϱ j`. The unit frame at an infinite place is the frame
rescaled by `New.Filling.basisScale`.

Notions from other files:
* `S.frameProducts γ`: the matrix of products of the frame `e₁, …, e_ϱ, z` with its image by `γ`.
* `S.HasCellRank j γ`: in `γ` a norm-one pair occurs from `j`, its leading minor of order `j` is
  nonzero, and `S.termDisc γ` is nonzero exactly when `j = ϱ + 1`.
* `S.schurWeight c' γ i y`: the boxed cutoff of `c'` at `γ⁻¹ y` times the product over the places of
  the powers `-(k + i)` of the ratio of volumes `volumeRatio`.
* `S.tailScale`: the number `α = b ^ (k f / 4)`, where `f` is the number of infinite places.

## Main definitions and results

* `New.Filling.tsum_orbit_le_of_isLatticeTranslate`: the frames of an orbit lie in at most
  `isotropicRowsIndex ^ k` cosets of a lattice.
* `New.Filling.exists_tsum_schurWeight_le`: from cosets to the lattice.
* `New.Filling.tsum_schurIntegral_le`: from the lattice to an integral.
* `New.Filling.sq_tsum_amplitudeMajorant_doubleCoset_le`,
  `New.Filling.tsum_amplitudeMajorant_orbit_le`: the test, and its form as a bound by
  `New.Filling.orbitBound`.
-/

namespace New.Filling

open MeasureTheory Matrix Fintype RealPlace ENNReal Real Pointwise Fin
  DoubleCoset AddSubgroup Finset LinearMap
open NumberField (InfinitePlace)

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
  [S.IsAdmissible] {j : Fin (𝔰.ϱ + 2)} {c c' : S.Classes} {s : S.ResidueGL} {γ : S.G E}

omit [S.IsAdmissible] in
/-- The terms of an orbit have the same cell rank: if `δ` lies in the double coset of `γ` under the
unipotent groups `classUnipotent₀` of `c` and `c'`, and `γ` has cell rank `j`, then so has `δ`. -/
lemma HasCellRank.of_mem_doubleCoset {δ : S.G E}
    (hδ : δ ∈ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'))
    (h_rank : S.HasCellRank j γ) : S.HasCellRank j δ := by
  obtain ⟨u, ⟨-, hu_bessel, -⟩, x, ⟨-, hx_bessel, -⟩, rfl⟩ := mem_doubleCoset.1 hδ
  have h_stable : S.HasCellRank j (u⁻¹⁻¹ * γ * x) ↔ S.HasCellRank j γ :=
    isStable_hasCellRank j u⁻¹ (inv_mem hu_bessel) x hx_bessel γ
  rw [inv_inv] at h_stable
  exact h_stable.2 h_rank

omit [S.IsAdmissible] in
/-- If `δ` lies in the orbit of `γ`, the double coset under the groups `classUnipotent₀` of the
classes `c` and `c'`, then `δ` and `γ` have the same matrix of products of the frame with its
image. -/
lemma frameProducts_eq_of_mem_doubleCoset {δ : S.G E}
    (hδ : δ ∈ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c')) :
    S.frameProducts δ = S.frameProducts γ := by
  obtain ⟨u, ⟨-, hu_frame⟩, x, ⟨-, hx_frame⟩, rfl⟩ := mem_doubleCoset.1 hδ
  obtain ⟨hu_bessel, hu_matrix⟩ := mem_besselU0_iff.1 (inv_mem hu_frame)
  obtain ⟨hx_bessel, hx_matrix⟩ := mem_besselU0_iff.1 hx_frame
  have h_gram : S.frameProducts (u⁻¹⁻¹ * γ * x) =
      (frameMatrix u⁻¹)ᴴ * S.frameProducts γ * frameMatrix x :=
    frameGram_inv_mul_mul hu_bessel hx_bessel
  simpa [hu_matrix, hx_matrix] using h_gram

omit [S.IsAdmissible] in
/-- The terms of an orbit lie over the same block `(c, s, c')`: if `γ ∈ S.termsOver c s c'` (its
translate by the class representatives is integral with residue `s`), then so is every `δ` in the
double coset of `γ` under `classUnipotent₀ c` and `classUnipotent₀ c'`. -/
lemma termsOver.of_mem_doubleCoset {δ : S.G E}
    (hδ : δ ∈ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'))
    (h_over : γ ∈ S.termsOver c s c') : δ ∈ S.termsOver c s c' := by
  obtain ⟨u, ⟨⟨-, hu_over⟩, -⟩, x, ⟨⟨-, hx_over⟩, -⟩, rfl⟩ := mem_doubleCoset.1 hδ
  simpa using termsOver.mul (termsOver.mul (hu_over : u ∈ S.termsOver c 1 c) h_over) hx_over

omit [S.IsAdmissible] in
/-- For `δ` in the orbit of `γ`, the conjugate of each row `i` of middle coordinates of the frame
moved by `translateByClassReps c c' δ` differs from that for `γ` by `M` times an `Ô`-combination of
the conjugates of the isotropic rows of the products (`frameGram`) of the frame with its image under
`translateByClassReps c c' γ`. -/
lemma col_frameMiddle_sub_mem {δ : S.G E}
    (hδ : δ ∈ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c')) (i : 𝔰.MiddleIndex) :
    (frameMiddle (S.translateByClassReps c c' δ) - frameMiddle (S.translateByClassReps c c' γ))ᴴ.col
      i ∈
      S.ideleM • colLattice (Ô E)
        (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)))ᴴ := by
  -- Write `δ = u γ x`. The new frame is `u'` times the old one, where
  -- `u' = translateByClassReps c c u` is `u` in the basis of the lattice, and `M⁻¹ (u' - 1)` is
  -- integral.
  obtain ⟨u, ⟨hu_over, hu_frame⟩, x, ⟨-, hx_frame⟩, rfl⟩ := mem_doubleCoset.1 hδ
  let u' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := (S.translateByClassReps c c u).1.1
  have h_frame : frameImage (S.translateByClassReps c c' (u * γ * x)).1.1 =
      frameImage (S.translateByClassReps c c u * S.translateByClassReps c c' γ).1.1 := by
    -- `↓`: these rules must act before the products are reassociated.
    simp [↓frameImage_translateByClassReps, coe_translateByClassReps, classCoord,
      ↓frameImage_mul_of_mem_besselU0 hx_frame, ↓frameImage_mul, Matrix.mul_assoc]
  have h_int : IsIntMatrix (Ô E) (S.ideleM⁻¹ • (u' - 1)) :=
    (S.principalLevel_eq_unitaryLevel.le hu_over.2).2
  have h_star : star S.ideleM = S.ideleM := Units.ext (by simp [ideleM])
  -- The coefficients are the conjugates of row `i` of `M⁻¹ (u' - 1)` in the last block of columns;
  -- off this block the row agrees with the identity, as `u'` is unipotent.
  let row : Fin 𝔰.ϱ → 𝔸f E := fun a ↦ star ((S.ideleM⁻¹ • (u' - 1)) (.inr (.inl i)) (eStar a))
  refine ⟨_, ⟨row, fun a ↦ star_mem_Ô (h_int (.inr (.inl i)) (eStar a)), rfl⟩, ?_⟩
  let g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := (S.translateByClassReps c c' γ).1.1
  have h_unipotent (b : 𝔰.BesselIndex) (hb : ∀ a : Fin 𝔰.ϱ, b ≠ eStar a) :
      u' (.inr (.inl i)) b = if .inr (.inl i) = b then 1 else 0 :=
    apply_inr_of_mem_besselU (hu_frame.1.translateByClassReps_mem_besselU c) (.inl i) b hb
  -- The products of `e_a` with the frame of `g` are the coordinates of that frame along `e*_a`.
  have h_diff (b : Fin (𝔰.ϱ + 1)) : (frameMiddle (u' * g) - frameMiddle g) i b =
      ∑ a : Fin 𝔰.ϱ, u' (.inr (.inl i)) (eStar a) *
        isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram g) a b := by
    simp [Matrix.mul_apply, frameGram, splitGram, h_unipotent, Matrix.one_apply]
  rw [frameMiddle, h_frame]
  funext b
  change _ = star ((frameMiddle (u' * g) - frameMiddle g) i b)
  rw [h_diff]
  simp [row, g, mulVec_eq_sum, h_star, ← Units.smul_def, mul_comm]

variable [HasPrimitiveRoot5040 E]

section

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible]
/-- Two elements `δ`, `γ` of `S.G E` with the same matrix `frameProducts` have, at every infinite
place `v`, images `S.ratToInf δ v` and `S.ratToInf γ v` in `G₁` with the same matrix
`realFrameGram`. -/
lemma realFrameGram_ratToInf_congr {δ : S.G E} (hδ : S.frameProducts δ = S.frameProducts γ)
    {v : InfinitePlace E} : realFrameGram (S.ratToInf δ v) = realFrameGram (S.ratToInf γ v) := by
  ext a b
  simp [hδ]

/-- If `δ` has the same matrix `frameProducts` as `γ` and `u ∈ besselU0` (a unipotent element of
`G₁` fixing each frame vector), then at every infinite place `v`, `u⁻¹ * S.ratToInf δ v` has the
same matrix `realFrameGram` as `S.ratToInf γ v`. -/
lemma realFrameGram_inv_mul_ratToInf {u : 𝔰.G₁} (hu : u ∈ besselU0) {δ : S.G E}
    (hδ : S.frameProducts δ = S.frameProducts γ) {v : InfinitePlace E} :
    realFrameGram (u⁻¹ * S.ratToInf δ v) = realFrameGram (S.ratToInf γ v) := by
  simp [← realFrameGram_ratToInf_congr hδ, realFrameGram_mul_of_mem_besselFixer, hu,
    mem_besselFixer_of_mem_besselU0]

/-- At the infinite place `v`, take the leading `j × j` minor of `realFrameGram (S.ratToInf γ v)`,
the matrix of products in the unit frame. Its modulus is
`(|realM v| ^ ∑_{a < j} (ϱ - a)) ^ 2 / N ^ j` times `‖Φ v (leadingMinor (frameProducts γ) j)‖`. So
each index `a < j` contributes the square of its scale `basisScale`, which is
`realM v ^ (ϱ - a) / √N`. -/
lemma norm_det_submatrix_realFrameGram (v : InfinitePlace E) :
    ‖((realFrameGram (S.ratToInf γ v)).submatrix (castLE j.is_le) (castLE j.is_le)).det‖ =
      (|S.realM v| ^ ∑ a : Fin j, (𝔰.ϱ - a)) ^ 2 / S.N ^ j.1 *
        ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ := by
  have h_det :
      ((realFrameGram (S.ratToInf γ v)).submatrix (castLE j.is_le) (castLE j.is_le)).det =
        ↑(∏ a : Fin j, S.realM v ^ (2 * (𝔰.ϱ - castLE j.is_le a)) / S.N) *
          Φ v (leadingMinor (S.frameProducts γ) j) :=
    det_submatrix_realFrameGram_ratToInf ..
  rw [h_det, norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.prod_div_distrib, abs_div,
    abs_prod]
  simp [prod_pow_eq_pow_sum, ← pow_mul, sum_mul, mul_comm 2]

/-- If `γ` has cell rank `j`, the determinant of the products of `e₁, …, e_i, z` (`i = min ϱ j`)
with their images, in the unit frame at `v` (the matrix `subframeBlock`), has the modulus of the
rescaled leading minor of order `j` of `S.frameProducts γ`. -/
lemma HasCellRank.norm_det_subframeBlock (h_rank : S.HasCellRank j γ) (v : InfinitePlace E) :
    ‖(subframeBlock (min_le_left 𝔰.ϱ j) (realFrameGram (S.ratToInf γ v))).det‖ =
      (|S.realM v| ^ ∑ a : Fin j, (𝔰.ϱ - a)) ^ 2 / S.N ^ j.1 *
        ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ := by
  have h_pair : NormOnePairOccursFrom j (S.ratToInf γ v) := h_rank.normOnePairOccursFrom.ratToInf v
  rw [← norm_det_submatrix_realFrameGram]
  exact RealPlace.norm_det_subframeBlock (min_le_left 𝔰.ϱ j) (hZ := rfl) h_pair j.is_le
    (hij := rfl)

/-- A matrix product `P * M` with `P` integral has the conjugates of its rows in every `Ô`-module
that contains the conjugates of the rows of `M`. -/
lemma col_conjTranspose_mul_mem {m m' n : Type} [Fintype m] [DecidableEq m]
    {M : Matrix m n (𝔸f E)} {P : Matrix m' m (𝔸f E)} (hP : IsIntMatrix (Ô E) P)
    {K : Submodule (Ô E) (n → 𝔸f E)} (hM : ∀ r : m, Mᴴ.col r ∈ K) (i : m') :
    (P * M)ᴴ.col i ∈ K := by
  rw [conjTranspose_mul]
  exact colLattice_le hM ⟨Pᴴ.col i, fun r ↦ hP.conjTranspose r i, rfl⟩

variable (S j)

/-- The first `min ϱ j` indices of the isotropic vectors of the frame. -/
abbrev initialIsotropicIndex : Fin (min 𝔰.ϱ j) ↪ Fin 𝔰.ϱ := castLEEmb (min_le_left 𝔰.ϱ j)

/-- The diagonal matrix with entries `S.M / basisScale v (e_l)`, `l < min ϱ j`. It converts the
parameters of a shift, given in the rational frame, to the unit frame at the place `v`. -/
noncomputable def shiftScaling (v : InfinitePlace E) :
    Matrix (Fin (min 𝔰.ϱ j)) (Fin (min 𝔰.ϱ j)) ℂ :=
  diagonal fun l ↦ S.M / S.basisScale v (.inl (initialIsotropicIndex j l))

/-- The shift with parameter `x`: at each infinite place, the unipotent element with central
parameter `0` that acts on `X₀` as the product of the Eichler maps along `e₁, …, e_i`,
`i = min ϱ j`, with the parameters given by the rows of `(shiftScaling j v)ᴴ * x v`: the vectors
`x_l` multiplied by the conjugates of `S.M / basisScale v (e_l)`. -/
noncomputable def eichlerShift (x : InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ)
    (v : InfinitePlace E) : 𝔰.G₁ :=
  unipotentOf (inclMatrix ℂ (initialIsotropicIndex j) * ((S.shiftScaling j v)ᴴ * of (x v)), 0)

/-- The bound of `RealPlace.exists_majorant_volumeRatio_inv_pow` for the integral of the kernel at
the place `v`, times the Jacobian of the passage to the parameters of `eichlerShift`. -/
noncomputable def kernelBound (γ : S.G E) (v : InfinitePlace E) : ℝ :=
  ‖(S.shiftScaling j v).det‖⁻¹ ^ (2 * 𝔰.k) *
    ((2 * S.frameBoxRadius ^ 2) ^ ((min 𝔰.ϱ j + 1) * min 𝔰.ϱ j) *
      (2 ^ (min 𝔰.ϱ j + 1) * (S.b ^ (6 * 𝔰.n + 2)) ^ (2 * (j - min 𝔰.ϱ j))) ^ 𝔰.k /
      ‖(subframeBlock (min_le_left 𝔰.ϱ j) (realFrameGram (S.ratToInf γ v))).det‖ ^
        (𝔰.k + min 𝔰.ϱ j))

variable {S j}

/-- The columns of `l` lie in `Λ ∩ X₀`, where `Λ` is the lattice of the class `c`, and modulo the
isotropic space the frame of `p` is that of `p₀` moved in `X₀` by `S.M • l` times the first
`min ϱ j` rows of the matrix of products of `γ`. -/
def IsLatticeTranslate (c : S.Classes) (γ p₀ p : S.G E) (l : Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E) :
    Prop :=
  IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix l) ∧
    (frameImage (p : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).toRows₂ =
      (frameImage (p₀ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).toRows₂ +
        fromRows (fromRows (S.M • (l * (isotropicRows (S.frameProducts γ)).submatrix
          (initialIsotropicIndex j) id)) 0) 0

@[fun_prop]
lemma measurable_eichlerShift : Measurable (S.eichlerShift j) := by
  have h_of : Continuous fun A : Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ ↦ of A := continuous_id
  unfold eichlerShift
  exact Continuous.measurable (by fun_prop)

/-- At every place a shift `eichlerShift` is a unipotent element that fixes the frame. -/
lemma eichlerShift_mem (x : InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ) (v : InfinitePlace E) :
    S.eichlerShift j x v ∈ besselU0 :=
  unipotentOf_mem_besselU0 _

/-- Let `p` be a lattice translate of `p₀` by `q`, for the lattice of the class `c` and the matrix
of products of `γ`. In the unit frame at the place `v`, the parts in `X₀` of the two frames
(`frameX₀Part`) differ by the conjugate transpose of the rescaled point `conjColumnsAtInfinity q`
times the first `min ϱ j` isotropic rows of products of `γ`. -/
lemma IsLatticeTranslate.frameX₀Part_eq {p p₀ : S.G E} {q : Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E}
    (hq : IsLatticeTranslate c γ p₀ p q) (v : InfinitePlace E) :
    frameX₀Part (S.ratToInf p v) = frameX₀Part (S.ratToInf p₀ v) +
      ((S.shiftScaling j v)ᴴ * of (conjColumnsAtInfinity E 𝔰 (Fin (min 𝔰.ϱ j)) q v))ᴴ *
        (isotropicRows (realFrameGram (S.ratToInf γ v))).submatrix (initialIsotropicIndex j)
          id := by
  ext a b
  obtain ⟨-, hq_eq⟩ := hq
  have h_entry : p.1.1 (𝔰.indexX₀ a) (𝔰.besselFrame b) = p₀.1.1 (𝔰.indexX₀ a) (𝔰.besselFrame b) +
      S.M * ∑ l, q a l * S.frameProducts γ (initialIsotropicIndex j l).castSucc b := by
    have h_translate_entry := congrFun₂ hq_eq (.inl (.inl a)) b
    simpa [Matrix.mul_apply] using h_translate_entry
  have h_term (l : Fin (min 𝔰.ϱ j)) :
      S.M * (Φ v (q a l) * Φ v (S.frameProducts γ (initialIsotropicIndex j l).castSucc b)) *
          S.basisScale v (𝔰.besselFrame b) =
        Φ v (q a l) * (S.M / S.basisScale v (.inl (initialIsotropicIndex j l))) *
          realFrameGram (S.ratToInf γ v) (initialIsotropicIndex j l).castSucc b := by
    have h_scale : S.basisScale v (.inl (initialIsotropicIndex j l)) =
        S.realM v ^ (𝔰.ϱ - initialIsotropicIndex j l) / √S.N := by simp [basisScale]
    have h_sqrt : (S.N : ℂ) = √S.N * √S.N := by
      rw [← Complex.ofReal_mul, mul_self_sqrt S.N.cast_nonneg, Complex.ofReal_natCast]
    have h_ne : (√S.N : ℂ) ≠ 0 := by simp [Nat.Prime.ne_zero]
    simp only [realFrameGram_ratToInf, basisScale_besselFrame, h_scale, val_castSucc]
    push_cast
    rw [h_sqrt]
    field_simp
  have h_one : S.basisScale v (𝔰.indexX₀ a) = 1 := by simp [basisScale]
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.add_apply, Matrix.mul_apply]
  simp only [shiftScaling, mul_diagonal, Matrix.conjTranspose_apply, Matrix.of_apply, conjColumnsAtInfinity_apply,
    star_star, Matrix.submatrix_apply, id_eq, ← h_term]
  simp [frameX₀Part, inclMatrix, Matrix.mul_apply, Matrix.one_apply, h_entry, add_mul, mul_sum, sum_mul,
    h_one, -Nat.cast_mul]

/-- **The shifted points.** Let `p` be a lattice translate of `p₀` by `q`, both with the matrix of
products `frameProducts γ`. Let `u` lie in `besselU0`, and let `s` be `eichlerShift j x v`. Then the
parts in `X₀` (`frameX₀Part`) of the frames of `(u s)⁻¹ p` and of `u⁻¹ p₀` at `v` differ by a
product. The first factor is the conjugate transpose of the point `conjColumnsAtInfinity q + x`,
rescaled by `shiftScaling j v`. The second factor is the first `min ϱ j` isotropic rows of products
of `γ`. -/
lemma frameX₀Part_eichlerShift_inv_mul {p p₀ : S.G E} (hp : S.frameProducts p = S.frameProducts γ)
    (hp₀ : S.frameProducts p₀ = S.frameProducts γ) {q : Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E}
    (hq : IsLatticeTranslate c γ p₀ p q) (v : InfinitePlace E) {u : 𝔰.G₁} (hu : u ∈ besselU0)
    (x : InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ) :
    frameX₀Part ((u * S.eichlerShift j x v)⁻¹ * S.ratToInf p v) =
      frameX₀Part (u⁻¹ * S.ratToInf p₀ v) +
        ((S.shiftScaling j v)ᴴ * of ((conjColumnsAtInfinity E 𝔰 (Fin (min 𝔰.ϱ j)) q + x) v))ᴴ *
          (isotropicRows (realFrameGram (S.ratToInf γ v))).submatrix (initialIsotropicIndex j)
            id := by
  obtain ⟨t, rfl⟩ : ∃ t : 𝔰.UnipotentParams, u = unipotentOf t :=
    mem_besselU0_iff_unipotentOf.1 hu
  have h_rows (Z : 𝔰.FrameMatrix) :
      (inclMatrix ℂ (initialIsotropicIndex j))ᴴ * isotropicRows Z = (isotropicRows Z).submatrix
        (initialIsotropicIndex j) id := by
    ext l b
    simp [inclMatrix, Matrix.mul_apply, Matrix.one_apply]
  set Z : 𝔰.FrameMatrix := realFrameGram (S.ratToInf γ v) with hZ
  have h_moved : frameX₀Part ((unipotentOf t * S.eichlerShift j x v)⁻¹ * S.ratToInf p v) =
      frameX₀Part (S.ratToInf p v) + t.1ᴴ * isotropicRows Z +
        ((S.shiftScaling j v)ᴴ * of (x v))ᴴ * (isotropicRows Z).submatrix (initialIsotropicIndex j)
          id := by
    rw [_root_.mul_inv_rev, mul_assoc, eichlerShift, frameX₀Part_unipotentOf_inv_mul,
      realFrameGram_inv_mul_ratToInf hu hp, frameX₀Part_unipotentOf_inv_mul,
      realFrameGram_ratToInf_congr hp, conjTranspose_mul (inclMatrix ℂ _),
      Matrix.mul_assoc _ _ᴴ, h_rows]
  have h_base : frameX₀Part ((unipotentOf t)⁻¹ * S.ratToInf p₀ v) =
      frameX₀Part (S.ratToInf p₀ v) + t.1ᴴ * isotropicRows Z := by
    rw [frameX₀Part_unipotentOf_inv_mul, realFrameGram_ratToInf_congr hp₀]
  rw [h_moved, h_base, hq.frameX₀Part_eq, Pi.add_apply, ← of_add_of, Matrix.mul_add,
    conjTranspose_add, Matrix.add_mul]
  abel

/-- Two terms with the same matrix of products differ, in the middle part of the frame, by vectors
of `X₀`: in the basis of the lattice of `c`, the difference is `S.classCoordX₀ c` times the
difference of the rational coordinates in `X₀`, taken as finite adeles. -/
lemma frameMiddle_translateByClassReps_sub {p p' : S.G E}
    (hZ : S.frameProducts p' = S.frameProducts p) :
    frameMiddle (S.translateByClassReps c c' p') - frameMiddle (S.translateByClassReps c c' p) =
      S.classCoordX₀ c * finAdeleMatrix
        (frameMiddle (p' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) -
          frameMiddle (p : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E)).toRows₁ := by
  have hz_eq (b : Fin (𝔰.ϱ + 1)) :
      (p' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) 𝔰.z (𝔰.besselFrame b) =
        (p : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) 𝔰.z (𝔰.besselFrame b) := by
    simpa [frameGram, splitGram, middleGram, Matrix.mul_apply, Nat.Prime.ne_zero] using
      congrFun₂ hZ 𝔰.top b
  ext r b
  simp [frameMiddle_translateByClassReps, hz_eq, Matrix.mul_apply, mul_sub]

end

omit [HasPrimitiveRoot5040 E] in
/-- If `γ` has cell rank `j`, the products of `e₁, …, e_i, z` (`i = min ϱ j`) with their images
form an invertible matrix at every infinite place. -/
lemma HasCellRank.det_subframeBlock_ne_zero (h_rank : S.HasCellRank j γ) (v : InfinitePlace E) :
    (subframeBlock (min_le_left 𝔰.ϱ j) (realFrameGram (S.ratToInf γ v))).det ≠ 0 := by
  have hδ : 0 < ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ := by
    simpa using h_rank.leadingMinor_ne_zero
  have hκ : 1 ≤ |S.realM v| := one_le_abs_realM v
  have hN : 0 < S.N := S.N_prime.pos
  rw [← norm_pos_iff, h_rank.norm_det_subframeBlock]
  positivity

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in
/-- Let `γ` have cell rank `j` (`HasCellRank`), let `ξ` be the first `min ϱ j` isotropic rows of
`frameProducts γ`, and let `p₀`, `p` have the same matrix of products as `γ`. Suppose the middle
parts (`frameMiddle`) of the frames moved by `translateByClassReps c c' p` and
`translateByClassReps c c' p₀` differ row by row by `M` times `Ô`-linear combinations of the rows of
`ξ`, taken as finite adeles (`finAdeleMatrix`). Then `p` is a lattice translate of `p₀`. -/
lemma HasCellRank.exists_isLatticeTranslate (h_rank : S.HasCellRank j γ) {p₀ p : S.G E}
    (hZ₀ : S.frameProducts p₀ = S.frameProducts γ) (hZ : S.frameProducts p = S.frameProducts γ)
    (h_rows : ∀ r : 𝔰.MiddleIndex,
      (frameMiddle (S.translateByClassReps c c' p) - frameMiddle
        (S.translateByClassReps c c' p₀))ᴴ.col r ∈
        S.ideleM • colLattice (Ô E)
          (finAdeleMatrix ((isotropicRows (S.frameProducts γ)).submatrix (initialIsotropicIndex j)
            id))ᴴ) :
    ∃ l : Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E, IsLatticeTranslate c γ p₀ p l := by
  -- The rows of `ξ` are independent, so the adelic coefficients `W` come from a rational `l`.
  set ξ : Matrix (Fin (min 𝔰.ϱ j)) (Fin (𝔰.ϱ + 1)) E :=
    (isotropicRows (S.frameProducts γ)).submatrix (initialIsotropicIndex j) id with hξ
  let ξ' : Matrix (Fin (𝔰.ϱ + 1)) (Fin (min 𝔰.ϱ j)) E :=
    (paddedLeading j (S.frameProducts γ))⁻¹.submatrix id (castSucc ∘ initialIsotropicIndex j)
  have h_inv : ξ * ξ' = 1 := by
    ext a b
    have ha : a.val < j.val := a.2.trans_le (min_le_right _ _)
    simpa [hξ, ξ', paddedLeading, Matrix.mul_apply, ha, Matrix.one_apply, Fin.ext_iff] using
      congrFun₂ h_rank.paddedLeading_mul_inv (initialIsotropicIndex j a).castSucc
        (initialIsotropicIndex j b).castSucc
  have h_eq : S.frameProducts p = S.frameProducts p₀ := hZ.trans hZ₀.symm
  set x : Matrix 𝔰.κ (Fin (𝔰.ϱ + 1)) E := (frameMiddle p.1.1 - frameMiddle p₀.1.1).toRows₁ with hx
  rw [frameMiddle_translateByClassReps_sub h_eq, ← colLattice_smul] at h_rows
  obtain ⟨W, hW_int, hW⟩ := exists_isIntMatrix_mul_eq_of_col_mem h_rows
  have h_adelic : S.classCoordX₀ c * finAdeleMatrix x = (S.M : 𝔸f E) • (Wᴴ * finAdeleMatrix ξ) := by
    rw [← conjTranspose_conjTranspose (S.classCoordX₀ c * finAdeleMatrix x), ← hW]
    simp [Units.smul_def, ideleM_val]
  let l : Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E := (S.M : E)⁻¹ • (x * ξ')
  have hl : S.classCoordX₀ c * finAdeleMatrix l = Wᴴ := by
    have h_cancel : (((S.M : E)⁻¹ : E) : 𝔸f E) * (S.M : 𝔸f E) = 1 := by
      simpa [Nat.Prime.ne_zero, -Nat.cast_mul] using
        (map_mul (algebraMap E (𝔸f E)) (S.M : E)⁻¹ S.M).symm
    rw [finAdeleMatrix_smul, finAdeleMatrix_mul, Matrix.mul_smul, ← Matrix.mul_assoc, h_adelic,
      Matrix.smul_mul, Matrix.mul_assoc, ← finAdeleMatrix_mul, h_inv, smul_smul, h_cancel]
    simp
  have h_rational : x = S.M • (l * ξ) := by
    -- `classCoordX₀ c` has a left inverse, so it is enough to compare coordinates.
    have h_coords : S.classCoordX₀ c * finAdeleMatrix x =
        S.classCoordX₀ c * finAdeleMatrix ((S.M : E) • (l * ξ)) := by
      simp [h_adelic, finAdeleMatrix_smul, ← Matrix.mul_assoc, hl]
    rw [← Nat.cast_smul_eq_nsmul E]
    exact Matrix.map_injective (algebraMap E (𝔸f E)).injective
      (mul_right_injective_of_inv _ _ (gram_classCoordX₀ c) h_coords)
  refine ⟨l, by simpa only [hl] using hW_int.conjTranspose, ?_⟩
  rw [← hξ, ← h_rational]
  ext (⟨i | i⟩ | i) b
  · simp [hx]
  · simpa [frameGram, splitGram, middleGram, Matrix.mul_apply, S.N_prime.ne_zero] using
      congrFun₂ h_eq 𝔰.top b
  · simpa [frameGram, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ h_eq i.castSucc b

omit [S.IsAdmissible] in
/-- Let `γ` have cell rank `j` and lie over the block `(c, s, c')`, let `Λ` be the lattice of the
class `c` and `A` the span of the isotropic vectors `e_a` of the frame. A term `p` is a lattice
translate of `p₀` by `l` if `l` has columns in `Λ ∩ X₀` and, modulo `A`, the frame of `p` is that of
`p₀` moved in `X₀` by `M l` times the first `min ϱ j` rows of products of `γ`. If the sum of `w` is
at most `bound` over every subset `B` of the orbit of `γ` that consists of translates of one of its
points, then the sum over the orbit is at most `isotropicRowsIndex ^ k * bound`, as the orbit falls
into at most `isotropicRowsIndex ^ k` such sets. -/
lemma tsum_orbit_le_of_isLatticeTranslate (h_over : γ ∈ S.termsOver c s c')
    (h_rank : S.HasCellRank j γ) (w : S.G E → ℝ≥0∞) (bound : ℝ≥0∞)
    (h_coset : ∀ B : Set (S.G E), B ⊆ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c') →
      ∀ p₀ ∈ B, ∀ l : S.G E → Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E,
        (∀ p ∈ B, IsLatticeTranslate c γ p₀ p (l p)) → ∑' p : B, w p ≤ bound) :
    ∑' p : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'), w p ≤
      .ofReal (S.isotropicRowsIndex j (S.translateByClassReps c c' γ) ^ 𝔰.k) * bound := by
  classical
  -- The middle parts of the frames differ by `k` rows in a basis of `Λ ∩ X₀`. These rows lie in `M`
  -- times the larger lattice in the definition of `isotropicRowsIndex`; colour them modulo `M`
  -- times the smaller one. `a` is a basis of `Λ ∩ X₀`, and `Q` is an integral left inverse of its
  -- coordinates.
  obtain ⟨a, -, ha, Q, hQ, hQa⟩ :=
    exists_preimageLattice_eq_colLattice (R := Ô E) ⟨_, gram_classCoordX₀ c⟩
  -- `D p` is the change of the middle part of the frame from `γ` to `p`, and `Z` is the matrix of
  -- products of `γ` in the basis of the lattice.
  let D (p : S.G E) : Matrix 𝔰.MiddleIndex (Fin (𝔰.ϱ + 1)) (𝔸f E) :=
    frameMiddle (S.translateByClassReps c c' p) - frameMiddle (S.translateByClassReps c c' γ)
  let Z : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) (𝔸f E) :=
    (S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ)
  let latticeBelow : Submodule (Ô E) (Fin (𝔰.ϱ + 1) → 𝔸f E) :=
    colLattice (Ô E) (Z.submatrix (fun b : IndexBelow j ↦ b.1.castSucc) _root_.id)ᴴ
  have h_index : relIndex (S.ideleM • latticeBelow.toAddSubgroup)
      (S.ideleM • (colLattice (Ô E) (isotropicRows Z)ᴴ).toAddSubgroup) ≠ 0 :=
    ((relIndex_pointwise_smul S.ideleM ..).trans_gt (isotropicRowsIndex_pos h_over h_rank)).ne'
  have h_mem_all (p : S.G E) (hp : p ∈ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'))
      (i : 𝔰.κ) : (Q * D p)ᴴ.col i ∈ S.ideleM • colLattice (Ô E) (isotropicRows Z)ᴴ :=
    col_conjTranspose_mul_mem hQ (col_frameMiddle_sub_mem hp) i
  have h_card : card 𝔰.κ = 𝔰.k := by simp
  rw [isotropicRowsIndex, submoduleIndex, ← relIndex_pointwise_smul S.ideleM, ← h_card]
  refine tsum_le_relIndex_pow_mul (fun p ↦ (Q * D p)ᴴ.col) h_index h_mem_all w bound
    fun B hB p₀ hp₀ h_colour ↦ ?_
  have hZ {p : S.G E} (hp : p ∈ B) : S.frameProducts p = S.frameProducts γ :=
    frameProducts_eq_of_mem_doubleCoset (hB hp)
  have h_basis {p : S.G E} (hp : p ∈ B) : S.classCoordX₀ c * a.1 * (Q * D p) = D p := by
    have hQ_inv : Q * S.classCoordX₀ c = (a⁻¹).1 :=
      (Units.inv_eq_of_mul_eq_one_left (by rw [Matrix.mul_assoc, hQa])).symm
    simp [D, frameMiddle_translateByClassReps_sub (hZ hp), ← Matrix.mul_assoc Q, hQ_inv,
      Matrix.mul_assoc,
      ← Matrix.mul_assoc a.1]
  have h_rows_le : latticeBelow ≤ colLattice (Ô E)
    ((isotropicRows Z).submatrix (initialIsotropicIndex j) _root_.id)ᴴ :=
    colLattice_le fun ⟨b, hb⟩ ↦ col_mem_colLattice (⟨b, lt_min b.2 hb⟩ : Fin (min 𝔰.ϱ j))
  -- Two terms of one colour differ by `M` times the smaller lattice, so are lattice translates.
  have h_translate (p : S.G E) (hp : p ∈ B) :
      ∃ l : Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E, IsLatticeTranslate c γ p₀ p l := by
    refine h_rank.exists_isLatticeTranslate (c' := c') (hZ hp₀) (hZ hp) fun r ↦ ?_
    have h_diff : frameMiddle (S.translateByClassReps c c' p) - frameMiddle
      (S.translateByClassReps c c' p₀) =
        S.classCoordX₀ c * a.1 * (Q * D p - Q * D p₀) := by
      rw [Matrix.mul_sub, h_basis hp, h_basis hp₀, sub_sub_sub_cancel_right]
    have h_mem (i : 𝔰.κ) : (Q * D p - Q * D p₀)ᴴ.col i ∈
        S.ideleM • colLattice (Ô E) ((isotropicRows Z).submatrix (initialIsotropicIndex j)
          _root_.id)ᴴ := by
      rw [conjTranspose_sub]
      exact Set.smul_set_mono h_rows_le (h_colour p hp p₀ hp₀ i)
    rw [h_diff]
    simpa [Z, frameGram_translateByClassReps] using! col_conjTranspose_mul_mem ha h_mem r
  choose! l hl using h_translate
  exact h_coset B hB p₀ hp₀ l hl

/-- Let the terms of `B` lie in the orbit of `γ` and be lattice translates of `p₀` with parameters
`l`. The frames of the terms with one lattice point `q` differ by vectors of the isotropic space. So
by packing, for `γ` over the block `(c, s, c')` and any exponent `i`, the sum of their weights
`schurWeight` at `y` is at most `tailScale` times a common bound `C` for the products over the
places of the powers `-(k + i)` of the ratios of the volumes (`volumeRatio`). -/
lemma tsum_schurWeight_fibre_le {B : Set (S.G E)}
    (hB : B ⊆ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c')) {p₀ : S.G E}
    {l : S.G E → Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E}
    (hl : ∀ p ∈ B, IsLatticeTranslate c γ p₀ p (l p))
    {y : NumberField.InfinitePlace E → 𝔰.G₁} (h_over : γ ∈ S.termsOver c s c')
    (q : Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E) {i : ℕ} {C : ℝ≥0∞}
    (hC : ∀ p ∈ B, l p = q →
      ∏ v : NumberField.InfinitePlace E,
        ENNReal.ofReal ((volumeRatio (S.ratToInf p v) (y v))⁻¹ ^ (𝔰.k + i)) ≤ C) :
    ∑' p : {p ∈ B | l p = q}, S.schurWeight c' p i y ≤ .ofReal S.tailScale * C := by
  have h_term (p : {p ∈ B | l p = q}) (_ : S.schurWeight c' p i y ≠ 0) :
      S.schurWeight c' p i y ≤ S.classCutoff c' ((S.ratToInf p)⁻¹ * y) * C := by
    obtain ⟨p, hp_mem, hp_point⟩ := p
    grw [schurWeight, boxCutoff, Set.indicator_le_self .., hC p hp_mem hp_point]
  have h_box (p : {p ∈ B | l p = q}) (hp : S.schurWeight c' p i y ≠ 0) :
      (S.ratToInf p)⁻¹ * y ∈ S.boxedPoints :=
    Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul hp)
  -- `V` is the space of `n`-tuples of vectors of the isotropic space, seen from `y`.
  let V : Submodule ℝ (NumberField.InfinitePlace E → Fin 𝔰.n → EuclideanSpace ℂ 𝔰.BesselIndex) :=
    (piMap fun v ↦ Fintype.linearCombination ℂ (fun a : Fin 𝔰.ϱ ↦ frameVector (y v) a.castSucc)
      |>.restrictScalars ℝ |>.compLeft (Fin 𝔰.n)).range
  -- `10 ^ 5 * n ^ 9 * numInfPlaces E` is the exponent of `b` up to which `pow_le_tailScale` bounds
  -- by `S.tailScale`.
  have h_dim : 6 * 𝔰.n ^ 2 * Module.finrank ℝ V ≤ 10 ^ 5 * 𝔰.n ^ 9 * numInfPlaces E := by
    grw [finrank_range_le]
    simp [Module.finrank_pi_fintype]
    lia
  have h_differ (p : {p ∈ B | l p = q}) (_ : S.schurWeight c' p i y ≠ 0) (p₁ : {p ∈ B | l p = q})
      (_ : S.schurWeight c' p₁ i y ≠ 0) :
      (fun v ↦ frameVector ((S.ratToInf p v)⁻¹ * y v)) -
        (fun v ↦ frameVector ((S.ratToInf p₁ v)⁻¹ * y v)) ∈ V := by
    obtain ⟨p, hp_mem, hp_point⟩ := p
    obtain ⟨p₁, hp₁_mem, hp₁_point⟩ := p₁
    obtain ⟨-, hp_eq⟩ := hl p hp_mem
    obtain ⟨-, hp₁_eq⟩ := hl p₁ hp₁_mem
    have h_rows : (frameImage p.1.1).toRows₂ = (frameImage p₁.1.1).toRows₂ := by
      rw [hp_eq, hp₁_eq, hp_point, hp₁_point]
    exact ⟨_, funext₂ fun v _ ↦ (frameVector_sub_eq_sum h_rows ..).symm⟩
  have h_lie (p : {p ∈ B | l p = q}) (_ : S.schurWeight c' p i y ≠ 0) :
      p.1 ∈ S.termsOver c s c' :=
    termsOver.of_mem_doubleCoset (hB p.2.1) h_over
  have h_size (p : {p ∈ B | l p = q}) (hp : S.schurWeight c' p i y ≠ 0)
      (v : NumberField.InfinitePlace E) :
      besselLength (((S.ratToInf p)⁻¹ * y) v) ≤ S.b ^ (6 * 𝔰.n + 2) * 1 :=
    (inCut_of_mem_boxedPoints (h_box p hp) v).trans_eq (mul_one _).symm
  refine (tsum_le_of_le_classCutoff_mul le_rfl (fun _ ↦ Subtype.ext) h_lie h_size h_term
    h_differ).trans ?_
  grw [one_pow, mul_one, ← pow_mul, pow_le_tailScale h_dim]

omit [HasPrimitiveRoot5040 E] in
/-- **The kernel at one place.** Let `γ` have cell rank `j`, let `i = min ϱ j`, let `y` be boxed,
and let `Z` be the matrix of products of `γ` in the unit frame at `v`. Let `g₀` have the products
`Z`, with a norm-one pair from `j`. There is a measurable `φ` on `X₀ ^ i` with integral at most
`kernelBound j γ v` such that `volumeRatio g (y v) ^ (-(k + i)) ≤ φ A` for every `g` with the same
two properties whose frame differs in `X₀` from that of `g₀` by the rescaled point `A` times the
first `i` rows of `Z`. -/
lemma HasCellRank.exists_majorant_lintegral_le_kernelBound (h_rank : S.HasCellRank j γ)
    {y : InfinitePlace E → 𝔰.G₁} (hy : y ∈ S.boxedPoints) (v : InfinitePlace E) {g₀ : 𝔰.G₁}
    (hg₀_gram : realFrameGram g₀ = realFrameGram (S.ratToInf γ v))
    (hg₀_pair : NormOnePairOccursFrom j g₀) :
    ∃ φ : (Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ) → ℝ≥0∞, Measurable φ ∧
      ∫⁻ A : Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ, φ A ≤ .ofReal (S.kernelBound j γ v) ∧
      ∀ (g : 𝔰.G₁) (A : Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ),
        realFrameGram g = realFrameGram (S.ratToInf γ v) → NormOnePairOccursFrom j g →
        frameX₀Part g = frameX₀Part g₀ + ((S.shiftScaling j v)ᴴ * of A)ᴴ *
          (isotropicRows (realFrameGram (S.ratToInf γ v))).submatrix (initialIsotropicIndex j) id →
        .ofReal ((volumeRatio g (y v))⁻¹ ^ (𝔰.k + min 𝔰.ϱ j)) ≤ φ A := by
  have h_box : y v ∈ frameBox S.frameBoxRadius := mem_frameBox_of_mem_boxedPoints hy v
  have h_cut : InCut (y v) S.b := inCut_of_mem_boxedPoints hy v
  have h_seven : 7 ≤ 𝔰.k := by
    have h_base : 2 ^ 9 ≤ (2 * 𝔰.ϱ + 2) ^ 9 := Nat.pow_le_pow_left (by lia) 9
    grind [S.pow_le_k]
  have h_block : (subframeBlock (min_le_left 𝔰.ϱ j) (realFrameGram (S.ratToInf γ v))).det ≠ 0 :=
    h_rank.det_subframeBlock_ne_zero v
  obtain ⟨φ₀, h_meas, h_int, h_le⟩ := exists_majorant_volumeRatio_inv_pow (min_le_left 𝔰.ϱ j)
    h_box h_cut j.is_le (hij := rfl) h_seven hg₀_gram hg₀_pair h_block
  -- Pass to the parameters of the shift; the term `+ 0` is the form that `lintegral_comp_mul_add`
  -- takes.
  refine ⟨fun A ↦ φ₀ ((S.shiftScaling j v)ᴴ * of A + 0), h_meas.comp (Continuous.measurable ?_),
    ?_, fun g A hg_gram hg_pair hg_part ↦ h_le g _ hg_gram hg_pair ?_⟩
  · have h_of : Continuous fun A : Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ ↦ of A := continuous_id
    show Continuous fun A : Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ ↦ (S.shiftScaling j v)ᴴ * of A + 0
    fun_prop
  · -- The change of variables brings in the Jacobian that `kernelBound` carries.
    have h_det : (S.shiftScaling j v)ᴴ.det ≠ 0 := by
      simp [shiftScaling, basisScale, prod_eq_zero_iff, Nat.Prime.ne_zero]
    have h_card : card 𝔰.κ = 𝔰.k := by simp
    refine (lintegral_comp_mul_add h_det 0 h_meas).trans_le ?_
    grw [h_int, det_conjTranspose, norm_star, h_card, kernelBound, ofReal_mul (by positivity)]
  · rw [hg_part, Matrix.add_mul, Matrix.mul_assoc, mul_inclMatrix ((isotropicRows _).submatrix _ _)]
    congr 2
    · exact congrArg conjTranspose (add_zero _).symm
    · ext a b
      simp

/-- **From cosets to a lattice.** Let `γ` be a term of cell rank `j` over the block `(c, s, c')`,
let `i = min ϱ j` and let `Λ` be the lattice of `c`. Let `B` be a set of terms of the orbit of `γ`,
each a lattice translate of `p₀ ∈ B`: the matrix `l p` has columns in `Λ ∩ X₀` and, modulo the
isotropic space, the frame of `p` is that of `p₀` moved in `X₀` by `M * l p` times the first `i`
rows of products of `γ`. Let `u v` be unipotent and fix the frame at every place `v`, and let `y` be
boxed. There is a measurable `φ` whose integral is at most the product of the explicit numbers
`kernelBound j γ v`, which bound the integrals of its local factors, such that for every `x` the sum
over `B` of the weights `schurWeight` at `u * eichlerShift j x * y` is at most `S.tailScale` times
the sum of `φ` over the translate by `x` of the lattice `(Λ ∩ X₀) ^ i` (`columnLattice`). -/
lemma exists_tsum_schurWeight_le {B : Set (S.G E)}
    (hB : B ⊆ doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c')) {p₀ : S.G E}
    (hp₀ : p₀ ∈ B) {l : S.G E → Matrix 𝔰.κ (Fin (min 𝔰.ϱ j)) E}
    (hl : ∀ p ∈ B, IsLatticeTranslate c γ p₀ p (l p)) {u y : NumberField.InfinitePlace E → 𝔰.G₁}
    (hu : ∀ v : NumberField.InfinitePlace E, u v ∈ besselU0)
    (h_over : γ ∈ S.termsOver c s c') (h_rank : S.HasCellRank j γ) (hy : y ∈ S.boxedPoints) :
    ∃ φ : (NumberField.InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ) → ℝ≥0∞, Measurable φ ∧
      ∫⁻ x : NumberField.InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ, φ x ≤
        ∏ v : NumberField.InfinitePlace E, .ofReal (S.kernelBound j γ v) ∧
      ∀ x : NumberField.InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ,
        ∑' p : B, S.schurWeight c' p (min 𝔰.ϱ j) (u * S.eichlerShift j x * y) ≤
          .ofReal S.tailScale * ∑' w : S.columnLattice (Fin (min 𝔰.ϱ j)) c, φ (w +ᵥ x) := by
  -- `φ` is the product of the kernels at the places for the base point `u⁻¹ p₀`. The terms with one
  -- lattice point are then summed by packing.
  have hZ {p : S.G E} (hp : p ∈ B) : S.frameProducts p = S.frameProducts γ :=
    frameProducts_eq_of_mem_doubleCoset (hB hp)
  have h_pair {p : S.G E} (hp : p ∈ B) (v : InfinitePlace E) {g : 𝔰.G₁} (hg : g ∈ besselU0) :
      NormOnePairOccursFrom j (g⁻¹ * S.ratToInf p v) :=
    ((h_rank.of_mem_doubleCoset (hB hp)).normOnePairOccursFrom.ratToInf v).besselU_mul
      (inv_mem hg.1)
  choose φ₀ hφ₀_meas hφ₀_int hφ₀_le using fun v : InfinitePlace E ↦
    h_rank.exists_majorant_lintegral_le_kernelBound hy v
      (realFrameGram_inv_mul_ratToInf (hu v) (hZ hp₀)) (h_pair hp₀ v (hu v))
  refine ⟨fun x ↦ ∏ v : InfinitePlace E, φ₀ v (x v),
    Finset.measurable_prod _ fun v _ ↦ (hφ₀_meas v).comp (measurable_pi_apply v), ?_, fun x ↦ ?_⟩
  · rw [volume_pi, lintegral_pi_prod _ hφ₀_meas]
    exact Finset.prod_le_prod fun v _ ↦ hφ₀_int v
  -- The kernel at the shifted lattice point of `p` bounds the ratio of the volumes of `p`.
  have h_ratio {p : S.G E} (hp : p ∈ B) (v : InfinitePlace E) :
      .ofReal ((volumeRatio (S.ratToInf p v) (u v * S.eichlerShift j x v * y v))⁻¹ ^
          (𝔰.k + min 𝔰.ϱ j)) ≤ φ₀ v ((conjColumnsAtInfinity E 𝔰 _ (l p) + x) v) := by
    have h_shift : u v * S.eichlerShift j x v ∈ besselU0 := mul_mem (hu v) (eichlerShift_mem x v)
    rw [volumeRatio_mul_left _ h_shift]
    exact hφ₀_le v _ _ (realFrameGram_inv_mul_ratToInf h_shift (hZ hp)) (h_pair hp v h_shift)
      (frameX₀Part_eichlerShift_inv_mul (hZ hp) (hZ hp₀) (hl p hp) v (hu v) x)
  -- Sort the terms by their lattice point and sum each fibre by packing.
  let point (p : B) : S.columnLattice (Fin (min 𝔰.ϱ j)) c :=
    ⟨conjColumnsAtInfinity E 𝔰 _ (l p), mem_columnLattice.2 ⟨l p, (hl p p.2).1, rfl⟩⟩
  rw [← ENNReal.tsum_fiberwise _ point, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ⟨_, q, hq_int, rfl⟩ ↦ ?_
  let f (p : point ⁻¹' {⟨conjColumnsAtInfinity E 𝔰 _ q, ⟨q, hq_int, rfl⟩⟩}) : {p ∈ B | l p = q} :=
    ⟨p.1, p.1.2, conjColumnsAtInfinity_injective (congrArg Subtype.val p.2)⟩
  have hf : Function.Injective f := fun _ _ h_eq ↦
    Subtype.ext (Subtype.ext (congrArg Subtype.val h_eq :))
  refine (tsum_comp_le_tsum_of_injective (f := f) hf
    fun r ↦ S.schurWeight c' r (min 𝔰.ϱ j) (u * S.eichlerShift j x * y)).trans ?_
  refine tsum_schurWeight_fibre_le hB hl h_over q fun p hp hq ↦ ?_
  subst hq
  exact Finset.prod_le_prod fun v _ ↦ h_ratio hp v

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in
/-- The matrix `shiftScaling j v` is diagonal with entries `M / basisScale v (e_l)` for `l < i`. The
absolute value of its determinant is `(M √N) ^ i / |realM v| ^ ∑_{a < j} (ϱ - a)`, where
`i = min ϱ j`, `M = S.M` is the level, `N = S.N` is the number with `h(z, z) = -N`, and `S.realM v`
is the ratio of consecutive scales `basisScale` of the isotropic vectors. -/
lemma norm_det_shiftScaling (v : NumberField.InfinitePlace E) :
    ‖(S.shiftScaling j v).det‖ =
      (S.M * √S.N) ^ min 𝔰.ϱ j / |S.realM v| ^ ∑ a : Fin j, (𝔰.ϱ - a) := by
  -- The index `ϱ`, if it is below `j`, contributes `0` to the exponent.
  have h_exp : ∑ l : Fin (min 𝔰.ϱ j), (𝔰.ϱ - l) = ∑ a : Fin j, (𝔰.ϱ - a) := by
    refine sum_of_injective (castLE (min_le_right 𝔰.ϱ j)) (castLE_injective _) _ _
      (fun a ha ↦ ?_) fun _ ↦ rfl
    by_contra h_ne
    have ha_lt : a.val < min 𝔰.ϱ j := by lia
    exact ha ⟨⟨a, ha_lt⟩, rfl⟩
  have h_entry (l : Fin (min 𝔰.ϱ j)) :
      ‖(S.M / S.basisScale v (.inl (initialIsotropicIndex j l)) : ℂ)‖ =
        S.M * √S.N / |S.realM v| ^ (𝔰.ϱ - l) := by
    simp [basisScale, abs_of_nonneg, div_div_eq_mul_div, -Nat.cast_mul]
  rw [shiftScaling, det_diagonal, norm_prod, ← h_exp]
  simp only [h_entry]
  simp [prod_pow_eq_pow_sum, -Nat.cast_mul]

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` have cell rank `j ≥ 1`, let `i = min ϱ j`, and let `δ` be the image of the leading minor
of order `j` of `S.frameProducts γ` under the chosen embedding `Φ v` at the place `v`. The number
`kernelBound j γ v`, which bounds the integral over `X₀ ^ i` of the kernel of Schur's test at `v`,
is at most `((2 ρ²) ^ (i + 1) N ^ j / |δ|) ^ i` times the main factor
`((b ^ 13 / M²) ^ i N ^ (j - ϱ) / |δ|) ^ k`. Here `ρ = frameBoxRadius = b ^ (37 n)`, and the
truncated difference `j - ϱ` is `1` at the top rank `j = ϱ + 1` and `0` below. -/
lemma kernelBound_le (h_rank : S.HasCellRank j γ) (hj : j ≠ 0) (v : NumberField.InfinitePlace E) :
    S.kernelBound j γ v ≤
      ((2 * S.frameBoxRadius ^ 2) ^ (min 𝔰.ϱ j + 1) * S.N ^ j.1 /
          ‖Φ v (leadingMinor (S.frameProducts γ) j)‖) ^ min 𝔰.ϱ j *
        ((S.b ^ 13 / S.M ^ 2) ^ min 𝔰.ϱ j * S.N ^ (j - 𝔰.ϱ) /
          ‖Φ v (leadingMinor (S.frameProducts γ) j)‖) ^ 𝔰.k := by
  have hb : 2 ≤ S.b := two_le_b
  have hM : 2 ≤ S.M := two_le_M
  have hN : 0 < S.N := S.N_prime.pos
  have hδ : 0 < ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ := by
    simpa using h_rank.leadingMinor_ne_zero
  rw [kernelBound, h_rank.norm_det_subframeBlock, norm_det_shiftScaling]
  set δ : ℝ := ‖Φ v (leadingMinor (S.frameProducts γ) j)‖
  set θ : ℝ := S.b ^ (6 * 𝔰.n + 2) with hθ
  set w : ℝ := |S.realM v| ^ ∑ a : Fin j, (𝔰.ϱ - a)
  set i : ℕ := min 𝔰.ϱ j with hi
  have hw : 1 ≤ w := one_le_pow₀ (one_le_abs_realM v)
  have h_extra : j - i = j - 𝔰.ϱ := by lia
  -- The last column: `2 ^ (i + 1) θ ^ (2 (j - i)) ≤ b ^ (13 i)`, as `i ≥ 1`, and `i = ϱ` is
  -- large if `j > i`: then `2 ^ (i + 1) ≤ b ^ (i - 17)`, as `2 ^ 2 ≤ b`.
  have h_last : 2 ^ (i + 1) * θ ^ (2 * (j - 𝔰.ϱ)) ≤ (S.b ^ 13) ^ i := by
    have h_four : 2 ^ 2 ≤ S.b := by linarith [S.thousand_le_b]
    have h_exp : i - 17 * (j - 𝔰.ϱ) + (6 * 𝔰.n + 2) * (2 * (j - 𝔰.ϱ)) ≤ 13 * i := by
      obtain h_zero | h_one : j - 𝔰.ϱ = 0 ∨ j - 𝔰.ϱ = 1 := by lia
      · grind
      · grind [S.ten_pow_five_le_varrho]
    have h_two : i + 1 ≤ 2 * (i - 17 * (j - 𝔰.ϱ)) := by
      grind [S.ten_pow_five_le_varrho, val_ne_zero_iff.2 hj]
    calc 2 ^ (i + 1) * θ ^ (2 * (j - 𝔰.ϱ))
        ≤ (2 ^ 2) ^ (i - 17 * (j - 𝔰.ϱ)) * θ ^ (2 * (j - 𝔰.ϱ)) := by
          grw [pow_le_pow_right₀ one_le_two h_two, pow_mul 2]
      _ ≤ S.b ^ (i - 17 * (j - 𝔰.ϱ)) * θ ^ (2 * (j - 𝔰.ϱ)) := by gcongr
      _ = S.b ^ (i - 17 * (j - 𝔰.ϱ) + (6 * 𝔰.n + 2) * (2 * (j - 𝔰.ϱ))) := by
          rw [hθ, ← pow_mul, ← pow_add]
      _ ≤ (S.b ^ 13) ^ i := by grw [← pow_mul, pow_le_pow_right₀ S.one_le_b h_exp]
  -- The power `w` of `|realM v|` from the scales of the unit frame cancels in the `k`-th power and
  -- is dropped in the `i`-th power.
  have h_power : (S.N : ℝ) ^ j.1 = S.N ^ (j - 𝔰.ϱ) * S.N ^ i := by
    rw [← pow_add, ← h_extra, Nat.sub_add_cancel (min_le_right _ _)]
  have h_jacobian : ((S.M * √S.N) ^ i / w)⁻¹ ^ 2 = w ^ 2 / ((S.M ^ 2) ^ i * S.N ^ i) := by
    rw [inv_div, div_pow, pow_right_comm _ i 2, mul_pow, sq_sqrt (by positivity), mul_pow]
  calc ((S.M * √S.N) ^ i / w)⁻¹ ^ (2 * 𝔰.k) *
        ((2 * S.frameBoxRadius ^ 2) ^ ((i + 1) * i) * (2 ^ (i + 1) * θ ^ (2 * (j - i))) ^ 𝔰.k /
          (w ^ 2 / S.N ^ j.1 * δ) ^ (𝔰.k + i))
    _ = ((2 * S.frameBoxRadius ^ 2) ^ (i + 1) * S.N ^ j.1 / (w ^ 2 * δ)) ^ i *
        (2 ^ (i + 1) * θ ^ (2 * (j - 𝔰.ϱ)) * S.N ^ (j - 𝔰.ϱ) / ((S.M ^ 2) ^ i * δ)) ^ 𝔰.k := by
      rw [h_extra, pow_mul _ 2 𝔰.k, h_jacobian, pow_mul _ (i + 1), pow_add _ 𝔰.k, h_power]
      simp only [div_pow, mul_pow]
      field_simp
    _ ≤ ((2 * S.frameBoxRadius ^ 2) ^ (i + 1) * S.N ^ j.1 / (1 ^ 2 * δ)) ^ i *
        ((S.b ^ 13) ^ i * S.N ^ (j - 𝔰.ϱ) / ((S.M ^ 2) ^ i * δ)) ^ 𝔰.k := by gcongr
    _ = _ := by ring

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in
lemma kernelBound_nonneg (hb : 0 ≤ S.b) (v : NumberField.InfinitePlace E) :
    0 ≤ S.kernelBound j γ v := by
  unfold kernelBound
  positivity

omit [HasPrimitiveRoot5040 E] in
/-- Let `γ` be a term of cell rank `j ≥ 1` over the block `(c, s, c')` and let `i = min ϱ j`. The
number `kernelBound j γ v` bounds the integral over `X₀ ^ i` of the kernel of Schur's test at the
place `v`. Its product over the `f` infinite places is at most
`tailScale * (b ^ 13 / M²) ^ (i k f) * minorNorm ^ (-k / 2)`, where `minorNorm` is the absolute norm
of the leading minor of order `j` of `S.frameProducts γ`, divided by `N ^ (2 f)` if `j = ϱ + 1`. -/
lemma prod_kernelBound_le (h_over : γ ∈ S.termsOver c s c') (h_rank : S.HasCellRank j γ)
    (hj : j ≠ 0) :
    ∏ v : NumberField.InfinitePlace E, S.kernelBound j γ v ≤
      S.tailScale * (S.b ^ 13 / S.M ^ 2) ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E) *
        (√(S.minorNorm j γ))⁻¹ ^ 𝔰.k := by
  have hb : 2 ≤ S.b := two_le_b
  have hN : 0 < S.N := S.N_prime.pos
  set P : ℝ := ∏ v, ‖Φ v (leadingMinor (S.frameProducts γ) j)‖ with hP
  -- The minor is a nonzero integer of `E`.
  have h_one_le : 1 ≤ P := one_le_prod_norm_Φ (.det fun a b ↦ isIntegral_frameProducts h_over ..)
    h_rank.leadingMinor_ne_zero
  have h_sqrt : √(S.minorNorm j γ) = P / (S.N ^ (j - 𝔰.ϱ)) ^ numInfPlaces E := by
    rw [minorNorm, abs_norm_eq_prod_norm_sq, prod_pow, mul_assoc, pow_mul', ← div_pow,
      sqrt_sq (by positivity), pow_mul]
  have h_small : (((2 * S.frameBoxRadius ^ 2) ^ (min 𝔰.ϱ j + 1) * S.N ^ j.1) ^ numInfPlaces E / P) ^
      min 𝔰.ϱ j ≤ S.tailScale := by
    have h_exp : (37 * 𝔰.n * 2 + 1) * (min 𝔰.ϱ j + 1) + 60 * 𝔰.n * j ≤ 135 * 𝔰.n ^ 2 := by
      have h_min : min 𝔰.ϱ j + 1 ≤ 𝔰.n := Nat.succ_le_succ (min_le_left 𝔰.ϱ j)
      have h_le : j.1 ≤ 𝔰.n := j.is_le
      have h_sq : 𝔰.n ≤ 𝔰.n ^ 2 := Nat.le_self_pow two_ne_zero 𝔰.n
      calc _ ≤ (37 * 𝔰.n * 2 + 1) * 𝔰.n + 60 * 𝔰.n * 𝔰.n := by gcongr
        _ = 134 * 𝔰.n ^ 2 + 𝔰.n := by ring
        _ ≤ 135 * 𝔰.n ^ 2 := by linarith
    -- Here `frameBoxRadius = b ^ (37 n)`, `2 ≤ b` and `N ≤ b ^ (60 n)`.
    have h_base : (2 * S.frameBoxRadius ^ 2) ^ (min 𝔰.ϱ j + 1) * S.N ^ j.1 ≤
        S.b ^ (135 * 𝔰.n ^ 2) := by
      grw [frameBoxRadius, hb, N_le, ← pow_mul, ← pow_succ', ← pow_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ S.one_le_b h_exp
    calc _ ≤ ((S.b ^ (135 * 𝔰.n ^ 2)) ^ numInfPlaces E) ^ min 𝔰.ϱ j := by
          grw [← h_one_le, div_one, h_base]
      _ ≤ S.b ^ (135 * 𝔰.n ^ 2 * numInfPlaces E * 𝔰.ϱ) := by
          rw [← pow_mul, ← pow_mul, ← mul_assoc]
          exact pow_le_pow_right₀ S.one_le_b (by grw [min_le_left])
      _ ≤ S.tailScale := pow_le_tailScale (by lia)
  calc ∏ v : InfinitePlace E, S.kernelBound j γ v
      ≤ ∏ v : InfinitePlace E, ((2 * S.frameBoxRadius ^ 2) ^ (min 𝔰.ϱ j + 1) * S.N ^ j.1 /
            ‖Φ v (leadingMinor (S.frameProducts γ) j)‖) ^ min 𝔰.ϱ j *
          ((S.b ^ 13 / S.M ^ 2) ^ min 𝔰.ϱ j * S.N ^ (j - 𝔰.ϱ) /
            ‖Φ v (leadingMinor (S.frameProducts γ) j)‖) ^ 𝔰.k :=
        prod_le_prod₀ (fun v _ ↦ kernelBound_nonneg b_pos.le v) fun v _ ↦ kernelBound_le h_rank hj v
    _ = (((2 * S.frameBoxRadius ^ 2) ^ (min 𝔰.ϱ j + 1) * S.N ^ j.1) ^ numInfPlaces E / P) ^
          min 𝔰.ϱ j * (((S.b ^ 13 / S.M ^ 2) ^ min 𝔰.ϱ j * S.N ^ (j - 𝔰.ϱ)) ^
            numInfPlaces E / P) ^ 𝔰.k := by
        rw [prod_mul_distrib, prod_pow, prod_pow, Finset.prod_div_distrib, Finset.prod_div_distrib,
          Finset.prod_const, Finset.prod_const, card_univ]
    _ ≤ S.tailScale * (((S.b ^ 13 / S.M ^ 2) ^ min 𝔰.ϱ j * S.N ^ (j - 𝔰.ϱ)) ^
          numInfPlaces E / P) ^ 𝔰.k := by grw [h_small]
    _ = _ := by
        rw [h_sqrt, inv_div]
        ring

omit [S.IsAdmissible] [HasPrimitiveRoot5040 E] in
/-- The sum of the weights `schurWeight` over the orbit of `γ` is left invariant under the
subgroup `classUnipotent₀ c`, which permutes the orbit and fixes the frame. -/
lemma tsum_schurWeight_ratToInf_mul {i : ℕ} {u : S.G E} (hu : u ∈ S.classUnipotent₀ c)
    (y : NumberField.InfinitePlace E → 𝔰.G₁) :
    ∑' p : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
        S.schurWeight c' p i (S.ratToInf u * y) =
      ∑' p : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
        S.schurWeight c' p i y := by
  set orbit : Set (S.G E) := doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c') with h_orbit
  have h_image : (fun p : S.G E ↦ u • p) '' orbit = orbit := by
    rw [Set.image_smul, h_orbit, doubleCoset, ← smul_mul_assoc, ← smul_mul_assoc, smul_coe_set hu]
  conv_lhs => rw [← h_image, tsum_image (S.schurWeight c' · _ _) (by simp)]
  simp [schurWeight, volumeRatio, frameVolume_mul_left, ratToInf_mem_besselU0 hu.2]

set_option synthInstance.maxHeartbeats 200000 in
/-- **From the lattice to an integral.** Let `γ` have cell rank `j ≥ 1` (`HasCellRank`) and lie in
`termsOver c s c'`.

One factor `schurIntegral` of Schur's test (the integral of the box cutoff of `c` times the squared
norm of the cut Bessel function times `schurWeight`), summed over the orbit of `γ`, is at most
`unipotentCovolume * #BesselCoord` times `tailScale² (b ^ 13 / M²) ^ (i k f)
(isotropicRowsIndex / √minorNorm) ^ k`. Here `i = min ϱ j`, `k = |κ|` and `f` is the number of
infinite places. Let `Λ` be the lattice of `c` and `A` the span of the isotropic vectors `e_a`. Then
`isotropicRowsIndex` is the index, in the lattice of the rows of products of `Λ ∩ A` with the frame
of `translateByClassReps c c' γ = h_c⁻¹ γ h_c'`, of the part that comes from the `e_a` with
`a < j`. -/
lemma tsum_schurIntegral_le (h_over : γ ∈ S.termsOver c s c') (h_rank : S.HasCellRank j γ)
    (hj : j ≠ 0) :
    ∑' δ : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
        S.schurIntegral c c' δ (min 𝔰.ϱ j) ≤
      .ofReal (S.unipotentCovolume * (card S.BesselCoord * S.tailScale ^ 2 *
        (S.b ^ 13 / S.M ^ 2) ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E) *
        (S.isotropicRowsIndex j (S.translateByClassReps c c' γ) / √(S.minorNorm j γ)) ^ 𝔰.k)) := by
  -- Integrate in stages, averaging over the shifts with parameter in a fundamental domain `D` of
  -- the lattice. On each of the `isotropicRowsIndex ^ k` cosets the mean of the sum of the weights
  -- is at most `tailScale` times the integral of the kernel divided by the volume of `D`, which is
  -- at least `1`.
  have hτ : 2 ≤ S.tailScale := two_le_tailScale
  have hV : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  have hb : 0 < S.b := b_pos
  obtain ⟨D, -, hD, hD_vol, hD_finite⟩ :=
    S.exists_isAddFundamentalDomain_columnLattice (Fin (min 𝔰.ϱ j)) c
  set d : ℕ := min 𝔰.ϱ j * 𝔰.k * numInfPlaces E with hd
  set orbit : Set (S.G E) := doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c')
  set index : ℕ := S.isotropicRowsIndex j (S.translateByClassReps c c' γ)
  -- Instance search finds this only when it is asked directly.
  have : Measure.IsAddHaarMeasure
      (volume : Measure (NumberField.InfinitePlace E → Fin (min 𝔰.ϱ j) → 𝔰.κ → ℂ)) := inferInstance
  let F (y : NumberField.InfinitePlace E → 𝔰.G₁) : ℝ≥0∞ :=
    ∑' p : orbit, S.schurWeight c' p (min 𝔰.ϱ j) y
  set C : ℝ≥0∞ :=
    .ofReal (index ^ 𝔰.k) * (.ofReal S.tailScale * ∏ v, .ofReal (S.kernelBound j γ v)) with hC
  have h_mean (u : NumberField.InfinitePlace E → 𝔰.G₁) (hu : ∀ v, u v ∈ besselU0)
      (y : NumberField.InfinitePlace E → 𝔰.G₁) (hy : y ∈ S.boxedPoints) :
      ∫⁻ x in D, F (u * S.eichlerShift j x * y) ≤ volume D * C := by
    refine le_trans ?_ (le_mul_of_one_le_left' hD_vol)
    rw [hC, lintegral_tsum fun _ ↦ Measurable.aemeasurable (by fun_prop)]
    refine tsum_orbit_le_of_isLatticeTranslate h_over h_rank
      (fun p ↦ ∫⁻ x in D, S.schurWeight c' p _ (u * S.eichlerShift j x * y)) _
      fun B hB p₀ hp₀ l hl ↦ ?_
    obtain ⟨φ, hφ_meas, hφ_int, hφ_le⟩ := exists_tsum_schurWeight_le hB hp₀ hl hu h_over h_rank hy
    have h_unfold : ∫⁻ x in D, ∑' w : S.columnLattice (Fin (min 𝔰.ϱ j)) c, φ (w +ᵥ x) =
        ∫⁻ x, φ x := by
      rw [hD.lintegral_eq_tsum'' φ, lintegral_tsum fun _ ↦ Measurable.aemeasurable (by fun_prop)]
    grw [← lintegral_tsum fun _ ↦ Measurable.aemeasurable (by fun_prop), lintegral_mono hφ_le,
      lintegral_const_mul' _ _ ofReal_ne_top, h_unfold, hφ_int]
  have h_inv (u : S.G E) (hu : u ∈ S.classUnipotent₀ c) (y : NumberField.InfinitePlace E → 𝔰.G₁) :
      F (S.ratToInf u * y) = F y := tsum_schurWeight_ratToInf_mul hu y
  have h_pos : volume D ≠ 0 := (zero_lt_one.trans_le hD_vol).ne'
  calc
    _ = ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁,
        S.boxCutoff c y * S.besselCutNormSq y * F y := by
      simp (disch := fun_prop) only [schurIntegral, ← lintegral_tsum, ENNReal.tsum_mul_left, F]
    _ ≤ C * (.ofReal S.unipotentCovolume * card S.BesselCoord) :=
      lintegral_boxCutoff_le_of_average c volume measurable_eichlerShift eichlerShift_mem
        (by fun_prop) h_inv D h_pos hD_finite h_mean
    _ ≤ .ofReal (index ^ 𝔰.k * (S.tailScale * (S.tailScale *
          (S.b ^ 13 / S.M ^ 2) ^ d * (√(S.minorNorm j γ))⁻¹ ^ 𝔰.k)) *
          (S.unipotentCovolume * card S.BesselCoord)) := by
      grw [hC, ← ofReal_prod_of_nonneg fun v _ ↦ kernelBound_nonneg hb.le v,
        prod_kernelBound_le h_over h_rank hj, ← ofReal_natCast]
      simp (disch := positivity) only [← ofReal_mul, ← hd, le_refl]
    _ = _ := by
      simp only [div_pow, inv_pow]
      congr 1
      field_simp

/-- **Schur's test.** Let `S` be admissible data over a CM field `E` with a primitive 5040th root of
unity, with size parameter `b`, `M = p₀ p₁` and `k = dim X₀`. Let `γ` have cell rank `j ≥ 1` and lie
over the block `(c, s, c')`. The square of the sum over its orbit of the absolute amplitudes, taken
with the cut Bessel functions `W♭` (`.cut`), is at most
`(V d τ² (b ^ 13 / M²) ^ (i k f))² (N ^ f / minorGauge) ^ k`.
Here `i = min ϱ j`, `V` is `unipotentCovolume`, the common covolume of the
unipotent groups of the classes, `d` is the number of Bessel coordinates, `τ = tailScale`, `f` is
the number of infinite places, and the gauge `minorGauge` is `N ^ f * minorNorm` divided by the two
indices `isotropicRowsIndex` of the term. -/
theorem sq_tsum_amplitudeMajorant_doubleCoset_le (h_over : γ ∈ S.termsOver c s c')
    (h_rank : S.HasCellRank j γ) (hj : j ≠ 0) :
    (∑' δ : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
      S.amplitudeMajorant .cut c c' δ) ^ 2 ≤
      .ofReal ((S.unipotentCovolume * card S.BesselCoord * S.tailScale ^ 2 *
          (S.b ^ 13 / S.M ^ 2) ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E)) ^ 2 *
        (S.N ^ numInfPlaces E / S.minorGauge j c c' γ) ^ 𝔰.k) := by
  -- By Cauchy–Schwarz the square is at most the product of the sums of the two factors, for `γ`
  -- and for `γ⁻¹`.
  have hN : 0 < S.N := S.N_prime.pos
  have hV : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  have hb : 0 < S.b := b_pos
  set orbit : Set (S.G E) := doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c') with h_orbit
  have h_schur : (∑' δ : orbit, S.amplitudeMajorant .cut c c' δ) ^ 2 ≤
      (∑' δ : orbit, S.schurIntegral c c' δ (min 𝔰.ϱ j)) *
        ∑' δ : orbit, S.schurIntegral c' c δ.1⁻¹ (min 𝔰.ϱ j) := by
    -- With every set measurable, a sum over the orbit is an integral for the counting measure.
    let : MeasurableSpace (S.G E) := ⊤
    simp only [← lintegral_count]
    exact sq_lintegral_le .of_discrete .of_discrete fun δ ↦ amplitudeMajorant_sq_le _
  -- Inversion maps the orbit of `γ` into that of `γ⁻¹`, which has the same cell rank and minor.
  have h_inverse : ∑' δ : orbit, S.schurIntegral c' c δ.1⁻¹ (min 𝔰.ϱ j) ≤
      ∑' δ : doubleCoset γ⁻¹ (S.classUnipotent₀ c') (S.classUnipotent₀ c),
        S.schurIntegral c' c δ (min 𝔰.ϱ j) := by
    rw [← tsum_image (S.schurIntegral c' c · (min 𝔰.ϱ j)) inv_injective.injOn]
    refine tsum_mono_subtype (S.schurIntegral c' c · (min 𝔰.ϱ j)) ?_
    simp [h_orbit, doubleCoset, mul_assoc, -Set.mul_singleton, -Set.singleton_mul]
  have h_translate_inv : S.translateByClassReps c' c γ⁻¹ = (S.translateByClassReps c c' γ)⁻¹ := by
    simp [translateByClassReps, mul_assoc]
  have h_ratio : S.N ^ numInfPlaces E / S.minorGauge j c c' γ =
      S.isotropicRowsIndex j (S.translateByClassReps c c' γ) / √(S.minorNorm j γ) *
        (S.isotropicRowsIndex j (S.translateByClassReps c c' γ)⁻¹ / √(S.minorNorm j γ)) := by
    rw [h_rank.minorGauge_eq, div_mul_div_comm, mul_self_sqrt h_rank.minorNorm_pos.le,
      div_div_eq_mul_div, mul_div_mul_left _ _ (by positivity)]
  grw [h_schur, h_inverse, tsum_schurIntegral_le h_over h_rank hj,
    tsum_schurIntegral_le (termsOver.inv h_over) h_rank.inv hj, minorNorm_inv, h_translate_inv,
    ← ofReal_mul (by positivity), h_ratio, mul_pow _ _ 𝔰.k]
  exact ofReal_le_ofReal (le_of_eq (by ring))

omit [HasPrimitiveRoot5040 E] in
/-- At cell rank `j ≥ 1`, the second moment `cellRankSecondMoment j` is at least `α ^ (8 - 32 i)`
times `identitySecondMoment`. Here `identitySecondMoment` is the order of the reduced image of the
Bessel subgroup `besselS` times the dimension `sourceDim` of the space of source forms, and
`cellRankSecondMoment j` is `mainSecondMoment` for `j = ϱ + 1` and `α ^ (-16)` times
`identitySecondMoment` for `j ≤ ϱ`. -/
lemma div_tailScale_pow_mul_identitySecondMoment_le_cellRankSecondMoment (hj : j ≠ 0) :
    S.tailScale ^ 8 / (S.tailScale ^ 32) ^ min 𝔰.ϱ j * S.identitySecondMoment ≤
      S.cellRankSecondMoment j := by
  have hτ : 1 ≤ S.tailScale := one_le_two.trans two_le_tailScale
  have h_identityMoment_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  unfold cellRankSecondMoment
  split_ifs with h_top
  · calc S.tailScale ^ 8 / (S.tailScale ^ 32) ^ min 𝔰.ϱ j * S.identitySecondMoment
        ≤ S.tailScale ^ 8 * S.identitySecondMoment := by
          grw [div_le_self (by positivity) (by bound)]
      _ ≤ S.tailScale ^ 44 * S.identitySecondMoment := by
          gcongr
          lia
      _ ≤ S.mainSecondMoment := tailScale_pow_mul_identitySecondMoment_le
  · have h_min_ne : min 𝔰.ϱ j ≠ 0 := by
      rw [min_eq_right (not_lt.1 h_top)]
      exact val_ne_zero_iff.2 hj
    calc S.tailScale ^ 8 / (S.tailScale ^ 32) ^ min 𝔰.ϱ j * S.identitySecondMoment
        ≤ S.tailScale ^ 8 / S.tailScale ^ 32 * S.identitySecondMoment := by
          grw [← le_self_pow₀ (by bound) h_min_ne]
      _ = S.identitySecondMoment / S.tailScale ^ 24 := by field_simp
      _ ≤ S.identitySecondMoment / S.tailScale ^ 16 := by
          gcongr
          lia

omit [HasPrimitiveRoot5040 E] [S.IsAdmissible] in
/-- The field `le_M` of `S` gives `S.b ^ 19 ≤ S.M`, so the factor `S.b ^ 13 / S.M²` is at most
`1 / (S.b ^ 4 S.M)`. -/
lemma b_pow_div_M_sq_le : S.b ^ 13 / (S.M : ℝ) ^ 2 ≤ (S.b ^ 4 * S.M)⁻¹ := by
  have hb_pos : 0 < S.b := b_pos
  have h_pow : S.b ^ 17 ≤ (S.M : ℝ) := (pow_le_pow_right₀ S.one_le_b (by norm_num)).trans S.le_M
  have hM_pos : 0 < (S.M : ℝ) := (pow_pos hb_pos 17).trans_le h_pow
  field_simp
  exact h_pow

/-- Let `γ` lie over the block `(c, s, c')` and have cell rank `j ≥ 1`, and let
`termDiscNorm γ ≤ N ^ f * minorNorm j γ`, so that `maxGauge` equals `minorGauge` at `γ`. Then the
absolute amplitudes of the terms of its orbit, taken with the cut Bessel functions `W♭` (`.cut`),
add up to at most `unipotentCovolume` times `orbitBound`, which is
`α² √(D_j / (n_p (M ^ (2 i f) x) ^ k))` at the gauge `x = maxGauge`. Here `i = min ϱ j`,
`k = dim X₀`, `D_j` is the second moment `cellRankSecondMoment j`, `n_p = pairCountScale` and
`α = tailScale`. -/
lemma tsum_amplitudeMajorant_orbit_le (h_over : γ ∈ S.termsOver c s c')
    (h_rank : S.HasCellRank j γ) (hj : j ≠ 0)
    (h_disc_le : S.termDiscNorm γ ≤ S.N ^ numInfPlaces E * S.minorNorm j γ) :
    ∑' δ : doubleCoset γ (S.classUnipotent₀ c) (S.classUnipotent₀ c'),
      S.amplitudeMajorant .cut c c' δ ≤
      .ofReal (S.unipotentCovolume * S.orbitBound j (S.maxGauge j c c' γ)) := by
  classical
  have hτ : 2 ≤ S.tailScale := two_le_tailScale
  have h_identityMoment_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_rankMoment_nonneg : 0 ≤ S.cellRankSecondMoment j := cellRankSecondMoment_nonneg j
  have hV : 0 < S.unipotentCovolume := S.unipotentCovolume_pos
  have hb_pos : 0 < S.b := b_pos
  have h_gauge : S.maxGauge j c c' γ = S.minorGauge j c c' γ := by
    rw [h_rank.maxGauge_eq, max_eq_right h_disc_le, h_rank.minorGauge_eq]
  have h_pos : 0 < S.minorGauge j c c' γ := (maxGauge_pos h_over h_rank).trans_eq h_gauge
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, orbitBound, ← ofReal_pow (by positivity)]
  refine (sq_tsum_amplitudeMajorant_doubleCoset_le h_over h_rank hj).trans (ofReal_le_ofReal ?_)
  -- One factor `card S.BesselCoord` is at most `b ^ (2 k f) = tailScale ^ 8`; the other is part
  -- of `identitySecondMoment`.
  have h_dim : (card S.BesselCoord : ℝ) ≤ S.tailScale ^ 8 := by
    grw [IsAdmissible.card_besselCoord_le, pow_mul _ 4 2, tailScale_pow_four]
    exact le_of_eq (by ring)
  have h_gain : (S.tailScale ^ 32) ^ min 𝔰.ϱ j =
      ((S.b ^ 4) ^ (min 𝔰.ϱ j * 𝔰.k * numInfPlaces E)) ^ 2 := by
    rw [pow_mul _ 4 8, tailScale_pow_four]
    ring
  rw [h_gauge, mul_pow S.unipotentCovolume, mul_pow (S.tailScale ^ 2), sq_sqrt (by positivity)]
  -- Insert the bounds for `b ^ 13 / M²`, the second moment and the number of coordinates. What is
  -- left is an identity, by the definitions of `identitySecondMoment` and `pairCountScale`.
  have h_moment_le : S.tailScale ^ 8 / (S.tailScale ^ 32) ^ min 𝔰.ϱ j * S.identitySecondMoment ≤
      S.cellRankSecondMoment j :=
    div_tailScale_pow_mul_identitySecondMoment_le_cellRankSecondMoment hj
  have h_ratio_le : S.b ^ 13 / (S.M : ℝ) ^ 2 ≤ (S.b ^ 4 * S.M)⁻¹ := b_pow_div_M_sq_le
  grw [h_ratio_le, ← h_moment_le, ← h_dim, h_gain]
  refine le_of_eq ?_
  simp only [identitySecondMoment, sourceDim, pairCountScale, Nat.cast_mul, div_pow, inv_pow,
    mul_inv, mul_pow]
  field_simp
  ring

end New.Filling

end GrhPort2
