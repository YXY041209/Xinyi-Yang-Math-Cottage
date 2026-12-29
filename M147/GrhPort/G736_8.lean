module

public import GrhPort.G482_10
public import GrhPort.G351_7
public import GrhPort.G675_8
public import GrhPort.G477_5
public import GrhPort.G715_8
public import GrhPort.G730_6
public import GrhPort.G638_11
public import GrhPort.G683_11
public import GrhPort.G694_10

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.OneLift.FalseLifts.HyperbolicPlaneStep
section GrhPort0

/-!
# Vanishing of theta descents from W to W plus hyperbolic planes

`New.SiegelWeil.DescentsVanish W V a S Y` says that all theta descents of a function `Y` on
`U(V)(𝔸)` to `U(W)(𝔸)` vanish. The descents are twisted by the character `a` of `U(1)`, with data
that are the vacuum at the places of `S` and their conjugates. This file proves the inductive step
`New.SiegelWeil.descentsVanish_add_planes`: the vanishing passes from `W` to `W'`, the sum of `W`
and hyperbolic planes, each plane multiplying `a` by `New.WeilData.upsilonU1`. This holds when `V`
is definite of large rank and `Y` is killed by a Hecke polynomial at a suitable point.

## Main definitions and results

* `New.SiegelWeil.descentsVanish_add_planes`: The inductive step of the tower of descents.
* `New.SiegelWeil.eq_zero_of_heckePolyOp_eq_zero`: Small roots: let `F` be a bounded function on
  the adelic unitary group of signs `t`, of rank `card m`, that is spherical at the split place
  `w` of norm `q`. If the Hecke polynomial at `w`, taken at a point `X` with
  `q ^ (card m + 1) * |X| ≤ 1`, kills `F`, then `F` is zero.

## The steps of the argument

* The inductive step `New.SiegelWeil.descentsVanish_add_planes`: the zero term contributes nothing
  (`New.SiegelWeil.DescentsVanish.integral_homSlice_eq_zero`), the rest is bounded
  (`New.SiegelWeil.exists_norm_theta_sub_zeroTerm_le`), the descent inherits a Hecke equation
  (`New.SiegelWeil.lift_eq_zero_of_heckePolyOp_eq_zero`), and its root is too small
  (`New.SiegelWeil.eq_zero_of_heckePolyOp_eq_zero`).

Notions from other files:
* `New.pairWeil`: the Weil representation of U(W) × U(V) on the data space 𝒮(Hom(W, V)), twisted by
  two characters of U(1); `New.Space.θ` is the theta functional on that space.
* `New.Space.projOn`: the projection whose fixed vectors are the data that are the vacuum at the
  places of a set `S` and their conjugates. For `S` the complement of the places of the level and
  their conjugates, these are the test vectors.
* `New.heckePolyOp`: the operator ∑ (−X)^i q^(i choose 2) T_{w,i}, q the order of the residue field
  at w; `New.sphericalAt π w` is the space of vectors spherical at w.
* `New.Space.Splitting`: `D : W'.Splitting W p` writes `W'` as `W` plus `card p` hyperbolic planes,
  with isotropic frame `D.k`; it is adapted (`IsBaseAdapted D`) if its adelic frames are orthonormal
  at the infinite and integral at the finite places. `D.homSource V` is the splitting of
  `Hom(W', V)` that it induces, `D.zeroTerm` is the constant term along the isotropic frame, and the
  slice `D.homSlice V x` is the zero term of the translate by `x`, a datum on `Hom(W, V)`.

## Relation to the literature

See `New.OneLift.FalseLifts.PeriodsOfFalseLifts` for related work.
-/

namespace New.SiegelWeil

open Matrix MeasureTheory WeilData Exchange Space Splitting Finset Fintype Real G Fock

variable {E r n m p : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {s : r → ℤˣ}
  {t : m → ℤˣ} {W : Space E r s} {W' : Space E m t} {V : Space E n 1} {a : AutChar E}
  {Y : G E (1 : n → ℤˣ) → ℂ}

omit [WeilData E] in
/-- Small roots: let `F` be a bounded function on the adelic unitary group of signs `t`, of rank
`card m`, that is spherical at the split place `w` of norm `q`. If the Hecke polynomial at `w`,
taken at a point `X` with `q ^ (card m + 1) * |X| ≤ 1`, kills `F`, then `F` is zero. -/
lemma eq_zero_of_heckePolyOp_eq_zero {F : G E t → ℂ} {w : FinPlace E} {X : ℂ} (hw : w.IsSplit)
    (hF_sph : F ∈ sphericalAt (finRightRep E t) w) (hF : heckePolyOp (finRightRep E t) hw X F = 0)
    (hX : w.q ^ (card m + 1) * ‖X‖ ≤ 1) (hF_bdd : BddAbove (.range fun g : G E t ↦ ‖F g‖)) :
    F = 0 := by
  -- The relation `hF` is a sum of translations, one for each subspace `U` of `𝔽_w ^ m`, and the
  -- term `U = ⊥` has coefficient one. The total weight of all terms is below two, so `‖F‖` is at
  -- most a combination of its translates of total weight below one.
  let cosetRep (U : Submodule (ResField w) (m → ResField w)) : G E t :=
    (1, ofSplitPlace hw (transposeGL (basicCosetRep U)))
  have h_rel (g : G E t) : ∑ U, heckePolyCoeff X U * F (g * cosetRep U) = 0 := by
    simpa [heckePolyOp_eq_sum hw hF_sph] using congrFun hF g
  have h_geom : (∑ j ∈ range (card m), w.q ^ j : ℝ) ≤ w.q ^ card m :=
    mod_cast (Nat.geomSum_lt w.one_lt_q fun _ ↦ mem_range.1).le
  have h_half : w.q ^ card m * ‖X‖ ≤ 1 / 2 := by
    have hq : (2 : ℝ) ≤ w.q := mod_cast w.one_lt_q
    rw [pow_succ', mul_assoc] at hX
    nlinarith [(by positivity : 0 ≤ w.q ^ card m * ‖X‖)]
  -- The `q`-binomial theorem at the point `-‖X‖` computes the total weight.
  have h_weight : ∑ U : Submodule (ResField w) (m → ResField w), ‖heckePolyCoeff X U‖ < 2 :=
    calc _ = ∏ j ∈ range (card m), (1 + w.q ^ j * ‖X‖) := by
          simpa [← Complex.ofReal_inj, heckePolyCoeff, card_ResField] using
            q_binomial_submodule m (ResField w) ⊤ (-‖X‖)
      _ ≤ exp (∑ j ∈ range (card m), w.q ^ j * ‖X‖) := prod_one_add_le_exp_sum _ (by bound)
      _ ≤ exp (1 / 2) := by grw [← sum_mul, h_geom, h_half]
      _ < 2 := (lt_log_iff_exp_lt two_pos).1 (by linarith [log_two_gt_d9])
  -- Isolate the term `U = ⊥` of the relation at `g / cosetRep ⊥`.
  have h_isolate (g : G E t) :
      2 * ‖F g‖ ≤ ∑ U, ‖heckePolyCoeff X U‖ * ‖F (g / cosetRep ⊥ * cosetRep U)‖ := by
    simpa [h_rel, two_mul, le_sub_iff_add_le] using
      norm_sum_le (univ.erase ⊥) fun U ↦ heckePolyCoeff X U * F (g / cosetRep ⊥ * cosetRep U)
  exact funext fun g ↦ norm_le_zero_iff.1 (maximum_principle hF_bdd (heckePolyCoeff X)
    (fun g U ↦ g / cosetRep ⊥ * cosetRep U) h_weight h_isolate g)

/-- The descent of a function `Y` on `U(T)(𝔸)` to `U(S)(𝔸)` by the datum `φ` is the integral of `Y`
against the theta kernel of `φ` over the adelic quotient of `U(T)`. -/
lemma lift_pairThetaKer_swap_apply {s' : n → ℤˣ} (S : Space E r s) (T : Space E n s')
    (a b : AutChar E) (φ : 𝒮 (S.hom T)) (Y : G E s' → ℂ) (g : G E s) :
    lift (pairThetaKer S T a b).swap φ Y g =
      ∫ h : G E s', θ (S.hom T) (pairWeil S T a b (g, h) φ) * Y h ∂T.quotMeasure :=
  rfl

/-- Let `D` be an adapted splitting of `W'` into `W` and hyperbolic planes: its adelic frames are
orthonormal at the infinite and integral at the finite places. If the datum `φ` on `Hom(W', V)` is
the vacuum at the places of `S`, then so is its slice `D.homSlice V 0 φ`, a datum on `Hom(W, V)`,
namely the zero term of `φ` along the isotropic frame. -/
lemma projOn_homSlice_zero (D : W'.Splitting W p) [IsBaseAdapted D] {S : Set (FinPlace E)}
    {φ : 𝒮 (W'.hom V)} (hφ : ((W'.hom V).projOn S) φ = φ) :
    projOn (W.hom V) S (D.homSlice V 0 φ) = D.homSlice V 0 φ := by
  have h_coord : finCoord (0 : n × p → 𝔸 E) = 0 := by simp [finCoord, funext_iff]
  simpa [hφ, slice_zero, homSlice, boxIndicator, h_coord] using
    ((isAdapted_homSource D V).omega_projOn_adelic_of_isMixedLaw isMixedLaw_slice 0 φ
      (S := S)).symm

/-- Let `D` split `W'` into `W` and `card p` hyperbolic planes, with adelic frames that are
orthonormal at the infinite and integral at the finite places (`IsBaseAdapted`). Suppose that the
integral of `Y` over the adelic quotient of `U(V)` against the theta kernel of the pair `W, V`,
twisted by `a (det h)`, is zero for every datum that is vacuum at `S` (`DescentsVanish`). Then for
such a datum `φ` on `Hom(W', V)` and every `g` in `U(W')(𝔸)`, the integral of `Y` against the zero
term of the kernel of `φ` is zero. -/
lemma DescentsVanish.integral_homSlice_eq_zero {S : Set (FinPlace E)}
    (h_vanish : DescentsVanish W V a S Y) (D : W'.Splitting W p) [IsBaseAdapted D]
    {φ : 𝒮 (W'.hom V)} (hφ : ((W'.hom V).projOn S) φ = φ) (g : G E t) :
    ∫ h : G E (1 : n → ℤˣ), θ (W.hom V)
      (D.homSlice V 0 (pairWeil W' V (a * upsilonU1 ^ card p) 1 (g, h) φ)) * Y h
      ∂V.quotMeasure = 0 := by
  -- Iwasawa: `g κ` is a unipotent element times a Levi element `(u, g₀)`, with `κ` in the maximal
  -- compact subgroup.
  obtain ⟨κ, hκ, u, -, -, c, z, g₀, h_iwasawa : g * κ = D.radicalElement c z * D.levi (u, g₀)⟩ :=
    D.iwasawa g (wt := 0)
  have h_factor (h : G E (1 : n → ℤˣ)) :
      (g, h) = (D.radicalElement c z, 1) * (D.levi (u, g₀), h) * (κ⁻¹, 1) := by simp [← h_iwasawa]
  -- The translate of `φ` by `κ⁻¹` and its slice at `0` are the vacuum at `S`.
  let φ' : 𝒮 (W'.hom V) := pairWeil W' V (a * upsilonU1 ^ card p) 1 (κ⁻¹, 1) φ
  have hφ' : projOn (W'.hom V) S φ' = φ' :=
    projOn_pairWeil hφ (κ⁻¹, 1) (by simp [mem_stdLevel_iff.1 hκ.2])
  have h_descent : ∫ h : G E (1 : n → ℤˣ),
      θ (W.hom V) (pairWeil W V a 1 (g₀, h) (D.homSlice V 0 φ')) * Y h ∂V.quotMeasure = 0 :=
    congrFun (h_vanish _ (projOn_homSlice_zero D hφ')) g₀
  -- On the slice at `0` the unipotent element acts trivially and the Levi element by a scalar
  -- `ν` times `pairWeil W V a 1 (g₀, h)`, so the integral is a multiple of the descent of `Y`
  -- to `W` at `g₀`.
  let ν : ℂ := (((1 : AutChar E).spaceChar (card n)).val u.det).val⁻¹ * √(ideleAbs u.det) ^ card n
  have h_slice (h : G E (1 : n → ℤˣ)) :
      D.homSlice V 0 (pairWeil W' V (a * upsilonU1 ^ card p) 1 (g, h) φ) =
        ν • pairWeil W V a 1 (g₀, h) (D.homSlice V 0 φ') := by
    simp only [h_factor h, map_mul, mul_apply_eq_comp, homSlice_radicalElement,
      homSlice_levi, Matrix.mul_zero, Matrix.zero_mul]
    simp [φ', ν]
  simp only [h_slice, map_smul, smul_eq_mul, mul_assoc, integral_const_mul, h_descent, mul_zero]

/-- Let `D` split one hyperbolic plane off `W'`, with isotropic vector `k`. The induced splitting
`D.homSource V` of `Hom(W', V)` has the adelic frame `kAdelic`, and `ϱ` is the action of
translations on data. The theta functional minus its zero term along that frame is, at `φ`, the
mean over `b` of `θ φ - θ (ϱ (kAdelic b) φ)`, so a bound `B` for these differences bounds it. -/
lemma norm_theta_sub_zeroTerm_le (D : W'.Splitting W Unit) {φ : 𝒮 (W'.hom V)} {B : ℝ}
    (h_diff : ∀ b : n × Unit → 𝔸 E, ‖θ (W'.hom V) φ -
      θ (W'.hom V) (ϱ (W'.hom V) ((D.homSource V).kAdelic *ᵥ b) φ)‖ ≤ B) :
    ‖(θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm) φ‖ ≤ B := by
  have h_periodic : IsContPeriodic (New.ratVectors E (n × Unit))
      fun b ↦ φ ((D.homSource V).kAdelic *ᵥ b) := by
    simpa using (D.homSource V).isContPeriodic_along_k φ 0
  have h_mean : (θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm) φ =
      quotMean (New.ratVectors E (n × Unit)) fun b ↦ θ (W'.hom V) φ -
        θ (W'.hom V) (ϱ (W'.hom V) ((D.homSource V).kAdelic *ᵥ b) φ) := by
    simp [quotMean, integral_sub, zeroTerm_apply, h_periodic.integrable_out]
  simpa only [h_mean] using norm_quotMean_le _ h_diff

/-- Let `D` split one hyperbolic plane off `W'`, with isotropic vector `k`. The theta functional
minus its zero term along `k` is invariant under the translations by the rational maps
`z kᴴ J`, where `J` is the matrix of `W'`. -/
lemma theta_sub_zeroTerm_rho_ratMap (D : W'.Splitting W Unit) (z : Matrix n Unit E)
    (φ : 𝒮 (W'.hom V)) :
    (θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm)
        (ϱ (W'.hom V) (matrixToVec (V.ratMap W' (z * D.kᴴ * W'.J))) φ) =
      (θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm) φ := by
  have h_theta : θ (W'.hom V) (ϱ (W'.hom V) (matrixToVec (V.ratMap W' (z * D.kᴴ * W'.J))) φ) =
      θ (W'.hom V) φ := by simp [← vecAtPoint_hom]
  -- The translation lies in the span of the isotropic frame of `Hom(W', V)`.
  have h_span : matrixToVec (V.ratMap W' (z * D.kᴴ * W'.J)) =
      (D.homSource V).kAdelic *ᵥ matrixToVec (V.dualFrame.1 * V.coordMatrix 1 z) := by
    rw [homSource_kAdelic, kronecker_mulVec_eq_matrixToVec]
    simp [Space.ratMap, W'.map_J, lCoord, kAdelic, coordMatrix, Matrix.mul_assoc]
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, h_theta]
  rw [h_span, zeroTerm_rho_kAdelic]

omit [WeilData E] in
/-- Let `D` split one hyperbolic plane off `W'`, with isotropic vector `k`. The height of a point
`g` is the inverse of the first minimum, cut off at `1`, of the space moved by `g` (`W'.move g`).
For every point `g` there is a rational `γ` such that, if that height exceeds `2`, then `k` lies in
the lattice of the space moved by `γ g` and has length at most `2 / height g` there. -/
lemma exists_col_k_mem_latticeBall (D : W'.Splitting W Unit) (g : G E t) :
    ∃ γ : U W'.J, 2 < W'.height g → ∀ j : Unit,
      D.k.col j ∈ (W'.move (W'.ratEmbed γ * g)).latticeBall (2 / W'.height g) := by
  obtain h_low | h_high := le_or_gt (W'.height g) 2
  · exact ⟨1, fun h ↦ absurd h h_low.not_gt⟩
  -- By Witt's theorem a rational `γ` carries a short isotropic vector `ξ` at `g` to `k`.
  obtain ⟨ξ, hξ_ne, hξ_iso, hξ_short⟩ := W'.exists_short_isotropic h_high
  have hξ_inv : HasLeftInv ξ := .of_ne_zero fun h_col ↦ hξ_ne (ext_col fun () ↦ h_col)
  obtain ⟨γ, hγ⟩ : ∃ γ : U W'.J, (γ : Matrix m m E) * ξ = D.k :=
    W'.witt hξ_inv ⟨_, D.gram_lk⟩ (hξ_iso.trans D.gram_kk.symm)
  refine ⟨γ, fun _ j ↦ ?_⟩
  -- `γ` carries the lattice and the length at `g` to those at `γ g`.
  obtain ⟨h_mem, h_short⟩ := hξ_short j
  rw [← hγ]
  change (γ : Matrix m m E) *ᵥ ξ.col j ∈ _
  constructor
  · rw [← SetLike.mem_coe, baseLattice_move_ratEmbed_mul]
    exact Set.mem_image_of_mem _ h_mem
  · rwa [norm_archCoords_move_ratEmbed_mul_mulVec]

open IsDualFamily in
/-- Let `D` split one hyperbolic plane off `W'`, with isotropic vector `k`, and let the columns `dⱼ`
of `d` be a basis of `V`. Let `θ₀` be the zero term of the theta functional `θ` along the isotropic
frame of `D.homSource V`, the splitting of `Hom(W', V)` induced by `D`, and let `ϱ` be the action by
translations on data. Then the mean of `(θ - θ₀) (ϱ u φ)` over the adelic points `u` of the span of
the maps `dⱼ ⟨k, ·⟩` (`rankOneMaps`), modulo the rational ones, is zero. -/
lemma subspaceMean_theta_sub_zeroTerm_eq_zero (D : W'.Splitting W Unit) {d : Matrix n n E}
    (hd : IsUnit d) (φ : 𝒮 (W'.hom V)) :
    (W'.hom V).subspaceMean (Submodule.span E (Set.range (W'.rankOneMaps d D.k).col))
      (fun u : n × m → 𝔸 E ↦
        (θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm) (ϱ (W'.hom V) u φ)) = 0 := by
  -- The span is that of the isotropic frame of `D.homSource V`; `θ₀` is the mean of `θ` along it.
  let D' : (W'.hom V).Splitting (W.hom V) (n × Unit) := D.homSource V
  let L : Submodule E (n × m → E) := .span E (.range D'.k.col)
  have h_frame : L = .span E (.range (W'.rankOneMaps V.J⁻¹ D.k).col) := rfl
  have h_mem (γ : n × m → E) :
      γ ∈ L ↔ ∃ z : Matrix n Unit E, matrixToVec (z * (D.kᴴ * W'.J)) = γ := by
    rw [h_frame]
    exact mem_span_rankOneMaps_iff (isUnit_nonsing_inv_iff.2 V.isUnit_J) γ
  have h_span : Submodule.span E (Set.range (W'.rankOneMaps d D.k).col) = L :=
    Submodule.ext fun γ ↦ (mem_span_rankOneMaps_iff hd γ).trans (h_mem γ).symm
  have h_sum (b : n × Unit → 𝔸 E) :
      ∑ i : n × Unit, b i • (W'.hom V).vecAtPoint (D'.k.col i) = D'.kAdelic *ᵥ b := by
    have h_col (i : n × Unit) : (W'.hom V).vecAtPoint (D'.k.col i) = D'.kAdelic.col i := rfl
    ext1 j
    simp [h_col, mulVec, dotProduct, mul_comm]
  have h_inv : ∀ γ ∈ L, ∀ f : 𝒮 (W'.hom V),
      (θ (W'.hom V) - θ (W.hom V) ∘L D'.zeroTerm) (ϱ (W'.hom V) ((W'.hom V).vecAtPoint γ) f) =
        (θ (W'.hom V) - θ (W.hom V) ∘L D'.zeroTerm) f := by
    intro γ hγ f
    obtain ⟨z, rfl⟩ := (h_mem γ).1 hγ
    rw [vecAtPoint_hom, ← Matrix.mul_assoc]
    exact theta_sub_zeroTerm_rho_ratMap D z f
  have h_int : Integrable (fun b : (n × Unit → 𝔸 E) ⧸ New.ratVectors E (n × Unit) ↦
      φ (D'.kAdelic *ᵥ b.out)) (Measure.addHaarMeasure ⊤) := by
    simpa using (D'.isContPeriodic_along_k φ 0).integrable_out
  have h_term (b : n × Unit → 𝔸 E) :
      (θ (W'.hom V) - θ (W.hom V) ∘L D'.zeroTerm) (ϱ (W'.hom V) (D'.kAdelic *ᵥ b) φ) =
        φ (D'.kAdelic *ᵥ b) - D'.zeroTerm φ 0 := by
    simp [zeroTerm_rho_kAdelic, theta_apply]
  have h_iso : ∀ γ ∈ L, ∀ η ∈ L, star γ ⬝ᵥ (W'.hom V).J *ᵥ η = 0 := by
    simpa only [h_frame] using isotropic_span_rankOneMaps (.inr D.gram_kk)
  rw [h_span, subspaceMean_span_range _ _ (isContPeriodic_ratPoints h_iso h_inv φ)]
  simp only [h_sum, h_term]
  rw [quotMean, integral_sub h_int (integrable_const _), zeroTerm_apply]
  simp [quotMean]

/-- Let `D` split one hyperbolic plane off `W'`, and let `φ = v_P ⊗ Ψ ⊗ vac` be the datum made of
the Fock vector of a polynomial `P`, a function `Ψ` that is Schwartz–Bruhat at a set `A` of finite
places disjoint from its conjugate, and the vacuum at the other places. Twist the theta kernel by
`χ (det h)`, for any automorphic character `χ` of `U(1)`. After a rational translation `γ` of
`g ∈ U(W')(𝔸)`, the kernel of `φ` minus its zero term along the isotropic frame is bounded
uniformly in `g` and in `h ∈ U(V)(𝔸)`. -/
lemma exists_norm_theta_sub_zeroTerm_le (D : W'.Splitting W Unit) (χ : AutChar E)
    {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (P : MvPolynomial (NumberField.InfinitePlace E × n × m) ℂ) (Ψ : (n × m → 𝔸f E) → ℂ)
    [IsSchwartzBruhat A Ψ] :
    ∃ K : ℝ, ∀ g : G E t, ∃ γ ∈ W'.Γ, ∀ h : G E (1 : n → ℤˣ),
      ‖(θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm) (pairWeil W' V χ 1 (γ * g, h)
        (integrated (W'.hom V) (polyVector (realSigns E (homSigns t 1)) P)
          (schrodingerOp (W'.hom V) A Ψ (vacElem (W'.hom V)))))‖ ≤ K := by
  -- The functional `ℓ = θ - θ₀` grows like a power of the height of `g`. Where that height exceeds
  -- two, `D.k` is short after a rational translation, and the decay cancels the growth. The
  -- estimate `exists_norm_pairWeil_schrodingerOp_mul_pow_le` treats small and large heights
  -- together.
  let ℓ : 𝒮 (W'.hom V) →L[ℂ] ℂ := θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm
  let v : fockSpace (realSigns E (homSigns t 1)) := polyVector (realSigns E (homSigns t 1)) P
  obtain ⟨C, i, h_growth⟩ := (pairThetaKer W' V χ 1).swap.moderate_growth
  obtain ⟨c, h_basis⟩ := V.exists_short_basis_matrix
  obtain ⟨C', h_decay⟩ := exists_norm_pairWeil_schrodingerOp_mul_pow_le (S := W') (T := V) (p := n)
    (q := Unit) χ 1
    hA (Ψ := Ψ) vacElem_mem_finitePart 0 i (C + C) c
  refine ⟨C' * (fockMoment i v).toReal, fun g ↦ ?_⟩
  obtain ⟨γ, h_frame⟩ := exists_col_k_mem_latticeBall D g
  refine ⟨W'.ratEmbed γ, ⟨γ, rfl⟩, fun h ↦ ?_⟩
  set g' : G E t := W'.ratEmbed γ * g
  -- `γ` is rational, so the kernel at `g' = γ g` is the kernel at `g`.
  have h_growth' (φ : 𝒮 (W'.hom V)) : ‖θ (W'.hom V) (pairWeil W' V χ 1 (g', h) φ)‖ ≤
      C * ‖φ‖ * (V.height h * W'.height g) ^ i :=
    (congrArg norm ((pairThetaKer W' V χ 1).theta_rat_mul _ ⟨γ, rfl⟩ g)).trans_le (h_growth h g φ)
  have h_norm (φ : 𝒮 (W'.hom V)) :
      ‖ℓ (pairWeil W' V χ 1 (g', h) φ)‖ ≤ (C + C) * ‖φ‖ * (V.height h * W'.height g) ^ i := by
    refine norm_theta_sub_zeroTerm_le D fun b ↦ ?_
    grw [rho_pairWeil, norm_sub_le, h_growth', h_growth']
    simp [add_mul, Heisenberg.Rep.norm_map]
  -- `d` is a basis of `V` in the lattice at `h`, of bounded lengths.
  obtain ⟨d, hd⟩ := h_basis h
  have h_pair (h_high : 2 < W'.height g) : IsShortPair g' h ℓ Ψ d.val D.k (c * V.height h)
      (2 / W'.height g) (c * V.height h * (2 / W'.height g)) :=
    { short_target := hd
      short_source := h_frame h_high
      mul_le := le_rfl
      isotropic := .inr D.gram_kk
      invariant := theta_sub_zeroTerm_rho_ratMap D
      ne_zero_or_mean_eq_zero := .inr (subspaceMean_theta_sub_zeroTerm_eq_zero D d.isUnit) }
  have h_est : ‖ℓ (pairWeil W' V χ 1 (g', h)
        (integrated (W'.hom V) v (schrodingerOp (W'.hom V) A Ψ (vacElem (W'.hom V)))))‖ * W'.height
          g ^ 0 ≤
      C' * (fockMoment (0 + i) v).toReal * V.height h ^ (0 + 2 * i) :=
    h_decay v g' h ℓ (V.height h) (W'.height g) (fockMoment_polyVector_ne_top _ P)
      (one_le_height ..) (W'.height_pos g) h_norm fun h_high ↦ ⟨_, _, _, _, h_pair h_high⟩
  -- The height on the definite space `V` is one.
  have h_height : V.height h = 1 := by rw [height, firstMinimum_move_eq_one (by simp), inv_one]
  simpa only [h_height, pow_zero, one_pow, mul_one, zero_add] using h_est

/-- Let `D` be an adapted splitting of `W'` into `W` and one hyperbolic plane, and let `A` be a set
of finite places disjoint from its conjugate. If the descents of the automorphic function `Y` to
`W`, twisted by the character `a`, vanish for the data that are the vacuum off `A` and its
conjugate, then the descent of `Y` to `W'` by a datum `v_P ⊗ Ψ ⊗ vac` is bounded. This datum is the
vacuum `vacElem`, acted on by the function `Ψ`, Schwartz–Bruhat at `A` (`schrodingerOp`), and by the
Fock vector `v_P` of the polynomial `P` (`integrated`). -/
lemma DescentsVanish.bddAbove_lift {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (h_vanish : DescentsVanish W V a A.conjClosureᶜ Y) (hY : V.IsAutomorphic Y)
    (D : W'.Splitting W Unit) [IsBaseAdapted D]
    (P : MvPolynomial (NumberField.InfinitePlace E × n × m) ℂ) (Ψ : (n × m → 𝔸f E) → ℂ)
    [IsSchwartzBruhat A Ψ] :
    BddAbove (.range fun g : G E t ↦ ‖lift (pairThetaKer W' V (a * upsilonU1) 1).swap
      (integrated (W'.hom V) (polyVector (realSigns E (homSigns t 1)) P)
        (schrodingerOp (W'.hom V) A Ψ (vacElem (W'.hom V)))) Y g‖) := by
  set Θ : ThetaKernel (𝒮 (W'.hom V)) V W' := (pairThetaKer W' V (a * upsilonU1) 1).swap
  set φ : 𝒮 (W'.hom V) := integrated (W'.hom V) (polyVector (realSigns E (homSigns t 1)) P)
    (schrodingerOp (W'.hom V) A Ψ (vacElem (W'.hom V)))
  have hφ : projOn (W'.hom V) A.conjClosureᶜ φ = φ := by
    rw [projOn_integrated, projOn_schrodingerOp_vacElem _ disjoint_compl_right]
  let ℓ : 𝒮 (W'.hom V) →L[ℂ] ℂ := θ (W'.hom V) - θ (W.hom V) ∘L (D.homSource V).zeroTerm
  obtain ⟨K, hK⟩ := exists_norm_theta_sub_zeroTerm_le D (a * upsilonU1) hA P Ψ
  have hY_rapid : Y ∈ V.rapidFunctions := hY.mem_rapidFunctions fun _ _ ↦ rfl
  obtain ⟨B, hB⟩ := hY_rapid.2.bounded
  refine ⟨K * B * V.quotMeasure.real .univ, Set.forall_mem_range.2 fun g ↦ ?_⟩
  obtain ⟨γ, hγ, h_rest⟩ := hK g
  let F (h : G E (1 : n → ℤˣ)) : ℂ := ℓ (pairWeil W' V (a * upsilonU1) 1 (γ * g, h) φ) * Y h
  have hF_bound : ∀ᵐ h ∂V.quotMeasure, ‖F h‖ ≤ K * B :=
    .of_forall fun h ↦ norm_mul_le_of_le (h_rest h) (hB h)
  have hF_int : Integrable F V.quotMeasure :=
    .of_bound (Continuous.mul (by fun_prop) hY.continuous).aestronglyMeasurable _ hF_bound
  -- The zero term `θ₀` contributes nothing to the descent at `γ g`.
  have h_zero : ∫ h : G E (1 : n → ℤˣ), θ (W.hom V) ((D.homSource V).zeroTerm
      (pairWeil W' V (a * upsilonU1) 1 (γ * g, h) φ)) * Y h ∂V.quotMeasure = 0 := by
    simpa only [homSlice_zero, Fintype.card_unit, pow_one] using
      h_vanish.integral_homSlice_eq_zero D hφ (γ * g)
  have h_theta_int : Integrable
      (fun h ↦ θ (W'.hom V) (pairWeil W' V (a * upsilonU1) 1 (γ * g, h) φ) * Y h) V.quotMeasure :=
    Θ.integrable_theta_mul hY_rapid φ (γ * g)
  -- So we may replace `g` by `γ g` and `θ` by `θ - θ₀` in the descent.
  have h_eq : lift Θ φ Y g = ∫ h, F h ∂V.quotMeasure := by
    rw [← Θ.fixesLeft_lift γ hγ g, lift_pairThetaKer_swap_apply, ← sub_eq_zero,
      ← integral_sub h_theta_int hF_int, ← h_zero]
    simp [F, ℓ, sub_mul]
  simpa only [h_eq] using norm_integral_le_of_norm_le_const hF_bound

/-- The value `χ.frobValue m w`, which is `q ^ (card m / 2)` times the value at a uniformiser at
`w` of the Hecke character of `χ` for rank `card m`, has modulus `√q ^ card m`. -/
lemma norm_frobValue (χ : AutChar E) (m : Type) [Fintype m] (w : FinPlace E) :
    ‖χ.frobValue m w‖ = √w.q ^ card m := by
  simp [AutChar.frobValue, abs_of_nonneg]

/-- The product `∏_{i<k} (1 - q^i X)` is not zero if `1 < q` and `q^k |X| ≤ 1`. -/
lemma qPochhammer_ne_zero {q k : ℕ} {X : ℂ} (hq : 1 < q) (hX : q ^ k * ‖X‖ ≤ 1) :
    qPochhammer q k X ≠ 0 := by
  refine prod_ne_zero_iff.2 fun i hi h_zero ↦ ?_
  -- A vanishing factor gives `q^i |X| = 1` with `i < k`, so `1 < q^k |X|`.
  have h_one : (q : ℝ) ^ i * ‖X‖ = 1 := by simpa using congrArg norm (sub_eq_zero.1 h_zero).symm
  have hX_pos : 0 < ‖X‖ := norm_pos_iff.2 fun hX_zero ↦ by simp [hX_zero] at h_one
  have h_lt : (q : ℝ) ^ i < q ^ k := pow_lt_pow_right₀ (mod_cast hq) (mem_range.1 hi)
  linarith [mul_lt_mul_of_pos_right h_lt hX_pos]

/-- Let the automorphic function `Y` be spherical at the split place `w` and killed by the Hecke
polynomial at `X`. Let the base change of `χ` be unramified and the datum `φ` vacuum at `star w`.
Let `W'` have rank `card m` and `V` rank `card m + k`. If `|X|` is at most `q^(-k - card m/2)` and
`q^(-card m - 1 - k/2)`, and the descent of `Y` to `W'` by `φ` (`lift` by the theta kernel
`pairThetaKer` twisted by `χ`) is bounded, then that descent is zero. -/
lemma lift_eq_zero_of_heckePolyOp_eq_zero (hY : V.IsAutomorphic Y) {w : FinPlace E}
    (hw : w.IsSplit) {χ : AutChar E} (hχ : CharUnramifiedAt χ.baseChange.finPart (star w))
    (hY_sph : Y ∈ sphericalAt (finRightRep E 1) w) {X : ℂ}
    (hY_hecke : heckePolyOp (finRightRep E 1) hw X Y = 0) {φ : 𝒮 (W'.hom V)}
    (hφ : projOn (W'.hom V) {star w} φ = φ) {k : ℕ} (hk : card n = card m + k)
    (hX_factor : √w.q ^ (card m + 2 * k) * ‖X‖ ≤ 1)
    (hX_root : √w.q ^ (2 * (card m + 1) + k) * ‖X‖ ≤ 1)
    (h_bdd : BddAbove (.range fun g : G E t ↦ ‖lift (pairThetaKer W' V χ 1).swap φ Y g‖)) :
    lift (pairThetaKer W' V χ 1).swap φ Y = 0 := by
  -- The descent `F` is spherical at `w` and inherits a Hecke equation at `X'`, up to a product.
  obtain ⟨hF_sph, h_transfer⟩ := lift_swap_heckePolyOp hk hw hχ
    (by simp [CharUnramifiedAt] : CharUnramifiedAt (1 : AutChar E).baseChange.finPart (star w)) hφ
    (hY.mem_rapidFunctions fun _ _ ↦ rfl) hY_sph
  set F : G E t → ℂ := lift (pairThetaKer W' V χ 1).swap φ Y
  set X₀ : ℂ := χ.frobValue m (star w) * X with hX₀
  set X' : ℂ := w.q ^ k * χ.frobValue m (star w) / AutChar.frobValue 1 n (star w) * X with hX'
  have h_hecke : qPochhammer w.q k X₀ • heckePolyOp (finRightRep E t) hw X' F = 0 := by
    rw [← h_transfer, hY_hecke]
    simp [lift, funext_iff]
  -- Both size conditions are written in powers of `√q`.
  have h_sqrt (j : ℕ) : (w.q : ℝ) ^ j = √w.q ^ (2 * j) := by simp [pow_mul]
  have h_sqrt_pos : 0 < √(w.q : ℝ) := sqrt_pos.2 (mod_cast w.one_lt_q.le)
  have h_norm₀ : ‖X₀‖ = √w.q ^ card m * ‖X‖ := by simp [hX₀, norm_frobValue]
  have h_norm' : ‖X'‖ = √w.q ^ k * ‖X‖ := by
    have h_ratio : √(w.q : ℝ) ^ (2 * k) * √w.q ^ card m / √w.q ^ (card m + k) = √w.q ^ k := by
      field
    simp [hX', norm_frobValue, h_sqrt, hk, h_ratio]
  have h_factor : qPochhammer w.q k X₀ ≠ 0 := qPochhammer_ne_zero w.one_lt_q <| by
    rwa [h_norm₀, h_sqrt, ← mul_assoc, ← pow_add, add_comm]
  have h_small : w.q ^ (card m + 1) * ‖X'‖ ≤ 1 := by
    rwa [h_norm', h_sqrt, ← mul_assoc, ← pow_add]
  exact eq_zero_of_heckePolyOp_eq_zero hw hF_sph
    ((smul_eq_zero.1 h_hecke).resolve_left h_factor) h_small h_bdd

/-- With no plane to split off, the zero term is the whole kernel: if `W'` splits over `W` along an
empty frame and the descents of `Y` to `W` vanish, then so do those to `W'`. -/
lemma DescentsVanish.of_isEmpty {S : Set (FinPlace E)} (h_vanish : DescentsVanish W V a S Y)
    (D : W'.Splitting W p) [IsBaseAdapted D] [IsEmpty p] : DescentsVanish W' V a S Y := by
  refine fun φ hφ ↦ funext fun g ↦ ?_
  have h_whole (ψ : 𝒮 (W'.hom V)) : θ (W.hom V) (D.homSlice V 0 ψ) = θ (W'.hom V) ψ := by
    simp [univ_eq_empty, mulVec_eq_sum, homSlice, zeroTerm_apply]
  simpa only [lift_pairThetaKer_swap_apply, h_whole, Fintype.card_eq_zero, pow_zero, mul_one,
    Pi.zero_apply] using h_vanish.integral_homSlice_eq_zero D hφ g

/-- Let `Σ` consist of the places of `A` and their conjugates, and let the descents of the
automorphic function `Y` to `W`, twisted by the character `a`, by data that are vacuum off `Σ`
vanish. Let `w` be a split place off `Σ` with the base change of `a` unramified at `star w`. Let `Y`
be spherical at `w` and killed by the Hecke polynomial at a point `X` of modulus
`q^(1 - t' - r'/2)`, where `r'` is the rank of `W` and `r' + t'` that of `V`. If `W'` is `W` plus
`l = card p` hyperbolic planes and `r' + 2 l + 3 < t'`, then the descents of `Y` to `W'` twisted by
`a * upsilonU1 ^ l` vanish, with `upsilonU1` the restriction of the character `υ` of the Weil data
to norm-one ideles. -/
lemma descentsVanish_add_planes {A : Set (FinPlace E)} (hA : A.IsConjDisjoint)
    (h_vanish : DescentsVanish W V a A.conjClosureᶜ Y) (D : W'.Splitting W p) [IsBaseAdapted D]
    (hY : V.IsAutomorphic Y) {w : FinPlace E} (hw : w.IsSplit) (hw_off : w ∉ A.conjClosure)
    (ha : CharUnramifiedAt a.baseChange.finPart (star w))
    (hY_sph : Y ∈ sphericalAt (finRightRep E 1) w) {X : ℂ}
    (hX : ‖X‖ = (√w.q ^ card r * w.q ^ (card n - card r - 1))⁻¹)
    (hY_hecke : heckePolyOp (finRightRep E 1) hw X Y = 0)
    (h_rank : 2 * card r + 2 * card p + 3 < card n) :
    DescentsVanish W' V (a * upsilonU1 ^ card p) A.conjClosureᶜ Y := by
  induction' hl : card p with l ih generalizing m p
  · rw [card_eq_zero_iff] at hl
    simpa using h_vanish.of_isEmpty D
  -- It is enough to treat the data `φ = v_P ⊗ Ψ ⊗ vac`.
  refine .of_schrodingerOp hA hY fun P Ψ _ ↦ ?_
  set χ : AutChar E := a * upsilonU1 ^ (l + 1) with hχ_eq
  set φ : 𝒮 (W'.hom V) := integrated (W'.hom V) (polyVector (realSigns E (homSigns t 1)) P)
    (schrodingerOp (W'.hom V) A Ψ (vacElem (W'.hom V)))
  -- The descent is bounded: split off one plane, and use the induction hypothesis for the rest.
  have h_bdd : BddAbove (.range fun g : G E t ↦ ‖lift (pairThetaKer W' V χ 1).swap φ Y g‖) := by
    obtain ⟨D', hD', -⟩ := exists_isBaseAdapted_comp_removePlanes D
      (equivOfCardEq (by simp [hl, add_comm] : card (Unit ⊕ Fin l) = card p))
    have h_below : DescentsVanish (hyperbolicSum (Fin l) W) V (a * upsilonU1 ^ l) A.conjClosureᶜ
      Y :=
      ih (removePlanes (Fin l) W) (by grind [Fintype.card_fin]) (Fintype.card_fin l)
    simpa only [mul_assoc, ← pow_succ] using h_below.bddAbove_lift hA hY D' P Ψ
  have hχ : CharUnramifiedAt χ.baseChange.finPart (star w) := fun u hu ↦ by
    simp [hχ_eq, ha u hu, charUnramifiedAt_upsilon _ u hu]
  have hφ : projOn (W'.hom V) {star w} φ = φ := by
    rw [projOn_integrated,
      projOn_schrodingerOp_vacElem _ (by simpa [or_comm, and_comm] using hw_off)]
  have h_card : card m = card r + 2 * (l + 1) := by rw [D.card_eq, hl]
  -- Here `|X|⁻¹ = √q ^ d` with `d = r' + 2 (t' - 1)`, and both exponents needed are at most `d`.
  have h_one_le : 1 ≤ √(w.q : ℝ) := one_le_sqrt.2 (mod_cast w.one_lt_q.le)
  have h_size {j : ℕ} (hj : j ≤ card r + 2 * (card n - card r - 1)) : √w.q ^ j * ‖X‖ ≤ 1 := by
    have h_norm : ‖X‖ = (√w.q ^ (card r + 2 * (card n - card r - 1)))⁻¹ := by
      rw [hX, pow_add, pow_mul, sq_sqrt (Nat.cast_nonneg _)]
    rw [h_norm, mul_inv_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ h_one_le hj
  obtain ⟨k, hk⟩ : ∃ k : ℕ, card n = card m + k := Nat.exists_eq_add_of_le (by omega)
  -- So both size conditions of `lift_eq_zero_of_heckePolyOp_eq_zero` hold.
  exact lift_eq_zero_of_heckePolyOp_eq_zero hY hw hχ hY_sph hY_hecke hφ hk (h_size (by omega))
    (h_size (by omega)) h_bdd

end New.SiegelWeil

end GrhPort0

-- New.OneLift.FalseLifts.PeriodsOfFalseLifts
section GrhPort1

/-!
# The tower of descents and the periods of false lifts

This file applies the inductive step of `New.OneLift.FalseLifts.HyperbolicPlaneStep` to false lifts
`Ξ` on a definite space `I_n`. Such a `Ξ` is killed by the descent `O.normalizedDescent` to `W`, by
the hyperplane sums at the chosen places, and by one Hecke polynomial. The file builds the tower of
vanishing descents to `W ⊕ ℍ^N` and deduces that the periods of `Ξ` over the block `I_l` of
`I_n = I_N ⊕ I_l` vanish, written as class sums. Here `O` is a descent pair `(W, I_n)`
(`New.DescentPair`) of ranks `r < n`. It carries two finite families of finite places, the chosen
places `O.chosenPlace` and the twist places `O.twistPlace`, which together form the level
`O.places`, and a character `O.tamePart w` of each residue field; the results on the tower and on
periods assume `2 r + 2 N + 3 < n`.

## Main definitions and results

* `New.Rows.stdClassSum_gramForm_eq_zero`: Periods of false lifts vanish, as class sums.

## The steps of the argument

* The bottom of the tower: `New.Rows.lift_polyVector_blockDatum_eq_zero` passes from the harmonic
  polynomial to all polynomials, and `New.DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate`
  passes from the block datum to all data.
* The tower `New.Rows.descentsVanish_hyperbolicSum`: all descents of the coefficients of `Ξ` to
  `W ⊕ ℍ^N` vanish, for data that are the vacuum off the places of the level.
* From descents to periods, for `I_n = I_N ⊕ I_l`:
  `New.Rows.integral_conj_pairTheta_mul_algFormCoeff_eq_zero` absorbs the kernel of `W` and applies
  `New.SiegelWeil.integral_blockEmb_eq_zero_of_descentsVanish`, which takes a Fourier coefficient
  and varies the datum.
* The theorem `New.Rows.stdClassSum_gramForm_eq_zero` writes the periods over the block `I_l` as
  class sums `New.stdClassSum`. `New.Rows.stdClassSum_gramForm_eq_zero_of_rank_one` is the case of
  false lifts from a line; that of false lifts on `V_j` is in
  `New.OneLift.ComparisonOperator.GluingMaps`.
* Two uses: `New.Rows.stdClassSum_period_eq_zero` for point forms, and
  `New.Rows.DividedSplitting.stdClassSum_inner_productForm_eq_zero` for the product forms
  `New.Rows.DividedSplitting.productForm` of the kernel vectors.

Notions from other files:
* `New.pairWeil`: the Weil representation of U(W) × U(V) on the data space 𝒮(Hom(W, V)), twisted by
  two characters of U(1); `New.Space.θ` is the theta functional on that space.
* `New.Space.projOn`: the projection whose fixed vectors are the data that are the vacuum at the
  places of a set `S` and their conjugates. For `S` the complement of the places of the level and
  their conjugates, these are the test vectors.
* `New.heckePolyOp`: the operator ∑ (−X)^i q^(i choose 2) T_{w,i}, q the order of the residue field
  at w; `New.sphericalAt π w` is the space of vectors spherical at w.
* `New.algFormCoeff`: the matrix coefficient `g ↦ L (ρ(g_∞⁻¹) φ(g_f))` of a form `φ` at a functional
  `L`, with `ρ` the representation `New.conjWeylRep` on the vectors `New.WeylIndex n κ → ℂ` and `L`
  often `New.gramForm ζ`, the invariant inner product with `ζ`.
* `New.SiegelWeil.descentsVanish_add_planes`: vanishing of descents passes from `W` to `W` plus
  hyperbolic planes for `Y` killed by a Hecke polynomial at a small point.

## Relation to the literature

Let V=V₁⊕V₂ with V₁ of small rank, and take a form on a definite U(V) that is killed by theta
descent, by the hyperplane sums at the chosen places (as good forms are), and by a Hecke polynomial
at one split place at the smallest root of lifts. Then it has zero theta periods over U(V₂), so the
forms built from these kernels are orthogonal to it. It is known that vanishing of lifts in a theta
tower kills theta periods on a subgroup. Related work: C. Wu, Poles of Eisenstein series and theta
lifts for unitary groups, arXiv 2104.11954, 2021; Ginzburg–Jiang–Soudry, Poles of L-functions and
theta liftings for orthogonal groups, 2009; Jiang–Wu, On (χ,b)-factors of cuspidal automorphic
representations of unitary groups I, 2016; Rallis, On the Howe duality conjecture, 1984.
-/

section MemberOrthogonality

namespace New.Rows

open Matrix MeasureTheory ComplexConjugate Sum Fintype SiegelWeil Exchange Space DescentPair
  WeilData Fock Gf G ThetaKernel AutChar Prod

variable {E r n N ι l : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype l] [DecidableEq l] [WeilData E]
  {O : DescentPair E r n}

/-- Let `O` be a descent pair `(W, I_n)` that fits the parameter `l₀` on `W`, and let the descent
`O.normalizedDescent` to `W` kill the form `Ξ` on `I_n`. Then the descent to `W`, twisted by the
character `O.charW`, of the conjugate matrix coefficient (`algFormCoeff`) of `Ξ` at the highest
vector vanishes for every datum `v_P ⊗ O.blockDatum`, where `v_P` is the Fock vector of a polynomial
`P` and `O.blockDatum` is the finite datum of the pair. -/
lemma lift_polyVector_blockDatum_eq_zero {l₀ : NumberField.InfinitePlace E → r → ℤ} [Nonempty r]
    (h_fits : O.FitsParams l₀) {Ξ : O.FormV} (h_theta : O.normalizedDescent Ξ = 0)
    (P : MvPolynomial (NumberField.InfinitePlace E × n × r) ℂ) :
    lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
      (integrated (O.W.hom (stdSpace E n)) (polyVector (realSigns E (homSigns O.signs 1)) P)
        O.blockDatum.val)
      (star (algFormCoeff 1 (gramForm (highestVector O.columnCount O.paramV)) Ξ.val)) = 0 := by
  let y : G E 1 → ℂ := star (ofAlgForm O.paramV 1 Ξ.val)
  let φ : 𝒮 (O.W.hom (stdSpace E n)) := integrated (O.W.hom (stdSpace E n))
    (polyVector (realSigns E (homSigns O.signs 1)) P) O.blockDatum.val
  -- `O.normalizedDescent Ξ` is a nonzero multiple of the conjugate of the descent `F` by the
  -- harmonic datum.
  let F : G E O.signs → ℂ :=
    lift O.pairThetaKernel.swap (O.fockDatum (highestVector O.columnCount O.paramV)) y
  have h_harmonic : F = 0 := by
    rw [normalizedDescent_eq_smul_star_lift_swap, smul_eq_zero, star_eq_zero] at h_theta
    exact h_theta.resolve_left (by simp [-card_pi])
  -- The descent by `φ` is `F` convolved with a test function `α` on the real points of `U(W)`.
  obtain ⟨α, hα⟩ := h_fits.isEdge.swapped.lift_isForm_and_eq_realConv _ ⟨P, rfl⟩
  obtain ⟨-, h_conv : lift O.pairThetaKernel.swap φ y = realConv α F⟩ :=
    hα O.pairThetaKernel.swap (f := O.blockDatum.val)
      (by simp [pairWeil_integrated O.W (stdSpace E n) O.charW O.charV])
      (isForm_ofAlgForm O.isHCParam_paramV Ξ.val).conj
  have h_poly : lift (pairThetaKer O.W (stdSpace E n) O.charW O.charV).swap φ y = 0 := by
    simp [h_conv, h_harmonic, realConv, funext_iff]
  -- The character `O.charV` only multiplies the descent by a character of `det g`.
  change lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap φ y = 0
  funext g
  simpa [lift_pairThetaKer_swap_apply, pairWeil_apply, mul_left_comm _ _⁻¹, mul_assoc,
    integral_const_mul] using congrFun h_poly g

open scoped Classical in
/-- Let the archimedean parameter `l₀` on `W` correspond to the parameter `O.paramV` on `I_n`,
compatibly with the weights of `O` (`O.FitsParams`), and let the residue characters
`χ_v = O.tamePart v` be nontrivial at the twist places. Let the algebraic form `Ξ` on `U(I_n)` be
killed by
* each product over the chosen places `v` of the sums `∑ χ_v(det s)⁻¹ s` over the invertible
  `s = 1 + u λ_v`, for rows `λ_v` that are not all zero,
* the theta descent `O.normalizedDescent` to `W`,
* the Hecke polynomial at the number `O.liftHeckeRoot w`, for a split place `w` of norm `q` off the
  level.

If `2 card r + 2 card N + 3 < card n`, then the theta descents to `W ⊕ ℍ^N` of the conjugate matrix
coefficient of `Ξ` at any vector `ζ` vanish, for all data of the Weil representation that are the
vacuum at the finite places other than those of the level and their conjugates
(`DescentsVanish`). -/
lemma descentsVanish_hyperbolicSum {l₀ : NumberField.InfinitePlace E → r → ℤ} [Nonempty r]
    (h_fits : O.FitsParams l₀) (h_ramified : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    {Ξ : O.FormV} (h_hyperplane : O.HyperplaneSumsAnnihilate Ξ)
    (h_theta : O.normalizedDescent Ξ = 0) {w : FinPlace E} {hw : star w ≠ w}
    {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n) (ζ : WeylIndex n O.columnCount → ℂ) :
    DescentsVanish (hyperbolicSum N O.W) (stdSpace E n) (O.charW * upsilonU1 ^ card N)
      O.places.conjClosureᶜ (star (algFormCoeff 1 (gramForm ζ) Ξ.val)) := by
  let y (ζ : WeylIndex n O.columnCount → ℂ) : G E 1 → ℂ := star (algFormCoeff 1 (gramForm ζ) Ξ.val)
  have hy (ζ : WeylIndex n O.columnCount → ℂ) : (stdSpace E n).IsAutomorphic (y ζ) :=
    isAutomorphic_star_algFormCoeff _ Ξ
  let ζ₀ : WeylIndex n O.columnCount → ℂ := highestVector O.columnCount O.paramV
  -- First take the highest vector `ζ₀`. The descents to `W` vanish, and
  -- `descentsVanish_add_planes` applies at `w`, to the conjugate of the point `O.liftHeckeRoot w`.
  have h_bottom : DescentsVanish O.W (stdSpace E n) O.charW O.places.conjClosureᶜ (y ζ₀) :=
    descentsVanish_of_hyperplaneSumsAnnihilate _ h_ramified h_hyperplane
      (lift_polyVector_blockDatum_eq_zero h_fits h_theta)
  have h_disj : O.places.IsConjDisjoint := by grind [O.apart.star_ne]
  have h_sph : y ζ₀ ∈ sphericalAt (finRightRep E 1) w := by
    have h_fix (k : ↥(stdLevel E n ⊓ supportedOn n {w})) :
        algFormRep O.columnCount O.detExp k Ξ.val = Ξ.val := by
      simpa using mem_levelSpace.1 (Ξ.mem_sphericalAt hw_off) k
    simp [y, funext_iff, ← algFormCoeff_algFormRep, h_fix]
  have h_norm : ‖conj (O.liftHeckeRoot w)‖ = (√w.q ^ card r * w.q ^ (card n - card r - 1))⁻¹ := by
    simp [liftHeckeRoot, frobValue]
  have hy_hecke : heckePolyOp (finRightRep E 1) hw (conj (O.liftHeckeRoot w)) (y ζ₀) = 0 := by
    -- The conjugate coefficient is a conjugate-linear equivariant map `L` on forms.
    let L : AlgForm (E := E) n O.columnCount O.detExp →ₗ⋆[ℂ] G E 1 → ℂ :=
      (starLinearEquiv ℂ).toLinearMap ∘ₛₗ algFormCoeff 1 (gramForm ζ₀)
    calc _ = L (heckePolyOp (algFormRep O.columnCount O.detExp) hw (O.liftHeckeRoot w) Ξ.val) :=
        (map_heckePolyOp L _ (by simp [L, funext_iff, algFormCoeff_algFormRep])).symm
      _ = L 0 := congrArg L (congrArg Subtype.val h_hecke)
      _ = 0 := map_zero L
  have h_top : DescentsVanish (hyperbolicSum N O.W) (stdSpace E n) (O.charW * upsilonU1 ^ card N)
      O.places.conjClosureᶜ (y ζ₀) :=
    descentsVanish_add_planes h_disj h_bottom (removePlanes N O.W) (hy ζ₀) hw hw_off
      (HasWeight.charUnramifiedAt rfl rfl) h_sph h_norm hy_hecke h_rank
  -- For real `x` the translate of `y ζ₀` by `x` is the coefficient at `x ζ₀`, and these vectors
  -- span.
  refine fun φ hφ ↦ funext fun g ↦ ?_
  let coeff : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] (stdSpace E n).rapidFunctions.toSubmodule :=
    { toFun ζ := ⟨y ζ, (hy ζ).mem_rapidFunctions fun _ _ ↦ rfl⟩
      map_add' := by simp [y, algFormCoeff, funext_iff]
      map_smul' := by simp [y, algFormCoeff, funext_iff] }
  let Θ : ThetaKernel (𝒮 ((hyperbolicSum N O.W).hom (stdSpace E n))) (stdSpace E n)
    (hyperbolicSum N O.W) :=
    (pairThetaKer (hyperbolicSum N O.W) (stdSpace E n) (O.charW * upsilonU1 ^ card N) 1).swap
  let descent : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ := .proj g ∘ₗ Θ.liftBilin φ ∘ₗ coeff
  suffices h_descent : descent = 0 from LinearMap.congr_fun h_descent ζ
  refine eq_zero_of_forall_map_translate_highestVector_eq_zero O.isHCParam_paramV.injective
    O.detExp descent fun x ↦ ?_
  have h_translate : y (conjWeylRep O.columnCount O.detExp x ζ₀) = fun h ↦ y ζ₀ (h * (x, 1)) := by
    simp [funext_iff, y, algFormCoeff_apply, ← gramForm_conjWeylRep (e := O.detExp) x ζ₀]
  change lift Θ φ (y (conjWeylRep O.columnCount O.detExp x ζ₀)) g = 0
  rw [h_translate]
  exact congrFun (h_top.comp_mul_right (hy ζ₀) (by simp) φ hφ) g

variable {l₀ : NumberField.InfinitePlace E → r → ℤ} [Nonempty r]

open NumberField (InfinitePlace RingOfIntegers)

omit [Nonempty r] in
/-- At every point `p` of `U(W)(𝔸) × U(V)(𝔸)` some datum `φ` in `𝒮(Hom(W, V))` has a nonzero theta
kernel `pairTheta W V a b φ p`, twisted by the characters `a` and `b`. This `φ` can be chosen fixed
by `projOn (W.hom V) T`, the mean over the Heisenberg operators of integral vectors at the places of
`T` and their conjugates. -/
lemma exists_projOn_eq_pairTheta_ne_zero {s : r → ℤˣ} {t : n → ℤˣ} (W : Space E r s)
    (V : Space E n t) (a b : AutChar E) (T : Set (FinPlace E)) (p : G E s × G E t) :
    ∃ φ : 𝒮 (W.hom V), projOn (W.hom V) T φ = φ ∧ pairTheta W V a b φ p ≠ 0 := by
  -- The translate `φ₀` of the vacuum is not zero, so it is not zero at some real point `x`.
  let φ₀ : 𝒮 (W.hom V) := pairWeil W V a b p (vacElem _)
  have hφ₀ : φ₀ ≠ 0 := fun h_zero ↦ by
    simpa [φ₀] using congrArg (fun φ ↦ dataInner (W.hom V) φ φ) h_zero
  obtain ⟨x, hx⟩ : ∃ x, φ₀ (realVec x) ≠ 0 := not_forall.1 (mt eq_zero_of_apply_realVec_eq_zero hφ₀)
  -- Translate the vacuum by the real matrix `h⁻¹ x g`, where `p = (g, h)`.
  let x' : n × r → 𝔸 E := matrixToVec (p.2⁻¹.adeleMatrix * vecToMatrix (realVec x) *
    p.1.adeleMatrix)
  have hx' (i : n × r) (v : FinPlace E) : (x' i).2 v = 0 := by
    simp [x', matrixToVec, vecToMatrix, realVec, Matrix.mul_apply, snd_sum]
  refine ⟨(W.hom V).ϱ x' (vacElem _), ?_, ?_⟩
  · rw [projOn_rho _ fun i v _ ↦ hx' i v, projOn_vacElem]
  · rwa [pairTheta, ← rho_pairWeil, theta_rho]

open scoped Classical in
/-- Let the archimedean parameter `l₀` on `W` correspond to the parameter `O.paramV` on `I_n`
(`O.FitsParams`), and let the residue characters `O.tamePart` be nontrivial at the twist places. A
false lift is here an algebraic form `Ξ` on the definite group `U(I_n)` with three properties. It is
killed by the hyperplane sums at the chosen places. It is killed by the theta descent
`O.normalizedDescent` to `W`. It is killed by the Hecke polynomial at a split place `w` off the
level, taken at the number `O.liftHeckeRoot w` of modulus `q^(1 - n + r / 2)`, `q` the norm of `w`.
Let `ε` split `I_n = I_N ⊕ I_l` with `2 r + 2 N + 3 < n`. Then the integral over `h₂` in the adelic
quotient of `U(I_l)` of the conjugate theta kernel of the pair `O.W, I_l` times the matrix
coefficient `algFormCoeff 1 (gramForm ζ) Ξ` at `(h₁, h₂) γ` is zero. This holds for every vector
`ζ`, every character `b` of `U(1)` twisting the kernel, all `g` and `h₁`, every finite `γ` supported
on `O.places`, and all data `φ` that are the vacuum off these places and their conjugates. -/
theorem integral_conj_pairTheta_mul_algFormCoeff_eq_zero (hO_fits : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    (h_reflect : O.HyperplaneSumsAnnihilate Ξ) (hθ : O.normalizedDescent Ξ = 0)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n) (ε : N ⊕ l ≃ n)
    (ζ : WeylIndex n O.columnCount → ℂ) (b : AutChar E) (g : G E O.signs) (h₁ : G E (1 : N → ℤˣ))
    {γ : Gf E n} (hγ : γ ∈ supportedOn n O.places) {φ : 𝒮 (O.W.hom (stdSpace E l))}
    (hφ : projOn (O.W.hom (stdSpace E l)) O.places.conjClosureᶜ φ = φ) :
    ∫ h₂ : G E (1 : l → ℤˣ), conj (pairTheta O.W (stdSpace E l) O.charW b φ (g, h₂)) *
      algFormCoeff 1 (gramForm ζ) Ξ.val (blockEmb (e := ε) elim_one_one.symm (h₁, h₂) * (1, γ))
      ∂(stdSpace E l).quotMeasure = 0 := by
  -- Absorb the theta kernel of `W` into the matrix coefficient and apply
  -- `integral_blockEmb_eq_zero_of_descentsVanish`. All functions are conjugated, as in
  -- `DescentsVanish`.
  let T : Set (FinPlace E) := O.places.conjClosureᶜ
  let diag : G E 1 × G E 1 →* G E 1 := blockEmb (e := ε) elim_one_one.symm
  let y : G E 1 → ℂ := star (algFormCoeff 1 (gramForm ζ) Ξ.val)
  have hy : (stdSpace E n).IsAutomorphic y := isAutomorphic_star_algFormCoeff _ Ξ
  -- The descents of the translate `y₁` to `W ⊕ ℍ^N` vanish, as `γ` is `1` off `O.places`.
  let y₁ (h : G E 1) : ℂ := y (h * (1, γ))
  have hy₁ : (stdSpace E n).IsAutomorphic y₁ := hy.comp_mul_right (1, γ)
  have hy₁_desc : DescentsVanish (hyperbolicSum N O.W) (stdSpace E n)
      (O.charW * upsilonU1 ^ card N) T y₁ :=
    (descentsVanish_hyperbolicSum hO_fits h_twist h_reflect hθ h_hecke h_rank ζ).comp_mul_right hy
      fun v hv ↦ by simp [mem_supportedOn.1 hγ v (hv ∘ .inl) (hv ∘ .inr)]
  -- Complete `φ` by a datum `φ''` on the first block whose kernel is not zero at `(g, h₁)`.
  obtain ⟨φ'', hφ'', hc''⟩ :=
    exists_projOn_eq_pairTheta_ne_zero O.W (stdSpace E N) O.charW b⁻¹ T (g, h₁)
  let Φ : 𝒮 (O.W.hom (stdSpace E n)) := boxProd (homSigns_sum_target (e := ε) (by simp)) φ'' φ
  have hΦ : projOn _ T Φ = Φ := by rw [← boxProd_projOn, hφ'', hφ]
  let ϑ (h : G E 1) : ℂ := pairTheta O.W (stdSpace E n) O.charW 1 Φ (g, h)
  let y₂ (h : G E 1) : ℂ := ϑ h * y₁ h
  have hy₂_rat : (stdSpace E n).Γ.FixesLeft y₂ := fun δ hδ h ↦
    congrArg₂ (· * ·) ((pairThetaKer O.W (stdSpace E n) O.charW 1).swap.theta_rat_mul δ hδ h)
      (hy₁.rat_mul δ hδ h)
  -- The level off the places of `O.places` fixes `y₂`: it fixes `Φ`, as the character of `W` is
  -- unramified, and it fixes `Ξ` and commutes with `γ`.
  have hy₂_level : HasLevel y₂ (stdLevel E n ⊓ supportedOn n T) := by
    intro k hk h
    have hk_off : k ∈ Gf.trivialOn n O.places := supportedOn_compl.le hk.2
    have h_datum : pairWeil O.W (stdSpace E n) O.charW 1 ((1, 1), (1, k)) Φ = Φ := by
      rw [pairWeil_eq_smul_of_projOn_eq _ hΦ (one_mem _) hk]
      simp [upsilonU1_detFin_eq_one_of_mem_stdLevel hk.1]
    have h_kernel : ϑ (h * (1, k)) = ϑ h := by
      simp only [ϑ]
      rw [← mul_one g, ← mk_mul_mk, pairTheta_mul, mul_one]
      exact congrArg (pairTheta O.W (stdSpace E n) O.charW 1 · (g, h)) h_datum
    have h_form : algFormRep O.columnCount O.detExp k Ξ.val = Ξ.val :=
      Ξ.algFormRep_eq_self_of_mem (inf_trivialOn_le_levelOf ⟨hk.1, hk_off⟩)
    have h_comm : h * (1, k) * (1, γ) = h * (1, γ) * (1, k) := by
      simp [mul_assoc h, (commute_supportedOn_trivialOn hγ hk_off).eq]
    simp only [y₂, y₁, y, h_kernel, h_comm, Pi.star_apply, ← algFormCoeff_algFormRep _ k, h_form]
  -- Kernels multiply in the sum `W ⊕ ℍ^N`, so a descent of `y₂` to `ℍ^N` is a descent of `y₁`.
  have hy₂_desc :
      DescentsVanish (hyperbolicSpace E N) (stdSpace E n) (1 * upsilonU1 ^ card N) T y₂ := by
    refine fun φ' hφ' ↦ funext fun g' ↦ ?_
    let Φ' : 𝒮 ((hyperbolicSum N O.W).hom (stdSpace E n)) := boxProd homSigns_sum_source φ' Φ
    have hΦ' : projOn _ T Φ' = Φ' := (boxProd_projOn ..).symm.trans (by rw [hφ', hΦ])
    have h_kernel (h : G E 1) :
        pairTheta (hyperbolicSum N O.W) (stdSpace E n) (O.charW * upsilonU1 ^ card N) 1 Φ'
          (.sum (g', g), h) =
          pairTheta (hyperbolicSpace E N) (stdSpace E n) (1 * upsilonU1 ^ card N) 1 φ' (g', h) * ϑ
            h := by
      rw [mul_comm O.charW, one_mul]
      exact (congrArg _ (pairWeil_boxProd_source ..)).trans (theta_boxProd_source ..)
    refine (integral_congr_ae (.of_forall fun h ↦ ?_)).trans
      (congrFun (hy₁_desc Φ' hΦ') (.sum (g', g)))
    change pairTheta (hyperbolicSpace E N) _ _ 1 φ' (g', h) * y₂ h =
      pairTheta (hyperbolicSum N O.W) _ _ 1 Φ' (.sum (g', g), h) * y₁ h
    rw [h_kernel, mul_assoc]
  have h_period : ∫ h₂, y₂ (diag (h₁, h₂)) ∂(stdSpace E l).quotMeasure = 0 :=
    integral_blockEmb_eq_zero_of_descentsVanish (.mul (by fun_prop) hy₁.continuous) hy₂_rat
      hy₂_level ε _ hy₂_desc h₁
  -- Kernels multiply in the sum `I_n = I_N ⊕ I_l` too.
  have h_factor (h₂ : G E 1) : ϑ (diag (h₁, h₂)) =
      pairTheta O.W (stdSpace E N) O.charW b⁻¹ φ'' (g, h₁) *
        pairTheta O.W (stdSpace E l) O.charW b φ (g, h₂) := by
    have h_mat : (diag (h₁, h₂)).adeleMatrix.submatrix ε ε = fromBlocks h₁.adeleMatrix 0 0
      h₂.adeleMatrix := by
      simp [diag, blockEmb]
    simp only [← inv_mul_cancel b, ϑ, pairTheta, Φ]
    rw [pairWeil_boxProd_target (by simp) _ _ _ _ h_mat, theta_boxProd_target (by simp) _ (by simp)]
  simp only [y₂, h_factor, mul_assoc, integral_const_mul, mul_eq_zero, hc'', false_or] at h_period
  rw [← star_eq_zero, ← starRingEnd_apply, ← integral_conj, ← h_period]
  simp [y₁, y, diag]

open scoped Classical in
/-- Let the archimedean parameter `l₀` on `W` correspond to the parameter `O.paramV` on `I_n`
(`O.FitsParams`), and let the residue characters `O.tamePart` be nontrivial at the twist places. Let
the algebraic form `Ξ` on `U(I_n)` be killed by the hyperplane sums at the chosen places. Let `Ξ`
also be killed by the theta descent `O.normalizedDescent` to `W`, and by the Hecke polynomial at the
number `O.liftHeckeRoot w` for a split place `w` off the level. Let `ε` split `I_n = I_N ⊕ I_l` with
`2 #r + 2 #N + 3 < #n`, and let `x` be supported on `O.places`. Let `ϑ` be a function on the finite
points of `U(I_l)` whose coordinates, moved by the real points, are multiples of conjugate theta
kernels of the pair `O.W, I_l` with data that are the vacuum off `O.places` and their conjugates.
Let the conjugate-linear map `C` carry its values to the space of values of `Ξ`, equivariantly for
the real points of `U(I_l)` acting by `conjWeylRep`, the representation of the given weight. Then
the invariant inner product `gramForm` of `C (ϑ h)` with `Ξ ((h₁, h) x)`, the block point being
`U.block ε (h₁, h)`, is left invariant under the rational points. Its class sum `stdClassSum` is
zero at every level `K` that fixes it. -/
theorem stdClassSum_gramForm_eq_zero (hO_fits : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    (h_reflect : O.HyperplaneSumsAnnihilate Ξ) (hθ : O.normalizedDescent Ξ = 0)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n) (ε : N ⊕ l ≃ n) {κ : InfinitePlace E → ℕ → ℕ}
    (C : (WeylIndex l κ → ℂ) →ₗ⋆[ℂ] WeylIndex n O.columnCount → ℂ)
    (hC : ∀ (g : GInf E (1 : n → ℤˣ)) (y : GInf E (1 : l → ℤˣ)) (ζ : WeylIndex l κ → ℂ),
      (∀ τ : InfinitePlace E, (g τ : GL n ℂ) = reindexGL ε (blockGL (1, y τ))) →
        conjWeylRep O.columnCount O.detExp g (C ζ) = C (conjWeylRep κ 0 y ζ))
    (ϑ : Gf E l → WeylIndex l κ → ℂ)
    (h_kernels : ∀ j : WeylIndex l κ, ∃ (c : ℂ) (g : G E O.signs) (b : AutChar E)
      (φ : 𝒮 (O.W.hom (stdSpace E l))),
      projOn (O.W.hom (stdSpace E l)) O.places.conjClosureᶜ φ = φ ∧
        ∀ (u : GInf E (1 : l → ℤˣ)) (h : Gf E l), conjWeylRep κ 0 u⁻¹ (ϑ h) j =
          c * conj (pairTheta O.W (stdSpace E l) O.charW b φ (g, u, h)))
    (h₁ : Gf E N) {x : Gf E n} (hx : x ∈ supportedOn n O.places) :
    let f (h : Gf E l) : ℂ := gramForm (C (ϑ h)) (Ξ (U.block ε (h₁, h) * x))
    (∀ δ ∈ (stdSpace E l).Γ, ∀ h : Gf E l, f (δ.2 * h) = f h) ∧
      ∀ (K : Subgroup (Gf E l)) [IsLevel K], K ≤ rightStabilizer f → stdClassSum K f = 0 := by
  intro f
  let diag : G E 1 × G E 1 →* G E 1 := blockEmb (e := ε) elim_one_one.symm
  -- One kernel and one matrix coefficient `y j` for each coordinate of `ϑ`.
  choose c g b φ hφ h_coord using h_kernels
  let y (j : WeylIndex l κ) : G E 1 → ℂ := algFormCoeff 1 (gramForm (C (Pi.single j 1))) Ξ.val
  let F (j : WeylIndex l κ) (h₂ : G E 1) : ℂ :=
    conj (pairTheta O.W (stdSpace E l) O.charW (b j) (φ j) (g j, h₂)) *
      y j (diag ((1, h₁), h₂) * (1, x))
  have hy (j : WeylIndex l κ) : (stdSpace E n).IsAutomorphic (y j) :=
    isAutomorphic_algFormCoeff Ξ.val
  have hF_cont (j : WeylIndex l κ) : Continuous (F j) :=
    .mul (by fun_prop) ((hy j).continuous.comp (by fun_prop))
  have hF_rat (j : WeylIndex l κ) : (stdSpace E l).Γ.FixesLeft (F j) := fun δ hδ h₂ ↦ by
    have h_diag : diag ((1, h₁), δ * h₂) = diag (1, δ) * diag ((1, h₁), h₂) := by
      rw [← map_mul diag, mk_mul_mk 1, one_mul]
    refine congrArg₂ (conj · * ·)
      ((pairThetaKer O.W (stdSpace E l) O.charW (b j)).swap.theta_rat_mul δ hδ h₂) ?_
    rw [h_diag, mul_assoc, (hy j).rat_mul (diag (1, δ)) (by simpa [diag])]
  have hF_int (j : WeylIndex l κ) : Integrable (F j) (stdSpace E l).quotMeasure :=
    (isRapid_of_isCocompact (hF_cont j) (hF_rat j)
      ((stdSpace E l).isCocompact_of_definite (by simp))).integrable (hF_cont j)
  -- The sum of the `c j * F j` is `f` at the finite part, since `C` is equivariant.
  have h_sum (u : GInf E (1 : l → ℤˣ)) (h : Gf E l) : ∑ j, c j * F j (u, h) = f h := by
    let k : GInf E (1 : n → ℤˣ) := (diag ((1, h₁), u, h)).1⁻¹
    have h_move : f h = gramForm (C (conjWeylRep κ 0 u⁻¹ (ϑ h)))
        (conjWeylRep O.columnCount O.detExp k (Ξ (U.block ε (h₁, h) * x))) := by
      rw [← hC k u⁻¹ (ϑ h) fun _ ↦ rfl, gramForm_conjWeylRep]
    simp only [F, ← mul_assoc (c _), ← h_coord, h_move]
    generalize conjWeylRep κ 0 u⁻¹ (ϑ h) = v
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [y, algFormCoeff_apply, -map_inv]
    rfl
  refine ⟨fun δ hδ h ↦ ?_, fun K _ hK ↦ ?_⟩
  · rw [← h_sum (δ.1 * 1) (δ.2 * h), ← h_sum 1 h]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (c j * ·) (hF_rat j δ hδ (1, h))
  -- The class sum of `f` is a linear combination of the periods of the `F j`.
  have h_class : ∫ h₂, ∑ j, c j * F j h₂ ∂(stdSpace E l).quotMeasure =
      (stdLevelIndex K : ℂ)⁻¹ * stdClassSum K f :=
    integral_quotMeasure_eq_classSum (fun δ hδ h₂ ↦ by simp only [hF_rat _ δ hδ h₂])
      (by simp [h_sum]) K hK (continuous_finsetSum _ fun j _ ↦ (hF_cont j).const_mul _)
  have h_period (j : WeylIndex l κ) : ∫ h₂, F j h₂ ∂(stdSpace E l).quotMeasure = 0 :=
    integral_conj_pairTheta_mul_algFormCoeff_eq_zero hO_fits h_twist h_reflect hθ h_hecke h_rank
      ε _ (b j) (g j) (1, h₁) hx (hφ j)
  simpa [integral_finsetSum _ fun j _ ↦ (hF_int j).const_mul _, integral_const_mul, h_period]
    using h_class

open scoped Classical in
/-- The case of `stdClassSum_gramForm_eq_zero` in which `ϑ h` is `kernelVector O b 𝔪 Ψ κ g h`, the
vector of the values at `(g, h)` of the conjugate theta kernels of the pair `O.W, I_l`, one for each
basis polynomial of weight `κ`, with the finite datum `Ψ` modulo the ideal `𝔪`, whose places lie in
the level `O.places`. Let the archimedean parameter `l₀` on `W = O.W` correspond to that on `I_n`
(`O.FitsParams`), and let the residue characters `O.tamePart` be nontrivial at the twist places. Let
the form `Ξ` on `U(I_n)` be killed by the hyperplane sums at the chosen places, by the theta descent
to `W`, and by the Hecke polynomial at the number `O.liftHeckeRoot w` for a split place `w` off the
level. Let `ε` split `I_n = I_N ⊕ I_l` with `2 #r + 2 #N + 3 < #n`, let `C` be conjugate-linear and
equivariant for the real points of the block `I_l` acting by `conjWeylRep`, and let `x` be supported
on `O.places`. If the level `K` fixes `Ψ` and its conjugate by `x` fixes `Ξ`, then the class sum
over `K` of the invariant inner product `gramForm` of `C (ϑ h)` with `Ξ ((h₁, h) x)` is zero. -/
lemma stdClassSum_gramForm_kernelVector_eq_zero (hO_fits : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    (h_reflect : O.HyperplaneSumsAnnihilate Ξ) (hθ : O.normalizedDescent Ξ = 0)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n) (ε : N ⊕ l ≃ n) {κ : InfinitePlace E → ℕ → ℕ}
    (C : (WeylIndex l κ → ℂ) →ₗ⋆[ℂ] WeylIndex n O.columnCount → ℂ)
    (hC : ∀ (g : GInf E (1 : n → ℤˣ)) (y : GInf E (1 : l → ℤˣ)) (ζ : WeylIndex l κ → ℂ),
      (∀ τ : InfinitePlace E, (g τ : GL n ℂ) = reindexGL ε (blockGL (1, y τ))) →
        conjWeylRep O.columnCount O.detExp g (C ζ) = C (conjWeylRep κ 0 y ζ))
    (b : AutChar E) {𝔪 : Modulus E} (h𝔪 : 𝔪.places ⊆ O.places) {Ψ : Matrix l r 𝔪.ResidueRing → ℂ}
    (g : G E O.signs) (h₁ : Gf E N) {x : Gf E n} (hx : x ∈ supportedOn n O.places)
    {K : Subgroup (Gf E l)} [hK : IsLevel K]
    (hΨ : ∀ k : stdLevel E l, (k : Gf E l) ∈ K → ∀ T : Matrix l r 𝔪.ResidueRing,
      Ψ ((𝔪.reductionGL k⁻¹).val * T) = Ψ T)
    (hΞ : ∀ k ∈ K, algFormRep O.columnCount O.detExp (x⁻¹ * U.block ε (1, k) * x) Ξ.val = Ξ.val) :
    stdClassSum K (fun h : Gf E l ↦
      gramForm (C (kernelVector O b 𝔪 Ψ κ g h)) (Ξ (U.block ε (h₁, h) * x))) = 0 := by
  -- The datum of the coordinate `j` is that of the basis polynomial `j`.
  let datum (j : WeylIndex l κ) : 𝒮 (O.W.hom (stdSpace E l)) := modDatum O.W (stdSpace E l) 𝔪 Ψ
    (polyVector _ (fockLetters O.signs O.numbering (-1) (nablaBasis ℂ _ κ j)))
  have h_vacuum (j : WeylIndex l κ) : projOn _ O.places.conjClosureᶜ (datum j) = datum j := by
    have h_disj : Disjoint 𝔪.places.conjClosure O.places.conjClosureᶜ :=
      Set.disjoint_compl_right_iff_subset.2 fun v hv ↦ hv.imp (h𝔪 ·) (h𝔪 ·)
    simp only [datum, modDatum, projOn_integrated, projOn_schrodingerOp_vacElem _ h_disj]
  -- A real point acts on the polynomial of the datum as on the Weyl module.
  have h_coord (j : WeylIndex l κ) (u : GInf E (1 : l → ℤˣ)) (h : Gf E l) :
      conjWeylRep κ 0 u⁻¹ (kernelVector O b 𝔪 Ψ κ g h) j =
        conj (pairTheta O.W (stdSpace E l) O.charW b (datum j) (g, u, h)) := by
    have h_def (i : WeylIndex l κ) : kernelVector O b 𝔪 Ψ κ g h i =
        conj (pairTheta O.W (stdSpace E l) O.charW b (datum i) (g, 1, h)) := rfl
    change (conjWeylMatrix κ 0 u⁻¹ *ᵥ kernelVector O b 𝔪 Ψ κ g h) j = _
    simp only [pairTheta, datum, modDatum, (by simp : (g, u, h) = (g, 1, h) * (1, u, 1)),
      ← rep_apply_apply, pairWeil_integrated_right, realPairWeil_fockLetters]
    simp [h_def, pairTheta, datum, modDatum, weylRep, schur_map, -map_inv, mulVec,
      dotProduct]
  -- It remains to show that `K` fixes the pairing: it fixes the kernel and the value of `Ξ`.
  refine (stdClassSum_gramForm_eq_zero hO_fits h_twist h_reflect hθ h_hecke h_rank ε C hC _
    (fun j ↦ ⟨1, g, b, datum j, h_vacuum j, by simp [h_coord]⟩) h₁ hx).2 K fun k hk h ↦ ?_
  lift k to stdLevel E l using hK.le hk
  have h_kernel : kernelVector O b 𝔪 Ψ κ g (h * k) = kernelVector O b 𝔪 Ψ κ g h := by
    have hΨk (T : Matrix l r 𝔪.ResidueRing) : Ψ ((𝔪.reductionGL k).val⁻¹ * T) = Ψ T := by
      simpa [-map_mul] using hΨ k hk T
    simp +unfoldPartialApp [kernelVector, modKernel_mul_stdLevel_right, hΨk]
  have h_form : Ξ (U.block ε (h₁, h * k) * x) = Ξ (U.block ε (h₁, h) * x) := by
    simpa [← mul_assoc, ← (U.block ε).map_mul, -map_mul] using
      congrArg (fun φ : AlgForm n O.columnCount O.detExp ↦ φ.val (U.block ε (h₁, h) * x)) (hΞ k hk)
  simp only [h_kernel, h_form]

/-- In rank one the idempotent `labelIdem` that the polynomial `X - 1` labels in the group algebra
of `GL_1(k)` is the mean over the group: each coefficient is the inverse of the group order. -/
lemma coeff_labelIdem_X_sub_one {k : Type} [Field k] [Finite k] (g : GL Unit k) :
    (labelIdem Unit (Polynomial.X - 1 : Polynomial k)).coeff g = (Nat.card (GL Unit k) : ℂ)⁻¹ := by
  -- The root `1` names the trivial character.
  have h_label : IsLabel (card Unit) (Polynomial.X - 1 : Polynomial k) :=
    ⟨Polynomial.monic_X_sub_C 1, (Polynomial.irreducible_X_sub_C 1).squarefree,
      Polynomial.natDegree_X_sub_C 1, by simp⟩
  have h_char : labelChar (faithfulChar k) (Polynomial.X - 1 : Polynomial k) =
      (detChar 1).rankPart 1 := by
    simpa using labelChar_X_sub_C (faithfulChar k) (1 : MulChar k ℂ)
  have h_value (s : GL Unit k) :
      (labelChar (faithfulChar k) (Polynomial.X - 1 : Polynomial k)).evalGL s = 1 := by
    simpa [h_char, Hall.evalGL, Hall.rankPart, detChar, -Matrix.det_unique,
      Matrix.det_eq_sign_charpoly_coeff] using MulChar.one_apply (R' := ℂ) s.det_ne_zero.isUnit
  simp only [labelIdem, ite_eq_left h_label, h_value]
  simp [groupAlgElem]

/-- Let `k` be a finite field, `χ ≠ 1` a character of `kˣ` and `l ≠ 0` a row of length one. The
hyperplane sum `∑ χ(det s)⁻¹ s` over the invertible `s = 1 + u l`, an element of the group algebra
of `GL_1(k)`, annihilates the idempotent of the label `X - 1`, the mean over the group. -/
lemma hyperplaneSum_mul_labelIdem_X_sub_one {k : Type} [Field k] [Finite k] {χ : MulChar k ℂ}
    (hχ : χ ≠ 1) {l : Unit → k} (hl : l ≠ 0) :
    hyperplaneSum χ l * labelIdem Unit (Polynomial.X - 1 : Polynomial k) = 0 := by
  classical
  -- The group fixes its mean, so a character sum remains.
  have : Fintype (GL Unit k) := .ofFinite _
  have h_sum : ∑ s : GL Unit k, (hyperplaneSum χ l).coeff s = 0 :=
    calc _ = ∑ s : GL Unit k with s ∈ hyperplaneGroup l, χ⁻¹ (s : Matrix Unit Unit k).det := by
          simp [coeff_hyperplaneSum_eq_ite, Finset.sum_filter]
      _ = 0 := (Finset.sum_subtype _ (by simp) _).trans (sum_inv_det_hyperplaneGroup_eq_zero hχ hl)
  ext x
  simp [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype, coeff_labelIdem_X_sub_one,
    ← Finset.sum_mul, h_sum]

open scoped Classical in
omit [WeilData E] in
/-- Let `O` be a descent pair `(W, I_n)` with `W` a line (index type `Unit`), and let the residue
characters `χ_w = O.tamePart w` be nontrivial at the chosen places `w`. The product of the groups
`GL_1(k_w)` acts on the forms on `U(I_n)` by `O.formAction`. Let `Ξ` lie in the image of the mean
over this product, which is the idempotent `tupleIdem` of the labels `X - 1`. Then `Ξ` is killed by
every tensor product (`piTensorElem`) of hyperplane sums `∑ χ_w(det s)⁻¹ s`, over the invertible
`s = 1 + u (v w)`, in which one row `v i` is not `0`. -/
lemma hyperplaneSum_apply_eq_zero_of_rank_one {O : DescentPair E Unit n}
    (h_chosen : ∀ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) ≠ 1) {Ξ : O.FormV}
    (hΞ : Ξ ∈ (O.groupAlgAction (tupleIdem Unit fun _ : O.ChosenIndex ↦ Polynomial.X - 1)).range)
    (i : O.ChosenIndex) (v : ∀ i : O.ChosenIndex, Unit → ResField (O.chosenPlace i))
    (hv : v i ≠ 0) :
    O.formAction.asAlgebraHom
      (piTensorElem fun i : O.ChosenIndex ↦ hyperplaneSum (O.tamePart (O.chosenPlace i)) (v i)) Ξ =
      0 := by
  obtain ⟨y, rfl⟩ := hΞ
  have h_zero : (piTensorElem fun i ↦ hyperplaneSum (O.tamePart (O.chosenPlace i)) (v i)) *
      tupleIdem Unit (fun _ ↦ Polynomial.X - 1) = 0 :=
    piTensorElem_mul_eq_zero i (hyperplaneSum_mul_labelIdem_X_sub_one (h_chosen i) hv)
  rw [← Module.End.mul_apply, ← map_mul, h_zero, map_zero, LinearMap.zero_apply]

open scoped Classical in
/-- Periods of false lifts from a line vanish. Let the archimedean parameter `l₀` on `W` correspond
to that on `I_n` (`O.FitsParams`), and let the residue characters `O.tamePart` be nontrivial at all
places of the level. Let the form `Ξ` on `U(I_n)` be a false lift (`O.falseLiftsAt`): it lies in the
image of the mean over the product of the groups `GL_1(k_v)` at the chosen places `v`, and it is
killed by the theta descent `O.normalizedDescent` to `W` and by the Hecke polynomial at the number
`O.liftHeckeRoot w` for a split place `w` off the level. Let `ε` split `I_n = I_N ⊕ I_l` with
`2 #N + 5 < #n`, and let `x` be supported on `O.places`. Let each coordinate of `ϑ`, moved by the
real points of `U(I_l)`, be a multiple of a conjugate theta kernel (`pairTheta`) of the pair
`O.W, I_l` whose datum is the vacuum off `O.places` and their conjugates. Let `C` be
conjugate-linear and equivariant for the real points of `U(I_l)`, which act by the representation
`conjWeylRep` of the given weight. Then the invariant inner product `gramForm` of `C (ϑ h)` with
`Ξ ((h₁, h) x)` is left invariant under the rational points, and its class sum is zero at every
level `K` that fixes it. -/
theorem stdClassSum_gramForm_eq_zero_of_rank_one {O : DescentPair E Unit n}
    {l₀ : InfinitePlace E → Unit → ℤ} (hO_fits : O.FitsParams l₀)
    (h_chosen : ∀ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) ≠ 1)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure} {Ξ : O.FormV}
    (hΞ : Ξ ∈ O.falseLiftsAt hw hw_off (tupleIdem Unit fun _ : O.ChosenIndex ↦ Polynomial.X - 1)
      O.normalizedDescent.ker)
    (ε : N ⊕ l ≃ n) (h_rank : 2 * card N + 5 < card n) {κ : InfinitePlace E → ℕ → ℕ}
    (C : (WeylIndex l κ → ℂ) →ₗ⋆[ℂ] WeylIndex n O.columnCount → ℂ)
    (hC : ∀ (g : GInf E (1 : n → ℤˣ)) (y : GInf E (1 : l → ℤˣ)) (ζ : WeylIndex l κ → ℂ),
      (∀ τ : InfinitePlace E, (g τ : GL n ℂ) = reindexGL ε (blockGL (1, y τ))) →
        conjWeylRep O.columnCount O.detExp g (C ζ) = C (conjWeylRep κ 0 y ζ))
    (ϑ : Gf E l → WeylIndex l κ → ℂ)
    (h_kernels : ∀ j : WeylIndex l κ, ∃ (c : ℂ) (g : G E O.signs) (b : AutChar E)
      (φ : 𝒮 (O.W.hom (stdSpace E l))),
      projOn (O.W.hom (stdSpace E l)) O.places.conjClosureᶜ φ = φ ∧
        ∀ (u : GInf E (1 : l → ℤˣ)) (h : Gf E l), conjWeylRep κ 0 u⁻¹ (ϑ h) j =
          c * conj (pairTheta O.W (stdSpace E l) O.charW b φ (g, u, h)))
    (h₁ : Gf E N) {x : Gf E n} (hx : x ∈ supportedOn n O.places) :
    let f (h : Gf E l) : ℂ := gramForm (C (ϑ h)) (Ξ (U.block ε (h₁, h) * x))
    (∀ δ ∈ (stdSpace E l).Γ, ∀ h : Gf E l, f (δ.2 * h) = f h) ∧
      ∀ (K : Subgroup (Gf E l)) [IsLevel K], K ≤ rightStabilizer f → stdClassSum K f = 0 := by
  obtain ⟨⟨hΞ_range, hΞ_hecke⟩, hΞ_descent⟩ := hΞ
  exact stdClassSum_gramForm_eq_zero hO_fits h_twist
    (hyperplaneSum_apply_eq_zero_of_rank_one h_chosen hΞ_range) hΞ_descent hΞ_hecke
    (by grind [card_unit]) ε C hC ϑ h_kernels h₁ hx

set_option backward.isDefEq.respectTransparency false in -- for rewriting products in `Gf`
omit [WeilData E] [Nonempty r] in
/-- Conjugates of the second block fix forms. Let `ε` split `I_n = I_N ⊕ I_l`, with `U.block ε` the
block diagonal embedding; `reduceAt` is reduction to the residue field and `inclMatrix e` the matrix
of the columns `e` of `1`. Let `A` in the maximal level `stdLevel E n` have columns `O.incl` equal
to `Y` at the chosen places, and rows `e'`, which lie in the block `N` through `rowInBlock`, equal
to the rows `O.incl` of `1` at the twist places. If `x` is supported at the chosen places and
`x⁻¹ (1, k) x` lies in `stdLevel E n` and fixes `Y`, then right translation (`algFormRep`) by the
conjugate of `(1, k)` by `x * A` fixes every form `Ξ`. -/
lemma algFormRep_conj_block_apply_eq_self (Ξ : O.FormV) (ε : N ⊕ l ≃ n) {x : Gf E n}
    (hx : x ∈ supportedOn n (.range O.chosenPlace)) {e' : r ↪ n} {rowInBlock : r → N}
    (he' : ⇑e' = ε ∘ inl ∘ rowInBlock) {A : stdLevel E n}
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (inl i)))}
    (hA_col : ∀ i : O.ChosenIndex, (stdLevel.reduceAt (O.placeAt (inl i)) A).val *
      inclMatrix (ResField (O.placeAt (inl i))) O.incl = Y i)
    (hA_row : ∀ i : O.TwistIndex, (stdLevel.reduceAt (O.placeAt (inr i)) A).valᵀ *
      inclMatrix (ResField (O.placeAt (inr i))) e' =
        inclMatrix (ResField (O.placeAt (inr i))) O.incl)
    (k : stdLevel E l) (h_mem : x⁻¹ * U.block ε (1, k) * x ∈ stdLevel E n)
    (h_fixY : ∀ i : O.ChosenIndex,
      (stdLevel.reduceAt (O.placeAt (inl i)) ⟨_, h_mem⟩).val * Y i = Y i) :
    algFormRep O.columnCount O.detExp ((x * A.val)⁻¹ * U.block ε (1, k) * (x * A.val)) Ξ.val =
      Ξ.val := by
  let c : stdLevel E n := A⁻¹ * ⟨_, h_mem⟩ * A
  -- At the chosen places the columns `O.incl` of `c` are those of `1`, as `x⁻¹ (1, k) x` fixes `Y`.
  have h_col (i : O.ChosenIndex) :
      (stdLevel.reduceAt (O.placeAt (inl i)) c).1 * inclMatrix _ O.incl = inclMatrix _ O.incl := by
    simp [c, hA_col, h_fixY, inv_mul_eq_iff_eq_mul_of_invertible, -elim_inl, Matrix.mul_assoc]
  -- At the twist places the point `x` is trivial, so `x⁻¹ (1, k) x` reduces to the block matrix
  -- `(1, k)`; it fixes the rows `e'`. So the rows `O.incl` of `c` are those of `1`.
  have h_row (i : O.TwistIndex) :
      (stdLevel.reduceAt (O.placeAt (inr i)) c).1ᵀ * inclMatrix _ O.incl = inclMatrix _ O.incl := by
    obtain ⟨h_blk, h_red⟩ : ∃ h : U.block ε (1, k.1) ∈ stdLevel E n,
      stdLevel.reduceAt (O.twistPlace i) ⟨_, h⟩ =
        reindexGL ε (blockGL (1, stdLevel.reduceAt (O.twistPlace i) k)) := by
      simpa using! map_block_eq_blockGL (reduceAt (O.twistPlace i)) ε 1 k
    have h_eq : stdLevel.reduceAt (O.twistPlace i) ⟨_, h_mem⟩ = stdLevel.reduceAt (O.twistPlace i)
      ⟨_, h_blk⟩ :=
      (MonoidHom.eq_iff _).2
        (stdLevel.reduceAt_eq_one_of_atPlace (by simp [atPlace_twistPlace_eq_one hx]))
    have h_fix_rows : (stdLevel.reduceAt (O.twistPlace i) ⟨_, h_mem⟩).1ᵀ * inclMatrix _ e' =
        inclMatrix _ e' := by
      rw [h_eq.trans h_red, mul_inclMatrix]
      simp [← ext_iff, reindex_equiv ε, inclMatrix, he', eq_comm (α := N), Matrix.one_apply]
    -- Cancel `A` on both sides; `O.placeAt (inr i)` is `O.twistPlace i` by definition.
    simpa [c, ← hA_row, transpose_nonsing_inv, Matrix.mul_right_inj_of_invertible, -elim_inr,
      Matrix.mul_assoc] using! h_fix_rows
  -- By `smul_chosenGLRep_eq_apply_of_triangular`, `c` then acts on `Ξ` as the block `1`.
  simpa [c, mul_assoc, ← Pi.one_def] using (O.smul_chosenGLRep_eq_apply_of_triangular Ξ c 1
    (fun i ↦ by simpa using h_col i) (fun i ↦ by simpa using h_row i)).symm

open scoped Classical in
/-- Periods against point forms vanish. Let `O` be a descent pair `(W, I_n)`; its level `O.places`
consists of the chosen places and the twist places. Let the archimedean parameter `l₀` on `W`
correspond to that on `I_n` (`O.FitsParams`), and let the residue characters `O.tamePart` be
nontrivial at the twist places. Let the form `Ξ` on `U(I_n)` be killed by three things: the
hyperplane sums (character sums over the matrices `1 + u λ`) at the chosen places, the theta descent
`O.normalizedDescent` to `W`, and the Hecke polynomial `O.heckePolyOnForms` at the number
`O.liftHeckeRoot w` for a split place `w` off the level. Let `ε` split `I_n = I_N ⊕ I_l` with
`2 #r + 2 #N + 3 < #n`. Let `C`, from vectors of weight `κ` to vectors of weight `O.columnCount`, be
conjugate-linear and equivariant (`conjWeylRep`) for the real points of the second block. Let `x` be
supported at the chosen places. Let the level `K` fix the datum `Ψ` modulo the ideal `𝔪`, and after
conjugation by `x` fix the matrices `Y i`, each with independent columns. The places of `𝔪` lie in
`O.places` and the rows `e'` in the block `I_N`. Let `f h` be the inner product of `Ξ` with the
point form at `(h₁, h) x`. This form is supported on the class of `(h₁, h) x A` with value
`C (kernelVector O b 𝔪 Ψ κ g h)` there. Here `A = pointLift hY e'` is an integral point with columns
`Y` at the chosen places. The vector `kernelVector O b 𝔪 Ψ κ g h` lists the values at `(g, h)` of
the conjugate theta kernels of the pair `W, I_l` with datum `Ψ`, twisted by `b`, one for each basis
polynomial of weight `κ`. Then the class sum of `f` over `K` (the sum over the double cosets
weighted by `1 / #Aut`) is zero. -/
lemma stdClassSum_period_eq_zero (hO_fits : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    (h_reflect : O.HyperplaneSumsAnnihilate Ξ) (hθ : O.normalizedDescent Ξ = 0)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n) (ε : N ⊕ l ≃ n) {κ : InfinitePlace E → ℕ → ℕ}
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (inl i)))} {e' : r ↪ n}
    (hY : ∀ i : O.ChosenIndex, Function.Injective (Y i).mulVec)
    (C : (WeylIndex l κ → ℂ) →ₗ⋆[ℂ] WeylIndex n O.columnCount → ℂ)
    (hC : ∀ (g : GInf E (1 : n → ℤˣ)) (y : GInf E (1 : l → ℤˣ)) (ζ : WeylIndex l κ → ℂ),
      (∀ τ : InfinitePlace E, (g τ : GL n ℂ) = reindexGL ε (blockGL (1, y τ))) →
        conjWeylRep O.columnCount O.detExp g (C ζ) = C (conjWeylRep κ 0 y ζ))
    {b : AutChar E} {𝔪 : Modulus E} (h𝔪 : 𝔪.places ⊆ O.places) {Ψ : Matrix l r 𝔪.ResidueRing → ℂ}
    {g : G E O.signs} {h₁ : Gf E N} {x : Gf E n} (hx : x ∈ supportedOn n (.range O.chosenPlace))
    {K : Subgroup (Gf E l)} [hK : IsLevel K] {f : Gf E l → ℂ}
    (hf : ∀ h : Gf E l, f h = inner ℂ
      (pointForm (Y := Y) (U.block ε (h₁, h) * x) hY e' (C (kernelVector O b 𝔪 Ψ κ g h))) Ξ)
    {rowInBlock : r → N} (he' : ⇑e' = ε ∘ inl ∘ rowInBlock)
    (hK_fix : ∀ k : stdLevel E l, (k : Gf E l) ∈ K →
      (∀ T : Matrix l r 𝔪.ResidueRing, Ψ ((𝔪.reductionGL k⁻¹).val * T) = Ψ T) ∧
      ∃ h_mem : x⁻¹ * U.block ε (1, k) * x ∈ stdLevel E n, ∀ i : O.ChosenIndex,
        (stdLevel.reduceAt (O.placeAt (inl i)) ⟨_, h_mem⟩).val * Y i = Y i) :
    stdClassSum K f = 0 := by
  -- The point form evaluates `Ξ` at `(h₁, h) x * A` for the integral element
  -- `A = pointLift hY e'`: its columns are `Y` at the chosen places, its rows `e'` the rows
  -- `O.incl` of `1` at the twist places.
  let A : stdLevel E n := pointLift hY e'
  obtain ⟨hA_on, hA_col, hA_row⟩ := isPointLift_pointLift hY e'
  have h_value (h : Gf E l) : f h =
      gramForm (C (kernelVector O b 𝔪 Ψ κ g h)) (Ξ (U.block ε (h₁, h) * (x * A.val))) := by
    rw [hf, inner_pointForm, mul_assoc]
  have h_supp : x * A.val ∈ supportedOn n O.places :=
    mul_mem (supportedOn_mono (by simp) hx) hA_on
  have hΨ (k : stdLevel E l) (hk : (k : Gf E l) ∈ K) (T : Matrix l r 𝔪.ResidueRing) :
      Ψ ((𝔪.reductionGL k⁻¹).val * T) = Ψ T :=
    (hK_fix k hk).1 T
  -- The conjugate of the level by `x * A` fixes `Ξ`.
  have hΞ (k : Gf E l) (hk : k ∈ K) :
      algFormRep O.columnCount O.detExp ((x * A.val)⁻¹ * U.block ε (1, k) * (x * A.val)) Ξ.val =
        Ξ.val := by
    lift k to stdLevel E l using hK.le hk
    obtain ⟨-, h_mem, h_fixY⟩ := hK_fix k hk
    exact algFormRep_conj_block_apply_eq_self Ξ ε hx he' hA_col hA_row k h_mem h_fixY
  rw [funext h_value]
  exact stdClassSum_gramForm_kernelVector_eq_zero hO_fits h_twist h_reflect hθ h_hecke h_rank
    ε C hC b h𝔪 g h₁ h_supp hΨ hΞ

omit [WeilData E] [Nonempty r] in
/-- Forms are fixed by the second block near the point of a divided lattice. A `DividedSplitting`
`V` is a splitting `V.ε` of `I_n = I_N ⊕ I_l` with the indices of `W` and those of a further index
type `ι` embedded in `N`; the embedding `z` is a parameter without conditions. A divided lattice `L`
is a lattice `γ 𝒪ⁿ`, with `γ = L.point` supported at the chosen places of `O`, that lies between
`ϖ 𝒪ⁿ` and `𝒪ⁿ` there, for the idele `ϖ = O.genIdele`. Every form `Ξ` in `O.FormV` on `U(I_n)` is
fixed by right translation (`algFormRep`) by `γ⁻¹ (1, k) γ`, with `(1, k) = U.block V.ε (1, k)`, if
the integral point `k` of the second block `I_l` is `1` modulo the square of the product of the
chosen places (`O.chosenModulusSq`). -/
lemma DividedSplitting.algFormRep_conj_block_eq_self {z : r ↪ l} (V : DividedSplitting N l ι O z)
    {Ξ : O.FormV} (L : DividedLattice O) (k : stdLevel E l)
    (hk : O.chosenModulusSq.reductionGL k = 1) :
    algFormRep O.columnCount O.detExp (L.point⁻¹ * U.block V.ε (1, k) * L.point) Ξ.val = Ξ.val := by
  -- The block `(1, k)` is integral, and it is `1` modulo the square of the chosen places.
  obtain ⟨h_mem, h_block⟩ := map_block_eq_blockGL O.chosenModulusSq.reduction V.ε 1 k
  have h_one : O.chosenModulusSq.reductionGL ⟨_, h_mem⟩ = 1 := by
    rw [Modulus.reductionGL] at hk ⊢
    rw [h_block, hk, map_one, mk_one_one, map_one, map_one]
  -- The conjugate is integral and `1` modulo the chosen places; at the twist places it fixes the
  -- first block.
  obtain ⟨h_mem', h_conj⟩ := L.reduceAt_conj_eq_one _ h_one
  have h_incl : ⇑O.incl = V.ε ∘ inl ∘ V.fixedEmb := (funext V.equiv_inl_fixedEmb).symm
  have h_fixY (i : O.ChosenIndex) : (stdLevel.reduceAt (O.placeAt (inl i)) ⟨_, h_mem'⟩).1 *
      inclMatrix _ O.incl = inclMatrix _ O.incl := by
    have h_red : stdLevel.reduceAt (O.placeAt (inl i)) ⟨_, h_mem'⟩ = 1 := h_conj i
    rw [h_red]
    exact Matrix.one_mul _
  -- So `algFormRep_conj_block_apply_eq_self` applies with `A = 1`.
  have h_col (i : O.ChosenIndex) : (stdLevel.reduceAt (O.placeAt (inl i)) (1 : stdLevel E n)).1 *
      inclMatrix (ResField (O.placeAt (inl i))) O.incl = inclMatrix _ O.incl := by
    rw [map_one, Units.val_one, Matrix.one_mul]
  have h_row (i : O.TwistIndex) : (stdLevel.reduceAt (O.placeAt (inr i)) (1 : stdLevel E n)).1ᵀ *
      inclMatrix (ResField (O.placeAt (inr i))) O.incl = inclMatrix _ O.incl := by
    rw [map_one, Units.val_one, transpose_one, Matrix.one_mul]
  simpa using algFormRep_conj_block_apply_eq_self Ξ V.ε L.mem_supportedOn h_incl h_col h_row k
    h_mem'
    h_fixY

open scoped Classical in
/-- Slices of false lifts are orthogonal to theta kernels. Let `O` be a descent pair `(W, I_n)`, and
let `V` split `I_n = I_N ⊕ I_l` with the indices of `W` and those of a further index type `ι`
embedded in `N`. Let `L` be a divided lattice `γ 𝒪ⁿ`, with `γ = L.point` supported at the chosen
places. Let the archimedean parameter `l₀` on `W` correspond to that on `I_n` (`O.FitsParams`), and
let the residue characters `O.tamePart` be nontrivial at the twist places. Let the form `Ξ` on
`U(I_n)` be killed by the hyperplane sums at the chosen places, by the theta descent to `W` and by
the Hecke polynomial at the number `O.liftHeckeRoot w`, for a split place `w` off the level, and let
`2 #r + 2 #N + 3 < #n`. Let `ϖ` generate the square of the product of the chosen places. The product
form `V.productForm L (x, h) y η` is supported on the class of `(x, h) γ`, with value the Cartan
product of `y`, of weight `O.colsPlus`, and `η`, of weight `O.colsMinus`. Take for `η` the conjugate
of `kernelVector … g h`, the vector of the conjugate theta kernels at `(g, h)` of the pair `W, I_l`
with any datum `Ψ` modulo `ϖ`. Then the class sum over `h`, at the principal level `ϖ` of `U(I_l)`,
of the inner product of this form with `Ξ` is zero. -/
lemma DividedSplitting.stdClassSum_inner_productForm_eq_zero {z : r ↪ l}
    (V : DividedSplitting N l ι O z) (hO_fits : O.FitsParams l₀)
    (h_twist : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1) {Ξ : O.FormV}
    (h_reflect : O.HyperplaneSumsAnnihilate Ξ) (hθ : O.normalizedDescent Ξ = 0)
    {w : FinPlace E} {hw : star w ≠ w} {hw_off : w ∉ O.places.conjClosure}
    (h_hecke : O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w) Ξ = 0)
    (h_rank : 2 * card r + 2 * card N + 3 < card n) {ϖ : RingOfIntegers E} [Fact (ϖ ≠ 0)]
    (hϖ : O.chosenModulusSq.ideal = Ideal.span {ϖ}) (L : DividedLattice O)
    (x : Gf E N) (y : WeylIndex N O.colsPlus → ℂ) (b : AutChar E)
    (Ψ : Matrix l r O.chosenModulusSq.ResidueRing → ℂ) (g : G E O.signs) :
    stdClassSum (principalLevel l ϖ) (fun h : Gf E l ↦ inner ℂ (V.productForm L (x, h) y
      (star (kernelVector O b O.chosenModulusSq Ψ O.colsMinus g h))) Ξ) = 0 := by
  -- Apply the vanishing of periods to the conjugate-linear map `ζ ↦ y · conj ζ` and the point `γ`.
  let C : (WeylIndex l O.colsMinus → ℂ) →ₗ⋆[ℂ] WeylIndex n O.columnCount → ℂ :=
    cartanProduct V.ε 1 y ∘ₛₗ (starLinearEquiv ℂ).1
  -- `C` is equivariant for the real group of the second block.
  have hC (g : GInf E (1 : n → ℤˣ)) (u : GInf E (1 : l → ℤˣ)) (ζ : WeylIndex l O.colsMinus → ℂ)
      (hg : ∀ τ : InfinitePlace E, (g τ : GL n ℂ) = reindexGL V.ε (blockGL (1, u τ))) :
      conjWeylRep O.columnCount O.detExp g (C ζ) = C (conjWeylRep O.colsMinus 0 u ζ) := by
    have h_inv (τ : InfinitePlace E) : (g τ).1.1⁻¹ = (g τ).1.1ᴴ := by
      simpa using U.form_mul_inv_eq (g τ)
    -- In the first block the columns of `conj g` are those of `1`; in the second those of its
    -- inverse transpose, which is `g`, are given by `u`.
    have h_first (τ : InfinitePlace E) : ((g τ).1.1.map conj).submatrix id (V.ε ∘ inl) =
        (1 : Matrix n n ℂ).submatrix id (V.ε ∘ inl) := by
      simp [hg, ← ext_iff, reindex_equiv V.ε, Matrix.one_apply]
    have h_second (τ : InfinitePlace E) : ((g τ).1.1ᴴ.map conj)ᵀ.submatrix id (V.ε ∘ inr) =
        (1 : Matrix n n ℂ).submatrix id (V.ε ∘ inr) * (u τ).1.1.map (conj ∘ conj) := by
      simp [hg, ← ext_iff, Matrix.mul_apply, reindex_equiv V.ε, Matrix.one_apply]
    -- `conjWeylRep` acts through the conjugate matrix `gc`, which `weylRep_mulVec_cartanProduct`
    -- moves into `cartanProduct`; there it acts on the two factors by the Schur maps of those
    -- columns.
    let gc (τ : InfinitePlace E) : GL n ℂ := GeneralLinearGroup.map conj (g τ).1
    suffices h_factors : cartanProduct V.ε gc y (star ζ) =
        cartanProduct V.ε 1 y (star (conjWeylRep O.colsMinus 0 u ζ)) by
      simpa [gc, C, conjWeylRep, weylRep_mulVec_cartanProduct, V.hasColumnsBelow,
        HasColumnsBelow] using! h_factors
    simp [gc, conjWeylRep, cartanProduct, weylRep, star_mulVec, ← mulVec_transpose,
      conjTranspose_transpose, V.hasColumnsBelow.2.schur_mul_schur, ← map_inv, h_inv, h_first,
      h_second]
  have C_apply (ζ : WeylIndex l O.colsMinus → ℂ) : C ζ = cartanProduct V.ε 1 y (star ζ) := rfl
  simp_rw [DividedSplitting.productForm, LinearMap.comp_apply, inner_classForm, ← C_apply]
  refine stdClassSum_gramForm_kernelVector_eq_zero hO_fits h_twist h_reflect hθ h_hecke h_rank V.ε
    C hC b (by simp [places_levelModulus_false]) g x (supportedOn_mono (by simp) L.mem_supportedOn)
    (fun k hk ↦ by simp [(Modulus.mem_principalLevel_iff hϖ k).1 hk]) fun k hk ↦ ?_
  lift k to stdLevel E l using principalLevel_le_stdLevel hk
  exact V.algFormRep_conj_block_eq_self L k ((Modulus.mem_principalLevel_iff hϖ k).1 hk)

end New.Rows

end MemberOrthogonality

end GrhPort1

-- New.OneLift.ComparisonOperator.GluingMaps
section GrhPort2

/-!
# The first factors and the gluing maps

The first factors `φ″_{ϑ,i}` on `V″` are integral away from `Q` and small for `ϑ = 1`, and their
theta series satisfy `c′_ϑ Ξ_{ϑ,i} = c″ 𝖥_i` with functions `𝖥_i` that do not depend on the twist.
Gluing them to forms on `V°` gives the map `glue_ϑ` to forms on `V_j`. Its adjoint, the period,
satisfies `c′_ϑ glue_ϑ* Θ_{j,ϑ} = Θ°`, where `Θ°` does not depend on the twist and is injective,
because products span. The map `glue_ϑ` keeps integrality away from `Q`, is short for `ϑ = 1`, and
takes the image of `Θ°` to forms orthogonal to the false lifts. The comparison operator, an integer
multiple of `glue_ϑ glue_ϑ*`, is built from it in `New.OneLift.LiftVolumeHeight`.

In the code `φ″` is `firstFactor`, `Ξ` is `firstFactorPairing`, `𝖥` is `choiceFn`, `glue_ϑ` is
`glue j ϑ` and `Θ°` is `periodLift`. The integer `M` is `D.M`, its factor `ϖ` is `D.piM`, and `Q` is
the set of places of the twist `ϑ`.

Notions from other files:
* `descentPair ϑ j`: the spaces `W_j` and `V_j` with the characters and levels for the twist `ϑ`;
  `untwistedDescentPair j` is its untwisted form. The diagram of the values of the forms on `V″` is
  `μ⁺` (`colsPlus`), that on `V°` is `μ⁻` (`colsMinus`).
* `ChoiceIndex j`: the choices `i`, each a matrix `Λ` with a class `h♭` and constant rows.
* `FirstFactorIndex j` indexes the basis of `V″`, `D.SecondFactorIndex` that of `V°`, and
  `D.SecondFactorClasses` is the set of classes of `U(V°)` at the level `J (ϖ²)`.
* `goodLift ϑ j`: the theta lift `Θ_{j,ϑ}` from good forms on `W_j` to forms on `V_j`.
* `normalizedDescent`: the descent, which sends a form on `V_j` to a function on `U(W_j)` by pairing
  it with the theta kernel over the classes of `U(V_j)`.
* `weylGauge`, `weylNormSq`: the gauge at a place over `l` and the squared norm of a vector in a
  representation given by a diagram.

## Relation to the literature

Integral forms pairing with a lift to an explicit L-value (pullback, seesaw) are known in the
literature in low rank.

Related work: Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; Y.-S. Lee,
Hida family of theta lift from U(1) to definite U(2), 2024; Prasanna, Integrality of a ratio of
Petersson norms and level-lowering congruences, 2006.
-/

noncomputable section

namespace New.Rows

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype LevelPlaces DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

/-! ### Tuples of forms on `V°`, the splitting and the lattices -/

/-- The hook number `hk` of the diagram `μ⁻`, which gives the weight of the forms on `V°`. -/
abbrev hookNumberMinus : ℤ :=
  hookNumber (untwistedDescentPair j).colsMinus (rankAt fun _ ↦ D.SecondFactorIndex)

/-- The values of the forms on `V°`, with the invariant metric. -/
@[implicit_reducible] def SecondFactorFormValues : Type :=
  WeylIndex D.SecondFactorIndex (untwistedDescentPair j).colsMinus → ℂ

instance : NormedAddCommGroup (SecondFactorFormValues j) :=
  Matrix.toNormedAddCommGroup _ weylGramOver_posDef

instance : InnerProductSpace ℂ (SecondFactorFormValues j) := .ofCore (F := _ → ℂ) _

instance : Module.Finite ℂ (SecondFactorFormValues j) := .pi

/-- `𝒜^⊕`: one copy of the forms on `V°` for each choice. The level `J (ϖ²)` is sufficiently small
(all stabilisers of classes are trivial), so a form is the table of its values at representatives
of the classes, and an inner product is a plain sum over the classes. -/
abbrev _root_.New.Data.FormTuples : Type := PiLp 2 fun _ : ChoiceIndex j × D.SecondFactorClasses ↦
  SecondFactorFormValues j

variable {j} in
/-- A tuple of forms on `V°` is integral at the place `φ` over `l` if all its values are, that is,
have `weylGauge` at most `1`. A matrix acts on the values by its inverse transpose, so the gauge is
that of the conjugate vector at the conjugate place. -/
def IsIntegralFormTuple {l : ℕ} [Fact l.Prime] (φ : PadicPlace l) (ζ : FormTuples j) : Prop :=
  ∀ b : ChoiceIndex j × D.SecondFactorClasses,
    weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) (untwistedDescentPair j).colsMinus 0 b.2.out (star (ζ b)) ≤ 1

variable {j} in
/-- The squared norm `‖ζ‖_σ²` of a tuple of forms on `V°`: a plain sum over the classes. -/
def formTupleNormSq (σ : ℂ ≃+* ℂ) (ζ : FormTuples j) : ℝ :=
  ∑ b : ChoiceIndex j × D.SecondFactorClasses, weylNormSq (σ ∘ ζ b)

/-- The rank `r + 9 m + 1` of `V″` is at most `2 n_m`. -/
lemma card_firstFactorIndex_le_two_mul_n : card (FirstFactorIndex j) ≤ 2 * D.n D.m := by
  rw [card_firstFactorIndex]
  linarith [D.six_mul_r_le_n, D.r_add_one, D.hundred_mul_m_add_nine_lt_k]

variable (D) in
/-- The rank `r + t = 6 r` of `V_j` is at most `2 n_m`. -/
lemma card_rowIndex_sum_fin_le_two_mul_n : card (D.RowIndex ⊕ Fin D.t) ≤ 2 * D.n D.m := by
  rw [D.card_rowIndex_sum_fin]
  linarith [D.six_mul_r_le_n, D.t_eq_five_mul_r]

/-- The basis of `V″` is large enough to hold the divided directions: `D.CarrierIndex` embeds in
`FirstFactorIndex j`. -/
lemma nonempty_carrierIndex_embedding_firstFactorIndex :
    Nonempty (D.CarrierIndex ↪ FirstFactorIndex j) := by
  have r_add_one : D.r + 1 = D.k + D.m := D.r_add_one
  have k_large : 100 * D.m + 9 < D.k := D.hundred_mul_m_add_nine_lt_k
  refine nonempty_of_card_le ?_
  rw [card_firstFactorIndex, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- If `card N ≤ card n` and the diagram `κ` has no column of height at least `card N`, then
`HasColumnsBelow n N κ` holds. -/
lemma hasColumnsBelow_of_eq_zero {Φ n N : Type} [Fintype n] [Fintype N] {κ : Φ → ℕ → ℕ}
    (h_card : card N ≤ card n) (h_zero : ∀ (τ : Φ) (h : ℕ), card N ≤ h → κ τ h = 0) :
    HasColumnsBelow n N κ := by
  refine ⟨fun τ ↦ ⟨h_card, fun h h_mem ↦ h_zero τ h (mem_Ioo.1 h_mem).1.le⟩, funext fun τ ↦ ?_⟩
  simp [schurDetExp, h_zero τ (card N) le_rfl]

/-- The indices of `V″ ⊕ V°` other than those of `W_j` in `V″` are `t` in number. -/
lemma card_padIndex_sum_flatIndex_sum_secondFactorIndex :
    card (PadIndex j ⊕ D.FlatIndex ⊕ D.SecondFactorIndex) = D.t := by
  have k_large : 100 * D.m + 9 < D.k := D.hundred_mul_m_add_nine_lt_k
  have r_add_one : D.r + 1 = D.k + D.m := D.r_add_one
  have t_eq : D.t = 5 * D.r := D.t_eq_five_mul_r
  have j_le : j.val ≤ D.m := j.2.2
  simp only [Fintype.card_sum, Fintype.card_fin, D.card_rowIndex]
  omega

variable (ϑ : D.Twist)

/-- For the `j`-th pair `W_j, V_j` and the summand `V″` of `V_j` with basis `FirstFactorIndex j`:
the rank of `V″` is at most that of `V_j`, and the diagram `μ⁺`, given by its numbers `colsPlus τ h`
of columns of height `h` at the infinite place `τ`, has no column whose height is at least the rank
of `V″` and below the rank of `V_j`. -/
lemma hasColumnsBelow_colsPlus :
    HasColumnsBelow (D.RowIndex ⊕ Fin D.t) (FirstFactorIndex j) (D.descentPair ϑ j).colsPlus := by
  have k_large : 100 * D.m + 9 < D.k := D.hundred_mul_m_add_nine_lt_k
  have r_add_one : D.r + 1 = D.k + D.m := D.r_add_one
  refine hasColumnsBelow_of_eq_zero ?_ fun τ h h_le ↦ ?_
  · have t_eq : D.t = 5 * D.r := D.t_eq_five_mul_r
    rw [card_firstFactorIndex, D.card_rowIndex_sum_fin]
    omega
  · -- the entry `h - 1` of the row parameter lies below `-w_j`
    have h_rank : D.posRank j ≤ h - 1 := by
      have j_le : j.val ≤ D.m := j.2.2
      rw [card_firstFactorIndex] at h_le
      rw [posRank]
      omega
    have h_below : D.targetParameter τ (h - 1) + D.liftWeight j τ ≤ -D.halfGap :=
      D.targetParameter_add_liftWeight_le_neg_halfGap τ h_rank
    simp only [descentPair]
    omega

/-- For `D.descentPair ϑ j`, its diagram `μ⁻` (`colsMinus`) satisfies `HasColumnsBelow`: the rank of
`V°` is at most that of `V_j` (`D.RowIndex ⊕ Fin D.t`), and `μ⁻` has no column whose height is at
least the rank of `V°` and below the rank of `V_j`. -/
lemma hasColumnsBelow_colsMinus :
    HasColumnsBelow (D.RowIndex ⊕ Fin D.t) D.SecondFactorIndex (D.descentPair ϑ j).colsMinus := by
  refine hasColumnsBelow_of_eq_zero ?_ fun τ h h_le ↦ ?_
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · -- as `r ≤ h`, both entries of the row parameter in the formula are the entry `0`
    have h_index : D.r - h - 1 = D.r - h := by
      rw [Fintype.card_sum, D.card_rowIndex] at h_le
      omega
    simp only [descentPair, h_index]
    omega

/-- The splitting `V_j = V″ ⊕ V°` of the basis, for the pair `descentPair ϑ j`. The indices of `W_j`
come first in `V″`. The divided directions are given by an arbitrary embedding of `D.CarrierIndex`
in `FirstFactorIndex j`. The splitting and both embeddings in `FirstFactorIndex j` do not depend on
the twist. -/
def splittingV : DividedSplitting (FirstFactorIndex j) D.SecondFactorIndex D.CarrierIndex
  (D.descentPair ϑ j)
    Function.Embedding.inl where
  -- keep the indices of `W_j`, which come first in `V″`, and number the remaining ones
  ε := (Equiv.sumAssoc ..).trans <| (Equiv.sumAssoc ..).trans <|
    Equiv.sumCongr 1 (Fintype.equivFinOfCardEq
      (card_padIndex_sum_flatIndex_sum_secondFactorIndex j))
  fixedEmb := inl.trans Function.Embedding.inl
  equiv_inl_fixedEmb _ := rfl
  dividedEmb := (nonempty_carrierIndex_embedding_firstFactorIndex j).some
  hasColumnsBelow := ⟨hasColumnsBelow_colsPlus j ϑ, hasColumnsBelow_colsMinus j ϑ⟩

/-- The level `J_Λ` on `V″` of a matrix `Λ` modulo `ϖ²`. It is `rowFixingLevel` for the rows of `Λ`
and of `ϖ • 1`: its elements are `1` modulo `ϖ` and fix `Λ` modulo `ϖ²`, and modulo `ϖ² Q`, for `Q`
the product of the twist places, their columns off the indices of `W_j` are those of the identity
matrix. -/
abbrev gluingLevel
    (Λ : Matrix D.CarrierIndex (FirstFactorIndex j)
      (D.descentPair ϑ j).chosenModulusSq.ResidueRing) :
    Subgroup (Gf D.E (FirstFactorIndex j)) :=
  rowFixingLevel (D.descentPair ϑ j).toLevelPlaces ((splittingV j ϑ).stackOverGenScalar Λ)
    (splittingV j ϑ).fixedEmb

/-- The level `J_Λ` (`gluingLevel`) is sufficiently small: at every point `g` the stabiliser
`classAut` is trivial. -/
lemma classAut_gluingLevel_eq_bot
    (Λ : Matrix D.CarrierIndex (FirstFactorIndex j) (D.descentPair ϑ j).chosenModulusSq.ResidueRing)
    (g : Gf D.E (FirstFactorIndex j)) :
    classAut (stdSpace D.E (FirstFactorIndex j)).embFin.range (gluingLevel j ϑ Λ) g = ⊥ := by
  have h_le : gluingLevel j ϑ Λ ≤ D.chosenLevel := rowFixingLevel_le_levelOf (splittingV j ϑ) Λ
  exact D.classAut_eq_bot_of_le_chosenLevel h_le (card_firstFactorIndex_le_two_mul_n j) g

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- The lattice `L_Λ` of a choice `i` with matrix `Λ = i.1`, given by the matrix `𝗀` (the field
`point`) of a basis. It is chosen once, for the trivial twist, and read as a lattice for the twist
`ϑ`. -/
def glueLattice (i : ChoiceIndex j) : DividedLattice (D.descentPair ϑ j) :=
  { ((splittingV j 1).exists_isGlued i.1).choose with }

/-- A lattice that is glued for the twist `ϑ'` is glued for the twist `ϑ`. -/
lemma isGlued_splittingV_of_isGlued {ϑ' : D.Twist}
    {Λ : Matrix D.CarrierIndex (FirstFactorIndex j) (D.descentPair ϑ'
      j).chosenModulusSq.ResidueRing}
    {L : DividedLattice (D.descentPair ϑ' j)} (hL : (splittingV j ϑ').IsGlued Λ L) :
    (splittingV j ϑ).IsGlued Λ { L with } :=
  -- the conditions on a lattice do not involve the twist, up to unfolding
  { hL with }

/-- The lattice `glueLattice j ϑ i` is glued for the matrix `Λ = i.1` (`IsGlued`): the congruence
modulo `ϖ` that defines it is, after a translation by a unique element of `congruenceGroup`, a
pair of conditions on the blocks `V″` and `V°`, and its inverse is integral on most of `V″`. -/
lemma isGlued_glueLattice (i : ChoiceIndex j) : (splittingV j ϑ).IsGlued i.1 (glueLattice j ϑ i) :=
  isGlued_splittingV_of_isGlued j ϑ ((splittingV j 1).exists_isGlued i.1).choose_spec

/-- The scalar `c_𝗀` of the lattice `L_Λ` does not depend on the twist. -/
lemma weilScalar_glueLattice (i : ChoiceIndex j) :
    (glueLattice j ϑ i).weilScalar = (glueLattice j 1 i).weilScalar := rfl

/-! ### The first factors -/

/-- The constant `c″ ≠ 0` that makes the vectors `c″ Υ_{ϑ,i} (h)` integral away from `Q`, and small
for `ϑ = 1`. Here `Υ_{ϑ,i}` is `leftSideSeries`, a theta kernel times a class sum of theta kernels
formed from the choice `i`. The constant depends neither on the twist nor on the choice. -/
def firstFactorScale : ℂ := (exists_isIntegralAndSmall_leftSideSeries j).choose

lemma firstFactorScale_ne_zero : firstFactorScale j ≠ 0 :=
  (exists_isIntegralAndSmall_leftSideSeries j).choose_spec.1

/-- The first factor `φ″_{ϑ,i}`, the complex conjugate of `c″ Υ_{ϑ,i}`, where `Υ_{ϑ,i}`
(`leftSideSeries`) is a function on the finite points of `U(V″)` and `c″ = firstFactorScale j`. -/
def firstFactor (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) :
    WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ :=
  star (firstFactorScale j • leftSideSeries ϑ j i h)

/-- The theta series `Ξ_{ϑ,i} (g) = ⟨φ″_{ϑ,i}, θ″_{ϑ,Λ} (g, ·)⟩` on `U(W_j)`. It is the sum
(`kernelClassSum`) over the classes `h` of level `J_Λ` of the theta kernel `θ″_{ϑ,Λ}` of
`(W_j, V″)` at `(g, h)`, with datum given by the rows of `Λ` stacked over those of `ϖ • 1`
(`stackOverGenScalar`) and polynomial given by `φ″_{ϑ,i} (h)`. -/
def firstFactorPairing (i : ChoiceIndex j) (g : G D.E (D.signsW j)) : ℂ :=
  kernelClassSum (D.descentPair ϑ j) (firstFactorChar ϑ j) ((splittingV j ϑ).stackOverGenScalar i.1)
    (splittingV j ϑ).fixedEmb (fun h ↦ star (firstFactor j ϑ i h)) g

/-- The series `Ξ_{ϑ,i}` is `c″` times the left side `thirdExchangeLeftSide` of the third exchange,
the class sum over `U(V″)` whose multiple by a number is the twist-free function `choiceFn`. -/
lemma firstFactorPairing_eq_mul_thirdExchangeLeftSide (i : ChoiceIndex j) (g : G D.E (D.signsW j)) :
    firstFactorPairing j ϑ i g = firstFactorScale j * thirdExchangeLeftSide ϑ j i g := by
  have h_rows : Matrix.fromCols 1 0 * (splittingV j ϑ).stackOverGenScalar i.1 = i.1 := by
    -- `erw`, since `stackOverGenScalar` is a `fromRows` only up to unfolding
    erw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, add_zero]
  have h_star : (fun h : Gf D.E (FirstFactorIndex j) ↦ star (firstFactor j ϑ i h)) =
      fun h ↦ firstFactorScale j • leftSideSeries ϑ j i h := funext fun h ↦ star_star _
  rw [thirdExchangeLeftSide_eq_kernelClassSum ϑ j h_rows, firstFactorPairing]
  -- rewrite by `h_star` with `congrArg`, as the motive of `rw` is not type correct
  exact (congrArg (kernelClassSum (D.descentPair ϑ j) (firstFactorChar ϑ j) _ _ · g) h_star).trans
    (kernelClassSum_smul (O := D.descentPair ϑ j) ..)

/-- Let `y` be a good form on the hermitian space `W_j = D.spaceW j`. The theta series
`firstFactorPairing j ϑ i` on `U(W_j)` of a twist `ϑ` and a choice `i` is a finite combination of
theta kernels, so its product with `y` is a rapidly decreasing automorphic function. -/
lemma mul_firstFactorPairing_mem_rapidFunctions (y : D.goodForms (D.spaceW j)) (i : ChoiceIndex j) :
    (y : G D.E (D.signsW j) → ℂ) * firstFactorPairing j ϑ i ∈ (D.spaceW j).rapidFunctions := by
  obtain ⟨hy, -⟩ := goodForms_mem_rapidOfLevel y dvd_rfl
  have h_tame (w : FinPlace D.E) (hw : w ∉ ((D.descentPair ϑ j).levelModulus 2).places) :
      (D.descentPair ϑ j).tamePart w = 1 :=
        (D.descentPair ϑ j).tame_eq_one w (places_levelModulus.ge.mt hw)
  -- the class sum is a finite sum of multiples of the products of `y` with a theta kernel
  simp only [firstFactorPairing, kernelClassSum, classSum, finsum_eq_sum_of_fintype, Pi.mul_def,
    Finset.mul_sum, mul_smul_comm, ← Finset.sum_fn]
  refine (D.spaceW j).rapidFunctions.toSubmodule.sum_mem fun h _ ↦ ?_
  rw [← Pi.smul_def]
  exact Submodule.smul_of_tower_mem _ _
    (mul_modKernel_mem_rapidFunctions inferInstance h_tame hy _ _ (1, h.out))

/-- The theta series `firstFactorPairing j ϑ i` on `U(W_j)` depends on the twist `ϑ` only through a
scalar: there are numbers `c ϑ` such that `c ϑ` times the series is `firstFactorScale j` times the
function `choiceFn j i`, neither of which involves `ϑ`, for all choices `i`. Moreover `|c ϑ|²` is a
constant `C`, possibly `0`, divided by `heckeValueProd j ϑ`, a product of three Hecke L-value
factors twisted by `ϑ`. -/
lemma exists_mul_firstFactorPairing_eq : ∃ (C : ℂ) (c : D.Twist → ℂ), ∀ ϑ : D.Twist,
    ‖c ϑ‖ ^ 2 = C / heckeValueProd j ϑ ∧
    ∀ (i : ChoiceIndex j) (g : G D.E (D.signsW j)),
      c ϑ * firstFactorPairing j ϑ i g = firstFactorScale j * choiceFn j i g := by
  obtain ⟨C, c, h_third⟩ := exists_mul_thirdExchangeLeftSide_eq_choiceFn j
  refine ⟨C, c, fun ϑ : D.Twist ↦ ?_⟩
  obtain ⟨h_norm, h_eq⟩ := h_third ϑ
  refine ⟨h_norm, fun i g ↦ ?_⟩
  calc c ϑ * firstFactorPairing j ϑ i g = firstFactorScale j *
         (c ϑ * thirdExchangeLeftSide ϑ j i g) := by
        rw [firstFactorPairing_eq_mul_thirdExchangeLeftSide, mul_left_comm]
    _ = firstFactorScale j * choiceFn j i g := by rw [h_eq]

/-- The number `c′_ϑ` with `c′_ϑ Ξ_{ϑ,i} = c″ 𝖥_i` for all `i`. -/
def twistFactor : D.Twist → ℂ := (exists_mul_firstFactorPairing_eq j).choose_spec.choose

/-- There is a constant `C`, possibly `0`, with `|c′_ϑ|² = C / heckeValueProd j ϑ` for every twist
`ϑ`; the denominator is the product of the Hecke values of the three exchanges. -/
lemma exists_norm_twistFactor_sq_eq :
    ∃ C : ℂ, ∀ ϑ : D.Twist, ‖twistFactor j ϑ‖ ^ 2 = C / heckeValueProd j ϑ :=
  ⟨_, fun ϑ ↦ ((exists_mul_firstFactorPairing_eq j).choose_spec.choose_spec ϑ).1⟩

/-- The defining equation `c′_ϑ Ξ_{ϑ,i} (g) = c″ 𝖥_i (g)` of `twistFactor`, where `𝖥_i`
(`choiceFn`) is a function on `U(W_j)` that does not depend on the twist. -/
lemma twistFactor_mul_firstFactorPairing (i : ChoiceIndex j) (g : G D.E (D.signsW j)) :
    twistFactor j ϑ * firstFactorPairing j ϑ i g = firstFactorScale j * choiceFn j i g :=
  ((exists_mul_firstFactorPairing_eq j).choose_spec.choose_spec ϑ).2 i g

/-- The values of the first factor `φ″_{ϑ,i}` are integral away from the level of `ϑ`, and, if `Q`
is empty, their conjugates have squared norm at most `exp (f m b log² b)` (`IsIntegralAndSmall`). -/
lemma isIntegralAndSmall_firstFactor (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) :
    IsIntegralAndSmall ϑ j h (firstFactor j ϑ i h) :=
  (exists_isIntegralAndSmall_leftSideSeries j).choose_spec.2 i ϑ h

/-- Arithmetic of the first factors: the value of `φ″_{ϑ,i}` at `h` is integral (`weylGauge` at
most `1`) at a place above a prime `l` that does not divide the norm of the level of `ϑ`. -/
lemma weylGauge_firstFactor_le_one (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) (l : ℕ)
    [Fact l.Prime] [PadicPlace l] (hl : l.Coprime ϑ.1.normQ) :
    weylGauge (untwistedDescentPair j).colsPlus 0 h (firstFactor j ϑ i h) ≤ 1 :=
  (isIntegralAndSmall_firstFactor j ϑ i h).weylGauge_le_one l hl

/-- Arithmetic of the first factors: for the trivial twist, every conjugate
`σ ∘ firstFactor j 1 i h` of the values of `φ″_{1,i}` has squared norm (`weylNormSq`) at most
`exp (D.f * D.m * D.b * D.logB ^ 2)`. -/
lemma weylNormSq_firstFactor_le (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j))
    (σ : ℂ ≃+* ℂ) :
    weylNormSq (σ ∘ firstFactor j 1 i h) ≤ exp (D.f * D.m * D.b * D.logB ^ 2) :=
  (isIntegralAndSmall_firstFactor j 1 i h).weylNormSq_le rfl σ

/-! ### The gluing map and the slices of lifts -/

set_option backward.isDefEq.respectTransparency false in
/-- The gluing map `glue_ϑ`. For `ζ` in the copy `i` of the forms on `V°` it is `M ^ l₁` times the
sum, over the classes `h` of level `J_Λ` and `h°` of level `J (ϖ²)`, of the forms supported on the
class of `(h, h°) 𝗀` formed from the product vector `φ″ (h) · ζ (h°)` (`productForm`). Here `𝗀`
is the matrix of `glueLattice j ϑ i`, `M = D.M`, and `l₁` is
`DividedSplitting.denominatorExponent`, the exponent that repays the denominators of `𝗀`. -/
@[simps -isSimp] def glue : FormTuples j →ₗ[ℂ] (D.descentPair ϑ j).FormV where
  toFun ζ := (D.M ^ (splittingV j ϑ).denominatorExponent : ℂ) • ∑ b :
    ChoiceIndex j × D.SecondFactorClasses,
    stdClassSum (gluingLevel j ϑ b.1.1) fun h : Gf D.E (FirstFactorIndex j) ↦
      (splittingV j ϑ).productForm (glueLattice j ϑ b.1) (h, b.2.out) (firstFactor j ϑ b.1 h) (ζ b)
  map_add' := by
    simp [↓classAut_gluingLevel_eq_bot, classSum, ↓finsum_eq_sum_of_fintype, sum_add_distrib]
  map_smul' a := by
    simp [↓classAut_gluingLevel_eq_bot, smul_comm a, ← smul_sum, classSum,
      ↓finsum_eq_sum_of_fintype]

set_option backward.isDefEq.respectTransparency false in
/-- The period is a sum of slices. Let `φ` be a form on `V_j = V″ ⊕ V°` and `ζ` a tuple of forms on
`V°`. The inner product of `ζ` with the adjoint of the gluing map `glue j ϑ` at `φ` is `M ^ l₁`
(`M = D.M`, `l₁ = denominatorExponent`) times the sum, over the choices `i` with matrix `Λ = i.1`,
the classes `c` of `U(V°)` with representative `h° = c.out` and the classes `h` of `U(V″)` of level
`J_Λ = gluingLevel j ϑ Λ` (`stdClassSum`), of `⟨φ″ (h) · ζ (i, c), φ ((h, h°) 𝗀)⟩` (`gramForm`).
Here `φ″ = firstFactor j ϑ i`, `ε` splits the basis of `V_j` into those of `V″` and `V°`, the
product of vectors is `cartanProduct ε 1`, the point `(h, h°)` is the block matrix
`U.block ε (h, h°)`, and `𝗀` is the matrix of the lattice `glueLattice j ϑ i`. -/
lemma inner_adjoint_glue (φ : (D.descentPair ϑ j).FormV) (ζ : FormTuples j) :
    inner ℂ ζ ((glue j ϑ).adjoint φ) =
      D.M ^ (splittingV j ϑ).denominatorExponent * ∑ i : ChoiceIndex j, ∑ c : D.SecondFactorClasses,
        stdClassSum (gluingLevel j ϑ i.1) fun h : Gf D.E (FirstFactorIndex j) ↦
          gramForm (cartanProduct (splittingV j ϑ).ε 1 (firstFactor j ϑ i h) (ζ (i, c)))
            (φ (U.block (splittingV j ϑ).ε (h, c.out) * (glueLattice j ϑ i).point)) := by
  rw [adjoint_inner_right, glue_apply, inner_smul_left, map_pow, map_natCast, sum_inner,
    sum_prod_type]
  refine congrArg _ (sum_congr rfl fun i _ ↦ sum_congr rfl fun c _ ↦ ?_)
  simp [↓classAut_gluingLevel_eq_bot, sum_inner, DividedSplitting.productForm, inner_classForm,
    classSum, ↓ finsum_eq_sum_of_fintype, apply_eq_evalForm]
  -- the two sides differ only in the implicit level of the forms on `V_j`
  rfl

/-- The character of the lift to `V_j = V″ ⊕ V°`: the product of `ν″ = firstFactorChar` and
`ν° = ν_η ^ (m / 2 - j)` is the character `charV` of `descentPair ϑ j`. All are characters of
`U(1)`, and `ν_η = upsilonU1` is the restriction of the character `υ` to the norm-one ideles. -/
lemma firstFactorChar_mul_upsilonU1_zpow :
    firstFactorChar ϑ j * upsilonU1 ^ (D.m / 2 - j : ℤ) = (D.descentPair ϑ j).charV := by
  -- `m` is even and `k - 1 = r - m`
  have h_exp : (j + (5 * D.r + D.k - 1) / 2 + (D.m / 2 - j) : ℤ) = (D.r + 5 * D.r) / 2 := by
    grind [D.m_eq_two_mul_varrho_add_two, D.r_add_one]
  have t_eq : D.t = 5 * D.r := D.t_eq_five_mul_r
  simp [firstFactorChar, firstFactorCharExp, rankTwist, mul_assoc, ← zpow_natCast, ← zpow_add, t_eq,
    D.card_rowIndex, h_exp]
  -- what remains, `D.liftChar = μ`, is the definition of `descentPair`
  rfl

/-- A good form on `W_j` is invariant under the lifts `liftMod 𝗎` of the elements `𝗎` of the group
`J̄¹` (`congruenceGroup`) of matrices modulo `ϖ²` that are `1` modulo `ϖ`, since these lifts lie in
the level `J (ϖ)` that fixes it. -/
lemma goodForm_mul_liftMod_congruenceGroup (y : D.goodForms (D.spaceW j))
    (u : (splittingV j 1).congruenceGroup) (g : G D.E (D.signsW j)) :
    (y : G D.E (D.signsW j) → ℂ) (g * (1, (liftMod u.val : Gf D.E D.RowIndex))) =
      (y : G D.E (D.signsW j) → ℂ) g := by
  have h_level : (liftMod u.val : Gf D.E D.RowIndex) ∈ levelOf D.chosenPlace ⊥ :=
    mem_levelOf.2 ⟨(liftMod u.val).prop,
      funext ((splittingV j 1).reduceAt_liftMod_congruenceGroup u)⟩
  exact Space.mem_levelSpace_formRep_iff.1 (y : D.principalForms (D.spaceW j)).prop _ h_level g

open scoped Classical in
/-- The descent to `U(W_j)` of the form `glue j ϑ ζ` on `V_j` glued from a tuple `ζ` of forms on
`V°` at the twist `ϑ`. Its conjugate at `g` is the sum, over the choices `i` and the matrices `u`
modulo `ϖ²` that are `1` modulo `ϖ` (`congruenceGroup`), of `M ^ l₁ c Ξ_i (g u) ⟨ζ_i, θ° (g u, ·)⟩`.
Here `M = D.M`, `l₁ = denominatorExponent`, `c` is the scalar `weilScalar` of the lattice of `i`,
`Ξ_i` is the theta series `firstFactorPairing j ϑ i`, the last factor is the pairing
`thetaKernelPairing` of the copy `i` of `ζ` with the theta kernel `θ°` of `W_j, V°`, and `g u` is
`g` times the lift `liftMod u`. -/
lemma conj_normalizedDescent_glue (ϑ' : D.Twist) (ζ : FormTuples j) (g : G D.E (D.signsW j)) :
    conj ((D.descentPair ϑ j).normalizedDescent (glue j ϑ ζ) g) =
      ∑ i : ChoiceIndex j, ∑ u : (splittingV j ϑ').congruenceGroup,
        D.M ^ (splittingV j ϑ').denominatorExponent * (glueLattice j ϑ' i).weilScalar *
          (firstFactorPairing j ϑ i *
            thetaKernelPairing j fun c : D.SecondFactorClasses ↦ ζ (i, c))
              (g * (1, (liftMod u.val : Gf D.E D.RowIndex))) := by
  -- The descent of one term of `glue ζ` is a sum over `u` of products of two kernels.
  let Ξ (b : ChoiceIndex j × D.SecondFactorClasses) : (D.descentPair ϑ j).FormV :=
    stdClassSum (gluingLevel j ϑ b.1.1) fun h : Gf D.E (FirstFactorIndex j) ↦
      (splittingV j ϑ).productForm (glueLattice j ϑ b.1) (h, b.2.out) (firstFactor j ϑ b.1 h) (ζ b)
  let gu (u : (splittingV j ϑ').congruenceGroup) : G D.E (D.signsW j) :=
    g * (1, (liftMod u.val : Gf D.E D.RowIndex))
  let θ (b : ChoiceIndex j × D.SecondFactorClasses) (g' : G D.E (D.signsW j)) : ℂ :=
    modKernelStdSpace (D.spaceW j) (untwistedDescentPair j).charW (upsilonU1 ^ (D.m / 2 - j : ℤ))
      (D.untwistedModulus 2) (Pi.single (inclMatrix (D.untwistedModulus 2).ResidueRing .inl) 1)
      (letterPoly (D.signsW j) (untwistedDescentPair j).numbering (-1)
        (untwistedDescentPair j).colsMinus (star (ζ b))) g' b.2.out
  have h_glue : glue j ϑ ζ = (D.M ^ (splittingV j ϑ').denominatorExponent : ℂ) • ∑ b, Ξ b :=
    glue_apply j ϑ ζ
  have h_term (b : ChoiceIndex j × D.SecondFactorClasses) :
      (D.descentPair ϑ j).normalizedDescent (Ξ b) g = conj ((glueLattice j ϑ' b.1).weilScalar *
        ∑ u, firstFactorPairing j ϑ b.1 (gu u) * θ b (gu u)) :=
    (splittingV j ϑ).normalizedDescent_stdClassSum_productForm (isGlued_glueLattice j ϑ b.1)
      (firstFactorChar_mul_upsilonU1_zpow j ϑ) b.2.out (firstFactor j ϑ b.1) (ζ b) g
  have h_pairing (i : ChoiceIndex j) (g' : G D.E (D.signsW j)) :
      thetaKernelPairing j (fun c ↦ ζ (i, c)) g' = ∑ c, θ (i, c) g' := rfl
  have h_descent : (D.descentPair ϑ j).normalizedDescent (glue j ϑ ζ) g =
      (D.M ^ (splittingV j ϑ').denominatorExponent : ℂ) *
        ∑ b, (D.descentPair ϑ j).normalizedDescent (Ξ b) g := by
    rw [h_glue, map_smul, map_sum]
    exact congrArg (fun z : ℂ ↦ (D.M ^ (splittingV j ϑ').denominatorExponent : ℂ) * z)
      (Finset.sum_apply g univ fun b ↦ (D.descentPair ϑ j).normalizedDescent (Ξ b))
  simp only [h_descent, h_term, h_pairing, Pi.mul_apply, mul_sum, map_sum, map_mul,
    map_pow, map_natCast, Complex.conj_conj, sum_prod_type (α₂ := D.SecondFactorClasses), mul_assoc]
  exact sum_congr rfl fun i _ ↦ sum_comm

/-- Let `y` be a good form on `W_j`, `D.goodLift ϑ j y` its theta lift to `V_j` at the twist `ϑ`,
and `ζ` a tuple of forms on `V°`. The inner product of `ζ` with the adjoint of the gluing map
`glue j ϑ` at the lift is the integral, over `U(W_j)` modulo its rational points (`quotMeasure`), of
`y` against the conjugate of the descent `normalizedDescent` of `glue j ϑ ζ`, its pairing with the
theta kernel. -/
lemma inner_adjoint_glue_goodLift_eq_integral (y : D.goodForms (D.spaceW j)) (ζ : FormTuples j) :
    inner ℂ ζ ((glue j ϑ).adjoint (D.goodLift ϑ j y)) =
      ∫ g : G D.E (D.signsW j), (y : G D.E (D.signsW j) → ℂ) g *
        conj ((D.descentPair ϑ j).normalizedDescent (glue j ϑ ζ) g) ∂(D.spaceW j).quotMeasure := by
  -- The lift of `y` is `∫ y(g) θ(g, ·) dg`, and `⟨θ(g, ·), glue ζ⟩` is the descent of `glue ζ`.
  set μ : Measure (G D.E (D.signsW j)) := (D.spaceW j).quotMeasure
  let θ (g : G D.E (D.signsW j)) : (D.descentPair ϑ j).FormV :=
    (D.descentPair ϑ j).vectorKernelForm g
  have h_lift : D.goodLift ϑ j y = ∫ g, (y : G D.E (D.signsW j) → ℂ) g • θ g ∂μ :=
    D.singleLift_eq_integral ϑ y.val
  have h_integrable : Integrable (fun g ↦ (y : G D.E (D.signsW j) → ℂ) g • θ g) μ :=
    (D.descentPair ϑ j).integrable_smul_vectorKernelForm (D.fitsParams_descentPair ϑ j) y.val.val
  have h_descent (g : G D.E (D.signsW j)) :
      (D.descentPair ϑ j).normalizedDescent (glue j ϑ ζ) g = inner ℂ (θ g) (glue j ϑ ζ) :=
    (D.descentPair ϑ j).normalizedDescent_eq_inner_vectorKernelForm (glue j ϑ ζ) g
  rw [adjoint_inner_right, h_lift, ← integral_inner h_integrable]
  simp [h_descent, inner_smul_right]

/-- The product of a good form `y` on `W_j`, the series `Ξ_i = firstFactorPairing j ϑ i` and the
pairing `⟨ζ, θ° (g, ·)⟩` (`thetaKernelPairing`) is a rapidly decreasing automorphic function. -/
lemma mul_mul_thetaKernelPairing_mem_rapidFunctions (y : D.goodForms (D.spaceW j))
    (i : ChoiceIndex j) (ζ : D.SecondFactorClasses → SecondFactorFormValues j) :
    (y : G D.E (D.signsW j) → ℂ) * firstFactorPairing j ϑ i * thetaKernelPairing j ζ ∈
      (D.spaceW j).rapidFunctions := by
  -- the pairing is a finite sum of theta kernels
  simp only [funext (thetaKernelPairing.eq_1 j ζ), ← Finset.sum_fn, Finset.mul_sum]
  exact (D.spaceW j).rapidFunctions.toSubmodule.sum_mem fun c _ ↦
    mul_modKernel_mem_rapidFunctions (hasWeight_upsilonU1_zpow _) (by simp)
      (mul_firstFactorPairing_mem_rapidFunctions j ϑ y i) _ _ (1, c.out)

/-- Let `y` be a good form on `W_j`, `D.goodLift ϑ j y` its theta lift to `V_j` at the twist `ϑ`,
and `ζ` a tuple of forms on `V°` with one copy `ζ_i` for each choice `i`. The inner product of `ζ`
with the adjoint of the gluing map `glue j ϑ` at the lift is the sum over `i` of
`M ^ l₁ c #J̄¹ ∫ y (g) Ξ_i (g) ⟨ζ_i, θ° (g, ·)⟩ dg`. Here `M = D.M` is the principal level,
`l₁ = denominatorExponent`, `c` is the scalar `weilScalar` of the lattice of `i` and `J̄¹`
(`congruenceGroup`) the group of matrices modulo `ϖ²` that are `1` modulo `ϖ`, all taken at the
trivial twist `1`. The series `Ξ_i` is `firstFactorPairing j ϑ i`, `thetaKernelPairing` pairs with
the theta kernel `θ°` of `W_j, V°`, and `quotMeasure` integrates over the quotient of `U(W_j)` by
its rational points. -/
lemma inner_adjoint_glue_goodLift_eq_sum_integral (y : D.goodForms (D.spaceW j))
    (ζ : FormTuples j) :
    inner ℂ ζ ((glue j ϑ).adjoint (D.goodLift ϑ j y)) =
      ∑ i : ChoiceIndex j, D.M ^ (splittingV j 1).denominatorExponent *
        (glueLattice j 1 i).weilScalar *
        Nat.card (splittingV j 1).congruenceGroup *
        ∫ g : G D.E (D.signsW j),
          (y : G D.E (D.signsW j) → ℂ) g * firstFactorPairing j ϑ i g *
            thetaKernelPairing j (fun c : D.SecondFactorClasses ↦ ζ (i, c)) g
              ∂(D.spaceW j).quotMeasure := by
  classical
  -- Write the theta integral of `glue j ϑ ζ` against `y` as a sum over `i` and `𝗎 ∈ J̄¹` of
  -- translates of `a i * f i`. Translation does not change the integral, so both sides are the
  -- sum of `a i * ∫ f i` over all `i` and all `𝗎`.
  let V := splittingV j 1
  set μ : Measure (G D.E (D.signsW j)) := (D.spaceW j).quotMeasure
  let f (i : ChoiceIndex j) : G D.E (D.signsW j) → ℂ :=
    (y : G D.E (D.signsW j) → ℂ) * firstFactorPairing j ϑ i * thetaKernelPairing j fun c ↦ ζ (i, c)
  let a (i : ChoiceIndex j) : ℂ := D.M ^ V.denominatorExponent * (glueLattice j 1 i).weilScalar
  -- the point `(1, 𝗎)` of `U(W_j)` given by the lift of `𝗎 ∈ J̄¹`
  let k (u : V.congruenceGroup) : G D.E (D.signsW j) := (1, (liftMod u.val : Gf D.E D.RowIndex))
  -- The measure is invariant under right translation, so all `𝗎` give the same integral.
  have h_same (i : ChoiceIndex j) (u : V.congruenceGroup) :
      ∫ g, f i (g * k u) ∂μ = ∫ g, f i g ∂μ ∧ Integrable (fun g ↦ f i (g * k u)) μ := by
    obtain ⟨⟨h_cont, h_rat⟩, h_rapid⟩ :=
      mul_mul_thetaKernelPairing_mem_rapidFunctions j ϑ y i fun c ↦ ζ (i, c)
    exact (Space.integral_comp_mul_right (V := D.spaceW j) (liftMod u.val) h_rat h_cont).imp_right
      fun ⟨_, h_integrable⟩ ↦ h_integrable (h_rapid.integrable h_cont)
  -- Expand the descent of the glued form; the form `y` is invariant under the points `k u`.
  have h_point (g : G D.E (D.signsW j)) :
      (y : G D.E (D.signsW j) → ℂ) g * conj ((D.descentPair ϑ j).normalizedDescent (glue j ϑ ζ) g) =
      ∑ x : ChoiceIndex j × V.congruenceGroup, a x.1 * f x.1 (g * k x.2) := by
    rw [conj_normalizedDescent_glue j ϑ 1, sum_prod_type (α₂ := V.congruenceGroup)]
    simp only [a, f, k, V, Pi.mul_apply, goodForm_mul_liftMod_congruenceGroup j y, mul_sum,
      mul_assoc, mul_left_comm ((y : G D.E (D.signsW j) → ℂ) g)]
  calc inner ℂ ζ ((glue j ϑ).adjoint (D.goodLift ϑ j y))
      = ∫ g, (y : G D.E (D.signsW j) → ℂ) g *
          conj ((D.descentPair ϑ j).normalizedDescent (glue j ϑ ζ) g) ∂μ :=
        inner_adjoint_glue_goodLift_eq_integral j ϑ y ζ
    _ = ∑ x : ChoiceIndex j × V.congruenceGroup, a x.1 * ∫ g, f x.1 g ∂μ := by
        rw [funext h_point, integral_finsetSum _ fun x _ ↦ (h_same ..).2.const_mul (a x.1)]
        simp only [integral_const_mul, h_same]
    _ = ∑ i : ChoiceIndex j, a i * Nat.card V.congruenceGroup * ∫ g, f i g ∂μ := by
        simp [sum_prod_type (α₂ := V.congruenceGroup), mul_assoc,
          mul_left_comm (Fintype.card _ : ℂ)]
    _ = _ := by simp only [a, f, V, Pi.mul_apply]

/-! ### Integrality and size of the gluing map -/

/-- The gluing map `glue j ϑ`, from tuples of forms on `V°` to forms on `V_j`, keeps integrality.
Let `l` be a prime coprime to `ϑ.1.normQ`, the product of the norms of the places in the set Q of
the twist `ϑ`. Let `φ` be an embedding of `ℂ` in `ℂ_l` (`PadicPlace l`). If all values of the tuple
`ζ` are integral at `φ`, so are all values of `glue j ϑ ζ`. -/
lemma glue_mem_integralForms {l : ℕ} [Fact l.Prime] (φ : PadicPlace l)
    (hl : l.Coprime ϑ.1.normQ) {ζ : FormTuples j} (hζ : IsIntegralFormTuple φ ζ) :
    glue j ϑ ζ ∈ LevelForm.integralForms φ := by
  -- All stabilisers are trivial, so `glue ζ` is `M ^ l₁` times a plain sum of forms supported on
  -- one class, and it is enough to bound the gauge of each term.
  simp_rw [glue_apply, classSum, finsum_eq_sum_of_fintype, smul_sum]
  refine sum_mem fun b _ ↦ sum_mem fun h _ g ↦ ?_
  simp only [classAut_gluingLevel_eq_bot j ϑ b.1.1, Subgroup.card_bot, Nat.cast_one, inv_one,
    one_smul]
  have h_M_mem : ↑D.M ∈ ((D.descentPair ϑ j).levelModulus 1 false).ideal :=
    D.ideal_untwistedModulus_eq_span.ge (by simp [← piM_mul_star, Ideal.mul_mem_right])
  -- The gauge of such a form is at most that of its vector `φ″ (h) · ζ (h°)`, and this is at most
  -- `‖M‖⁻¹ ^ l₁` times the gauges of the two integral factors. Default transparency is needed to
  -- recognise that product vector inside the form.
  grw (transparency := default) [weylGauge_smul, weylGauge_deltaForm_le isOfFinOrder_level_char,
    (splittingV j ϑ).weylGauge_cartanProduct_le h_M_mem (isGlued_glueLattice j ϑ b.1),
    weylGauge_firstFactor_le_one j ϑ _ _ l hl, hζ b]
  · simp [mul_inv_le_one]
  · simp [weylGauge]

/-- For the untwisted descent pair `untwistedDescentPair j`, at each infinite place `τ` and height
`i`, the number `colsMinus τ i` of columns of the diagram `μ⁻` is at most `D.gap`. -/
lemma colsMinus_le (τ : NumberField.InfinitePlace D.E) (i : ℕ) :
    (untwistedDescentPair j).colsMinus τ i ≤ D.gap := by
      grind [add_mul, descentPair, targetParameter_eq]

variable (D) in
/-- The rank of `V°` is at most `t = 5 r`. -/
lemma card_secondFactorIndex_le : card D.SecondFactorIndex ≤ D.t := by
  rw [Fintype.card_sum, Fintype.card_fin, D.card_rowIndex]
  grind [D.hundred_mul_m_add_nine_lt_k, D.r_add_one, D.t_eq_five_mul_r]

/-- The diagram `μ⁻` has few boxes: at each place it has at most `D.gap` columns of each height, and
the heights are below the rank of `V°`, which is at most `t`. -/
lemma sum_mul_colsMinus_le :
    ∑ τ : D.Φ, ∑ i ∈ range (card D.SecondFactorIndex), i * (untwistedDescentPair j).colsMinus τ i ≤
      card D.Φ * (D.t * (D.t * D.gap)) := by
  have h_rank : card D.SecondFactorIndex ≤ D.t := card_secondFactorIndex_le D
  have h_term (τ : NumberField.InfinitePlace D.E) (i : ℕ)
    (hi : i ∈ range (card D.SecondFactorIndex)) :
      i * (untwistedDescentPair j).colsMinus τ i ≤ D.t * D.gap :=
    Nat.mul_le_mul ((mem_range_le hi).trans h_rank) (colsMinus_le j τ i)
  grw [sum_le_sum fun τ _ ↦ sum_le_card_nsmul _ _ _ (h_term τ), h_rank]
  simp

/-- The diagram `μ⁻` has few boxes, so its hook number (`hookNumberMinus`) is at most
`exp (x ^ 999)`, with `x = D.x` the length of the prime sum. -/
lemma hookNumberMinus_le : (hookNumberMinus j : ℝ) ≤ exp (D.x ^ 999) := by
  set L : ℕ := card D.Φ * (D.t * (D.t * D.gap)) with hL
  have h_hook : hookNumberMinus j ≤ ((L : ℤ) ^ L) ^ 3 := hookNumber_le (sum_mul_colsMinus_le j)
  have h_size : (3 : ℝ) * (L * L) ≤ D.x ^ 999 := by simpa [hL] using D.le_of_hasLogBound
  calc (hookNumberMinus j : ℝ) ≤ ((L : ℝ) ^ L) ^ 3 := mod_cast h_hook
    _ ≤ exp (3 * (L * L)) := by
        refine le_exp_of_log_le ?_
        grw [log_pow, log_pow, log_le_self (Nat.cast_nonneg L), Nat.cast_ofNat]
    _ ≤ exp (D.x ^ 999) := exp_le_exp.2 h_size

/-- The diagram `μ⁻` has few boxes, so the number of basis tensors of its shape with rows indexed by
the basis `D.SecondFactorIndex` of `V°` (`ColumnFilling`) is at most `exp (x ^ 999)`, with `x = D.x`
the length of the prime sum. -/
lemma card_columnFilling_colsMinus_le :
    (Nat.card (ColumnFilling (fun _ : NumberField.InfinitePlace D.E ↦ D.SecondFactorIndex)
      (untwistedDescentPair j).colsMinus) : ℝ) ≤ exp (D.x ^ 999) := by
  set L : ℕ := card D.Φ * (D.t * (D.t * D.gap)) with hL
  have h_card : Nat.card (ColumnFilling (fun _ ↦ D.SecondFactorIndex)
      (untwistedDescentPair j).colsMinus) ≤ (D.t + 1) ^ L :=
    GL.card_columnFilling_le (by omega)
      (fun _ ↦ (card_secondFactorIndex_le D).trans D.t.le_succ) (sum_mul_colsMinus_le j)
  have h_size : (L : ℝ) * (D.t + 1 : ℕ) ≤ D.x ^ 999 := by simpa [hL] using D.le_of_hasLogBound
  grw [h_card]
  refine le_exp_of_log_le ?_
  grw [← h_size, Nat.cast_pow, log_pow,
    log_le_self (Nat.cast_nonneg _)]

variable {j} in
/-- If the index type `n` has at most `2 * D.n D.m` elements, a level `K` that contains `J (ϖ²)`
(`principalLevel n (D.piM ^ 2)`) has at most `exp D.b` classes (`StdClasses K`). -/
lemma card_stdClasses_le_exp_of_le {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf D.E n)}
    (hK : principalLevel n (D.piM ^ 2) ≤ K) (hn : card n ≤ 2 * D.n D.m) :
    Nat.card (StdClasses K) ≤ exp D.b := by
  have hK' : principalLevel n ((D.M ^ 2 : ℕ) : NumberField.RingOfIntegers D.E) ≤ K :=
    (principalLevel_le_of_dvd (by simp [← piM_mul_star])).trans hK
  exact (D.card_stdClasses_le_exp_mul_log _ hn hK').trans (exp_le_exp.2 D.le_of_hasLogBound)

/-- At the trivial twist the level `J_Λ` (`gluingLevel`) of a choice, whose matrix `Λ` is its
first component, contains `J (ϖ²)`. -/
lemma principalLevel_le_gluingLevel (i : ChoiceIndex j) :
    principalLevel (FirstFactorIndex j) (D.piM ^ 2) ≤ gluingLevel j 1 i.1 := by
  -- At the trivial twist the modulus of the level unfolds to `ϖ²`.
  with_unfolding_all
    exact Modulus.principalLevel_le_levelOfSubgroup (D.ideal_untwistedModulus_eq_span.ge (by simp))

/-- The bound `(M ^ l₁)² · exp b · (n · exp b · G)² ≤ exp (f m b log² b)`. Here `M = D.M` is the
principal level, `l₁ = DividedSplitting.denominatorExponent` the exponent of `M` in the denominator
for the splitting `V_j = V″ ⊕ V°`, `exp b` bounds the numbers of classes of `U(V_j)` and `U(V″)`,
`n` the number of pairs of a choice and a class of `U(V°)`, `G = D.chosenGroupOrder` the bound on
the orders of the stabilisers, `f = D.f` the number of infinite places, `m = D.m` the number of
lifts and `b = D.b` the weight at the `b`-places, with `log b = D.logB`. -/
lemma M_pow_denominatorExponent_sq_mul_le_exp :
    (D.M ^ (splittingV j 1).denominatorExponent) ^ 2 * (exp D.b *
      (card (ChoiceIndex j × D.SecondFactorClasses) * (exp D.b * D.chosenGroupOrder)) ^ 2) ≤
      exp (D.f * D.m * D.b * D.logB ^ 2) := by
  have hM : (1 : ℝ) ≤ D.M := mod_cast NeZero.one_le
  have h_aut : 0 < D.chosenGroupOrder := NeZero.pos _
  set L : ℕ := card D.Φ * (D.t * (D.t * D.gap)) with hL
  have h_det (τ : NumberField.InfinitePlace D.E) :
      ∑ i ∈ range (card (FirstFactorIndex j)), (untwistedDescentPair j).colsPlus τ i ≤
        D.natB + D.offWeight + D.gap + D.m * D.gap := by grind [card_detIndex j τ]
  set e : ℕ := card D.Φ * (3 * D.m * (D.natB + D.offWeight + D.gap + D.m * D.gap)) + L with he
  have h_exponent : (splittingV j 1).denominatorExponent ≤ e := by
    grw [DividedSplitting.denominatorExponent, h_det, colsMinus_le]
    simp only [sum_const, Finset.card_range, card_univ, smul_eq_mul]
    grw [card_secondFactorIndex_le D]
    simp [he, hL, mul_add, ← Nat.succ_mul]
  have h_ring : Nat.card (D.untwistedModulus 2).ResidueRing ≤
      (D.M ^ 2) ^ (2 * Core.numInfPlaces (P.E D.towerExp)) :=
    Modulus.card_residueRing_le (D.ideal_untwistedModulus_eq_span.ge
      (by simp [← piM_mul_star, Ideal.mem_span_singleton])) (NeZero.pos _)
  have h_card : card (ChoiceIndex j × D.SecondFactorClasses) ≤
      (Nat.card (D.untwistedModulus 2).ResidueRing ^ card (FirstFactorIndex j)) ^ card
        D.CarrierIndex *
        (exp D.b * ((card D.FlatIndex ^ (2 * D.m)) ^ D.reducedHalfGap) ^ card D.Φ) * exp D.b := by
    -- Each of the two sets of classes has at most `exp b` elements.
    have h_flat : Nat.card (StdClasses (principalLevel D.FlatIndex (D.piM ^ 2))) ≤ exp D.b :=
      card_stdClasses_le_exp_of_le le_rfl (by
        grind [Fintype.card_fin, D.six_mul_r_le_n, D.hundred_mul_m_add_nine_lt_k, D.r_add_one])
    have h_second :
        Nat.card (StdClasses (principalLevel D.SecondFactorIndex (D.piM ^ 2))) ≤ exp D.b :=
      card_stdClasses_le_exp_of_le le_rfl (by
        grind [card_secondFactorIndex_le D, D.six_mul_r_le_n, D.t_eq_five_mul_r])
    nth_grw 1 [← h_flat]
    grw [← h_second]
    -- What is left counts the matrices, the two sets of classes and the selections of rows.
    simp [↓Nat.card_prod, ↓card_eq_nat_card (α := _ × _), Matrix, mul_assoc]
  -- The logarithms of the bounds on the number of matrices and of selections of rows.
  set a : ℝ := card D.CarrierIndex * (card (FirstFactorIndex j) *
    ((2 * Core.numInfPlaces (P.E D.towerExp) : ℕ) * (2 * log D.M))) with ha
  have h_rows : card D.Φ * (D.reducedHalfGap * ((2 * D.m : ℕ) * log (card D.FlatIndex))) ≤
      card D.Φ * (D.halfGap * ((2 * D.m : ℕ) * (card D.FlatIndex : ℝ))) := by
    grw [log_le_self (Nat.cast_nonneg _), reducedHalfGap, Nat.sub_le]
  have h_size : 2 * (e * log D.M) + (D.b + 2 * (a + (D.b +
      card D.Φ * (D.halfGap * ((2 * D.m : ℕ) * (card D.FlatIndex : ℝ)))) + D.b +
      (D.b + log D.chosenGroupOrder))) ≤ D.f * D.m * D.b * D.logB ^ 2 := by
    simpa [ha, he, hL, D.t_eq_five_mul_r, card_firstFactorIndex j, add_assoc] using
      D.le_of_hasLogBound
  have h_flat_pos : 0 < card D.FlatIndex := Fintype.card_pos
  grw [h_exponent, h_card, h_ring]
  refine le_exp_of_log_le ?_
  grw [← h_size, ← h_rows]
  simp (disch := positivity) only [ha, log_mul, log_pow, log_exp, Nat.cast_pow, Nat.cast_ofNat,
    le_refl]

/-- One term of the gluing map at the trivial twist. Let `p = (i, c)` be a choice and a class of
`U(V°)`, `h` a finite point of `U(V″)` and `g` one of `U(V_j)`. Take the form on `V_j`
(`productForm`) supported on the class of `(h, c.out)` times the matrix of `glueLattice j 1 i`, made
from the product of the vectors `firstFactor j 1 i h` and `ζ p`. Let `σ` be a field automorphism of
`ℂ`. The squared norm (`weylNormSq`) of the value of this form at `g`, moved by `σ`, is at most
`A² exp (f m b log² b) ‖ζ‖_σ²`. Here `‖ζ‖_σ² = formTupleNormSq σ ζ`, `A = D.chosenGroupOrder` bounds
the orders of the stabilisers, `f` is the number of infinite places, `m` the number of lifts and `b`
the weight `exp D.logB`. -/
lemma weylNormSq_evalForm_productForm_le (ζ : FormTuples j) (σ : ℂ ≃+* ℂ)
    (p : ChoiceIndex j × D.SecondFactorClasses) (h : Gf D.E (FirstFactorIndex j))
    (g : Gf D.E (D.RowIndex ⊕ Fin D.t)) :
    weylNormSq (σ ∘ evalForm g ((splittingV j 1).productForm (glueLattice j 1 p.1) (h, p.2.out)
        (firstFactor j 1 p.1 h) (ζ p))) ≤
      D.chosenGroupOrder ^ 2 * (exp (D.f * D.m * D.b * D.logB ^ 2) * formTupleNormSq σ ζ) := by
  obtain ⟨h_plus, h_minus⟩ := (splittingV j 1).hasColumnsBelow
  let V := splittingV j 1
  let x : Gf D.E (D.RowIndex ⊕ Fin D.t) := U.block V.ε (h, p.2.out) * (glueLattice j 1 p.1).point
  let a : ℕ := Nat.card (classAut stdEmbFin.range (D.descentPair (1 : D.Twist) j).levelGroup x)
  have h_aut : a ≤ D.chosenGroupOrder :=
    Nat.le_of_dvd (NeZero.pos _) (D.card_classAut_dvd_chosenGroupOrder
      (card_rowIndex_sum_fin_le_two_mul_n D) levelOf_le_stdLevel x)
  have h_map : σ ∘ cartanProduct V.ε 1 (firstFactor j 1 p.1 h) (ζ p) =
      cartanProduct V.ε 1 (σ ∘ firstFactor j 1 p.1 h) (σ ∘ ζ p) :=
    map_cartanProduct h_plus h_minus V.ε (firstFactor j 1 p.1 h) (ζ p) σ.toRingHom
  have h_first : weylNormSq (σ ∘ firstFactor j 1 p.1 h) ≤ exp (D.f * D.m * D.b * D.logB ^ 2) :=
    weylNormSq_firstFactor_le j p.1 h σ
  have h_second : weylNormSq (σ ∘ ζ p) ≤ formTupleNormSq σ ζ :=
    single_le_sum (fun q _ ↦ weylNormSq_nonneg (σ ∘ ζ q)) (mem_univ p)
  -- A form supported on one class costs the order of a stabiliser, and the norm of the product
  -- vector is the product of the norms.
  calc _ ≤ a ^ 2 * weylNormSq (σ ∘ cartanProduct V.ε 1 (firstFactor j 1 p.1 h) (ζ p)) :=
        weylNormSq_deltaForm_le isOfFinOrder_level_char σ x _ g
    _ = a ^ 2 * (weylNormSq (σ ∘ firstFactor j 1 p.1 h) * weylNormSq (σ ∘ ζ p)) :=
        by rw [h_map, weylNormSq_cartanProduct h_plus h_minus]
    _ ≤ _ := mul_le_mul (by gcongr)
        (mul_le_mul h_first h_second (weylNormSq_nonneg _) (exp_pos _).le)
        (mul_nonneg (weylNormSq_nonneg _) (weylNormSq_nonneg _)) (sq_nonneg _)

/-- At the trivial twist `1`, every place `placeAt i` of the level of `V_j` (the places of
`descentPair 1 j`) contains `piM ^ 2`. -/
lemma piM_sq_mem_placeAt_descentPair_one
    (i : (D.descentPair (1 : D.Twist) j).ChosenIndex ⊕ (D.descentPair (1 : D.Twist) j).TwistIndex) :
    D.piM ^ 2 ∈ ((D.descentPair (1 : D.Twist) j).placeAt i).asIdeal := by
  obtain ⟨w, -, h_mem, -⟩ | i := i
  · exact Ideal.pow_mem_of_mem _ h_mem 2 two_pos
  · exact nomatch i

/-- Norm bound for the gluing map at the trivial twist: for a tuple `ζ` of forms on `V°` and an
automorphism `σ` of `ℂ`, the squared norm `normSqAt σ` of the form `glue j 1 ζ` on `V_j` is at most
`exp (2 f m b log² b)` times `‖ζ‖_σ²` (`formTupleNormSq`). Here `f` is the number of infinite
places, `m` the number of lifts and `b` the weight `exp D.logB`. -/
lemma normSqAt_glue_le (ζ : FormTuples j) (σ : ℂ ≃+* ℂ) :
    (glue j (1 : D.Twist) ζ).normSqAt σ ≤
      exp (2 * (D.f * D.m * D.b * D.logB ^ 2)) * formTupleNormSq σ ζ := by
  -- Each value of each term of `glue ζ` has norm at most `√(chosenGroupOrder ^ 2 * S)`. The norm of
  -- a sum is at most its number of terms times this; `M_pow_denominatorExponent_sq_mul_le_exp`
  -- collects these numbers and `M ^ l₁`.
  rw [two_mul, exp_add, mul_assoc]
  set S : ℝ := exp (D.f * D.m * D.b * D.logB ^ 2) * formTupleNormSq σ ζ
  have hS : 0 ≤ S := by simp [S, formTupleNormSq, exp_pos, Finset.sum_nonneg]
  let v (g : Gf D.E (D.RowIndex ⊕ Fin D.t)) := ∑ p : ChoiceIndex j × D.SecondFactorClasses,
    stdClassSum (gluingLevel j 1 p.1.1) fun h ↦ evalForm g ((splittingV j 1).productForm
      (glueLattice j 1 p.1) (h, p.2.out) (firstFactor j 1 p.1 h) (ζ p))
  set N : ℕ := card (ChoiceIndex j × D.SecondFactorClasses)
  set c : ℝ := (D.M ^ (splittingV j 1).denominatorExponent) ^ 2 with hc
  let K : Subgroup (Gf D.E (D.RowIndex ⊕ Fin D.t)) := (D.descentPair (1 : D.Twist) j).levelGroup
  have h_value (g : Gf D.E (D.RowIndex ⊕ Fin D.t)) :
      √(weylNormSq (σ ∘ v g)) ≤ N • (exp D.b * √(D.chosenGroupOrder ^ 2 * S)) := by
    refine (sqrt_weylNormSq_sum_le ..).trans (sum_le_card_nsmul _ _ _ fun p _ ↦ ?_)
    grw [← card_stdClasses_le_exp_of_le (principalLevel_le_gluingLevel j p.1)
      (card_firstFactorIndex_le_two_mul_n j)]
    exact sqrt_weylNormSq_classSum_le σ fun h ↦
      sqrt_le_sqrt (weylNormSq_evalForm_productForm_le j ζ σ p h g)
  have h_classes : Nat.card (DoubleCosets stdRatPoints K) ≤ exp D.b :=
    card_stdClasses_le_exp_of_le (principalLevel_le_levelOf (piM_sq_mem_placeAt_descentPair_one j))
      (card_rowIndex_sum_fin_le_two_mul_n D)
  calc (glue j (1 : D.Twist) ζ).normSqAt σ
      = c * classSum stdRatPoints K fun g ↦ weylNormSq (σ ∘ v g) := by
        simp only [glue_apply, LevelForm.normSqAt, apply_eq_evalForm]
        simp [hc, v, K, ← mul_classSum, map_classSum]
    _ ≤ c * (exp D.b * (N • (exp D.b * √(D.chosenGroupOrder ^ 2 * S))) ^ 2) := by
        grw [classSum_le_card_mul_sq h_value, h_classes]
    _ = c * (exp D.b * (N * (exp D.b * D.chosenGroupOrder)) ^ 2) * S := by
        simp (disch := positivity) [mul_pow, sq_sqrt, mul_assoc]
    _ ≤ exp (D.f * D.m * D.b * D.logB ^ 2) * S := by
        grw [M_pow_denominatorExponent_sq_mul_le_exp j]

/-! ### Periods of false lifts -/

open scoped Classical in
/-- Let `Ξ` be a form on `V_j`, for the pair `W_j, V_j` at the twist `ϑ` (`descentPair ϑ j`), in the
image of the idempotent `D.e₀` of the group algebra of `∏ GL_r (k_w)` over the residue fields `k_w`
of the chosen places `w`. Let `v` give a vector in `k_w ^ r` at each chosen place, not `0` at the
place `i`. Then `Ξ` is killed by the pure tensor of the elements `∑ χ_w (det h)⁻¹ h`, summed over
the invertible `h = 1 + u vᵀ` (`hyperplaneSum`), where `χ_w` is the residue character `tamePart`. -/
lemma hyperplaneSum_apply_eq_zero {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (groupAlgAction (D.descentPair ϑ j) D.e₀).range) (i : (D.descentPair ϑ j).ChosenIndex)
    (v : ∀ k : (D.descentPair ϑ j).ChosenIndex,
      D.RowIndex → ResField ((D.descentPair ϑ j).chosenPlace k)) (hv : v i ≠ 0) :
    (D.descentPair ϑ j).formAction.asAlgebraHom
      (piTensorElem fun k : (D.descentPair ϑ j).ChosenIndex ↦
        hyperplaneSum ((D.descentPair ϑ j).tamePart ((D.descentPair ϑ j).chosenPlace k)) (v k)) Ξ =
          0 := by
  obtain ⟨x, rfl⟩ := hΞ
  have h_mem : D.piM ∈ (D.chosenPlace i).asIdeal := by
    obtain ⟨k, w, h_mem, -⟩ := i
    exact h_mem
  have h_tame : ϑ.tamePart (D.chosenPlace i) = 1 := ϑ.tamePart_eq_one _ fun h_mem_Q ↦ by
    obtain ⟨-, h_notMem, -⟩ := D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl h_mem_Q)
    exact h_notMem h_mem
  set T : MonoidAlgebra ℂ ((D.descentPair ϑ j).ChosenGL D.RowIndex) := piTensorElem fun k ↦
    hyperplaneSum ((D.descentPair ϑ j).tamePart ((D.descentPair ϑ j).chosenPlace k)) (v k)
  let e₀ : MonoidAlgebra ℂ ((D.descentPair ϑ j).ChosenGL D.RowIndex) := D.e₀
  have h_kill : T * e₀ = 0 :=
    D.hyperplaneSum_mul_e₀ (x := fun k ↦ hyperplaneSum
      ((D.descentPair ϑ j).tamePart ((D.descentPair ϑ j).chosenPlace k)) (v k))
      i (D.chiMLocal_zpow_mul_pow_eq_one j h_tame) hv rfl
  let ρ := (D.descentPair ϑ j).formAction.asAlgebraHom
  calc ρ T (ρ e₀ x) = ρ (T * e₀) x := (LinearMap.congr_fun (map_mul ρ T e₀) x).symm
    _ = 0 := by rw [h_kill, map_zero, LinearMap.zero_apply]

/-- Let `Ξ` be a form on `V_j`, for the pair `W_j, V_j` at the twist `ϑ` (`descentPair ϑ j`). If `Ξ`
lies in the image of the idempotent `D.e₀` and is orthogonal to the theta lifts `D.goodLift ϑ j y`
of all good forms `y` on `W_j` (principal level, in the image of `D.e₀`), then its descent
`normalizedDescent Ξ`, the function on `U(W_j)` that pairs `Ξ` with the theta kernel, vanishes. -/
lemma normalizedDescent_eq_zero_of_mem_orthogonal {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (groupAlgAction (D.descentPair ϑ j) D.e₀).range)
    (h_orth : Ξ ∈ (D.goodLift ϑ j).rangeᗮ) : (D.descentPair ϑ j).normalizedDescent Ξ = 0 := by
  -- For every `y`, `⟨Θ y, Ξ⟩ = ⟨Θ y, e₀ Ξ⟩ = ⟨e₀ Θ y, Ξ⟩`, and `e₀ Θ y` is the lift of a good form.
  have h_fix : (D.descentPair ϑ j).groupAlgAction D.e₀ Ξ = Ξ :=
    (D.isCentralProj_e₀.1.map _).mem_range_iff.1 hΞ
  refine (D.normalizedDescent_eq_zero_iff ϑ Ξ).2 fun y ↦ ?_
  have h_lift : (D.descentPair ϑ j).groupAlgAction D.e₀ (D.singleLift ϑ j y) ∈
    (D.goodLift ϑ j).range :=
    ⟨⟨_, _, rfl⟩, singleLift_asAlgebraHom ..⟩
  calc _ = inner ℂ (D.singleLift ϑ j y) ((D.descentPair ϑ j).groupAlgAction D.e₀ Ξ) := by rw [h_fix]
    _ = inner ℂ ((D.descentPair ϑ j).groupAlgAction D.e₀ (D.singleLift ϑ j y)) Ξ :=
        (innerAt_groupAlgAction _ D.isCentralProj_e₀ ..).symm
    _ = 0 := h_orth _ h_lift

/-- For the pair `descentPair ϑ j`, its `tamePart` is not `1` at any place `twistPlace i`, that is,
at any place of its set `Q`. -/
lemma tamePart_twistPlace_ne_one (i : (D.descentPair ϑ j).TwistIndex) :
    (D.descentPair ϑ j).tamePart ((D.descentPair ϑ j).twistPlace i) ≠ 1 :=
  (liftTamePart_eq_of_mem_Q ..).trans_ne (ϑ.tamePart_ne_one _ i.2)

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod in
/-- Periods of false lifts on `V_j` vanish, for the pair `W_j, V_j` at the twist `ϑ`. Let `Ξ` be a
false lift (`falseLiftsAt`): it lies in the image of `D.e₀`, is killed by the Hecke polynomial
operator for a split place `w` off the level at the value `liftHeckeRoot w`, and is orthogonal to
the lifts of good forms. Let `ε` split `V_j` as `V″ ⊕ V°`, with bases `N` and `l` and
`r + 2 rk V″ + 3 < t`. Let `h₁` be a finite point of `U(V″)` and `x` one of `U(V_j)` supported on
the places of the level and their conjugates. Let `κ` be a diagram given by column counts at the
infinite places, and `k` a function on the finite points of `U(V°)` with values vectors of weight
`κ`, whose coordinates, moved by the real points (`GInf`), are multiples of conjugate theta kernels
`pairTheta` of `W_j, V°` with Schwartz data `φ` fixed by the projection `Space.projOn` for the
places off the level. Let the conjugate-linear map `C` carry these vectors to the space of values of
`Ξ`, equivariantly for the representations `conjWeylRep` of `U(V°)_∞`. Then the pairing of `C (k h)`
with `Ξ ((h₁, h) x)` is left invariant under the rational points, and its class sum is zero at every
level `K` that fixes it. This is `stdClassSum_gramForm_eq_zero` for `descentPair ϑ j`. -/
theorem stdClassSum_gramForm_eq_zero_of_mem_falseLiftsAt {N l : Type} [Fintype N] [DecidableEq N]
    [Fintype l] [DecidableEq l] {w : FinPlace D.E} {hw : star w ≠ w}
    {hS : w ∉ (D.descentPair ϑ j).places.conjClosure} {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (D.descentPair ϑ j).falseLiftsAt hw hS D.e₀ (D.goodLift ϑ j).rangeᗮ)
    (ε : N ⊕ l ≃ D.RowIndex ⊕ Fin D.t) (h_rank : D.r + 2 * card N + 3 < D.t)
    {κ : NumberField.InfinitePlace D.E → ℕ → ℕ}
    (C : (WeylIndex l κ → ℂ) →ₗ⋆[ℂ] WeylIndex (D.RowIndex ⊕ Fin D.t) (D.descentPair ϑ j).columnCount
      → ℂ)
    (hC : ∀ (g : GInf D.E (1 : D.RowIndex ⊕ Fin D.t → ℤˣ)) (y : GInf D.E (1 : l → ℤˣ))
      (ζ : WeylIndex l κ → ℂ),
      (∀ τ : NumberField.InfinitePlace D.E,
          (g τ : GL (D.RowIndex ⊕ Fin D.t) ℂ) = reindexGL ε (blockGL (1, y τ))) →
        conjWeylRep (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp g (C ζ) = C
          (conjWeylRep κ 0 y ζ))
    (k : Gf D.E l → WeylIndex l κ → ℂ)
    (h_kernels : ∀ i : WeylIndex l κ, ∃ (c : ℂ) (g : G D.E (D.signsW j)) (b : AutChar D.E)
      (φ : 𝒮 ((D.descentPair ϑ j).W.hom (stdSpace D.E l))),
      Space.projOn ((D.descentPair ϑ j).W.hom (stdSpace D.E l))
          (D.descentPair ϑ j).places.conjClosureᶜ φ = φ ∧
        ∀ (u : GInf D.E (1 : l → ℤˣ)) (h : Gf D.E l), conjWeylRep κ 0 u⁻¹ (k h) i =
          c * conj (pairTheta (D.descentPair ϑ j).W (stdSpace D.E l) (D.descentPair ϑ j).charW b φ
            (g, u, h)))
    (h₁ : Gf D.E N) {x : Gf D.E (D.RowIndex ⊕ Fin D.t)}
    (hx : x ∈ Gf.supportedOn (D.RowIndex ⊕ Fin D.t) (D.descentPair ϑ j).places) :
    let f (h : Gf D.E l) : ℂ := gramForm (C (k h)) (Ξ (U.block ε (h₁, h) * x))
    (∀ δ ∈ (stdSpace D.E l).Γ, ∀ h : Gf D.E l, f (δ.2 * h) = f h) ∧
      ∀ (K : Subgroup (Gf D.E l)) [IsLevel K], K ≤ rightStabilizer f → stdClassSum K f = 0 := by
  obtain ⟨⟨hΞ_range, hΞ_hecke⟩, hΞ_orth⟩ := hΞ
  have h_gap : 2 * card D.RowIndex + 2 * card N + 3 < card (D.RowIndex ⊕ Fin D.t) := by
    rw [D.card_rowIndex_sum_fin, D.card_rowIndex]
    linarith [D.t_eq_five_mul_r]
  exact stdClassSum_gramForm_eq_zero (D.fitsParams_descentPair ϑ j) (tamePart_twistPlace_ne_one j ϑ)
    (hyperplaneSum_apply_eq_zero j ϑ hΞ_range)
    (normalizedDescent_eq_zero_of_mem_orthogonal j ϑ hΞ_range hΞ_orth) hΞ_hecke
    h_gap ε C hC k h_kernels h₁ hx

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Slices of false lifts vanish. Let `w` be a split place (`star w ≠ w`) off the level of the pair
`descentPair ϑ j`, and let `Ξ` be a false lift at `w`: a form on `V_j = V″ ⊕ V°` in the image of the
projection `e₀` that is killed by the Hecke polynomial operator at `w` and is orthogonal to the
lifts of good forms. Let `h` be a finite point of `U(V″)`, `y` any vector of weight `μ⁺`
(`colsPlus`) on `V″` and `g` a point of `U(W_j)`. Then the sum, over the classes of `U(V°)` with
representative `h° = c.out`, of the pairing of `Ξ ((h, h°) 𝗀)` with the product (`cartanProduct`) of
`y` and `θ° (g, h°)` is `0`. Here `θ°`, the conjugate of `kernelVector`, is the theta kernel of
`W_j, V°` of weight `μ⁻` (`colsMinus`), any datum `Ψ` modulo `ϖ²` (`ϖ = D.piM`) and any character
`b`, and `𝗀 = L.point` is the matrix of a lattice `L` between `ϖ 𝒪ⁿ` and `𝒪ⁿ`. -/
lemma sum_slice_eq_zero_of_mem_falseLiftsAt {w : FinPlace D.E} {hw : star w ≠ w}
    {hS : w ∉ (D.descentPair ϑ j).places.conjClosure} {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (D.descentPair ϑ j).falseLiftsAt hw hS D.e₀ (D.goodLift ϑ j).rangeᗮ)
    (L : DividedLattice (D.descentPair ϑ j)) (h : Gf D.E (FirstFactorIndex j))
    (y : WeylIndex (FirstFactorIndex j) (D.descentPair ϑ j).colsPlus → ℂ) (b : AutChar D.E)
    (Ψ : Matrix D.SecondFactorIndex D.RowIndex (D.descentPair ϑ j).chosenModulusSq.ResidueRing → ℂ)
    (g : G D.E (D.signsW j)) :
    ∑ c : D.SecondFactorClasses, gramForm
      (cartanProduct (splittingV j ϑ).ε 1 y (star (kernelVector (D.descentPair ϑ j) b
        (D.descentPair ϑ j).chosenModulusSq Ψ (D.descentPair ϑ j).colsMinus g c.out)))
      (Ξ (U.block (splittingV j ϑ).ε (h, c.out) * L.point)) = 0 := by
  classical
  obtain ⟨⟨hΞ_range, hΞ_ker⟩, hΞ_orth⟩ := hΞ
  have h_gap : 2 * card D.RowIndex + 2 * card (FirstFactorIndex j) + 3 < card
    (D.RowIndex ⊕ Fin D.t) := by
    rw [D.card_rowIndex_sum_fin, D.card_rowIndex, card_firstFactorIndex]
    grind [D.hundred_mul_m_add_nine_lt_k, D.r_add_one, D.t_eq_five_mul_r]
  -- Periods of false lifts vanish, here for the point `(h, h°) 𝗀`, the map `ζ ↦ y · ζ` and the
  -- level `J (ϖ²)`, which fixes the pairing, as its conjugate by `𝗀` fixes `Ξ`.
  have h_period : stdClassSum (principalLevel D.SecondFactorIndex (D.piM ^ 2))
      (fun h' : Gf D.E D.SecondFactorIndex ↦ inner ℂ ((splittingV j ϑ).productForm L (h, h') y
        (star (kernelVector (D.descentPair ϑ j) b (D.descentPair ϑ j).chosenModulusSq Ψ
          (D.descentPair ϑ j).colsMinus g h'))) Ξ) = 0 :=
    (splittingV j ϑ).stdClassSum_inner_productForm_eq_zero (D.fitsParams_descentPair ϑ j)
      (tamePart_twistPlace_ne_one j ϑ) (hyperplaneSum_apply_eq_zero j ϑ hΞ_range)
      (normalizedDescent_eq_zero_of_mem_orthogonal j ϑ hΞ_range hΞ_orth) hΞ_ker h_gap
      D.ideal_untwistedModulus_eq_span L h y b Ψ g
  -- The level `J (ϖ²)` on `V°` is sufficiently small, so the class sum is a plain sum.
  have h_small (h' : Gf D.E D.SecondFactorIndex) :
      classAut stdRatPoints (principalLevel D.SecondFactorIndex (D.piM ^ 2)) h' = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel (D.principalLevel_le_chosenLevel ⟨_, sq _⟩)
      (by grind [card_secondFactorIndex_le D, D.six_mul_r_le_n, D.t_eq_five_mul_r]) h'
  -- The inner product with a form supported on one class is the pairing with the value there.
  simpa [↓h_small, classSum, ↓ finsum_eq_sum_of_fintype, DividedSplitting.productForm,
    inner_classForm] using! h_period

set_option backward.isDefEq.respectTransparency false in
/-- Let `Ξ` be a false lift on `V_j` at a split place `w` off the level of `descentPair ϑ j`: a form
in the image of `D.e₀` that is killed by the Hecke polynomial operator at `w` and is orthogonal to
the lifts of good forms. The adjoint of the gluing map `glue j ϑ` takes `Ξ` to a tuple of forms on
`V°`, one for each choice `i`, given by values at the classes `c`. Each of them has pairing `0` with
the theta kernel `θ° (g, ·)` of `W_j, V°` at every `g` in `U(W_j)`. -/
lemma thetaKernelPairing_adjoint_glue_eq_zero {w : FinPlace D.E} {hw : star w ≠ w}
    {hS : w ∉ (D.descentPair ϑ j).places.conjClosure} {Ξ : (D.descentPair ϑ j).FormV}
    (hΞ : Ξ ∈ (D.descentPair ϑ j).falseLiftsAt hw hS D.e₀ (D.goodLift ϑ j).rangeᗮ)
    (i : ChoiceIndex j) (g : G D.E (D.signsW j)) :
    thetaKernelPairing j (fun c : D.SecondFactorClasses ↦ (glue j ϑ).adjoint Ξ (i, c)) g = 0 := by
  classical
  -- The conjugate of the value is the product of the period with the tuple `η` of the values of
  -- `θ° (g, ·)` in the copy `i`, and the period is a sum of slices of `Ξ`.
  let θ (c : D.SecondFactorClasses) : SecondFactorFormValues j :=
    star ∘ kernelVector (untwistedDescentPair j) (upsilonU1 ^ (D.m / 2 - j : ℤ))
      (D.untwistedModulus 2) (Pi.single (inclMatrix _ inl) 1) (untwistedDescentPair j).colsMinus g
      c.out
  let η : FormTuples j := .toLp 2 fun b ↦ if b.1 = i then θ b.2 else 0
  have h_slice (i' : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) :
      ∑ c : D.SecondFactorClasses,
        gramForm (cartanProduct (splittingV j ϑ).ε 1 (firstFactor j ϑ i' h) (η (i', c)))
          (Ξ (U.block (splittingV j ϑ).ε (h, c.out) * (glueLattice j ϑ i').point)) = 0 := by
    by_cases hi : i' = i
    · simp only [η, ite_eq_left hi]
      exact sum_slice_eq_zero_of_mem_falseLiftsAt j ϑ hΞ (glueLattice j ϑ i') h _ _ _ g
    · simp [η, hi]
  refine star_eq_zero.1 ?_
  calc star (thetaKernelPairing j (fun c ↦ (glue j ϑ).adjoint Ξ (i, c)) g)
      = ∑ c, inner ℂ (θ c) ((glue j ϑ).adjoint Ξ (i, c)) := by
        -- The kernel is linear in its polynomial; expand both sides in the basis of weight `μ⁻`.
        simp [θ, thetaKernelPairing, kernelVector, inner, letterPoly, toPoly,
          linearCombination_apply, ← modKernelBilin_apply, Matrix.mulVec, dotProduct]
        rfl
    _ = ∑ i', ∑ c, inner ℂ (η (i', c)) ((glue j ϑ).adjoint Ξ (i', c)) := by
        rw [Fintype.sum_eq_single i (by simp +contextual [η])]
        simp [η]
    _ = inner ℂ η ((glue j ϑ).adjoint Ξ) := by
        rw [PiLp.inner_apply, sum_prod_type (α₂ := D.SecondFactorClasses)]
    _ = 0 := by
        rw [inner_adjoint_glue]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i' _ ↦ ?_)
        simp only [classSum, finsum_eq_sum_of_fintype]
        rw [sum_comm]
        refine Finset.sum_eq_zero fun h _ ↦ ?_
        rw [← smul_sum, h_slice, smul_zero]

/-! ### The map `Θ°`, the seesaw identity and the false lifts -/

/-- The number `c°_i = M ^ l₁ c_𝗀 #J̄¹ c″` of the choice `i`, with `c_𝗀` the scalar of the lattice,
`J̄¹` the group `congruenceGroup` and `c″ = firstFactorScale j`. It does not depend on the twist. -/
def glueFactor (i : ChoiceIndex j) : ℂ :=
  D.M ^ (splittingV j 1).denominatorExponent * (glueLattice j 1 i).weilScalar *
    Nat.card (splittingV j 1).congruenceGroup * firstFactorScale j

lemma glueFactor_ne_zero (i : ChoiceIndex j) : glueFactor j i ≠ 0 := by
  simp [glueFactor, DividedLattice.weilScalar, NeZero.ne, firstFactorScale_ne_zero]

/-- Let `y` be a good form on `W_j` and `ζ` a tuple of forms on `V°`. Take the inner product of `ζ`
with the adjoint of the gluing map `glue j ϑ` at the theta lift of `y`, and multiply it by
`twistFactor j ϑ`, the scalar that carries the dependence of the series `firstFactorPairing` on the
twist `ϑ`. The result is the sum over the choices `i` of the number `glueFactor j i` times the
integral over `U(W_j)` modulo rational points of `y`, the function `choiceFn j i` and the pairing of
the copy `i` of `ζ` with the theta kernel of `W_j, V°`. -/
lemma twistFactor_mul_inner_adjoint_glue (y : D.goodForms (D.spaceW j)) (ζ : FormTuples j) :
    twistFactor j ϑ * inner ℂ ζ ((glue j ϑ).adjoint (D.goodLift ϑ j y)) =
      ∑ i : ChoiceIndex j, glueFactor j i *
        ∫ g : G D.E (D.signsW j), (y : G D.E (D.signsW j) → ℂ) g * choiceFn j i g *
          thetaKernelPairing j (fun c : D.SecondFactorClasses ↦ ζ (i, c)) g
            ∂(D.spaceW j).quotMeasure := by
  rw [inner_adjoint_glue_goodLift_eq_sum_integral, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, glueFactor, mul_assoc _ (firstFactorScale j),
    ← integral_const_mul (firstFactorScale j),
    ← integral_const_mul (twistFactor j ϑ)]
  refine congrArg _ (integral_congr_ae (.of_forall fun g ↦ ?_))
  have h_series : twistFactor j ϑ * firstFactorPairing j ϑ i g = firstFactorScale j * choiceFn j i
    g :=
    twistFactor_mul_firstFactorPairing j ϑ i g
  linear_combination
    (y : G D.E (D.signsW j) → ℂ) g * thetaKernelPairing j (fun c ↦ ζ (i, c)) g * h_series

/-- The map `Θ°` from the good forms on `W_j` to tuples of forms on `V°` whose copy `i` is
`c°_i ∫ y (g) 𝖥_i (g) θ° (g, ·) dg` (`inner_periodLift`). It is defined as `c′_1 glue_1* Θ_{j,1}`,
the left side of the seesaw identity at the trivial twist. -/
def periodLift : D.goodForms (D.spaceW j) →ₗ[ℂ] FormTuples j :=
  twistFactor j 1 • (glue j 1).adjoint ∘ₗ D.goodLift (1 : D.Twist) j

/-- The product of `Θ° y` with a tuple `ζ` is the sum over the choices `i` of `c°_i` times the
integral of `y 𝖥_i` against the pairing of `θ° (g, ·)` with the copy `i` of `ζ`. -/
lemma inner_periodLift (y : D.goodForms (D.spaceW j)) (ζ : FormTuples j) :
    inner ℂ ζ (periodLift j y) = ∑ i : ChoiceIndex j, glueFactor j i *
      ∫ g : G D.E (D.signsW j), (y : G D.E (D.signsW j) → ℂ) g * choiceFn j i g *
        thetaKernelPairing j (fun c : D.SecondFactorClasses ↦ ζ (i, c)) g
          ∂(D.spaceW j).quotMeasure := by
  simpa [periodLift] using twistFactor_mul_inner_adjoint_glue j 1 y ζ

/-- The seesaw identity `c′_ϑ glue_ϑ* Θ_{j,ϑ} = Θ°`: the number `twistFactor j ϑ` times the
composite of the lift `goodLift` with the adjoint of the gluing map `glue` is the map
`periodLift`, which does not depend on the twist. -/
theorem twistFactor_smul_adjoint_glue_comp :
    twistFactor j ϑ • (glue j ϑ).adjoint ∘ₗ D.goodLift ϑ j = periodLift j := by
  refine ext fun y ↦ ext_inner_left ℂ fun ζ ↦ ?_
  simpa [inner_periodLift, inner_smul_right] using twistFactor_mul_inner_adjoint_glue j ϑ y ζ

/-- For a good form `y` on `W_j`, the glued form `glue j ϑ (periodLift j y)` is orthogonal to the
false lifts at every split place off the level: the forms in the image of `e₀` that are killed by
the Hecke polynomial operator and are orthogonal to the lifts. -/
theorem isOrthogonalToFalseLifts_glue_periodLift (y : D.goodForms (D.spaceW j)) :
    IsOrthogonalToFalseLifts (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).rangeᗮ
      (glue j ϑ (periodLift j y)) := by
  intro w hw hS φ hφ
  -- `⟨φ, glue Θ° y⟩ = ⟨glue* φ, Θ° y⟩` is an integral against the products of the period of `φ`
  -- with the kernels `θ° (g, ·)`, and these vanish.
  rw [← adjoint_inner_left, inner_periodLift]
  simp [thetaKernelPairing_adjoint_glue_eq_zero j ϑ hφ]

/-! ### Injectivity of `Θ°` -/

/-- The map `periodLift j` from good forms on `W_j` to tuples of forms on `V°` is injective. -/
theorem periodLift_injective : Function.Injective (periodLift j) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦
    eq_zero_of_integral_choiceFn_thetaKernelPairing y fun i ζ ↦ ?_
  -- Test `Θ° y = 0` against the tuple that is `ζ` in the copy `i` and zero elsewhere.
  let η : FormTuples j := .toLp 2 fun b : ChoiceIndex j × D.SecondFactorClasses ↦
    if b.1 = i then ζ b.2 else 0
  have h_test := inner_periodLift j y η
  -- The copies other than `i` contribute nothing.
  rw [hy, inner_zero_right, Fintype.sum_eq_single i fun i' hi' ↦ by
    simp [η, hi', thetaKernelPairing, ← modKernelBilin_apply]] at h_test
  -- What is left is `c°_i` times the integral to be shown `0`.
  simpa [η, glueFactor_ne_zero] using h_test.symm

/-- The number `twistFactor j ϑ` is not `0`, since `Θ° = periodLift j` is injective and there is a
nonzero good form. -/
theorem twistFactor_ne_zero : twistFactor j ϑ ≠ 0 := by
  intro h_zero
  have h_lift : periodLift j = 0 := by simp [← twistFactor_smul_adjoint_glue_comp j ϑ, h_zero]
  exact D.finrank_targetForms_ne_zero <| (D.targetDim_eq_finrank_goodForms_spaceW j).trans <|
    finrank_zero_iff_forall_zero.2 fun y ↦ periodLift_injective j (by simp [h_lift])

end New.Rows

end

end GrhPort2

-- New.Derivatives.Sharpness.OneCurve
section GrhPort3

/-!
# Derivatives of integral expansions

* `New.exists_monomial_max_norm_coeff`: among the integral series in the `f i`, times a fixed
  series, a monomial of degree at most `|α|` has the largest coefficient at `α`.
* `New.CMLattice.katz_divisibility_limit`: for every `n` some `g ∈ 𝒪[[y]]` has `v(g⁽ⁿ⁾(0)) ≤ γ_p n`,
  where `γ_p = 1 / (p - 1) - ρ_p`.

The least valuation of `g⁽ⁿ⁾(0)` is superadditive in `n`, by the integrality of the group law, and
the formal parameter bounds it when `n` is a power of `q_p`. We work with absolute values, so that
least valuations become greatest norms and sums become products.

## Notation

* `d` is a prime congruent to `7` mod `8` (`PrimeSevenModEight d`), and a ring homomorphism
  `ιₚ : ℂ →+* ℂ_[p]` is fixed (`PadicPlace p`).
* `C : CMLattice d` is a lattice `Λ` stable under the integers of `ℚ(√-d)`, with a point `t` of
  order two modulo `Λ` and a square root `a₁` of `12 ℘(t)`.
* `y = taylorVia ιₚ C.translatedY` is the Taylor series at `0` of
  `(℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`, carried to `ℂ_p` by the chosen map `ιₚ : ℂ →+* ℂ_[p]`.
* `C.integralSeriesRing` is `𝒪[[y]]`, the power series in `y` over the valuation ring `𝒪` of `ℂ_p`.
* `primeNorm d p` is `q_p`, the norm of a prime of `ℚ(√-d)` above `p`, and `varpiValuation d p` is
  `ρ_p = 1 / (e (q_p - 1))`, with `e` the ramification index; `gammaPrime d p` is the rate
  `γ_p = 1 / (p - 1) - ρ_p`.

## Relation to the literature

At inert primes the rate `γ_p` is that of Katz, Divisibilities, congruences, and Cartier duality.
-/

section LargestCoefficient

open Finset MvPowerSeries IsUltrametricDist Finsupp

namespace New

variable {p : ℕ} [Fact p.Prime] {I X : Type} [Fintype X]

/-- Let the `f i` be finitely many series over `ℂ_p` without constant term (`HasSubst f`), and let
`s` be a series. There is a monomial `∏ f i ^ m i` with `|m| ≤ |α|` such that the coefficient at `α`
of `(∏ f i ^ m i) * s` is at least as large in norm as that of `G(f) * s`, for every series `G` over
the valuation ring of `ℂ_p`; `seriesToCp G` is `G` read over `ℂ_p`. -/
lemma exists_monomial_max_norm_coeff [Fintype I] {f : I → MvPowerSeries X ℂ_[p]} (hf : HasSubst f)
    (s : MvPowerSeries X ℂ_[p]) (α : X →₀ ℕ) :
    ∃ m : I →₀ ℕ, m.degree ≤ α.degree ∧ ∀ G : MvPowerSeries I (valRingCp p),
      ‖coeff α ((seriesToCp G).subst f * s)‖ ≤ ‖coeff α ((∏ i : I, f i ^ m i) * s)‖ := by
  -- Only the monomials of degree at most `|α|` contribute to the coefficient at `α`. Take the one
  -- with the largest contribution; integral combinations are no larger (ultrametric inequality).
  let a (d : I →₀ ℕ) : ℂ_[p] := coeff α ((∏ i : I, f i ^ d i) * s)
  obtain ⟨m, hm_deg, hm_max⟩ : ∃ m ∈ {d : I →₀ ℕ | d.degree ≤ α.degree},
      ∀ d ∈ {d : I →₀ ℕ | d.degree ≤ α.degree}, ‖a d‖ ≤ ‖a m‖ :=
    Set.exists_max_image _ _ (finite_of_degree_le _) ⟨0, by simp⟩
  refine ⟨m, hm_deg, fun G ↦ ?_⟩
  have h_trunc (x : MvPowerSeries X ℂ_[p]) :
      (truncTotal (α.degree + 1) x * truncTotal (α.degree + 1) s).coeff α = coeff α (x * s) :=
    coeff_truncTotal_mul_truncTotal_eq_coeff_mul x s α.degree.lt_add_one
  -- As the `f i` have no constant term, `G` may be cut down to its terms of degree `≤ |α|`.
  have h_sum : coeff α ((seriesToCp G).subst f * s) =
      ∑ d ∈ (finite_of_degree_lt (α.degree + 1)).toFinset, coeff d (seriesToCp G) * a d := by
    rw [← h_trunc, truncTotal_subst_eq_truncTotal_truncTotal_subst
      fun i ↦ (hf.const_coeff i).eq_zero, h_trunc]
    simp [a, subst_coe, truncTotal, truncFinset, Finset.sum_mul, MvPolynomial.aeval_monomial,
      Finsupp.prod_pow, ← Algebra.smul_def]
  rw [h_sum]
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun d hd ↦ ?_
  have hd_deg : d.degree ≤ α.degree := by simpa [Nat.lt_succ_iff] using hd
  have h_coeff : ‖coeff d (seriesToCp G)‖ ≤ 1 := (coeff d G).property
  simpa only [one_mul] using norm_mul_le_of_le h_coeff (hm_max d hd_deg)

end New

end LargestCoefficient

open Nat PowerSeries

namespace New

/-- Let `0 < b ≤ 1`, and let `c` be a submultiplicative sequence in `[0, 1]` with `c 0 = 1`. If
`b ^ q ≤ c q` for arbitrarily large `q`, then `b ^ n ≤ c n` for all `n` (a form of Fekete's
lemma). -/
lemma pow_le_of_submultiplicative {c : ℕ → ℝ} {b : ℝ} (hb_pos : 0 < b) (hb_le : b ≤ 1)
    (hc_zero : c 0 = 1) (hc_nonneg : ∀ n : ℕ, 0 ≤ c n) (hc_le : ∀ n : ℕ, c n ≤ 1)
    (hc_add : ∀ m n : ℕ, c (m + n) ≤ c m * c n) (h_large : ∀ M : ℕ, ∃ q ≥ M, b ^ q ≤ c q)
    (n : ℕ) : b ^ n ≤ c n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp [hc_zero]
  have hc_mul (k : ℕ) : c (n * k) ≤ c n ^ k := by
    induction k with
    | zero => simp [hc_zero]
    | succ k ih => grw [mul_add_one, hc_add, pow_succ, mul_le_mul_of_nonneg_right ih (hc_nonneg n)]
  -- Write `q = n * (q / n) + q % n`.
  have h_div (q : ℕ) (hq : b ^ q ≤ c q) : b ^ n * (b ^ n) ^ (q / n) ≤ c n ^ (q / n) :=
    calc b ^ n * (b ^ n) ^ (q / n) = b ^ (n * (q / n + 1)) := by ring
      _ ≤ b ^ q := pow_le_pow_of_le_one hb_pos.le hb_le (Nat.lt_mul_div_succ q hn).le
      _ ≤ c (n * (q / n) + q % n) := by rwa [Nat.div_add_mod]
      _ ≤ c (n * (q / n)) * c (q % n) := hc_add _ _
      _ ≤ c (n * (q / n)) := mul_le_of_le_one_right (hc_nonneg _) (hc_le _)
      _ ≤ c n ^ (q / n) := hc_mul _
  -- If `c n / b ^ n` were less than `1`, its powers would fall below `b ^ n` as `q → ∞`.
  by_contra! h_lt
  have hbn : 0 < b ^ n := pow_pos hb_pos n
  have h_ratio : c n / b ^ n < 1 := (div_lt_one hbn).2 h_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hbn h_ratio
  obtain ⟨q, hq_ge, hq⟩ := h_large (k * n)
  refine hk.not_ge ?_
  calc b ^ n ≤ (c n / b ^ n) ^ (q / n) := by
        rw [div_pow, le_div_iff₀ (pow_pos hbn _)]
        exact h_div q hq
    _ ≤ (c n / b ^ n) ^ k := pow_le_pow_of_le_one (div_nonneg (hc_nonneg n) hbn.le) h_ratio.le
        ((Nat.le_div_iff_mul_le hn).2 hq_ge)

variable {p : ℕ} [Fact p.Prime]

/-- Legendre's bound `v((n + 1)!) ≤ n / (p - 1)`, for the norm of `ℂ_p`. -/
lemma rpow_pow_le_norm_factorial_succ (n : ℕ) :
    ((p : ℝ) ^ (-(1 / (p - 1)) : ℝ)) ^ n ≤ ‖((n + 1)! : ℂ_[p])‖ := by
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have h_legendre : ((p : ℝ) - 1) * padicValNat p (n + 1)! ≤ n := by
    rw [← Nat.cast_pred (Fact.out : p.Prime).pos, Nat.padicValNat_def]
    exact mod_cast Nat.le_of_lt_succ
      (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p n.succ_ne_zero)
  calc ((p : ℝ) ^ (-(1 / (p - 1)) : ℝ)) ^ n = (p : ℝ) ^ (-(n / (p - 1)) : ℝ) := by
        rw [← Real.rpow_mul_natCast (by positivity), neg_mul, one_div_mul_eq_div]
    _ ≤ (p : ℝ) ^ (-(padicValNat p (n + 1)! : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp.le
      (neg_le_neg ((le_div_iff₀' (sub_pos.2 hp)).2 h_legendre))
    _ = ‖((n + 1)! : ℂ_[p])‖ := by
        simp [norm_natCast_eq_inv_pow_padicValNat, factorial_ne_zero, Real.rpow_neg]

/-- Differentiating `g(z₀ + z₁)` `m` times in `z₀` and `n` times in `z₁` at `0` gives
`g⁽ᵐ⁺ⁿ⁾(0)`. Here `linearSeries ![1, 1]` is the linear form `z₀ + z₁`. -/
lemma factorial_mul_coeff_subst_add (g : ℂ_[p]⟦X⟧) (m n : ℕ) :
    m ! * n ! * MvPowerSeries.coeff (.single 0 m + .single 1 n) (g.subst (linearSeries ![1, 1])) =
      (m + n)! * coeff (m + n) g := by
  simp [coeff_subst_linearSeries, factorial_ne_zero, mul_div_cancel₀]

/-- The coefficient of `z₀ ^ m z₁ ^ n` in `g(z₀) h(z₁)` is the product of the `m`-th coefficient
of `g` and the `n`-th coefficient of `h`. Here `linearSeries ![1, 0]` and `linearSeries ![0, 1]` are
the linear forms `z₀` and `z₁`. -/
lemma coeff_subst_mul_subst (g h : ℂ_[p]⟦X⟧) (m n : ℕ) :
    MvPowerSeries.coeff (.single 0 m + .single 1 n)
      (g.subst (linearSeries ![1, 0]) * h.subst (linearSeries ![0, 1])) =
      coeff m g * coeff n h := by
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (.single 0 m, .single 1 n) (by simp)]
  · simp [coeff_subst_linearSeries, factorial_ne_zero]
  · -- In any other term `z₁` occurs in the first factor or `z₀` in the second.
    rintro ⟨a, b⟩ h_mem h_ne
    have h_add : a 0 + b 0 = m ∧ a 1 + b 1 = n := by simpa [Finsupp.ext_iff] using h_mem
    have h_not : ¬(a 0 = m ∧ a 1 = 0 ∧ b 0 = 0 ∧ b 1 = n) := by simpa [Finsupp.ext_iff] using h_ne
    obtain ha | hb : a 1 ≠ 0 ∨ b 0 ≠ 0 := by omega
    · simp [coeff_subst_linearSeries, ha]
    · simp [coeff_subst_linearSeries, hb]

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p]

/-- The greatest norm of `g⁽ⁿ⁾(0) = n! · coeff n g` for `g` in `𝒪[[y]] = C.integralSeriesRing`; it
is `p ^ (-v)` for the least valuation `v` of these derivatives. -/
noncomputable def maxDerivNorm (n : ℕ) : ℝ :=
  sSup ((fun g : ℂ_[p]⟦X⟧ ↦ ‖n ! * coeff n g‖) '' C.integralSeriesRing)

/-- Among the `g` in `C.integralSeriesRing`, the power series in `y` over the valuation ring of
`ℂ_p`, the greatest norm of `g⁽ⁿ⁾(0) = n! · coeff n g` is attained by a power of `y`. -/
lemma exists_isGreatest_norm_deriv (n : ℕ) : ∃ i : ℕ, IsGreatest
    ((fun g : ℂ_[p]⟦X⟧ ↦ ‖n ! * coeff n g‖) '' C.integralSeriesRing)
    ‖n ! * coeff n (taylorVia ιₚ C.translatedY ^ i)‖ := by
  obtain ⟨i, h_max⟩ : ∃ i : ℕ, ∀ g ∈ C.integralSeriesRing,
      ‖coeff n g‖ ≤ ‖coeff n (taylorVia ιₚ C.translatedY ^ i)‖ := by
    have hy : HasSubst (taylorVia ιₚ C.translatedY) := .of_constantCoeff_zero' (by simp)
    obtain ⟨e, -, he⟩ := exists_monomial_max_norm_coeff hy.const 1 (.single () n)
    refine ⟨e (), fun g hg ↦ ?_⟩
    obtain ⟨G, rfl⟩ := C.mem_integralSeriesRing.1 hg
    simpa [PowerSeries.subst, PowerSeries.coeff] using he G
  refine ⟨i, Set.mem_image_of_mem _ (pow_mem C.isSeriesGenerator_translatedY.generator_mem i),
    Set.forall_mem_image.2 fun g hg ↦ ?_⟩
  simpa [norm_mul] using mul_le_mul_of_nonneg_left (h_max g hg) (norm_nonneg _)

/-- The greatest norm `C.maxDerivNorm n` of `g⁽ⁿ⁾(0) = n! · coeff n g` is attained by some `g` in
`𝒪[[y]] = C.integralSeriesRing`. -/
lemma exists_norm_deriv_eq_maxDerivNorm (n : ℕ) :
    ∃ g ∈ C.integralSeriesRing, ‖n ! * coeff n g‖ = C.maxDerivNorm (p := p) n :=
  (C.exists_isGreatest_norm_deriv n).elim fun _i hi ↦ hi.csSup_mem

variable {C} in
/-- For `g` in `𝒪[[y]] = C.integralSeriesRing`, the norm of `g⁽ⁿ⁾(0) = n! · coeff n g` is at most
`C.maxDerivNorm n`. -/
lemma norm_deriv_le_maxDerivNorm {g : ℂ_[p]⟦X⟧} (hg : g ∈ C.integralSeriesRing) (n : ℕ) :
    ‖n ! * coeff n g‖ ≤ C.maxDerivNorm n :=
  (C.exists_isGreatest_norm_deriv n).elim fun _i hi ↦
    le_csSup hi.bddAbove (Set.mem_image_of_mem _ hg)

lemma maxDerivNorm_nonneg (n : ℕ) : 0 ≤ C.maxDerivNorm (p := p) n :=
  (norm_nonneg _).trans (norm_deriv_le_maxDerivNorm (zero_mem C.integralSeriesRing) n)

variable [PrimeSevenModEight d]

variable {C} in
/-- If `g` lies in `C.integralSeriesRing`, the power series in `y` over the valuation ring of `ℂ_p`,
then `g⁽ⁿ⁾(0) = n! · coeff n g` has norm at most `1`, as this ring is stable under
differentiation. -/
lemma norm_deriv_le_one {g : ℂ_[p]⟦X⟧} (hg : g ∈ C.integralSeriesRing) (n : ℕ) :
    ‖n ! * coeff n g‖ ≤ 1 := by
  induction n generalizing g with
  | zero =>
    simpa using (C.isSeriesGenerator_translatedY.norm_constantCoeff_le_one_and_norm_coeff_one_le_one
      hg).1
  | succ n ih =>
    have h_deriv : ((n + 1)! : ℂ_[p]) * coeff (n + 1) g = n ! * coeff n (d⁄dX g) := by
      simp [coeff_derivative, factorial_succ, mul_assoc, mul_comm]
    simpa [h_deriv] using ih (C.derivative_mem_integralSeriesRing hg)

lemma maxDerivNorm_le_one (n : ℕ) : C.maxDerivNorm (p := p) n ≤ 1 :=
  (C.exists_norm_deriv_eq_maxDerivNorm n).elim fun _g ⟨hg, h_eq⟩ ↦
    h_eq.ge.trans (norm_deriv_le_one hg n)

/-- The greatest norm `C.maxDerivNorm 0` of `g(0)`, for `g` in `𝒪[[y]] = C.integralSeriesRing`, is
`1`, attained by the series `1`. -/
lemma maxDerivNorm_zero : C.maxDerivNorm (p := p) 0 = 1 :=
  (C.maxDerivNorm_le_one 0).antisymm (by simpa using norm_deriv_le_maxDerivNorm (one_mem _) 0)

omit [PrimeSevenModEight d] in
/-- Let `μ_i z = linearSeries (μ i)` be the linear form with coefficients `μ i`. For some monomial
`∏ y(μ_i z) ^ e i`, the norm of its coefficient at `α` bounds that of every element of
`C.multiSeriesRing μ`, the ring of power series in the `y(μ_i z)` over the valuation ring of
`ℂ_p`. -/
lemma exists_norm_coeff_le_norm_coeff_prod_pow {I σ : Type} [Fintype I] [Fintype σ]
    (μ : I → σ → ℂ_[p]) (α : σ →₀ ℕ) : ∃ e : I → ℕ, ∀ g ∈ C.multiSeriesRing μ,
    ‖MvPowerSeries.coeff α g‖ ≤ ‖MvPowerSeries.coeff α
      (∏ i : I, (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i)) ^ e i)‖ := by
  obtain ⟨e, -, he⟩ := exists_monomial_max_norm_coeff (C.hasSubst_translatedY_subst μ) 1 α
  refine ⟨e, fun g hg ↦ ?_⟩
  obtain ⟨G, rfl⟩ := C.mem_multiSeriesRing_iff.1 hg
  simpa only [mul_one] using he G

/-- Substituting `linearSeries ![1, 1]` replaces `z` by `z₀ + z₁`. The coefficient of
`z₀ ^ m z₁ ^ n` in `y(z₀ + z₁) ^ j` has norm at most that of `coeff m (y ^ a) * coeff n (y ^ b)` for
some `a` and `b`. -/
lemma exists_norm_coeff_subst_add_le (j m n : ℕ) : ∃ a b : ℕ,
    ‖MvPowerSeries.coeff (.single 0 m + .single 1 n)
      ((taylorVia ιₚ C.translatedY ^ j).subst (linearSeries ![(1 : ℂ_[p]), 1]))‖ ≤
      ‖coeff m (taylorVia ιₚ C.translatedY ^ a) * coeff n (taylorVia ιₚ C.translatedY ^ b)‖ := by
  set y : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedY
  have h_mem : (y ^ j).subst (linearSeries ![(1 : ℂ_[p]), 1]) ∈ C.multiSeriesRing
      ![![1, 0], ![0, 1]] := by
    rw [subst_pow (by simp), show (![1, 1] : Fin 2 → ℂ_[p]) = 1 by simp [funext_iff]]
    exact pow_mem C.translatedY_add_mem_multiSeriesRing j
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → ℕ, ∀ g ∈ C.multiSeriesRing ![![1, 0], ![0, 1]],
      ‖MvPowerSeries.coeff (.single 0 m + .single 1 n) g‖ ≤
        ‖MvPowerSeries.coeff (.single 0 m + .single 1 n) (∏ i : Fin 2,
          y.subst (linearSeries (![![(1 : ℂ_[p]), 0], ![0, 1]] i)) ^ e i)‖ :=
    C.exists_norm_coeff_le_norm_coeff_prod_pow _ _
  refine ⟨e 0, e 1, (he _ h_mem).trans_eq ?_⟩
  simp [Fin.prod_univ_two, ← subst_pow, coeff_subst_mul_subst]

/-- The greatest norm `C.maxDerivNorm n` of `g⁽ⁿ⁾(0)`, for `g` a power series in `y` over the
valuation ring of `ℂ_p`, is submultiplicative in `n`: the least valuation is superadditive. -/
lemma maxDerivNorm_add_le (m n : ℕ) :
    C.maxDerivNorm (p := p) (m + n) ≤ C.maxDerivNorm (p := p) m * C.maxDerivNorm (p := p) n := by
  -- Differentiate `y(z₀ + z₁) ^ j`, an integral series in `y(z₀)` and `y(z₁)`, `m` times in `z₀`
  -- and `n` times in `z₁`.
  let y : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedY
  have hy : y ∈ C.integralSeriesRing := C.isSeriesGenerator_translatedY.generator_mem
  obtain ⟨j, hj⟩ := C.exists_isGreatest_norm_deriv (p := p) (m + n)
  obtain ⟨a, b, h_coeff⟩ := C.exists_norm_coeff_subst_add_le (p := p) j m n
  calc C.maxDerivNorm (m + n) = ‖(m + n)! * coeff (m + n) (y ^ j)‖ := hj.csSup_eq
    _ = ‖(m ! * n ! : ℂ_[p])‖ * ‖MvPowerSeries.coeff (.single 0 m + .single 1 n)
          ((y ^ j).subst (linearSeries ![(1 : ℂ_[p]), 1]))‖ := by
      rw [← factorial_mul_coeff_subst_add, norm_mul]
    _ ≤ ‖(m ! * n ! : ℂ_[p])‖ * ‖coeff m (y ^ a) * coeff n (y ^ b)‖ := by gcongr
    _ = ‖m ! * coeff m (y ^ a)‖ * ‖n ! * coeff n (y ^ b)‖ := by simp [mul_mul_mul_comm]
    _ ≤ C.maxDerivNorm m * C.maxDerivNorm n :=
      mul_le_mul (norm_deriv_le_maxDerivNorm (pow_mem hy a) m)
        (norm_deriv_le_maxDerivNorm (pow_mem hy b) n) (norm_nonneg _) (C.maxDerivNorm_nonneg m)

/-- Let `π_p` be `√-d` if `p = d` and `p` otherwise, and let `piPrimeInt d` be its image under the
map `ιₚ : ℂ →+* ℂ_[p]` of `PadicPlace p`, an integer of norm less than `1`. An integer of `ℂ_p`
that is `1` modulo `piPrimeInt d` has norm `1`. -/
lemma norm_eq_one_of_piPrimeInt_dvd_sub_one {x : valRingCp p} (hx : piPrimeInt d ∣ x - 1) :
    ‖(x : ℂ_[p])‖ = 1 := by
  obtain ⟨c, hc⟩ := hx
  set a : ℂ_[p] := ((piPrimeInt d * c : valRingCp p) : ℂ_[p]) with ha
  have h_small : ‖a‖ < ‖(1 : ℂ_[p])‖ := by
    rw [ha, Subring.coe_mul, norm_mul, norm_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) c.property).trans_lt (norm_piPrime_lt_one d)
  calc ‖(x : ℂ_[p])‖ = ‖a + 1‖ := by rw [eq_add_of_sub_eq hc, Subring.coe_add, Subring.coe_one]
    _ = max ‖a‖ ‖(1 : ℂ_[p])‖ := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_small.ne
    _ = 1 := by rw [max_eq_right h_small.le, norm_one]

/-- Let `q = primeNorm d p` be the norm of a prime of `ℚ(√-d)` above `p`. If `n + 1` is a power of
`q`, then the coefficient of `z ^ (n + 1)` in `C.formalParam`, the part of `y` in degrees `≡ 1` mod
`q - 1`, has valuation `-n ρ_p`. -/
lemma norm_coeff_formalParam_of_eq_primeNorm_pow {n j : ℕ} (hn : n + 1 = primeNorm d p ^ j) :
    ‖coeff (n + 1) C.formalParam‖ = ((p : ℝ) ^ varpiValuation d p) ^ n := by
  -- Take `ϖ` of valuation `ρ_p`. The series `Y(z) = C.formalParam(ϖ z) / ϖ` is integral, and its
  -- coefficient of `z ^ (n + 1)` is `1` modulo `piPrimeInt d`, which has norm less than `1`.
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ϖ, Y, hϖ, h_scale, -, h_coeff⟩ := C.exists_scaled_formalParam
  have h_dvd : piPrimeInt d ∣ coeff (n + 1) Y - 1 := by
    simpa only [ite_eq_left (⟨j, hn⟩ : ∃ i : ℕ, n + 1 = primeNorm d p ^ i)] using h_coeff (n + 1)
  have h_eq : ϖ ^ (n + 1) * coeff (n + 1) C.formalParam = ϖ * (coeff (n + 1) Y : valRingCp p) := by
    rw [← coeff_rescale, h_scale, coeff_smul, coeff_seriesToCp, smul_eq_mul]
  have h_norm : ‖ϖ‖ * (‖ϖ‖ ^ n * ‖coeff (n + 1) C.formalParam‖) = ‖ϖ‖ * 1 := by
    rw [← norm_eq_one_of_piPrimeInt_dvd_sub_one h_dvd, ← norm_mul ϖ, ← h_eq, norm_mul, norm_pow]
    ring
  calc ‖coeff (n + 1) C.formalParam‖ = (‖ϖ‖ ^ n)⁻¹ := eq_inv_of_mul_eq_one_right
        (mul_left_cancel₀ (hϖ.trans_ne (Real.rpow_pos_of_pos hp _).ne') h_norm)
    _ = ((p : ℝ) ^ varpiValuation d p) ^ n := by rw [hϖ, Real.rpow_neg hp.le, inv_pow, inv_inv]

/-- Let `q = primeNorm d p` be the norm of a prime of `ℚ(√-d)` above `p`. If `n + 1` is a power of
`q`, then the greatest norm `C.maxDerivNorm (n + 1)` of `g⁽ⁿ⁺¹⁾(0)`, for `g` a power series in `y`
over the valuation ring of `ℂ_p`, is at least `p ^ (-n γ_p)`. -/
lemma pow_le_maxDerivNorm_of_eq_primeNorm_pow {n j : ℕ} (hn : n + 1 = primeNorm d p ^ j) :
    ((p : ℝ) ^ (-gammaPrime d p)) ^ n ≤ C.maxDerivNorm (p := p) (n + 1) := by
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  calc ((p : ℝ) ^ (-gammaPrime d p)) ^ n
      = ((p : ℝ) ^ (-(1 / (p - 1)) : ℝ)) ^ n * ((p : ℝ) ^ varpiValuation d p) ^ n := by
        rw [← mul_pow, ← Real.rpow_add hp, neg_add_eq_sub, gammaPrime, neg_sub]
    _ ≤ ‖(n + 1)! * coeff (n + 1) C.formalParam‖ := by
        grw [norm_mul, C.norm_coeff_formalParam_of_eq_primeNorm_pow hn,
          rpow_pow_le_norm_factorial_succ]
    _ ≤ C.maxDerivNorm (n + 1) :=
        norm_deriv_le_maxDerivNorm C.isSeriesGenerator_formalParam.generator_mem _

/-- The limit on Katz's divisibility of derivatives: no divisibility better than the rate `γ_p`
holds for all series.

For every `n` there is `f` in `C.integralSeriesRing`, the power series in `y` over the valuation
ring of `ℂ_p`, whose derivative `f⁽ⁿ⁾(0) = n! · coeff n f` has norm at least `p ^ (-n γ_p)`. -/
lemma katz_divisibility_limit (n : ℕ) : ∃ f ∈ C.integralSeriesRing (p := p),
    ((p : ℝ) ^ (-gammaPrime d p)) ^ n ≤ ‖n ! * coeff n f‖ := by
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  -- With `b = p ^ (-γ_p)`, the bound `b ^ q ≤ C.maxDerivNorm q` holds at the powers of
  -- `primeNorm d p`, and submultiplicativity carries it to every `n`.
  set b : ℝ := p ^ (-gammaPrime d p)
  have hb_pos : 0 < b := by positivity
  have hb_le : b ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hp.le (neg_nonpos.2 (gammaPrime_nonneg d p))
  have h_large (M : ℕ) : ∃ q ≥ M, b ^ q ≤ C.maxDerivNorm q := by
    have hM : M < primeNorm d p ^ M := Nat.lt_pow_self (one_lt_primeNorm d p)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 1 = primeNorm d p ^ M := Nat.exists_add_one_eq.2 hM.pos
    refine ⟨m + 1, hM.le.trans hm.ge, ?_⟩
    calc b ^ (m + 1) ≤ b ^ m := pow_le_pow_of_le_one hb_pos.le hb_le m.le_succ
      _ ≤ C.maxDerivNorm (m + 1) := C.pow_le_maxDerivNorm_of_eq_primeNorm_pow hm
  have h_le : b ^ n ≤ C.maxDerivNorm n :=
    pow_le_of_submultiplicative hb_pos hb_le C.maxDerivNorm_zero C.maxDerivNorm_nonneg
      C.maxDerivNorm_le_one C.maxDerivNorm_add_le h_large n
  obtain ⟨f, hf, h_eq⟩ : ∃ f ∈ C.integralSeriesRing (p := p),
      ‖n ! * coeff n f‖ = C.maxDerivNorm n := C.exists_norm_deriv_eq_maxDerivNorm n
  exact ⟨f, hf, h_le.trans h_eq.ge⟩

end CMLattice

end New

end GrhPort3

-- New.Derivatives.Sharpness.LeastValuation
section GrhPort4

/-!
# Least valuations of coefficients of theta products

The file bounds the least valuation `val_n(ν)` of a coefficient of degree `ν` in a product
`∏ (H_c Θ)(z_c)` over `n` copies of the variables.

The imported notions used in the statements are:

* `CMLattice d`: a lattice in `ℂ`, with a marked point `t` of order two and normalized at `t`, that
  is stable under the ring of integers of `ℚ(√-d)` if `d ≠ 0`. The results that need `d` to be a
  prime with `d ≡ 7 (mod 8)` assume `PrimeSevenModEight d`. Its function `C.θ` is the twisted
  translate by `t` of the sigma function with value `1` at `0`, and `C.translatedY` is an affine
  combination of `℘'(z + t)` and `℘(z + t)`.
* `PadicPlace p`: a ring homomorphism `ιₚ : ℂ →+* ℂ_[p]`. By `taylorVia ιₚ f` is meant the Taylor
  series of `f` at `0` with `ιₚ` applied to the coefficients.
* `C.thetaProd μ m`: the series `Θ = ∏ θ(μ_j z) ^ m j`, where `θ` is the Taylor series of `C.θ`
  and the `μ_j` are linear forms over `ℂ_p`.
* `C.multiSeriesRing μ`: the ring of integral power series in the series `y(μ_j z)`, where `y` is
  the Taylor series of `C.translatedY`.
* `varpiValuation d p`: the number `ρ_p`, equal to `1 / (p - 1)`, `1 / (p² - 1)`, `1 / (2 p - 2)`
  when `p` is split, inert, ramified in `ℚ(√-d)`. A scaling of valuation at least `ρ_p` makes the
  series in `y` integral.
* `gammaPrime d p`: the rate `γ_p = 1 / (p - 1) - ρ_p`.

## Main definitions and results

* `New.CMLattice.LeastValLE`: the relation `val_n(ν) ≤ r` for the least valuation of a coefficient
  of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies of the variables.
* `New.CMLattice.LeastValLE.add`, `New.CMLattice.leastValLE_of_copySubst`: the two rules, for
  products and for integral substitutions.
* `New.CMLattice.scaledThetaProd`: the product `∏ Θ(δ_c z)` of scaled copies of `Θ`.
* `New.CMLattice.exists_scaledThetaProd_mem_mul_eq_one`: six scaled copies of `Θ` multiply to a unit
  of the ring of integral series in the `y(μ_j z)`.
* `New.CMLattice.leastValLE_of_unit_coefficients`, `New.CMLattice.leastValLE_zero_of_span`: two
  bounds for `val₆` in all degrees, when one form has unit coefficients and when integral
  combinations of the forms give the coordinates up to a unit.
-/

/-!
## Least valuations of coefficients of theta products

For suitable scales in `ℤ_p` whose squares add up to zero, the product of six scaled copies of `Θ`
is a unit of the ring of integral series in the `y(μ_j z)`.
-/

section LeastValuation

open MvPowerSeries Finset Nat

namespace New

section LowestTerm
variable {X R : Type} [CommRing R]

/-- `c z ^ m` is the lowest term of `f` for the weight `w`: in weight at most that of `m`, the
coefficients of `f` are those of the monomial `c z ^ m` (here `c = 0` is allowed). -/
def IsLowestTerm (w : X → ℕ) (f : MvPowerSeries X R) (m : X →₀ ℕ) (c : R) : Prop :=
  ∀ d : X →₀ ℕ, d.weight w ≤ m.weight w → coeff d f = (monomial m c).coeff d

/-- The lowest term of a product is the product of the lowest terms: if `f` has lowest term
`c * z ^ D` and `g` has lowest term `d * z ^ D'` for the weights `w`, then `f * g` has lowest term
`(c * d) * z ^ (D + D')`. -/
lemma IsLowestTerm.mul {w : X → ℕ} {f g : MvPowerSeries X R} {D D' : X →₀ ℕ} {c d : R}
    (hf : IsLowestTerm w f D c) (hg : IsLowestTerm w g D' d) :
    IsLowestTerm w (f * g) (D + D') (c * d) := by
  classical
  intro e he
  -- Compare the coefficients of the two products at `e` term by term, over all `x + y = e`.
  rw [← monomial_mul_monomial, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ hxy ↦ ?_
  obtain rfl : x + y = e := mem_antidiagonal.1 hxy
  rw [map_add, map_add] at he
  by_cases hx : x.weight w ≤ D.weight w
  · by_cases hy : y.weight w ≤ D'.weight w
    · rw [hf x hx, hg y hy]
    · -- `y` is heavier than `D'`, so `x` is lighter than `D` and both first factors vanish.
      rw [hf x hx, coeff_monomial_ne (by grind : x ≠ D), zero_mul, zero_mul]
  · -- `x` is heavier than `D`, so `y` is lighter than `D'` and both second factors vanish.
    rw [hg y (by omega), coeff_monomial_ne (by grind : y ≠ D'), mul_zero, mul_zero]

end LowestTerm

/-- If each factor `f i` has lowest term `c i * z ^ α i` for the weights `w`, then the product of
the `f i` has lowest term `(∏ c i) * z ^ (∑ α i)`. -/
lemma IsLowestTerm.prod {X R ι : Type} [Fintype X] [CommRing R] {w : X → ℕ} {s : Finset ι}
    {f : ι → MvPowerSeries X R} {α : ι → X →₀ ℕ} {c : ι → R}
    (hf : ∀ i ∈ s, IsLowestTerm w (f i) (α i) (c i)) :
    IsLowestTerm w (∏ i ∈ s, f i) (∑ i ∈ s, α i) (∏ i ∈ s, c i) := by
  induction s using cons_induction with
  | empty => simp [IsLowestTerm]
  | cons i s hi ih =>
    simp only [prod_cons, sum_cons]
    exact (hf i (mem_cons_self i s)).mul (ih fun j hj ↦ hf j (mem_cons_of_mem hj))

/-- If `f` has lowest term `c * z ^ α`, then `f ^ k` has lowest term `c ^ k * z ^ (k • α)`. -/
lemma IsLowestTerm.pow {X R : Type} [Fintype X] [CommRing R] {w : X → ℕ} {f : MvPowerSeries X R}
    {α : X →₀ ℕ} {c : R} (hf : IsLowestTerm w f α c) (k : ℕ) :
    IsLowestTerm w (f ^ k) (k • α) (c ^ k) := by
  simpa using IsLowestTerm.prod (s := range k) fun _ _ ↦ hf

/-- The substitution `F ↦ F (∑ a_k z_k)` of a linear combination of copies `z_k` of the variables
`z`, with the same coefficients `a_k` for all variables. The copy `k` of the variable `x` is the
variable `(x, k)`. -/
noncomputable def copySubst {X K R : Type} [Fintype X] [Fintype K] [CommRing R] (a : K → R) :
    MvPowerSeries X R →ₐ[R] MvPowerSeries (X × K) R :=
  substAlgHom (a := fun x : X ↦ ∑ k : K, a k • MvPowerSeries.X (x, k))
    (hasSubst_of_constantCoeff_zero (by simp))

section copySubst
variable {X K R : Type} [Fintype X] [Fintype K] [CommRing R]

lemma hasSubst_sum_smul_X (a : K → R) :
    HasSubst fun x : X ↦ ∑ k : K, a k • (MvPowerSeries.X (x, k) : MvPowerSeries (X × K) R) :=
  hasSubst_of_constantCoeff_zero (by simp)

lemma copySubst_apply (a : K → R) (F : MvPowerSeries X R) :
    copySubst a F = F.subst fun x : X ↦ ∑ k : K, a k • MvPowerSeries.X (x, k) :=
  substAlgHom_apply _ F

/-- The chain rule: the derivative of `F (∑ a_l z_l)` in the `k`-th copy of the variable `x` is
`a_k` times `(∂_x F) (∑ a_l z_l)`. -/
lemma pderiv_copySubst (a : K → R) (F : MvPowerSeries X R) (x : X) (k : K) :
    pderiv (x, k) (copySubst a F) = a k • copySubst a (pderiv x F) := by
  classical
  have h_form (y : X) : pderiv (x, k) (∑ k' : K, a k' • MvPowerSeries.X (y, k')) =
      if y = x then a k • (1 : MvPowerSeries (X × K) R) else 0 := by
    simp [pderiv_X, Pi.single_apply, Prod.ext_iff, ite_and]
  -- `-map_sum`: the derivative of each linear form is rewritten as a whole by `h_form`
  simp [copySubst_apply, pderiv_subst (hasSubst_sum_smul_X a), h_form, -map_sum]

/-- The substitution of copies commutes with a change of coefficients along a ring map. -/
lemma map_copySubst {S : Type} [CommRing S] (f : R →+* S) (a : K → R) (F : MvPowerSeries X R) :
    map f (copySubst a F) = copySubst (fun k : K ↦ f (a k)) (map f F) := by
  rw [copySubst_apply, copySubst_apply, map_subst (hasSubst_sum_smul_X a)]
  simp [smul_eq_C_mul]

/-- Setting all copies but the `k`-th to zero turns `F (∑ a_l z_l)` into `F (a_k z)`. -/
lemma killCompl_copySubst (a : K → R) (F : MvPowerSeries X R) (k : K) :
    killCompl (Function.Embedding.sectL X k) (copySubst a F) = rescale (fun _ : X ↦ a k) F := by
  have h_form (x : X) : killCompl (Function.Embedding.sectL X k)
      (∑ k' : K, a k' • MvPowerSeries.X (x, k')) = a k • MvPowerSeries.X (R := R) x := by
    rw [map_sum, sum_eq_single_of_mem k (mem_univ k), map_smul]
    · exact congrArg (a k • ·) (killCompl_X x)
    exact fun k' _ hk' ↦ by simp [killCompl_X_eq_zero, Prod.ext_iff, hk'.symm]
  ext d
  -- Both coefficients are sums over the monomials of `F`; compare them term by term.
  rw [coeff_killCompl, copySubst_apply, coeff_subst (hasSubst_sum_smul_X a), rescale_eq_subst,
    coeff_subst (HasSubst.smul_X _)]
  refine finsum_congr fun n ↦ ?_
  simp only [← coeff_killCompl, map_finsuppProd, map_pow, h_form, Pi.smul_apply']

/-- Scaling all variables by `r` commutes with the substitution of copies: both composites send
`F` to `F (∑ r a_k z_k)`. -/
lemma rescale_copySubst (a : K → R) (r : R) (F : MvPowerSeries X R) :
    rescale (fun _ : X × K ↦ r) (copySubst a F) = copySubst a (rescale (fun _ : X ↦ r) F) := by
  rw [copySubst_apply, copySubst_apply, rescale_eq_subst, rescale_eq_subst,
    subst_comp_subst_apply (hasSubst_sum_smul_X a) (HasSubst.smul_X _),
    subst_comp_subst_apply (HasSubst.smul_X _) (hasSubst_sum_smul_X a)]
  congr 1
  funext x
  -- both sides are the linear form `∑ r a_k z_k`
  trans ∑ k : K, r • a k • (MvPowerSeries.X (x, k) : MvPowerSeries (X × K) R)
  · simp only [← coe_substAlgHom (HasSubst.smul_X _), map_sum, map_smul, substAlgHom_X,
      Pi.smul_apply', smul_comm r]
  · simp [← coe_substAlgHom (hasSubst_sum_smul_X a), smul_sum,
      hasSubst_of_constantCoeff_zero]

/-- The exponent `γ.mapDomain Prod.fst` adds up the copies of each variable in `γ`. -/
lemma mapDomain_fst_apply (γ : X × K →₀ ℕ) (x : X) :
    γ.mapDomain Prod.fst x = ∑ k : K, γ (x, k) := by
  classical simp [Finsupp.mapDomain, Finsupp.sum_fintype, Finsupp.single_apply,
    Fintype.sum_prod_type]

/-- For `γ : X × K →₀ ℕ`, let `γ.mapDomain Prod.fst` be the exponent on `X` that adds up `γ (x, k)`
over `k`. Then `∏ x, (γ.mapDomain Prod.fst x)!` is `∏ y, (γ y)!` times the product over `x` of the
multinomial coefficients of the exponents `γ (x, k)`, `k : K`. -/
lemma prod_factorial_mapDomain_fst (γ : X × K →₀ ℕ) :
    ∏ x : X, (γ.mapDomain Prod.fst x)! =
      (∏ y : X × K, (γ y)!) * ∏ x : X, multinomial univ fun k : K ↦ γ (x, k) := by
  simp only [mapDomain_fst_apply, ← multinomial_spec, Fintype.prod_prod_type, prod_mul_distrib]

/-- Let `δ` be the exponent that adds up the copies of each variable in `γ`. Then `γ!` times the
coefficient of `z ^ γ` in `F (∑ a_k z_k)` is `a ^ γ` times `δ!` times the coefficient of `z ^ δ`
in `F`. -/
lemma prod_factorial_mul_coeff_copySubst (a : K → R) (F : MvPowerSeries X R) (γ : X × K →₀ ℕ) :
    (∏ y : X × K, ((γ y)! : R)) * coeff γ (copySubst a F) =
      (∏ y : X × K, a y.2 ^ γ y) * (∏ x : X, ((γ.mapDomain Prod.fst x)! : R)) *
        coeff (γ.mapDomain Prod.fst) F := by
  classical
  -- Apply the chain rule along `z ^ γ`.
  -- `jet R P F` is `P(∂)F(0)`, and `linSubst M` substitutes `∑ M x y • z_x` for the variable `y`.
  set δ : X →₀ ℕ := γ.mapDomain Prod.fst with hδ
  let M : Matrix X (X × K) R := fun x y ↦ if y.1 = x then a y.2 else 0
  have h_subst : copySubst a F = F.subst fun x : X ↦ linearSeries (M x) := by
    simp [copySubst, linearSeries, M, Fintype.sum_prod_type, ite_smul]
  have h_monomial : linSubst M (.monomial γ 1) = .monomial δ (∏ y : X × K, a y.2 ^ γ y) := by
    simp [linSubst, M, MvPolynomial.monomial_eq, Finsupp.prod_fintype, ite_smul, hδ,
      mapDomain_fst_apply, MvPolynomial.smul_eq_C_mul, mul_pow, prod_mul_distrib,
      Fintype.prod_prod_type, prod_pow_eq_pow_sum]
  calc _ = jet R (.monomial γ 1) (copySubst a F) := by simp [jet_monomial, Finsupp.prod_fintype]
    _ = jet R (.monomial δ (∏ y : X × K, a y.2 ^ γ y)) F := by
      rw [h_subst, jet_subst_linearSeries, h_monomial]
    _ = (∏ y : X × K, a y.2 ^ γ y) * (∏ x : X, ((δ x)! : R)) * coeff δ F := by
      simp [jet_monomial, Finsupp.prod_fintype, mul_assoc]

/-- Over a domain of characteristic zero, the coefficient of `z ^ γ` in `F (∑ a_k z_k)` is `a ^ γ`
times a product of multinomial coefficients times the coefficient of `F` whose exponent adds up the
copies of each variable in `γ`. -/
lemma coeff_copySubst [IsDomain R] [CharZero R] (a : K → R) (F : MvPowerSeries X R)
    (γ : X × K →₀ ℕ) :
    coeff γ (copySubst a F) = (∏ y : X × K, a y.2 ^ γ y) *
      (∏ x : X, multinomial univ fun k : K ↦ γ (x, k) : ℕ) * coeff (γ.mapDomain Prod.fst) F := by
  have h_factorial : (∏ x : X, ((γ.mapDomain Prod.fst x)! : R)) = (∏ y : X × K, ((γ y)! : R)) *
      (∏ x : X, multinomial univ fun k : K ↦ γ (x, k) : ℕ) :=
    mod_cast congrArg (Nat.cast (R := R)) (prod_factorial_mapDomain_fst γ)
  refine mul_left_cancel₀ (a := ∏ y : X × K, ((γ y)! : R))
    (by simp [prod_ne_zero_iff, factorial_ne_zero]) ?_
  rw [prod_factorial_mul_coeff_copySubst, h_factorial]
  ring

/-- A coefficient of `F (∑ a_k z_k)` with integral `a_k` is at most as large as the coefficient of
`F` of the same degree, of which it is an integral multiple. The degree of the exponent `γ` adds up
the copies of each variable. -/
lemma norm_coeff_copySubst_le {p : ℕ} [Fact p.Prime] {a : K → ℂ_[p]} (ha : ∀ k : K, ‖a k‖ ≤ 1)
    (F : MvPowerSeries X ℂ_[p]) (γ : X × K →₀ ℕ) :
    ‖coeff γ (copySubst a F)‖ ≤ ‖coeff (γ.mapDomain Prod.fst) F‖ := by
  rw [coeff_copySubst, norm_mul, norm_mul, norm_prod]
  refine mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (IsUltrametricDist.norm_natCast_le_one _ _))
  exact prod_le_one₀ (by simp) fun y _ ↦ by simpa using pow_le_one₀ (norm_nonneg _) (ha y.2)

end copySubst

/-- Every `p`-adic integer is a sum of four squares, by Lagrange's theorem and compactness. -/
lemma padicInt_sum_four_squares {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    ∃ a : Fin 4 → ℤ_[p], ∑ i : Fin 4, a i ^ 2 = x := by
  -- The range of the sum of four squares is closed and contains the dense set of naturals.
  change x ∈ Set.range fun a : Fin 4 → ℤ_[p] ↦ ∑ i : Fin 4, a i ^ 2
  refine PadicInt.denseRange_natCast.induction_on x
    (isCompact_range (by fun_prop)).isClosed fun k : ℕ ↦ ?_
  obtain ⟨a, b, c, e, h_sum⟩ := k.sum_four_squares
  exact ⟨![a, b, c, e], by simp [Fin.sum_univ_four, ← h_sum]⟩

namespace CMLattice

variable {d : ℕ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {J X : Type} [Fintype J] [Fintype X]

/-- The relation `val_n(ν) ≤ r`: some coefficient of degree `ν` in some product `∏ (H_c Θ)(z_c)`
over `n` copies `z_c` of the variables has valuation at most `r`. Here `C : CMLattice d` is a
lattice in `ℂ` with a marked point `t` of order two, which is stable under the integers of
`ℚ(√-d)` if `d ≠ 0`. The series `Θ = ∏ θ(μ_j z) ^ m j` is `C.thetaProd μ m`, the
`H_c` are integral series in the `y(μ_j z)`, and `θ`, `y` are the Taylor series of `C.θ` (the
normalized sigma function translated by `t`) and `C.translatedY` (a combination of the Weierstrass
functions at `z + t`), read in `ℂ_p` through the place `ιₚ` of `PadicPlace p`. A coefficient of the
product is the product of one coefficient of each factor. -/
def LeastValLE (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) (n : ℕ) (ν : X →₀ ℕ) (r : ℝ) :
    Prop :=
  ∃ H : Fin n → MvPowerSeries X ℂ_[p], (∀ c : Fin n, H c ∈ C.multiSeriesRing μ) ∧
    ∃ α : Fin n → X →₀ ℕ, ∑ c : Fin n, α c = ν ∧
      (p : ℝ) ^ (-r) ≤ ∏ c : Fin n, ‖coeff (α c) (H c * C.thetaProd μ m)‖

/-- The series `Θ = ∏ θ(μ_j z) ^ m j` has constant term `1`, because `θ(0) = 1`. -/
lemma constantCoeff_thetaProd {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} :
    constantCoeff (C.thetaProd μ m) = 1 := by
  simp [thetaProd]

/-- The series `Θ = ∏ θ(μ_j z) ^ m j` has lowest term `1` for the total degree. -/
lemma isLowestTerm_thetaProd (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) :
    IsLowestTerm (fun _ : X ↦ 1) (C.thetaProd μ m) 0 1 := by
  intro β hβ
  obtain rfl : β = 0 := by
    simpa [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_zero_iff] using hβ
  simpa using constantCoeff_thetaProd

/-- If `val_n(ν) ≤ r` and `r ≤ r'`, then `val_n(ν) ≤ r'`, where `val_n(ν)` is the least valuation
of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies of the variables. -/
lemma LeastValLE.mono {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ} {ν : X →₀ ℕ}
    {r r' : ℝ} (hν : C.LeastValLE μ m n ν r) (hr : r ≤ r') : C.LeastValLE μ m n ν r' := by
  obtain ⟨H, hH, α, hα, h_le⟩ := hν
  refine ⟨H, hH, α, hα, le_trans ?_ h_le⟩
  gcongr
  exact mod_cast (Fact.out : p.Prime).one_le

/-- `C.LeastValLE μ m n 0 0`: in degree `0`, some product `∏ (H_c Θ)(z_c)` over `n` copies `z_c` of
the variables, with `Θ = C.thetaProd μ m`, has a coefficient of valuation at most `0`: take all
`H_c = 1`. -/
lemma leastValLE_zero {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ} :
    C.LeastValLE μ m n 0 0 :=
  ⟨fun _ ↦ 1, fun _ ↦ one_mem _, fun _ ↦ 0, sum_const_zero, by simp [constantCoeff_thetaProd]⟩

/-- Least valuations are subadditive: if `val_n(ν) ≤ r` and `val_n'(ν') ≤ r'`, then
`val_(n+n')(ν + ν') ≤ r + r'`. -/
lemma LeastValLE.add {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n n' : ℕ}
    {ν ν' : X →₀ ℕ} {r r' : ℝ} (hν : C.LeastValLE μ m n ν r)
    (hν' : C.LeastValLE μ m n' ν' r') : C.LeastValLE μ m (n + n') (ν + ν') (r + r') := by
  obtain ⟨H, hH, α, rfl, h_le⟩ := hν
  obtain ⟨H', hH', α', rfl, h_le'⟩ := hν'
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  refine ⟨Fin.append H H', fun c ↦ ?_, Fin.append α α', by simp [Fin.sum_univ_add], ?_⟩
  · induction c using Fin.addCases <;> simp [hH, hH']
  · -- multiply the two bounds
    simp only [neg_add, Real.rpow_add hp, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    gcongr

/-- Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_c ∈ C.multiSeriesRing μ` for `c < n`.
Substitute `z_c = ∑ A c k z'_k` in `∏ (H_c Θ)(z_c)`, with the `A c k` integers of `ℂ_p`. If the
coefficient of `z' ^ γ` in the result has `p`-adic valuation at most `r`, then
`C.LeastValLE μ m n ν r` holds for the degree `ν` that adds up the copies of each variable in `γ`:
some coefficient of degree `ν` in some product `∏ (H'_c Θ)(z_c)` over `n` copies `z_c` of the
variables, with `H'_c ∈ C.multiSeriesRing μ`, has valuation at most `r`. -/
lemma leastValLE_of_copySubst {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ} {r : ℝ}
    {K : Type} [Fintype K] {A : Fin n → K → ℂ_[p]} (hA : ∀ (c : Fin n) (k : K), ‖A c k‖ ≤ 1)
    {H : Fin n → MvPowerSeries X ℂ_[p]} (hH : ∀ c : Fin n, H c ∈ C.multiSeriesRing μ)
    {γ : X × K →₀ ℕ}
    (hγ : (p : ℝ) ^ (-r) ≤ ‖coeff γ (∏ c : Fin n, copySubst (A c) (H c * C.thetaProd μ m))‖) :
    C.LeastValLE μ m n (γ.mapDomain Prod.fst) r := by
  classical
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  let term (β : Fin n → X × K →₀ ℕ) : ℂ_[p] :=
    ∏ c, coeff (β c) (copySubst (A c) (H c * C.thetaProd μ m))
  -- one term of the sum that gives the coefficient of the product is as large as the sum
  obtain ⟨β, hβ, h_term⟩ : ∃ β ∈ finsuppAntidiag univ γ, (p : ℝ) ^ (-r) ≤ ‖term β‖ := by
    rw [coeff_prod] at hγ
    obtain h_empty | h_nonempty := (finsuppAntidiag (univ : Finset (Fin n)) γ).eq_empty_or_nonempty
    · simp [h_empty, (Real.rpow_pos_of_pos hp _).not_ge] at hγ
    obtain ⟨β, hβ, h_max⟩ :=
      IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h_nonempty fun b ↦ term b
    exact ⟨β, hβ, hγ.trans h_max⟩
  refine ⟨H, hH, fun c ↦ (β c).mapDomain Prod.fst, ?_, h_term.trans ?_⟩
  · obtain ⟨rfl, -⟩ := mem_finsuppAntidiag.1 hβ
    exact (Finsupp.mapDomain_finsetSum ..).symm
  · simp only [term, norm_prod]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun c _ ↦ norm_coeff_copySubst_le (hA c) _ _

/-- Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_c ∈ C.multiSeriesRing μ` for `c < n`. If,
for integers `δ_c` of `ℂ_p`, the coefficient of `z ^ ν` in `∏ (H_c Θ)(δ_c z)` has `p`-adic valuation
at most `r`, then `C.LeastValLE μ m n ν r` holds: some coefficient of degree `ν` in some product
`∏ (H'_c Θ)(z_c)` over `n` copies `z_c` of the variables, with `H'_c ∈ C.multiSeriesRing μ`, has
valuation at most `r`. -/
lemma leastValLE_of_rescale {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ}
    {ν : X →₀ ℕ} {r : ℝ} {δ : Fin n → ℂ_[p]} (hδ : ∀ c : Fin n, ‖δ c‖ ≤ 1)
    {H : Fin n → MvPowerSeries X ℂ_[p]} (hH : ∀ c : Fin n, H c ∈ C.multiSeriesRing μ)
    (hν : (p : ℝ) ^ (-r) ≤
      ‖coeff ν (∏ c : Fin n, (H c * C.thetaProd μ m).rescale fun _ : X ↦ δ c)‖) :
    C.LeastValLE μ m n ν r := by
  have h_deg : (ν.embDomain (Function.Embedding.sectL X ())).mapDomain Prod.fst = ν := by
    ext
    simp [mapDomain_fst_apply, ← Function.Embedding.sectL_apply]
  rw [← h_deg]
  -- substitute `z_c = δ_c z`, with a single new copy `z` of the variables
  refine leastValLE_of_copySubst (A := fun c _ ↦ δ c) (fun c _ ↦ hδ c) hH ?_
  simpa only [← coeff_killCompl, map_prod, killCompl_copySubst] using hν

/-- Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j`. Assume `C.LeastValLE μ m n ν r`: some coefficient
of degree `ν` in some product `∏ (H_c Θ)(z_c)` over `n` copies `z_c` of the variables, for some
`H_c ∈ C.multiSeriesRing μ`, has `p`-adic valuation at most `r`. Then the same holds with each `H_c`
a monomial `∏ y(μ_j z) ^ e c j` of degree at most `|ν|`; the coefficient is the product of the
coefficients of `z ^ α c` in `H_c Θ`, and `linearSeries (μ j)` is the form `μ_j z`. -/
lemma LeastValLE.exists_monomial {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ}
    {ν : X →₀ ℕ} {r : ℝ} (hν : C.LeastValLE μ m n ν r) :
    ∃ (α : Fin n → X →₀ ℕ) (e : Fin n → J →₀ ℕ),
      ∑ c : Fin n, α c = ν ∧
      (∀ c : Fin n, (e c).degree ≤ ν.degree) ∧
      (p : ℝ) ^ (-r) ≤ ∏ c : Fin n, ‖coeff (α c)
        ((∏ i : J, (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i)) ^ e c i) *
          C.thetaProd μ m)‖ := by
  obtain ⟨H, hH, α, rfl, h_le⟩ := hν
  -- the monomial with exponents `e β` in the `y(μ_j z)`, times `Θ`, has the largest coefficient
  -- at `β`
  let y (i : J) : MvPowerSeries X ℂ_[p] := (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))
  have h_exists : ∀ β : X →₀ ℕ, ∃ e : J →₀ ℕ, e.degree ≤ β.degree ∧
      ∀ G : MvPowerSeries J (valRingCp p), ‖coeff β ((seriesToCp G).subst y * C.thetaProd μ m)‖ ≤
        ‖coeff β ((∏ i : J, y i ^ e i) * C.thetaProd μ m)‖ :=
    exists_monomial_max_norm_coeff (C.hasSubst_translatedY_subst μ) (C.thetaProd μ m)
  choose e he_deg he_max using h_exists
  refine ⟨α, fun c ↦ e (α c), rfl, fun c ↦ (he_deg _).trans ?_, h_le.trans ?_⟩
  · exact Finsupp.degree_mono (single_le_sum (f := α) (fun _ _ ↦ zero_le) (mem_univ c))
  · refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun c _ ↦ ?_
    obtain ⟨G, hG⟩ : ∃ G : MvPowerSeries J (valRingCp p), (seriesToCp G).subst y = H c :=
      C.mem_multiSeriesRing_iff.1 (hH c)
    simpa only [hG] using he_max (α c) G

/-- Let `θ` and `y` be the Taylor series of `C.θ` and `C.translatedY`, read in `ℂ_p` through the
place `ιₚ`, for a lattice `C` with multiplication by the integers of `ℚ(√-d)`: `C.θ` is its
normalized sigma function translated by the marked point `t` of order two, and `C.translatedY` a
combination of its Weierstrass functions at `z + t`. If `∑ δ_c ^ 2 = 0` in `ℤ_p`, then `∏ θ(δ_c z)`
is an integral series in `y`. -/
lemma prod_rescale_theta_mem [PrimeSevenModEight d] (C : CMLattice d) {n : ℕ} {δ : Fin n → ℤ_[p]}
    (hδ : ∑ c : Fin n, δ c ^ 2 = 0) :
    ∏ c : Fin n, (taylorVia ιₚ C.θ).rescale (algebraMap ℚ_[p] ℂ_[p] (δ c)) ∈
      C.integralSeriesRing := by
  -- With `θ = exp (-g)` the product is `∏ exp (δ_c ^ 2 g(z) - g(δ_c z))`.
  let η : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have hη (x : ℤ_[p]) : η x = algebraMap ℚ_[p] ℂ_[p] x := rfl
  let g : PowerSeries ℂ_[p] := C.negLogTheta
  have hg : PowerSeries.constantCoeff g = 0 := C.constantCoeff_negLogTheta
  have h_cont : Continuous fun x : ℤ_[p] ↦ (η x, η x ^ 2) := by
    simp only [hη]
    fun_prop
  -- `(x, x ^ 2)` is a limit of pairs `(k, k * k)` with `k` natural
  have h_pair (x : ℤ_[p]) : (η x, η x ^ 2) ∈ normPairClosure d :=
    PadicInt.denseRange_natCast.induction_on (p := fun x ↦ (η x, η x ^ 2) ∈ normPairClosure d) x
      (isClosed_closure.preimage h_cont) fun k ↦ subset_closure ⟨k, by simp [sq]⟩
  have h_sum : ∑ c, η (δ c) ^ 2 = 0 := by simp only [← map_pow, ← map_sum, hδ, map_zero]
  have h_prod : ∏ c, (taylorVia ιₚ C.θ).rescale (η (δ c)) =
      ∏ c, expSubst (η (δ c) ^ 2 • g - g.rescale (η (δ c))) := calc
    _ = ∏ c, expSubst (-g.rescale (η (δ c))) := by
      simp only [taylorVia_theta_eq_expSubst, ← map_neg, g,
        ← rescale_subst (show PowerSeries.constantCoeff (-g) = 0 by simp [hg])]
    _ = expSubst (∑ c, -g.rescale (η (δ c))) := (expSubst_sum fun c ↦ by simpa using hg).symm
    _ = expSubst (∑ c, (η (δ c) ^ 2 • g - g.rescale (η (δ c)))) := by
      simp [sum_sub_distrib, ← sum_smul, h_sum]
    _ = ∏ c, expSubst (η (δ c) ^ 2 • g - g.rescale (η (δ c))) := expSubst_sum fun c ↦ by simp [hg]
  simp only [← hη, h_prod]
  exact prod_mem fun c _ ↦ C.expSubst_sub_rescale_mem (h_pair (δ c))

/-- The product `∏ Θ(δ_c z)` of copies of `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` scaled by
`p`-adic integers `δ_c`, where `θ` is the Taylor series of the theta function `C.θ`, read in `ℂ_p`,
and the `μ_j z` are linear forms. -/
noncomputable def scaledThetaProd (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    (δ : Fin n → ℤ_[p]) : MvPowerSeries X ℂ_[p] :=
  ∏ c : Fin n, (C.thetaProd μ m).rescale fun _ : X ↦ algebraMap ℚ_[p] ℂ_[p] (δ c)

/-- The product `∏ Θ(δ_c z)` of the scaled copies of `Θ = ∏ θ(μ_j z) ^ m j` has constant term
`1`. -/
lemma constantCoeff_scaledThetaProd (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    (δ : Fin n → ℤ_[p]) :
    constantCoeff (C.scaledThetaProd μ m δ) = 1 := by
  rw [scaledThetaProd, map_prod]
  refine prod_eq_one fun c _ ↦ ?_
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp [constantCoeff_thetaProd]

/-- With `u(z) = ∏ θ(δ_c z)`, the product `∏ Θ(δ_c z)` of the scaled copies of
`Θ = ∏ θ(μ_j z) ^ m j` is `∏ u(μ_j z) ^ m j`. -/
lemma scaledThetaProd_eq_prod_subst (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    (δ : Fin n → ℤ_[p]) :
    C.scaledThetaProd μ m δ = ∏ i : J, PowerSeries.subst (linearSeries (μ i))
      (∏ c : Fin n, (taylorVia ιₚ C.θ).rescale (algebraMap ℚ_[p] ℂ_[p] (δ c))) ^ m i := by
  simp only [scaledThetaProd, thetaProd, map_prod, map_pow, rescale_subst_linearSeries]
  -- substitution is multiplicative; exchange the products over `c` and `j`
  simp only [← PowerSeries.coe_substAlgHom (hasSubst_linearSeries _), map_prod, ← prod_pow]
  exact prod_comm

variable [PrimeSevenModEight d]

/-- If `∑ δ_c ^ 2 = 0` in `ℤ_p`, then the product `C.scaledThetaProd μ m δ = ∏ Θ(δ_c z)` of the
scaled copies of `Θ = ∏ θ(μ_j z) ^ m j` lies in `C.multiSeriesRing μ`.

Here `C` is a lattice in `ℂ` with multiplication by the integers of `ℚ(√-d)`, for a prime
`d ≡ 7 (mod 8)`, and with a marked point `t` of order two. The series `θ` and `y` are the Taylor
series at `0`, read in `ℂ_p` through the embedding `ιₚ` of `ℂ`, of `C.θ` (the twisted translate by
`t` of the sigma function, with value `1` at `0`) and of `C.translatedY` (the function
`(℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`, where `a₁² = 12 ℘(t)`). The `μ_j z = ∑ μ j x * z_x`, for
`j : J`, are linear forms in the variables `z_x`, for `x : X`, and `C.multiSeriesRing μ` is the ring
of power series in the `y(μ_j z)` with coefficients in the integers of `ℂ_p`. -/
lemma scaledThetaProd_mem (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    {δ : Fin n → ℤ_[p]} (hδ : ∑ c : Fin n, δ c ^ 2 = 0) :
    C.scaledThetaProd μ m δ ∈ C.multiSeriesRing μ := by
  rw [scaledThetaProd_eq_prod_subst]
  exact prod_mem fun i _ ↦ pow_mem (subst_mem_multiSeriesRing μ (C.prod_rescale_theta_mem hδ) i) _

/-- If `∑ δ_c ^ 2 = 0` in `ℤ_p`, then the product `C.scaledThetaProd μ m δ = ∏ Θ(δ_c z)` of the
scaled copies of `Θ = ∏ θ(μ_j z) ^ m j` has an inverse in `C.multiSeriesRing μ`. -/
lemma exists_scaledThetaProd_mul_eq_one (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    {δ : Fin n → ℤ_[p]} (hδ : ∑ c : Fin n, δ c ^ 2 = 0) :
    ∃ V ∈ C.multiSeriesRing μ, C.scaledThetaProd μ m δ * V = 1 := by
  -- invert `u(z) = ∏ θ(δ_c z)` in one variable, put `μ_j z` for `z` and multiply over `j`
  rw [scaledThetaProd_eq_prod_subst]
  set u : PowerSeries ℂ_[p] :=
    ∏ c : Fin n, (taylorVia ιₚ C.θ).rescale (algebraMap ℚ_[p] ℂ_[p] (δ c)) with hu_def
  have hu : u ∈ C.integralSeriesRing := C.prod_rescale_theta_mem hδ
  have hu₀ : PowerSeries.constantCoeff u = 1 := by simp [hu_def]
  obtain ⟨v, hv, huv⟩ : ∃ v ∈ C.integralSeriesRing, u * v = 1 :=
    C.isSeriesGenerator_translatedY.exists_mul_eq_one hu (by simp [hu₀])
  have h_mul (i : J) : u.subst (linearSeries (μ i)) * v.subst (linearSeries (μ i)) = 1 := by
    rw [← PowerSeries.coe_substAlgHom (hasSubst_linearSeries _), ← map_mul, huv, map_one]
  refine ⟨∏ i : J, v.subst (linearSeries (μ i)) ^ m i,
    prod_mem fun i _ ↦ pow_mem (subst_mem_multiSeriesRing μ hv i) _, ?_⟩
  simp only [← prod_mul_distrib, ← mul_pow, h_mul, one_pow, prod_const_one]

/-- There are six `p`-adic integers `δ 0 = 1, δ 1, …, δ 5` such that the product
`C.scaledThetaProd μ m δ` of the scaled copies `Θ(δ_c z)` of `Θ = ∏ θ(μ_j z) ^ m j` is a unit of
`C.multiSeriesRing μ` with constant term `1`. -/
lemma exists_scaledThetaProd_mem_mul_eq_one (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) :
    ∃ δ : Fin 6 → ℤ_[p], δ 0 = 1 ∧
    C.scaledThetaProd μ m δ ∈ C.multiSeriesRing μ ∧
    (∃ V ∈ C.multiSeriesRing μ, C.scaledThetaProd μ m δ * V = 1) ∧
    constantCoeff (C.scaledThetaProd μ m δ) = 1 := by
  -- the squares of `1`, four numbers with square sum `-1`, and `0` add up to zero
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → ℤ_[p], ∑ i : Fin 4, a i ^ 2 = -1 := padicInt_sum_four_squares _
  let δ : Fin 6 → ℤ_[p] := ![1, a 0, a 1, a 2, a 3, 0]
  have hδ : ∑ c : Fin 6, δ c ^ 2 = 0 := by
    rw [Fin.sum_univ_four] at ha
    simp only [δ, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    linear_combination ha
  exact ⟨δ, rfl, C.scaledThetaProd_mem μ m hδ, C.exists_scaledThetaProd_mul_eq_one μ m hδ,
    C.constantCoeff_scaledThetaProd μ m δ⟩

/-- If one of the forms `μ_j` has unit coefficients, then `val₆(ν) ≤ γ_p |ν| - v(ν!)`: some
coefficient of degree `ν` in some product `∏ (H_c Θ)(z_c)` over six copies `z_c` of the variables,
with `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_c ∈ C.multiSeriesRing μ`, has valuation at most
`γ_p |ν| - v(ν!)`. The letter `v` is the `p`-adic valuation, `ν! = ∏ (ν x)!`, and
`γ_p = gammaPrime d p` is `0`, `p / (p² - 1)`, `1 / (2 p - 2)` when `p` is split, inert, ramified in
`ℚ(√-d)`. -/
lemma leastValLE_of_unit_coefficients (C : CMLattice d) {μ : J → X → ℂ_[p]} (m : J → ℕ) {i₀ : J}
    (h_unit : ∀ x : X, ‖μ i₀ x‖ = 1) (ν : X →₀ ℕ) :
    C.LeastValLE μ m 6 ν
      (gammaPrime d p * ν.degree - ∑ x : X, (padicValNat p (ν x)! : ℝ)) := by
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  obtain ⟨g, hg, hg_deriv⟩ := C.katz_divisibility_limit (p := p) ν.degree
  -- `δ 0 = 1`, and `V` is an inverse of `∏ Θ(δ_c z)` in `C.multiSeriesRing μ`
  obtain ⟨δ, hδ₀, -, ⟨V, hV, hV_inv⟩, -⟩ := C.exists_scaledThetaProd_mem_mul_eq_one μ m
  let G : MvPowerSeries X ℂ_[p] := g.subst (linearSeries (μ i₀))
  -- `H 0` is `G = g(μ_(i₀) z)` divided by the unit `∏ Θ(δ_c z)`, and `H c = 1` for `c ≠ 0`
  let H : Fin 6 → MvPowerSeries X ℂ_[p] := Fin.cons (G * V) 1
  have hH (c : Fin 6) : H c ∈ C.multiSeriesRing μ :=
    c.cases (mul_mem (subst_mem_multiSeriesRing μ hg i₀) hV) fun _ ↦ one_mem _
  have h_prod :
      ∏ c, (H c * C.thetaProd μ m).rescale (fun _ ↦ algebraMap ℚ_[p] ℂ_[p] (δ c)) = G := by
    simp only [map_mul, prod_mul_distrib]
    rw [← scaledThetaProd]
    -- only `H 0` contributes, as `G * V`
    simp [H, Fin.prod_univ_succ, hδ₀, ← Pi.one_def, mul_assoc, mul_comm V, hV_inv]
  refine leastValLE_of_rescale (δ := fun c ↦ algebraMap ℚ_[p] ℂ_[p] (δ c))
    (fun c ↦ by simpa using (δ c).norm_le_one) hH ?_
  rw [h_prod]
  set vFactorial : ℝ := ∑ x : X, (padicValNat p (ν x)! : ℝ) with hv_factorial
  calc (p : ℝ) ^ (-(gammaPrime d p * ν.degree - vFactorial))
      = ((p : ℝ) ^ (-gammaPrime d p)) ^ ν.degree * p ^ vFactorial := by
        rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
        ring_nf
    _ ≤ ‖(ν.degree ! * g.coeff ν.degree : ℂ_[p])‖ * p ^ vFactorial := by grw [hg_deriv]
    _ = ‖coeff ν G‖ := by
        -- the coefficient is a unit times the `|ν|`-th derivative of `g` at `0`, divided by `ν!`
        simp [G, hv_factorial, coeff_subst_linearSeries, h_unit,
          norm_natCast_eq_inv_pow_padicValNat, factorial_ne_zero, prod_pow_eq_pow_sum, ← cast_sum,
          div_eq_mul_inv]

/-- If each coordinate `z_x`, up to a unit `s`, is a combination `∑ a x j • μ_j z` with coefficients
in the ring `valRingCp p` of integers of `ℂ_p`, then `val₆(ν) ≤ 0` in every degree `ν`: some
coefficient of degree `ν` in some product `∏ (H_c Θ)(z_c)` over six copies `z_c` of the variables,
with `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_c ∈ C.multiSeriesRing μ`, has `p`-adic
valuation at most `0`. -/
lemma leastValLE_zero_of_span [DecidableEq X] (C : CMLattice d) {μ : J → X → ℂ_[p]}
    (m : J → ℕ) {a : X → J → valRingCp p} {s : ℂ_[p]} (hs : ‖s‖ = 1)
    (ha : ∀ x x' : X, ∑ i : J, (a x i : ℂ_[p]) * μ i x' = if x = x' then s else 0) (ν : X →₀ ℕ) :
    C.LeastValLE μ m 6 ν 0 := by
  let y : PowerSeries ℂ_[p] := taylorVia ιₚ C.translatedY
  have hy_const : y.constantCoeff = 0 := C.isSeriesGenerator_translatedY.constantCoeff_eq_zero
  have hy_linear : y.coeff 1 = 1 := C.isSeriesGenerator_translatedY.coeff_one
  -- the series `G x = ∑ a x i • y(μ_i z)` begins with `∑ a x i • μ_i z = s z_x`
  let G (x : X) : MvPowerSeries X ℂ_[p] := ∑ i, (a x i : ℂ_[p]) • y.subst (linearSeries (μ i))
  have hG_mem (x : X) : G x ∈ C.multiSeriesRing μ := sum_mem fun i _ ↦ by
    -- by definition, the ring contains the constants of the valuation ring
    have h_const : MvPowerSeries.C (a x i : ℂ_[p]) ∈ C.multiSeriesRing μ := ⟨.C (a x i), by simp⟩
    rw [smul_eq_C_mul]
    exact mul_mem h_const
      (subst_mem_multiSeriesRing μ C.isSeriesGenerator_translatedY.generator_mem i)
  have hG_low (x : X) : IsLowestTerm (fun _ ↦ 1) (G x) (.single x 1) s := by
    intro β hβ
    obtain h_zero | h_one := le_one_iff_eq_zero_or_eq_one.1
      (by simpa [← Finsupp.degree_eq_weight_one] using hβ : β.degree ≤ 1)
    · obtain rfl : β = 0 := β.degree_eq_zero_iff.1 h_zero
      simp [G, hy_const, coeff_monomial, eq_comm]
    · obtain ⟨x', rfl⟩ : ∃ x', β = .single x' 1 := (Finsupp.sum_eq_one_iff β).1 h_one
      -- by `ha`, the linear term of `G x` is `s z_x`
      simp [G, coeff_subst_linearSeries, hy_linear, coeff_monomial, Finsupp.single_apply, ha,
        Finsupp.single_left_inj, eq_comm, apply_ite factorial]
  have h_low : IsLowestTerm (fun _ ↦ 1) ((∏ x, G x ^ ν x) * C.thetaProd μ m) ν (∏ x, s ^ ν x) := by
    simpa using (IsLowestTerm.prod (s := univ) fun x _ ↦ (hG_low x).pow (ν x)).mul
      (C.isLowestTerm_thetaProd μ m)
  -- one copy has a unit coefficient at `ν`; the other five are taken in degree `0`
  have h_one_copy : C.LeastValLE μ m 1 ν 0 := ⟨fun _ ↦ ∏ x, G x ^ ν x,
    fun _ ↦ prod_mem fun x _ ↦ pow_mem (hG_mem x) _, fun _ ↦ ν, by simp,
    by simp [h_low ν le_rfl, hs]⟩
  simpa using h_one_copy.add (leastValLE_zero (n := 5))

/-- If the coefficients of the forms `μ_j` are integers of `ℂ_p` and `ϖ` has `p`-adic valuation at
least `ρ_p = varpiValuation d p`, then a series `H ∈ C.multiSeriesRing μ` has integral coefficients
after the scaling `z ↦ ϖ z`: the result is in the range of `seriesToCp`, the inclusion of series
over the integers of `ℂ_p`. -/
lemma rescale_mem_range_seriesToCp_of_mem_multiSeriesRing (C : CMLattice d) {μ : J → X → ℂ_[p]}
    (hμ : ∀ (i : J) (x : X), ‖μ i x‖ ≤ 1) {ϖ : ℂ_[p]} (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p))
    {H : MvPowerSeries X ℂ_[p]} (hH : H ∈ C.multiSeriesRing μ) :
    H.rescale (fun _ : X ↦ ϖ) ∈ seriesToCp.range := by
  obtain ⟨g, rfl⟩ := hH
  obtain ⟨y₀, hy₀⟩ :=
    C.rescale_mem_range_seriesToCp hϖ C.isSeriesGenerator_translatedY.generator_mem
  -- `y₀` is the integral series `y(ϖ z)`, so `y(μ_i ϖ z)` is the integral series `Y i`
  let Y (i : J) : MvPowerSeries X (valRingCp p) :=
    PowerSeries.subst (linearSeries fun x ↦ (⟨μ i x, hμ i x⟩ : valRingCp p)) y₀
  have hY (i : J) : seriesToCp (Y i) =
      ((taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))).rescale fun _ ↦ ϖ := by
    rw [rescale_subst_linearSeries, ← hy₀, PowerSeries.map_subst (hasSubst_linearSeries _)]
    simp [linearSeries, smul_eq_C_mul, PowerSeries.map]
  have hY₀ (i : J) : constantCoeff (Y i) = 0 := Subtype.ext <|
    show constantCoeff (seriesToCp (Y i)) = 0 by simp [hY, rescale_subst_linearSeries]
  refine ⟨g.subst Y, ?_⟩
  -- both sides substitute the series `y(μ_i ϖ z)` into `g`
  rw [map_subst (hasSubst_of_constantCoeff_zero hY₀), RingHom.comp_apply]
  simp only [hY, rescale_eq_subst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  -- the two substituted families agree by definition of composition
  exact (subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun i ↦ by simp) (.smul_X _) _).symm

end CMLattice

end New

end LeastValuation

end GrhPort4

-- New.Derivatives.Sharpness.Couplings
section GrhPort5

/-!
# Least valuations along couplings

Throughout, `v` is the valuation of `ℂ_[p]` with `‖x‖ = p ^ (-v x)`, a series is integral if its
coefficients lie in the valuation ring `valRingCp p`, and `seriesToCp` views an integral series as a
series over `ℂ_[p]`.

## Main definitions and results

* `New.IsCouplingFamily`: each selected coupling `z_τ ^ p ^ e τ * z_(τ⁺)` has `e τ` odd and has
  strictly the lowest exponent among such couplings of selected places with the same partner.
* `New.powerDegree`, `New.partnerDegree`: the degrees `ν'` and `ν''` of the two parts of a product
  of couplings, with their values at a place and their total degrees.
* `New.pairExponent`, `New.couplingSubst`: the exponent of `z' ^ ν' * z'' ^ ν''`, and the
  substitution `z_0 = δ_0 z' + z''`, `z_c = δ_c z'`.
* `New.IsCouplingFamily.norm_coeff_pairExponent`: the valuation of the coefficient of
  `z' ^ ν' * z'' ^ ν''` in `F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` for `F = W exp (κ Ξ)`, where `κ` is a
  scalar of negative valuation.
* `New.CMLattice.leastValLE_six_of_isCouplingFamily`: at an inert prime `p > 2` the least valuation
  `val₆` on six copies satisfies `val₆(ν) ≤ -|j|` and `v(ν'! ν''!) + val₆(ν) ≤ γ_p |ν| - |j|`, where
  `ν = ν' + ν''` and `γ_p = gammaPrime d p = 1 / (p - 1) - varpiValuation d p`.

The variable `z'` that is raised to the power `p ^ e` is separated from the variable `z''` that
occurs linearly; the term in which every derivative in `z''` brings down `κ` dominates.

Notions from other files:
* `couplingSum S pr l` is the series `Ξ = ∑ l a b • Γ_a ^ p ^ b` over `a ∈ S` and `b : ℕ`, where
  `Γ_a` is the sum of the couplings `z_τ ^ p ^ a * z_(pr a τ)` over all `τ`.
* `copySubst a` substitutes `z ↦ ∑ a_k z_k` in copies `z_k` of the variables.
* `C : CMLattice d` is a lattice with multiplication by the integers of `ℚ(√-d)` and a chosen point
  `t` of order two; `C.θ` is the twisted translate by `t` of its sigma function, normalized to `1`
  at `0`, and `C.thetaProd μ m = ∏ θ(μ_i z) ^ m i`, read over `ℂ_[p]` through the embedding of `ℂ`
  that `PadicPlace p` fixes.
* `C.LeastValLE μ m n ν r` says `val_n(ν) ≤ r` for the least valuation `val_n(ν)` of a coefficient
  of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies, where `Θ = C.thetaProd μ m` and the
  `H_c` run through the ring `C.multiSeriesRing μ`.
-/

/-! ## Families of couplings -/

namespace New

section families

variable {Φ : Type}

/-- The couplings `z_τ ^ p ^ e τ * z_(τ⁺)`, `τ ∈ Φ₀`, `τ⁺ = pr (e τ) τ`, have `e τ` odd, and each
has strictly the lowest exponent among the couplings `z_τ₁ ^ p ^ e' * z_(τ⁺)` with `τ₁ ∈ Φ₀`,
`e'` odd and `pr e' τ₁ = τ⁺`. Here `pr e τ` is the partner of the place `τ` for the exponent `e`. -/
structure IsCouplingFamily (pr : ℕ → Φ → Φ) (Φ₀ : Finset Φ) (e : Φ → ℕ) : Prop where
  /-- The exponents are odd. -/
  odd : ∀ τ ∈ Φ₀, Odd (e τ)
  /-- For `τ, τ₁ ∈ Φ₀` and odd `e' ≤ e τ`, the equation `pr e' τ₁ = τ⁺` holds only for `τ₁ = τ`,
  `e' = e τ`. -/
  eq_of_partner_eq : ∀ τ ∈ Φ₀, ∀ τ₁ ∈ Φ₀, ∀ e' ≤ e τ, Odd e' →
    pr e' τ₁ = pr (e τ) τ → τ₁ = τ ∧ e' = e τ

/-- The degree `ν'` of the monomial `∏ z_τ ^ (p ^ e τ * j τ)` over `τ ∈ Φ₀`. -/
noncomputable def powerDegree (p : ℕ) (Φ₀ : Finset Φ) (e j : Φ → ℕ) : Φ × Unit →₀ ℕ :=
  ∑ τ ∈ Φ₀, .single (τ, ()) (p ^ e τ * j τ)

/-- The degree `ν''` of the monomial `∏ z_(τ⁺) ^ j τ` over `τ ∈ Φ₀`, where `τ⁺ = pr (e τ) τ`. -/
noncomputable def partnerDegree (pr : ℕ → Φ → Φ) (Φ₀ : Finset Φ) (e j : Φ → ℕ) :
    Φ × Unit →₀ ℕ :=
  ∑ τ ∈ Φ₀, .single (pr (e τ) τ, ()) (j τ)

lemma powerDegree_apply_of_mem {p : ℕ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} {τ : Φ} (hτ : τ ∈ Φ₀) :
    powerDegree p Φ₀ e j (τ, ()) = p ^ e τ * j τ := by
  classical simp [powerDegree, Finsupp.finsetSum_apply, Finsupp.single_apply, hτ]

lemma powerDegree_apply_of_notMem {p : ℕ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} {τ : Φ} (hτ : τ ∉ Φ₀) :
    powerDegree p Φ₀ e j (τ, ()) = 0 := by
  classical simp [powerDegree, Finsupp.finsetSum_apply, Finsupp.single_apply, hτ]

lemma partnerDegree_apply {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} [DecidableEq Φ] (t : Φ) :
    partnerDegree pr Φ₀ e j (t, ()) = ∑ τ ∈ Φ₀ with pr (e τ) τ = t, j τ := by
  simp [partnerDegree, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_filter]

lemma degree_powerDegree {p : ℕ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} :
    (powerDegree p Φ₀ e j).degree = ∑ τ ∈ Φ₀, p ^ e τ * j τ := by
  simp only [powerDegree, map_sum, Finsupp.degree_single]

lemma degree_partnerDegree {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e j : Φ → ℕ} :
    (partnerDegree pr Φ₀ e j).degree = ∑ τ ∈ Φ₀, j τ := by
  simp only [partnerDegree, map_sum, Finsupp.degree_single]

end families

end New

/-! ## The coefficient of a product of couplings in a product of copies -/

open MvPowerSeries Finset Nat

namespace New

section steps
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {X Y : Type}

/-- For integral series `W`, `Ξ` with `W` a unit and `Ξ(0) = 0`, and for any scalar `κ ∈ ℂ_[p]`, the
logarithmic derivative of `W exp (κ Ξ)` in the variable `x` is `κ ∂Ξ + B` with `B = ∂W / W`
integral. Here `expSubst a` is the series `exp a` and `seriesToCp` views an integral series as a
series over `ℂ_[p]`. -/
lemma exists_pderiv_mul_expSubst {W Ξ : MvPowerSeries X (valRingCp p)} (hW : IsUnit W)
    (hΞ : Ξ.constantCoeff = 0) (κ : ℂ_[p]) (x : X) : ∃ B : MvPowerSeries X (valRingCp p),
    pderiv x (seriesToCp W * expSubst (κ • seriesToCp Ξ)) =
      (κ • seriesToCp (pderiv x Ξ) + seriesToCp B) *
        (seriesToCp W * expSubst (κ • seriesToCp Ξ)) := by
  obtain ⟨B, hB⟩ : W ∣ pderiv x W := hW.dvd
  -- the chain rule for the exponential series
  have h_exp : pderiv x (expSubst (κ • seriesToCp Ξ)) =
      expSubst (κ • seriesToCp Ξ) * κ • seriesToCp (pderiv x Ξ) := by
    simp [hΞ, PowerSeries.subst, pderiv_subst, hasSubst_of_constantCoeff_zero, ← map_pderiv,
      ← PowerSeries.derivative.eq_def, PowerSeries.derivative_exp, smul_eq_C_mul]
  refine ⟨B, ?_⟩
  rw [Derivation.leibniz, h_exp, ← map_pderiv, hB, map_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Let `κ ∈ ℂ_[p]` have norm greater than `1`, and let `∂` be the derivative in the variable `y`.
If `∂G = (κ A + B) G` with `A`, `B` integral, then for integral `g` we have `∂(g G) = κ g' G` with
`g'` integral and congruent to `g A` modulo the maximal ideal. -/
lemma exists_pderiv_mul_eq_smul {κ : ℂ_[p]} (hκ : 1 < ‖κ‖) {G : MvPowerSeries Y ℂ_[p]}
    {A B : MvPowerSeries Y (valRingCp p)} {y : Y}
    (hG : pderiv y G = (κ • seriesToCp A + seriesToCp B) * G)
    (g : MvPowerSeries Y (valRingCp p)) : ∃ g' : MvPowerSeries Y (valRingCp p),
    pderiv y (seriesToCp g * G) = κ • (seriesToCp g' * G) ∧
      g'.map (residue (valRingCp p)) =
        g.map (residue (valRingCp p)) * A.map (residue (valRingCp p)) := by
  -- `g' = g A + κ⁻¹ (∂g + g B)`, and `κ⁻¹` lies in the maximal ideal
  let κInv : valRingCp p := ⟨κ⁻¹, (norm_inv κ).trans_le (inv_le_one_of_one_le₀ hκ.le)⟩
  have h_residue : residue (valRingCp p) κInv = 0 := by
    simp [residue_eq_zero_iff, mem_nonunits_iff, isUnit_integer_iff_norm_eq_one, κInv, hκ.ne']
  have h_cancel : C κ * seriesToCp (C κInv) = (1 : MvPowerSeries Y ℂ_[p]) := by
    simp [κInv, ← map_mul, norm_pos_iff.1 (one_pos.trans hκ)]
  refine ⟨g * A + C κInv * (pderiv y g + g * B), ?_, by simp [h_residue]⟩
  simp only [Derivation.leibniz, hG, smul_eq_mul, smul_eq_C_mul, map_add, map_mul, map_pderiv]
  linear_combination
    -(pderiv y (seriesToCp g) + seriesToCp g * seriesToCp B) * G * h_cancel

/-- Let `κ ∈ ℂ_[p]` have norm greater than `1`. If `∂_(t i) G = (κ A_i + B_i) G` with `A_i`, `B_i`
integral, then `(∏_(i ∈ T) ∂_(t i)) G = κ ^ #T g G` with `g` integral and congruent to `∏ A_i`
modulo the maximal ideal. The identity is stated after applying each differential operator `f(∂)`
and evaluating at `0`: `jet ℂ_[p] f G` is `f(∂) G (0)`. -/
lemma exists_jet_mul_prod_X {κ : ℂ_[p]} (hκ : 1 < ‖κ‖) {G : MvPowerSeries Y ℂ_[p]} {ι : Type}
    {t : ι → Y} {A : ι → MvPowerSeries Y (valRingCp p)}
    (hG : ∀ i : ι, ∃ B : MvPowerSeries Y (valRingCp p),
      pderiv (t i) G = (κ • seriesToCp (A i) + seriesToCp B) * G)
    (T : Finset ι) :
    ∃ g : MvPowerSeries Y (valRingCp p),
      g.map (residue (valRingCp p)) = ∏ i ∈ T, (A i).map (residue (valRingCp p)) ∧
      ∀ f : MvPolynomial Y ℂ_[p],
        jet ℂ_[p] (f * ∏ i ∈ T, .X (t i)) G = κ ^ #T * jet ℂ_[p] f (seriesToCp g * G) := by
  induction T using cons_induction with
  | empty => exact ⟨1, by simp, by simp⟩
  | cons i T hi ih =>
    obtain ⟨g, hg_res, hg_jet⟩ := ih
    obtain ⟨B, hB⟩ := hG i
    obtain ⟨g', hg'_deriv, hg'_res⟩ := exists_pderiv_mul_eq_smul hκ hB g
    refine ⟨g', by rw [hg'_res, hg_res, prod_cons, mul_comm], fun f ↦ ?_⟩
    rw [prod_cons, ← mul_assoc, hg_jet, jet_mul_X, hg'_deriv, map_smul, card_cons, pow_succ,
      smul_eq_mul, mul_assoc]

/-- The exponent of the monomial `z' ^ ν' * z'' ^ ν''` in two copies of the variables. -/
noncomputable def pairExponent (ν' ν'' : X →₀ ℕ) : X × Fin 2 →₀ ℕ :=
  ν'.mapDomain (fun x : X ↦ (x, 0)) + ν''.mapDomain fun x : X ↦ (x, 1)

/-- Identifying the two copies of the variables sends `z' ^ ν' * z'' ^ ν''` to `z ^ (ν' + ν'')`. -/
lemma mapDomain_fst_pairExponent (ν' ν'' : X →₀ ℕ) :
    (pairExponent ν' ν'').mapDomain Prod.fst = ν' + ν'' := by
  simp [pairExponent, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp]

/-- The product of the factorials of the entries of `pairExponent ν' ν''`, the exponent of
`z' ^ ν' * z'' ^ ν''`, is `(∏_x (ν' x)!) * (∏_x (ν'' x)!)`, computed in `ℂ_[p]`. -/
lemma prod_factorial_pairExponent [Fintype X] (ν' ν'' : X →₀ ℕ) :
    ((pairExponent ν' ν'').prod fun (_ : X × Fin 2) (n : ℕ) ↦ (n ! : ℂ_[p])) =
      (∏ x : X, ((ν' x)! : ℂ_[p])) * ∏ x : X, ((ν'' x)! : ℂ_[p]) := by
  have h_apply (ν : X →₀ ℕ) (k k' : Fin 2) (x : X) :
      ν.mapDomain (fun y : X ↦ (y, k)) (x, k') = if k = k' then ν x else 0 := by
    rcases eq_or_ne k k' with rfl | hk
    · simp [ Finsupp.mapDomain_apply_of_injective (Prod.mk_left_injective k)]
    · simp [Finsupp.mapDomain_of_notMem_range, hk]
  simp [Finsupp.prod_fintype, Fintype.prod_prod_type, pairExponent, h_apply, prod_mul_distrib]

end steps

section couplings
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {Φ : Type} [Fintype Φ]

open Classical in
/-- Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`. Let `τ ∈ Φ₀` for a coupling
family (`e τ₁` is odd on `Φ₀`, and no other pair of an odd `a ≤ e τ` and `τ₁ ∈ Φ₀` has
`pr a τ₁ = τ⁺ = pr (e τ) τ`). Put `z_τ₁ = 0` for `τ₁ ∉ Φ₀` and reduce modulo the maximal ideal. Then
`Ξ_τ = ∂Ξ / ∂z_(τ⁺)` agrees with `l (e τ) 0 • z_τ ^ p ^ e τ` in all total degrees up to
`p ^ e τ`. -/
lemma IsCouplingFamily.isLowestTerm_pderiv_couplingSum {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ}
    {e : Φ → ℕ} {l : ℕ → ℕ → valRingCp p} (he : IsCouplingFamily pr Φ₀ e) {τ : Φ} (hτ : τ ∈ Φ₀) :
    IsLowestTerm 1 (rescale (fun x : Φ × Unit ↦ if x.1 ∈ Φ₀ then 1 else 0)
        ((pderiv (pr (e τ) τ, ()) (couplingSum {a : ℕ | Odd a} pr l)).map
          (residue (valRingCp p))))
      (.single (τ, ()) (p ^ e τ)) (residue (valRingCp p) (l (e τ) 0)) := by
  have hp : 1 < p := Fact.out (p := p.Prime).one_lt
  have h_zero : 0 ∉ {a : ℕ | Odd a} := by simp
  intro d hd
  rw [coeff_rescale, coeff_map]
  by_cases hd_eq : d = .single (τ, ()) (p ^ e τ)
  · simp [hd_eq, residue_coeff_pderiv_couplingSum h_zero (he.odd τ hτ) (τ, ()), hτ]
  -- Any other term is `z_τ₁ ^ p ^ a` with `a ≤ e τ` and the same partner, so `τ₁ ∉ Φ₀`.
  rw [coeff_monomial_ne hd_eq]
  by_contra h_ne
  obtain ⟨a, ha_odd, ⟨τ₁, ⟨⟩⟩, h_pair, rfl⟩ : ∃ a : ℕ, Odd a ∧ ∃ x : Φ × Unit,
      (pr a x.1, x.2) = (pr (e τ) τ, ()) ∧ d = .single x (p ^ a) :=
    exists_eq_single_of_residue_coeff_pderiv_ne_zero h_zero (right_ne_zero_of_mul h_ne)
  have h_le : a ≤ e τ := by simpa [Finsupp.weight_single, pow_le_pow_iff_right₀ hp] using hd
  have hτ₁ : τ₁ ∈ Φ₀ := by_contra fun h ↦ by simp [h, (one_pos.trans hp).ne'] at h_ne
  obtain ⟨rfl, rfl⟩ : τ₁ = τ ∧ a = e τ :=
    he.eq_of_partner_eq τ hτ τ₁ hτ₁ a h_le ha_odd (congrArg Prod.fst h_pair)
  exact hd_eq rfl

/-- A series with constant term `1` has lowest term `1 = 1 z ^ 0` for the total degree:
`IsLowestTerm w f m c` says that, in `w`-weight at most that of `m`, the coefficients of `f` are
those of `c z ^ m`, here with all weights `1`, `m = 0` and `c = 1`. -/
lemma isLowestTerm_zero_one {X R : Type} [Fintype X] [CommRing R] {f : MvPowerSeries X R}
    (hf : f.constantCoeff = 1) : IsLowestTerm 1 f 0 1 := by
  intro d hd
  obtain rfl : d = 0 := by
    simpa [Finsupp.degree_eq_weight_one, ← Pi.one_def, ← Finsupp.degree_eq_zero_iff] using hd
  simp [hf]

/-- Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`, where `Γ_a` is the sum of all
`z_τ ^ p ^ a * z_(pr a τ)`, with units `l a 0`, and let `Ξ_τ = ∂Ξ / ∂z_(τ⁺)`, `τ⁺ = pr (e τ) τ`, for
`τ` in a coupling family `Φ₀` (each `z_τ ^ p ^ e τ * z_(τ⁺)` has `e τ` odd and strictly lowest
degree among the `z_τ₁ ^ p ^ a * z_(τ⁺)` with `τ₁ ∈ Φ₀`, `a` odd and `pr a τ₁ = τ⁺`). If
`g ≡ ∏ Ξ_τ ^ j τ` modulo the maximal ideal and `U` has constant term `1`, then the coefficient of
`z ^ ν'` in `g U` is a unit, where `ν' = powerDegree p Φ₀ e j` is the degree of
`∏ z_τ ^ (p ^ e τ * j τ)`. -/
lemma IsCouplingFamily.norm_coeff_powerDegree {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e : Φ → ℕ}
    {l : ℕ → ℕ → valRingCp p} (he : IsCouplingFamily pr Φ₀ e)
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0)) {j : Φ → ℕ}
    {g U : MvPowerSeries (Φ × Unit) (valRingCp p)}
    (hg : g.map (residue (valRingCp p)) = ∏ τ ∈ Φ₀,
      (pderiv (pr (e τ) τ, ()) (couplingSum {a : ℕ | Odd a} pr l)).map
        (residue (valRingCp p)) ^ j τ)
    (hU : U.constantCoeff = 1) :
    ‖coeff (powerDegree p Φ₀ e j) (seriesToCp (g * U))‖ = 1 := by
  classical
  -- After reducing and putting `z_τ₁ = 0` for `τ₁ ∉ Φ₀` (the map `Z`), the lowest term of `g U` is
  -- `lead * z ^ ν'` with `lead ≠ 0`.
  let Z := rescale (R := ResidueField (valRingCp p)) fun x : Φ × Unit ↦ if x.1 ∈ Φ₀ then 1 else 0
  let lead : ResidueField (valRingCp p) := ∏ τ ∈ Φ₀, residue (valRingCp p) (l (e τ) 0) ^ j τ
  have h_lead : lead ≠ 0 := prod_ne_zero_iff.2 fun τ hτ ↦
    pow_ne_zero _ ((residue_ne_zero_iff_isUnit _).2 (hl (e τ) (he.odd τ hτ)))
  have hg_low :
      IsLowestTerm 1 (Z (g.map (residue (valRingCp p)))) (powerDegree p Φ₀ e j) lead := by
    rw [hg, map_prod]
    refine IsLowestTerm.prod fun τ hτ ↦ ?_
    simpa [Z, mul_comm] using (he.isLowestTerm_pderiv_couplingSum (l := l) hτ).pow (j τ)
  have h_coeff :
      coeff (powerDegree p Φ₀ e j) (Z ((g * U).map (residue (valRingCp p)))) = lead := by
    have hU_low : IsLowestTerm 1 (Z (U.map (residue (valRingCp p)))) 0 1 :=
      isLowestTerm_zero_one (by simp [← coeff_zero_eq_constantCoeff_apply, Z, hU])
    rw [map_mul, map_mul, hg_low.mul hU_low _ (by simp), add_zero, mul_one, coeff_monomial_same]
  rw [coeff_rescale, coeff_map] at h_coeff
  rw [coeff_map, Subring.coe_subtype, ← isUnit_integer_iff_norm_eq_one]
  exact (residue_ne_zero_iff_isUnit _).1 (right_ne_zero_of_mul (h_coeff.trans_ne h_lead))

/-- The coefficients of the substitution `z_0 = δ_0 z' + z''`, `z_c = δ_c z'` for `c ≠ 0`, in two
copies `z'`, `z''` of the variables. -/
noncomputable def couplingSubst {R : Type} [CommRing R] {n : ℕ} (δ : Fin (n + 1) → R)
    (c : Fin (n + 1)) : Fin 2 → R :=
  ![δ c, if c = 0 then 1 else 0]

/-- The coefficients of `couplingSubst δ` are integral if the `δ_c` are. -/
lemma norm_couplingSubst_le_one {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]}
    (hδ : ∀ c : Fin (n + 1), ‖δ c‖ ≤ 1) (c : Fin (n + 1)) (k : Fin 2) :
    ‖couplingSubst δ c k‖ ≤ 1 := by
  fin_cases k <;> simp [couplingSubst, hδ, apply_ite (‖·‖), ite_le_one]

/-- Let `δ 0 = 1` and let `G = ∏_c copySubst (couplingSubst δ c) F`, that is,
`G(z', z'') = F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` in two copies `z'`, `z''` of the variables. Only the
first factor involves `z''`, so if `∂_x F = L F`, then the derivative of `G` in `z''_x` is
`L(z' + z'') G`. -/
lemma pderiv_prod_copySubst_couplingSubst {X R : Type} [Fintype X] [CommRing R] {n : ℕ}
    {δ : Fin (n + 1) → R} (hδ : δ 0 = 1) {F L : MvPowerSeries X R} {x : X}
    (hF : pderiv x F = L * F) :
    pderiv (x, 1) (∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F) =
      copySubst 1 L * ∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F := by
  have h_first : couplingSubst δ 0 = 1 := by
    simp [funext_iff, Fin.forall_fin_two, couplingSubst, hδ]
  have h_rest : pderiv (x, 1) (∏ c : Fin n, copySubst (couplingSubst δ c.succ) F) = 0 :=
    prod_induction _ (pderiv (x, 1) · = 0)
      (fun G G' hG hG' ↦ by simp [Derivation.leibniz, hG, hG']) (by simp)
      fun c _ ↦ by simp [pderiv_copySubst, couplingSubst]
  have h_deriv : pderiv (x, (1 : Fin 2)) (copySubst 1 F) = copySubst 1 L * copySubst 1 F := by
    simp [pderiv_copySubst, hF]
  rw [Fin.prod_univ_succ, Derivation.leibniz, h_rest, h_first, h_deriv, smul_zero, zero_add,
    smul_eq_mul, mul_comm, mul_assoc]

/-- Scaling the variables by `ϖ` in each factor of `∏ F(∑ A c k z_k)` (product over `c`) multiplies
the coefficient of `z ^ γ` by `ϖ ^ γ.degree`, the total degree of `γ`. -/
lemma coeff_prod_copySubst_rescale {X K I R : Type} [Fintype X] [Fintype K] [Fintype I]
    [CommRing R] (A : I → K → R) (F : MvPowerSeries X R) (ϖ : R) (γ : X × K →₀ ℕ) :
    coeff γ (∏ c : I, copySubst (A c) (F.rescale fun _ : X ↦ ϖ)) =
      ϖ ^ γ.degree * coeff γ (∏ c : I, copySubst (A c) F) := by
  simp only [← rescale_copySubst, ← map_prod, coeff_rescale]
  rw [Finsupp.prod_fintype _ _ (by simp), prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]

omit [Fintype Φ] in
/-- The monomial `z' ^ ν'` times the product, over `τ ∈ Φ₀`, of `j τ` copies of `z''_(τ⁺)`, where
`τ⁺ = pr (e τ) τ`, is `z' ^ ν' * z'' ^ ν''` with `ν'' = partnerDegree pr Φ₀ e j`. -/
lemma monomial_mul_prod_X_partner {R : Type} [CommRing R] (pr : ℕ → Φ → Φ) (Φ₀ : Finset Φ)
    (e j : Φ → ℕ) (ν' : Φ × Unit →₀ ℕ) :
    MvPolynomial.monomial (ν'.mapDomain fun x : Φ × Unit ↦ (x, 0)) (1 : R) *
        ∏ i ∈ Φ₀.sigma fun τ : Φ ↦ range (j τ), .X ((pr (e i.1) i.1, ()), (1 : Fin 2)) =
      .monomial (pairExponent ν' (partnerDegree pr Φ₀ e j)) 1 := by
  simp [pairExponent, partnerDegree, prod_sigma, MvPolynomial.X_pow_eq_monomial,
    Finsupp.mapDomain_finsetSum, ← MvPolynomial.monomial_sum_one]

/-- Let `κ ∈ ℂ_[p]` have norm greater than `1`, let `F = W exp (κ Ξ)` with `W`, `Ξ` integral, `W` a
unit and `Ξ(0) = 0`, let `δ 0 = 1` and let `G = F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` in two copies `z'`,
`z''` of the variables. Differentiating `G` in the variables `z''_(t i)`, `i ∈ T`, gives
`κ ^ #T g G` with `g` integral and `g(z', 0) ≡ ∏ ∂_(t i) Ξ` modulo the maximal ideal. -/
lemma exists_jet_prod_copySubst_couplingSubst {X ι : Type} [Fintype X] {κ : ℂ_[p]} (hκ : 1 < ‖κ‖)
    {W Ξ : MvPowerSeries X (valRingCp p)} (hW : IsUnit W) (hΞ : Ξ.constantCoeff = 0)
    {F : MvPowerSeries X ℂ_[p]} (hF : F = seriesToCp W * expSubst (κ • seriesToCp Ξ))
    {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]} (hδ : δ 0 = 1) {G : MvPowerSeries (X × Fin 2) ℂ_[p]}
    (hG : G = ∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F) (t : ι → X) (T : Finset ι) :
    ∃ g : MvPowerSeries (X × Fin 2) (valRingCp p),
      (killCompl (Function.Embedding.sectL X 0) g).map (residue (valRingCp p)) =
        ∏ i ∈ T, (pderiv (t i) Ξ).map (residue (valRingCp p)) ∧
      ∀ f : MvPolynomial (X × Fin 2) ℂ_[p],
        jet ℂ_[p] (f * ∏ i ∈ T, .X (t i, 1)) G = κ ^ #T * jet ℂ_[p] f (seriesToCp g * G) := by
  have h_log (i : ι) : ∃ B : MvPowerSeries (X × Fin 2) (valRingCp p), pderiv (t i, 1) G =
      (κ • seriesToCp (copySubst 1 (pderiv (t i) Ξ)) + seriesToCp B) * G := by
    obtain ⟨B, hB⟩ := exists_pderiv_mul_expSubst hW hΞ κ (t i)
    rw [← hF] at hB
    refine ⟨copySubst 1 B, ?_⟩
    simp [hG, pderiv_prod_copySubst_couplingSubst hδ hB, map_copySubst, Pi.one_def]
  obtain ⟨g, hg_res, hg_jet⟩ := exists_jet_mul_prod_X hκ h_log T
  exact ⟨g, by simp [← killCompl_map, hg_res, map_copySubst, killCompl_copySubst, ← Pi.one_def],
    hg_jet⟩

/-- Let `Ξ = ∑ l a b • Γ_a ^ p ^ b` be the coupling sum over odd `a`, where `Γ_a` is the sum of all
`z_τ ^ p ^ a * z_(pr a τ)`, and let `ν' = powerDegree p Φ₀ e j`, `ν'' = partnerDegree pr Φ₀ e j` be
the degrees of `∏ z_τ ^ (p ^ e τ * j τ)` and `∏ z_(τ⁺) ^ j τ`, `τ⁺ = pr (e τ) τ`, for a coupling
family (odd `e τ`, each coupling `z_τ ^ p ^ e τ * z_(τ⁺)`, `τ ∈ Φ₀`, of strictly lowest degree among
the `z_τ₁ ^ p ^ a * z_(τ⁺)` with `τ₁ ∈ Φ₀`, `a` odd and `pr a τ₁ = τ⁺`). Let `F = W exp (κ Ξ)` over
`ℂ_[p]`, with `W` integral and a unit, `l a 0` a unit for odd `a`, and `κ ∈ ℂ_[p]` of negative
valuation `v(κ)`. Let `δ 0 = 1` and let `∏_c F(δ_c z) = U` be integral with constant term `1`. Then
the coefficient of `z' ^ ν' * z'' ^ ν''` in the product `G = F(z' + z'') ∏_(c ≠ 0) F(δ_c z')` given
by `couplingSubst δ` has valuation `|j| v(κ) - v(ν''!)`, where `|j| = ∑ j τ` and
`ν''! = ∏ (ν'' x)!`. -/
lemma IsCouplingFamily.norm_coeff_pairExponent {pr : ℕ → Φ → Φ} {Φ₀ : Finset Φ} {e : Φ → ℕ}
    {l : ℕ → ℕ → valRingCp p} (he : IsCouplingFamily pr Φ₀ e)
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0)) {κ : ℂ_[p]} (hκ : 1 < ‖κ‖)
    {W U : MvPowerSeries (Φ × Unit) (valRingCp p)} (hW : IsUnit W) (hU : U.constantCoeff = 1)
    {F : MvPowerSeries (Φ × Unit) ℂ_[p]}
    (hF : F = seriesToCp W * expSubst (κ • seriesToCp (couplingSum {a : ℕ | Odd a} pr l)))
    {n : ℕ} {δ : Fin (n + 1) → ℂ_[p]} (hδ : δ 0 = 1)
    (h_prod : ∏ c : Fin (n + 1), F.rescale (fun _ : Φ × Unit ↦ δ c) = seriesToCp U) (j : Φ → ℕ) :
    ‖∏ x : Φ × Unit, ((partnerDegree pr Φ₀ e j x)! : ℂ_[p])‖ *
        ‖coeff (pairExponent (powerDegree p Φ₀ e j) (partnerDegree pr Φ₀ e j))
          (∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F)‖ =
      ‖κ‖ ^ ∑ τ ∈ Φ₀, j τ := by
  classical
  -- Differentiating `G` in `z''` gives `κ ^ |j| g G` with `g ≡ ∏ (∂Ξ / ∂z_(τ⁺)) ^ j τ` at
  -- `z'' = 0`, where `G = U`; the coefficient of `z' ^ ν'` in `g U` is a unit.
  set ν' : Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : Φ × Unit →₀ ℕ := partnerDegree pr Φ₀ e j
  set G : MvPowerSeries ((Φ × Unit) × Fin 2) ℂ_[p] :=
    ∏ c : Fin (n + 1), copySubst (couplingSubst δ c) F with hG
  -- `ν'₀` is the exponent of `z' ^ ν'` in the two copies of the variables.
  set ν'₀ : (Φ × Unit) × Fin 2 →₀ ℕ := ν'.mapDomain fun x : Φ × Unit ↦ (x, 0) with hν'₀
  -- Step 1: the derivatives in `z''`, taken `j τ` times at each `τ⁺`.
  obtain ⟨g, hg_res, hg_jet⟩ := exists_jet_prod_copySubst_couplingSubst hκ hW
    constantCoeff_couplingSum hF hδ hG (fun i : Σ _ : Φ, ℕ ↦ (pr (e i.1) i.1, ()))
    (Φ₀.sigma fun τ : Φ ↦ range (j τ))
  have h_jet : jet ℂ_[p] (.monomial (pairExponent ν' ν'') 1) G =
      κ ^ (∑ τ ∈ Φ₀, j τ) * jet ℂ_[p] (.monomial ν'₀ 1) (seriesToCp g * G) := by
    simp only [← monomial_mul_prod_X_partner pr Φ₀ e j ν', hg_jet, card_sigma, card_range, ν'',
      hν'₀]
  -- Step 2: put `z'' = 0`.
  let ι : Φ × Unit ↪ (Φ × Unit) × Fin 2 := Function.Embedding.sectL (Φ × Unit) 0
  have hG_zero : killCompl ι G = seriesToCp U := by
    simp [G, ι, killCompl_copySubst, couplingSubst, ← h_prod]
  have hg_zero : (killCompl ι g).map (residue (valRingCp p)) = ∏ τ ∈ Φ₀,
      (pderiv (pr (e τ) τ, ()) (couplingSum {a : ℕ | Odd a} pr l)).map
        (residue (valRingCp p)) ^ j τ := by
    simp only [ι, hg_res, prod_sigma, prod_const, card_range]
  have h_unit : ‖coeff ν'₀ (seriesToCp g * G)‖ = 1 := by
    rw [show ν'₀ = ν'.embDomain ι from (Finsupp.embDomain_eq_mapDomain ι ν').symm,
      ← coeff_killCompl, map_mul, hG_zero, killCompl_map, ← map_mul,
      he.norm_coeff_powerDegree hl hg_zero hU]
  -- Step 3: pass from jets to coefficients and divide by `ν'!`.
  have h_fact : (ν'₀.prod fun (_ : (Φ × Unit) × Fin 2) (n : ℕ) ↦ (n ! : ℂ_[p])) =
      ∏ x : Φ × Unit, ((ν' x)! : ℂ_[p]) := by
    simp [hν'₀, Finsupp.prod_mapDomain_index_inj (Prod.mk_left_injective _), Finsupp.prod_fintype]
  rw [jet_monomial, jet_monomial, prod_factorial_pairExponent, h_fact] at h_jet
  have h_div : (∏ x : Φ × Unit, ((ν'' x)! : ℂ_[p])) * coeff (pairExponent ν' ν'') G =
      κ ^ (∑ τ ∈ Φ₀, j τ) * coeff ν'₀ (seriesToCp g * G) :=
    mul_left_cancel₀ (prod_ne_zero_iff.2 fun x _ ↦ cast_ne_zero.2 (factorial_ne_zero (ν' x)))
      (by linear_combination h_jet)
  rw [← norm_mul, h_div, norm_mul, h_unit, mul_one, norm_pow]

end couplings

namespace CMLattice

variable {d : ℕ} [PrimeSevenModEight d] (C : CMLattice d) {p : ℕ} [Fact p.Prime]

/-- Let `d` be a prime `≡ 7 mod 8` (the class `PrimeSevenModEight d`). At a prime `p` inert in
`ℚ(√-d)` (that is, `(p / d) = -1`), `ρ_p (p + 1) = 1 / (p - 1)` for
`ρ_p = varpiValuation d p = 1 / (p² - 1)`. -/
lemma varpiValuation_mul_add_one_of_inert (h_inert : chiK d p = -1) :
    varpiValuation d p * (p + 1) = 1 / (p - 1) := by
  have hp : (1 : ℝ) < p := mod_cast Fact.out (p := p.Prime).one_lt
  rw [varpiValuation_of_inert h_inert, show (p : ℝ) ^ 2 - 1 = (p - 1) * (p + 1) by ring]
  field_simp [sub_ne_zero.2 hp.ne']

/-- Let `d` be a prime `≡ 7 mod 8` and let the prime `p` be inert in `ℚ(√-d)`, that is, the Legendre
symbol `chiK d p = (p / d)` is `-1`. If `v(ϖ) = ρ_p = varpiValuation d p = 1 / (p² - 1)`, then
`ϖ ^ (p + 1) / p` has valuation `1 / (p - 1) - 1`. -/
lemma norm_pow_div_of_inert {ϖ : ℂ_[p]} (h_inert : chiK d p = -1)
    (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p)) :
    ‖ϖ ^ (p + 1) / p‖ = p ^ (1 - 1 / (p - 1) : ℝ) := by
  have hp_pos : (0 : ℝ) < p := cast_pos.2 (Fact.out : p.Prime).pos
  have h_exponent : -varpiValuation d p * (p + 1 : ℕ) = -(1 / (p - 1) : ℝ) := by
    rw [neg_mul, cast_add_one, varpiValuation_mul_add_one_of_inert h_inert]
  calc ‖ϖ ^ (p + 1) / p‖ = (p : ℝ) ^ (-varpiValuation d p * (p + 1 : ℕ)) * p := by
        rw [norm_div, norm_pow, hϖ, norm_p_eq_inv, div_inv_eq_mul, Real.rpow_mul_natCast hp_pos.le]
    _ = p ^ (1 - 1 / (p - 1) : ℝ) := by
        rw [h_exponent, ← Real.rpow_add_one hp_pos.ne', neg_add_eq_sub]

/-- Let `d` be a prime `≡ 7 mod 8` and let the prime `p > 2` be inert in `ℚ(√-d)`. If `ϖ ∈ ℂ_[p]`
has valuation `ρ_p = varpiValuation d p = 1 / (p² - 1)`, then `ϖ ^ (p + 1) / p` has negative
valuation, that is, norm greater than `1`. -/
lemma one_lt_norm_pow_div_of_inert {ϖ : ℂ_[p]} (h_inert : chiK d p = -1)
    (hp : 2 < p) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p)) : 1 < ‖ϖ ^ (p + 1) / p‖ := by
  have hp_two : (2 : ℝ) < p := mod_cast hp
  rw [norm_pow_div_of_inert h_inert hϖ]
  refine Real.one_lt_rpow (by linarith) (sub_pos.2 ?_)
  rw [div_lt_one (by linarith)]
  linarith

omit [PrimeSevenModEight d] in
/-- Let `C : CMLattice d` be a CM lattice, let `θ` be the series over `ℂ_[p]` of its normalized
theta function `C.θ`, and suppose that `Θ = C.thetaProd μ m = ∏ θ(μ_i z) ^ m i` has the exponential
factorization `Θ(ϖ z) = W exp (κ Ξ)` with scalars `ϖ`, `κ ∈ ℂ_[p]`, integral series `W`, `Ξ` and
`Ξ(0) = 0`. Then `W` is a unit, since its constant term is `Θ(0) = 1`. -/
lemma isUnit_of_rescale_thetaProd_eq [PadicPlace p] {J X : Type} [Fintype J] [Fintype X]
    {μ : J → X → ℂ_[p]} {m : J → ℕ} {ϖ κ : ℂ_[p]} {W Ξ : MvPowerSeries X (valRingCp p)}
    (hΞ : Ξ.constantCoeff = 0)
    (hW : (C.thetaProd μ m).rescale (fun _ : X ↦ ϖ) = seriesToCp W * expSubst (κ • seriesToCp Ξ)) :
    IsUnit W := by
  have h_const : (W.constantCoeff : ℂ_[p]) = 1 := by
    simpa [constantCoeff_thetaProd, constantCoeff_subst_of_constantCoeff_eq_zero, hΞ] using
      (congrArg (coeff 0) hW).symm
  rw [isUnit_iff_constantCoeff, isUnit_integer_iff_norm_eq_one, h_const, norm_one]

/-- Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, let the linear forms `μ` be integral, let
`Θ = C.thetaProd μ m = ∏ θ(μ_i z) ^ m i`, where `θ` is the series over `ℂ_[p]` of the normalized
theta function `C.θ` (`PadicPlace p` fixes an embedding of `ℂ` in `ℂ_[p]`), and let `v(ϖ) ≥ ρ_p`,
where `ρ_p = varpiValuation d p` is `1 / (p - 1)`, `1 / (p² - 1)`, `1 / (2 p - 2)` for `p` split,
inert, ramified in `ℚ(√-d)`. There are six integral `δ_c` with `δ 0 = 1` such that `∏ Θ(δ_c ϖ z)`
is integral with constant term `1`. -/
lemma exists_prod_rescale_rescale_thetaProd_eq [PadicPlace p] {J X : Type} [Fintype J]
    [Fintype X] {μ : J → X → ℂ_[p]} (m : J → ℕ) {ϖ : ℂ_[p]}
    (hμ : ∀ (i : J) (x : X), ‖μ i x‖ ≤ 1) (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p)) :
    ∃ (δ : Fin 6 → ℂ_[p]) (U : MvPowerSeries X (valRingCp p)),
      δ 0 = 1 ∧ (∀ c : Fin 6, ‖δ c‖ ≤ 1) ∧ U.constantCoeff = 1 ∧
      ∏ c : Fin 6, ((C.thetaProd μ m).rescale fun _ : X ↦ ϖ).rescale (fun _ : X ↦ δ c) =
        seriesToCp U := by
  -- the product lies in `C.multiSeriesRing μ`, whose rescaled series are integral
  obtain ⟨δ, hδ, h_mem, -, h_const⟩ : ∃ δ : Fin 6 → ℤ_[p], δ 0 = 1 ∧
      C.scaledThetaProd μ m δ ∈ C.multiSeriesRing μ ∧
      (∃ V ∈ C.multiSeriesRing μ, C.scaledThetaProd μ m δ * V = 1) ∧
      constantCoeff (C.scaledThetaProd μ m δ) = 1 := C.exists_scaledThetaProd_mem_mul_eq_one μ m
  obtain ⟨U, hU : seriesToCp U = (C.scaledThetaProd μ m δ).rescale fun _ : X ↦ ϖ⟩ :=
    C.rescale_mem_range_seriesToCp_of_mem_multiSeriesRing hμ hϖ h_mem
  have hU_const : (U.constantCoeff : ℂ_[p]) = 1 := by simpa [h_const] using congrArg (coeff 0) hU
  refine ⟨fun c ↦ algebraMap ℚ_[p] ℂ_[p] (δ c), U, by simp [hδ], fun c ↦ ?_,
    Subtype.ext hU_const, ?_⟩
  · simpa using (δ c).norm_le_one
  · simp only [hU, scaledThetaProd, map_prod, rescale_rescale, mul_comm]

/-- Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, and let `θ`, `y` be the series over `ℂ_[p]`
of the normalized theta function `C.θ` and of the function `C.translatedY` of `℘` and `℘'` at
`z + t`. Let `Θ = C.thetaProd μ m = ∏ θ(μ_i z) ^ m i` for integral linear forms `μ_i`. The ring
`C.multiSeriesRing μ` consists of the integral series in the `y(μ_i z)`.

Let `p > 2` be inert, and let `Θ` have the normal form `Θ(ϖ z) = W exp (ϖ ^ (p + 1) / p * ∑ l a b •
Γ_a ^ p ^ b)` with `W` integral, `a` odd in the sum, `Γ_a` the sum of all
`z_τ ^ p ^ a * z_(pr a τ)`, `v(ϖ) = ρ_p = varpiValuation d p` and with `l a 0` a unit for odd `a`.
For a coupling family (odd `e τ`, each coupling `z_τ ^ p ^ e τ * z_(τ⁺)`, `τ ∈ Φ₀`,
`τ⁺ = pr (e τ) τ`, of strictly lowest degree among the `z_τ₁ ^ p ^ a * z_(τ⁺)` with `τ₁ ∈ Φ₀`, `a`
odd and `pr a τ₁ = τ⁺`) let `ν = ν' + ν''` be the degree of `∏ (z_τ ^ p ^ e τ * z_(τ⁺)) ^ j τ`, with
`ν' = powerDegree p Φ₀ e j` and `ν'' = partnerDegree pr Φ₀ e j`. Let `val₆(ν)` be the least
valuation of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over six copies, with
`H_c ∈ C.multiSeriesRing μ`. Then `v(ν''!) + val₆(ν) ≤ |j| / (p - 1) - |j| - ρ_p |ν|` with
`|j| = ∑ j τ` and `ν''! = ∏ (ν'' x)!`. -/
lemma leastValLE_partnerDegree_of_isCouplingFamily [PadicPlace p] {J Φ : Type}
    [Fintype J] [Fintype Φ] {μ : J → Φ × Unit → ℂ_[p]} {m : J → ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]}
    {l : ℕ → ℕ → valRingCp p} {Φ₀ : Finset Φ} {e : Φ → ℕ} (h_inert : chiK d p = -1) (hp : 2 < p)
    (hμ : ∀ (i : J) (x : Φ × Unit), ‖μ i x‖ ≤ 1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0))
    (hΘ : HasNormalForm (partnerExponents d p) pr ϖ l (C.thetaProd μ m))
    (he : IsCouplingFamily pr Φ₀ e) (j : Φ → ℕ) :
    C.LeastValLE μ m 6 (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j)
      ((∑ τ ∈ Φ₀, (j τ : ℝ)) / (p - 1) - ∑ τ ∈ Φ₀, (j τ : ℝ) -
        varpiValuation d p * (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j).degree -
        ∑ x : Φ × Unit, (padicValNat p (partnerDegree pr Φ₀ e j x)! : ℝ)) := by
  classical
  -- Substitute `z_0 = z' + z''` and `z_c = δ_c z'` in `∏ Θ(z_c)` and scale by `ϖ`; the coefficient
  -- of `z' ^ ν' * z'' ^ ν''` is given by `norm_coeff_pairExponent`.
  set ν' : Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : Φ × Unit →₀ ℕ := partnerDegree pr Φ₀ e j
  set ρ : ℝ := varpiValuation d p
  have hp_pos : (0 : ℝ) < p := by positivity
  rw [partnerExponents_of_inert h_inert] at hΘ
  obtain ⟨W, hW : (C.thetaProd μ m).rescale (fun _ : Φ × Unit ↦ ϖ) = seriesToCp W *
      expSubst ((ϖ ^ (p + 1) / p) • seriesToCp (couplingSum {a : ℕ | Odd a} pr l))⟩ := hΘ
  have hW_unit : IsUnit W := C.isUnit_of_rescale_thetaProd_eq constantCoeff_couplingSum hW
  have h_norm : ‖ϖ ^ (p + 1) / p‖ = p ^ (1 - 1 / (p - 1) : ℝ) :=
    norm_pow_div_of_inert h_inert hϖ
  -- The coefficient for the scaled series `Θ(ϖ z)`, with `∏ Θ(δ_c ϖ z) = U` integral.
  obtain ⟨δ, U, hδ_zero, hδ_le, hU_const, h_prod⟩ :
      ∃ (δ : Fin 6 → ℂ_[p]) (U : MvPowerSeries (Φ × Unit) (valRingCp p)),
        δ 0 = 1 ∧ (∀ c : Fin 6, ‖δ c‖ ≤ 1) ∧ U.constantCoeff = 1 ∧
        ∏ c : Fin 6, ((C.thetaProd μ m).rescale fun _ ↦ ϖ).rescale (fun _ ↦ δ c) = seriesToCp U :=
    C.exists_prod_rescale_rescale_thetaProd_eq m hμ hϖ.le
  have h_scaled : ‖∏ x : Φ × Unit, ((ν'' x)! : ℂ_[p])‖ * ‖coeff (pairExponent ν' ν'')
      (∏ c : Fin 6, copySubst (couplingSubst δ c) ((C.thetaProd μ m).rescale fun _ ↦ ϖ))‖ =
        ‖ϖ ^ (p + 1) / p‖ ^ ∑ τ ∈ Φ₀, j τ :=
    he.norm_coeff_pairExponent hl (one_lt_norm_pow_div_of_inert h_inert hp hϖ)
      hW_unit hU_const hW hδ_zero h_prod j
  -- Undoing the scaling by `ϖ` lowers the valuation by `ρ_p |ν|`.
  set G : MvPowerSeries ((Φ × Unit) × Fin 2) ℂ_[p] :=
    ∏ c : Fin 6, copySubst (couplingSubst δ c) (C.thetaProd μ m) with hG
  set valFact : ℝ := ∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ) with h_valFact
  set sumJ : ℝ := ∑ τ ∈ Φ₀, (j τ : ℝ) with h_sumJ
  have h_degree : (pairExponent ν' ν'').degree = (ν' + ν'').degree := by
    rw [← mapDomain_fst_pairExponent, Finsupp.degree_mapDomain]
  have h_fact : ‖∏ x : Φ × Unit, ((ν'' x)! : ℂ_[p])‖ = p ^ (-valFact) := by
    simp [h_valFact, norm_natCast_eq_inv_pow_padicValNat, factorial_ne_zero,
      Real.rpow_neg hp_pos.le, ← cast_sum, prod_pow_eq_pow_sum]
  have h_rpow : p ^ (-valFact + -ρ * (ν' + ν'').degree) * ‖coeff (pairExponent ν' ν'') G‖ =
      p ^ ((1 - 1 / (p - 1)) * sumJ) := by
    rw [coeff_prod_copySubst_rescale, norm_mul, norm_pow, h_degree, h_fact, hϖ, h_norm] at h_scaled
    rw [Real.rpow_add hp_pos, Real.rpow_mul_natCast hp_pos.le, mul_assoc, h_scaled, h_sumJ,
      ← cast_sum, Real.rpow_mul_natCast hp_pos.le]
  -- Solve for the norm of the coefficient.
  rw [mul_comm, ← eq_div_iff (by positivity), ← Real.rpow_sub hp_pos] at h_rpow
  -- The substitution is integral, so this coefficient bounds `val₆(ν)`.
  have h_le : (p : ℝ) ^ (-(sumJ / (p - 1) - sumJ - ρ * (ν' + ν'').degree - valFact)) ≤
      ‖coeff (pairExponent ν' ν'') (∏ c, copySubst (couplingSubst δ c) (1 * C.thetaProd μ m))‖ := by
    simp only [one_mul, ← hG, h_rpow]
    exact le_of_eq (by ring_nf)
  simpa only [mapDomain_fst_pairExponent] using
    leastValLE_of_copySubst (norm_couplingSubst_le_one hδ_le) (fun _ ↦ one_mem _) h_le

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- Couplings. Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, let `θ` be the series over `ℂ_[p]`
of its normalized theta function `C.θ`, let `p > 2` be inert in `ℚ(√-d)`, let the linear forms `μ`
be integral, and let the theta product `Θ = C.thetaProd μ m = ∏ θ(μ_i z) ^ m i` have the normal form
`Θ(ϖ z) = W exp (ϖ ^ (p + 1) / p * ∑ l a b • Γ_a ^ p ^ b)` with `W` integral, `a` odd in the sum,
`Γ_a` the sum of all `z_τ ^ p ^ a * z_(pr a τ)`, `v(ϖ) = ρ_p = varpiValuation d p` and `l a 0` a
unit for odd `a`. For a coupling family (odd `e τ`, each coupling `z_τ ^ p ^ e τ * z_(τ⁺)`,
`τ ∈ Φ₀`, `τ⁺ = pr (e τ) τ`, of strictly lowest degree among those with the partner `τ⁺`) let `ν'`
and `ν''` be the degrees of `∏ z_τ ^ (p ^ e τ * j τ)` and `∏ z_(τ⁺) ^ j τ`, and `ν = ν' + ν''`. Let
`val₆(ν)` be the least valuation of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over
six copies, with `H_c` in the ring `C.multiSeriesRing μ` of integral series in the `y(μ_i z)`, where
`y` is the series of `C.translatedY`. Then `val₆(ν) ≤ -|j|` and
`v(ν'! ν''!) + val₆(ν) ≤ γ_p |ν| - |j|`, where `|j| = ∑ j τ` and
`γ_p = gammaPrime d p = 1 / (p - 1) - ρ_p = p / (p² - 1)`. -/
lemma leastValLE_six_of_isCouplingFamily [PadicPlace p] {J Φ : Type}
    [Fintype J] [Fintype Φ] {μ : J → Φ × Unit → ℂ_[p]} {m : J → ℕ} {pr : ℕ → Φ → Φ} {ϖ : ℂ_[p]}
    {l : ℕ → ℕ → valRingCp p} {Φ₀ : Finset Φ} {e : Φ → ℕ} (h_inert : chiK d p = -1) (hp : 2 < p)
    (hμ : ∀ (i : J) (x : Φ × Unit), ‖μ i x‖ ≤ 1) (hϖ : ‖ϖ‖ = p ^ (-varpiValuation d p))
    (hl : ∀ a : ℕ, Odd a → IsUnit (l a 0))
    (hΘ : HasNormalForm (partnerExponents d p) pr ϖ l (C.thetaProd μ m))
    (he : IsCouplingFamily pr Φ₀ e) (j : Φ → ℕ) :
    C.LeastValLE μ m 6 (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j) (-∑ τ ∈ Φ₀, (j τ : ℝ)) ∧
    C.LeastValLE μ m 6 (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j)
      (gammaPrime d p * (powerDegree p Φ₀ e j + partnerDegree pr Φ₀ e j).degree -
        ∑ τ ∈ Φ₀, (j τ : ℝ) -
        ∑ x : Φ × Unit, (padicValNat p (powerDegree p Φ₀ e j x)! : ℝ) -
        ∑ x : Φ × Unit, (padicValNat p (partnerDegree pr Φ₀ e j x)! : ℝ)) := by
  set ν' : Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : Φ × Unit →₀ ℕ := partnerDegree pr Φ₀ e j
  set ρ : ℝ := varpiValuation d p
  set sumJ : ℝ := ∑ τ ∈ Φ₀, (j τ : ℝ) with h_sumJ
  have h_val : C.LeastValLE μ m 6 (ν' + ν'') (sumJ / (p - 1) - sumJ - ρ * (ν' + ν'').degree -
      ∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ)) :=
    C.leastValLE_partnerDegree_of_isCouplingFamily h_inert hp hμ hϖ hl hΘ he j
  have h_degree : ((ν' + ν'').degree : ℝ) = ν'.degree + sumJ := by
    simp [ν'', sumJ, degree_partnerDegree]
  refine ⟨h_val.mono ?_, h_val.mono ?_⟩
  · -- `|ν| ≥ (p + 1) |j|` and `ρ_p (p + 1) = 1 / (p - 1)`
    have h_power : p * sumJ ≤ ν'.degree := by
      rw [degree_powerDegree, cast_sum, h_sumJ, mul_sum]
      exact sum_le_sum fun τ hτ ↦
        mod_cast Nat.mul_le_mul_right (j τ) (le_self_pow (he.odd τ hτ).pos.ne' p)
    have h_scale : sumJ / (p - 1) ≤ ρ * (ν' + ν'').degree := by
      rw [h_degree, ← one_div_mul_eq_div, ← varpiValuation_mul_add_one_of_inert h_inert, mul_assoc,
        _root_.add_one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add_left h_power _) (varpiValuation_nonneg d p)
    linarith [show 0 ≤ ∑ x : Φ × Unit, (padicValNat p (ν'' x)! : ℝ) by positivity]
  · -- `v(ν'!) ≤ |ν'| / (p - 1)` and `|ν| = |ν'| + |j|`
    have h_legendre : ∑ x : Φ × Unit, (padicValNat p (ν' x)! : ℝ) ≤ ν'.degree / (p - 1) := by
      rw [Finsupp.degree_eq_sum, cast_sum, Finset.sum_div]
      exact sum_le_sum fun x _ ↦ (padicValNat_factorial_mem_Icc (Nat.lt_pow_self (by lia))).2
    rw [gammaPrime, sub_mul, one_div_mul_eq_div, h_degree, add_div]
    linarith

end CMLattice

end New

end GrhPort5

-- New.Derivatives.Sharpness.Cases
section GrhPort6

/-!
# The valuation bound `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)` for every prime

Let `w` be a tight frame of length `M` with a linear form of unit coefficients, and let `val₆` and
`val₁₂` be the least valuations on six and twelve copies along `w`. This file proves the bound
`v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)` for every prime `p` and every degree `l` near the weights,
that is, with `κ(τ) ≤ l_τ ≤ κ(τ) + x ^ 42` at all places `τ`. Here `v` is the `p`-adic valuation,
`l! = ∏ l_τ!`, and `x = D.x` is the length of the prime sum.

## Main definitions and results

* `New.Parameters.resolutionForms`: the linear forms of a resolution, read in `ℂ_p`.
* `New.Data.isResolution_resolutionVectors`: a tight frame of length `M`, divided by an integer of
  `K` of norm `M`, is a resolution of the identity.
* `New.Data.leastValLE_six_zero_of_inert`: at an inert prime, `val₆(ν) ≤ 0` in all degrees.
* `New.Data.exists_hasNormalForm_resolutionForms`: at an inert prime the theta product along the
  frame has a normal form with unit leading coefficients.
* `New.Data.leastValLE_twelve`: `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)` for every prime `p`.

Notions from other files:
* `IsTightFrame w c M`: the `w_i` lie in the lattice `𝔞₀` of `E` and satisfy
  `∑ c_i σ(w_i) conj (τ(w_i)) = M δ_(σ τ)` for all places `σ`, `τ` of the CM type.
* `C.LeastValLE μ c n ν r`: `val_n(ν) ≤ r`, where `val_n(ν)` is the least valuation of a coefficient
  of degree `ν` in a product of `n` copies of `Θ = ∏ θ(μ_i z) ^ c_i` times integral series.
* `chiK P.d p`: the character of `K = ℚ(√-d)`; it is `1`, `-1`, `0` for split, inert, ramified `p`.
* `gammaPrime P.d p`, `partnerExponents P.d p`: the rate `γ_p`, and the set `I_p°` of exponents (the
  odd numbers if `p` is inert, all numbers if `p = d`); `I_p` consists of its positive elements.
* `D.weight τ`, `P.partner D.towerExp p e τ`: the weight `κ(τ)` and the partner `-p ^ e * τ` of a
  place `τ`.
* `l₀ = New.l₀ D.towerExp`: the range of exponents in which the `b`-places are sparse.
* `D.localPrimeSumTotal p`, `D.lossProduct l_τ`: the predicted valuation
  `S_p = ∑ D.localPrimeSum p κ(τ) τ`, and the product `B_τ` of the `n♯ = D.lossFactorCount` integers
  after `(l_τ - n♯)₊`.
* `P.cmCurve`: the curve `ℂ / Ω₀ 𝓞_K`, whose theta series is `θ`.
-/

/-!
## Least valuations along a tight frame at non-split primes

A prime that does not split in `K` does not divide `q₁ M`, where `q₁ = D.q₁`.
-/

section SharpnessFrame

open MvPowerSeries Finset Nat ComplexConjugate NumberField

namespace New
variable {p : ℕ} [Fact p.Prime]

/-- If `N y` is an algebraic integer for a natural number `N` prime to `p`, then `y` is integral at
all places above `p`. -/
lemma isIntegralAbove_of_isIntegral_mul {E : Type} [Field E] [CMType E] {N : ℕ} {y : E}
    (hN : ¬p ∣ N) (hy : IsIntegral ℤ (N * y)) : IsIntegralAbove p y := by
  intro v hv
  have hN_val : v.valuation E (N : E) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 E) E), v.valuation_eq_one_iff_notMem]
    exact mt (v.natCast_mem_iff_dvd hv).1 hN
  have h_val : v.valuation E (N * y) ≤ 1 := v.valuation_le_one (⟨N * y, hy⟩ : 𝓞 E)
  rwa [map_mul, hN_val, one_mul] at h_val

variable [PadicPlace p] {J : Type} [Fintype J]

/-- Multiplying the linear forms `μ_j` by `s` turns the product `Θ(z) = ∏ θ(μ_j z) ^ m j` of copies
of the theta series of `C` into `Θ(s z)`. -/
lemma CMLattice.thetaProd_smul {d : ℕ} (C : CMLattice d) {X : Type} [Fintype X]
    (μ : J → X → ℂ_[p]) (m : J → ℕ) (s : ℂ_[p]) :
    C.thetaProd (s • μ) m = (C.thetaProd μ m).rescale fun _ : X ↦ s := by
  simp only [thetaProd, map_prod, map_pow, rescale_subst_linearSeries,
    subst_rescale_eq_subst_smul _ (.of_constantCoeff_zero (constantCoeff_linearSeries _))]
  simp [linearSeries, smul_sum, smul_smul]

/-- For a family `w` in the field `E = P.E s`, the linear forms `μ_i z = ∑ μ_(i τ) z_τ` with the
coefficients `μ_(i τ) = periodFactor * conj (τ (w i))` at the places `τ`, read in `ℂ_p` by the
homomorphism `ιₚ : ℂ → ℂ_p`. The complex number `periodFactor = P.periodFactor s` normalises the
Taylor series of theta functions. For a tight frame `w` of length `π π̄` these are the forms
`𝔰 u† z = 𝔰 ∑ conj (τ u) z_τ` of the resolution `u = w / π̄`, with `𝔰 = π * periodFactor`. -/
noncomputable def Parameters.resolutionForms (P : Parameters) (s : ℕ) (w : J → P.E s) (i : J)
    (x : P.Φ s × Unit) : ℂ_[p] :=
  ιₚ (P.periodFactor s * conj (New.Φ x.1 (w i)))

namespace Data

variable {P : Parameters}

/-- The vectors `u = w / π̄_M` of `E¹`, where the integer `π̄_M = D.piMBar` of `K` has norm
`M = D.M`. -/
noncomputable def resolutionVectors (D : Data P) (w : J → D.E) (i : J) (_ : Unit) : D.E :=
  w i / algebraMap P.K (P.E D.towerExp) D.piMBar

/-- The scale `𝔰 = periodFactor * π_M` of the Taylor series, read in `ℂ_p`, where `π_M` is the
conjugate of `D.piMBar`. -/
noncomputable def taylorScale (D : Data P) : ℂ_[p] :=
  ιₚ (P.periodFactor D.towerExp * conj (D.piMBar : ℂ))

lemma piMBar_mul_conj (D : Data P) : D.piMBar * conj (D.piMBar : ℂ) = D.M := by
  simpa [M] using congrArg (fun z : 𝓞 P.K ↦ (z : ℂ)) D.piMBar_mul_star

lemma coe_piMBar_ne_zero (D : Data P) : (D.piMBar : ℂ) ≠ 0 :=
  left_ne_zero_of_mul (D.piMBar_mul_conj.trans_ne (cast_ne_zero.2 (NeZero.ne D.M)))

/-- The period scale `π_M * jetScale` has the squared modulus `M / Ω`. Here `π_M` is the complex
conjugate of `D.piMBar`, `jetScale = periodFactor * √(2π / √d) / Ω₀` is the scale of the Taylor
series of theta functions, `M = D.M` is the level, and
`Ω = P.bigOmega D.towerExp = exp (γ - Re L′/L(1, χ_K)) * 2π / rd_E`, with `γ` Euler's constant and
`rd_E` the root discriminant of `E`. -/
lemma norm_conj_piMBar_mul_jetScale_sq (D : Data P) :
    ‖conj (D.piMBar : ℂ) * P.jetScale D.towerExp‖ ^ 2 = D.M / P.bigOmega D.towerExp := by
  have h_norm : ‖conj (D.piMBar : ℂ)‖ ^ 2 = D.M := by
    rw [Complex.norm_conj, ← Complex.normSq_eq_norm_sq]
    exact_mod_cast (Complex.mul_conj _).symm.trans D.piMBar_mul_conj
  rw [norm_mul, mul_pow, h_norm, P.norm_jetScale_sq, div_eq_mul_inv]

omit [Fintype J] in
lemma phi_resolutionVectors (D : Data P) {w : J → D.E} (τ : D.Φ) (i : J) :
    New.Φ τ (D.resolutionVectors w i ()) = New.Φ τ (w i) / D.piMBar := by
  rw [resolutionVectors, map_div₀, P.phi_algebraMap]

/-- Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E`, a cyclotomic
extension of the imaginary quadratic field `K = ℚ(√-d)` (`d = P.d`), and the places `τ ∈ D.Φ` of
its CM type. Let `w` be a tight frame of length `M = D.M` with multiplicities `c`: the `w_i` lie in
the lattice `𝔞₀` of `E`, and `∑ c_i σ(w_i) conj (τ(w_i)) = M δ_(σ τ)` for all `σ, τ ∈ D.Φ`. Then
the vectors `u_i = w_i / π̄_M`, where the integer `π̄_M = D.piMBar` of `K` has norm `M`, are a
resolution of the identity: `z = ∑ c_i (u_i† z) u_i` for all complex vectors `z` indexed by the
places, where `u_i† z = ∑ conj (τ u_i) z_τ` is a sum over the places `τ`. -/
lemma isResolution_resolutionVectors (D : Data P) {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) : IsResolution (D.resolutionVectors w) c := by
  rintro ⟨σ, ⟨⟩⟩ ⟨τ, ⟨⟩⟩
  have h_gram : ∑ i : J, c i * (New.Φ σ (w i) * conj (New.Φ τ (w i))) =
      if σ = τ then (D.M : ℂ) else 0 := hw.sum_mul_conj σ τ
  calc ∑ i : J, c i * (New.Φ σ (D.resolutionVectors w i ()) * dagger (D.resolutionVectors w i)
         (τ, ()))
      = (∑ i : J, c i * (New.Φ σ (w i) * conj (New.Φ τ (w i)))) / D.M := by
        simp only [sum_div, dagger, phi_resolutionVectors, map_div₀, _root_.div_mul_div_comm,
          piMBar_mul_conj, mul_div_assoc]
    _ = if (σ, ()) = (τ, ()) then 1 else 0 := by simp [h_gram, ite_div, NeZero.ne D.M]

omit [Fintype J] in
/-- The forms of `w` are the scale `𝔰 = D.taylorScale` times the forms `z ↦ u† z` of the vectors
`u_i = w_i / π̄_M`. -/
lemma resolutionForms_eq_smul (D : Data P) {w : J → D.E} :
    P.resolutionForms D.towerExp w = (D.taylorScale : ℂ_[p]) • daggerForms
      (D.resolutionVectors w) := by
  ext i ⟨τ, ⟨⟩⟩
  simp only [Parameters.resolutionForms, taylorScale, daggerForms, dagger, Pi.smul_apply,
    smul_eq_mul,
    phi_resolutionVectors, ← map_mul ιₚ, map_div₀ (starRingEnd ℂ)]
  rw [mul_assoc, mul_div_cancel₀ _ ((map_ne_zero _).2 D.coe_piMBar_ne_zero)]

/-- A prime `p` that does not split in `K` (`χ_K(p) ≠ 1`) does not divide `q₁ M`, where `q₁ = D.q₁`
is the order of the root of unity that generates `E` over `K` and the level `M = D.M` is the
product of the two primes `D.levelPrime i`. -/
lemma not_dvd_q₁_mul_M (D : Data P) (h_nonsplit : chiK P.d p ≠ 1) : ¬p ∣ D.q₁ * D.M := by
  have hp : p.Prime := Fact.out
  have h_level (i : Fin 2) : ¬p ∣ D.levelPrime i := fun h_dvd ↦ by
    obtain rfl : p = D.levelPrime i := (prime_dvd_prime_iff_eq hp (D.levelPrime_prime i)).1 h_dvd
    exact h_nonsplit (Parameters.chiK_eq_one_of_modEq_one (D.levelPrime_modEq_one i))
  exact hp.not_dvd_mul (fun h_dvd ↦ h_nonsplit (P.chiK_eq_one_of_dvd hp h_dvd))
    (hp.not_dvd_mul (h_level 0) (h_level 1))

/-- Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` over the
imaginary quadratic field `K = ℚ(√-d)` (`d = P.d`). Let `w` be a tight frame of length `M = D.M`
with multiplicities `c`: the `w_i` lie in the lattice `𝔞₀` of `E`, and
`∑ c_i σ(w_i) conj (τ(w_i)) = M δ_(σ τ)` for all places `σ`, `τ` of the CM type. Let `p` be a prime
that does not split in `K` (`χ_K(p) ≠ 1`). Then `u_i = w_i / π̄_M`, where `π̄_M = D.piMBar` has norm
`M`, is integral at every finite place `v` of `E` above `p`, that is, its `v`-adic absolute value is
at most `1`. -/
lemma isIntegralAbove_resolutionVectors (D : Data P) {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) (h_nonsplit : chiK P.d p ≠ 1) (i : J) (x : Unit) :
    IsIntegralAbove p (D.resolutionVectors w i x) := by
  cases x
  -- `q₁ M u = (q₁ w) π_M`, and `q₁ w` is an integer because `q₁ 𝔞₀ ⊆ 𝓞 E`
  refine isIntegralAbove_of_isIntegral_mul (D.not_dvd_q₁_mul_M h_nonsplit) ?_
  have h_int : IsIntegral ℤ (D.q₁ * w i) := by
    refine algebraMap_mem_Ô.1 ?_
    have h_mem_Ô : (D.q₁ : 𝔸f D.E) * P.α D.towerExp * finiteImage w i ∈ Ô D.E :=
      mul_mem P.q₁_mul_alpha_mem (hw.finiteImage_mem i)
    -- `finiteImage w i = α⁻¹ w_i`, so the idele `α` of `𝔞₀` cancels
    simpa [mul_assoc, finiteImage, WeilData.α] using h_mem_Ô
  have h_eq : (D.q₁ * D.M : ℕ) * D.resolutionVectors w i () =
      D.q₁ * w i * algebraMap P.K (P.E D.towerExp) (star D.piMBar : 𝓞 P.K) := by
    apply (New.Φ (1 : D.Φ)).injective
    simp only [map_mul, map_natCast, cast_mul D.q₁, phi_resolutionVectors, P.phi_algebraMap,
      show ((star D.piMBar : 𝓞 P.K) : ℂ) = conj (D.piMBar : ℂ) by simp, ← piMBar_mul_conj]
    field [D.coe_piMBar_ne_zero]
  rw [h_eq]
  exact h_int.mul (RingOfIntegers.isIntegral_coe (star D.piMBar)).algebraMap

/-- Let `D` be admissible data for the parameters `P`: the CM field `E = D.E` is generated over
`K = ℚ(√-d)` by a root of unity of order `q₁ = D.q₁`, and the level `M = D.M` is the product of the
two primes `D.levelPrime i`. For every prime `p` that does not divide `q₁ M` the scale
`𝔰 = D.taylorScale` is a `p`-adic unit. The scale is the complex number `periodFactor * π_M`, read
in `ℂ_p` by the homomorphism `ιₚ : ℂ → ℂ_p` of `PadicPlace p`. -/
lemma norm_taylorScale_eq_one_of_not_dvd (D : Data P) (h_not_dvd : ¬p ∣ D.q₁ * D.M) :
    ‖(D.taylorScale : ℂ_[p])‖ = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hN₁, hM⟩ : ¬p ∣ D.q₁ ∧ ¬p ∣ D.M := not_or.1 (mt hp.dvd_mul.2 h_not_dvd)
  -- `π_M` and `π̄_M` are integers whose product `M` is a unit
  have h_prod : ‖ιₚ (D.piMBar : ℂ)‖ * ‖ιₚ (conj (D.piMBar : ℂ))‖ = 1 := by
    rw [← norm_mul, ← map_mul, piMBar_mul_conj, map_natCast]
    exact (hp.coprime_iff_not_dvd.2 hM).norm_natCast_eq_one _
  have h_le : ‖ιₚ (D.piMBar : ℂ)‖ ≤ 1 := norm_ringOfIntegers_le (ιₚ.comp P.K.subtype) D.piMBar
  have h_conj : ‖ιₚ (conj (D.piMBar : ℂ))‖ = 1 :=
    (norm_ringOfIntegers_le (ιₚ.comp ((starRingEnd ℂ).comp P.K.subtype)) D.piMBar).antisymm
      (h_prod.ge.trans (mul_le_of_le_one_left (norm_nonneg _) h_le))
  rw [taylorScale, map_mul, norm_mul, P.norm_iota_periodFactor_eq_one _ hN₁, h_conj, one_mul]

/-- The scale `𝔰 = D.taylorScale` is a `p`-adic unit for every prime `p` that does not split in `K`
(`χ_K(p) ≠ 1`). -/
lemma norm_taylorScale (D : Data P) (h_nonsplit : chiK P.d p ≠ 1) :
    ‖(D.taylorScale : ℂ_[p])‖ = 1 :=
  D.norm_taylorScale_eq_one_of_not_dvd (D.not_dvd_q₁_mul_M h_nonsplit)

/-- Let `D` be admissible data for the parameters `P`, `p` a prime that is inert in `K = ℚ(√-d)`,
and `w` a tight frame of length `M = D.M` with multiplicities `c`. Then `val₆(ν) ≤ 0` for every
degree `ν`, a multi-index over the places `τ ∈ D.Φ`. -/
lemma leastValLE_six_zero_of_inert (D : Data P) {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) (h_inert : chiK P.d p = -1) (ν : D.Φ × Unit →₀ ℕ) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6 ν 0 := by
  have h_nonsplit : chiK P.d p ≠ 1 := by norm_num [h_inert]
  -- `∑ c_i τ(u_i) 𝔰 u_i† z = 𝔰 z_τ`, with integral coefficients `c_i τ(u_i)`
  let a (x : D.Φ × Unit) (i : J) : valRingCp p :=
    c i * ⟨ιₚ (New.Φ x.1 (D.resolutionVectors w i x.2)),
    (D.isIntegralAbove_resolutionVectors hw h_nonsplit i x.2).norm_le_one (ιₚ.comp (New.Φ x.1))⟩
  refine P.cmCurve.leastValLE_zero_of_span c (D.norm_taylorScale h_nonsplit) (a := a)
    (fun x y ↦ ?_) ν
  calc ∑ i, (a x i : ℂ_[p]) * P.resolutionForms D.towerExp w i y
      = D.taylorScale * ιₚ (∑ i, c i *
          (New.Φ x.1 (D.resolutionVectors w i x.2) * dagger (D.resolutionVectors w i) y)) := by
        simp [a, resolutionForms_eq_smul, daggerForms, mul_sum, mul_assoc, mul_left_comm]
    _ = if x = y then D.taylorScale else 0 := by
        simp [D.isResolution_resolutionVectors hw x y, apply_ite ιₚ]

/-- Let `D` be admissible data for the parameters `P` and `p` a prime that is inert in `K = ℚ(√-d)`.
For a tight frame `w` of length `M = D.M` with multiplicities `c`, the theta product
`Θ = ∏ θ(μ_i z) ^ c_i` of the curve `P.cmCurve` along the linear forms
`μ = P.resolutionForms D.towerExp w` has a normal form `Θ(ϖ z) = W exp (c_ϖ ∑ λ_(e j) Γ_e ^ p ^ j)`:
the series `W` in the variables `z_τ` and the numbers `λ_(e j) = lam e j` are integral,
`c_ϖ = ϖ ^ (p + 1) / p`, and `Γ_e` is the coupling `∑ z_τ ^ p ^ e * z_(-p ^ e * τ)` of the places
`τ` with their partners, for `e` in `partnerExponents P.d p`, the set of odd numbers. Moreover `ϖ`
has valuation `ρ_p = varpiValuation P.d p = 1 / (p² - 1)`, and `λ_(e 0)` is a unit for odd `e`. -/
lemma exists_hasNormalForm_resolutionForms (D : Data P) {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) (h_inert : chiK P.d p = -1) :
    ∃ (ϖ : ℂ_[p]) (lam : ℕ → ℕ → valRingCp p),
      ‖ϖ‖ = p ^ (-varpiValuation P.d p) ∧
      (∀ e : ℕ, Odd e → IsUnit (lam e 0)) ∧
      HasNormalForm (partnerExponents P.d p) (P.partner D.towerExp p) ϖ lam
        (P.cmCurve.thetaProd (P.resolutionForms D.towerExp w) c) := by
  have h_nonsplit : chiK P.d p ≠ 1 := by norm_num [h_inert]
  obtain ⟨ϖ, lam, hϖ, h_lam_unit, h_form⟩ := P.exists_hasNormalForm D.towerExp h_nonsplit
  have hΘ : HasNormalForm (partnerExponents P.d p) (P.partner D.towerExp p) ϖ lam
      (P.cmCurve.thetaProd (daggerForms (D.resolutionVectors w)) c) := by
    simpa only [mul_one] using h_form (D.resolutionVectors w) c
      (D.isResolution_resolutionVectors hw)
      (D.isIntegralAbove_resolutionVectors hw h_nonsplit) 1 (one_mem _)
  -- the scale `𝔰` is a unit, so it keeps the `λ_(e 0)` units
  let 𝔰 : valRingCp p := ⟨D.taylorScale, (D.norm_taylorScale h_nonsplit).le⟩
  have h𝔰 : IsUnit 𝔰 := isUnit_integer_iff_norm_eq_one.2 (D.norm_taylorScale h_nonsplit)
  refine ⟨ϖ, fun e j ↦ 𝔰 ^ ((p ^ e + 1) * p ^ j) * lam e j, hϖ,
    fun e he ↦ (h𝔰.pow _).mul (h_lam_unit h_inert e he), ?_⟩
  rw [resolutionForms_eq_smul, CMLattice.thetaProd_smul]
  exact hΘ.rescale 𝔰

/-- If `w`, taken `c i` times, is a tight frame with frame bound `M = D.M` (`IsTightFrame w c D.M`),
then every coefficient of the forms `P.resolutionForms D.towerExp w` has `p`-adic norm at most `1`,
for every prime `p`. -/
lemma norm_resolutionForms_le_one (D : Data P) {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) (i : J) (x : D.Φ × Unit) :
    ‖(P.resolutionForms D.towerExp w i x : ℂ_[p])‖ ≤ 1 :=
  Parameters.norm_periodFactor_mul_conj_le_one (hw.finiteImage_mem i) x.1

end Data

end New

end SharpnessFrame

/-!
## The valuation bound on twelve copies

For non-split `p`, six copies carry couplings and six supply the remaining degrees. The three cases
are split `p`, inert `p > k` (all places are coupled with exponent `1`) and non-split `p ≤ k` (the
couplings follow the near pairs `D.IsNearPair`). They cover all primes, as the ramified prime `d` is
at most `k = D.k`.
-/

section SharpnessCases

open MvPowerSeries Finset Nat New.Parameters New.CMLattice

namespace New.Data

variable {P : Parameters}

/-- The degree `l` is near the weights: `κ(τ) ≤ l_τ ≤ κ(τ) + x ^ 42` at every place `τ`, where
`l_τ = l (τ, ())`, `κ(τ) = D.weight τ` and `x = D.x`. -/
structure IsNearWeights (D : Data P) (l : D.Φ × Unit →₀ ℕ) : Prop where
  /-- The degree at `τ` is at least the weight `κ(τ)`. -/
  weight_le (τ : D.Φ) : (D.weight τ : ℝ) ≤ l (τ, ())
  /-- The degree at `τ` exceeds the weight `κ(τ)` by at most `x ^ 42`. -/
  le_weight_add (τ : D.Φ) : l (τ, ()) ≤ (D.weight τ : ℝ) + D.x ^ 42

/-- If the degree `l` is near the weights, that is, `κ(τ) ≤ l_τ ≤ κ(τ) + x ^ 42` at all places `τ`,
then each `l_τ` is at most `2 b`, where `b = D.b` is the weight at the `b`-places. -/
lemma le_two_mul_b (D : Data P) {l : D.Φ × Unit →₀ ℕ} (hl : D.IsNearWeights l)
    (place : D.Φ × Unit) : l place ≤ 2 * D.b :=
  (hl.le_weight_add place.1).trans (D.weight_add_x_pow_le_two_mul_b place.1)

/-- Let `p` be a prime with `D.k < p`, and let the degree `l` be near the weights. Then at each
place `τ` the number `⌊(l_τ - n♯)₊ / p⌋` is at most `n♯ = D.lossFactorCount = ⌈6 * D.b / D.k⌉`. -/
lemma div_le_lossFactorCount (D : Data P) {p : ℕ} [Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    (hl : D.IsNearWeights l) (hk : D.k < p) (place : D.Φ × Unit) :
    (l place - D.lossFactorCount) / p ≤ D.lossFactorCount := by
  have hk_pos : (0 : ℝ) < D.k := mod_cast D.k_pos
  rw [← cast_le (α := ℝ)]
  calc (((l place - D.lossFactorCount) / p : ℕ) : ℝ) ≤ l place / p := by
        grw [cast_div_le, Nat.sub_le]
    _ ≤ 2 * D.b / D.k := by grw [D.le_two_mul_b hl, ← hk]
    _ ≤ 6 * D.b / D.k := by grw [show (2 : ℝ) ≤ 6 by norm_num]
    _ ≤ D.lossFactorCount := le_ceil _

/-- At a prime `p` that is inert in `ℚ(√-d)`, `d = P.d` (`χ_K(p) = -1`), the local prime sum
`D.localPrimeSum p κ(τ) τ = ∑ (κ(τ) / p ^ e - κ(-p ^ e * τ))₊` over odd `e` at a place `τ ∈ D.Φ` of
the CM type is at least its term for `e = 1`. -/
lemma posPart_le_localPrimeSum (D : Data P) {p : ℕ} [Fact p.Prime] (h_inert : chiK P.d p = -1)
    (τ : D.Φ) :
    (D.weight τ / p - D.weight (P.partner D.towerExp p 1 τ) : ℝ)⁺ ≤
      D.localPrimeSum p (D.weight τ) τ := by
  have h_ne : p ≠ P.d := ne_of_chiK_ne_zero (by simp [h_inert])
  let t (e : ℕ) : ℝ := if e ∈ positivePartnerExponents P.d p then
    (D.weight τ / p ^ e - D.weight (D.placeOfInt (-p ^ e) * τ))⁺ else 0
  calc _ = t 1 := by simp [t, partner, one_mem_positivePartnerExponents, h_inert]
    _ ≤ ∑' e : ℕ, t e :=
      (D.summable_posPart_sub_weight p (D.weight τ) τ).le_tsum 1 fun e _ ↦ by positivity
    _ = D.localPrimeSum p (D.weight τ) τ := by
      rw [localPrimeSum, piPrimeValuation_of_ne h_ne, one_mul]

/-- Let `p > D.k` be a prime that is inert in `ℚ(√-d)` and let the degrees `l_τ` lie between the
weights `κ(τ) = D.weight τ` and `κ(τ) + D.x ^ 42`. Put `i_τ = ⌊(l_τ - n♯)₊ / p⌋` with
`n♯ = D.lossFactorCount = ⌈6 b / k⌉`, and `j_τ = min i_τ l_(-p τ)` with the partner `-p τ` of `τ`.
Then `v(l_τ!) - j_τ` exceeds the local prime sum `D.localPrimeSum p κ(τ) τ = ∑ (κ(τ) / p ^ e - κ(-p
^ e τ))₊` (over odd `e`) by at most `2 v(B_τ)`. -/
lemma padicValNat_factorial_sub_min_le (D : Data P) {p : ℕ} [Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    (hl : D.IsNearWeights l) (h_inert : chiK P.d p = -1) (hk : D.k < p) (τ : D.Φ) :
    (padicValNat p (l (τ, ()))! : ℝ) -
        (min ((l (τ, ()) - D.lossFactorCount) / p) (l (P.partner D.towerExp p 1 τ, ())) : ℕ) ≤
      D.localPrimeSum p (D.weight τ) τ + 2 * padicValNat p (D.lossProduct (l (τ, ()))) := by
  set i : ℕ := (l (τ, ()) - D.lossFactorCount) / p with hi
  set B : ℕ := D.lossProduct (l (τ, ()))
  have h_fact : padicValNat p i ! ≤ padicValNat p B :=
    (padicValNat_mono_of_dvd (factorial_dvd_factorial (D.div_le_lossFactorCount hl hk _))
      (factorial_ne_zero _)).trans (D.padicValNat_factorial_lossFactorCount_le _)
  have h_val : padicValNat p (l (τ, ()))! ≤ i + 2 * padicValNat p B :=
    calc _ ≤ padicValNat p (l (τ, ()) - D.lossFactorCount)! + padicValNat p B :=
          D.padicValNat_factorial_le_add_lossProduct _
      _ = i + padicValNat p i ! + padicValNat p B := by rw [padicValNat_factorial_eq_div_add]
      _ ≤ i + 2 * padicValNat p B := by lia
  have h_sub_le_weight : ((l (τ, ()) - D.lossFactorCount : ℕ) : ℝ) ≤ D.weight τ := by
    rw [cast_le, tsub_le_iff_right, ← cast_le (α := ℝ), cast_add]
    linarith [hl.le_weight_add τ, D.x_pow_le_lossFactorCount]
  have h_quot : (i : ℝ) ≤ D.weight τ / p := by grw [hi, cast_div_le, h_sub_le_weight]
  have h_min : (i : ℝ) - (min i (l (P.partner D.towerExp p 1 τ, ())) : ℕ) ≤
      (D.weight τ / p - D.weight (P.partner D.towerExp p 1 τ) : ℝ)⁺ := by
    rw [cast_min, ← max_sub_sub_left, sub_self]
    exact max_le (posPart_nonneg _) ((sub_le_sub h_quot (hl.weight_le _)).trans (le_posPart _))
  rw [← cast_le (α := ℝ), cast_add, cast_mul, cast_ofNat] at h_val
  linarith [D.posPart_le_localPrimeSum h_inert τ]

/-- The errors in Legendre's formula. Let `p ≥ 3` be prime, `v` the `p`-adic valuation, and let
`l = ν' + ν'' + η` be a degree within `D.x ^ 42` above the weights `D.weight`. Then `v(l!)` exceeds
`v(ν'! ν''! η!)` by at most `3 f (log b + 2)`, where `f = D.f` is the number of infinite places and
`log b = D.logB` is the logarithm of the weight `b = D.b` at the `b`-places; the number
`3 (log b + 2)` bounds the valuation of a multinomial coefficient. -/
lemma sum_padicValNat_factorial_le_add (D : Data P) {p : ℕ} [Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    (hl : D.IsNearWeights l) (hp3 : 3 ≤ p) {ν' ν'' η : D.Φ × Unit →₀ ℕ}
    (h_decomp : l = ν' + ν'' + η) :
    ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ) ≤
      ∑ x : D.Φ × Unit, (padicValNat p (ν' x)! : ℝ) +
        ∑ x : D.Φ × Unit, (padicValNat p (ν'' x)! : ℝ) +
        ∑ x : D.Φ × Unit, (padicValNat p (η x)! : ℝ) + 3 * D.f * (D.logB + 2) := by
  subst h_decomp
  have h_place (x : D.Φ × Unit) : (padicValNat p ((ν' + ν'' + η) x)! : ℝ) ≤
      padicValNat p (ν' x)! + padicValNat p (ν'' x)! + padicValNat p (η x)! + 3 * (D.logB + 2) :=
    D.padicValNat_factorial_add_add_le hp3 (D.le_two_mul_b hl x)
  refine (sum_le_sum fun x _ ↦ h_place x).trans_eq ?_
  simp [sum_add_distrib, mul_left_comm, mul_assoc]

/-- Comparison with the predicted valuation `S_p = D.localPrimeSumTotal p`, the sum over the
places `τ` of `v(π_p) ∑ (κ(τ) / p ^ e - κ(-p ^ e τ))₊` over `e ∈ I_p`, where `κ = D.weight` and
`v(π_p)` is `1/2` for `p = d` and `1` otherwise. The set `I_p` consists of the odd numbers if `p`
is inert in `ℚ(√-d)`, of all positive numbers if `p = d`, and is empty if `p` splits. Let
`p ≤ k = D.k` be a prime and `l` a degree with `κ(τ) ≤ l_τ ≤ κ(τ) + x ^ 42`, `x = D.x`. Suppose
every near pair `(τ, e')` has `e' = e τ` and `j τ = ⌊l_τ / p ^ e'⌋`; near means that `e' ∈ I_p`,
that `e' < l₀ / 2`, where `l₀` is the least power of `3` above `27 * D.towerExp`, and that `τ`
and its partner `-p ^ e' * τ` are `b`-places, that is, lie in `D.bPlaces`, where the weight is
`b = D.b`. Then `γ_p |l| - |j| + 3 f (log b + 2) ≤ S_p + ∑ v(B_τ)`, where
`γ_p = gammaPrime P.d p` is `0`, `p / (p² - 1)`, `1 / (2 p - 2)` for split, inert, ramified `p`,
`f = D.f` is the number of infinite places, `log b = D.logB` and `B_τ = D.lossProduct l_τ` is the
product of the `n♯ = D.lossFactorCount` integers after `(l_τ - n♯)₊`. -/
lemma gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add (D : Data P) {p : ℕ} [Fact p.Prime]
    {l : D.Φ × Unit →₀ ℕ} (hl : D.IsNearWeights l) (hk : p ≤ D.k) {e j : D.Φ → ℕ}
    (h_exponent : ∀ (τ : D.Φ) (e' : ℕ), D.IsNearPair p τ e' → e' = e τ)
    (h_floor : ∀ (τ : D.Φ) (e' : ℕ), D.IsNearPair p τ e' → j τ = l (τ, ()) / p ^ e') :
    gammaPrime P.d p * l.degree - ∑ τ : D.Φ, (j τ : ℝ) + 3 * D.f * (D.logB + 2) ≤
      D.localPrimeSumTotal p + ∑ τ : D.Φ, (padicValNat p (D.lossProduct (l (τ, ()))) : ℝ) := by
  set γ : ℝ := gammaPrime P.d p
  have hγ : γ ≤ 1 := gammaPrime_le_one P.d p
  have h_excess : γ * l.degree ≤ γ * ∑ τ : D.Φ, (D.weight τ : ℝ) + ∑ _τ : D.Φ, D.x ^ 42 := by
    simp only [Finsupp.degree_eq_sum, cast_sum, Fintype.sum_prod_type, Fintype.sum_unique, mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun τ _ ↦ ?_
    linarith [hl.le_weight_add τ, mul_le_of_le_one_left (sub_nonneg.2 (hl.weight_le τ)) hγ]
  have h_weights_sub_predicted :
      γ * ∑ τ : D.Φ, (D.weight τ : ℝ) - D.localPrimeSumTotal p ≤ ∑ τ : D.Φ, D.partnerMinSum p τ :=
    (D.mul_sum_weight_sub_localPrimeSumTotal p).trans_le <|
      mul_le_of_le_one_left (sum_nonneg fun τ _ ↦ D.partnerMinSum_nonneg τ)
        (piPrimeValuation_le_one P.d p)
  have h_place (τ : D.Φ) : 3 * (D.logB + 2) + D.x ^ 42 + D.partnerMinSum p τ - j τ ≤
      padicValNat p (D.lossProduct (l (τ, ()))) := by
    have h_min : D.partnerMinSum p τ ≤ j τ + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b /
      (D.k * p) := by
      refine D.partnerMinSum_le (e₀ := e τ) (cast_nonneg _) fun e' he' ↦ ⟨h_exponent τ e' he', ?_⟩
      calc (D.weight τ : ℝ) / p ^ e' ≤ l (τ, ()) / (p ^ e' : ℕ) := by grw [hl.weight_le τ, cast_pow]
        _ ≤ j τ + 1 := by grw [h_floor τ e' he', ← floor_div_eq_div (K := ℝ), ← lt_floor_add_one]
    linarith [D.error_le_padicValNat_lossProduct hk (l (τ, ()))]
  have h_sum : ∑ τ : D.Φ, (3 * (D.logB + 2) + D.x ^ 42 + D.partnerMinSum p τ - j τ) ≤
      ∑ τ : D.Φ, (padicValNat p (D.lossProduct (l (τ, ()))) : ℝ) :=
    sum_le_sum fun τ _ ↦ h_place τ
  have h_count : ∑ _τ : D.Φ, 3 * (D.logB + 2) = 3 * D.f * (D.logB + 2) := by
    simp [mul_left_comm, mul_assoc]
  simp only [sum_sub_distrib, sum_add_distrib, h_count] at h_sum
  linarith

/-- Let `p` be a prime that does not split in `ℚ(√-d)` and is at most `k = D.k = r + 1 - m` (the
rank of the source, for the ranks `m`, `r` of the data), and let `(τ, e τ)` be a near pair for each
`τ ∈ Φ₀`: `e τ < l₀ / 2`, with `l₀` the least power of `3` above `27 * D.towerExp`; `e τ` lies in
the set `I_p`; and `τ` and its partner `-p ^ e τ * τ` are `b`-places. Then `Φ₀` and `e` are a family
of couplings: the exponents are odd, and no other pair `(τ₁, e')` with `τ₁ ∈ Φ₀` and odd `e' ≤ e τ`
has the partner of `(τ, e τ)`. -/
lemma isCouplingFamily_of_isNearPair (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    (h_nonsplit : chiK P.d p ≠ 1) (hk : p ≤ D.k) {Φ₀ : Finset D.Φ} {e : D.Φ → ℕ}
    (he : ∀ τ ∈ Φ₀, D.IsNearPair p τ (e τ)) :
    IsCouplingFamily (P.partner D.towerExp p) Φ₀ e := by
  refine ⟨fun τ hτ ↦ (he τ hτ).odd, fun τ hτ τ₁ hτ₁ e' he' h_odd h_end ↦ ?_⟩
  -- The pair `(τ₁, e')` is near, with the same end as `(τ, e τ)`.
  have h_pair : D.IsNearPair p τ₁ e' :=
    { exponent_mem := ⟨h_odd.pos, .inr ⟨(he τ hτ).inert, h_odd⟩⟩
      two_mul_lt := (Nat.mul_le_mul_left 2 he').trans_lt (he τ hτ).two_mul_lt
      start_mem := (he τ₁ hτ₁).start_mem
      end_mem := by simpa only [h_end] using (he τ hτ).end_mem }
  exact h_pair.eq_and_eq_of_partner_eq hp.out h_nonsplit hk (he τ hτ) h_end

/-- Let `p ≤ k = D.k` be a prime that does not split in `ℚ(√-d)` and `l` a degree between the
weights `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`, `x = D.x`. For each `τ ∈ Φ₀` let `(τ, e τ)` be a
near pair. Then the couplings `z_τ ^ p ^ e τ * z_(-p ^ e τ * τ)`, each used `j τ = ⌊l_τ / p ^ e τ⌋`
times, have total degree at most `l`; `powerDegree` and `partnerDegree` are the degrees of the first
and of the second factors. -/
lemma powerDegree_add_partnerDegree_le_of_isNearPair (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    {l : D.Φ × Unit →₀ ℕ} (hl : D.IsNearWeights l) (h_nonsplit : chiK P.d p ≠ 1) (hk : p ≤ D.k)
    {Φ₀ : Finset D.Φ} {e j : D.Φ → ℕ} (he : ∀ τ ∈ Φ₀, D.IsNearPair p τ (e τ))
    (hj : ∀ τ ∈ Φ₀, j τ = l (τ, ()) / p ^ e τ) :
    powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j ≤ l := by
  classical
  rintro ⟨t, ⟨⟩⟩
  rw [Finsupp.add_apply, partnerDegree_apply]
  set ends : Finset D.Φ := {τ ∈ Φ₀ | P.partner D.towerExp p (e τ) τ = t}
  by_cases ht : t ∈ Φ₀
  · -- A start is not an end.
    have h_zero : ∑ τ ∈ ends, j τ = 0 := sum_eq_zero fun τ hτ ↦
      absurd (mem_filter.1 hτ).2
        ((he τ (mem_filter.1 hτ).1).end_ne_start hp.out h_nonsplit hk (he t ht))
    simpa [powerDegree_apply_of_mem ht, hj t ht, h_zero] using mul_div_le _ _
  rw [powerDegree_apply_of_notMem ht, zero_add]
  rcases ends.eq_empty_or_nonempty with h_empty | ⟨τ, hτ⟩
  · simp [h_empty]
  -- At the end of the one near pair `(τ, e τ)` the degree is `j τ ≤ 2 b / p ^ e τ ≤ b ≤ l t`.
  obtain ⟨hτ₀, h_end⟩ := mem_filter.1 hτ
  have h_single : ∑ τ' ∈ ends, j τ' = j τ := by
    refine sum_eq_single_of_mem τ hτ fun τ' hτ' hne ↦ ?_
    obtain ⟨hτ'₀, h_end'⟩ := mem_filter.1 hτ'
    exact absurd ((he τ' hτ'₀).eq_and_eq_of_partner_eq hp.out h_nonsplit hk (he τ hτ₀)
      (h_end'.trans h_end.symm)).1 hne
  have h_pow : (2 : ℝ) ≤ p ^ e τ :=
    mod_cast hp.out.two_le.trans (le_self_pow (he τ hτ₀).pos.ne' p)
  have h_end_bPlace : t ∈ D.bPlaces := by simpa only [h_end] using (he τ hτ₀).end_mem
  rw [h_single, ← cast_le (α := ℝ)]
  calc (j τ : ℝ) ≤ 2 * D.b / 2 := by
        grw [hj τ hτ₀, cast_div_le, D.le_two_mul_b hl, cast_pow, ← h_pow]
    _ ≤ D.weight t := by linarith [D.b_le_weight h_end_bPlace]
    _ ≤ l (t, ()) := hl.weight_le t

/-- The map `τ ↦ -p ^ e * τ` from a place to its partner is a bijection. -/
lemma partner_bijective (D : Data P) (p e : ℕ) : Function.Bijective (P.partner D.towerExp p e) :=
  Group.mulLeft_bijective (P.placeOfInt D.towerExp (-p ^ e))

/-- Let `p` be a prime greater than `k = D.k`, and `l` a degree between the weights
`κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`, `x = D.x`. The couplings `z_τ ^ p * z_(-p τ)` at all places
`τ` are used `j τ = min ⌊(l_τ - n♯)₊ / p⌋ l_(-p τ)` times each. Together they have total degree at
most `l`. -/
lemma powerDegree_add_partnerDegree_le_of_k_lt (D : Data P) {p : ℕ} [Fact p.Prime]
    {l : D.Φ × Unit →₀ ℕ} (hl : D.IsNearWeights l) (hk : D.k < p) {j : D.Φ → ℕ}
    (hj : ∀ τ : D.Φ, j τ = min ((l (τ, ()) - D.lossFactorCount) / p)
      (l (P.partner D.towerExp p 1 τ, ()))) :
    powerDegree p univ 1 j + partnerDegree (P.partner D.towerExp p) univ 1 j ≤ l := by
  classical
  -- At `t = -p τ` the two degrees add up to `p j_t + j_τ ≤ (l_t - n♯)₊ + min n♯ l_t = l_t`.
  rintro ⟨t, ⟨⟩⟩
  obtain ⟨τ, rfl⟩ := (D.partner_bijective p 1).surjective t
  have h_power : p * j (P.partner D.towerExp p 1 τ) ≤
      l (P.partner D.towerExp p 1 τ, ()) - D.lossFactorCount := by grw [hj, min_le_left, mul_div_le]
  have h_partner : j τ ≤ min D.lossFactorCount (l (P.partner D.towerExp p 1 τ, ())) := by
    grw [hj, D.div_le_lossFactorCount hl hk (τ, ())]
  have h_end : partnerDegree (P.partner D.towerExp p) univ 1 j (P.partner D.towerExp p 1 τ, ()) =
      j τ := by
    simp [partnerDegree_apply, (D.partner_bijective p 1).injective.eq_iff, filter_eq']
  rw [Finsupp.add_apply, powerDegree_apply_of_mem (mem_univ _), h_end, Pi.one_apply, pow_one]
  lia

/-- Let `D` be admissible data for the parameters `P`, `p` a prime that splits in `ℚ(√-d)`
(`d = P.d`), `w` vectors of `D.E` with multiplicities `c`, and suppose that the linear form of
`w i₀` has unit coefficients in `ℂ_p` at all places `τ ∈ D.Φ`. Then `v(l!) + val₁₂(l) ≤ S_p` for
every degree `l`, and `S_p = D.localPrimeSumTotal p` is zero. -/
lemma leastValLE_twelve_of_split (D : Data P) {p : ℕ} [Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    [PadicPlace p] {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    {i₀ : J} (h_unit : ∀ x : D.Φ × Unit, ‖(P.resolutionForms D.towerExp w i₀ x : ℂ_[p])‖ = 1)
    (h_split : chiK P.d p = 1) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (D.localPrimeSumTotal p - ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
  have hS : D.localPrimeSumTotal p = 0 := by
    simp [localPrimeSumTotal, localPrimeSum, positivePartnerExponents_of_split h_split]
  have h_six : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6 l
      (0 - ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
    simpa only [gammaPrime_of_split h_split, zero_mul] using
      P.cmCurve.leastValLE_of_unit_coefficients c h_unit l
  simpa only [hS, zero_add] using (leastValLE_zero (n := 6)).add h_six

/-- Let `D` be admissible data for the parameters `P` and `p` a prime above `k = D.k = r + 1 - m`
that is inert in `ℚ(√-d)`, `d = P.d`. Let `w` be a tight frame of length `M = D.M` with
multiplicities `c`, and `l` a degree between the weights `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`.
Then `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)`. -/
lemma leastValLE_twelve_of_lt (D : Data P) {p : ℕ} [hp : Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    (hl : D.IsNearWeights l) [PadicPlace p] {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) (h_inert : chiK P.d p = -1) (hk : D.k < p) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (D.localPrimeSumTotal p + 2 * ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) -
        ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
  have h13 : 13 ≤ p := P.thirteen_le_of_chiK_ne_one hp.out (by norm_num [h_inert])
  let j (τ : D.Φ) : ℕ := min ((l (τ, ()) - D.lossFactorCount) / p)
    (l (P.partner D.towerExp p 1 τ, ()))
  -- All places are coupled with `e_τ = 1`; this is allowed as `τ ↦ -p τ` is a bijection.
  have h_family : IsCouplingFamily (P.partner D.towerExp p) univ 1 := by
    refine ⟨fun _ _ ↦ odd_one, fun τ _ τ₁ _ e' he' h_odd h_end ↦ ?_⟩
    obtain rfl : e' = 1 := le_antisymm he' h_odd.pos
    exact ⟨(D.partner_bijective p 1).injective h_end, rfl⟩
  obtain ⟨η, h_decomp⟩ :=
    exists_add_of_le (D.powerDegree_add_partnerDegree_le_of_k_lt (j := j) hl hk fun _ ↦ rfl)
  obtain ⟨ϖ, lam, hϖ, h_lam_unit, h_normal⟩ :=
    D.exists_hasNormalForm_resolutionForms (p := p) hw h_inert
  have h_couple : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6
      (powerDegree p univ 1 j + partnerDegree (P.partner D.towerExp p) univ 1 j)
        (-∑ τ : D.Φ, (j τ : ℝ)) :=
    (P.cmCurve.leastValLE_six_of_isCouplingFamily h_inert (by lia)
      (D.norm_resolutionForms_le_one hw) hϖ h_lam_unit h_normal h_family j).1
  -- The last six copies supply the remaining degree `η` at valuation at most `0`.
  have h_twelve : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (-∑ τ : D.Φ, (j τ : ℝ)) := by
    simpa only [h_decomp, add_zero] using
      h_couple.add (D.leastValLE_six_zero_of_inert hw h_inert η)
  refine h_twelve.mono ?_
  have h_sum : ∑ τ : D.Φ, (padicValNat p (l (τ, ()))! : ℝ) - ∑ τ : D.Φ, (j τ : ℝ) ≤
      D.localPrimeSumTotal p + 2 * ∑ τ : D.Φ, (padicValNat p (D.lossProduct (l (τ, ()))) : ℝ) := by
    rw [localPrimeSumTotal, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_le_sum fun τ _ ↦ D.padicValNat_factorial_sub_min_le hl h_inert hk τ
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  linarith

/-- For primes `p ≠ d`, the Legendre symbol `chiK d p = (p / d)` is `-1` unless it is `1`. -/
lemma _root_.New.chiK_eq_neg_one_of_ne {d : ℕ} [Fact d.Prime] {p : ℕ} [Fact p.Prime]
    (h_ne : p ≠ d) (h_nonsplit : chiK d p ≠ 1) : chiK d p = -1 := by
  simpa [h_ne, h_nonsplit] using chiK_cases d p

/-- Let `D` be admissible data for the parameters `P`, `p` a prime with `2 < p ≤ k = D.k` that does
not split in `ℚ(√-d)`, `w` a tight frame of length `M = D.M` with multiplicities `c`, and `(τ, e τ)`
a near pair for each `τ ∈ Φ₀`: `e τ` lies in `I_p`, `e τ < l₀ / 2` with `l₀` the least power of `3`
above `27 * D.towerExp`, and `τ` and its partner `-p ^ e τ * τ` lie in the set `D.bPlaces` of places
of weight `b`. Let `ν'`, `ν''` be the degrees of the two factors of the couplings
`z_τ ^ p ^ e τ * z_(-p ^ e τ * τ)`, used `j τ` times. Let `val₆(ν)` be the least valuation of a
coefficient of total degree `ν = ν' + ν''` in a product of six copies of series `H Θ`, with `Θ` the
theta product along the forms `P.resolutionForms D.towerExp w` and `H` integral. Then
`v(ν'! ν''!) + val₆(ν) ≤ γ_p |ν| - |j|`. -/
lemma leastValLE_six_of_isNearPair (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ} (hw : IsTightFrame w c D.M)
    (h_nonsplit : chiK P.d p ≠ 1) (hp2 : 2 < p) (hk : p ≤ D.k) {Φ₀ : Finset D.Φ} {e : D.Φ → ℕ}
    (he : ∀ τ ∈ Φ₀, D.IsNearPair p τ (e τ)) (j : D.Φ → ℕ) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6
      (powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j)
      (gammaPrime P.d p *
          (powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j).degree -
        ∑ τ ∈ Φ₀, (j τ : ℝ) - ∑ x : D.Φ × Unit, (padicValNat p (powerDegree p Φ₀ e j x)! : ℝ) -
        ∑ x : D.Φ × Unit,
          (padicValNat p (partnerDegree (P.partner D.towerExp p) Φ₀ e j x)! : ℝ)) := by
  rcases Φ₀.eq_empty_or_nonempty with rfl | ⟨τ, hτ⟩
  · -- Without near pairs, in particular for `p = d`, the degree is `0`.
    have h_one : padicValNat p 1 = 0 := by simp [Nat.padicValNat_def]
    simpa [powerDegree, partnerDegree, h_one] using
      (leastValLE_zero :
        P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6 0 0)
  have h_inert : chiK P.d p = -1 := (he τ hτ).inert
  obtain ⟨ϖ, lam, hϖ, h_lam_unit, h_normal⟩ :=
    D.exists_hasNormalForm_resolutionForms (p := p) hw h_inert
  exact (P.cmCurve.leastValLE_six_of_isCouplingFamily h_inert hp2 (D.norm_resolutionForms_le_one hw)
    hϖ h_lam_unit h_normal (D.isCouplingFamily_of_isNearPair h_nonsplit hk he) j).2

/-- Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` and its places
`τ ∈ D.Φ`, and `p ≤ k = D.k` a prime that does not split in `ℚ(√-d)`, `d = P.d`, with `ℂ` read in
`ℂ_p` by the homomorphism `ιₚ` of `PadicPlace p`. Let `w` be a tight frame of length `M = D.M` with
multiplicities `c` such that the form of `w i₀` has unit coefficients, and `l` a degree between the
weights `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`. Then `v(l!) + val₁₂(l) ≤ S_p + ∑ v(B_τ)`. -/
lemma leastValLE_twelve_localPrimeSumTotal_of_le (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    {l : D.Φ × Unit →₀ ℕ}
    (hl : D.IsNearWeights l) [PadicPlace p] {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M)
    {i₀ : J} (h_unit : ∀ x : D.Φ × Unit, ‖(P.resolutionForms D.towerExp w i₀ x : ℂ_[p])‖ = 1)
    (h_nonsplit : chiK P.d p ≠ 1) (hk : p ≤ D.k) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (D.localPrimeSumTotal p + ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) -
        ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
  classical
  have h13 : 13 ≤ p := P.thirteen_le_of_chiK_ne_one hp.out h_nonsplit
  -- `Φ₀` is the set of starts of near pairs `(τ, e τ)`; each is coupled `⌊l_τ / p ^ e τ⌋` times.
  let Φ₀ : Finset D.Φ := {τ | ∃ e : ℕ, D.IsNearPair p τ e}
  have h_start : ∀ τ ∈ Φ₀, ∃ e : ℕ, D.IsNearPair p τ e := fun τ hτ ↦ (mem_filter.1 hτ).2
  choose! e he using h_start
  let j (τ : D.Φ) : ℕ := if τ ∈ Φ₀ then l (τ, ()) / p ^ e τ else 0
  have hj_mem : ∀ τ ∈ Φ₀, j τ = l (τ, ()) / p ^ e τ := fun τ hτ ↦ ite_eq_left hτ
  have h_mem {τ : D.Φ} {e' : ℕ} (h_near : D.IsNearPair p τ e') : τ ∈ Φ₀ :=
    mem_filter.2 ⟨mem_univ τ, e', h_near⟩
  have h_exponent (τ : D.Φ) (e' : ℕ) (h_near : D.IsNearPair p τ e') : e' = e τ :=
    h_near.exponent_unique hp.out h_nonsplit hk (he τ (h_mem h_near))
  have h_floor (τ : D.Φ) (e' : ℕ) (h_near : D.IsNearPair p τ e') : j τ = l (τ, ()) / p ^ e' := by
    rw [h_exponent τ e' h_near, hj_mem τ (h_mem h_near)]
  set ν' : D.Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : D.Φ × Unit →₀ ℕ := partnerDegree (P.partner D.towerExp p) Φ₀ e j
  obtain ⟨η, h_decomp⟩ :=
    exists_add_of_le (D.powerDegree_add_partnerDegree_le_of_isNearPair hl h_nonsplit hk he hj_mem)
  set γ : ℝ := gammaPrime P.d p
  let v (ν : D.Φ × Unit →₀ ℕ) : ℝ := ∑ x : D.Φ × Unit, (padicValNat p (ν x)! : ℝ)
  have h_couple : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6 (ν' + ν'')
      (γ * (ν' + ν'').degree - ∑ τ ∈ Φ₀, (j τ : ℝ) - v ν' - v ν'') :=
    D.leastValLE_six_of_isNearPair hw h_nonsplit (by lia) hk he j
  -- The last six copies supply the remaining degree `η` at the rate `γ`.
  have h_twelve : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (γ * l.degree - ∑ τ : D.Φ, (j τ : ℝ) - v ν' - v ν'' - v η) := by
    have h_j : ∑ τ ∈ Φ₀, (j τ : ℝ) = ∑ τ : D.Φ, (j τ : ℝ) :=
      sum_subset (subset_univ _) fun τ _ hτ ↦ cast_eq_zero.2 (ite_eq_right hτ)
    rw [← h_j, h_decomp]
    refine (h_couple.add (P.cmCurve.leastValLE_of_unit_coefficients c h_unit η)).mono (le_of_eq ?_)
    rw [map_add _ _ η, cast_add]
    ring
  -- Replace `l!` by `ν'! ν''! η!`.
  have h_legendre : v l ≤ v ν' + v ν'' + v η + 3 * D.f * (D.logB + 2) :=
    D.sum_padicValNat_factorial_le_add hl (by lia) h_decomp
  have h_compare : γ * l.degree - ∑ τ : D.Φ, (j τ : ℝ) + 3 * D.f * (D.logB + 2) ≤
      D.localPrimeSumTotal p + ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) := by
    simpa [Fintype.sum_prod_type] using
      D.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add hl hk h_exponent h_floor
  exact h_twelve.mono (by linarith)

/-- Let `w` be a tight frame of length `M = D.M` with multiplicities `c` such that the form of
`w i₀` has unit coefficients, and let `l` be a degree between the weights `κ(τ) = D.weight τ` and
`κ(τ) + x ^ 42`. Then `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)`. -/
lemma leastValLE_twelve (D : Data P) {p : ℕ} [Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    (hl : D.IsNearWeights l) [PadicPlace p] {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M)
    {i₀ : J} (h_unit : ∀ x : D.Φ × Unit, ‖(P.resolutionForms D.towerExp w i₀ x : ℂ_[p])‖ = 1) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (D.localPrimeSumTotal p + 2 * ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) -
        ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
  have h_nonneg : 0 ≤ ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) := by positivity
  by_cases h_split : chiK P.d p = 1
  · exact (D.leastValLE_twelve_of_split h_unit h_split).mono (by linarith)
  rcases lt_or_ge D.k p with hk | hk
  · -- As `d ≤ k`, a non-split prime `p > k` is inert.
    have hd : P.d < p := D.nat_le_of_hasLogBound.trans_lt hk
    exact D.leastValLE_twelve_of_lt hl hw (chiK_eq_neg_one_of_ne hd.ne' h_split) hk
  · exact (D.leastValLE_twelve_localPrimeSumTotal_of_le hl hw h_unit h_split hk).mono (by linarith)

end New.Data

end SharpnessCases

end GrhPort6

-- New.Derivatives.Sharpness.BoundAttained
section GrhPort7

/-!
# Sharpness of the valuation bound

* `New.Data.exists_le_norm_coeff_indicatorDatum`: the reduction to the curve. Some Taylor
  coefficient of degree `l` of an indicator datum, times the factor `vacuumScale ^ 12` of the
  integral vacuum, has valuation at most `val₁₂(l) + v(M ^ (12 f) c₀)`, where `c₀` is a value of the
  integral vacuum.
* `New.Data.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`: for degrees `l` between the weights
  `κ` and `κ + x ^ 42`, with `x = D.x`, there is one number `t ≠ 0` with small conjugates such that
  at every prime some Taylor coefficient of degree `l` of an indicator datum, times `∏ l!` and the
  factor `vacuumScale ^ 12` of the integral vacuum, has valuation at most `S_p + v(t)`.

The theta product times monomials in the function `y` along the forms of a tight frame is the Taylor
series of a vector with integral values, and Fourier inversion expands that vector in translates of
the vacuum. Each translate is a sum of indicator data times roots of unity.

Notions from other files:
* A tight frame of length `M` with multiplicities `c` is a family `w` of lattice vectors with
  `∑ c i Φ_σ(w i) conj(Φ_τ(w i)) = M δ_{σ τ}` (`New.IsTightFrame`). Here `M = D.M`.
* `val_n(l) ≤ r` (`CMLattice.LeastValLE`) says that some coefficient of degree `l` in some product
  over `n` copies of `H Θ` has valuation at most `r`. Here `Θ` is the theta product of the frame and
  `H` is an integral series in the functions `y` along the forms of the frame.
* `intVacuum V` is the vacuum `V.vacElem` times `vacuumScale ^ n`, where `n` is the rank of `V`.
* `π_M = D.piM` is the conjugate of the integer `π̄_M = D.piMBar` of `K`, of norm `M`.
* `D.localPrimeSumTotal p` is the forced divisibility `S_p` at the weights of `D`, the sum of
  `D.localPrimeSum p (D.weight τ) τ` over the infinite places `τ`.
* `α` is the finite idele of the Weil data of `D.E`, `𝔞₀ = E ∩ α Ô` its lattice, `finVec x` the
  adelic vector `(0, α x)` with zero part at infinity, and `D.f` the number of infinite places
  of `D.E`.

## Relation to the literature

Sharpness for one curve (slope `p / (p² - 1)`, attained in infinitely many degrees) is known in the
literature.

Related work: Bannai–Kobayashi, Algebraic theta functions and the p-adic interpolation of
Eisenstein–Kronecker numbers (arXiv v1), 2006; Bannai–Kobayashi–Yasuda, Radius of convergence of the
p-adic sigma function, 2017; Schneider–Teitelbaum, p-adic Fourier theory, 2001; Bannai–Kobayashi,
Integral structures on p-adic Fourier theory, 2016.
-/

open Finset MvPowerSeries ComplexConjugate Real IsUltrametricDist Fintype Nat Finsupp

namespace New

section copies

/-- The embedding of the variables of one copy as the `b`-th of `k` copies. -/
def copyEmbedding {X : Type} {k : ℕ} (b : Fin k) : X × Unit ↪ X × Fin k × Unit :=
  ⟨fun x ↦ (x.1, b, ()), fun _ _ h ↦ Prod.ext (Prod.mk.inj h).1 rfl⟩

lemma copyEmbedding_apply {X : Type} {k : ℕ} (b : Fin k) (x : X × Unit) :
    copyEmbedding b x = (x.1, b, ()) := rfl

/-- The exponent in `k` copies of the variables whose part in the `b`-th copy is `α b`. -/
noncomputable def copyExponent {X : Type} {k : ℕ} (α : Fin k → X × Unit →₀ ℕ) :
    X × Fin k × Unit →₀ ℕ :=
  ∑ b : Fin k, (α b).embDomain (copyEmbedding b)

/-- The part of `copyExponent α` in the `b`-th copy is `α b`. -/
lemma copyExponent_apply {X : Type} {k : ℕ} (α : Fin k → X × Unit →₀ ℕ) (x : X) (b : Fin k) :
    copyExponent α (x, b, ()) = α b (x, ()) := by
  rw [copyExponent, finsetSum_apply, sum_eq_single_of_mem b (mem_univ b)]
  · exact embDomain_apply_self (copyEmbedding b) (α b) (x, ())
  · exact fun b' _ hb' ↦ embDomain_of_notMem_range _ _ _ (by simp [copyEmbedding_apply, hb'])

/-- The coefficient at `copyExponent α` of a product of series, each in the variables of its own
copy, is the product of the coefficients at the exponents `α b` of the copies. -/
lemma coeff_prod_rename_copyEmbedding {X R : Type} [Fintype X] [CommRing R] {k : ℕ}
    (α : Fin k → X × Unit →₀ ℕ) (Ψ : Fin k → MvPowerSeries (X × Unit) R) :
    coeff (copyExponent α) (∏ b : Fin k, rename (copyEmbedding b) (Ψ b)) =
      ∏ b : Fin k, coeff (α b) (Ψ b) := by
  classical
  let β₀ : Fin k →₀ X × Fin k × Unit →₀ ℕ :=
    equivFunOnFinite.symm fun b ↦ (α b).embDomain (copyEmbedding b)
  have hβ₀ : β₀ ∈ finsuppAntidiag univ (copyExponent α) := by simp [β₀, copyExponent]
  rw [coeff_prod, sum_eq_single_of_mem β₀ hβ₀]
  · simp only [β₀, equivFunOnFinite_symm_apply_apply, coeff_embDomain_rename]
  -- In a nonzero term each exponent `β b` lies in copy `b`, so it is the part `α b`.
  intro β hβ h_ne
  by_contra h_prod
  have h_range (b : Fin k) : β b ∈ Set.range (mapDomain (copyEmbedding b)) :=
    by_contra fun hb ↦ h_prod (prod_eq_zero (mem_univ b) (coeff_rename_eq_zero _ _ hb))
  choose (α' : Fin k → X × Unit →₀ ℕ) hα' using h_range
  have h_exponent : copyExponent α' = copyExponent α := by
    simpa [copyExponent, embDomain_eq_mapDomain, hα'] using (mem_finsuppAntidiag.1 hβ).1
  have h_copy (b : Fin k) : α' b = α b := by
    ext ⟨x, ⟨⟩⟩
    rw [← copyExponent_apply, h_exponent, copyExponent_apply]
  exact h_ne (Finsupp.ext fun b ↦ by simp [β₀, ← hα', h_copy, embDomain_eq_mapDomain])

end copies

namespace Data

open CMLattice Parameters QuadField Pointwise

/-- Substitute the linear form `∑ x, μ x • X_(x, b)` (`linearSeries`) in the variables of copy
`b` into the Taylor series of `f`, and apply `ιₚ : ℂ → ℂ_[p]` to the coefficients. The result is
the series `taylorVia ιₚ f` along the form `ιₚ ∘ μ` of one copy, renamed into copy `b`. -/
lemma map_subst_linearSeries_copy {p : ℕ} [Fact p.Prime] [PadicPlace p] {X : Type} [Fintype X]
    {k : ℕ} (f : ℂ → ℂ) (μ : X → ℂ) (b : Fin k) :
    ((taylorAtZero f).subst
      (linearSeries fun y : X × Fin k × Unit ↦ if y.2 = (b, ()) then μ y.1 else 0)).map ιₚ =
      rename (copyEmbedding b) ((taylorVia ιₚ f).subst
        (linearSeries fun x : X × Unit ↦ (ιₚ (μ x.1) : ℂ_[p]))) := by
  have h_form : (linearSeries fun y : X × Fin k × Unit ↦ if y.2 = (b, ()) then μ y.1 else 0).map
      ιₚ = rename (copyEmbedding b) (linearSeries fun x : X × Unit ↦ (ιₚ (μ x.1) : ℂ_[p])) := by
    simp [linearSeries, copyEmbedding_apply, sum_prod_type, smul_eq_C_mul]
  -- Both sides are the series of `f` substituted into the linear form in the copy `b`.
  rw [PowerSeries.map_subst (.of_constantCoeff_zero (constantCoeff_linearSeries _)), h_form]
  simp only [rename_eq_subst, PowerSeries.subst]
  rw [subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero
    (constantCoeff_linearSeries _)).const (.X_comp _)]

/-- The `p`-adic norm of a product of nonzero natural numbers is `p` to minus the sum of their
valuations. -/
lemma norm_natCast_prod_eq_rpow_neg_sum {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {X : Type}
    [Fintype X] {n : X → ℕ} (hn : ∀ x : X, n x ≠ 0) :
    ‖(ιₚ (∏ x : X, n x : ℕ) : ℂ_[p])‖ = p ^ (-∑ x : X, (padicValNat p (n x) : ℝ)) := by
  simp [norm_natCast_eq_inv_pow_padicValNat, hn, rpow_neg p.cast_nonneg, ← cast_sum,
    prod_pow_eq_pow_sum]

/-- The hermitian space `Hom(E, E¹²)` of `12 × 1` matrices over `E = D.E`, where `E` and `E¹²` carry
the sum of the norms of the coordinates (`stdSpace`). The sign of a coordinate is the product of
the signs of its row and column, here always `+1` (`homSigns 1 1`). The vectors of this file lie
in `𝒮 D.twelveSpace`, the space of functions on adelic vectors that models the adelic Heisenberg
representation. -/
noncomputable abbrev twelveSpace {P : Parameters} (D : Data P) :
    Space D.E (Fin 12 × Unit) (homSigns 1 1) :=
  (stdSpace D.E Unit).hom (stdSpace D.E (Fin 12))

/-- The series `Space.jetSeries` of a vector `F` on `Hom(E, E¹²)` at the scale `a = π_M * jetScale`:
for `F` in the finite part it is the Taylor series at `0` of `z ↦ Θ_F(a z)`, where `Θ_F` is the
theta function `Space.entireTheta F`. Here `π_M` is the conjugate of `D.piMBar` and
`jetScale = periodFactor * areaScale / cmPeriod`, where `cmPeriod 𝓞_K` is the lattice of the curve
`P.cmCurve`, `areaScale = √(2π / √d)` for `d = P.d`, and
`periodFactor = vacuumRoot / chowlaSelbergUnit` is a constant of the field `D.E = P.E D.towerExp`,
the cyclotomic extension of `K` at the level `D.towerExp` of the tower. -/
noncomputable abbrev twelveTaylor {P : Parameters} (D : Data P) :
    𝒮 D.twelveSpace →ₗ[ℂ] MvPowerSeries (D.Φ × Fin 12 × Unit) ℂ :=
  D.twelveSpace.jetSeries (conj ↑D.piMBar * P.jetScale D.towerExp)

/-- The vector on `Hom(E, E¹²)` whose part at infinity is the Gaussian `exp(-|x|² / 2)`
(`Fock.vacVector`), whose part at the places dividing `𝔪` is the indicator of the class `y₀` of
matrices over the residue ring `𝔪.ResidueRing = O_E/𝔪`, and which agrees with the vacuum
`Space.vacElem` at the other finite places. The three parts are put together by `modDatum`. -/
noncomputable abbrev indicatorDatum {P : Parameters} (D : Data P) (𝔪 : Modulus D.E)
    (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing) : 𝒮 D.twelveSpace :=
  modDatum (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 𝔪 (Pi.single y₀ 1) Fock.vacVector

/-- Let `D` be admissible data for the parameters `P`, with `K = P.K = ℚ(√-d)` and `E = D.E` the
cyclotomic extension `P.E D.towerExp` of `K`; `D.Φ` is the set of its infinite places `τ`. Let `w`
be a tight frame of length `M = D.M` with multiplicities `c`. Let
`μ_i(z) = periodFactor * ∑ conj(Φ_τ(w i)) z_τ` be its linear forms (`resolutionForms`, read through
an embedding `ιₚ : ℂ → ℂ_[p]`). Let `θ` be the theta function of the elliptic curve
`P.cmCurve = ℂ / cmPeriod 𝓞_K`, let `y(z) = ½(℘′(z + t) - a₁(℘(z + t) - ℘(t)))` for its point `t`
and coefficient `a₁` (`translatedY`), and `Θ = ∏ θ(μ_i z) ^ c i` (`thetaProd`).

If `3 e b i ≤ c i`, there is a vector `F` of `𝒮 D.twelveSpace`, the Heisenberg model of functions on
the adelic `12 × 1` matrices over `E`, such that
* the rescaled Taylor series `twelveTaylor F` of its theta function `Space.entireTheta F` is the
  product over twelve copies `b` of the variables of the series `∏ y(μ_i z) ^ e b i * Θ`;
* its values at the adelic vectors `finVec x = (0, α x)`, for `x` over the finite adeles `𝔸f E`, are
  integral at `ιₚ`;
* its theta function is fixed by the signed translations along `π_M 𝔞₀¹²` (`IsThetaFunction`). -/
lemma exists_integral_isThetaFunction_twelveTaylor_eq {P : Parameters} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] (D : Data P) {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) {e : Fin 12 → J → ℕ}
    (he : ∀ (b : Fin 12) (i : J), e b i * 3 ≤ c i) : ∃ F : 𝒮 D.twelveSpace,
    (D.twelveTaylor F).map ιₚ = ∏ b : Fin 12, rename (copyEmbedding b)
      ((∏ i : J, (taylorVia ιₚ P.cmCurve.translatedY).subst
        (linearSeries (P.resolutionForms (p := p) D.towerExp w i)) ^ e b i) *
        P.cmCurve.thetaProd (P.resolutionForms D.towerExp w) c) ∧
    (∀ x : Fin 12 × Unit → 𝔸f D.E, ‖(ιₚ (F (finVec x)) : ℂ_[p])‖ ≤ 1) ∧
    IsThetaFunction (star (algebraMap P.K D.E D.piMBar) • idealLattice D.E (Fin 12 × Unit))
      (Space.entireTheta F) := by
  -- `y ^ e θ ^ c = (y θ ^ 3) ^ e θ ^ (c - 3 e)` is a monomial section of degree `c`
  let monomialDegrees (x : J × Fin 12 × Unit) : ℕ × ℕ × ℕ :=
    (c x.1 - e x.2.1 x.1 * 3, 0, e x.2.1 x.1)
  have h_area : P.cmCurve.area = ‖(P.cmPeriod : ℂ)‖ ^ 2 / D.M * D.M * √P.d / 2 := by
    simp [area_eq_of_eq_scaledIdeal latticeModule_cmCurve, NeZero.ne D.M]
  obtain ⟨F, hF, hF_int, h_periods⟩ := exists_isResolutionProduct_of_isTightFrame D.twelveSpace
    D.piMBar (NeZero.ne D.M) D.piMBar_mul_conj hw monomialDegrees
    (fun x ↦ Nat.sub_add_cancel (he x.2.1 x.1)) cmPeriod_mem_cmCurve_lattice h_area
  refine ⟨F, ?_, hF_int p, h_periods⟩
  have h_scale : P.cmPeriod / conj ↑D.piMBar / P.areaScale *
      (conj ↑D.piMBar * P.jetScale D.towerExp) = P.periodFactor D.towerExp := by
    simp [jetScale, field]
  -- the form `μ_i` in the variables of copy `b`
  let copyForm : J × Fin 12 × Unit → D.Φ × Fin 12 × Unit → ℂ :=
    resolutionFormCoeff (P.periodFactor D.towerExp) w
  have h_taylor : D.twelveTaylor F = ∏ x : J × Fin 12 × Unit,
      (taylorAtZero (P.cmCurve.monomialSection (monomialDegrees x))).subst
        (linearSeries (copyForm x)) := by
    simpa [resolutionShift, h_scale] using hF.jetSeries_translate 0
      (conj ↑D.piMBar * P.jetScale D.towerExp)
  have h_monomial (x : J × Fin 12 × Unit) :
      taylorAtZero (P.cmCurve.monomialSection (monomialDegrees x)) =
      taylorAtZero P.cmCurve.translatedY ^ e x.2.1 x.1 * taylorAtZero P.cmCurve.θ ^ c x.1 := by
    simp (disch := fun_prop) [monomialDegrees, taylorAtZero_congr _ (monomialSection_eq _ _),
      Nat.sub_add_cancel (he x.2.1 x.1), mul_comm (taylorAtZero P.cmCurve.θ ^ c x.1)]
  have h_copy (f : ℂ → ℂ) (i : J) (b : Fin 12) :
      ((taylorAtZero f).subst (linearSeries (copyForm (i, b, ())))).map ιₚ =
        rename (copyEmbedding b)
          ((taylorVia ιₚ f).subst (linearSeries (P.resolutionForms (p := p) D.towerExp w i))) :=
    map_subst_linearSeries_copy f (fun τ ↦ P.periodFactor D.towerExp * conj (New.Φ τ (w i))) b
  have h_subst (x : J × Fin 12 × Unit) : PowerSeries.HasSubst (linearSeries (copyForm x)) :=
    .of_constantCoeff_zero (constantCoeff_linearSeries _)
  simp only [h_taylor, h_monomial, PowerSeries.subst_mul (h_subst _),
    PowerSeries.subst_pow (h_subst _), map_prod, map_mul, map_pow, prod_prod_type_right,
    Fintype.prod_unique, h_copy, thetaProd, prod_mul_distrib]

/-- Let `D` be admissible data for the parameters `P`, with CM field `E = D.E` over `K = P.K`, and
let `F` lie in `𝒮 D.twelveSpace`, the Heisenberg model of functions on the adelic `12 × 1` matrices
over `E`. Let `F` have integral values at the adelic vectors `finVec x = (0, α x)`, for `x` over the
finite adeles `𝔸f E` and `α` the finite idele of the Weil data of `E`. Let its theta function be
fixed by the signed translations along `π_M 𝔞₀¹²`. Let `𝔪 = (π_M)`. For every linear form `L` and
every vector `y` over `𝔸f E` there is a class `y₀` modulo `𝔪` such that the valuation of
`L (indicatorDatum 𝔪 y₀)` is at most that of `M ^ (12 f) L(F)` times the value of the vacuum at
`finVec y`. -/
lemma exists_norm_le_norm_indicatorDatum {P : Parameters} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (D : Data P) {F : 𝒮 D.twelveSpace}
    (hF_int : ∀ x : Fin 12 × Unit → 𝔸f D.E, ‖(ιₚ (F (finVec x)) : ℂ_[p])‖ ≤ 1)
    (h_periods : IsThetaFunction
      (star (algebraMap P.K D.E D.piMBar) • idealLattice D.E (Fin 12 × Unit)) (Space.entireTheta F))
    {𝔪 : Modulus D.E} (h𝔪 : 𝔪.ideal = .span {D.piM}) (L : 𝒮 D.twelveSpace →ₗ[ℂ] ℂ)
    (y : Fin 12 × Unit → 𝔸f D.E) : ∃ y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing,
    ‖(ιₚ (D.M ^ (D.f * 12) * L F * D.twelveSpace.vacElem (finVec y)) : ℂ_[p])‖ ≤
      ‖(ιₚ (L (D.indicatorDatum 𝔪 y₀)) : ℂ_[p])‖ := by
  -- Fourier inversion writes `M ^ (12 f) F = ∑ i, c i • ϱ(u i) vac` with `π̄_M u i` in `𝔞₀¹²`,
  -- where `ϱ(u i)` is the translation by the finite part of the rational vector `u i`.
  set v : ℂ := D.twelveSpace.vacElem (finVec y)
  have h_integral : algebraMap D.E (𝔸f D.E) (algebraMap P.K D.E D.piMBar) ∈ Ô D.E :=
    coe_mem_Ô (algebraMap (NumberField.RingOfIntegers P.K) _ D.piMBar)
  have h_norm : algebraMap P.K D.E D.piMBar * star (algebraMap P.K D.E D.piMBar) = D.M :=
    (New.Φ 1).injective (by simpa using D.piMBar_mul_conj)
  obtain ⟨Y, Γ, _, _, u, γ, c, hu, -, -, h_average, h_inversion⟩ :=
    D.twelveSpace.exists_fourier_coefficients h_integral (NeZero.ne D.M) h_norm h_periods
  -- The values of `c i • vac`, among them `c i * v`, are integral with those of `F`.
  have hc (i : Y) : ‖(ιₚ (c i * v) : ℂ_[p])‖ ≤ 1 :=
    D.twelveSpace.norm_mul_vacElem_le_one_of_eq_sum hF_int (h_average i) y
  -- Each translate of the vacuum is a sum of indicator data times roots of unity.
  have h_translate (i : Y) : ∃ z : Matrix (Fin 12) Unit 𝔪.ResidueRing → 𝔸f D.E,
      D.twelveSpace.ϱ (finVec (finiteImage (u i))) D.twelveSpace.vacElem =
        ∑ y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing,
          stdLattice.selfDualAddChar D.E (z y₀) • D.indicatorDatum 𝔪 y₀ := by
    refine exists_rho_finVec_vacElem_eq_sum_modDatum _ _ h𝔪 fun k ↦ ?_
    change algebraMap D.E (𝔸f D.E) (algebraMap P.K D.E D.piMBar) * finiteImage (u i) k ∈ Ô D.E
    simpa [finiteImage, mul_left_comm, Algebra.smul_def] using mem_idealLattice.1 (hu i) k
  choose z hz using h_translate
  have h_sum : D.M ^ (D.f * 12) * L F * v = ∑ x : Y × Matrix (Fin 12) Unit 𝔪.ResidueRing,
      stdLattice.selfDualAddChar D.E (z x.1 x.2) * (c x.1 * v) * L (D.indicatorDatum 𝔪 x.2) :=
    calc D.M ^ (D.f * 12) * L F * v
        = L ((D.M : ℂ) ^ card (D.Φ × Fin 12 × Unit) • F) * v := by simp
      _ = ∑ i : Y, c i * (∑ y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing,
            stdLattice.selfDualAddChar D.E (z i y₀) * L (D.indicatorDatum 𝔪 y₀)) * v := by
        simp only [← h_inversion, hz, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
      _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, sum_prod_type]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun y₀ _ ↦ by ring
  obtain ⟨y₀, h_max⟩ := Finite.exists_max fun y₁ : Matrix (Fin 12) Unit 𝔪.ResidueRing ↦
    ‖(ιₚ (L (D.indicatorDatum 𝔪 y₁)) : ℂ_[p])‖
  refine ⟨y₀, ?_⟩
  rw [h_sum, map_sum]
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun x _ ↦ ?_
  grw [map_mul, map_mul, norm_mul, norm_mul, norm_map_selfDualAddChar, hc, one_mul, one_mul,
    h_max x.2]

/-- Reduction to the curve. Let `D` be admissible data for the parameters `P`, with CM field
`E = D.E = P.E D.towerExp`, whose `f = D.f` infinite places form `D.Φ`; valuations are taken at
`ιₚ : ℂ → ℂ_[p]`. Let `w` be a tight frame of length `M = D.M` with linear forms `μ_i`
(`resolutionForms`) and multiplicities `c i ≥ 3 |l|`. Suppose `val₁₂(l) ≤ r` (`LeastValLE`): some
coefficient of degree `l` in some product over twelve copies of the variables of series `H Θ` has
valuation at most `r`, where `Θ = ∏ θ(μ_i z) ^ c i` and each `H` is an integral series in the
`y(μ_i z)`, for the functions `θ` and `y` of the elliptic curve `P.cmCurve`. Then for some class
`y₀` modulo `𝔪 = (π_M)`, `π_M = D.piM`, some coefficient of degree `l` of the rescaled Taylor series
(`twelveTaylor`) of the theta function of `indicatorDatum 𝔪 y₀`, times `vacuumScale ^ 12`, has
valuation at most `r + v(M ^ (12 f) c₀)`.

The vacuum is the Gaussian times the twisted indicator of the standard lattice, on the adelic
`12 × 1` matrices over `E` (`twelveSpace`); `indicatorDatum 𝔪 y₀` is the vacuum with its part at the
places dividing `𝔪` replaced by the indicator of `y₀`. The integral vacuum `intVacuum` is the vacuum
times `vacuumScale ^ 12`, a constant that makes its values integral, and `c₀` is its value at the
adelic vector `finVec y` with zero part at infinity. -/
lemma exists_le_norm_coeff_indicatorDatum {P : Parameters} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (D : Data P) {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) {l : D.Φ × Unit →₀ ℕ} (hc : ∀ i : J, l.degree * 3 ≤ c i) {r : ℝ}
    (h_val : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l r)
    {𝔪 : Modulus D.E} (h𝔪 : 𝔪.ideal = .span {D.piM}) (y : Fin 12 × Unit → 𝔸f D.E) :
    ∃ (γ : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
      (∀ σ : D.Φ, ∑ b : Fin 12, γ (σ, b, ()) = l (σ, ())) ∧
      p ^ (-r) * ‖(ιₚ (D.M ^ (D.f * 12) * intVacuum D.twelveSpace (finVec y)) : ℂ_[p])‖ ≤
        ‖(ιₚ (P.vacuumScale D.towerExp ^ 12 * coeff γ (D.twelveTaylor (D.indicatorDatum 𝔪 y₀))) :
          ℂ_[p])‖ := by
  -- Take twelve series `∏ y(μ_i z) ^ e b i * Θ` with `|e b| ≤ |l|` whose coefficients at exponents
  -- `α b` of sum `l` have a product of valuation at most `r`. Lift them to a vector and expand it.
  obtain ⟨α, e, rfl, he_deg, h_prod⟩ := h_val.exists_monomial
  have he (b : Fin 12) (i : J) : e b i * 3 ≤ c i := by grw [le_degree, he_deg, hc]
  obtain ⟨F, h_series, hF_int, h_periods⟩ :=
    D.exists_integral_isThetaFunction_twelveTaylor_eq (p := p) hw he
  obtain ⟨y₀, h_indicator_bound⟩ := D.exists_norm_le_norm_indicatorDatum hF_int h_periods h𝔪
    (P.vacuumScale D.towerExp ^ 12 • coeff (copyExponent α) ∘ₗ D.twelveTaylor) y
  refine ⟨copyExponent α, y₀, by simp [copyExponent_apply], ?_⟩
  set a : ℂ := coeff (copyExponent α) (D.twelveTaylor F) with ha
  have h_coeff : p ^ (-r) ≤ ‖(ιₚ a : ℂ_[p])‖ := by
    rwa [ha, ← coeff_map, h_series, coeff_prod_rename_copyEmbedding, norm_prod]
  have h_vac : a * (D.M ^ (D.f * 12) * intVacuum D.twelveSpace (finVec y)) =
      D.M ^ (D.f * 12) * (P.vacuumScale D.towerExp ^ 12 * a) *
        D.twelveSpace.vacElem (finVec y) := by
    rw [intVacuum, Space.smul_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_unique]
    ring
  calc p ^ (-r) * ‖(ιₚ (D.M ^ (D.f * 12) * intVacuum D.twelveSpace (finVec y)) : ℂ_[p])‖
      ≤ ‖(ιₚ a : ℂ_[p])‖ *
        ‖(ιₚ (D.M ^ (D.f * 12) * intVacuum D.twelveSpace (finVec y)) : ℂ_[p])‖ := by gcongr
    _ = ‖(ιₚ (D.M ^ (D.f * 12) * (P.vacuumScale D.towerExp ^ 12 * a) *
          D.twelveSpace.vacElem (finVec y)) : ℂ_[p])‖ := by
      rw [← norm_mul, ← map_mul, h_vac]
    _ ≤ _ := h_indicator_bound

/-- Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, whose `f = D.f`
infinite places form `D.Φ`. For degrees `l ≤ κ + x ^ 42` at the weights `κ = D.weight`, all
conjugates of `t = M ^ (12 f) c₀ ∏ B_τ ^ 2` are at most `exp (f m b / k)` in absolute value. Here
`x`, `b` are scales and `m`, `r` ranks of `D`, with `k = D.k = r + 1 - m` and `M = D.M`. Further
`B_τ = D.lossProduct (l τ) = (l⁻ + 1) ⋯ (l⁻ + n)` with `n = D.lossFactorCount = ⌈6 b / k⌉` and
`l⁻ = (l τ - n)₊`. The number `c₀` is the value at `finVec y`, an adelic vector with zero part at
infinity, of the integral vacuum `intVacuum`: the Gaussian times the twisted indicator of the
standard lattice on the adelic `12 × 1` matrices over `E` (`twelveSpace`), multiplied by the
constant `vacuumScale ^ 12` that makes its values integral. -/
lemma norm_map_mul_intVacuum_le {P : Parameters} (D : Data P) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (l τ : ℝ) ≤ D.weight τ + D.x ^ 42)
    (y : Fin 12 × Unit → 𝔸f D.E) (σ : ℂ ≃+* ℂ) :
    ‖σ ((D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2 : ℕ) *
      intVacuum D.twelveSpace (finVec y))‖ ≤ exp (D.f * D.m / D.k * D.b) := by
  -- the vacuum and each loss product are bounded by exponentials; their exponents add up
  set lossBase : ℝ := 2 * D.b + D.lossFactorCount with h_lossBase
  have h_vac : ‖σ (intVacuum D.twelveSpace (finVec y))‖ ≤
      exp (12 * (P.constantBound * D.q₁ ^ 2)) := by
    have h_const : (P.vacuumBoundConst : ℝ) ≤ P.constantBound := by
      rw [Parameters.constantBound, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    grw [norm_ringEquiv_intVacuum_le, ← exp_nat_mul, h_const]
    simp
  have h_loss (τ : D.Φ) : (D.lossProduct (l τ) : ℝ) ≤ lossBase ^ D.lossFactorCount := by
    grw [lossProduct, ascFactorial_le_pow_add, tsub_le_self, cast_pow, cast_add, hl τ,
      weight_add_x_pow_le_two_mul_b]
  have h_int : ((D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2 : ℕ) : ℝ) ≤
      exp (12 * D.f * Real.log D.M + 2 * D.f * D.lossFactorCount * Real.log lossBase) := by
    have h_lossBase_pos : 0 < lossBase := by positivity
    calc _ ≤ (D.M : ℝ) ^ (D.f * 12) * ∏ _τ : D.Φ, (lossBase ^ D.lossFactorCount) ^ 2 := by
          push_cast
          grw [h_loss]
      _ = exp (Real.log D.M) ^ (D.f * 12) *
            (exp (Real.log lossBase) ^ D.lossFactorCount) ^ (2 * D.f) := by
          simp [exp_log, NeZero.pos D.M, h_lossBase_pos, ← pow_mul, mul_assoc]
      _ = _ := by
          simp only [← exp_nat_mul, ← exp_add]
          congr 1
          push_cast
          ring
  have h_exponent : 12 * D.f * Real.log D.M + 2 * D.f * D.lossFactorCount * Real.log lossBase +
      12 * (P.constantBound * D.q₁ ^ 2) ≤ D.f * D.m / D.k * D.b := by
    rw [h_lossBase, lossFactorCount]
    exact D.le_of_hasLogBound
  grw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, h_int, h_vac, ← exp_add, h_exponent]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Sharpness. Let `D` be admissible data for the parameters `P`, with `K = ℚ(√-d)` for the prime
`d = P.d` and `E = D.E = P.E D.towerExp` the extension of `K` by the roots of unity of order
`q₁ = D.q₁`. For degrees `l` with `κ ≤ l ≤ κ + x ^ 42` at the weights `κ = D.weight` there is a
number `t ≠ 0` with all conjugates at most `exp (f m b / k)` such that, at every prime `p` and
embedding `ιₚ : ℂ → ℂ_[p]`, for some exponent `γ` of degree `l` and some class `y₀` modulo
`𝔪 = (π_M)` the valuation of the coefficient at `γ` of `twelveTaylor (indicatorDatum 𝔪 y₀)`, times
`vacuumScale ^ 12 ∏ l!`, is at most `S_p + v(t)`.

The numbers `x`, `b` are scales and `m`, `r` ranks of `D`, `k = r + 1 - m`, and `π_M = D.piM` is an
integer of `K` of norm `D.M`. -/
theorem exists_rpow_neg_localPrimeSumTotal_le_norm_coeff {P : Parameters} (D : Data P) (l : D.Φ → ℕ)
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42) :
    ∃ t : ℂ, t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ exp (D.f * D.m / D.k * D.b)) ∧
      ∀ 𝔪 : Modulus D.E, 𝔪.ideal = .span {D.piM} → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ (γ : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
          (∀ τ : D.Φ, ∑ b : Fin 12, γ (τ, b, ()) = l τ) ∧
          p ^ (-D.localPrimeSumTotal p) ≤ ‖ιₚ
            (P.vacuumScale D.towerExp ^ 12 / t * (∏ τ : D.Φ, (l τ)!) *
            coeff γ (D.twelveTaylor (D.indicatorDatum 𝔪 y₀)))‖ := by
  -- Take `t = M ^ (12 f) c₀ ∏ B_τ ^ 2` for a nonzero value `c₀` of the integral vacuum; combine
  -- the reduction with the bound for `val₁₂(l)`.
  obtain ⟨y, hy⟩ := exists_intVacuum_ne_zero (V := D.twelveSpace)
  -- a tight frame with multiplicities at least `6 f b` and a unit linear form at every prime
  obtain ⟨J, _, w, c, hw, hc, h_unit⟩ := D.exists_isTightFrame
  let intFactor : ℕ := D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2
  set c₀ : ℂ := intVacuum D.twelveSpace (finVec y)
  have ht : intFactor * c₀ ≠ 0 := by
    simp [intFactor, NeZero.ne D.M, hy, Finset.prod_eq_zero_iff, D.lossProduct_ne_zero]
  refine ⟨intFactor * c₀, ht, D.norm_map_mul_intVacuum_le (fun τ ↦ (hl τ).2) y,
    fun 𝔪 h𝔪 p hp _ ↦ ?_⟩
  obtain ⟨ν, rfl⟩ : ∃ ν : D.Φ × Unit →₀ ℕ, (fun τ ↦ ν (τ, ())) = l :=
    ⟨equivFunOnFinite.symm fun x ↦ l x.1, rfl⟩
  obtain ⟨i₀, hi₀⟩ := h_unit p
  have h_degree (i : J) : ν.degree * 3 ≤ c i := by
    have h_sum : (ν.degree : ℝ) ≤ D.f * (2 * D.b) := by
      grw [degree_eq_sum, cast_sum, (hl _).2, weight_add_x_pow_le_two_mul_b]
      simp
    rify
    linarith [hc i]
  let valLoss : ℝ := ∑ τ : D.Φ, (padicValNat p (D.lossProduct (ν (τ, ()))) : ℝ)
  let valFactorial : ℝ := ∑ τ : D.Φ, (padicValNat p (ν (τ, ()))! : ℝ)
  have h_leastVal : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 ν
      (D.localPrimeSumTotal p + 2 * valLoss - valFactorial) := by
    simpa only [sum_prod_type, Fintype.sum_unique, PUnit.default_eq_unit] using
      D.leastValLE_twelve ⟨fun τ ↦ (hl τ).1, fun τ ↦ (hl τ).2⟩ hw (i₀ := i₀) fun x ↦ hi₀ x.1
  obtain ⟨γ, y₀, hγ, h_coeff⟩ := D.exists_le_norm_coeff_indicatorDatum hw h_degree h_leastVal h𝔪 y
  refine ⟨γ, y₀, hγ, ?_⟩
  -- Multiply by `l!` and divide by `t`.
  set scaledVac : ℂ := D.M ^ (D.f * 12) * c₀ with h_scaledVac
  have hp_pos : (0 : ℝ) < p := mod_cast hp.out.pos
  have h_normVac : 0 < ‖(ιₚ scaledVac : ℂ_[p])‖ := by simp [h_scaledVac, NeZero.ne D.M, hy]
  have h_factor :
      intFactor * c₀ = scaledVac * (∏ τ : D.Φ, D.lossProduct (ν (τ, ())) : ℕ) ^ 2 := by
    simp [h_scaledVac, intFactor, Finset.prod_pow, mul_right_comm]
  have h_normLoss : ‖(ιₚ (∏ τ : D.Φ, D.lossProduct (ν (τ, ())) : ℕ) : ℂ_[p])‖ = p ^ (-valLoss) :=
    norm_natCast_prod_eq_rpow_neg_sum fun τ ↦ D.lossProduct_ne_zero _
  have h_normFactorial : ‖(ιₚ (∏ τ : D.Φ, (ν (τ, ()))! : ℕ) : ℂ_[p])‖ = p ^ (-valFactorial) :=
    norm_natCast_prod_eq_rpow_neg_sum fun τ ↦ factorial_ne_zero _
  calc (p : ℝ) ^ (-D.localPrimeSumTotal p)
      = (‖(ιₚ scaledVac : ℂ_[p])‖ * (p ^ (-valLoss)) ^ 2)⁻¹ * p ^ (-valFactorial) *
          (p ^ (-(D.localPrimeSumTotal p + 2 * valLoss - valFactorial)) *
            ‖(ιₚ scaledVac : ℂ_[p])‖) := by
        simp only [neg_sub, rpow_sub hp_pos, rpow_add hp_pos, rpow_neg hp_pos.le, two_mul]
        field
    _ ≤ (‖(ιₚ scaledVac : ℂ_[p])‖ * (p ^ (-valLoss)) ^ 2)⁻¹ * p ^ (-valFactorial) *
          ‖ιₚ (P.vacuumScale D.towerExp ^ 12 * coeff γ
            (D.twelveTaylor (D.indicatorDatum 𝔪 y₀)))‖ := by
        gcongr
    _ = _ := by
        rw [← h_normLoss, ← h_normFactorial, h_factor]
        simp only [map_mul, map_div₀, map_pow, norm_mul, norm_div, norm_pow]
        ring

end Data

end New

end GrhPort7
