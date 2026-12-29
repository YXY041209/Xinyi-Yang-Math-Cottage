module

public import GrhPort.G469_8
public import GrhPort.G418_11
public import GrhPort.G351_7
public import GrhPort.G389_6
public import GrhPort.G380_9
public import GrhPort.G441_8
public import GrhPort.G404_7
public import GrhPort.G461_8
public import GrhPort.G364_8

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.Weil.Periods.DescentVanishing
section GrhPort0

/-!
# Vanishing theta descents for unitary groups: Fourier coefficients and periods

This file defines the predicate `New.SiegelWeil.DescentsVanish`, the vanishing of all theta descents
of a function on `U(V)(𝔸)` to `U(W)(𝔸)` for data that are vacua above given places. It studies the
Fourier coefficients of theta lifts between unitary groups along the centre of the unipotent
radical. These coefficients are written as sums over rational frames. Then, for an invertible Gram
matrix, Witt's theorem writes them as integrals modulo a stabiliser.

## Main definitions and results

* `New.SiegelWeil.DescentsVanish`: the descents of `Y` vanish for all data that are vacua above the
  places of `S`.
* `New.Space.Splitting.centreCoeff_integral_eq_tsum`: the coefficient at `j β` keeps the frames `x`
  with Gram matrix `β`.
* `New.SiegelWeil.integral_blockEmb_eq_zero_of_descentsVanish`: split `V = V″ ⊕ V°` into blocks of
  ranks `n₁` and `n₂`. Let `o₁` be the frame of `V″` and `I(h)` the period over `[U(V°)]` of the
  right translate by `h`. The vanishing of a Fourier coefficient of the descents makes `I`, times a
  weight, orthogonal to every additive character of the frame `h⁻¹ o₁` that ignores its components
  at the places of `T` and their conjugates, hence, by Stone–Weierstrass, to every continuous
  function of these characters. On the support of the weight `I` is such a function, so it vanishes
  there.

Notions from other files:
* `New.𝒮`: the Banach space of data on which the Weil representation of a hermitian space acts;
  `New.Space.projOn` projects it on the vectors that are vacua above a set of finite places and
  their conjugates.
* `New.pairTheta W V a b f`: the theta kernel on `U(W)(𝔸) × U(V)(𝔸)` of a datum `f` on `Hom(W, V)`,
  twisted by the characters `a`, `b` of `U(1)`. `New.pairThetaKer` bundles it, and `New.Space.lift`
  for `(pairThetaKer W V a b).swap` integrates a function on `U(V)(𝔸)` against it.
* `New.Space.Splitting.radicalCentre`: the parametrisation of the centre of the unipotent radical by
  adelic `p × p` matrices; `centreCoeff T F g` is the mean of `ψ (tr (T M)) * F (z M * g)` over the
  `M` modulo rational matrices, `z` being this parametrisation.
* `New.WeilData.upsilonU1`: the restriction of the splitting character υ to the norm-one ideles.

## Relation to the literature

Known result: Fourier coefficients of theta lifts as periods over stabilisers. Here a single
non-degenerate coefficient of a theta lift to a split unitary group is unfolded once by Witt's
theorem. Hence a form on the definite U(n) orthogonal to the theta kernels of the split space has
zero period over the complementary unitary group. Source: P. Walls, The theta correspondence,
periods of automorphic forms and special values of standard automorphic L-functions, arXiv
1501.01565 (2015), Prop. 2.1.1; S. Rallis, On the Howe duality conjecture, Compositio Math. 51
(1984) 333–399.
-/

/-! ## Vanishing of descents -/

namespace New.SiegelWeil

open Space Fock

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : m → ℤˣ}

/-- All descents of `Y` from `U(V)` to `U(W)` vanish, for the data that are vacua above the places
of `S` and their conjugates: for every datum `f` on `Hom(W, V)` fixed by the projection `projOn S`,
the function `g ↦ ∫ θ_f(g, h) Y(h) dh` on `U(W)(𝔸)` is zero. The integral is over the adelic
quotient `[U(V)]`, and `θ_f` is the theta kernel of the pair twisted by `a (det h)`, for the
character `a` of `U(1)`. No twist in `g` is taken: it would only multiply a descent by a character
of `det g`. -/
def DescentsVanish (W : Space E n s) (V : Space E m t) (a : AutChar E) (S : Set (FinPlace E))
    (Y : G E t → ℂ) : Prop :=
  ∀ f : 𝒮 (W.hom V), projOn (W.hom V) S f = f → lift (pairThetaKer W V a 1).swap f Y = 0

variable {W : Space E n s} {a : AutChar E}

/-- Translations: let `Y` be an automorphic function on `U(V)(𝔸)` whose descents to `U(W)` vanish
for data that are vacua above `S`. If `h₀` is integral (lies in `localIntGL m w`) at every place `w`
of `S`, then the descents of the right translate of `Y` by `h₀` vanish as well. -/
lemma DescentsVanish.comp_mul_right {V : Space E m t} {S : Set (FinPlace E)} {Y : G E t → ℂ}
    (h_vanish : DescentsVanish W V a S Y) (hY : V.IsAutomorphic Y) {h₀ : G E t}
    (hh₀ : ∀ w ∈ S, h₀.2.atPlace w ∈ localIntGL m w) :
    DescentsVanish W V a S fun h : G E t ↦ Y (h * h₀) := by
  intro f hf
  -- The descent of the translate by `f` is the descent of `Y` by `ω(1, h₀⁻¹) f`.
  have h_move : lift (pairThetaKer W V a 1).swap f (fun h ↦ Y (h * h₀)) =
      lift (pairThetaKer W V a 1).swap (pairWeil W V a 1 (1, h₀⁻¹) f) Y := by
    simpa using ((pairThetaKer W V a 1).swap.lift_omega_left hY h₀⁻¹ (φ := f)).symm
  -- The datum `ω(1, h₀⁻¹) f` is again vacuum above `S`, as `h₀` is integral there.
  rw [h_move]
  exact h_vanish _ (projOn_pairWeil hf (1, h₀⁻¹) fun w hw ↦
    G.onHom_atPlace_mem (by simp) (by simpa using inv_mem (hh₀ w hw)))

/-- To show that all descents of `Y` by data that are vacua off a set `Σ` of places vanish, it is
enough to test special data. Here `V` is definite, `A` is a set of finite places disjoint from its
conjugate, and `Σ = A.conjClosure` consists of the places of `A` and their conjugates. For a
Schwartz–Bruhat function `Ψ` above `A`, the operator `schrodingerOp A Ψ` is the combination of
finite Heisenberg operators with which `Ψ` acts on the data. The special datum of `(P, Ψ)` applies
it to the vacuum `vacElem` of `Hom(W, V)`, and then integrates (`integrated`) the real Heisenberg
operators against the Fock vector `polyVector _ P` of the polynomial `P`, with the signs
`realSigns E (homSigns s 1)` of the coordinates at infinity. -/
lemma DescentsVanish.of_schrodingerOp {V : Space E m 1} {A : Set (FinPlace E)}
    (hA : A.IsConjDisjoint) {Y : G E 1 → ℂ} (hY : V.IsAutomorphic Y)
    (h_special : ∀ (P : MvPolynomial (NumberField.InfinitePlace E × m × n) ℂ)
      (Ψ : (m × n → 𝔸f E) → ℂ) [IsSchwartzBruhat A Ψ],
      lift (pairThetaKer W V a 1).swap
        (integrated (W.hom V) (polyVector (realSigns E (homSigns s 1)) P)
          (schrodingerOp (W.hom V) A Ψ (vacElem (W.hom V)))) Y = 0) :
    DescentsVanish W V a A.conjClosureᶜ Y := by
  intro f hf
  funext g
  -- The descent at `g` is a bounded functional `L g` of the datum, so it suffices to test the data
  -- `v_P ⊗ ρ(x) vacElem` with `x` finite and supported on `Σ`.
  obtain ⟨L, hL⟩ : ∃ L : G E s → 𝒮 (W.hom V) →L[ℂ] ℂ, ∀ (φ : 𝒮 (W.hom V)) (k : G E s),
      lift (pairThetaKer W V a 1).swap φ Y k = L k φ :=
    (pairThetaKer W V a 1).swap.exists_clm_lift (hY.mem_rapidFunctions fun _ _ ↦ rfl)
  rw [hL, Pi.zero_apply]
  refine map_eq_zero_of_map_integrated_eq_zero (W.hom V) hf fun P x hx ↦ ?_
  -- `ρ(x) vacElem` is a multiple of the image of `vacElem` under an operator `schrodingerOp A Ψ`.
  have hx_idem : idem A.conjClosure • x = x := by aesop (add simp idem_apply)
  have h_multiple : (W.hom V).finHeisenbergOp x (vacElem (W.hom V)) = stdLattice.semichar x •
      schrodingerOp (W.hom V) A (schrodingerAct A x (boxIndicator (m × n) A))
        (vacElem (W.hom V)) := by
    simp [schrodingerOp_schrodingerAct_boxIndicator hA, hx_idem, finHeisenbergOp]
  rw [h_multiple, map_smul, map_smul, ← hL, h_special, Pi.zero_apply, smul_zero]

end New.SiegelWeil

/-!
## Fourier coefficients of a theta integral via rational frames

Fourier coefficients of the theta lift of `y` from `U(V)` to `U(W)`, where `W` has the splitting `D`
(`New.Space.Splitting`) with isotropic frames of rank `p`. The element `j` of `E` is the imaginary
element of `New.WeilData`.
-/

namespace New.Space.Splitting

open Matrix MeasureTheory

/-- A monoid that acts on columns acts on matrices, column by column. -/
instance (priority := low) {m p M R : Type*} [Monoid M] [MulAction M (m → R)] :
    MulAction M (Matrix m p R) :=
  (Equiv.piComm _).mulAction M

/-- The unitary group acts on frames by matrix multiplication. -/
lemma _root_.New.U.smul_matrix_eq_mul {m p E : Type*} [CommRing E] [StarRing E] [Fintype m]
    [DecidableEq m] {J : Matrix m m E} (γ : U J) (x : Matrix m p E) :
    γ • x = (γ : Matrix m m E) * x :=
  rfl

section Stabilizer

variable {E m p : Type} [Field E] [CMType E] [Fintype m] [DecidableEq m]
  {t : m → ℤˣ} {V : Space E m t}

/-- The rational stabiliser of a rational frame `x`: the image in `U(V)(𝔸)` of the group of the
rational points `γ` of `U(V)` with `γ x = x`. -/
noncomputable def _root_.New.Space.ratStabilizer (V : Space E m t) (x : Matrix m p E) :
    Subgroup (G E t) :=
  (MulAction.stabilizer (U V.J) x).map V.ratEmbed

/-- The elements of the rational stabiliser of `x` are the images of the rational points of the
unitary group that fix `x`. -/
lemma _root_.New.Space.mem_ratStabilizer {x : Matrix m p E} {k : G E t} :
    k ∈ V.ratStabilizer x ↔ ∃ γ : U V.J, (γ : Matrix m m E) * x = x ∧ V.ratEmbed γ = k :=
  Subgroup.mem_map

instance (x : Matrix m p E) : DiscreteTopology (V.ratStabilizer x) :=
  inferInstanceAs (DiscreteTopology ((MulAction.stabilizer (U V.J) x).map V.ratEmbed))

end Stabilizer

/-- Witt's theorem for frames: if the rational frame `x` has invertible Gram matrix for the form
`V.J`, the rational frames with the same Gram matrix are those whose orbit under the rational
unitary group `U V.J` contains `x`. -/
lemma _root_.New.Space.gram_eq_iff_mem_orbit {E m p : Type} [Field E] [CMType E] [Fintype m]
    [DecidableEq m] [Fintype p] [DecidableEq p] {t : m → ℤˣ} {V : Space E m t} {x : Matrix m p E}
    (h_gram : IsUnit (xᴴ * V.J * x)) (z : Matrix m p E) :
    zᴴ * V.J * z = xᴴ * V.J * x ↔ x ∈ MulAction.orbit (U V.J) z := by
  simp only [MulAction.mem_orbit_iff, U.smul_matrix_eq_mul]
  constructor
  · exact fun hz ↦ V.witt (.of_isUnit_gram (by rwa [hz])) (.of_isUnit_gram h_gram) hz
  · rintro ⟨γ, rfl⟩
    exact (U.gram_invariant γ z z).symm

variable {E n n₀ m p : Type} [Field E] [CMType E] [H : WeilData E] [Fintype n] [DecidableEq n]
  [Fintype n₀] [DecidableEq n₀] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {t : m → ℤˣ} {W : Space E n s} {W₀ : Space E n₀ s₀} (D : W.Splitting W₀ p)
  {V : Space E m t} {a b : AutChar E} {f : 𝒮 (W.hom V)} {g : G E s} {y : G E t → ℂ}

/-- By definition `radicalCentre z` is the element `radicalElement` of the unipotent radical with
zero vector and central part `-2 j z`. -/
lemma radicalCentre_apply (z : Matrix p p (𝔸 E)) :
    D.radicalCentre z = D.radicalElement 0 (-toAdele (H.j * 2 : E) • z) :=
  rfl

/-- The theta kernel of the datum `f` at `(g, h)` is the sum of its terms `D.thetaTerm` over the
rational frames `x`, where `D` is the splitting of `W`. -/
lemma hasSum_thetaTerm (h : G E t) :
    HasSum (fun x : Matrix m p E ↦ D.thetaTerm V a b f g x h) (pairTheta W V a b f (g, h)) :=
  D.hasSum_theta_homSlice V (pairWeil W V a b (g, h) f)

/-- Multiplying `g` on the left by the central unipotent element `radicalCentre z` multiplies the
term of the frame `x` in the theta kernel by `ψ (tr (-j β z))`, where `β` is the Gram matrix of `x`
and `ψ` the standard additive character of the adeles. -/
lemma thetaTerm_radicalCentre_mul (z : Matrix p p (𝔸 E)) (x : Matrix m p E) (h : G E t) :
    D.thetaTerm V a b f (D.radicalCentre z * g) x h =
      stdAddChar E ((-H.j • (xᴴ * V.J * x)).map toAdele * z).trace * D.thetaTerm V a b f g x h := by
  have h_scalar : toAdele (2⁻¹ : E) * -toAdele (H.j * 2 : E) = toAdele (-H.j) := by
    simp [← map_neg, ← map_mul, mul_comm H.j]
  have h_phase :
      toAdele (2⁻¹ : E) * (-toAdele (H.j * 2 : E) • z * (xᴴ * V.J * x).map toAdele).trace =
        ((-H.j • (xᴴ * V.J * x)).map toAdele * z).trace := by
    rw [Matrix.map_smul' _ _ _ (map_mul toAdele), Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      trace_smul, trace_mul_comm z, smul_eq_mul, smul_eq_mul, ← mul_assoc, h_scalar]
  have h_split : pairWeil W V a b (D.radicalCentre z * g, h) f =
      pairWeil W V a b (D.radicalCentre z, 1) (pairWeil W V a b (g, h) f) := by
    simp [rep_apply_apply]
  rw [thetaTerm, h_split, radicalCentre_apply, homSlice_radicalElement, gram_at_point_eq_map,
    h_phase]
  -- The Heisenberg translation in `homSlice_radicalElement` is by the zero vector.
  simp [thetaTerm]

/-- For `y` left invariant under the rational points `V.Γ`, the term of the frame `x` in the theta
kernel at `(g, h)`, times `y h`, does not change when `(x, h)` is replaced by `(γ x, γ h)` with `γ`
rational. -/
lemma thetaTerm_mul_ratEmbed_mul (hΓ : V.Γ.FixesLeft y) (γ : U V.J) (x : Matrix m p E) (h : G E t) :
    D.thetaTerm V a b f g ((γ : Matrix m m E) * x) (V.ratEmbed γ * h) * y (V.ratEmbed γ * h) =
      D.thetaTerm V a b f g x h * y h := by
  rw [thetaTerm_ratEmbed_mul, hΓ (V.ratEmbed γ) ⟨γ, rfl⟩]

/-- For `y` left invariant under the rational points `V.Γ`, the term of the frame `x` in the theta
kernel, times `y`, is left invariant under the rational stabiliser of `x`. -/
lemma fixesLeft_thetaTerm_mul (hΓ : V.Γ.FixesLeft y) (x : Matrix m p E) :
    (V.ratStabilizer x).FixesLeft fun h : G E t ↦ D.thetaTerm V a b f g x h * y h := by
  intro k hk h
  obtain ⟨γ, hγ, rfl⟩ := mem_ratStabilizer.mp hk
  simpa only [hγ] using D.thetaTerm_mul_ratEmbed_mul hΓ γ x h

/-- Let `y` be continuous on `U(V)(𝔸)`, and let the terms of the theta kernel at `g` be absolutely
integrable against `y`. Then the theta lift of `y` at `radicalCentre z * g` is the sum over all
rational frames `x` of `ψ (tr (-j β(x) z))` times the integral over `[U(V)]` of the term of `x` at
`g` against `y`, where `β(x)` is the Gram matrix of `x`. -/
lemma integral_pairTheta_radicalCentre_mul (h_int : D.HasIntegrableTerms V a b f g y)
    (hy : Continuous y) (z : Matrix p p (𝔸 E)) :
    ∫ h : G E t, pairTheta W V a b f (D.radicalCentre z * g, h) * y h ∂V.quotMeasure =
      ∑' x : Matrix m p E, stdAddChar E ((-H.j • (xᴴ * V.J * x)).map toAdele * z).trace *
        ∫ h : G E t, D.thetaTerm V a b f g x h * y h ∂V.quotMeasure := by
  -- Expand the kernel into its terms, each the term at `g` times a number `χ x` of modulus one,
  -- and exchange sum and integral.
  let χ (x : Matrix m p E) : ℂ := stdAddChar E ((-H.j • (xᴴ * V.J * x)).map toAdele * z).trace
  have h_expand (h : G E t) : pairTheta W V a b f (D.radicalCentre z * g, h) * y h =
      ∑' x : Matrix m p E, χ x * (D.thetaTerm V a b f g x h * y h) := by
    simp_rw [← (D.hasSum_thetaTerm h).tsum_eq, D.thetaTerm_radicalCentre_mul, ← tsum_mul_right,
      mul_assoc, χ]
  have h_swap : ∑' x : Matrix m p E, ∫ h, χ x * (D.thetaTerm V a b f g x h * y h) ∂V.quotMeasure =
      ∫ h, ∑' x : Matrix m p E, χ x * (D.thetaTerm V a b f g x h * y h) ∂V.quotMeasure :=
    (hasSum_integral_of_lintegral_tsum_lt_top
      (by simpa [← ofReal_norm, χ, Circle.norm_coe] using h_int) -- since `|χ x| = 1`
      fun x ↦ .const_mul (by fun_prop [thetaTerm]) (χ x)).tsum_eq
  simp_rw [h_expand, ← h_swap, integral_const_mul, χ]

/-- Let `D` split `W`, and take the theta kernel of the datum `f` twisted by the characters `a`,
`b`. Let `y` be continuous on `U(V)(𝔸)`, and let the terms of the kernel at `g` be absolutely
integrable against `y` (`HasIntegrableTerms`). Then the Fourier coefficient along the centre of the
unipotent radical, at `j β` and `g`, of the theta lift of `y` is the sum, over the rational frames
`x` with Gram matrix `β`, of the integrals over `[U(V)]` of the term of `x` times `y`. Here `j` is
the imaginary element of `E` given by `WeilData`. -/
lemma centreCoeff_integral_eq_tsum (h_int : D.HasIntegrableTerms V a b f g y)
    (hy : Continuous y) (β : Matrix p p E) :
    D.centreCoeff (H.j • β)
        (fun k : G E s ↦ ∫ h : G E t, pairTheta W V a b f (k, h) * y h ∂V.quotMeasure) g =
      ∑' x : {x : Matrix m p E | xᴴ * V.J * x = β},
        ∫ h : G E t, D.thetaTerm V a b f g (x : Matrix m p E) h * y h ∂V.quotMeasure := by
  have h_summable :
      Summable fun x : Matrix m p E ↦ ∫ h, D.thetaTerm V a b f g x h * y h ∂V.quotMeasure :=
    (hasSum_integral_of_lintegral_tsum_lt_top h_int (by fun_prop [thetaTerm])).summable
  -- With the character of `j • β` from `centreCoeff`, the frequency of `x` is zero exactly when
  -- `x` has Gram matrix `β`. So the right side is the mean over `z` of a sum over all `x`.
  have h_freq (x : Matrix m p E) : -H.j • (xᴴ * V.J * x) + H.j • β = 0 ↔
      x ∈ {x : Matrix m p E | xᴴ * V.J * x = β} := by
    simp [neg_add_eq_zero, WeilData.j_ne_zero]
  rw [isDualFamily_ratMatrices.tsum_coeff_eq_quotMean _ h_freq h_summable, centreCoeff]
  congr with z
  -- The means over `z` have the same integrand: the characters of `j β` and of `x` multiply.
  simp_rw [D.integral_pairTheta_radicalCentre_mul h_int hy, ← tsum_mul_left,
    isDualFamily_ratMatrices.add_left, mul_assoc, mul_left_comm]

/-- Unfolding. Let `y` be continuous on `U(V)(𝔸)` and left invariant under the rational points, and
let the terms of the theta kernel at `g` be absolutely integrable against `y`. Let `x` be a rational
frame with invertible Gram matrix `β`. Then the term of `x` times `y` is integrable modulo the
rational stabiliser of `x`, and its integral is the Fourier coefficient along the centre of the
unipotent radical, at `j β` and `g`, of the theta lift of `y`. -/
lemma centreCoeff_eq_integral_ratStabilizer (h_int : D.HasIntegrableTerms V a b f g y)
    (hy : Continuous y) (hΓ : V.Γ.FixesLeft y) {x : Matrix m p E}
    (h_gram : IsUnit (xᴴ * V.J * x)) :
    Integrable (fun h : G E t ↦ D.thetaTerm V a b f g x h * y h) (V.ratStabilizer x).quotMeasure ∧
    D.centreCoeff (H.j • (xᴴ * V.J * x))
        (fun k : G E s ↦ ∫ h : G E t, pairTheta W V a b f (k, h) * y h ∂V.quotMeasure) g =
      ∫ h : G E t, D.thetaTerm V a b f g x h * y h ∂(V.ratStabilizer x).quotMeasure := by
  -- By Witt's theorem the frames with the Gram matrix of `x` form one orbit of `U V.J`, and the
  -- sum of `centreCoeff_integral_eq_tsum` over it unfolds.
  rw [D.centreCoeff_integral_eq_tsum h_int hy]
  obtain ⟨h_integrable, -, h_sum⟩ := integral_tsum_orbit_of_lt_top_or_integrable (Γ := V.Γ)
    (μ := volume)
    (S := V.ratStabilizer x) (D := {z : Matrix m p E | zᴴ * V.J * z = xᴴ * V.J * x})
    V.ratEmbed_injective rfl (fun z ↦ by fun_prop [thetaTerm]) (D.thetaTerm_mul_ratEmbed_mul hΓ)
    rfl (gram_eq_iff_mem_orbit h_gram) (.inl h_int)
  exact ⟨h_integrable, h_sum⟩

/-- Unfolding, for a subgroup `S` of `U(V)(𝔸)` that consists of the rational points fixing the
rational frame `x₀`. Let `x₀` have invertible Gram matrix `β`, let `y` be continuous and left
invariant under the rational points, and let the terms of the theta kernel at `g` be absolutely
integrable against `y`. Then the term of `x₀` times `y` is left invariant under `S` and integrable
modulo `S`, and its integral is the Fourier coefficient at `j β` and `g` of the theta lift of
`y`. -/
lemma centreCoeff_eq_integral_stabilizer (h_int : D.HasIntegrableTerms V a b f g y)
    (hy : Continuous y) (hΓ : V.Γ.FixesLeft y) {x₀ : Matrix m p E}
    (h_gram : IsUnit (x₀ᴴ * V.J * x₀)) {S : Subgroup (G E t)}
    (hS : ∀ k : G E t, k ∈ S ↔ ∃ γ : U V.J, (γ : Matrix m m E) * x₀ = x₀ ∧ V.ratEmbed γ = k) :
    (S.FixesLeft fun h : G E t ↦ D.thetaTerm V a b f g x₀ h * y h) ∧
    Integrable (fun h : G E t ↦ D.thetaTerm V a b f g x₀ h * y h) S.quotMeasure ∧
    D.centreCoeff (H.j • (x₀ᴴ * V.J * x₀))
        (fun k : G E s ↦ ∫ h : G E t, pairTheta W V a b f (k, h) * y h ∂V.quotMeasure) g =
      ∫ h : G E t, D.thetaTerm V a b f g x₀ h * y h ∂S.quotMeasure := by
  obtain rfl : S = V.ratStabilizer x₀ := S.ext fun k ↦ (hS k).trans mem_ratStabilizer.symm
  exact ⟨D.fixesLeft_thetaTerm_mul hΓ x₀,
    D.centreCoeff_eq_integral_ratStabilizer h_int hy hΓ h_gram⟩

end New.Space.Splitting

/-!
## Vanishing of periods over a block subgroup

`stdSpace E n` is the definite space with Gram matrix `1`, and `(stdSpace E n).Γ` is its group of
rational points. `(stdSpace ..).quotMeasure` is the measure on the quotient by it. `New.G.blockEmb`
is the block-diagonal embedding of `U(n₁) × U(n₂)` in `U(n)`. The three groups are those of `V″`,
`V°` and `V = V″ ⊕ V°`.

The Fourier coefficient at the unit matrix is unfolded and integrated over `[U(n₂)]`
(`DescentsVanish.integral_frameChar_mul_blockPeriod_eq_zero`). Then the datum is varied, and the
Stone–Weierstrass theorem replaces the characters `ψ_u` by a continuous function `χ` of them that
equals the complex conjugate of the period wherever `frameWeight` is nonzero, so
`frameWeight · |I|²` has integral zero.
-/

namespace New.SiegelWeil

open Matrix MeasureTheory Measure WeilData Space Gf Exchange G Splitting Subgroup
  ContinuousMap AddChar

/-- A continuous function `f` on a compact space that depends only on the image under a continuous
map `p` to a normal Hausdorff space is a continuous function of `p`. -/
lemma exists_continuousMap_comp_eq {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [T4Space X] (p : C(K, X)) (f : C(K, ℂ))
    (h_fibre : ∀ a b : K, p a = p b → f a = f b) :
    ∃ χ : C(X, ℂ), ∀ a : K, χ (p a) = f a := by
  -- `f` descends to the compact image of `p`, and Tietze's theorem extends it to `X`.
  let q : C(K, Set.range p) := ⟨Set.rangeFactorization p, p.continuous.subtype_mk _⟩
  have hq : Topology.IsQuotientMap q :=
    q.continuous.isClosedMap.isQuotientMap q.continuous Set.rangeFactorization_surjective
  have h_factors : Function.FactorsThrough f q :=
    fun a b hab ↦ h_fibre a b (congrArg Subtype.val hab)
  obtain ⟨χ, hχ⟩ := (hq.lift f h_factors).exists_restrict_eq (isCompact_range p.continuous).isClosed
  refine ⟨χ, fun a ↦ ?_⟩
  calc χ (p a) = χ.restrict (Set.range p) (q a) := rfl
    _ = f a := by rw [hχ, ← ContinuousMap.comp_apply, hq.lift_comp]

variable {E n n₁ n₂ : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] (o : n₁ ⊕ n₂ ≃ n)
  (hs : (1 : n → ℤˣ) ∘ o = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))

variable (E) in
/-- The matrix whose columns are the basis vectors of the first block of the splitting
`n₁ ⊕ n₂ ≃ n`. In the comments below this frame is written `o₁`. -/
noncomputable def firstFrame : Matrix n n₁ (𝔸 E) := (inclMatrix E (o ∘ .inl)).map toAdele

/-- The frame `h⁻¹ o₁`, where `o₁` stands for `firstFrame E o`. -/
noncomputable def movedFrame (h : G E (1 : n → ℤˣ)) : Matrix n n₁ (𝔸 E) :=
  h⁻¹.adeleMatrix * firstFrame E o

/-- The embedding `h₂ ↦ diag(1, h₂)` of the unitary group of the second block of the splitting
`n₁ ⊕ n₂ ≃ n` in that of the whole space. -/
noncomputable def secondBlock : G E (1 : n₂ → ℤˣ) →* G E (1 : n → ℤˣ) :=
  (blockEmb hs).comp (.inr (G E (1 : n₁ → ℤˣ)) (G E (1 : n₂ → ℤˣ)))

/-- The period `I(h) = ∫ Y(diag(h₁, h₂) h) dh₂` over the adelic quotient `[U(n₂)]`, for a fixed
`h₁`. -/
noncomputable def blockPeriod (Y : G E (1 : n → ℤˣ) → ℂ) (h₁ : G E (1 : n₁ → ℤˣ))
    (h : G E (1 : n → ℤˣ)) : ℂ :=
  ∫ h₂ : G E (1 : n₂ → ℤˣ), Y (blockEmb hs (h₁, h₂) * h) ∂(stdSpace E n₂).quotMeasure

/-- The value `ψ_u(x) = ψ(δ ∑ u_{ij} x_{ij})` at a frame `x`, with `ψ` the standard additive
character, `δ = invDifferentIdele E` an idele whose finite part generates the inverse different, and
the components of the sum at the places of `T` and their conjugates replaced by zero. -/
noncomputable def frameChar [WeilData E]
    (T : Set (FinPlace E)) (x : Matrix n n₁ (𝔸 E)) (u : n × n₁ → 𝔸 E) :
    Circle :=
  stdAddChar E (invDifferentIdele E * ((1 - idemAdele T.conjClosure) * u ⬝ᵥ matrixToVec x : 𝔸 E))

/-- The weight `vac[α₀ x] = |e(α₀ x)|²` of a frame `x`, with `e = vacuumFn` the vacuum function on
adelic vectors and `α₀ = scaleIdele E`. It is called the slice of the vacuum below: up to a nonzero
constant, it is what the vacuum datum contributes to the term of a frame in the theta kernel. -/
noncomputable def frameWeight [WeilData E] (x : Matrix n n₁ (𝔸 E)) : ℝ :=
  ‖vacuumFn ((scaleIdele E : 𝔸 E) • matrixToVec x)‖ ^ 2

/-- The block-diagonal element `diag(g₁, g₂)` acts on the frame `o₁` of the first block through
`g₁`. -/
lemma blockEmb_mul_firstFrame (g : G E (1 : n₁ → ℤˣ) × G E (1 : n₂ → ℤˣ)) :
    (blockEmb hs g).adeleMatrix * firstFrame E o = firstFrame E o * g.1.adeleMatrix := by
  simp [reindex_equiv o, blockEmb, firstFrame, inclMatrix, Matrix.mul_apply, ← ext_iff,
    Matrix.one_apply]

/-- The stabiliser of the frame `o₁` is the second block: `g` fixes the first `n₁` basis vectors if
and only if it is `diag(1, v)` for some `v` in `U(n₂)(𝔸)`. -/
lemma mem_range_secondBlock {g : G E (1 : n → ℤˣ)} :
    g ∈ (secondBlock o hs).range ↔ g.adeleMatrix * firstFrame E o = firstFrame E o := by
  constructor
  · rintro ⟨v, rfl⟩
    simp [secondBlock, blockEmb_mul_firstFrame]
  · intro hg
    -- In the basis indexed by `n₁ ⊕ n₂` the first block of columns of `g` is that of `1`.
    let g' : G E ((1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ)) := reindex o.symm hs g
    have h_entry (i : n) (j : n₁) :
        g.adeleMatrix i (o (.inl j)) = (1 : Matrix n n (𝔸 E)) i (o (.inl j)) := by
      simpa [firstFrame, inclMatrix, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hg i j
    have h_cols : g'.adeleMatrix.toCols₁ = fromRows 1 0 := by
      ext i j : 1
      change g.adeleMatrix (o i) (o (.inl j)) = _
      cases i <;> simp [h_entry, Matrix.one_apply]
    obtain ⟨a, ha⟩ : ∃ a : U (stdForm E (1 : n₂ → ℤˣ)),
        U.sum stdForm_sum (1, a) = g'.toUnitary :=
      ((U.exists_sum_eq_iff_toCols_eq stdForm_sum).right (by simp)).mpr h_cols
    have ha_mat : g'.adeleMatrix = fromBlocks 1 0 0 (a : Matrix n₂ n₂ (𝔸 E)) :=
      (congrArg (fun k : U (stdForm E _) ↦ k.val.val) ha).symm
    have h_sum : G.sum (1, toUnitary.symm a) = g' := by
      apply ext_adeleMatrix
      rw [adeleMatrix_sum, ha_mat]
      simp [adeleMatrix]
    refine ⟨toUnitary.symm a, ?_⟩
    change (reindex o.symm hs).symm (G.sum (1, toUnitary.symm a)) = g
    rw [h_sum, MulEquiv.symm_apply_apply]

/-- The frame `h⁻¹ o₁` does not change when `h` is multiplied on the left by the second block. -/
lemma movedFrame_secondBlock_mul (v : G E (1 : n₂ → ℤˣ)) (h : G E (1 : n → ℤˣ)) :
    movedFrame o (secondBlock o hs v * h) = movedFrame o h := by
  have h_fix : (secondBlock o hs v⁻¹).adeleMatrix * firstFrame E o = firstFrame E o :=
    (mem_range_secondBlock o hs).1 ⟨v⁻¹, rfl⟩
  rw [movedFrame, _root_.mul_inv_rev, adeleMatrix_mul, Matrix.mul_assoc, ← map_inv, h_fix,
    movedFrame]

/-- An element of `U(n₂)(𝔸)` is rational if and only if its image in `U(n)(𝔸)` is rational. -/
lemma comap_Gamma_secondBlock : (stdSpace E n).Γ.comap (secondBlock o hs) = (stdSpace E n₂).Γ :=
  ext (by simp [secondBlock])

/-- `diag(h₁, h₂) = diag(1, h₂) diag(h₁, 1)`. -/
lemma blockEmb_eq_secondBlock_mul (h₁ : G E (1 : n₁ → ℤˣ)) (h₂ : G E (1 : n₂ → ℤˣ)) :
    blockEmb hs (h₁, h₂) = secondBlock o hs h₂ * blockEmb hs (h₁, 1) := by
  simp [secondBlock, ← map_mul]

/-- The second block commutes with `diag(h₁, 1)⁻¹`. -/
lemma inv_blockEmb_mul_secondBlock_mul (h₁ : G E (1 : n₁ → ℤˣ)) (v : G E (1 : n₂ → ℤˣ))
    (g : G E (1 : n → ℤˣ)) :
    (blockEmb hs (h₁, 1))⁻¹ * (secondBlock o hs v * g) =
      secondBlock o hs v * ((blockEmb hs (h₁, 1))⁻¹ * g) := by
  simp [secondBlock, ← mul_assoc, ← map_inv, ← map_mul]

omit [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] in
@[fun_prop] lemma continuous_movedFrame : Continuous (movedFrame (E := E) o) := by
  unfold movedFrame
  fun_prop

omit [DecidableEq n] [DecidableEq n₁] in
@[fun_prop] lemma continuous_frameChar [WeilData E] (T : Set (FinPlace E)) :
    Continuous (frameChar (n := n) (n₁ := n₁) T) := by
  unfold frameChar
  fun_prop [matrixToVec]

@[fun_prop] lemma continuous_frameWeight [WeilData E] :
    Continuous (frameWeight (E := E) (n := n) (n₁ := n₁)) :=
  (isVacuum_vacuumFn (s := 1).cont.comp (by fun_prop [matrixToVec])).norm.pow 2

omit [DecidableEq n] [DecidableEq n₁] in
/-- The slice `frameWeight x = vac[α₀ x]` of the vacuum is not zero exactly when all entries of `x`
have integral finite part. -/
lemma frameWeight_ne_zero_iff [WeilData E] {x : Matrix n n₁ (𝔸 E)} :
    frameWeight x ≠ 0 ↔ ∀ (a : n) (b : n₁), (x a b).2 ∈ Ô E := by
  classical
  simp [frameWeight, vacuumFn, matrixToVec, val_scaleIdele_snd]

omit [Fintype n₂] [DecidableEq n₂] in
/-- If the slice `frameWeight` of the vacuum is not zero at the frame `h⁻¹ o₁`, then this frame is
`γ⁻¹ o₁` for some `γ` whose finite part lies in `stdLevel E n`, the group of integral points. -/
lemma exists_movedFrame_eq [WeilData E] {h : G E (1 : n → ℤˣ)}
    (h_weight : frameWeight (movedFrame o h) ≠ 0) :
    ∃ γ : G E (1 : n → ℤˣ), γ.2 ∈ stdLevel E n ∧ movedFrame o γ = movedFrame o h := by
  -- The finite parts `X` of `o₁` and `X'` of `h⁻¹ o₁` are integral orthonormal frames, so Witt's
  -- theorem over `Ô` gives an integral `d` with `d X = X'`.
  let X : Matrix n n₁ (𝔸f E) := inclMatrix (𝔸f E) (o ∘ .inl)
  let X' : Matrix n n₁ (𝔸f E) := h⁻¹.2.val.val * X
  have hX_gram : Xᴴ * (1 : Matrix n n (𝔸f E)) * X = 1 := by
    simp [X, inclMatrix, Matrix.mul_apply, ← ext_iff, Matrix.one_apply]
  have hX'_gram : X'ᴴ * (1 : Matrix n n (𝔸f E)) * X' = 1 :=
    (U.gram_invariant h⁻¹.2 X X).trans hX_gram
  have hX_int : IsIntMatrix (Ô E) X := by
    simp [X, IsIntMatrix, inclMatrix, ite_mem, Matrix.one_apply]
  have hX'_int : IsIntMatrix (Ô E) X' := by
    simpa [movedFrame, firstFrame, X, X', IsIntMatrix, inclMatrix, Matrix.mul_apply,
      Matrix.one_apply] using frameWeight_ne_zero_iff.1 h_weight
  obtain ⟨d, hd_mem, hdX⟩ := witt_Ô_of_orthonormal hX_gram hX'_gram hX_int hX'_int
  -- Take `γ⁻¹` with the infinite part of `h⁻¹` and the finite part `d`.
  let γInv : G E (1 : n → ℤˣ) := (h⁻¹.1, d)
  have h_frame : γInv.adeleMatrix * firstFrame E o = h⁻¹.adeleMatrix * firstFrame E o := by
    ext i j : 1
    suffices γInv.adeleMatrix i (o (.inl j)) = h⁻¹.adeleMatrix i (o (.inl j)) by
      simpa [firstFrame, inclMatrix, Matrix.mul_apply, Matrix.one_apply]
    refine Prod.ext rfl ?_
    simpa [γInv, X, X', inclMatrix, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hdX i j
  exact ⟨γInv⁻¹, inv_mem hd_mem, by rw [movedFrame, inv_inv, h_frame, movedFrame]⟩

/-- The characters `ψ_u` separate frames away from `T` and its conjugates: two frames with the same
values `frameChar T` agree once their components at these places are removed, that is, after
multiplying by `1 - idemAdele T.conjClosure`, where `idemAdele T.conjClosure` is `1` at these places
and `0` elsewhere. -/
lemma smul_eq_of_frameChar_eq [WeilData E] {T : Set (FinPlace E)} {x x' : Matrix n n₁ (𝔸 E)}
    (h_char_eq : frameChar T x = frameChar T x') :
    (1 - idemAdele T.conjClosure) • x = (1 - idemAdele T.conjClosure) • x' := by
  ext p q : 1
  set e : 𝔸 E := 1 - idemAdele T.conjClosure with he
  -- Test with the `u` supported at the entry `(p, q)`, and use that `ψ` is non-degenerate.
  have h_char (r : 𝔸 E) : stdAddChar E
      (r * (invDifferentIdele E * (e • x) p q - invDifferentIdele E * (e • x') p q)) = 1 := by
    rw [← div_eq_one.2 (congrFun h_char_eq (Pi.single (p, q) r)), frameChar, frameChar,
      ← map_sub_eq_div]
    congr 1
    simp only [single_dotProduct, matrixToVec, Matrix.smul_apply, smul_eq_mul, ← he]
    ring
  exact (invDifferentIdele E).mul_right_inj.1
    (sub_eq_zero.1 (eq_zero_of_forall_stdAddChar_eq_one h_char))

/-- The invariant measure on `U(n₂)(𝔸) \ U(n)(𝔸)`, carried by `U(n)(𝔸)`. -/
noncomputable abbrev blockQuotMeasure : Measure (G E (1 : n → ℤˣ)) :=
  cosetMeasure volume volume (secondBlock (E := E) o hs)

/-- The embedding of the second block is a closed embedding of `U(n₂)(𝔸)` in `U(n)(𝔸)`. -/
lemma isClosedEmbedding_secondBlock : Topology.IsClosedEmbedding (secondBlock (E := E) o hs) :=
  (isClosedEmbedding_blockEmb hs).comp
    ⟨isEmbedding_prodMkRight 1, (isClosedMap_prodMk_left 1).isClosed_range⟩

/-- The period `I(h) = ∫ Y(diag(h₁, h₂) h) dh₂` of a continuous function `Y` on `[U(n)]` is
continuous in `h`. -/
lemma continuous_blockPeriod {Y : G E (1 : n → ℤˣ) → ℂ} (hY_cont : Continuous Y)
    (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ)) :
    Continuous (blockPeriod o hs Y h₁) := by
  obtain ⟨C, hC⟩ :=
    (isRapid_of_isCocompact hY_cont hY_inv (stdSpace E n).isCocompact_Gamma).bounded
  exact continuous_of_dominated (by fun_prop) (fun h ↦ .of_forall fun h₂ ↦ hC _)
    (integrable_const C) (.of_forall (by fun_prop))

/-- For a continuous function `Y` on `[U(n)]`, the period `I(h) = ∫ Y(diag(h₁, h₂) h) dh₂` is left
invariant under the second block, so it depends only on the frame `h⁻¹ o₁`. -/
lemma blockPeriod_eq_of_movedFrame_eq {Y : G E (1 : n → ℤˣ) → ℂ} (hY_cont : Continuous Y)
    (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ)) {a b : G E (1 : n → ℤˣ)}
    (hab : movedFrame o a = movedFrame o b) :
    blockPeriod o hs Y h₁ a = blockPeriod o hs Y h₁ b := by
  have h_fix : (a * b⁻¹).adeleMatrix * firstFrame E o = firstFrame E o := by
    calc (a * b⁻¹).adeleMatrix * firstFrame E o = a.adeleMatrix * movedFrame o b := by
          rw [adeleMatrix_mul, Matrix.mul_assoc, movedFrame]
      _ = (a * a⁻¹).adeleMatrix * firstFrame E o := by
          rw [← hab, adeleMatrix_mul, Matrix.mul_assoc, movedFrame]
      _ = firstFrame E o := by simp
  obtain ⟨v, hv⟩ : ∃ v : G E (1 : n₂ → ℤˣ), secondBlock o hs v = a * b⁻¹ :=
    (mem_range_secondBlock o hs).2 h_fix
  have h_inv : (stdSpace E n₂).Γ.FixesLeft fun h₂ ↦ Y (blockEmb hs (h₁, h₂) * b) := by
    intro γ hγ h₂
    simp only [blockEmb_eq_secondBlock_mul o hs h₁ (γ * h₂), blockEmb_eq_secondBlock_mul o hs h₁ h₂,
      map_mul, mul_assoc]
    exact hY_inv _ ((comap_Gamma_secondBlock o hs).ge hγ) _
  have h_shift (h₂ : G E (1 : n₂ → ℤˣ)) :
      blockEmb hs (h₁, h₂) * a = blockEmb hs (h₁, h₂ * v) * b := by
    rw [← mul_inv_eq_iff_eq_mul, mul_assoc, ← hv]
    simp [secondBlock, ← map_mul]
  -- The measure on `[U(n₂)]` is invariant under right translation by `v`.
  have h_translate : ∫ h₂, Y (blockEmb hs (h₁, h₂ * v) * b) ∂(stdSpace E n₂).quotMeasure =
      ∫ h₂, Y (blockEmb hs (h₁, h₂) * b) ∂(stdSpace E n₂).quotMeasure :=
    ((stdSpace E n₂).integral_comp_mul_right v h_inv (by fun_prop)).1
  simpa only [blockPeriod, h_shift] using h_translate

/-- The rational points of the second block are the rational points of `U(n)` that fix the
frame `o₁`. -/
lemma mem_map_Gamma_secondBlock (k : G E (1 : n → ℤˣ)) :
    k ∈ (stdSpace E n₂).Γ.map (secondBlock o hs) ↔
      ∃ γ : U (stdSpace E n).J,
        (γ : Matrix n n E) * inclMatrix E (o ∘ .inl) = inclMatrix E (o ∘ .inl) ∧
          (stdSpace E n).ratEmbed γ = k := by
  have h_fix (γ : U (stdSpace E n).J) : (stdSpace E n).ratEmbed γ ∈ (secondBlock o hs).range ↔
      (γ : Matrix n n E) * inclMatrix E (o ∘ .inl) = inclMatrix E (o ∘ .inl) := by
    rw [mem_range_secondBlock]
    simp [adeleMatrix_ratEmbed, firstFrame, inclMatrix, Matrix.mul_apply, ← ext_iff,
      ← (toAdele (E := E)).injective.eq_iff]
  rw [← comap_Gamma_secondBlock o hs, map_comap_eq, mem_inf]
  constructor
  · rintro ⟨hk, γ, rfl⟩
    exact ⟨γ, (h_fix γ).1 hk, rfl⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨(h_fix γ).2 hγ, γ, rfl⟩

/-- The frame attached to `diag(h₁, 1)⁻¹ g` is `g⁻¹ o₁ h₁`. -/
lemma movedFrame_inv_blockEmb_mul (h₁ : G E (1 : n₁ → ℤˣ)) (g : G E (1 : n → ℤˣ)) :
    movedFrame o ((blockEmb hs (h₁, 1))⁻¹ * g) = g⁻¹.adeleMatrix *
      (firstFrame E o * h₁.adeleMatrix) := by
  rw [movedFrame, _root_.mul_inv_rev, inv_inv, adeleMatrix_mul, Matrix.mul_assoc,
    blockEmb_mul_firstFrame]

variable [WeilData E]

/-- The theta integral of a datum `f` for the split space `hyperbolicSpace E n₁` against a rapidly
decreasing function `Y` on `U(n)(𝔸)` converges absolutely term by term (`HasIntegrableTerms`),
because the sum of the norms of the terms grows at most like a power of the height. -/
lemma hasIntegrableTerms_hyperbolicSplitting_of_isRapid {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY : (stdSpace E n).IsRapid Y) (a : AutChar E)
    (f : 𝒮 ((hyperbolicSpace E n₁).hom (stdSpace E n))) (g : G E (hyperbolicSigns n₁)) :
    (hyperbolicSplitting E n₁).HasIntegrableTerms (stdSpace E n) a 1 f g Y := by
  obtain ⟨C, N, h_growth⟩ :=
    (hyperbolicSplitting E n₁).exists_tsum_thetaTerm_le (stdSpace E n) a 1 g
  obtain ⟨C', h_decay⟩ := hY N
  refine IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal _
    ⟨(|C| * ‖f‖ * C').toNNReal, fun h ↦ ?_⟩
  calc ∑' x : Matrix n n₁ E,
        ‖(hyperbolicSplitting E n₁).thetaTerm (stdSpace E n) a 1 f g x h * Y h‖ₑ
      = (∑' x : Matrix n n₁ E,
          ‖(hyperbolicSplitting E n₁).thetaTerm (stdSpace E n) a 1 f g x h‖ₑ) * ‖Y h‖ₑ := by
        simp_rw [enorm_mul, ENNReal.tsum_mul_right]
    _ ≤ ENNReal.ofReal (|C| * ‖f‖ * (stdSpace E n).height h ^ N) * ‖Y h‖ₑ := by grw [h_growth f h]
    _ = ENNReal.ofReal (|C| * ‖f‖ * (‖Y h‖ * (stdSpace E n).height h ^ N)) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _), mul_right_comm, mul_assoc]
    _ ≤ ENNReal.ofReal (|C| * ‖f‖ * C') := by grw [h_decay]

/-- Let `f` be the Heisenberg translate of the vacuum along the vector of the isotropic subspace of
`A.homSource V` that has coordinates `α₀ ū` in the adapted basis, where `α₀ = scaleIdele E` and the
components of `u` at `T` and its conjugates are removed. The theta value of the mixed model of `f`
at the frame `α₀ x` is `c · ψ_u(x) · vac[α₀ x]`, with `c ≠ 0` independent of `x`. Here `ψ_u` is
`frameChar T · u` and `vac[α₀ ·]` is `frameWeight`. The complement of `A` is the zero space
`stdSpace E Empty`, and `θ` is the theta function of its `hom V`. -/
lemma exists_theta_homSlice_eq_mul_frameChar (T : Set (FinPlace E)) (u : n × n₁ → 𝔸 E) :
    let V : Space E n 1 := stdSpace E n
    let A : (hyperbolicSpace E n₁).Splitting (stdSpace E Empty) n₁ := hyperbolicSplitting E n₁
    let f : 𝒮 ((hyperbolicSpace E n₁).hom V) := ((hyperbolicSpace E n₁).hom V).ϱ
      (((A.homSource V).kAdelic * (adaptedHomBasis n₁ V).val) *ᵥ
        (scaleIdele E).val • star ((1 - idemAdele T.conjClosure) • u))
      ((hyperbolicSpace E n₁).hom V).vacElem
    ∃ c ≠ (0 : ℂ), ∀ x : Matrix n n₁ (𝔸 E),
      ((stdSpace E Empty).hom V).θ (A.homSlice V ((scaleIdele E).val • x) f) =
        c * (frameChar T x u * frameWeight x) := by
  intro V A f
  have h_base : IsBaseAdapted A := by
    refine ⟨isOrthoIntegral_hyperbolicSpace.2.of_eq_submatrix_mul (id ⊕ᵥ Empty.elim) .one ?_⟩
    simp [lAdelic, kAdelic, A, hyperbolicSplitting, Matrix.mul_apply, ← ext_iff, Matrix.one_apply]
  -- In the mixed model the vacuum is a nonzero constant times the square norm of `vacuumFn`.
  obtain ⟨c, hc_ne, h_vac⟩ : ∃ c ≠ (0 : ℂ), ∀ z : n × n₁ → 𝔸 E,
      (A.homSource V).slice z ((hyperbolicSpace E n₁).hom V).vacElem =
        (c * ‖vacuumFn ((adaptedHomBasis n₁ V).valᴴ *ᵥ z)‖ ^ 2) •
          ((stdSpace E Empty).hom V).vacElem := by
    simpa using (isAdapted_homSource A V (h := h_base)).slice_omega_vacElem
  refine ⟨c, hc_ne, fun x ↦ ?_⟩
  have h_slice : A.homSlice V ((scaleIdele E).val • x) ((hyperbolicSpace E n₁).hom V).vacElem =
      (c * frameWeight x) • ((stdSpace E Empty).hom V).vacElem := by
    simp [homSlice_eq_adapted_slice, h_vac, frameWeight, ← conjTranspose_mul]
  -- The Heisenberg translation multiplies the mixed model at `α₀ x` by `ψ_u(x)`.
  have h_half (a r : 𝔸 E) : toAdele (j / 2 : E) * ((a + a) * r) = toAdele (j : E) * (a * r) := by
    conv_rhs => rw [← add_halves (j : E), map_add]
    ring
  have h_shift : A.homSlice V ((scaleIdele E).val • x) f = (frameChar T x u : ℂ) •
      A.homSlice V ((scaleIdele E).val • x) ((hyperbolicSpace E n₁).hom V).vacElem := by
    simp [homSlice_eq_adapted_slice, f, V, adelicHeisenberg, star_mulVec, dotProduct_mulVec,
      ← conjTranspose_mul, ← add_mul, h_half, frameChar, invDifferentIdele, mul_assoc]
  have h_one : ((stdSpace E Empty).hom V).θ ((stdSpace E Empty).hom V).vacElem = 1 := by
    simp [vacElem_apply_eq_prod_lineTheta, Finset.univ_eq_empty, funext_iff]
  simp [h_shift, h_slice, h_one, mul_left_comm]

/-- Let `Y` be a continuous function on `[U(n)]` whose descents to the split space
`hyperbolicSpace E n₁` vanish for all data that are vacuum at `T`. Then `ψ_u(x) · vac[α₀ x] · Y(g)`,
with the frame `x = g⁻¹ o₁ h₁` and `o₁ = firstFrame E o`, is integrable over `U(n)(𝔸)` modulo the
rational points of `U(n₂)`, with integral zero. Here `ψ_u(x) = ψ(δ ∑ u_{ij} x_{ij})`
(`frameChar T`), where `δ` generates the inverse different and the terms at `T` and their conjugates
are dropped. Also `vac[α₀ x] = |e(α₀ x)|²` (`frameWeight`), with `e` the vacuum function and
`α₀ = scaleIdele E`. The character of the split space is that of the zero space, `1`, times
`upsilonU1` for each of the `n₁` hyperbolic planes. -/
lemma DescentsVanish.integral_frameChar_eq_zero {T : Set (FinPlace E)} {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY_cont : Continuous Y) (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ))
    (hkill : DescentsVanish (hyperbolicSpace E n₁) (stdSpace E n) (1 * upsilonU1 ^ Fintype.card n₁)
      T Y)
    (u : n × n₁ → 𝔸 E) :
    let x (g : G E (1 : n → ℤˣ)) : Matrix n n₁ (𝔸 E) := movedFrame o ((blockEmb hs (h₁, 1))⁻¹ * g)
    let ν : Measure (G E (1 : n → ℤˣ)) :=
      ((stdSpace E n₂).Γ.map (secondBlock o hs)).quotMeasure
    Integrable (fun g : G E (1 : n → ℤˣ) ↦ frameChar T (x g) u * frameWeight (x g) • Y g) ν ∧
      ∫ g : G E (1 : n → ℤˣ), frameChar T (x g) u * frameWeight (x g) • Y g ∂ν = 0 := by
  -- The integral is, up to a nonzero factor, a Fourier coefficient of the descent by a Heisenberg
  -- translate `f` of the vacuum; `f` is vacuum at `T`, so this descent is zero.
  intro x ν
  let V : Space E n 1 := stdSpace E n
  let A : (hyperbolicSpace E n₁).Splitting (stdSpace E Empty) n₁ := hyperbolicSplitting E n₁
  let υ : AutChar E := 1 * upsilonU1 ^ Fintype.card n₁
  let f : 𝒮 ((hyperbolicSpace E n₁).hom V) := ((hyperbolicSpace E n₁).hom V).ϱ
    (((A.homSource V).kAdelic * (adaptedHomBasis n₁ V).val) *ᵥ
      (scaleIdele E).val • star ((1 - idemAdele T.conjClosure) • u))
    ((hyperbolicSpace E n₁).hom V).vacElem
  have hf_vac : projOn ((hyperbolicSpace E n₁).hom V) T f = f := by
    simp +contextual [f, mulVec_smul]
  have h_killed : (fun g : G E (hyperbolicSigns n₁) ↦
      ∫ h, pairTheta (hyperbolicSpace E n₁) V υ 1 f (g, h) * Y h ∂V.quotMeasure) = 0 :=
    hkill f hf_vac
  -- Unfold the coefficient at the rational frame `x₀` and the Levi element `g₀` given by `α₀ h₁`.
  let x₀ : Matrix n n₁ E := inclMatrix E (o ∘ .inl)
  let m : GL n₁ (𝔸 E) := scaleIdele E • h₁.toUnitary
  let g₀ : G E (hyperbolicSigns n₁) := A.levi (m, 1)
  have h_terms : A.HasIntegrableTerms V υ 1 f g₀ Y :=
    hasIntegrableTerms_hyperbolicSplitting_of_isRapid
      (isRapid_of_isCocompact hY_cont hY_inv V.isCocompact_Gamma) υ f g₀
  have h_gram : IsUnit (x₀ᴴ * V.J * x₀) :=
    ⟨1, by simp [x₀, V, inclMatrix, Matrix.mul_apply, ← ext_iff, Matrix.one_apply]⟩
  obtain ⟨h_int, h_coeff⟩ : Integrable (fun g ↦ A.thetaTerm V υ 1 f g₀ x₀ g * Y g) ν ∧
      A.centreCoeff (j (E := E) • (x₀ᴴ * V.J * x₀))
          (fun g ↦ ∫ h, pairTheta (hyperbolicSpace E n₁) V υ 1 f (g, h) * Y h ∂V.quotMeasure) g₀ =
        ∫ g, A.thetaTerm V υ 1 f g₀ x₀ g * Y g ∂ν :=
    (A.centreCoeff_eq_integral_stabilizer h_terms hY_cont hY_inv h_gram
      (mem_map_Gamma_secondBlock o hs)).right
  have h_zero : ∫ g, A.thetaTerm V υ 1 f g₀ x₀ g * Y g ∂ν = 0 := by
    rw [← h_coeff, h_killed]
    simp [centreCoeff]
  -- The term of `x₀` is `c · ψ_u(x) · vac[α₀ x]` with `c = c₁ c₂ ≠ 0`: the Levi element contributes
  -- the factor `c₁` and moves the frame to `α₀ x`.
  obtain ⟨c₂, hc₂_ne, h_theta⟩ : ∃ c₂ ≠ (0 : ℂ), ∀ y : Matrix n n₁ (𝔸 E),
      ((stdSpace E Empty).hom V).θ (A.homSlice V ((scaleIdele E).val • y) f) =
        c₂ * (frameChar T y u * frameWeight y) :=
    exists_theta_homSlice_eq_mul_frameChar T u
  -- `c₁` is the scalar by which the Levi element acts in the mixed model.
  let c₁ : ℂ := ((AutChar.spaceChar (1 : AutChar E) (Fintype.card n)).val m.det : ℂ)⁻¹ *
    (√(ideleAbs m.det) : ℝ) ^ Fintype.card n
  have hc_ne : c₁ * c₂ ≠ 0 := by simp [c₁, hc₂_ne]
  have h_frame (g : G E (1 : n → ℤˣ)) :
      g⁻¹.adeleMatrix * (V.x⁻¹.val * x₀.map toAdele) * m.val = (scaleIdele E).val • x g := by
    simp [x, movedFrame_inv_blockEmb_mul, V, m, x₀, firstFrame, Matrix.mul_assoc, Units.smul_def,
      adeleMatrix]
  have h_trivial (g : G E (1 : n → ℤˣ)) (φ : 𝒮 ((stdSpace E Empty).hom V)) :
      pairWeil (stdSpace E Empty) V 1 1 (1, g) φ = φ := by
    simp [pairWeil_apply, Subsingleton.eq_one (G.onHom (1, g))]
  have h_term (g : G E (1 : n → ℤˣ)) : A.thetaTerm V υ 1 f g₀ x₀ g * Y g =
      c₁ * c₂ * (frameChar T (x g) u * frameWeight (x g) • Y g) := by
    rw [Splitting.thetaTerm, homSlice_levi, h_frame, h_trivial, map_smul, h_theta]
    simp only [c₁, smul_eq_mul, Complex.real_smul, mul_assoc]
  simp only [h_term, integral_const_mul, mul_eq_zero_iff_left hc_ne] at h_int h_zero
  exact ⟨(integrable_const_mul_iff hc_ne.isUnit _).1 h_int, h_zero⟩

/-- Integrating first over `[U(n₂)]`. Let `Y` be a continuous function on `[U(n)]` whose descents to
`hyperbolicSpace E n₁`, with character `upsilonU1 ^ n₁`, vanish for all data that are vacuum at `T`.
Set `h = diag(h₁, 1)⁻¹ g`, the frame `x = h⁻¹ o₁` with `o₁ = firstFrame E o`, and
`I(h) = ∫ Y(diag(h₁, h₂) h) dh₂` over `[U(n₂)]`. Then `ψ_u(x) · vac[α₀ x] · I(h)` is integrable over
`U(n₂)(𝔸) \ U(n)(𝔸)` with integral zero. Here `ψ_u(x) = ψ(δ ∑ u_{ij} x_{ij})` without the terms at
`T` and their conjugates, and `vac[α₀ x] = |e(α₀ x)|²`, with `e` the vacuum function and
`α₀ = scaleIdele E`. -/
lemma DescentsVanish.integral_frameChar_mul_blockPeriod_eq_zero {T : Set (FinPlace E)}
    {Y : G E (1 : n → ℤˣ) → ℂ} (hY_cont : Continuous Y) (hY_inv : (stdSpace E n).Γ.FixesLeft Y)
    (h₁ : G E (1 : n₁ → ℤˣ))
    (hkill : DescentsVanish (hyperbolicSpace E n₁) (stdSpace E n) (1 * upsilonU1 ^ Fintype.card n₁)
      T Y)
    (u : n × n₁ → 𝔸 E) :
    let x (g : G E (1 : n → ℤˣ)) : Matrix n n₁ (𝔸 E) := movedFrame o ((blockEmb hs (h₁, 1))⁻¹ * g)
    let I (g : G E (1 : n → ℤˣ)) : ℂ := blockPeriod o hs Y h₁ ((blockEmb hs (h₁, 1))⁻¹ * g)
    Integrable (fun g : G E (1 : n → ℤˣ) ↦ frameChar T (x g) u * frameWeight (x g) • I g)
        (blockQuotMeasure o hs) ∧
      ∫ g : G E (1 : n → ℤˣ), frameChar T (x g) u * frameWeight (x g) • I g
        ∂blockQuotMeasure o hs = 0 := by
  intro x I
  let F (g : G E (1 : n → ℤˣ)) : ℂ := frameChar T (x g) u * frameWeight (x g) • Y g
  have x_inv (v : G E (1 : n₂ → ℤˣ)) (g : G E (1 : n → ℤˣ)) :
      x (secondBlock o hs v * g) = x g := by
    simp only [x, inv_blockEmb_mul_secondBlock_mul, movedFrame_secondBlock_mul]
  have inner (g : G E (1 : n → ℤˣ)) :
      ∫ h₂, F (secondBlock o hs h₂ * g) ∂(stdSpace E n₂).quotMeasure =
        frameChar T (x g) u * frameWeight (x g) • I g := by
    have I_eq : I g = ∫ h₂, Y (secondBlock o hs h₂ * g) ∂(stdSpace E n₂).quotMeasure := by
      refine integral_congr_ae (.of_forall fun h₂ ↦ ?_)
      simp only [blockEmb_eq_secondBlock_mul o hs h₁ h₂, mul_assoc, mul_inv_cancel_left]
    simp only [F, x_inv, integral_const_mul, integral_smul, I_eq]
  let ν : Measure (G E (1 : n → ℤˣ)) := ((stdSpace E n₂).Γ.map (secondBlock o hs)).quotMeasure
  obtain ⟨F_int, F_zero⟩ : Integrable F ν ∧ ∫ g, F g ∂ν = 0 :=
    hkill.integral_frameChar_eq_zero o hs hY_cont hY_inv h₁ u
  have F_cont : Continuous F :=
    (continuous_subtype_val.comp <| (continuous_apply u).comp <|
      (continuous_frameChar T).comp (by fun_prop)).mul (by fun_prop)
  have F_inv : ((stdSpace E n₂).Γ.map (secondBlock o hs)).FixesLeft F := by
    rintro _ ⟨v, hv, rfl⟩ g
    simp only [F, x_inv, hY_inv _ ((comap_Gamma_secondBlock o hs).ge hv)]
  have stages : Integrable (fun g ↦ ∫ h₂, F (secondBlock o hs h₂ * g) ∂(stdSpace E n₂).quotMeasure)
        (blockQuotMeasure o hs) ∧
      ∫ g, F g ∂ν = ∫ g, ∫ h₂, F (secondBlock o hs h₂ * g) ∂(stdSpace E n₂).quotMeasure
        ∂blockQuotMeasure o hs :=
    integral_quotMeasure_eq_integral_cosetMeasure (stdSpace E n₂).Γ volume volume
      (isClosedEmbedding_secondBlock o hs) F_cont.measurable F_inv F_int
  simp only [inner, F_zero] at stages
  exact ⟨stages.left, stages.right.symm⟩

/-- Let `Y` be a continuous function on `[U(n)]` that is right invariant under the integral points
supported on `T` and its conjugates. At points with finite part in `stdLevel E n`, the group of
integral points, the period `I(a)` depends only on the values `ψ_u(a⁻¹ o₁)` of the characters. -/
lemma blockPeriod_eq_of_frameChar_eq {T : Set (FinPlace E)} {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY_cont : Continuous Y) (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ))
    (hY_level : HasLevel Y (stdLevel E n ⊓ supportedOn n T)) {a b : G E (1 : n → ℤˣ)}
    (ha : a.2 ∈ stdLevel E n) (hb : b.2 ∈ stdLevel E n)
    (hab : frameChar T (movedFrame o a) = frameChar T (movedFrame o b)) :
    blockPeriod o hs Y h₁ a = blockPeriod o hs Y h₁ b := by
  -- The part `k` of `a⁻¹ b` at `T.conjClosure` fixes `Y`, and `a k` has the frame of `b`.
  let k : G E (1 : n → ℤˣ) := closurePart T (a⁻¹ * b)
  have hk_fix (g : G E (1 : n → ℤˣ)) : Y (g * k) = Y g :=
    hY_level k.2 ⟨componentOn_mem_stdLevel (mul_mem (inv_mem ha) hb), componentOn_mem_supportedOn⟩ g
  let e : 𝔸 E := idemAdele T.conjClosure
  have h_away : (1 - e) • movedFrame o a = (1 - e) • movedFrame o b := smul_eq_of_frameChar_eq hab
  have h_moved : (a⁻¹ * b)⁻¹.adeleMatrix * movedFrame o a = movedFrame o b := by
    simp [movedFrame, ← Matrix.mul_assoc, ← adeleMatrix_mul]
  have h_frame : movedFrame o (a * k) = movedFrame o b :=
    calc movedFrame o (a * k) = k⁻¹.adeleMatrix * movedFrame o a := by
          rw [movedFrame, _root_.mul_inv_rev, adeleMatrix_mul, Matrix.mul_assoc, movedFrame]
      _ = e • ((a⁻¹ * b)⁻¹.adeleMatrix * movedFrame o a) + (1 - e) • movedFrame o a := by
          rw [← map_inv, adeleMatrix_closurePart, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.one_mul]
      _ = movedFrame o b := by rw [h_moved, h_away, ← add_smul, add_sub_cancel, one_smul]
  rw [← blockPeriod_eq_of_movedFrame_eq o hs hY_cont hY_inv h₁ h_frame]
  simp only [blockPeriod, ← mul_assoc, hk_fix]

/-- Split the basis of the definite space of rank `n` by `o : n₁ ⊕ n₂ ≃ n`, and let `o₁` be the
frame of the first `n₁` basis vectors. Let `Y` be a continuous function on `U(n)(𝔸)`. It is left
invariant under the rational points. It is right invariant (`HasLevel`) under the integral points
(`stdLevel`) supported on the places of `T` and their conjugates (`supportedOn`). Fix `h₁` in
`U(n₁)(𝔸)` and let `I(h) = ∫ Y(diag(h₁, h₂) h) dh₂` over `[U(n₂)]` (`blockPeriod`). Then there is a
continuous `χ` on the product of circles indexed by the adelic `n × n₁` frames `u` with
`star I(h) = χ(u ↦ ψ_u(h⁻¹ o₁))` (`frameChar T`). This holds whenever the frame `x = h⁻¹ o₁`
(`movedFrame`) has `frameWeight x = |e(α₀ x)|² ≠ 0`, where `e` is the vacuum function and
`α₀ = scaleIdele E`. Here `ψ_u(x) = ψ(δ ∑ u_{ij} x_{ij})`, with `ψ` the standard additive character,
`δ = invDifferentIdele E`, and the components at the places of `T` and their conjugates set to
zero. -/
lemma exists_continuousMap_eq_conj_blockPeriod (o : n₁ ⊕ n₂ ≃ n)
    (hs : (1 : n → ℤˣ) ∘ o = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))
    {T : Set (FinPlace E)} {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY_cont : Continuous Y) (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (h₁ : G E (1 : n₁ → ℤˣ))
    (hY_level : HasLevel Y (stdLevel E n ⊓ supportedOn n T)) :
    ∃ χ : C((n × n₁ → 𝔸 E) → Circle, ℂ), ∀ h : G E (1 : n → ℤˣ),
      frameWeight (movedFrame o h) ≠ 0 →
        χ (frameChar T (movedFrame o h)) = star (blockPeriod o hs Y h₁ h) := by
  -- On the compact set `K` of points with integral finite part the period depends only on the
  -- values of the characters, and every frame of nonzero weight comes from a point of `K`.
  let K : Set (G E (1 : n → ℤˣ)) := Set.univ ×ˢ (stdLevel E n : Set (Gf E n))
  have mem_K (a : G E (1 : n → ℤˣ)) : a ∈ K ↔ a.2 ∈ stdLevel E n :=
    and_iff_right (Set.mem_univ a.1)
  have K_compact : CompactSpace K :=
    isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_stdLevel)
  have I_cont : Continuous (blockPeriod o hs Y h₁) := continuous_blockPeriod o hs hY_cont hY_inv h₁
  let chars : C(K, (n × n₁ → 𝔸 E) → Circle) :=
    ⟨fun a ↦ frameChar T (movedFrame o (a : G E (1 : n → ℤˣ))), by fun_prop⟩
  let conjPeriod : C(K, ℂ) := ⟨fun a ↦ star (blockPeriod o hs Y h₁ a), by fun_prop⟩
  have h_fibre (a b : K) (hab : chars a = chars b) : conjPeriod a = conjPeriod b := by
    have h_period : blockPeriod o hs Y h₁ a = blockPeriod o hs Y h₁ b :=
      blockPeriod_eq_of_frameChar_eq o hs hY_cont hY_inv h₁ hY_level
        ((mem_K a).1 a.property) ((mem_K b).1 b.property) hab
    exact congrArg star h_period
  obtain ⟨χ, hχ⟩ : ∃ χ : C((n × n₁ → 𝔸 E) → Circle, ℂ), ∀ a : K, χ (chars a) = conjPeriod a :=
    exists_continuousMap_comp_eq chars conjPeriod h_fibre
  refine ⟨χ, fun h h_weight ↦ ?_⟩
  obtain ⟨γ, hγ, h_frame⟩ :
      ∃ γ : G E (1 : n → ℤˣ), γ.2 ∈ stdLevel E n ∧ movedFrame o γ = movedFrame o h :=
    exists_movedFrame_eq o h_weight
  calc χ (frameChar T (movedFrame o h)) = χ (frameChar T (movedFrame o γ)) := by rw [h_frame]
    _ = star (blockPeriod o hs Y h₁ γ) := hχ ⟨γ, (mem_K γ).2 hγ⟩
    _ = star (blockPeriod o hs Y h₁ h) := by
        rw [blockPeriod_eq_of_movedFrame_eq o hs hY_cont hY_inv h₁ h_frame]

omit [DecidableEq n] [DecidableEq n₁] in
/-- Stone–Weierstrass: let `x` be a continuous family of frames. Let `ψ_u = frameChar T · u` be
`x ↦ ψ(δ ∑ u_{ij} x_{ij})`, where `ψ` is the standard additive character, `δ` is an idele generating
the inverse different, and the components at the places of `T` and their conjugates are set to zero.
If `ψ_u(x(g)) w(g)` is integrable with integral zero for all `u`, then the same holds with `ψ_u`
replaced by any continuous function `χ` of the values `u ↦ ψ_u(x(g))`. -/
lemma integral_continuousMap_frameChar_eq_zero {T : Set (FinPlace E)} {Z : Type}
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] {ν : Measure Z}
    {x : Z → Matrix n n₁ (𝔸 E)} (hx : Continuous x) {w : Z → ℂ}
    (hw_int : ∀ u : n × n₁ → 𝔸 E, Integrable (fun g : Z ↦ frameChar T (x g) u * w g) ν)
    (hw_zero : ∀ u : n × n₁ → 𝔸 E, ∫ g : Z, frameChar T (x g) u * w g ∂ν = 0)
    (χ : C((n × n₁ → 𝔸 E) → Circle, ℂ)) :
    Integrable (fun g : Z ↦ χ (frameChar T (x g)) * w g) ν ∧
      ∫ g : Z, χ (frameChar T (x g)) * w g ∂ν = 0 := by
  have w_int : Integrable w ν := by simpa [frameChar] using hw_int 0
  have integrable (χ : C((n × n₁ → 𝔸 E) → Circle, ℂ)) :
      Integrable (fun g ↦ χ (frameChar T (x g)) * w g) ν :=
    w_int.bdd_mul (by fun_prop) (.of_forall fun g ↦ χ.norm_coe_le_norm _)
  -- The integral is a continuous functional `Λ` of `χ`.
  let Λ : C((n × n₁ → 𝔸 E) → Circle, ℂ) →L[ℂ] ℂ :=
    strongIntegral ν fun g ↦ (evalCLM (M := ℂ) ℂ (frameChar T (x g))).smulRight (w g)
  have Λ_apply (χ : C((n × n₁ → 𝔸 E) → Circle, ℂ)) :
      Λ χ = ∫ g, χ (frameChar T (x g)) * w g ∂ν := strongIntegral_apply _ _ integrable χ
  -- The functions that agree with some `ψ_u` on frames form a monoid that is closed under
  -- conjugation and separates points, and `Λ` vanishes on it.
  let chars : Submonoid C((n × n₁ → 𝔸 E) → Circle, ℂ) :=
    { carrier := {χ | ∃ u : n × n₁ → 𝔸 E, ∀ y : Matrix n n₁ (𝔸 E),
        χ (frameChar T y) = frameChar T y u}
      mul_mem' := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦
        ⟨u + v, by simp [hu, hv, frameChar, mul_add, map_add_eq_mul]⟩
      one_mem' := ⟨0, by simp [frameChar]⟩ }
  have dense : Dense (Submodule.span ℂ (chars : Set C((n × n₁ → 𝔸 E) → Circle, ℂ)) :
      Set C((n × n₁ → 𝔸 E) → Circle, ℂ)) := by
    refine stone_weierstrass_span chars ?_ ?_
    · rintro χ ⟨u, hu⟩
      exact ⟨-u, by simp [frameChar, hu, map_neg_eq_inv, ← Circle.coe_inv_eq_conj]⟩
    · intro z z' hz
      funext u
      exact Circle.ext (hz ⟨fun c ↦ c u, by fun_prop⟩ ⟨u, fun _ ↦ rfl⟩)
  have Λ_zero : Λ = 0 := Λ.ext_on dense fun χ ⟨u, hu⟩ ↦ by simpa [Λ_apply, hu] using hw_zero u
  exact ⟨integrable χ, by simp [← Λ_apply, Λ_zero]⟩

/-- From descents to periods. Let `Y` be a continuous function on `[U(n)]` that is right invariant
(`HasLevel`) under the elements of `stdLevel E n` with component 1 at every place outside `T` and
its conjugate places, and split the basis as `n₁ ⊕ n₂`. Suppose the integrals over `[U(n)]` of `Y`
against the theta kernels of the hyperbolic space of rank `2 n₁`, twisted by `upsilonU1 ^ card n₁`
of the determinant, vanish for all data on `Hom` that are vacua at the places of `T` and their
conjugates. Then `∫ Y(diag(h₁, h₂)) dh₂ = 0` over `[U(n₂)]`, for all `h₁`. -/
lemma integral_blockEmb_eq_zero_of_descentsVanish {T : Set (FinPlace E)} {Y : G E (1 : n → ℤˣ) → ℂ}
    (hY_cont : Continuous Y)
    (hY_inv : (stdSpace E n).Γ.FixesLeft Y) (hY_level : HasLevel Y (stdLevel E n ⊓ supportedOn n T))
    (o : n₁ ⊕ n₂ ≃ n) (hs : (1 : n → ℤˣ) ∘ o = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))
    (hkill : DescentsVanish (hyperbolicSpace E n₁) (stdSpace E n) (1 * upsilonU1 ^ Fintype.card n₁)
      T Y)
    (h₁ : G E (1 : n₁ → ℤˣ)) :
    ∫ h₂ : G E (1 : n₂ → ℤˣ), Y (blockEmb hs (h₁, h₂)) ∂(stdSpace E n₂).quotMeasure = 0 := by
  -- A Fourier coefficient of the descents, integrated first over `[U(n₂)]`, makes `vac[α₀ x] · I`
  -- orthogonal to every character `ψ_u` of the frame `x`, hence to every continuous function of
  -- these characters. Where `vac[α₀ x] ≠ 0` the conjugate of `I` is such a function, so
  -- `vac[α₀ x] · |I|²` has integral zero. Below `I` is shifted by `g₀⁻¹`, and `I g₀` is the period.
  let g₀ : G E (1 : n → ℤˣ) := blockEmb hs (h₁, 1)
  let x (g : G E (1 : n → ℤˣ)) : Matrix n n₁ (𝔸 E) := movedFrame o (g₀⁻¹ * g)
  let I (g : G E (1 : n → ℤˣ)) : ℂ := blockPeriod o hs Y h₁ (g₀⁻¹ * g)
  have I_cont : Continuous I :=
    (continuous_blockPeriod o hs hY_cont hY_inv h₁).comp (continuous_const_mul g₀⁻¹)
  obtain ⟨χ, hχ⟩ : ∃ χ : C((n × n₁ → 𝔸 E) → Circle, ℂ), ∀ h : G E (1 : n → ℤˣ),
      frameWeight (movedFrame o h) ≠ 0 →
        χ (frameChar T (movedFrame o h)) = star (blockPeriod o hs Y h₁ h) :=
    exists_continuousMap_eq_conj_blockPeriod o hs hY_cont hY_inv h₁ hY_level
  have h_orth (u : n × n₁ → 𝔸 E) :
      Integrable (fun g ↦ frameChar T (x g) u * frameWeight (x g) • I g) (blockQuotMeasure o hs) ∧
        ∫ g, frameChar T (x g) u * frameWeight (x g) • I g ∂blockQuotMeasure o hs = 0 :=
    hkill.integral_frameChar_mul_blockPeriod_eq_zero o hs hY_cont hY_inv h₁ u
  let F (g : G E (1 : n → ℤˣ)) : ℂ := χ (frameChar T (x g)) * frameWeight (x g) • I g
  obtain ⟨F_int, F_zero⟩ :
      Integrable F (blockQuotMeasure o hs) ∧ ∫ g, F g ∂blockQuotMeasure o hs = 0 :=
    integral_continuousMap_frameChar_eq_zero (by fun_prop) (fun u ↦ (h_orth u).left)
      (fun u ↦ (h_orth u).right) χ
  let ρ (g : G E (1 : n → ℤˣ)) : ℝ := frameWeight (x g) * ‖I g‖ ^ 2
  have F_eq : F = fun g ↦ (ρ g : ℂ) := by
    funext g
    obtain hg | hg := eq_or_ne (frameWeight (x g)) 0
    · simp [F, ρ, hg]
    · have hχg : χ (frameChar T (x g)) = star (I g) := hχ (g₀⁻¹ * g) hg
      calc F g = frameWeight (x g) • (star (I g) * I g) := by simp only [F, hχg, mul_smul_comm]
        _ = ρ g := by simp [ρ, Complex.conj_mul']
  have ρ_inv (v : G E (1 : n₂ → ℤˣ)) (g : G E (1 : n → ℤˣ)) :
      ρ (secondBlock o hs v * g) = ρ g := by
    have x_inv : x (secondBlock o hs v * g) = x g := by
      simp only [x, g₀, inv_blockEmb_mul_secondBlock_mul, movedFrame_secondBlock_mul]
    simp only [ρ, x_inv, I, blockPeriod_eq_of_movedFrame_eq o hs hY_cont hY_inv h₁ x_inv]
  have ρ_int : Integrable ρ (blockQuotMeasure o hs) := by simpa [F_eq] using F_int.re
  have ρ_integral : ∫ g, ρ g ∂blockQuotMeasure o hs = 0 := by
    simpa [F_eq, integral_complex_ofReal] using F_zero
  have ρ_zero : ρ = 0 := eq_zero_of_integral_cosetMeasure_eq_zero volume volume
    (isClosedEmbedding_secondBlock o hs) (by fun_prop)
    (fun g ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) ρ_inv ρ_int ρ_integral
  -- At `g₀` the frame is `o₁`, which is integral.
  have weight_ne : frameWeight (x g₀) ≠ 0 := by
    simp only [x, inv_mul_cancel]
    exact frameWeight_ne_zero_iff.2
      (by simp [movedFrame, firstFrame, inclMatrix, Matrix.one_apply, apply_ite])
  have I_zero : I g₀ = 0 := by simpa [ρ, weight_ne] using congrFun ρ_zero g₀
  simpa [I, blockPeriod] using I_zero

end New.SiegelWeil

end GrhPort0

-- New.OneLift.FalseLifts.BottomOfTower
section GrhPort1

/-!
# The bottom of the tower: from the block datum to all data

Let `O` be a descent pair with spaces `W` and `V`, and let `y` be a form on `V` whose descents to
`W` by the data `v_P ⊗ Ψ_bl ⊗ vac` vanish, where `v_P` is the Fock vector of a polynomial `P` and
`Ψ_bl` is the block datum. Suppose that the characters `χ_w` at the places of `Q` are not trivial
and that the hyperplane sums at the chosen places annihilate `y`. This file proves that the descents
vanish for all data that are the vacuum at the finite places other than the chosen places, the
places of `Q` and their conjugates (`DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate`). By
the descents of `y` we mean those of the matrix coefficient of `y` for a fixed linear form `u`.

It suffices to treat the indicator of a small class around each point `x`. If `x` has an integral
block ratio (`HasIntegralBlockRatio`) at every place of `O`, the mean of the translates of this
indicator under the level group is a multiple of a translate of `Ψ_bl` under `U(W)`. Otherwise an
annihilating row at a place where `x` has no integral block ratio gives integral elements `h_v`
(`rowShear`) that fix the components of `x` at the places of `O` and whose sum annihilates `y`.
Classes are taken modulo `i!` (`factorialIdele`) for large `i`, and the mean is taken over the
finitely many translates under the whole level group.

The pair `O` carries two families of split finite places, the chosen places and the places of `Q`,
indexed by `O.ChosenIndex` and `O.TwistIndex`. The family `O.placeAt` lists all these places, and
`O.places` is their set. The pair also carries the space `W = O.W` of rank `r`, an embedding
`O.incl : r ↪ n` and the residue characters `χ_w = O.tamePart w`. The space `V` is `stdSpace E n`,
and `O.FormV` are the forms on `V` of the level of `O`. The level group `O.levelGroup` consists of
the elements of the maximal level whose reductions fix `(1, 0)ᵀ` at the chosen places and are block
lower triangular at the places of `Q`. For an `n × r` matrix `x` we write `x'` for the square block
of the rows `O.incl` and `x''` for the block of the other rows.

The field `E` is CM and carries Weil data (`WeilData E`): a purely imaginary element, a finite idele
and a splitting character, from which the Weil representation is defined.

Notions from other files:
* `New.Space.lift` for the swapped kernel goes from `U(V)` to `U(W)`; the descent of `y` is the
  conjugate of this lift of the conjugate of `y`.
* `New.Space.schrodingerOp`: for a set `S` of split places, `schrodingerOp V S Ψ f` is the vector of
  the Weil representation with the function `Ψ` of finite adelic vectors above `S` and `f`
  elsewhere; `New.Space.integrated` sets the component at infinity, and `New.Space.vacElem` is the
  vacuum.
* `New.cosetIndicator`: `cosetIndicator S t z` is the indicator function of the `x` such that
  `t⁻¹ (x - z)` is integral at every place of `S`.
* `New.DescentPair.blockDatum` is the vector `Ψ_bl ⊗ vac`. The function `Ψ_bl` of a finite adelic
  `n × r` matrix `x` is `∏_{w ∈ Q} χ_w(det x' mod w)` if `x` is integral at all places of `O` and
  `≡ (1, 0)ᵀ` (`New.inclMatrix`) at the chosen places, and `0` otherwise.
* `New.DescentPair.formAction` is the action `s̄ y` on forms of the product of the groups `GL r`
  over the residue fields of the chosen places.
-/

noncomputable section

namespace New

open Matrix NumberField Finset IsLocalRing Valued Space stdLevel Gf SiegelWeil Fock Rows Filter

section Blocks

variable {R R' r n : Type} [CommRing R] [CommRing R'] [Fintype r] [DecidableEq n] (ι : r ↪ n)

omit [Fintype r] in
/-- The rows `ι` of the matrix `inclMatrix R ι = (1, 0)ᵀ` form the identity matrix. -/
lemma submatrix_inclMatrix [DecidableEq r] [Fintype n] : (inclMatrix R ι).submatrix ι id = 1 := by
  rw [← inclMatrix_transpose_mul, inclMatrix_transpose_mul_self]

omit [Fintype r] in
lemma inclMatrix_apply_of_notMem_range {a : n} (ha : a ∉ Set.range ι) (b : r) :
    inclMatrix R ι a b = 0 :=
  one_apply_ne fun h : a = ι b ↦ ha ⟨b, h.symm⟩

/-- The vector `inclMatrix R ι *ᵥ μ = (μ, 0)` has the entry `μ b` at the index `ι b`. -/
lemma inclMatrix_mulVec_apply_embedding [DecidableEq r] (μ : r → R) (b : r) :
    (inclMatrix R ι *ᵥ μ) (ι b) = μ b := by
  simp [inclMatrix, mulVec, dotProduct, Matrix.one_apply]

lemma inclMatrix_mulVec_apply_of_notMem_range (μ : r → R) {a : n} (ha : a ∉ Set.range ι) :
    (inclMatrix R ι *ᵥ μ) a = 0 := by
  simp [mulVec, dotProduct, inclMatrix_apply_of_notMem_range ι ha]

/-- The row `inclMatrix R ι *ᵥ μ`, which is `μ` at the indices `ι` and `0` elsewhere, times `x`
equals `μ` times the rows `ι` of `x`, that is, `μ ᵥ* x.submatrix ι id`. -/
lemma inclMatrix_mulVec_vecMul [Fintype n] (μ : r → R) (x : Matrix n r R) :
    (inclMatrix R ι *ᵥ μ) ᵥ* x = μ ᵥ* x.submatrix ι id := by
  rw [← vecMul_transpose, vecMul_vecMul, inclMatrix_transpose_mul]

/-- The square matrix `(u' 0; u'' 1)`: its columns `ι` are the columns of `u`, and its other columns
are those of the identity matrix. -/
def completeColumns (u : Matrix n r R) : Matrix n n R :=
  1 + (u - inclMatrix R ι) * (inclMatrix R ι)ᵀ

/-- The columns `ι` of `(u' 0; u'' 1)` are the columns of `u`. -/
lemma completeColumns_mul_inclMatrix [DecidableEq r] [Fintype n] (u : Matrix n r R) :
    completeColumns ι u * inclMatrix R ι = u := by
  simp [completeColumns, Matrix.add_mul, Matrix.mul_assoc]

/-- The determinant of `completeColumns ι u = (u' 0; u'' 1)` is that of `u' = u.submatrix ι id`, the
block of the rows `ι` of `u`. -/
lemma det_completeColumns [DecidableEq r] [Fintype n] (u : Matrix n r R) :
    (completeColumns ι u).det = (u.submatrix ι id).det := by
  rw [completeColumns, det_one_add_mul_comm, Matrix.mul_sub, inclMatrix_transpose_mul_self,
    add_sub_cancel, inclMatrix_transpose_mul]

/-- The upper right block of `completeColumns ι u = (u' 0; u'' 1)` is zero: its entry at row `ι a`
and column `b` outside the range of `ι` is `0`. -/
lemma completeColumns_apply_of_notMem [DecidableEq r]
    (u : Matrix n r R) (a : r) {b : n} (hb : b ∉ Set.range ι) :
    completeColumns ι u (ι a) b = 0 := by
  have h_ne (c : r) : ι c ≠ b := fun h ↦ hb ⟨c, h⟩
  simp [completeColumns, inclMatrix, Matrix.mul_apply, Matrix.one_apply, h_ne]

lemma map_completeColumns (f : R →+* R') (u : Matrix n r R) :
    (completeColumns ι u).map f = completeColumns ι (u.map f) := by
  ext a b
  simp [completeColumns, inclMatrix, Matrix.mul_apply, Matrix.one_apply, apply_ite f]

variable [Fintype n]

omit [Fintype r] in
lemma vecMul_inclMatrix (l : n → R) : l ᵥ* inclMatrix R ι = l ∘ ι := by
  ext b
  simp [inclMatrix, vecMul, dotProduct, Matrix.one_apply]

/-- The matrix `h_v = (1 + v λ, v λ'; 0, 1)` of a column `v` and a row `l = (λ, λ')`, where `λ` has
the entries of `l` indexed by `ι` and `λ'` has the other entries. -/
def rowShear (v : r → R) (l : n → R) : Matrix n n R := 1 + vecMulVec (inclMatrix R ι *ᵥ v) l

lemma rowShear_mul_eq_self_of_vecMul_eq_zero {v : r → R} {l : n → R} {x : Matrix n r R}
    (hlx : l ᵥ* x = 0) :
    rowShear ι v l * x = x := by
  ext a b
  simp [rowShear, Matrix.add_mul, vecMulVec_mul, hlx, vecMulVec_apply]

/-- The matrix `rowShear ι v l` is block upper triangular with first block `1 + v λ`, where
`λ = l ∘ ι`. -/
lemma rowShear_mul_inclMatrix [DecidableEq r] (v : r → R) (l : n → R) :
    rowShear ι v l * inclMatrix R ι = inclMatrix R ι * (1 + vecMulVec v (l ∘ ι)) := by
  simp [rowShear, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul, mul_vecMulVec, vecMul_inclMatrix]

/-- The matrix `rowShear ι v l` is `1 + (v, 0)ᵀ l`, the identity plus the product of the column `v`,
extended by zero along `ι`, with the row `l`. If `l` vanishes outside the range of `ι`, it is block
lower triangular with first block `1 + v λ`, where `λ = l ∘ ι` and `inclMatrix R ι = (1, 0)ᵀ`. -/
lemma transpose_rowShear_mul_inclMatrix [DecidableEq r] (v : r → R) {l : n → R}
    (hl : ∀ a : n, a ∉ Set.range ι → l a = 0) :
    (rowShear ι v l)ᵀ * inclMatrix R ι = inclMatrix R ι * (1 + vecMulVec v (l ∘ ι))ᵀ := by
  have h_col : (inclMatrix R ι *ᵥ v) ᵥ* inclMatrix R ι = v := by
    rw [inclMatrix_mulVec_vecMul, submatrix_inclMatrix, vecMul_one]
  have h_row : inclMatrix R ι *ᵥ (l ∘ ι) = l := by
    ext a
    obtain ⟨b, rfl⟩ | ha : a ∈ Set.range ι ∨ a ∉ Set.range ι := Classical.em _
    · simp [inclMatrix_mulVec_apply_embedding]
    · rw [inclMatrix_mulVec_apply_of_notMem_range ι _ ha, hl a ha]
  calc
    _ = inclMatrix R ι + vecMulVec l v := by simp [rowShear, Matrix.add_mul, vecMulVec_mul, h_col]
    _ = _ := by simp [Matrix.mul_add, mul_vecMulVec, h_row]

/-- The determinant of `rowShear ι v l` is that of its first block `1 + v λ`, where `λ = l ∘ ι`. -/
lemma det_rowShear [DecidableEq r] (v : r → R) (l : n → R) :
    (rowShear ι v l).det = (1 + vecMulVec v (l ∘ ι)).det := by
  simp [rowShear, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_mulVec,
    vecMul_inclMatrix]

omit [Fintype n] in
lemma map_rowShear (f : R →+* R') (v : r → R) (l : n → R) :
    (rowShear ι v l).map f = rowShear ι (f ∘ v) (f ∘ l) := by
  ext a b
  simp [rowShear, inclMatrix, mulVec, dotProduct, vecMulVec_apply, Matrix.one_apply, apply_ite f]

/-- If `tᵀ e = e sᵀ` for `e = inclMatrix R ι = (1, 0)ᵀ`, the first block of `t` is `s`. -/
lemma submatrix_eq_of_transpose_mul_inclMatrix [DecidableEq r]
    {ι : r ↪ n} {t : Matrix n n R} {s : Matrix r r R}
    (hts : tᵀ * inclMatrix R ι = inclMatrix R ι * sᵀ) : t.submatrix ι ι = s := by
  have h_block : (tᵀ * inclMatrix R ι).submatrix ι id = sᵀ := by
    simp [hts, ← inclMatrix_transpose_mul, ← Matrix.mul_assoc]
  exact transpose_injective (by simpa [mul_inclMatrix] using h_block)

/-- If `tᵀ e = e sᵀ` for `e = inclMatrix R ι = (1, 0)ᵀ`, the upper right block of `t` is zero. -/
lemma apply_eq_zero_of_transpose_mul_inclMatrix {ι : r ↪ n} {t : Matrix n n R} {s : Matrix r r R}
    (hts : tᵀ * inclMatrix R ι = inclMatrix R ι * sᵀ) (a : r) {b : n} (hb : b ∉ Set.range ι) :
    t (ι a) b = 0 :=
  calc t (ι a) b = (inclMatrix R ι * sᵀ) b a := by simp [← hts, mul_inclMatrix]
    _ = 0 := by simp [Matrix.mul_apply, inclMatrix_apply_of_notMem_range ι hb]

end Blocks

section Hyperplane

variable {k r : Type} [Field k] [Fintype r] [DecidableEq r]

/-- The group of the invertible matrices `1 + v λ`, for a given row `λ = l` and all columns `v`. -/
def hyperplaneGroup (l : r → k) : Subgroup (GL r k) where
  carrier := {s : GL r k | ∃ v : r → k, s.val = 1 + vecMulVec v l}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro s t ⟨v, hv⟩ ⟨v', hv'⟩
    refine ⟨v + s.val *ᵥ v', ?_⟩
    rw [Units.val_mul, hv', mul_add, mul_one, mul_vecMulVec, add_vecMulVec, ← add_assoc, ← hv]
  inv_mem' := by
    rintro s ⟨v, hv⟩
    refine ⟨-(s⁻¹.val *ᵥ v), ?_⟩
    rw [neg_vecMulVec, ← mul_vecMulVec, eq_add_neg_iff_add_eq, ← s.inv_mul, hv, mul_add, mul_one]

lemma mem_hyperplaneGroup {l : r → k} {s : GL r k} :
    s ∈ hyperplaneGroup l ↔ ∃ v : r → k, (s : Matrix r r k) = 1 + vecMulVec v l := .rfl

/-- Over a finite field the group of the invertible `1 + v λ` is finite. -/
instance [Finite k] (l : r → k) : Fintype (hyperplaneGroup l) := .ofFinite _

/-- If the row `λ = l` is not zero and `χ ≠ 1`, the sum of `χ(det s)⁻¹` over the invertible matrices
`s = 1 + v λ` is zero. -/
lemma sum_inv_det_hyperplaneGroup_eq_zero [Finite k] {χ : MulChar k ℂ} (hχ : χ ≠ 1) {l : r → k}
    (hl : l ≠ 0) : ∑ s : hyperplaneGroup l, χ⁻¹ ((s : GL r k) : Matrix r r k).det = 0 := by
  -- The determinant `1 + λ v` is a homomorphism onto `kˣ`, so `χ⁻¹ ∘ det` is not trivial.
  let f : hyperplaneGroup l →* ℂ := χ⁻¹.toMonoidHom.comp
    (detMonoidHom.comp ((Units.coeHom (Matrix r r k)).comp (hyperplaneGroup l).subtype))
  have f_apply (s : hyperplaneGroup l) : f s = χ⁻¹ ((s : GL r k) : Matrix r r k).det := rfl
  refine sum_hom_units_eq_zero f fun hf : f = 1 ↦ ?_
  obtain ⟨τ, hτ⟩ : ∃ τ : kˣ, χ⁻¹ τ ≠ 1 := MulChar.ne_one_iff.1 (inv_ne_one.2 hχ)
  obtain ⟨b, hb⟩ : ∃ b : r, l b ≠ 0 := Function.ne_iff.1 hl
  let v : r → k := Pi.single b ((τ.val - 1) / l b)
  have h_det : (1 + vecMulVec v l).det = τ := by
    simp [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, v, mul_div_cancel₀ _ hb]
  let s : hyperplaneGroup l := ⟨.mk'' (1 + vecMulVec v l) (by simp [h_det]), v, rfl⟩
  have hs : f s = χ⁻¹ τ := by rw [f_apply, GeneralLinearGroup.val_mk'', h_det]
  exact hτ (by simp [← hs, hf])

open scoped Classical in
/-- The hyperplane sum `hyperplaneSum χ l` has the coefficient `χ(det s)⁻¹` at the invertible
matrices `s = 1 + v λ` for the row `λ = l`, and `0` elsewhere. -/
lemma coeff_hyperplaneSum_eq_ite [Finite k] (χ : MulChar k ℂ) (l : r → k) (s : GL r k) :
    (hyperplaneSum χ l).coeff s =
      if s ∈ hyperplaneGroup l then χ⁻¹ (s : Matrix r r k).det else 0 := by
  simp [hyperplaneSum, mem_hyperplaneGroup]

/-- The hyperplane sum `∑ χ(det s)⁻¹ s` over the invertible `s = 1 + v λ` is `1` for the zero row
`λ = 0`. -/
lemma hyperplaneSum_zero [Finite k] (χ : MulChar k ℂ) : hyperplaneSum χ (0 : r → k) = 1 := by
  ext s
  obtain rfl | hs := eq_or_ne s 1
  · simp [hyperplaneSum]
  · simp [hyperplaneSum, hs, MonoidAlgebra.one_def]

/-- In a representation `σ`, the hyperplane sum of a row `λ = l` acts as `∑ χ(det s)⁻¹ σ(s)` over
the invertible matrices `s = 1 + v λ`. -/
lemma asAlgebraHom_hyperplaneSum [Finite k] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL r k) V) (χ : MulChar k ℂ) (l : r → k) (y : V) :
    σ.asAlgebraHom (hyperplaneSum χ l) y =
      ∑ s : hyperplaneGroup l, χ⁻¹ ((s : GL r k) : Matrix r r k).det • σ (s : GL r k) y := by
  classical
  have : Fintype (GL r k) := .ofFinite _
  calc _ = ∑ s : GL r k, (hyperplaneSum χ l).coeff s • σ s y := by simp [asAlgebraHom_eq_sum]
    _ = ∑ s : GL r k with s ∈ hyperplaneGroup l, χ⁻¹ (s : Matrix r r k).det • σ s y := by
      simp [coeff_hyperplaneSum_eq_ite, sum_filter]
    _ = _ := sum_subtype _ (fun s ↦ mem_filter_univ s) _

end Hyperplane

section Covered

variable {E r n : Type} [Field E] [NumberField E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] {w : FinPlace E} {ι : r ↪ n} {chosen : Prop} {x : Matrix n r (LocField w)}

/-- Let `x'` be the square block of the rows `ι` of `x`, and `x''` the block of the other rows. The
matrix `x` has an integral block ratio if `x'` is invertible and `x'' x'⁻¹` is integral, and also
`≡ 0` modulo `w` if the proposition `chosen` holds. In the applications `chosen` says that `w` is a
chosen place. Here `v` is the valuation at `w`. -/
structure HasIntegralBlockRatio (ι : r ↪ n) (chosen : Prop) (x : Matrix n r (LocField w)) :
  Prop where
  /-- The block `x'` is invertible. -/
  isUnit_det : IsUnit (x.submatrix ι id).det
  /-- The matrix `x'' x'⁻¹` is integral. -/
  valuation_le_one : ∀ a : n, a ∉ Set.range ι → ∀ b : r, v ((x * (x.submatrix ι id)⁻¹) a b) ≤ 1
  /-- At a chosen place `x'' x'⁻¹` is `≡ 0` modulo `w`. -/
  valuation_lt_one : chosen → ∀ a : n, a ∉ Set.range ι → ∀ b : r,
    v ((x * (x.submatrix ι id)⁻¹) a b) < 1

/-- An integral row `l = (λ, λ')` with `λ x' + λ' x'' = 0`, with `λ ≢ 0` modulo `w`, and with
`λ' ≡ 0` modulo `w` unless `chosen` holds. Here `λ` and `x'` are the entries of `l` and the rows of
`x` indexed by `ι`, and `λ'` and `x''` are the others. -/
structure IsAnnihilatingRow (ι : r ↪ n) (chosen : Prop) (x : Matrix n r (LocField w))
    (l : n → LocInt w) : Prop where
  /-- The row annihilates `x`. -/
  vecMul_eq_zero : (fun a : n ↦ (l a).val) ᵥ* x = 0
  /-- The part `λ` of the row is not zero modulo `w`. -/
  residue_ne_zero : (fun b : r ↦ residue (LocInt w) (l (ι b))) ≠ 0
  /-- At a place that is not chosen the part `λ'` of the row is zero modulo `w`. -/
  residue_eq_zero : ¬chosen → ∀ a : n, a ∉ Set.range ι → residue (LocInt w) (l a) = 0

omit [Fintype r] [DecidableEq r] [DecidableEq n] in
/-- Let a row `μ` annihilate `x` and have a nonzero entry of largest modulus at an index `ι b`,
strictly larger than the entries outside `ι` unless `chosen` holds; the modulus is the valuation
`v` at `w`. Dividing `μ` by this entry gives an annihilating row: an integral row `l` with
`l x = 0`, nonzero modulo `w` on `ι`, and zero modulo `w` outside `ι` unless `chosen` holds. -/
lemma exists_isAnnihilatingRow_of_max {μ : n → LocField w} (hμ : μ ᵥ* x = 0) {b : r}
    (h_ne : μ (ι b) ≠ 0) (h_max : ∀ a : n, v (μ a) ≤ v (μ (ι b)))
    (h_lt : ¬chosen → ∀ a : n, a ∉ Set.range ι → v (μ a) < v (μ (ι b))) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by
  have h_pos : 0 < v (μ (ι b)) := (Valuation.pos_iff _).2 h_ne
  let l (a : n) : LocInt w := ⟨μ a / μ (ι b), by simp [mem_LocInt, div_le_one₀ h_pos, h_max]⟩
  refine ⟨l, ?_, fun h_zero ↦ ?_, fun h_not a ha ↦ ?_⟩
  · have h_row : (fun a : n ↦ (l a).val) = (μ (ι b))⁻¹ • μ := funext fun a ↦ div_eq_inv_mul _ _
    rw [h_row, smul_vecMul, hμ, smul_zero]
  · have h_one : l (ι b) = 1 := Subtype.ext (div_self h_ne)
    simpa [h_one] using congrFun h_zero b
  · have h_small : v (l a).val < 1 := by simpa [l, div_lt_one₀ h_pos] using h_lt h_not a ha
    rw [← residueOrZero_coe, residueOrZero_eq_zero.2 h_small.ne]

/-- If the block `x'` of the rows `ι` of `x` is singular, then `x` has an annihilating row: an
integral row `l` with `l x = 0`, nonzero modulo `w` on `ι`, and zero modulo `w` outside `ι` unless
`chosen` holds. -/
lemma exists_isAnnihilatingRow_of_det_eq_zero (h_det : (x.submatrix ι id).det = 0) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by
  -- Take the row `(λ, 0)` with `λ ≠ 0` and `λ x' = 0`, and an entry of `λ` of largest modulus.
  obtain ⟨lam, h_ne, h_ann⟩ : ∃ lam : r → LocField w, lam ≠ 0 ∧ lam ᵥ* x.submatrix ι id = 0 :=
    exists_vecMul_eq_zero_iff.2 h_det
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : r, lam b₀ ≠ 0 := Function.ne_iff.1 h_ne
  have : Nonempty r := ⟨b₀⟩
  obtain ⟨b, h_max⟩ : ∃ b : r, ∀ c : r, v (lam c) ≤ v (lam b) := Finite.exists_max _
  have h_pos : 0 < v (lam b) := ((Valuation.pos_iff _).2 hb₀).trans_le (h_max b₀)
  let μ : n → LocField w := inclMatrix (LocField w) ι *ᵥ lam
  have μ_apply (c : r) : μ (ι c) = lam c := inclMatrix_mulVec_apply_embedding ι lam c
  have μ_lt (a : n) (ha : a ∉ Set.range ι) : v (μ a) < v (μ (ι b)) := by
    simpa [μ_apply, μ, inclMatrix_mulVec_apply_of_notMem_range ι lam ha] using h_pos
  refine exists_isAnnihilatingRow_of_max (by rw [inclMatrix_mulVec_vecMul, h_ann]) ?_
    (fun a ↦ ?_) fun _ ↦ μ_lt
  · simpa only [μ_apply] using (Valuation.pos_iff _).1 h_pos
  · obtain ⟨c, rfl⟩ | ha : a ∈ Set.range ι ∨ a ∉ Set.range ι := Classical.em _
    · simpa only [μ_apply] using h_max c
    · exact (μ_lt a ha).le

/-- Let the block `x'` of the rows `ι` of `x` be invertible, and let `x x'⁻¹` have, in a row `a`
outside `ι`, an entry of valuation `v ≥ 1` at `w`, and `v > 1` unless `chosen` holds. Then `x` has
an annihilating row: an integral row `l` with `l x = 0`, nonzero modulo `w` on `ι`, and zero modulo
`w` outside `ι` unless `chosen` holds. -/
lemma exists_isAnnihilatingRow_of_one_le (h_unit : IsUnit (x.submatrix ι id).det) {a : n}
    (ha : a ∉ Set.range ι) {b₀ : r} (h_ge : 1 ≤ v ((x * (x.submatrix ι id)⁻¹) a b₀))
    (h_gt : ¬chosen → 1 < v ((x * (x.submatrix ι id)⁻¹) a b₀)) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by
  -- The row `a` of the matrix `(x'' x'⁻¹, -1)` annihilates `x`, and it has an entry of largest
  -- modulus in the first block.
  let y : Matrix n r (LocField w) := x * (x.submatrix ι id)⁻¹
  have : Nonempty r := ⟨b₀⟩
  obtain ⟨b, h_max⟩ : ∃ b : r, ∀ c : r, v (y a c) ≤ v (y a b) := Finite.exists_max _
  replace h_ge : 1 ≤ v (y a b) := h_ge.trans (h_max b₀)
  replace h_gt (h_not : ¬chosen) : 1 < v (y a b) := (h_gt h_not).trans_le (h_max b₀)
  let μ : n → LocField w := inclMatrix (LocField w) ι *ᵥ y a - Pi.single a 1
  have hμ : μ ᵥ* x = 0 := by
    have h_mul : y * x.submatrix ι id = x := nonsing_inv_mul_cancel_right _ x h_unit
    rw [sub_vecMul, inclMatrix_mulVec_vecMul, single_one_vecMul, sub_eq_zero]
    exact congrFun h_mul a
  have μ_apply (c : r) : μ (ι c) = y a c := by
    have h_ne : ι c ≠ a := fun h ↦ ha ⟨c, h⟩
    simp [μ, inclMatrix_mulVec_apply_embedding, h_ne]
  have μ_le (c : n) (hc : c ∉ Set.range ι) : v (μ c) ≤ 1 := by
    obtain rfl | h := eq_or_ne c a <;> simp [μ, inclMatrix_mulVec_apply_of_notMem_range ι _ hc, *]
  refine exists_isAnnihilatingRow_of_max (b := b) hμ ?_ (fun c ↦ ?_) fun h_not c hc ↦ ?_
  · simpa only [μ_apply] using (Valuation.pos_iff _).1 (zero_lt_one.trans_le h_ge)
  · obtain ⟨d, rfl⟩ | hc : c ∈ Set.range ι ∨ c ∉ Set.range ι := Classical.em _
    · simpa only [μ_apply] using h_max d
    · simpa only [μ_apply] using (μ_le c hc).trans h_ge
  · simpa only [μ_apply] using (μ_le c hc).trans_lt (h_gt h_not)

/-- **Points without an integral block ratio.** If `x` has no integral block ratio, there is an
integral row `(λ, λ')` with `λ x' + λ' x'' = 0`, `λ ≢ 0` modulo `w`, and `λ' ≡ 0` modulo `w` unless
`chosen` holds. -/
lemma exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio
    (hx : ¬HasIntegralBlockRatio ι chosen x) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by
  by_cases h_det : (x.submatrix ι id).det = 0
  · exact exists_isAnnihilatingRow_of_det_eq_zero h_det
  let y : Matrix n r (LocField w) := x * (x.submatrix ι id)⁻¹
  by_cases! h_int : ∀ a : n, a ∉ Set.range ι → ∀ b : r, v (y a b) ≤ 1
  · -- The matrix `x'' x'⁻¹` is integral, so `w` is chosen and some entry has modulus `≥ 1`.
    obtain ⟨h_chosen, a, ha, b, h_ge⟩ :
        chosen ∧ ∃ a : n, a ∉ Set.range ι ∧ ∃ b : r, 1 ≤ v (y a b) := by
      by_contra! h_small
      exact hx ⟨Ne.isUnit h_det, h_int, h_small⟩
    exact exists_isAnnihilatingRow_of_one_le (Ne.isUnit h_det) ha h_ge (absurd h_chosen)
  · obtain ⟨a, ha, b, h_gt⟩ := h_int
    exact exists_isAnnihilatingRow_of_one_le (Ne.isUnit h_det) ha h_gt.le fun _ ↦ h_gt

end Covered

open scoped Classical in
/-- Let `U 0 ≥ U 1 ≥ …` be subgroups, so that two cosets `x + U i` are nested or disjoint. A
function that is constant on finitely many such cosets `x + U (i x)`, `x ∈ F`, and vanishes off
their union lies in every subspace `P` that contains their indicators. -/
lemma mem_of_nested_cosets {X : Type*} [AddCommGroup X] {U : ℕ → AddSubgroup X} (hU : Antitone U)
    (i : X → ℕ) (P : Submodule ℂ (X → ℂ)) (F : Finset X)
    (h_mem : ∀ x ∈ F, (fun y : X ↦ if y - x ∈ U (i x) then (1 : ℂ) else 0) ∈ P) {Ψ : X → ℂ}
    (h_const : ∀ x ∈ F, ∀ y : X, y - x ∈ U (i x) → Ψ y = Ψ x)
    (h_supp : ∀ y : X, Ψ y ≠ 0 → ∃ x ∈ F, y - x ∈ U (i x)) : Ψ ∈ P := by
  -- Remove a largest coset `a + U (i a)`; each of the others lies in it or is disjoint from it.
  induction F using Finset.induction_on_min_value i generalizing Ψ with
  | empty =>
    obtain rfl : Ψ = 0 := funext fun y ↦ by simpa using h_supp y
    exact P.zero_mem
  | insert a F _ h_min ih =>
    let C (y : X) : ℂ := if y - a ∈ U (i a) then 1 else 0
    have h_rest : Ψ - Ψ a • C ∈ P := by
      refine ih (fun x hx ↦ h_mem x (mem_insert_of_mem hx)) (fun x hx y hy ↦ ?_) fun y hy ↦ ?_
      · have h_diff : y - x ∈ U (i a) := hU (h_min x hx) hy
        have h_iff : y - a ∈ U (i a) ↔ x - a ∈ U (i a) := by
          rw [← sub_add_sub_cancel y x a, add_mem_cancel_left h_diff]
        have hC_eq : C y = C x := if_congr h_iff rfl rfl
        simp [hC_eq, h_const x (mem_insert_of_mem hx) y hy]
      · have h_out : y - a ∉ U (i a) := fun h_in ↦ by
          simp [C, h_in, h_const a (mem_insert_self a F) y h_in] at hy
        have h_ne : Ψ y ≠ 0 := by simpa [C, h_out] using hy
        obtain ⟨x, hx, hxy⟩ : ∃ x ∈ insert a F, y - x ∈ U (i x) := h_supp y h_ne
        have hxa : x ≠ a := fun h_eq ↦ h_out (by rwa [h_eq] at hxy)
        exact ⟨x, mem_of_mem_insert_of_ne hx hxa, hxy⟩
    rw [← sub_add_cancel Ψ (Ψ a • C)]
    exact P.add_mem h_rest (P.smul_mem (Ψ a) (h_mem a (mem_insert_self a F)))

/-- Let a vector `f` have finitely many translates under a group `J`. There is a vector `f₁`, the
mean of these translates, that is invariant under `J` and such that `L f₁ = c` for every linear form
`L` with the constant value `c` on the translates. -/
lemma exists_fixed_forall_linearMap_eq_of_finite {J V : Type*} [Group J] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ J V) {f : V} (h_fin : (Set.range fun h : J ↦ ρ h f).Finite) :
    ∃ f₁ : V, (∀ h : J, ρ h f₁ = f₁) ∧
      ∀ (L : V →ₗ[ℂ] ℂ) (c : ℂ), (∀ h : J, L (ρ h f) = c) → L f₁ = c := by
  let T : Finset V := h_fin.toFinset
  have mem_T {u : V} : u ∈ T ↔ ∃ h : J, ρ h f = u := h_fin.mem_toFinset
  have h_card : (#T : ℂ) ≠ 0 := mod_cast card_ne_zero.2 ⟨ρ 1 f, mem_T.2 ⟨1, rfl⟩⟩
  have h_maps (g : J) : ∀ u ∈ T, ρ g u ∈ T := by
    simpa [mem_T] using fun k : J ↦ ⟨g * k, by simp⟩
  refine ⟨(#T : ℂ)⁻¹ • ∑ u ∈ T, u, fun h ↦ ?_, fun L c hL ↦ ?_⟩
  · -- `ρ h` permutes the translates, with inverse `ρ h⁻¹`.
    have h_perm : ∑ u ∈ T, ρ h u = ∑ u ∈ T, u :=
      sum_nbij' (ρ h) (ρ h⁻¹) (h_maps h) (h_maps h⁻¹) (by simp) (by simp) (by simp)
    rw [map_smul, map_sum, h_perm]
  · have h_term : ∀ u ∈ T, L u = c := by simpa [mem_T] using hL
    simp [map_sum, sum_eq_card_nsmul h_term, h_card]

section SmallCosets

variable {E m : Type} [Field E] [CMType E] {S : Set (FinPlace E)}

variable (E) in
/-- The finite idele `i!`. The quotient of each of these ideles by the one before is integral, and
they tend to `0` at every finite place, like the powers of a uniformiser at one place. -/
def factorialIdele (i : ℕ) : (𝔸f E)ˣ := (isUnit_natCast_finAdele (E := E) i.factorial_ne_zero).unit

variable (E) in
lemma val_factorialIdele (i : ℕ) : (factorialIdele E i : 𝔸f E) = i.factorial := rfl

variable (m S) in
/-- The finite adelic vectors `x` that are `≡ 0` modulo `i!` at the places of `S`, that is, such
that `(i!)⁻¹ x` lies in `integralBox m S`, the vectors integral at these places. -/
def factorialBox (i : ℕ) : AddSubgroup (m → 𝔸f E) :=
  (integralBox m S).comap (smulAddHom (𝔸f E) (m → 𝔸f E) (factorialIdele E i)⁻¹.val)

/-- A vector `x` is `≡ 0` modulo `i!` at `S` if and only if `(i!)⁻¹ x` lies in `integralBox m S`,
the group of the vectors that are integral at every place of `S`. -/
lemma mem_factorialBox {i : ℕ} {x : m → 𝔸f E} :
    x ∈ factorialBox m S i ↔ (factorialIdele E i)⁻¹.val • x ∈ integralBox m S := .rfl

/-- A vector is `≡ 0` modulo `i!` at `S` if and only if its part at `S` is `i!` times an element of
`stdLattice E m`, the vectors that are integral at every finite place; `idem S` is the adele that is
`1` at the places of `S` and `0` elsewhere. -/
lemma mem_factorialBox_iff_exists {i : ℕ} {x : m → 𝔸f E} :
    x ∈ factorialBox m S i ↔ ∃ y ∈ stdLattice E m, idem S • x = (i.factorial : 𝔸f E) • y := by
  let t : (𝔸f E)ˣ := factorialIdele E i
  have h_def : x ∈ factorialBox m S i ↔ idem S • t⁻¹.val • x ∈ stdLattice E m := mem_factorialBox
  rw [h_def, ← val_factorialIdele, smul_comm]
  refine ⟨fun h_mem ↦ ⟨t⁻¹.val • idem S • x, h_mem, by simp [smul_smul, t]⟩, ?_⟩
  rintro ⟨y, hy, h_eq⟩
  rwa [h_eq, smul_smul, t.inv_mul, one_smul]

lemma isOpen_factorialBox [Fintype m] (i : ℕ) : IsOpen (factorialBox m S i : Set (m → 𝔸f E)) :=
  (isOpen_integralBox (S := S)).preimage (continuous_const_smul (factorialIdele E i)⁻¹.val)

open scoped Classical in
/-- The function `cosetIndicator S (i!) x` is the indicator of the class of `x` modulo `i!` at the
places of `S`. -/
lemma cosetIndicator_factorialIdele (i : ℕ) (x : m → 𝔸f E) :
    cosetIndicator S (factorialIdele E i) x =
      fun y : m → 𝔸f E ↦ if y - x ∈ factorialBox m S i then 1 else 0 :=
  funext fun _ ↦ if_congr mem_factorialBox.symm rfl rfl

/-- The indicator of the class of `q` modulo `i!` at the places of `S` depends on `q` in a locally
constant way. -/
lemma isLocallyConstant_cosetIndicator_factorialIdele [Fintype m] (i : ℕ) :
    IsLocallyConstant fun q : m → 𝔸f E ↦ cosetIndicator S (factorialIdele E i) q := by
  classical
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun q ↦ ?_
  have h_near : ∀ᶠ q' : m → 𝔸f E in nhds q, q' - q ∈ factorialBox m S i :=
    ((isOpen_factorialBox i).preimage (continuous_sub_right q)).mem_nhds (by simp)
  filter_upwards [h_near] with q' hq'
  have h_iff (y : m → 𝔸f E) : y - q' ∈ factorialBox m S i ↔ y - q ∈ factorialBox m S i := by
    rw [← sub_add_sub_cancel y q' q, add_mem_cancel_right hq']
  simp only [cosetIndicator_factorialIdele, h_iff]

/-- For `i ≤ j`, a vector that is `≡ 0` modulo `j!` at the places of `S` is `≡ 0` modulo `i!`. -/
lemma antitone_factorialBox : Antitone (factorialBox m S) := by
  intro i j hij x hx
  obtain ⟨y, hy, h_eq⟩ := mem_factorialBox_iff_exists.1 hx
  obtain ⟨c, hc⟩ : i.factorial ∣ j.factorial := Nat.factorial_dvd_factorial hij
  refine mem_factorialBox_iff_exists.2 ⟨c • y, nsmul_mem hy c, ?_⟩
  rw [h_eq, hc, Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul _ c]

end SmallCosets

namespace IsSchwartzBruhat

variable {E m : Type} [Field E] [CMType E] [Fintype m] [DecidableEq m]
  {S : Set (FinPlace E)} (Ψ : (m → 𝔸f E) → ℂ) [hΨ : IsSchwartzBruhat S Ψ]

/-- Let `Ψ` be a Schwartz–Bruhat function of the components at `S`. For large `i` it is constant on
the class `x + factorialBox m S i` of `x` modulo `i!` at the places of `S`. -/
lemma eventually_const (x : m → 𝔸f E) :
    ∀ᶠ i : ℕ in atTop, ∀ y : m → 𝔸f E, y - x ∈ factorialBox m S i → Ψ y = Ψ x := by
  -- A multiple `N Ô^m` of the standard lattice lies in the neighbourhood of `0` on which
  -- `Ψ(· + idem S • x)` is constant, and `N ∣ i!` for `i ≥ N`.
  have h_nhds : {u : m → 𝔸f E | Ψ (u + idem S • x) = Ψ (0 + idem S • x)} ∈ nhds 0 :=
    (hΨ.comp_add (idem S • x)).locally_constant.eventually_eq 0
  obtain ⟨N, hN, h_small⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ u ∈ (stdLattice E m : Set (m → 𝔸f E)),
      Ψ ((N : 𝔸f E) • u + idem S • x) = Ψ (0 + idem S • x) :=
    exists_natCast_smul_mem_of_isCompact E stdLattice.isCompact_stdLattice h_nhds
  filter_upwards [eventually_ge_atTop N] with i hi y hy
  obtain ⟨u, hu, h_eq⟩ : ∃ u ∈ stdLattice E m, idem S • (y - x) = (i.factorial : 𝔸f E) • u :=
    mem_factorialBox_iff_exists.1 hy
  obtain ⟨c, hc⟩ : N ∣ i.factorial := Nat.dvd_factorial (Nat.pos_of_ne_zero hN) hi
  have h_sum : (N : 𝔸f E) • c • u + idem S • x = idem S • y := by
    rw [← Nat.cast_smul_eq_nsmul (𝔸f E), ← mul_smul, ← Nat.cast_mul, ← hc, ← h_eq, ← smul_add,
      sub_add_cancel]
  calc Ψ y = Ψ ((N : 𝔸f E) • c • u + idem S • x) := by rw [h_sum, hΨ.idem_smul]
    _ = Ψ (0 + idem S • x) := h_small (c • u) (nsmul_mem hu c)
    _ = Ψ x := by rw [zero_add, hΨ.idem_smul]

/-- Let `P` be a subspace of functions. If for each point `x` the indicator of the class of `x`
modulo the idele `i!` at the places of `S` lies in `P` for large `i`, then `P` contains every
Schwartz–Bruhat function `Ψ` of the components at `S`. -/
lemma mem_of_eventually_coset (P : Submodule ℂ ((m → 𝔸f E) → ℂ))
    (h_small : ∀ x : m → 𝔸f E, ∀ᶠ i : ℕ in atTop, cosetIndicator S (factorialIdele E i) x ∈ P) :
    Ψ ∈ P := by
  have h_level (x : m → 𝔸f E) : ∃ i : ℕ, cosetIndicator S (factorialIdele E i) x ∈ P ∧
      ∀ y : m → 𝔸f E, y - x ∈ factorialBox m S i → Ψ y = Ψ x :=
    ((h_small x).and (eventually_const Ψ x)).exists
  choose i h_mem h_const using h_level
  -- Finitely many of the classes of `x` modulo `(i x)!` cover the support of `Ψ`.
  obtain ⟨C, hC, h_supp⟩ :
      ∃ C : Set (m → 𝔸f E), IsCompact C ∧ ∀ y : m → 𝔸f E, Ψ y ≠ 0 → idem S • y ∈ C :=
    hΨ.compact_support
  let U (x : m → 𝔸f E) : Set (m → 𝔸f E) := {y | y - x ∈ factorialBox m S (i x)}
  obtain ⟨F, hF⟩ : ∃ F : Finset (m → 𝔸f E), C ⊆ ⋃ x ∈ F, U x :=
    hC.elim_finite_subcover U (fun x ↦ (isOpen_factorialBox (i x)).preimage
      (continuous_sub_right x))
      fun y _ ↦ Set.mem_iUnion.2 ⟨y, by simp [U]⟩
  simp only [cosetIndicator_factorialIdele] at h_mem
  refine mem_of_nested_cosets antitone_factorialBox i P F (fun x _ ↦ h_mem x) (fun x _ ↦ h_const x)
    fun y hy ↦ ?_
  obtain ⟨x, hx, hxy⟩ : ∃ x ∈ F, idem S • y ∈ U x := by simpa using hF (h_supp y hy)
  -- `y` and `idem S • y` have the same components at `S`.
  have h_idem : y - idem S • y ∈ factorialBox m S (i x) :=
    mem_factorialBox_iff_exists.2 ⟨0, zero_mem _, by simp [smul_sub, smul_smul, idem_mul_self]⟩
  exact ⟨x, hx, by simpa using add_mem h_idem hxy⟩

end IsSchwartzBruhat

namespace DescentPair

variable {E r n : Type} [Field E] [CMType E]

/-- The component at `w` of a finite adelic `n × r` matrix. -/
def matrixAt (w : FinPlace E) (x : n × r → 𝔸f E) : Matrix n r (LocField w) :=
  (vecToMatrix x).map (evalAt w)

lemma matrixAt_apply (w : FinPlace E) (x : n × r → 𝔸f E) (a : n) (b : r) :
    matrixAt w x a b = x (a, b) w := rfl

/-- The component of `x A` at `w` is the product of the components of `x` and `A`. -/
lemma matrixAt_mul [Fintype r] [DecidableEq r] (w : FinPlace E) (x : n × r → 𝔸f E) (A : Gf E r) :
    matrixAt w (matrixToVec (vecToMatrix x * (A : Matrix r r (𝔸f E)))) =
      matrixAt w x * (A.atPlace w).val := Matrix.map_mul

variable [DecidableEq n]

/-- The component of `(1, 0)ᵀ A` at `w` is `(1, 0)ᵀ` times the component of `A`; the rows `ι` carry
the identity block. -/
lemma matrixAt_inclMatrix_mul [Fintype r] [DecidableEq r]
    (w : FinPlace E) (ι : r ↪ n) (A : Gf E r) :
    matrixAt w (matrixToVec (inclMatrix (𝔸f E) ι * (A : Matrix r r (𝔸f E)))) =
      inclMatrix (LocField w) ι * (A.atPlace w).val := by
  rw [← map_inclMatrix (evalAt w)]
  exact Matrix.map_mul

variable [Fintype n]

variable (E r n) in
/-- The action `x ↦ h x` of the finite adelic points of `U(V)` on finite adelic `n × r` matrices. -/
def leftMul : Representation (𝔸f E) (Gf E n) (n × r → 𝔸f E) where
  toFun h :=
    { toFun x := matrixToVec ((h : Matrix n n (𝔸f E)) * vecToMatrix x)
      map_add' x y := congrArg matrixToVec (Matrix.mul_add _ (vecToMatrix x) (vecToMatrix y))
      map_smul' c x := congrArg matrixToVec (Matrix.mul_smul _ c (vecToMatrix x)) }
  map_one' := LinearMap.ext fun x ↦ congrArg matrixToVec (vecToMatrix x).one_mul
  map_mul' h k := LinearMap.ext fun x ↦ congrArg matrixToVec
    (Matrix.mul_assoc (h : Matrix n n (𝔸f E)) (k : Matrix n n (𝔸f E)) (vecToMatrix x))

lemma leftMul_apply (h : Gf E n) (x : n × r → 𝔸f E) :
    leftMul E r n h x = matrixToVec ((h : Matrix n n (𝔸f E)) * vecToMatrix x) := rfl

/-- The component of `h x` at `w` is the product of the components of `h` and `x`. -/
lemma matrixAt_leftMul (w : FinPlace E) (h : Gf E n) (x : n × r → 𝔸f E) :
    matrixAt w (leftMul E r n h x) = (h.atPlace w).val * matrixAt w x := Matrix.map_mul

/-- An element `k` of the maximal level preserves the matrices that are integral at `S`. -/
lemma leftMul_mem_integralBox_iff {S : Set (FinPlace E)} (k : stdLevel E n) {x : n × r → 𝔸f E} :
    leftMul E r n k x ∈ integralBox (n × r) S ↔ x ∈ integralBox (n × r) S := by
  have h_le (k : stdLevel E n) {x : n × r → 𝔸f E} (hx : x ∈ integralBox (n × r) S) :
      leftMul E r n k x ∈ integralBox (n × r) S := by
    rintro ⟨a, b⟩
    have h_entry : idem S * leftMul E r n k x (a, b) =
        ∑ c : n, (k.val : Matrix n n (𝔸f E)) a c * (idem S * x (c, b)) := by
      simp [leftMul_apply, matrixToVec, vecToMatrix, Matrix.mul_apply, mul_sum, mul_left_comm]
    refine Set.mem_of_eq_of_mem h_entry (sum_mem (S := Ô E) fun c _ ↦ ?_)
    exact mul_mem (mem_stdLevel.1 k.prop a c) (hx (c, b))
  exact ⟨fun h ↦ by simpa using h_le k⁻¹ h, h_le k⟩

/-- For `k` in the maximal level `stdLevel E n`, the indicator `cosetIndicator S t z` of the class
of `z` modulo `t` at the places of `S`, evaluated at `k⁻¹ x`, equals `cosetIndicator S t (k z)`
evaluated at `x`. -/
lemma cosetIndicator_leftMul_inv {S : Set (FinPlace E)} (t : (𝔸f E)ˣ) (k : stdLevel E n)
    (z x : n × r → 𝔸f E) :
    cosetIndicator S t z (leftMul E r n k.val⁻¹ x) = cosetIndicator S t (leftMul E r n k z) x := by
  classical
  have h_move : leftMul E r n k (t⁻¹.val • (leftMul E r n k.val⁻¹ x - z)) =
      t⁻¹.val • (x - leftMul E r n k z) := by simp
  exact if_congr (by rw [← h_move, leftMul_mem_integralBox_iff]) rfl rfl

/-- An element `k` of the maximal level that fixes the components of `z` at `S` preserves the class
of `z` modulo the idele `t` at the places of `S`. -/
lemma cosetIndicator_leftMul_inv_of_fixed {S : Set (FinPlace E)} (t : (𝔸f E)ˣ) {k : stdLevel E n}
    {z : n × r → 𝔸f E} (h_fix : idem S • leftMul E r n k z = idem S • z) :
    (fun x : n × r → 𝔸f E ↦ cosetIndicator S t z (leftMul E r n k.val⁻¹ x)) =
      cosetIndicator S t z := by
  classical
  refine funext fun x ↦ (cosetIndicator_leftMul_inv t k z x).trans (if_congr ?_ rfl rfl)
  change idem S • t⁻¹.val • (x - leftMul E r n k z) ∈ stdLattice E (n × r) ↔
    idem S • t⁻¹.val • (x - z) ∈ stdLattice E (n × r)
  simp only [smul_comm (idem S) t⁻¹.val, smul_sub (idem S), h_fix]

variable [Fintype r] [DecidableEq r] {O : DescentPair E r n}

omit [DecidableEq n] in
/-- Let `O` be a descent pair, with two families of split finite places: the chosen places, indexed
by `O.ChosenIndex`, and the places of a second set `Q`, indexed by `O.TwistIndex`. Invertible
matrices `g j` at these places are the components of a finite adelic point `k` of the unitary group
that is `1` away from them and their conjugates. -/
lemma exists_atPlace_eq {m : Type*} [Fintype m] [DecidableEq m]
    (g : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL m (LocField (O.placeAt j))) :
    ∃ k ∈ supportedOn m O.places,
      ∀ j : O.ChosenIndex ⊕ O.TwistIndex, k.atPlace (O.placeAt j) = g j := by
  classical
  suffices h_mem : g ∈ (supportedOn m O.places).map (.pi fun j ↦ atPlace (O.placeAt j)) by
    simpa [funext_iff] using h_mem
  -- It suffices to reach the tuples with one non-trivial entry `g i`; these come from
  -- `ofSplitPlace`.
  refine Subgroup.pi_mem_of_mulSingle_mem g fun i ↦ ?_
  let k : Gf E m := ofSplitPlace (O.apart.star_ne i i) (g i)
  have hk_on : k ∈ supportedOn m O.places :=
    supportedOn_mono (Set.singleton_subset_iff.2 (Set.mem_range_self i))
      (ofSplitPlace_mem_supportedOn _ (g i))
  -- The other places `O.placeAt j` differ from `O.placeAt i` and from its conjugate.
  have hk_other (j) (hj : j ≠ i) : k.atPlace (O.placeAt j) = 1 :=
    atPlace_ofSplitPlace_of_ne _ (g i) (O.apart.injective.ne hj) (O.apart.star_ne j i)
  exact ⟨k, hk_on, Function.eq_update_iff.2 ⟨atPlace_ofSplitPlace _ (g i), hk_other⟩⟩

/-- Matrices `τ j` that are invertible over the local integers at the places `O.placeAt j` of `O`
are the components of an element of the maximal level `stdLevel E n`. -/
lemma exists_stdLevel_atPlace_eq (τ : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
  GL n (LocInt (O.placeAt j))) :
    ∃ k : stdLevel E n, ∀ j : O.ChosenIndex ⊕ O.TwistIndex, k.val.atPlace (O.placeAt j) =
      GeneralLinearGroup.map (LocInt (O.placeAt j)).subtype (τ j) := by
  obtain ⟨k, hk_on, hk_at⟩ := exists_atPlace_eq (O := O) fun j ↦
    GeneralLinearGroup.map (LocInt (O.placeAt j)).subtype (τ j)
  have hk_int (j) : k.atPlace (O.placeAt j) ∈ localIntGL n (O.placeAt j) := ⟨τ j, (hk_at j).symm⟩
  exact ⟨⟨k, (mem_stdLevel_iff_of_supportedOn hk_on).2 (Set.forall_mem_range.2 hk_int)⟩, hk_at⟩

/-- An element `k` of the maximal level `stdLevel E n` lies in `O.levelGroup` if its reductions fix
`inclMatrix O.incl = (1, 0)ᵀ` at the chosen places `O.placeAt (.inl i)`, and at the places
`O.placeAt (.inr i)` of `Q` have zero entries in rows `O.incl` outside the columns `O.incl`. -/
lemma mem_levelGroup_of_reduceAt {k : stdLevel E n}
    (h_chosen : ∀ i : O.ChosenIndex, (stdLevel.reduceAt (O.placeAt (.inl i)) k).val *
      inclMatrix (ResField (O.placeAt (.inl i))) O.incl =
        inclMatrix (ResField (O.placeAt (.inl i))) O.incl)
    (h_twist : ∀ (i : O.TwistIndex) (a : r) (b : n), b ∉ Set.range O.incl →
      (stdLevel.reduceAt (O.placeAt (.inr i)) k).val (O.incl a) b = 0) :
    k.val ∈ O.levelGroup := by
  refine mem_levelOf.2 ⟨k.prop, ?_⟩
  rintro (i | i) -
  exacts [mem_stabilizer_col_iff.2 (h_chosen i), (mem_rangeParabolic_iff O.incl).2 (h_twist i)]

/-- The function `Ψ_bl(· A)`: the block datum of `O` as a function of an adelic `n × r` matrix,
translated on the right by `A`. -/
def translatedBlockFn (O : DescentPair E r n) (A : Gf E r) (x : n × r → 𝔸f E) : ℂ :=
  residueDatum O.placeAt O.residueBlockDatum (matrixToVec (vecToMatrix x * (A : Matrix r r (𝔸f E))))

/-- The function `residueDatum O.placeAt O.residueBlockDatum`, the block datum Ψ_bl read on finite
adelic matrices through their reductions at the places `O.placeAt`, is Schwartz–Bruhat above
`O.places`. -/
lemma isSchwartzBruhat_residueDatum_residueBlockDatum :
    IsSchwartzBruhat O.places (residueDatum O.placeAt O.residueBlockDatum) :=
  isSchwartzBruhat_residueDatum O.residueBlockDatum O.apart.star_ne

instance (A : Gf E r) : IsSchwartzBruhat O.places (O.translatedBlockFn A) := by
  -- The map `x ↦ x A` is given by an invertible matrix `T` on the entries of `x`.
  let T : GL (n × r) (𝔸f E) := (G.onHom (s := 1) (s' := (1 : n → ℤˣ)) ((1, A), 1)).2⁻¹.val
  have h_eq (x : n × r → 𝔸f E) :
      residueDatum O.placeAt O.residueBlockDatum (T.val *ᵥ x) = O.translatedBlockFn A x := by
    simp [T, translatedBlockFn, onHom_snd_inv_mulVec]
  simpa only [h_eq] using (isSchwartzBruhat_residueDatum_residueBlockDatum (O := O)).comp_mulVec T

/-- The function `Ψ = O.residueBlockDatum` of families `X` of residue matrices is
`∏_{w ∈ Q} χ_w(det X_w')` if `X_w = (1, 0)ᵀ` at all chosen places, and `0` otherwise. Let `τ` lie in
`descentResidueLevel`: it fixes `(1, 0)ᵀ` at the chosen places and is block lower triangular at `Q`.
Then `Ψ(τ X) = c Ψ(X)`, where `c` is the conjugate of
`O.residueLevelChar τ = ∏_{w ∈ Q} χ_w(det τ_w')⁻¹`, with `τ_w'` the block of `τ_w` of the rows and
columns `O.incl`. -/
lemma residueBlockDatum_mul (τ : descentResidueLevel O.toLevelPlaces O.incl)
    (X : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt j))) :
    (O.residueBlockDatum fun j : O.ChosenIndex ⊕ O.TwistIndex ↦ (τ.val j).val * X j) =
      star (O.residueLevelChar τ) * O.residueBlockDatum X := by
  classical
  -- At a chosen place `τ` fixes `(1, 0)ᵀ`. At a place of `Q` the upper block of `τ X` is `s X'`,
  -- where `s` is the first diagonal block of `τ`.
  have h_chosen (i : O.ChosenIndex) : (τ.val (.inl i)).val * X (.inl i) = inclMatrix _ O.incl ↔
      X (.inl i) = inclMatrix _ O.incl := by
    have h_fix : (τ.val (.inl i)).val * inclMatrix _ O.incl = inclMatrix _ O.incl :=
      mem_stabilizer_col_iff.1 (τ.prop (.inl i) trivial)
    conv_lhs => rw [← h_fix]
    exact Matrix.mul_right_inj_of_invertible _
  have h_twist (i : O.TwistIndex) : ((τ.val (.inr i)).val * X (.inr i)).submatrix O.incl id =
      (τ.val (.inr i)).val.submatrix O.incl O.incl * (X (.inr i)).submatrix O.incl id :=
    submatrix_mul_of_mem_rangeParabolic _ (τ.prop (.inr i) trivial)
  have h_char : O.residueLevelChar τ = ∏ i : O.TwistIndex, (O.tamePart (O.placeAt (.inr i)))⁻¹
      ((τ.val (.inr i)).val.submatrix O.incl O.incl).det := rfl
  simp only [residueBlockDatum, h_chosen, h_twist, h_char, star_prod, MulChar.star_apply', inv_inv,
    det_mul, map_mul, prod_mul_distrib, mul_ite, mul_zero]

section

omit [DecidableEq n]

/-- Suppose the component of the adelic matrix `x` at each `O.placeAt j` is a matrix `Z j` over the
local integers. Let `f` be a function of families of residue matrices. Then
`residueDatum O.placeAt f`, which reads `f` on the reductions of a matrix integral at these places,
takes at `x` the value of `f` at the reductions of the `Z j`. -/
lemma residueDatum_of_eq_map {x : n × r → 𝔸f E}
    (f : (∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt j))) → ℂ)
    (Z : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (LocInt (O.placeAt j)))
    (hZ : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      matrixAt (O.placeAt j) x = (Z j).map (LocInt (O.placeAt j)).subtype) :
    residueDatum O.placeAt f x =
      f fun j : O.ChosenIndex ⊕ O.TwistIndex ↦ (Z j).map (residue (LocInt (O.placeAt j))) := by
  have h_entry (j : O.ChosenIndex ⊕ O.TwistIndex) (p : n × r) :
      x p (O.placeAt j) = (Z j p.1 p.2).val := by
    rw [← matrixAt_apply, hZ j, Matrix.map_apply, ValuationSubring.subtype_apply]
  rw [residueDatum, ite_eq_left fun j p ↦ by simp [h_entry]]
  congr with j a b
  change residueOrZero (x (a, b) (O.placeAt j)) = residue _ (Z j a b)
  rw [h_entry, residueOrZero_coe]

/-- Two matrices with the same components at the places of `O` have the same product with the adele
`idem O.places`, which is `1` at these places and `0` elsewhere. -/
lemma idem_smul_eq_of_matrixAt_eq {x y : n × r → 𝔸f E}
    (h_eq : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      matrixAt (O.placeAt j) x = matrixAt (O.placeAt j) y) :
    idem O.places • x = idem O.places • y := by
  ext ⟨a, b⟩ w : 2
  change idem O.places w * x (a, b) w = idem O.places w * y (a, b) w
  obtain ⟨j, rfl⟩ | hw := Classical.em (w ∈ O.places)
  · rw [← matrixAt_apply, ← matrixAt_apply (x := y), h_eq j]
  · rw [idem_of_notMem hw, zero_mul, zero_mul]

/-- The components of a matrix that is integral at the places of `O` are integral matrices. -/
lemma exists_eq_map_of_mem_integralBox {x : n × r → 𝔸f E} (hx : x ∈ integralBox (n × r) O.places) :
    ∃ Z : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (LocInt (O.placeAt j)),
      ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
        matrixAt (O.placeAt j) x = (Z j).map (LocInt (O.placeAt j)).subtype :=
  ⟨fun j a b ↦ ⟨x (a, b) (O.placeAt j), idem_mul_mem_Ô.1 (hx (a, b)) _ ⟨j, rfl⟩⟩, fun _ ↦ rfl⟩

/-- The function `residueDatum O.placeAt f` vanishes at a matrix `x` that is not integral at some
place of `O`. -/
lemma residueDatum_of_notMem {x : n × r → 𝔸f E}
    (f : (∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt j))) → ℂ)
    (hx : x ∉ integralBox (n × r) O.places) : residueDatum O.placeAt f x = 0 :=
  ite_eq_right fun h_int ↦ hx fun p ↦ idem_mul_mem_Ô.2 (Set.forall_mem_range.2 fun j ↦ h_int j p)

end

/-- Let `Ψ = O.translatedBlockFn A`, that is `Ψ(x) = Ψ_bl(x A)`. For `h` in `O.levelGroup` we have
`Ψ(h x) = c Ψ(x)`, where `leftMul` is the action `x ↦ h x` and `c` is the conjugate of
`O.levelChar h = ∏_{w ∈ Q} χ_w(det h')⁻¹`, with `h'` the block of the rows and columns `O.incl` of
the reduction of `h` at `w`. -/
lemma translatedBlockFn_leftMul (A : Gf E r) (h : O.levelGroup) (x : n × r → 𝔸f E) :
    O.translatedBlockFn A (leftMul E r n h x) = star (O.levelChar h) * O.translatedBlockFn A x := by
  -- Both sides vanish unless `u = x A` is integral at the places of `O`; then the rule holds for
  -- the reductions.
  let k : stdLevel E n := ⟨h, levelOf_le_stdLevel h.prop⟩
  let u : n × r → 𝔸f E := matrixToVec (vecToMatrix x * (A : Matrix r r (𝔸f E)))
  have h_assoc : matrixToVec (vecToMatrix (leftMul E r n h x) * (A : Matrix r r (𝔸f E))) =
      leftMul E r n k u := congrArg matrixToVec (Matrix.mul_assoc _ (vecToMatrix x) _)
  rw [translatedBlockFn, translatedBlockFn, h_assoc]
  by_cases! hu : u ∉ integralBox (n × r) O.places
  · rw [residueDatum_of_notMem _ hu, mul_zero,
      residueDatum_of_notMem _ ((leftMul_mem_integralBox_iff k).not.2 hu)]
  obtain ⟨Z, hZ⟩ := exists_eq_map_of_mem_integralBox hu
  have h_int (j) : ∃ τ : GL n (LocInt (O.placeAt j)),
      GeneralLinearGroup.map (LocInt (O.placeAt j)).subtype τ = k.val.atPlace (O.placeAt j) :=
    mem_stdLevel_iff.1 k.prop (O.placeAt j)
  choose τ hτ using h_int
  have h_mul (j) : matrixAt (O.placeAt j) (leftMul E r n k u) =
      ((τ j).val * Z j).map (LocInt (O.placeAt j)).subtype := by
    rw [matrixAt_leftMul, hZ, ← hτ, Matrix.map_mul]
    rfl
  let τ₀ : descentResidueLevel O.toLevelPlaces O.incl := levelOf.reduction _ _ h
  have h_red (j) :
      ((τ j).val * Z j).map (residue _) = (τ₀.val j).val * (Z j).map (residue _) := by
    have h_at : τ₀.val j = GeneralLinearGroup.map (residue _) (τ j) :=
      reduceAt_eq_of_atPlace (hτ j).symm
    rw [Matrix.map_mul, h_at]
    rfl
  have h_char : O.levelChar h = O.residueLevelChar τ₀ := rfl
  rw [residueDatum_of_eq_map _ Z hZ, residueDatum_of_eq_map _ _ h_mul, funext h_red, h_char]
  exact residueBlockDatum_mul τ₀ _

/-- If the block datum of `O`, translated on the right by `A` (`translatedBlockFn`), is nonzero at
the finite adelic `n × r` matrix `x`, then at the places of `O` the matrix `x` equals `h ι A⁻¹` for
some `h` in the level group of `O`. Here `ι` is the inclusion matrix of `O.incl`, and
multiplication by `idem O.places` keeps only the components at the places of `O`. -/
lemma exists_leftMul_eq_of_translatedBlockFn_ne_zero {A : Gf E r} {x : n × r → 𝔸f E}
    (hx : O.translatedBlockFn A x ≠ 0) :
    ∃ h : O.levelGroup, idem O.places • x = idem O.places • leftMul E r n h
      (matrixToVec (inclMatrix (𝔸f E) O.incl * ((A⁻¹ : Gf E r) : Matrix r r (𝔸f E)))) := by
  classical
  -- The point `x A` of the support of the block datum has integral components `u j` at the places
  -- of `O`. They are `≡ (1, 0)ᵀ` at the chosen places, and their upper block `u'` is invertible
  -- modulo the places of `Q`.
  let xA : n × r → 𝔸f E := matrixToVec (vecToMatrix x * (A : Matrix r r (𝔸f E)))
  have h_int : xA ∈ integralBox (n × r) O.places :=
    by_contra fun h ↦ hx (residueDatum_of_notMem O.residueBlockDatum h)
  obtain ⟨u, hu⟩ : ∃ u : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (LocInt (O.placeAt j)),
      ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
        matrixAt (O.placeAt j) xA = (u j).map (LocInt (O.placeAt j)).subtype :=
    exists_eq_map_of_mem_integralBox h_int
  obtain ⟨h_chosen, h_twist⟩ :
      (∀ i : O.ChosenIndex, (u (.inl i)).map (residue _) = inclMatrix _ O.incl) ∧
      ∀ i ∈ (univ : Finset O.TwistIndex), O.tamePart (O.placeAt (.inr i))
        (((u (.inr i)).map (residue _)).submatrix O.incl id).det ≠ 0 := by
    rwa [translatedBlockFn, residueDatum_of_eq_map _ u hu, residueBlockDatum, ite_ne_right_iff,
      prod_ne_zero_iff] at hx
  have h_unit (j) : IsUnit (completeColumns O.incl (u j)).det := by
    rw [det_completeColumns, ← isUnit_map_iff (residue (LocInt _)), RingHom.map_det]
    change IsUnit (((u j).map (residue _)).submatrix O.incl id).det
    obtain i | i := j
    · simp only [h_chosen i, submatrix_inclMatrix, det_one, isUnit_one]
    · exact MulChar.apply_ne_zero_iff.1 (h_twist i (mem_univ i))
  -- An element `h` with the components `(u' 0; u'' 1)` lies in the level group and carries
  -- `(1, 0)ᵀ` to `u j` at each place of `O`.
  obtain ⟨h, h_at⟩ : ∃ h : stdLevel E n, ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      h.val.atPlace (O.placeAt j) = GeneralLinearGroup.map (LocInt (O.placeAt j)).subtype
        (.mk'' (completeColumns O.incl (u j)) (h_unit j)) :=
    exists_stdLevel_atPlace_eq _
  have h_red (j) :
      (stdLevel.reduceAt (O.placeAt j) h).val = completeColumns O.incl ((u j).map (residue _)) := by
    rw [reduceAt_eq_of_atPlace (h_at j)]
    exact map_completeColumns O.incl (residue _) (u j)
  have h_mem : h.val ∈ O.levelGroup := by
    refine mem_levelGroup_of_reduceAt (fun i ↦ ?_) fun i a b hb ↦ ?_
    · rw [h_red, h_chosen]
      exact completeColumns_mul_inclMatrix O.incl _
    · rw [h_red, completeColumns_apply_of_notMem _ _ a hb]
  refine ⟨⟨h, h_mem⟩, idem_smul_eq_of_matrixAt_eq fun j ↦ ?_⟩
  have h_comp : (h.val.atPlace (O.placeAt j)).val =
      completeColumns O.incl (matrixAt (O.placeAt j) x * (A.atPlace (O.placeAt j)).val) := by
    rw [← matrixAt_mul, hu j, h_at j]
    exact map_completeColumns O.incl (LocInt (O.placeAt j)).subtype (u j)
  rw [matrixAt_leftMul, matrixAt_inclMatrix_mul, ← Matrix.mul_assoc, h_comp,
    completeColumns_mul_inclMatrix, map_inv, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- The translation `Ψ ↦ c Ψ(h⁻¹ ·)` by an element `h` of the level group of `O`, where `c` is the
conjugate of the level character `O.levelChar h`: the product over the places `w ∈ Q` of
`χ_w(det h_w')⁻¹`, for the first diagonal block `h_w'` of the reduction of `h` at `w`. -/
def levelTranslate (O : DescentPair E r n) :
    Representation ℂ O.levelGroup ((n × r → 𝔸f E) → ℂ) where
  toFun h := star (O.levelChar h) • LinearMap.funLeft ℂ ℂ (leftMul E r n h.val⁻¹)
  map_one' := LinearMap.ext fun Ψ ↦ funext fun x ↦ by simp
  map_mul' h k := LinearMap.ext fun Ψ ↦ funext fun x ↦ by simp [mul_assoc, mul_left_comm]

lemma levelTranslate_apply (h : O.levelGroup) (Ψ : (n × r → 𝔸f E) → ℂ) (x : n × r → 𝔸f E) :
    O.levelTranslate h Ψ x = star (O.levelChar h) * Ψ (leftMul E r n h.val⁻¹ x) := rfl

/-- The indicator of the class of `z` modulo `i!` at the places of `O` has finitely many translates
under the level group. -/
lemma finite_range_levelTranslate (i : ℕ) (z : n × r → 𝔸f E) :
    (Set.range fun h : O.levelGroup ↦
      O.levelTranslate h (cosetIndicator O.places (factorialIdele E i) z)).Finite := by
  -- The character takes finitely many values, and the class of `k z` is a locally constant
  -- function on the compact group `stdLevel E n`.
  let C (q : n × r → 𝔸f E) : (n × r → 𝔸f E) → ℂ := cosetIndicator O.places (factorialIdele E i) q
  have h_cont : Continuous fun k : stdLevel E n ↦ leftMul E r n k z := by
    refine continuous_pi fun p ↦ ?_
    simp only [leftMul_apply, matrixToVec, Matrix.mul_apply]
    fun_prop
  have : CompactSpace (stdLevel E n) := isCompact_iff_compactSpace.1 isCompact_stdLevel
  have h_class : (Set.range fun k : stdLevel E n ↦ C (leftMul E r n k z)).Finite :=
    ((isLocallyConstant_cosetIndicator_factorialIdele i).comp_continuous h_cont).range_finite
  refine ((Set.finite_range O.residueLevelChar).image2 (fun c Ψ ↦ star c • Ψ) h_class).subset
    (Set.range_subset_iff.2 fun h ↦ ?_)
  let k : stdLevel E n := ⟨h, levelOf_le_stdLevel h.prop⟩
  have h_translate : O.levelTranslate h (C z) = star (O.levelChar h) • C (leftMul E r n k z) :=
    funext fun x ↦ congrArg (star (O.levelChar h) * ·) (cosetIndicator_leftMul_inv _ k z x)
  rw [h_translate]
  exact Set.mem_image2_of_mem ⟨levelOf.reduction _ _ h, rfl⟩ (Set.mem_range_self k)

/-- Let `Ψ₀ = O.translatedBlockFn A = Ψ_bl(· A)` be the block datum of the descent pair `O`,
translated on the right by `A`. Let the function `Ψ` of finite adelic `n × r` matrices depend only
on the components at the places of `O` and vanish wherever `Ψ₀` does. Let it be fixed by the twisted
translations `O.levelTranslate h : Ψ ↦ c Ψ(h⁻¹ ·)` for `h` in the level group, where `c` is the
conjugate of the level character `O.levelChar h`. If `Ψ₀ z = 1`, then `Ψ = Ψ z • Ψ₀`. -/
lemma eq_smul_translatedBlockFn {A : Gf E r} {Ψ : (n × r → 𝔸f E) → ℂ} {z : n × r → 𝔸f E}
    (hz : O.translatedBlockFn A z = 1) (h_idem : ∀ x : n × r → 𝔸f E, Ψ (idem O.places • x) = Ψ x)
    (h_inv : ∀ h : O.levelGroup, O.levelTranslate h Ψ = Ψ)
    (h_supp : ∀ x : n × r → 𝔸f E, O.translatedBlockFn A x = 0 → Ψ x = 0) :
    Ψ = Ψ z • O.translatedBlockFn A := by
  -- Both functions read only the components at the places of `O`. There the orbit of
  -- `base = (1, 0)ᵀ A⁻¹` contains the support of `Ψ₀`, and both functions follow the same rule
  -- on it.
  let base : n × r → 𝔸f E :=
    matrixToVec (inclMatrix (𝔸f E) O.incl * ((A⁻¹ : Gf E r) : Matrix r r (𝔸f E)))
  have h_orbit (x : n × r → 𝔸f E) (hx : O.translatedBlockFn A x ≠ 0) :
      ∃ c : ℂ, Ψ x = c * Ψ base ∧ O.translatedBlockFn A x = c * O.translatedBlockFn A base := by
    obtain ⟨h, h_eq⟩ := exists_leftMul_eq_of_translatedBlockFn_ne_zero hx
    refine ⟨star (O.levelChar h), ?_, ?_⟩
    · calc Ψ x = O.levelTranslate h Ψ (leftMul E r n h base) := by
            rw [h_inv, ← h_idem x, h_eq, h_idem]
        _ = star (O.levelChar h) * Ψ base := by simp [levelTranslate_apply]
    · have h_idem₀ := IsSchwartzBruhat.idem_smul (S := O.places) (Ψ := O.translatedBlockFn A)
      rw [← h_idem₀ x, h_eq, h_idem₀, translatedBlockFn_leftMul]
  ext x
  by_cases hx : O.translatedBlockFn A x = 0
  · simp [hx, h_supp x hx]
  obtain ⟨c, hΨx, hΨ₀x⟩ := h_orbit x hx
  obtain ⟨d, hΨz, hΨ₀z⟩ := h_orbit z (hz.trans_ne one_ne_zero)
  calc Ψ x = c * Ψ base * O.translatedBlockFn A z := by rw [hz, mul_one, hΨx]
    _ = Ψ z * O.translatedBlockFn A x := by simp only [hΨ₀z, hΨz, hΨ₀x, mul_assoc, mul_left_comm]

/-- Let `z'` be the block of the rows `O.incl` of `z` and `z''` the block of the other rows. Let `z`
have an integral block ratio at every place of `O`: there `z'` is invertible and `z'' z'⁻¹` is
integral, and `≡ 0` at the chosen places (`j.isLeft`). If `A` has the components `z'⁻¹` at the
places of `O`, then the block datum takes the value `1` at `z A`, whose components there are
`(1, z'' z'⁻¹)ᵀ`. -/
lemma translatedBlockFn_eq_one_of_hasIntegralBlockRatio {A : Gf E r} {z : n × r → 𝔸f E}
    (hz : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z))
    (hA : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, (A.atPlace (O.placeAt j)).val =
      ((matrixAt (O.placeAt j) z).submatrix O.incl id)⁻¹) :
    O.translatedBlockFn A z = 1 := by
  -- The components `y j` of `z A` have upper block `1` and are integral matrices `u j`.
  let y (j) : Matrix n r (LocField (O.placeAt j)) :=
    matrixAt (O.placeAt j) z * ((matrixAt (O.placeAt j) z).submatrix O.incl id)⁻¹
  have h_top (j) : (y j).submatrix O.incl id = 1 := mul_nonsing_inv _ (hz j).isUnit_det
  have h_int (j) (a : n) (b : r) : y j a b ∈ LocInt (O.placeAt j) := by
    obtain ⟨c, rfl⟩ | ha := Classical.em (a ∈ Set.range O.incl)
    · have h_entry : y j (O.incl c) b = if c = b then 1 else 0 := congrFun₂ (h_top j) c b
      simp [h_entry, ite_mem]
    · exact (hz j).valuation_le_one a ha b
  let u (j) : Matrix n r (LocInt (O.placeAt j)) := .of fun a b ↦ ⟨y j a b, h_int j a b⟩
  have hu (j) : matrixAt (O.placeAt j) (matrixToVec (vecToMatrix z * (A : Matrix r r (𝔸f E)))) =
      (u j).map (LocInt (O.placeAt j)).subtype := by
    rw [matrixAt_mul, hA j]
    rfl
  have h_res_top (j) : ((u j).map (residue _)).submatrix O.incl id = 1 := by
    have h_one : (u j).submatrix O.incl id = 1 :=
      Matrix.map_injective (LocInt (O.placeAt j)).subtype_injective ((h_top j).trans (by simp))
    simp [submatrix_map, h_one]
  -- At a chosen place the lower block is `≡ 0`, so the reduction is `(1, 0)ᵀ`.
  have h_low (i) (a : n) (ha : a ∉ Set.range O.incl) (b : r) :
      (u (.inl i)).map (residue _) a b = 0 := by
    rw [Matrix.map_apply, ← residueOrZero_coe, residueOrZero_eq_zero]
    exact ((hz (.inl i)).valuation_lt_one rfl a ha b).ne
  have h_chosen (i) : (u (.inl i)).map (residue _) = inclMatrix (ResField _) O.incl := by
    rw [(eq_inclMatrix_mul_iff O.incl).2 (h_low i), h_res_top]
    exact Matrix.mul_one _
  rw [translatedBlockFn, residueDatum_of_eq_map _ u hu, residueBlockDatum, ite_eq_left h_chosen]
  exact prod_eq_one fun i _ ↦ by rw [h_res_top, det_one, map_one]

/-- Let `π` be a representation of `Gf E n`, the unitary group in `n` variables over the finite
adeles, and `y` a vector on which the group `O.levelGroup` acts by `O.levelChar`. Let `k` be in the
maximal level `stdLevel E n`, and let its reductions `τ_w` at the places of `O` be block triangular
with first block `s_w`: with `e = (1, 0)ᵀ = inclMatrix _ O.incl`, they are upper triangular at the
chosen places, `τ_w e = e s_w`, and lower triangular at `Q`, `τ_wᵀ e = e s_wᵀ`. Then
`π(k) y = χ(s)⁻¹ s̄ y`. Here the product `χ(s) = ∏ χ_w(det s_w)` is over both families, and `s̄` is
the part of `s` at the chosen places, which `O.chosenGLRep π` lets act by `∏ χ_w(det s_w)` times `π`
of a lift of `diag(s_w, 1)`. -/
lemma smul_chosenGLRep_eq_apply_of_triangular {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (Gf E n) V} (y : levelSpace π O.levelGroup O.levelChar) (k : stdLevel E n)
    (s : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL r (ResField (O.placeAt j)))
    (h_upper : ∀ i : O.ChosenIndex, (stdLevel.reduceAt (O.placeAt (.inl i)) k).val *
      inclMatrix (ResField (O.placeAt (.inl i))) O.incl =
        inclMatrix (ResField (O.placeAt (.inl i))) O.incl * (s (.inl i)).val)
    (h_lower : ∀ i : O.TwistIndex, (stdLevel.reduceAt (O.placeAt (.inr i)) k).valᵀ *
      inclMatrix (ResField (O.placeAt (.inr i))) O.incl =
        inclMatrix (ResField (O.placeAt (.inr i))) O.incl * (s (.inr i)).valᵀ) :
    (∏ j : O.ChosenIndex ⊕ O.TwistIndex, (O.tamePart (O.placeAt j))⁻¹ (s j).val.det) •
      (O.chosenGLRep π (fun i : O.ChosenIndex ↦ s (.inl i)) y).val = π k y := by
  -- Let `τ` be the family of reductions of `k`, and let `σ` be `diag (s j, 1)` at the chosen
  -- places and `1` at `Q`. Then `σ⁻¹ * τ` lies in the level, so for the lift `k₀` of `σ` the
  -- element `k₀⁻¹ * k` acts on `y` by the level character.
  let τ : ∀ j, GL n (ResField (O.placeAt j)) := reduceFamily O.placeAt k
  let σ : ∀ j, GL n (ResField (O.placeAt j)) :=
    firstBlockHom O.toLevelPlaces O.incl fun i ↦ s (.inl i)
  have h_twist (i : O.TwistIndex) : (σ⁻¹ * τ) (.inr i) = τ (.inr i) := by
    rw [Pi.mul_apply, Pi.inv_apply, show σ (.inr i) = 1 from rfl, inv_one, one_mul]
  have h_level : σ⁻¹ * τ ∈ descentResidueLevel O.toLevelPlaces O.incl := by
    rintro (i | i) -
    · -- At a chosen place both `τ` and `σ` send `(1, 0)ᵀ` to its product with `s`.
      let e : Matrix n r (ResField (O.placeAt (.inl i))) := inclMatrix _ O.incl
      have h_eq : (τ (.inl i)).val * e = (σ (.inl i)).val * e :=
        (h_upper i).trans (extendGL_mul_inclMatrix O.incl (s (.inl i))).symm
      have h_fix : (σ (.inl i))⁻¹.val * (τ (.inl i)).val * e = e := by
        rw [Matrix.mul_assoc, h_eq, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      exact mem_stabilizer_col_iff.2 h_fix
    · rw [h_twist]
      exact (mem_rangeParabolic_iff O.incl).2 fun a b hb ↦
        apply_eq_zero_of_transpose_mul_inclMatrix (h_lower i) a hb
  let k₀ : stdLevel E n := liftResidue σ
  let c : ℂ := ∏ i : O.TwistIndex, (O.tamePart (O.placeAt (.inr i)))⁻¹ (s (.inr i)).val.det
  have h_char : O.residueLevelChar ⟨σ⁻¹ * τ, h_level⟩ = c := by
    refine prod_congr rfl fun i _ ↦ ?_
    have h_first : (τ (.inr i)).val.submatrix O.incl O.incl = (s (.inr i)).val :=
      submatrix_eq_of_transpose_mul_inclMatrix (h_lower i)
    change (O.tamePart (O.placeAt (.inr i)))⁻¹
      (((σ⁻¹ * τ) (.inr i)).val.submatrix O.incl O.incl).det = _
    rw [h_twist, h_first]
  have h_act : π (k₀⁻¹ * k).val y = O.residueLevelChar ⟨σ⁻¹ * τ, h_level⟩ • y.val :=
    levelSpace_levelOf_apply y.prop _ _ (by simp [k₀, τ, reduceFamily_liftResidue])
  -- The factors at the chosen places cancel the scalar `d` in the definition of `chosenGLRep`.
  let d : ℂ := ∏ i : O.ChosenIndex, O.tamePart (O.placeAt (.inl i)) (s (.inl i)).val.det
  have h_rep : (O.chosenGLRep π (fun i ↦ s (.inl i)) y).val = d • π k₀ y := rfl
  have h_cancel : (∏ j, (O.tamePart (O.placeAt j))⁻¹ (s j).val.det) * d = c := by
    rw [Fintype.prod_sum_type, mul_right_comm, ← prod_mul_distrib, prod_eq_one, one_mul]
    intro i _
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (s (.inl i)).det_ne_zero.isUnit]
  calc _ = c • π k₀ y := by rw [h_rep, smul_smul, h_cancel]
    _ = π k₀ (π (k₀⁻¹ * k).val y) := by rw [h_act, h_char, map_smul]
    _ = π k y := by simp

/-- The complex conjugate of the matrix coefficient `algFormCoeff 1 u y` of a form `y` on `V`, for a
linear functional `u` on the weight space, is automorphic on `U(V)`. -/
lemma isAutomorphic_star_algFormCoeff (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ) (y : O.FormV) :
    (stdSpace E n).IsAutomorphic (star (algFormCoeff 1 u y.val)) :=
  (isAutomorphic_algFormCoeff y.val).conj

variable [WeilData E] (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
  (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs)

/-- The conjugate of the value at `g` of the descent of the matrix coefficient `u` of a form `y` by
the datum `v_P ⊗ Ψ ⊗ vac`, where `v_P` is the Fock vector of the polynomial `P`. It is linear in
`Ψ` and conjugate linear in `y`; below it is written `B(Ψ, y)`. -/
def descentPairing : ((n × r → 𝔸f E) → ℂ) →ₗ[ℂ] O.FormV →ₗ⋆[ℂ] ℂ :=
  let datum : ((n × r → 𝔸f E) → ℂ) →ₗ[ℂ] 𝒮 (O.W.hom (stdSpace E n)) :=
    ((O.W.hom (stdSpace E n)).integrated (polyVector (realSigns E (homSigns O.signs 1)) P) ∘L
      .apply ℂ (𝒮 (O.W.hom (stdSpace E n))) (vacElem (O.W.hom (stdSpace E n)))).toLinearMap ∘ₗ
      schrodingerOp (O.W.hom (stdSpace E n)) O.places
  let coeff : O.FormV →ₗ⋆[ℂ] (stdSpace E n).rapidFunctions.toSubmodule :=
    .codRestrict (stdSpace E n).rapidFunctions.toSubmodule
      ((starLinearEquiv ℂ).toLinearMap ∘ₛₗ (algFormCoeff 1 u).domRestrict _)
      fun y : O.FormV ↦ (isAutomorphic_star_algFormCoeff u y).mem_rapidFunctions fun _ _ ↦ rfl
  (((pairThetaKer O.W (stdSpace E n) O.charW 1).swap.liftBilin ∘ₗ datum).compr₂ (.proj g)).compl₂
    coeff

/-- The pairing `B(Ψ, y)` is the value at `g` of the theta lift from `U(V)` to `U(W)`, with datum
`v_P ⊗ Ψ ⊗ vac`, of the conjugate of the matrix coefficient `u` of `y`. -/
lemma descentPairing_apply (Ψ : (n × r → 𝔸f E) → ℂ) (y : O.FormV) :
    descentPairing u P g Ψ y = lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
      (integrated (O.W.hom (stdSpace E n)) (polyVector (realSigns E (homSigns O.signs 1)) P)
        (schrodingerOp (O.W.hom (stdSpace E n)) O.places Ψ (vacElem (O.W.hom (stdSpace E n)))))
      (star (algFormCoeff 1 u y.val)) g := rfl

/-- The descent to `W` of the matrix coefficient `u` of the form `y` by the datum
`v_P ⊗ Ψ_bl ⊗ vac` vanishes, where `Ψ_bl ⊗ vac` is the block datum `O.blockDatum`. -/
def BlockDescentVanishes (y : O.FormV) : Prop :=
  lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
    (integrated (O.W.hom (stdSpace E n)) (polyVector (realSigns E (homSigns O.signs 1)) P)
      O.blockDatum.val) (star (algFormCoeff 1 u y.val)) = 0

omit [WeilData E] [DecidableEq n] in
/-- No place of the descent pair `O` is the conjugate of itself or of another place of `O`. -/
lemma isConjDisjoint_places : O.places.IsConjDisjoint := by
  grind [O.apart.star_ne]

/-- Let `O` be a descent pair with spaces `W` and `V`, and `O.FormV` the forms on `V` of weight
`(O.columnCount, O.detExp)` and of the level of `O`. For a linear functional `u` on the values of
these forms, a polynomial `P` and an adelic point `g` of `U(W)`, let
`B(Ψ, y) = descentPairing u P g Ψ y`. It is the conjugate of the value at `g` of the descent of the
matrix coefficient `u` of `y` by a datum: the Fock vector of `P` at infinity, `Ψ` at the places
`O.places`, and the vacuum elsewhere. Let `k` be in the maximal level `stdLevel E n`, let `Ψ` be
Schwartz–Bruhat at `O.places`, and let `y'` be the right translate of `y` by `k` (the action
`algFormRep`). Then `B(Ψ(k⁻¹ ·), y') = B(Ψ, y)`. -/
lemma descentPairing_translate (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs) (k : stdLevel E n)
    (Ψ : (n × r → 𝔸f E) → ℂ) [IsSchwartzBruhat O.places Ψ] {y y' : O.FormV}
    (h_translate : y'.val = algFormRep O.columnCount O.detExp k y.val) :
    descentPairing u P g (fun x : n × r → 𝔸f E ↦ Ψ (leftMul E r n k.val⁻¹ x)) y' =
      descentPairing u P g Ψ y := by
  -- The lift is equivariant under `k`, which moves `Ψ` and fixes `v_P` and the vacuum. The element
  -- `((1, 1), 1, k)` of `U(W) × U(V)` is `k` at the finite places of `U(V)` and `1` elsewhere.
  let K := (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
  let v : fockSpace (realSigns E (homSigns O.signs 1)) := polyVector _ P
  let vac : 𝒮 (O.W.hom (stdSpace E n)) := vacElem _
  have h_form : star (algFormCoeff 1 u y'.val) =
      fun x ↦ star (algFormCoeff 1 u y.val) (x * (1, k.val)) :=
    funext fun x ↦ by simp [h_translate, algFormCoeff_algFormRep]
  have h_vac : pairWeil O.W (stdSpace E n) O.charW 1 ((1, 1), 1, k.val) vac = vac := by
    rw [pairWeil_eq_smul_of_projOn_eq ⊤ (by simp [vac]) (one_mem _) (by simp)]
    simp
  have h_datum : K.ω ((1, k.val), 1) (integrated _ v (schrodingerOp _ O.places Ψ vac)) =
      integrated _ v (schrodingerOp _ O.places (fun x ↦ Ψ (leftMul E r n k.val⁻¹ x)) vac) := by
    change pairWeil O.W (stdSpace E n) O.charW 1 ((1, 1), 1, k.val) _ = _
    rw [pairWeil_integrated_fin, pairWeil_schrodingerOp_of_mem isConjDisjoint_places (one_mem _)
      k.prop,
      h_vac]
    simp [leftMul_apply]
  rw [descentPairing_apply, descentPairing_apply, h_form, ← h_datum,
    ← K.lift_equivariant (isAutomorphic_star_algFormCoeff u y), mul_one]

/-- The rule `B(c Ψ(h⁻¹ ·), y) = B(Ψ, y)` for the pairing `B = descentPairing u P g` and `h` in the
level group. Here `c` is the conjugate of the level character at `h`, and `O.levelTranslate h Ψ` is
the function `c Ψ(h⁻¹ ·)`. -/
lemma descentPairing_levelTranslate (h : O.levelGroup) (Ψ : (n × r → 𝔸f E) → ℂ)
    [IsSchwartzBruhat O.places Ψ] (y : O.FormV) :
    descentPairing u P g (O.levelTranslate h Ψ) y = descentPairing u P g Ψ y := by
  let Ψ' (x : n × r → 𝔸f E) : ℂ := Ψ (leftMul E r n h.val⁻¹ x)
  let k : stdLevel E n := ⟨h, levelOf_le_stdLevel h.prop⟩
  have h_level : (O.levelChar h • y).val = algFormRep O.columnCount O.detExp k y.val :=
    (y.prop h).symm
  calc _ = descentPairing u P g (star (O.levelChar h) • Ψ') y := rfl
    _ = descentPairing u P g Ψ' (O.levelChar h • y) := by simp
    _ = descentPairing u P g Ψ y := descentPairing_translate u P g k Ψ h_level

/-- The block datum `O.blockDatum` is the vector `Ψ_bl ⊗ vac` with the function
`Ψ_bl = residueDatum O.placeAt O.residueBlockDatum` at the places of `O` and the vacuum
elsewhere. -/
lemma blockDatum_val :
    O.blockDatum.val = schrodingerOp (O.W.hom (stdSpace E n)) O.places
      (residueDatum O.placeAt O.residueBlockDatum) (vacElem (O.W.hom (stdSpace E n))) := by
  have h_places : (O.levelModulus 2).places = O.places := places_levelModulus
  rw [← liftFn_eq_residueDatum h_places, ← h_places]
  rfl

/-- Let `O` be a descent pair, `W = O.W` its hermitian space of rank `r` and `V = stdSpace E n` the
standard space of rank `n`. The group `U(W) × U(V)` acts by the Weil representation `pairWeil`,
twisted by the character `O.charW` of `U(1)`, on data on `Hom(W, V)`; the argument `((1, A), 1, 1)`
is the finite adelic point `A` of `U(W)`. The block datum `O.blockDatum` is `Ψ_bl ⊗ vac`, that is
`schrodingerOp` of a function `Ψ_bl` of the components at the places of `O` applied to the vacuum
`vacElem`. If `A` is `1` away from these places and their conjugates, it sends `Ψ_bl ⊗ vac` to a
nonzero multiple of `Ψ_bl(· A) ⊗ vac`, with `Ψ_bl(· A) = O.translatedBlockFn A`. -/
lemma exists_pairWeil_blockDatum_eq_smul {A : Gf E r} (hA : A ∈ supportedOn r O.places) :
    ∃ c : ℂ, c ≠ 0 ∧ pairWeil O.W (stdSpace E n) O.charW 1 ((1, A), 1, 1) O.blockDatum.val =
      c • schrodingerOp (O.W.hom (stdSpace E n)) O.places (O.translatedBlockFn A)
        (vacElem (O.W.hom (stdSpace E n))) := by
  have := isSchwartzBruhat_residueDatum_residueBlockDatum (O := O)
  -- The multiple is a character value at `det A` times a power of the idele norm of `det A`.
  refine ⟨(((1 : AutChar E).spaceChar (Fintype.card n)).val (detOn O.places A.val) : ℂ)⁻¹ *
    √(ideleAbs (detOn O.places A.val)) ^ Fintype.card n, by simp, ?_⟩
  rw [blockDatum_val, pairWeil_schrodingerOp_of_mem_supportedOn isConjDisjoint_places hA
    (one_mem _)]
  unfold translatedBlockFn
  simp

/-- Let `O` be a descent pair with spaces `W` (rank `r`) and `V` (rank `n`), `u` a linear functional
on the values of the forms on `V`, `P` a polynomial with Fock vector `v_P`, and `g` an adelic point
of `U(W)`. For a form `y` on `V`, the number `B(Ψ, y) = descentPairing u P g Ψ y` is the value at
`g` of the theta lift to `U(W)`, with datum `v_P ⊗ Ψ ⊗ vac` (`vac` is the vacuum), of the conjugate
of the matrix coefficient `algFormCoeff 1 u y`. The function `Ψ_bl` of `O.blockDatum = Ψ_bl ⊗ vac`
is supported on the matrices that are integral at the places of `O` and, at the chosen places,
`≡ (1, 0)ᵀ` (rows `O.incl` the identity, other rows zero). There it is
`∏_{w ∈ Q} χ_w(det x' mod w)`, for `Q` the other places of `O`, `χ_w = O.tamePart w` and `x'` the
rows `O.incl`. Suppose that the lift for `Ψ = Ψ_bl` is zero at all points, and that the finite
adelic point `A` of `U(W)` is `1` away from the places of `O` and their conjugates. Then
`B(Ψ_bl(· A), y) = 0`. -/
lemma descentPairing_translatedBlockFn_eq_zero (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs) {y : O.FormV}
    (h_datum : BlockDescentVanishes u P y) {A : Gf E r} (hA : A ∈ supportedOn r O.places) :
    descentPairing u P g (O.translatedBlockFn A) y = 0 := by
  -- The descent by the block datum at `g A` is a nonzero multiple of `B(Ψ_bl(· A), y)`.
  let K := (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
  let v : fockSpace (realSigns E (homSigns O.signs 1)) := polyVector _ P
  let Y : G E (1 : n → ℤˣ) → ℂ := star (algFormCoeff 1 u y.val)
  obtain ⟨c, hc, h_move⟩ := exists_pairWeil_blockDatum_eq_smul hA
  obtain ⟨L, hL⟩ : ∃ L : G E O.signs → 𝒮 (O.W.hom (stdSpace E n)) →L[ℂ] ℂ,
      ∀ φ h, lift K φ Y h = L h φ :=
    K.exists_clm_lift ((isAutomorphic_star_algFormCoeff u y).mem_rapidFunctions fun _ _ ↦ rfl)
  have h_act : K.ω (1, (1, A)) (integrated _ v O.blockDatum.val) =
      c • integrated _ v (schrodingerOp _ O.places (O.translatedBlockFn A) (vacElem _)) := by
    change pairWeil O.W (stdSpace E n) O.charW 1 ((1, A), 1, 1) _ = _
    rw [pairWeil_integrated_fin, h_move, map_smul]
  refine (mul_eq_zero_iff_left hc).1 ?_
  calc c * descentPairing u P g (O.translatedBlockFn A) y
      = lift K (K.ω (1, (1, A)) (integrated _ v O.blockDatum.val)) Y g := by
        rw [h_act, descentPairing_apply, hL, hL, map_smul, smul_eq_mul]
    _ = lift K (integrated _ v O.blockDatum.val) Y (g * (1, A)) := by rw [lift_mul_right]
    _ = 0 := congrFun h_datum _

omit [WeilData E] in
/-- If `Ψ` is Schwartz–Bruhat at the places of `O`, its translates under the level group read only
the components at these places; `idem O.places • x` is the part of `x` at these places. -/
lemma levelTranslate_idem_smul (h : O.levelGroup) (Ψ : (n × r → 𝔸f E) → ℂ)
    [IsSchwartzBruhat O.places Ψ] (x : n × r → 𝔸f E) :
    O.levelTranslate h Ψ (idem O.places • x) = O.levelTranslate h Ψ x := by
  rw [levelTranslate_apply, levelTranslate_apply, map_smul, IsSchwartzBruhat.idem_smul (Ψ := Ψ)]

/-- **Points with an integral block ratio at every place.** Let `u` be a linear functional on the
values of the forms on `V`, `P` a polynomial with Fock vector `v_P`, and `g` an adelic point of
`U(W)`, for a descent pair `O` with spaces `W` and `V`. For a form `y`, let
`B(Ψ, y) = descentPairing u P g Ψ y` be the value at `g` of the descent of the conjugate of the
matrix coefficient `u` of `y` by the datum `v_P ⊗ Ψ ⊗ vac`. Suppose that this descent vanishes for
the block datum `Ψ_bl ⊗ vac`. Let `z` have an integral block ratio at every place of `O`: the block
`z'` of the rows `O.incl` is invertible, and for the other rows `z''` the matrix `z'' z'⁻¹` is
integral, and `≡ 0` at the chosen places. Then `B(1_C, y) = 0` for large `i`, where `1_C` is the
indicator of the class `C` of `z` modulo `i!` at the places of `O` and `factorialIdele E i` is the
number `i!` as a finite idele. -/
lemma eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio
    (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs) {y : O.FormV}
    (h_datum : BlockDescentVanishes u P y) {z : n × r → 𝔸f E}
    (hz : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z)) :
    ∀ᶠ i : ℕ in atTop,
      descentPairing u P g (cosetIndicator O.places (factorialIdele E i) z) y = 0 := by
  -- Let `A` be `z'⁻¹` as a point of `U(W)`, and `Ψ₀ = Ψ_bl(· A)`. The mean `Ψ₁` of the translates
  -- of `1_C` has `B(Ψ₁, y) = B(1_C, y)` and is a multiple of `Ψ₀`, and `B(Ψ₀, y) = 0`.
  obtain ⟨A, hA_on, hA⟩ : ∃ A ∈ supportedOn r O.places, ∀ j,
      A.atPlace (O.placeAt j) = (GeneralLinearGroup.mk'' _ (hz j).isUnit_det)⁻¹ :=
    exists_atPlace_eq _
  have h_one : O.translatedBlockFn A z = 1 :=
    translatedBlockFn_eq_one_of_hasIntegralBlockRatio hz fun j ↦ by simp [hA j]
  filter_upwards [IsSchwartzBruhat.eventually_const (S := O.places) (O.translatedBlockFn A) z]
    with i h_const
  let C : (n × r → 𝔸f E) → ℂ := cosetIndicator O.places (factorialIdele E i) z
  obtain ⟨Ψ₁, h_inv, h_mean⟩ : ∃ Ψ₁, (∀ h, O.levelTranslate h Ψ₁ = Ψ₁) ∧
      ∀ (L : _ →ₗ[ℂ] ℂ) (c : ℂ), (∀ h, L (O.levelTranslate h C) = c) → L Ψ₁ = c :=
    exists_fixed_forall_linearMap_eq_of_finite O.levelTranslate (finite_range_levelTranslate i z)
  have h_pairing : descentPairing u P g Ψ₁ y = descentPairing u P g C y :=
    h_mean ((descentPairing u P g).flip y) _ fun h ↦ descentPairing_levelTranslate u P g h C y
  have h_idem (x : n × r → 𝔸f E) : Ψ₁ (idem O.places • x) = Ψ₁ x :=
    sub_eq_zero.1 <| h_mean (.proj (idem O.places • x) - .proj x) 0 fun h ↦
      sub_eq_zero.2 (levelTranslate_idem_smul h C x)
  -- The support of `Ψ₀` contains `C` and is stable under the level group, so it contains the
  -- support of `Ψ₁`.
  have h_supp (x : n × r → 𝔸f E) (hx : O.translatedBlockFn A x = 0) : Ψ₁ x = 0 := by
    refine h_mean (.proj x) 0 fun h ↦ ?_
    have h_zero : O.translatedBlockFn A (leftMul E r n h.val⁻¹ x) = 0 := by
      simpa [hx] using translatedBlockFn_leftMul A h⁻¹ x
    have h_out : leftMul E r n h.val⁻¹ x - z ∉ factorialBox (n × r) O.places i := fun h_mem ↦ by
      simpa [h_zero, h_one] using h_const _ h_mem
    simp only [LinearMap.proj_apply, levelTranslate_apply, C, cosetIndicator_factorialIdele,
      ite_eq_right h_out, mul_zero]
  rw [← h_pairing, eq_smul_translatedBlockFn h_one h_idem h_inv h_supp, map_smul,
    LinearMap.smul_apply, descentPairing_translatedBlockFn_eq_zero u P g h_datum hA_on, smul_zero]

/-- The form `χ(s)⁻¹ s̄ y` for blocks `s` at the chosen places and the places of `Q`, where
`χ(s) = ∏ χ_w(det s_w)` over all these places and `s̄` is the part of `s` at the chosen places. -/
def blockAction (O : DescentPair E r n)
    (s : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL r (ResField (O.placeAt j))) (y : O.FormV) :
    O.FormV :=
  (∏ j : O.ChosenIndex ⊕ O.TwistIndex, (O.tamePart (O.placeAt j))⁻¹ (s j).val.det) •
    O.formAction (fun i : O.ChosenIndex ↦ s (Sum.inl i)) y

/-- The hyperplane sums annihilate the form `y`: for rows `λ_w` at the chosen places `w`, not all
zero, the product of the sums `∑ χ_w(det s)⁻¹ s` over the invertible `s = 1 + v λ_w` kills `y`. -/
def HyperplaneSumsAnnihilate (O : DescentPair E r n) [DecidableEq O.ChosenIndex] (y : O.FormV) :
    Prop :=
  ∀ (i : O.ChosenIndex) (l : ∀ j : O.ChosenIndex, r → ResField (O.chosenPlace j)),
    l i ≠ 0 → O.formAction.asAlgebraHom
      (piTensorElem fun j : O.ChosenIndex ↦ hyperplaneSum (O.tamePart (O.chosenPlace j)) (l j)) y =
        0

variable [DecidableEq O.ChosenIndex]
section

omit [WeilData E]

/-- A descent pair `O` has two families of split places, the chosen places and a set `Q`, residue
characters `χ_w = O.tamePart w`, and a space `O.FormV` of forms on its space `V` of rank `n` with a
fixed weight and level. For a row `λ` over the residue field `k_w` of a chosen place `w`, the
hyperplane sum is `∑ χ_w(det s)⁻¹ s` over the group `hyperplaneGroup λ` of the invertible matrices
`s = 1 + v λ`, with `v` any column. The group `∏_w GL_r(k_w)` acts on these forms by
`O.formAction`: `(s_w)` acts as `∏_w χ_w(det s_w)` times right translation by an element of the
maximal level whose reductions are `diag(s_w, 1)` at the chosen places and `1` at `Q`. Suppose that
the product of the hyperplane sums of rows `λ_w`, not all zero, always kills `y`. Then the
hyperplane sum of `l ≠ 0` at the place of index `i` alone kills `y`. -/
lemma sum_formAction_mulSingle_eq_zero {y : O.FormV} (h_sums : O.HyperplaneSumsAnnihilate y)
    (i : O.ChosenIndex) {l : r → ResField (O.chosenPlace i)} (hl : l ≠ 0) :
    ∑ s : hyperplaneGroup l,
      (O.tamePart (O.chosenPlace i))⁻¹ s.val.val.det • O.formAction (Pi.mulSingle i s.val) y =
        0 := by
  -- Take the row `l` at the place `O.chosenPlace i` and the zero row, whose hyperplane sum is `1`,
  -- at the other chosen places.
  let rows : ∀ j : O.ChosenIndex, r → ResField (O.chosenPlace j) := Pi.single i l
  have h_family : (fun j ↦ hyperplaneSum (O.tamePart (O.chosenPlace j)) (rows j)) =
      Pi.mulSingle i (hyperplaneSum (O.tamePart (O.chosenPlace i)) l) := by
    ext1 j
    obtain rfl | hj := eq_or_ne j i <;> simp [rows, hyperplaneSum_zero, *]
  have h_sum : O.formAction.asAlgebraHom
      (piTensorElem fun j ↦ hyperplaneSum (O.tamePart (O.chosenPlace j)) (rows j)) y = 0 :=
    h_sums i rows (by simpa [rows] using hl)
  rwa [h_family, asAlgebraHom_piTensorElem_mulSingle, asAlgebraHom_hyperplaneSum] at h_sum

/-- For a block `s` at the single place `O.placeAt j` of index `j`, `O.blockAction` sends `y` to
`χ_w(det s)⁻¹` times `O.formAction` of the chosen-place part of `Pi.mulSingle j s` applied to `y`,
where `χ_w = O.tamePart (O.placeAt j)`. -/
lemma blockAction_mulSingle [DecidableEq O.TwistIndex] (j : O.ChosenIndex ⊕ O.TwistIndex)
    (s : GL r (ResField (O.placeAt j))) (y : O.FormV) :
    O.blockAction (Pi.mulSingle j s) y = (O.tamePart (O.placeAt j))⁻¹ s.val.det •
      O.formAction (fun i : O.ChosenIndex ↦
        Pi.mulSingle (M := fun j' : O.ChosenIndex ⊕ O.TwistIndex ↦ GL r (ResField (O.placeAt j')))
          j s (Sum.inl i)) y := by
  rw [blockAction, Fintype.prod_eq_single j fun i hi ↦ by simp [Pi.mulSingle_eq_of_ne hi],
    Pi.mulSingle_eq_same]

/-- Let `w = O.placeAt (.inl i)` be the chosen place of index `i`, and `s` in `GL_r` of its residue
field. Then `O.blockAction` of the block `s` at `w` (and `1` elsewhere) on the form `y` is
`χ_w(det s)⁻¹` times `O.formAction` of `s` at `w` on `y`. -/
lemma blockAction_mulSingle_inl [DecidableEq O.TwistIndex] (i : O.ChosenIndex)
    (s : GL r (ResField (O.placeAt (.inl i)))) (y : O.FormV) :
    O.blockAction (Pi.mulSingle (.inl i) s) y =
      (O.tamePart (O.placeAt (.inl i)))⁻¹ s.val.det • O.formAction (Pi.mulSingle i s) y := by
  -- `Pi.mulSingle` is an update of `1`, and updates commute with restriction along `Sum.inl`.
  have h_part : (fun i' : O.ChosenIndex ↦ Pi.mulSingle
      (M := fun j ↦ GL r (ResField (O.placeAt j))) (.inl i) s (.inl i')) = Pi.mulSingle i s :=
    Function.update_comp_eq_of_injective' (β := fun j ↦ GL r (ResField (O.placeAt j))) 1
      Sum.inl_injective i s
  rw [blockAction_mulSingle, h_part]
  rfl

/-- For a block `s` at the place `O.placeAt (.inr i)` of `Q` and the identity at the other places,
`O.blockAction` sends `y` to `(O.tamePart (O.placeAt (.inr i)))⁻¹ (det s) • y`. -/
lemma blockAction_mulSingle_inr [DecidableEq O.TwistIndex] (i : O.TwistIndex)
    (s : GL r (ResField (O.placeAt (.inr i)))) (y : O.FormV) :
    O.blockAction (Pi.mulSingle (.inr i) s) y = (O.tamePart (O.placeAt (.inr i)))⁻¹ s.val.det •
      y := by
  have h_one : (fun i' : O.ChosenIndex ↦ Pi.mulSingle
      (M := fun j ↦ GL r (ResField (O.placeAt j))) (.inr i) s (.inl i')) = (1 : O.ChosenGL r) :=
    funext fun _ ↦ Pi.mulSingle_eq_of_ne Sum.inl_ne_inr _
  rw [blockAction_mulSingle, h_one, map_one, Module.End.one_apply]

/-- Assume `χ_w ≠ 1` for `w ∈ Q`. Assume also `O.HyperplaneSumsAnnihilate y`: for rows `λ_w` at the
chosen places, not all zero, the product of the sums `∑ χ_w(det s)⁻¹ s` kills `y`, with
`s = 1 + v λ_w` invertible and `v` any column. Then at `w = O.placeAt j` and for a row `l ≠ 0`, the
sum of `O.blockAction s y = χ_w(det s)⁻¹ s̄ y` over `s` in `hyperplaneGroup l` is zero. Here `s̄` is
`s` at a chosen place and `1` at a place of `Q`. -/
lemma sum_blockAction_eq_zero {y : O.FormV} [DecidableEq O.TwistIndex]
    (hQ : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    (h_sums : O.HyperplaneSumsAnnihilate y) (j : O.ChosenIndex ⊕ O.TwistIndex)
    {l : r → ResField (O.placeAt j)} (hl : l ≠ 0) :
    ∑ s : hyperplaneGroup l, O.blockAction (Pi.mulSingle j s.val) y = 0 := by
  obtain i | i := j
  · simp_rw [blockAction_mulSingle_inl]
    exact sum_formAction_mulSingle_eq_zero h_sums i hl
  · -- At a place of `Q` a character sum remains.
    have hχ : O.tamePart (O.placeAt (.inr i)) ≠ 1 := hQ i
    simp_rw [blockAction_mulSingle_inr]
    rw [← sum_smul, sum_inv_det_hyperplaneGroup_eq_zero hχ hl, zero_smul]

/-- Let `l` be an annihilating row for `z` at the place `w` of index `j`: an integral row with
`l z = 0` at `w` whose part `λ`, the entries indexed by `O.incl`, is not `≡ 0`, and whose other
entries are `≡ 0` if `w ∈ Q`. Let `s = 1 + v λ` be invertible over the residue field, for some
column `v`. Then there is an element `h` of the maximal level `stdLevel E n` such that `h z` and `z`
have the same components at the places of `O` and right translation of `y` by `h` gives the form
`O.blockAction s y = χ_w(det s)⁻¹ s̄ y` of `s` at `w`. Here `s̄` is `s`, acting by `O.formAction`,
if `w` is a chosen place, and is `1` if `w ∈ Q`. -/
lemma exists_leftMul_eq_and_blockAction_eq [DecidableEq O.TwistIndex] {z : n × r → 𝔸f E}
    {j : O.ChosenIndex ⊕ O.TwistIndex} {l : n → LocInt (O.placeAt j)}
    (hl : IsAnnihilatingRow O.incl j.isLeft (matrixAt (O.placeAt j) z) l)
    {s : GL r (ResField (O.placeAt j))}
    (hs : s ∈ hyperplaneGroup fun b : r ↦ residue (LocInt (O.placeAt j)) (l (O.incl b)))
    (y : O.FormV) :
    ∃ h : stdLevel E n, idem O.places • leftMul E r n h z = idem O.places • z ∧
      (O.blockAction (Pi.mulSingle j s) y).val = algFormRep O.columnCount O.detExp h y.val := by
  -- Lift the column `v`, and let `h` be the matrix `rowShear O.incl v l` at `w` and `1` at the
  -- other places of `O`.
  let res : LocInt (O.placeAt j) →+* ResField (O.placeAt j) := residue _
  obtain ⟨v₀, hs⟩ : ∃ v₀, s.val = 1 + vecMulVec v₀ ((res ∘ l) ∘ O.incl) := hs
  obtain ⟨v, rfl⟩ : ∃ v, res ∘ v = v₀ := residue_surjective.comp_left _
  have h_det : res (rowShear O.incl v l).det = s.val.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_rowShear, det_rowShear, hs]
  have h_unit : IsUnit (rowShear O.incl v l).det :=
    (isUnit_map_iff (residue _) _).1 (h_det.trans_ne s.det_ne_zero).isUnit
  let τ : ∀ i, GL n (LocInt (O.placeAt i)) := Pi.mulSingle j (.mk'' (rowShear O.incl v l) h_unit)
  obtain ⟨h, h_at⟩ := exists_stdLevel_atPlace_eq τ
  have h_red_self : (stdLevel.reduceAt (O.placeAt j) h).val = rowShear O.incl (res ∘ v)
    (res ∘ l) := by
    simp only [reduceAt_eq_of_atPlace (h_at j), τ, Pi.mulSingle_eq_same]
    exact map_rowShear O.incl res v l
  have h_red_ne {i : O.ChosenIndex ⊕ O.TwistIndex} (hi : i ≠ j) :
      stdLevel.reduceAt (O.placeAt i) h = 1 := by simp [reduceAt_eq_of_atPlace (h_at i), τ, hi]
  refine ⟨h, idem_smul_eq_of_matrixAt_eq fun i ↦ ?_,
    smul_chosenGLRep_eq_apply_of_triangular y h (Pi.mulSingle j s) (fun i ↦ ?_) fun i ↦ ?_⟩
  · -- The row `l` annihilates the component of `z` at `w`, so the shear fixes it.
    rw [matrixAt_leftMul, h_at]
    obtain rfl | hi := eq_or_ne i j
    · simp only [τ, Pi.mulSingle_eq_same]
      change (rowShear O.incl v l).map (LocInt _).subtype * matrixAt (O.placeAt i) z = _
      rw [map_rowShear]
      exact rowShear_mul_eq_self_of_vecMul_eq_zero O.incl hl.vecMul_eq_zero
    · simp [τ, hi]
  · -- The reduction of the shear is block upper triangular with first block `s`.
    obtain rfl | hi := eq_or_ne (Sum.inl i) j
    · rw [h_red_self, Pi.mulSingle_eq_same, hs, rowShear_mul_inclMatrix]
    · simp only [h_red_ne hi, Pi.mulSingle_eq_of_ne hi, Units.val_one, Matrix.one_mul,
        Matrix.mul_one]
  · -- At a place of `Q` the entries of `l` outside `O.incl` reduce to `0`, so the reduction of the
    -- shear is block lower triangular.
    obtain rfl | hi := eq_or_ne (Sum.inr i) j
    · rw [h_red_self, Pi.mulSingle_eq_same, hs]
      exact transpose_rowShear_mul_inclMatrix _ _ (hl.residue_eq_zero Bool.false_ne_true)
    · simp only [h_red_ne hi, Pi.mulSingle_eq_of_ne hi, Units.val_one, transpose_one,
        Matrix.one_mul, Matrix.mul_one]

end

/-- **Points without an integral block ratio.** Let `O` be a descent pair, with spaces `W` and `V`,
chosen places, a second set `Q` of places and residue characters `χ_w`, with `χ_w ≠ 1` for `w ∈ Q`.
Let the hyperplane sums annihilate the form `y` on `V`: for rows `λ_w` over the residue fields of
the chosen places, not all zero, the product of the sums `∑ χ_w(det s)⁻¹ s` over the invertible
`s = 1 + v λ_w` kills `y`. Suppose that at some place `w` of `O` the component of `z` has no
integral block ratio: it is false that its rows `O.incl` form an invertible block `z'` such that,
for the other rows `z''`, the matrix `z'' z'⁻¹` is integral, and `≡ 0` if `w` is chosen. Then
`B(1_C, y) = 0` for the class `C` of `z` modulo any idele `t` at the places of `O`. Here
`B(Ψ, y) = descentPairing u P g Ψ y` is the value at the adelic point `g` of `U(W)` of the theta
lift, by the datum `v_P ⊗ Ψ ⊗ vac`, of the conjugate of the matrix coefficient of `y` for the linear
functional `u`. -/
lemma descentPairing_eq_zero_of_not_hasIntegralBlockRatio {y : O.FormV}
    (hQ : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    (h_sums : O.HyperplaneSumsAnnihilate y) {z : n × r → 𝔸f E} {j : O.ChosenIndex ⊕ O.TwistIndex}
    (hz : ¬HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z)) (t : (𝔸f E)ˣ) :
    descentPairing u P g (cosetIndicator O.places t z) y = 0 := by
  classical
  obtain ⟨l, hl⟩ := exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio hz
  let l₀ (b : r) : ResField (O.placeAt j) := residue _ (l (O.incl b))
  let B : O.FormV →ₗ⋆[ℂ] ℂ := descentPairing u P g (cosetIndicator O.places t z)
  -- For each `s = 1 + v λ` some element `h` of the maximal level preserves the class of `z` and
  -- acts on `y` through `s`. So each term of the vanishing sum over `s` pairs as `y` does.
  have h_term (s : hyperplaneGroup l₀) : B (O.blockAction (Pi.mulSingle j s.val) y) = B y := by
    obtain ⟨h, h_fix, h_act⟩ := exists_leftMul_eq_and_blockAction_eq hl s.prop y
    simpa only [cosetIndicator_leftMul_inv_of_fixed t h_fix] using
      descentPairing_translate u P g h (cosetIndicator O.places t z) h_act
  refine (smul_eq_zero_iff_right (Fintype.card_ne_zero (α := hyperplaneGroup l₀))).1 ?_
  calc Fintype.card (hyperplaneGroup l₀) • B y
      = ∑ s : hyperplaneGroup l₀, B (O.blockAction (Pi.mulSingle j s.val) y) := by simp [h_term]
    _ = 0 := by rw [← map_sum, sum_blockAction_eq_zero hQ h_sums j hl.residue_ne_zero, map_zero]

/-- **The bottom of the tower.** Let `O` be a descent pair: spaces `W = O.W` and `V = stdSpace E n`
of ranks `r` and `n`, two families of split places and residue characters `χ_w = O.tamePart w`. Let
`y` be a form on `V` and `u` a linear functional on its values. Assume that `χ_w` is nontrivial for
`w ∈ Q`, and that the hyperplane sums annihilate `y`: for rows `λ_w` at the chosen places, not all
zero, the product of the sums `∑ χ_w(det s)⁻¹ s` over the invertible `s = 1 + v λ_w`, with `v` any
column, kills `y`. Assume that the descents of the conjugate of the matrix coefficient
`algFormCoeff 1 u y` by the data `v_P ⊗ Ψ_bl ⊗ vac` vanish for all polynomials `P`. Then its
descents, for the character `O.charW` of `U(1)` attached to `W`, vanish for all data that are the
vacuum at the finite places other than the chosen places, the places of `Q` and their conjugates. -/
theorem descentsVanish_of_hyperplaneSumsAnnihilate {y : O.FormV}
    (hQ : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    (h_sums : O.HyperplaneSumsAnnihilate y)
    (h_datum : ∀ P : MvPolynomial (InfinitePlace E × n × r) ℂ, BlockDescentVanishes u P y) :
    DescentsVanish O.W (stdSpace E n) O.charW O.places.conjClosureᶜ
      (star (algFormCoeff 1 u y.val)) := by
  -- It suffices to treat the data `v_P ⊗ Ψ ⊗ vac`, and then the small classes around each `z`.
  refine .of_schrodingerOp isConjDisjoint_places (isAutomorphic_star_algFormCoeff u y)
    fun P Ψ hΨ ↦ funext fun g ↦ ?_
  suffices h_small : ∀ z : n × r → 𝔸f E, ∀ᶠ i : ℕ in atTop,
      descentPairing u P g (cosetIndicator O.places (factorialIdele E i) z) y = 0 by
    change descentPairing u P g Ψ y = 0
    exact IsSchwartzBruhat.mem_of_eventually_coset (S := O.places) Ψ
      ((descentPairing u P g).flip y).ker h_small
  intro z
  by_cases! hz : ∀ j, HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z)
  · exact eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio u P g (h_datum P) hz
  · obtain ⟨j, hj⟩ := hz
    exact .of_forall fun i ↦ descentPairing_eq_zero_of_not_hasIntegralBlockRatio u P g hQ h_sums hj
      _

end DescentPair

end New

end

end GrhPort1

-- New.Congruences.GaloisRepresentations.BaseLevelOfLabel
section GrhPort2

/-!
# Base data whose forms contain those with given labels in a lift setting

Let `O` be a descent pair (`New.DescentPair`): hermitian spaces `W` and `V` with bases `r` and `n`,
with chosen places, twist places, weights and a character. Let `c` be a tuple of labels
(polynomials over the residue fields) at the chosen places, forming a lift setting with a twist `ϑ`
(`New.Selmer.IsLiftSetting`); `typeProjection O c` is the idempotent on forms that cuts out the
labels `c`.

* `New.Selmer.IsFormOfType`, `New.Selmer.IsFormOfType.isRepOfType_normalisedRep`: the eigenforms
  of type `c` with the level and character of `O` off a set of places, and their normalised
  representations as representations of a type.
* `New.Selmer.exists_baseLevel`: base data (`New.Patching.BaseLevel`) whose forms contain the image
  of the idempotent and whose eigensystems have normalised representations that are representations
  of a type with a quadratic relation on inertia, when the modulus of `ϑ` is auxiliary; also,
  `New.Data.chosenGroupOrder` times the idempotent keeps integral forms.
* `New.Selmer.normalisedJumps_eq_range_add_map`: the Hodge–Tate jumps of the normalised
  representations are, when the rank of the larger space is even, `0, …, t - 1` and the
  `(t - 1) / 2 ∓ (λ_c + κ')`, where `t` is the difference of the ranks, `λ` the parameter on the
  smaller space and `-κ'` the weight of the character.

Notions from other files:
* `New.levelSpace`: the vectors `v` of a representation `π` with `π k v = χ k • v` for all `k` in
  the subgroup `K`.
* `New.Gf.componentOn`: keeps the components of an element at the places of `S` and their
  conjugates, and replaces the others by 1.
* `New.DescentPair.columnCount`: the weight datum `(τ, i) ↦ k⁺(τ, i) + k⁻(τ, n − i)` of forms on the
  definite space of rank `n`, with `k⁺`, `k⁻` the two weights of the pair.
* `New.DescentPair.FormV`: the algebraic forms on the definite space of rank `n` with the weight
  `(O.columnCount, O.detExp)`, the level group and the level character `O.levelChar` of the pair
  `O`.
* `New.DescentPair.chosenGLRep`: the action of `∏ GL_r(k_w)`, over the chosen places `w`, on the
  vectors of `π` with the level and character of `O`, twisted by `∏ ψ_w (det g_w)`, where `ψ_w` is
  the character `O.tamePart w` of the residue field `k_w`.
* `New.levelOf`, `New.descentResidueLevel`, `New.DescentPair.levelChar`: the level of `O` is the
  group of integral elements whose reductions at its places lie in `descentResidueLevel`;
  `levelChar` is its character.
* `New.Data.chosenGroupOrder`: the order of a product of groups `GL` over the residue fields of the
  chosen places of `D`; `New.Patching.BaseLevel.ellIntegralForms`: the forms whose values at the
  points integral above `ℓ` are sent to `ℓ`-adic integers by `ιℓ : ℂ ≃ ℚ̄_ℓ`.
* `New.HasProductLabel`: a label of a form at a place, made from a polynomial and characters of
  blocks of given sizes; `New.faithfulChar`: the faithful character by which it is formed.
* `New.Selmer.IsRepOfType`: a conjugate self-dual representation of given jumps and level on which
  inertia at the chosen places acts through the roots of the labels; `New.Selmer.normalisedRep`: the
  twist of a representation by `normalizingAvatar O`; `ϑ.invAvatar`: the `ℓ`-adic avatar of `ϑ⁻¹`
  over `D.E`.
-/

namespace New.Selmer

open Patching Subgroup Representation MonoidAlgebra Gf stdLevel Set Matrix Polynomial Space

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

section

variable {O : DescentPair D.E r n} [DecidableEq n]

open scoped Classical in
set_option backward.isDefEq.respectTransparency false in
/-- Let `w = O.chosenPlace i` be a chosen place of the pair `O`, assumed split (`hw`), and write
`ψ_w` for the character `O.tamePart w` of its residue field `k_w`. The map `ofSplitPlace hw` places
`GL_n(E_w)` in the finite adelic group. Let `π` be a representation of that group on a space `S` of
functions, and `u` a vector of the level and character of `O`. Suppose that `π k u` is the right
translate of `f` by `k` for all `k` in `GL_n(E_w)`. Then `f` has a parahoric type at `w`: an
integral `k` whose reduction keeps the span of the indices `O.incl` and acts on it by `g` sends `f`
to `ψ_w⁻¹(det g)` times the image of `u` under `g`, placed at `i`, in the representation
`O.chosenGLRep π`; the one other block (`s := 1`) carries the trivial character. -/
theorem hasParahoricType_chosenGLRep {S : Submodule ℂ (Gf D.E n → WeylIndex n O.columnCount → ℂ)}
    {π : Representation ℂ (Gf D.E n) S}
    {u : levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar}
    {i : O.ChosenIndex} {hw : (O.chosenPlace i).IsSplit}
      {f : Gf D.E n → WeylIndex n O.columnCount → ℂ}
    (h_loc : ∀ k : GL n (LocField (O.chosenPlace i)),
      (π (ofSplitPlace hw k) u.val).val = fun x : Gf D.E n ↦ f (x * ofSplitPlace hw k)) :
    HasParahoricType f hw O.incl (fun a : n ↦ if a ∈ Set.range O.incl then 0 else 1)
      (O.tamePart (O.chosenPlace i))⁻¹ (s := 1) 1 fun g : GL r (ResField (O.chosenPlace i)) ↦
        (O.chosenGLRep π (Pi.mulSingle i g) u).val.val := by
  refine ⟨by simp, fun k g h_parab h_block ↦ ?_⟩
  -- Let `c` be `k` placed at `i`: its reductions are `reduceGL k` at `i` and `1` elsewhere.
  let c : stdLevel D.E n := ⟨ofSplitPlace hw k, by simp⟩
  have h_red (j : O.ChosenIndex ⊕ O.TwistIndex) : stdLevel.reduceAt (O.placeAt j) c =
      Pi.mulSingle (M := fun j ↦ GL n (ResField (O.placeAt j))) (.inl i) (reduceGL k) j :=
    congrFun (reduceFamily_ofSplitPlace (w := O.placeAt) (.inl i) k) j
  -- These reductions are block triangular, with first block `g` at `i` and `1` elsewhere.
  let s : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL r (ResField (O.placeAt j)) :=
    Sum.rec (Pi.mulSingle i g) 1
  have h_upper (j : O.ChosenIndex) :
      (stdLevel.reduceAt (O.placeAt (.inl j)) c).val *
          inclMatrix (ResField (O.placeAt (.inl j))) O.incl =
        inclMatrix (ResField (O.placeAt (.inl j))) O.incl * (s (.inl j)).val := by
    rw [h_red]
    obtain rfl | hj := eq_or_ne j i
    · simp only [s, Pi.mulSingle_eq_same]
      rw [← h_block, mul_inclMatrix]
      -- The columns of `reduceGL k` in `O.incl` vanish outside the block `g`, by `h_parab`.
      exact (eq_inclMatrix_mul_iff _).2 fun a ha b ↦ h_parab (by simp [ha])
    · simp [s, hj]
  have h_lower (j : O.TwistIndex) :
      (stdLevel.reduceAt (O.placeAt (.inr j)) c).valᵀ *
          inclMatrix (ResField (O.placeAt (.inr j))) O.incl =
        inclMatrix (ResField (O.placeAt (.inr j))) O.incl * (s (.inr j)).valᵀ := by
    simp [h_red, s, -Sum.elim_inr]
  -- So `c` acts as `chosenGLRep` times `∏ j, ψ⁻¹ (det (s j))`, where only `j = i` contributes.
  have h_act : (O.tamePart (O.chosenPlace i))⁻¹ g.val.det •
      (O.chosenGLRep π (Pi.mulSingle i g) u).val = π c u := by
    rw [← O.smul_chosenGLRep_eq_apply_of_triangular u c s h_upper h_lower]
    simp +contextual [s, Fintype.prod_eq_single i]
  refine (h_loc k).symm.trans ((congrArg Subtype.val h_act).symm.trans ?_)
  simp [MulChar.one_apply, GeneralLinearGroup.det_ne_zero]

/-- Let `v` have the level and character of the pair `O` under `π`, and let
`ψ_i = O.tamePart (O.chosenPlace i)`, a character of the residue field of the `i`-th chosen place.
The element `a` of the group algebra of `O.ChosenGL r = ∏ i, GL_r` of these residue fields acts on
`v` through `O.chosenGLRep π` as the sum over `g` of `a g` times `∏ i, ψ_i (det (g i))` times `π`
of the chosen lift of `diag (g, 1)`. -/
lemma coe_asAlgebraHom_chosenGLRep_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (Gf D.E n) W) (a : MonoidAlgebra ℂ (O.ChosenGL r))
    (v : levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl))
      O.levelChar) :
    ((O.chosenGLRep π).asAlgebraHom a v).val = ∑ g ∈ a.coeff.support, a.coeff g •
        (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) •
          π (liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) v := by
  simp [DescentPair.chosenGLRep, levelRep, asAlgebraHom_def, lift_apply, Finsupp.sum]

open scoped Classical in
/-- An element of the finite adelic group that is supported at the places of `O` and their
conjugates equals its components there (`componentOn`). -/
lemma componentOn_places_eq_self {k : Gf D.E n} (hk : k ∈ supportedOn n O.places) :
    componentOn n O.places.toFinset k = k :=
  Gf.ext (by simp_all)

open scoped Classical in
/-- Let `π` be right translation (`formTranslation`) of forms of weight `(O.columnCount, O.detExp)`
by the components at the places of `O` and their conjugates (`componentOn`, which puts `1` at all
other places). A form `y` of `O` (`O.FormV`: a form of this weight with the level group and
character of `O`), regarded as a form of that weight (`y.toSmoothForm`), has this level and
character also under `π`. The reason is that taking components does not change the reductions at
the places of `O`, on which alone the level group and its character depend. -/
lemma toSmoothForm_mem_levelSpace_componentOn (y : O.FormV) :
    y.toSmoothForm ∈ levelSpace (((stdSpace D.E n).formTranslation (O.columnCount, O.detExp)).comp
        (componentOn n O.places.toFinset))
      (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar := by
  intro k
  let k₀ : stdLevel D.E n :=
    ⟨componentOn n O.places.toFinset k, componentOn_mem_stdLevel (levelOf_le_stdLevel k.property)⟩
  -- It suffices that `k₀` and `k` have the same reduction at each place `O.placeAt j`.
  refine levelSpace_levelOf_apply y.property k₀ _ (funext fun j ↦ ?_)
  have h_eq : atPlace (O.placeAt j) (k₀ : Gf D.E n) = atPlace (O.placeAt j) (k : Gf D.E n) := by
    -- Splitting the range of `O.placeAt` would hide that `O.placeAt j` lies in it.
    simp [k₀, -Sum.elim_range]
  exact (stdLevel.reduceAt _).div_mem_ker_iff.1 (reduceAt_eq_one_of_atPlace (by simp [h_eq]))

open scoped Classical in
/-- Let `ψ_i = O.tamePart (O.chosenPlace i)`, a character of the residue field of the `i`-th chosen
place. For a form `y` of `O`, the projection `typeProjection O c y` is the sum over `g` of the
coefficient at `g` of the idempotent `tupleIdem r c` of the labels `c`, times
`∏ i, ψ_i (det (g i))`, times the right translate of `y` by the components at the places of `O` of
the chosen lift of `diag (g, 1)`. -/
lemma toSmoothForm_typeProjection (c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X])
    (y : O.FormV) : (typeProjection O c y).toSmoothForm =
      ∑ g ∈ (tupleIdem r c).coeff.support, (tupleIdem r c).coeff g •
        (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) •
          (stdSpace D.E n).formTranslation (O.columnCount, O.detExp)
            (componentOn n O.places.toFinset
            (liftResidue (firstBlockHom O.toLevelPlaces O.incl g))) y.toSmoothForm := by
  -- The action of a single `g` on forms, by the definition of `O.formAction`.
  have h_action (g : O.ChosenGL r) : (O.formAction g y).toSmoothForm =
      (∏ i : O.ChosenIndex, O.tamePart (O.chosenPlace i) (g i).val.det) •
        (stdSpace D.E n).formTranslation (O.columnCount, O.detExp)
          (liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) y.toSmoothForm := rfl
  -- The chosen lift is supported at the places of `O`, so it equals its components there.
  simp only [componentOn_places_eq_self, liftResidue_mem_supportedOn, ← h_action]
  simp [typeProjection, DescentPair.groupAlgAction, asAlgebraHom_def, lift_apply, Finsupp.sum]

/-- Let the labels `c` at the chosen places of `O` form a lift setting with the twist `ϑ`. Let the
form `y` of `O` be integral above `ℓ`: `ιℓ` sends its values at the points integral above `ℓ` to
`ℓ`-adic integers. Then so is `D.chosenGroupOrder` times the projection `typeProjection O c y` of
`y` by the idempotent of `c`. -/
lemma chosenGroupOrder_nsmul_typeProjection_mem_ellIntegralForms {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_lift : IsLiftSetting O c ϑ)
    (y : O.FormV) (hy : y.toSmoothForm ∈ BaseLevel.ellIntegralForms) :
    D.chosenGroupOrder • (typeProjection O c y).toSmoothForm ∈ BaseLevel.ellIntegralForms := by
  classical
  -- `D.chosenGroupOrder` clears the denominator `Nat.card (O.ChosenGL r)` of the idempotent. Each
  -- remaining term is a natural number times an algebraic integer, a root of unity and a value of
  -- `y` at a point that is integral above `ℓ`.
  intro x hx i
  obtain ⟨t, ht⟩ : Nat.card (O.ChosenGL r) ∣ D.chosenGroupOrder := by
    rw [h_lift.toLevelPlaces_eq]
    exact D.card_GL_dvd_chosenGroupOrder (h_lift.rank_le.left.trans D.nat_le_of_hasLogBound)
  have h_coef (g : O.ChosenGL r) : ‖ιℓ (Nat.card (O.ChosenGL r) * (tupleIdem r c).coeff g)‖ ≤ 1 :=
    norm_le_one_of_isIntegral ιℓ.toRingHom
      ((isCentralProj_tupleIdem c).isChar_card_mul_coeff.isIntegral g)
  have h_root (g : O.ChosenGL r) : ‖ιℓ (∏ j, O.tamePart (O.chosenPlace j) (g j).val.det)‖ ≤ 1 :=
    (ιℓ.toRingHom.isOfFinOrder (O.isOfFinOrder_prod_tamePart_det g)).norm_eq_one.le
  -- `val g` is the value at `x`, `i` of the translate of `y` by the components of `g`.
  let val (g : stdLevel D.E n) : ℂ := ((stdSpace D.E n).formTranslation (O.columnCount, O.detExp)
    (componentOn n O.places.toFinset g) y.toSmoothForm).val x i
  have h_val (g : stdLevel D.E n) : ‖ιℓ (val g)‖ ≤ 1 :=
    hy _ (mul_mem hx (stdLevel_le_localLevel (componentOn_mem_stdLevel g.property))) i
  have h_sum : ιℓ ((D.chosenGroupOrder • (typeProjection O c y).toSmoothForm).val x i) =
      ∑ g ∈ (tupleIdem r c).coeff.support,
        t * (ιℓ (Nat.card (O.ChosenGL r) * (tupleIdem r c).coeff g) *
          (ιℓ (∏ j : O.ChosenIndex, O.tamePart (O.chosenPlace j) (g j).val.det) *
            ιℓ (val (liftResidue (firstBlockHom O.toLevelPlaces O.incl g))))) := by
    simp [val, toSmoothForm_typeProjection, ht, Finset.mul_sum, mul_assoc, mul_left_comm _ (t : ℂ)]
  rw [h_sum]
  exact NormedField.valuation.integer.sum_mem fun g _ ↦
    mul_mem (natCast_mem _ t) (mul_mem (h_coef g) (mul_mem (h_root g) (h_val _)))

omit [DecidableEq n] [PadicIso ℓ] in
/-- Let the labels `c` form a lift setting for `O` and `ϑ`. Let `ϑ.Q` be auxiliary: its places have
prime norm, neither they nor their conjugates are bad, and the conjugates are not in `ϑ.Q`. Let `U`
be a family of places that are not bad. Suppose that neither `v` nor its conjugate is a chosen
place. Suppose also that `v` lies above `ℓ` or in `placesAboveM D`, or that neither `v` nor its
conjugate is in `ϑ.Q` or `range U`. Then `v` and its conjugate avoid `range U` and the places of
`O`. -/
lemma notMem_and_star_notMem_range_union_places {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_lift : IsLiftSetting O c ϑ)
    (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) {K : Type} {U : K → FinPlace D.E}
    (hU : ∀ k : K, U k ∉ badPlaces D ℓ) {v : FinPlace D.E}
    (h_exc : v ∉ ((ϑ.Q : Set (FinPlace D.E)).conjClosure ∪ (range U).conjClosure) \
      (placesDividing D.E ℓ ∪ placesAboveM D))
    (h_chosen : v ∉ (range O.chosenPlace).conjClosure) :
    v ∉ range U ∪ O.places ∧ star v ∉ range U ∪ O.places := by
  have h_range : range O.twistPlace = ϑ.Q := by
    rw [h_lift.toLevelPlaces_eq]
    exact Subtype.range_coe
  have h_places : O.places = range O.chosenPlace ∪ range O.twistPlace := Sum.elim_range ..
  -- `ϑ.Q` and `range U` avoid the bad places, so `v` and its conjugate avoid both.
  have h_off : v ∉ (ϑ.Q : Set (FinPlace D.E)).conjClosure ∪ (range U).conjClosure := by
    intro h_mem
    -- The places above `ℓ` or a level prime are bad, and they are stable under conjugation.
    have h_above : v ∈ placesDividing D.E ℓ ∪ placesAboveM D := by grind
    have hv_bad : v ∈ badPlaces D ℓ := placesDividing_union_subset_badPlaces D ℓ h_above
    have h_star_bad : star v ∈ badPlaces D ℓ := placesDividing_union_subset_badPlaces D ℓ
      (h_above.imp star_mem_placesDividing.2 star_mem_placesAboveM.2)
    obtain (hv_mem | h_star_mem) | ⟨k, rfl⟩ | ⟨k, hk⟩ := h_mem
    · exact (hQ v hv_mem).left hv_bad
    · exact (hQ (star v) h_star_mem).left h_star_bad
    · exact hU k hv_bad
    · exact hU k (by rwa [hk])
  simp only [h_places, h_range, mem_union, mem_preimage, not_or] at h_off h_chosen ⊢
  tauto

/-- The jumps of a normalised representation (`normalisedRep`) attached to a form of weight
`(O.columnCount, O.detExp)`: the jumps of the weight minus the infinity type of the algebraic Hecke
character whose `ℓ`-adic avatar is `normalizingAvatar O`. -/
noncomputable def normalisedJumps (O : DescentPair D.E r n) (σ : D.E →+* ℂ) : Multiset ℤ :=
  (jumps (O.columnCount, O.detExp) (Fintype.card n) σ).map fun u : ℤ ↦
    u + -((AutChar.HasWeight.inv (μ := O.charW)).toAlgebraic (-Fintype.card r) 0).val.2.toAdd σ

/-- Let the labels `c` form a lift setting for `O` and `ϑ`, and let `R` be attached to an eigenform
`f` of weight `(O.columnCount, O.detExp)`. Suppose that at the chosen places `f` has the labels
`scaledTypePoly O c i`, completed by the trivial character on further blocks of sizes `t`
(`HasProductLabel`). Suppose also that `f` is spherical at the places that are off `S`, above `ℓ` or
in `placesAboveM D` (above `p₀` or `p₁`), except the chosen places and their conjugates.

Then `normalisedRep O R`, the twist of `R` by `normalizingAvatar O`, satisfies `IsRepOfType`: it has
the jumps `normalisedJumps O` and the properties of a conjugate self-dual representation of level
`S`, and inertia at the chosen places acts through the roots of
`scaledTypePoly O c i * (X - 1) ^ t'`, with `t' = O.rankDiff = card n - card r`. -/
lemma isRepOfType_normalisedRep [Nonempty n] {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_lift : IsLiftSetting O c ϑ)
    {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} {H : FinPlace D.E → ℂ[X]}
      {R : GalRep ℓ D.E n}
    (h_eig : IsEigenform f.val H) (h_att : GaloisRep.Attached H R) {S : Set (FinPlace D.E)}
    (h_sph : ∀ v ∉ S \ (placesDividing D.E ℓ ∪ placesAboveM D),
      v ∉ (range O.chosenPlace).conjClosure →
        f.val ∈ sphericalAt (rightRegular ℂ (Gf D.E n) (WeylIndex n O.columnCount → ℂ)) v)
    {s : ℕ} {t : Fin s → ℕ} (h_lab : ∀ i : O.ChosenIndex,
      HasProductLabel f.val (O.isConjApart_chosenPlace.star_ne i i)
        (faithfulChar (ResField (O.chosenPlace i))) (Fintype.card r) (scaledTypePoly O c i) 1 t) :
    IsRepOfType O O.rankDiff (normalisedJumps O)
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff) S
      (normalisedRep O R) := by
  have h_type_R : IsRepOfType O (Fintype.card n) (jumps (O.columnCount, O.detExp) (Fintype.card n))
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff) S R :=
    isRepOfType_of_hasProductLabel h_lift f.property h_eig h_att h_sph h_lab
  -- `O.rankDiff` is `card n - card r`, and `card r < card n`.
  have h_rank : ((O.rankDiff - 1 : ℕ) : ℤ) + (2 * 0 - -Fintype.card r) =
      (Fintype.card n - 1 : ℕ) := by grind only [O.rank_lt]
  -- The tame part of the twist is trivial, so the roots of the labels are not scaled.
  unfold normalisedJumps normalisedRep normalizingAvatar
  simpa only [inv_one, Pi.one_apply, map_one, Units.val_one, scaleRoots_one] using
    h_type_R.twist_avatar (.inv (μ := O.charW)) (-Fintype.card r) 0 h_rank h_lift (by simp)

end

/-- The pair `O` has hermitian spaces `W` and `V` with bases indexed by `r` and `n`.
`normalisedJumps O` are the jumps of the weight `(O.columnCount, O.detExp)` of forms on `V`, shifted
by minus the infinity type of the algebraic Hecke character whose `ℓ`-adic avatar is
`normalizingAvatar O`. They are computed here from the parameter of that weight. Let `a p` be entry
`p` of twice its Harish-Chandra parameter at the place of the complex embedding `σ` (`hcParameter`).
Let `r₋ = Exchange.negCount O.signs` be the number of minus signs among the signs `O.signs` of the
hermitian form of `W`. Let `t = O.rankDiff = card n - card r`. The jumps at `σ` are the
`(t - 1 ∓ (a p - 2 r₋ + card r)) / 2` for `p < card n`. The upper sign is taken when `σ` is on the
CM type (`cmSign σ = 1`), and the lower sign otherwise; the division is exact. -/
lemma normalisedJumps_eq_map_hcParameter (O : DescentPair D.E r n) (σ : D.E →+* ℂ) :
    normalisedJumps O σ = (Multiset.range (Fintype.card n)).map fun p : ℕ ↦
        ((O.rankDiff : ℤ) - 1 - cmSign σ *
          (hcParameter O.columnCount O.detExp (Fintype.card n) (NumberField.InfinitePlace.mk σ) p -
            2 * Exchange.negCount O.signs + Fintype.card r)) / 2 := by
  classical
  have h_lt : Fintype.card r < Fintype.card n := O.rank_lt
  set v : NumberField.InfinitePlace D.E := NumberField.InfinitePlace.mk σ with hv
  -- The normalising character has exponent `card r - r₋` on the CM type and `r₋` off it.
  have h_type :
      ((AutChar.HasWeight.inv (μ := O.charW)).toAlgebraic (-Fintype.card r) 0).val.2.toAdd σ =
        if σ = Φ v then (Fintype.card r : ℤ) - Exchange.negCount O.signs
        else Exchange.negCount O.signs := by
    simp only [AutChar.HasWeight.toAlgebraic, IsHeckeOfType.toAlgebraic, toAdd_ofAdd, Pi.neg_apply]
    split_ifs <;> omega
  rw [normalisedJumps, jumps, Multiset.map_map, h_type]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  -- Entry `p` of the parameter is `2 μ_p + card n - 1 - 2 p`, with `μ` the highest weight.
  have h_param : hcParameter O.columnCount O.detExp (Fintype.card n) v p =
      2 * (O.detExp v + (∑ h ∈ Finset.Ioo p (Fintype.card n), O.columnCount v h : ℕ)) +
        Fintype.card n - 1 - 2 * p := by simp only [hcParameter, diagramWeight_apply]
  simp only [Function.comp_apply, h_param, cmSign, DescentPair.rankDiff, apply_ite Units.val,
    Units.val_neg, Units.val_one, ← hv]
  split_ifs <;> omega

/-- The Hodge–Tate jumps `normalisedJumps O` of the normalised representations, written out. The
pair `O` has hermitian spaces `W` and `V` with bases indexed by `r` and `n`; suppose that `card n`,
the rank of `V`, is even. Let `l = 2 λ` be the doubled parameter on `W` that fits `O`
(`DescentPair.FitsParams`), let `-κ'` be the weight `O.weight` of the character of `O`, and let
`t = O.rankDiff = card n - card r`. At a complex embedding `σ` with place `v` the jumps are
`0, 1, …, t - 1` and the `(t - 1) / 2 ∓ (λ v c + κ' v)` over the indices `c : r`, with the upper
sign on the CM type (`cmSign σ = 1`); the division in the statement is exact. -/
theorem normalisedJumps_eq_range_add_map (O : DescentPair D.E r n) (h_even : Even (Fintype.card n))
    {l : NumberField.InfinitePlace D.E → r → ℤ} (h_fits : O.FitsParams l) (σ : D.E →+* ℂ) :
    normalisedJumps O σ = (Multiset.range O.rankDiff).map (fun b : ℕ ↦ (b : ℤ)) +
        Finset.univ.val.map fun c : r ↦
          ((O.rankDiff : ℤ) - 1 - cmSign σ * (l (NumberField.InfinitePlace.mk σ) c -
            2 * O.weight (NumberField.InfinitePlace.mk σ))) / 2 := by
  -- The jumps are distinct and both sides have `card n` members, so an inclusion suffices.
  have h_lt : Fintype.card r < Fintype.card n := O.rank_lt
  have h_nodup : (normalisedJumps O σ).Nodup :=
    (Weight.nodup_jumps (O.columnCount, O.detExp) (Fintype.card n) σ).map (add_left_injective _)
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset h_nodup).2 fun u hu ↦ ?_) ?_
  · rw [normalisedJumps_eq_map_hcParameter] at hu
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hu
    set v : NumberField.InfinitePlace D.E := NumberField.InfinitePlace.mk σ
    set s : ℤ := hcParameter O.columnCount O.detExp (Fintype.card n) v p -
      2 * Exchange.negCount O.signs + Fintype.card r with hs
    -- By the block rule, `s` is a shifted entry of `l` or a member of the doubled block `[t]`.
    have h_rule : s ∈ Finset.univ.image
          (shiftedEntry ((Fintype.card n / 2 : ℕ) + O.weight v) (Fintype.card n) (l v)) ∪
        doubledBlock (Fintype.card n - Fintype.card r) := by
      rw [← (h_fits.paramsCorrespond v).entries_of_le h_lt.le]
      exact Finset.mem_image.2 ⟨(Fintype.equivFin n).symm ⟨p, Multiset.mem_range.1 hp⟩,
        Finset.mem_univ _, by simp [shiftedEntry, DescentPair.paramV, hs]⟩
    simp only [Multiset.mem_add, Multiset.mem_map, Multiset.mem_range]
    obtain h_entry | h_block := Finset.mem_union.1 h_rule
    · obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h_entry
      have h_shift : s = l v c - 2 * O.weight v := by grind [shiftedEntry]
      exact .inr ⟨c, Finset.mem_univ_val c, by rw [h_shift]⟩
    · -- The member `t - 1 - 2 b` of the block gives the jump `b`, or `t - 1 - b` off the CM type.
      obtain ⟨b, hb, h_eq⟩ := Finset.mem_image.1 h_block
      rw [Finset.mem_range] at hb
      simp only [← h_eq, DescentPair.rankDiff]
      obtain hσ | hσ := Int.units_eq_one_or (cmSign σ) <;>
        simp only [hσ, Units.val_neg, Units.val_one]
      · exact .inl ⟨b, hb, by omega⟩
      · exact .inl ⟨_, Nat.sub_one_sub_lt hb, by omega⟩
  · simp [normalisedJumps, jumps, DescentPair.rankDiff, h_lt.le]

variable {O : DescentPair D.E r n} [DecidableEq n]

/-- If `π` agrees with the translation of forms on the elements supported at the places of `O`, then
it does so on the local group at each such place. -/
lemma apply_ofSplitPlace_eq_formTranslation
    {π : Representation ℂ (Gf D.E n) ((stdSpace D.E n).forms (O.columnCount, O.detExp))}
    (hπ : ∀ k ∈ supportedOn n O.places, π k = (stdSpace D.E n).formTranslation
      (O.columnCount, O.detExp) k)
    (j : O.ChosenIndex ⊕ O.TwistIndex) (k : GL n (LocField (O.placeAt j))) :
    π (ofSplitPlace (O.apart.star_ne j j) k) =
      (stdSpace D.E n).formTranslation (O.columnCount, O.detExp)
        (ofSplitPlace (O.apart.star_ne j j) k) :=
  hπ _ (supportedOn_mono (by simp [-Sum.elim_range]) (ofSplitPlace_mem_supportedOn _ k))

open scoped Classical in
/-- Let the labels `c` form a lift setting for `O` and `ϑ`. Let `π` be a representation on forms of
weight `(O.columnCount, O.detExp)` that agrees with right translation (`formTranslation`) on the
elements supported at the places of `O`, and let `u` have the level and character of `O` under `π`.
Suppose that the idempotent `tupleIdem r c` of the labels does not kill `u`. Then at each chosen
place `w = O.chosenPlace i`, which is not its own conjugate, the form `u` has a label with two
blocks. The first block has size `card r` and carries the class function of `scaledTypePoly O c i`,
formed with the injective character `faithfulChar k_w` of the algebraic closure of the residue field
`k_w`. The second block carries the trivial character `1`; its size, the last argument, is the
number of indices outside `range O.incl`. -/
lemma hasProductLabel_of_tupleIdem_apply_ne_zero
    {π : Representation ℂ (Gf D.E n) ((stdSpace D.E n).forms (O.columnCount, O.detExp))}
      {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_lift : IsLiftSetting O c ϑ)
    (hπ : ∀ k ∈ supportedOn n O.places, π k = (stdSpace D.E n).formTranslation
      (O.columnCount, O.detExp) k)
    {u : levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar}
    (hu : (O.chosenGLRep π).asAlgebraHom (tupleIdem r c) u ≠ 0) (i : O.ChosenIndex) :
    HasProductLabel u.val.val (O.isConjApart_chosenPlace.star_ne i i)
      (faithfulChar (ResField (O.chosenPlace i))) (Fintype.card r) (scaledTypePoly O c i) 1
      fun l : Fin 1 ↦
        Fintype.card {a : n // (if a ∈ range O.incl then 0 else 1 : Fin 2) = l.succ} := by
  have hw : (O.placeAt (.inl i)).IsSplit := O.apart.star_ne (.inl i) (.inl i)
  have h_loc (k : GL n (LocField (O.chosenPlace i))) : (π (ofSplitPlace hw k) u.val).val =
      rightRegular ℂ (Gf D.E n) (WeylIndex n O.columnCount → ℂ) (ofSplitPlace hw k) u.val.val :=
    congrArg Subtype.val
      (LinearMap.congr_fun (apply_ofSplitPlace_eq_formTranslation hπ (.inl i) k) u.val)
  -- If the factor at `i` of the idempotent killed `u`, so would the whole idempotent.
  refine HasParahoricType.hasProductLabel ((forms _ _).subtype.domRestrict _) (by simp)
    (fun h_zero ↦ hu (piTensorElem_apply_eq_zero i h_zero)) (hasParahoricType_chosenGLRep h_loc)
    (Function.injective_of_subsingleton _) fun _ ↦ ?_
  -- `charName` sends the trivial character to `1`, which is not a root of the scaled type
  -- polynomial.
  simpa [scaledTypePoly] using h_lift.not_isRoot_scaledTypePoly i

/-- Let `π` be a representation on forms of weight `(O.columnCount, O.detExp)` that agrees with
right translation on the elements supported at the places of `O`, and let `u` have the level and
character of `O` under `π`. Let `w = O.twistPlace i` be one of the twist places of the pair, and
`ψ_w = O.tamePart w`, a character of its residue field. Then `u` satisfies
`New.Selmer.HasTwistParahoricType` at `i`: an integral matrix at `w` whose reduction keeps the span
of the indices outside `range O.incl` multiplies `u` by `ψ_w⁻¹` of the determinant of the block of
that reduction on `range O.incl`. -/
lemma hasTwistParahoricType_levelSpace
    {π : Representation ℂ (Gf D.E n) ((stdSpace D.E n).forms (O.columnCount, O.detExp))}
    (hπ : ∀ k ∈ supportedOn n O.places, π k = (stdSpace D.E n).formTranslation
      (O.columnCount, O.detExp) k)
    (u : levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar)
    (i : O.TwistIndex) : HasTwistParahoricType O u.val.val i := by
  classical
  have hw : (O.placeAt (.inr i)).IsSplit := O.apart.star_ne (.inr i) (.inr i)
  let β : n → Fin 3 := fun a ↦ if a ∈ range O.incl then 2 else 1
  -- The twist place is `O.placeAt (.inr i)`.
  change HasParahoricType u.val.val hw (ρ := Empty) .ofIsEmpty β 1
    ![1, (O.tamePart (O.placeAt (.inr i)))⁻¹] fun _ : GL Empty (ResField (O.placeAt (.inr i))) ↦
      u.val.val
  refine ⟨by simp [β, ite_eq_iff], fun k _ hk _ ↦ ?_⟩
  -- The reduction of `k` lies in `descentResidueLevel`, so `k` acts by the value of
  -- `O.residueLevelChar`.
  have hk_mem : Pi.mulSingle (.inr i) (reduceGL k) ∈ descentResidueLevel O.toLevelPlaces O.incl :=
    (mulSingle_mem_pi ..).2 fun _ ↦
      (mem_rangeParabolic_iff _).2 fun a b hb ↦ hk (by simp_all [β])
  -- Only the place `i` contributes to the product that defines `O.residueLevelChar`.
  have h_char : O.residueLevelChar ⟨Pi.mulSingle (.inr i) (reduceGL k), hk_mem⟩ =
      (O.tamePart (O.placeAt (.inr i)))⁻¹ ((reduceGL k).val.submatrix O.incl O.incl).det := by
    refine (Fintype.prod_eq_single i fun j hj ↦ ?_).trans (by simp [-Sum.elim_inr])
    simp [Pi.mulSingle_eq_of_ne (Sum.inr_injective.ne hj), -Sum.elim_inr]
  have h_act : π (ofSplitPlace hw k.val) u.val =
      O.residueLevelChar ⟨Pi.mulSingle (.inr i) (reduceGL k), hk_mem⟩ • u.val :=
    levelSpace_levelOf_apply u.property _ ⟨_, hk_mem⟩
      (reduceFamily_ofSplitPlace (w := O.placeAt) (.inr i) k)
  rw [apply_ofSplitPlace_eq_formTranslation hπ, h_char] at h_act
  refine (congrArg Subtype.val h_act).trans ?_
  -- Block `2` of `reduceGL k` is the block on the range of `O.incl`, up to a renumbering.
  have h_det : ((reduceGL k).val.submatrix O.incl O.incl).det =
      (blockHom β 2 ⟨reduceGL k, hk⟩).val.det :=
    det_submatrix_equiv_self (O.incl.toEquivRange.trans (.subtypeEquivProp (by simp [β])))
      (blockHom β 2 ⟨reduceGL k, hk⟩).val
  simp [h_det, MulChar.one_apply, GeneralLinearGroup.det_ne_zero, -Sum.elim_inr]

open scoped Classical in
/-- Let `B` be base data at the places of `O`. The maximal level (`levelOf` of the empty family),
acting through its components off these places and their conjugates (`B.repOff`), fixes every form
of `O`. -/
lemma toSmoothForm_mem_levelSpace_repOff {m : ℕ}
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) m)
    (hB : B.places = O.places.toFinset) (y : O.FormV) :
    y.toSmoothForm ∈ levelSpace B.repOff (levelOf (![] : Fin 0 → FinPlace D.E) ⊥) 1 := by
  intro k
  -- These components lie in the maximal level and are trivial at the places of `O`.
  have h_triv : componentOn n (Set.conjClosure B.places)ᶜ k ∈ trivialOn n (range O.placeAt) := by
    simp_all [-Sum.elim_range]
  rw [MonoidHom.one_apply, one_smul]
  exact y.algFormRep_eq_self_of_mem
    (inf_trivialOn_le_levelOf ⟨componentOn_mem_stdLevel (levelOf_le_stdLevel k.property), h_triv⟩)

/-- Let `T` commute with `π k` for all `k` in the maximal level. Then `T` keeps the vectors with the
level and character of `O` under `π`, and commutes there with the action of each element `a` of the
group algebra of `O.ChosenGL r`. -/
lemma exists_mem_levelSpace_chosenGLRep_map_eq {W : Type*} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (Gf D.E n) W} {T : Module.End ℂ W}
    (hT : ∀ k : stdLevel D.E n, Commute (π k) T) (a : MonoidAlgebra ℂ (O.ChosenGL r))
    (v : levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl))
      O.levelChar) :
    ∃ hTv : T v ∈ levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl))
      O.levelChar,
      ((O.chosenGLRep π).asAlgebraHom a ⟨T v, hTv⟩).val =
        T ((O.chosenGLRep π).asAlgebraHom a v) := by
  refine ⟨map_mem_levelSpace_of_commute v.property fun k ↦ hT ⟨k, levelOf_le_stdLevel k.property⟩,
    ?_⟩
  have h_comm (k : stdLevel D.E n) : π k (T v) = T (π k v) := LinearMap.congr_fun (hT k).eq v
  simp [coe_asAlgebraHom_chosenGLRep_apply, h_comm]

open scoped Classical in
variable (O) in
/-- Right translation of forms of weight `(O.columnCount, O.detExp)` by the components of an element
at the places of `O` and their conjugates (`componentOn`, which puts `1` at all other places). -/
noncomputable abbrev translationAtPlaces :
    Representation ℂ (Gf D.E n) ((stdSpace D.E n).forms (O.columnCount, O.detExp)) :=
  ((stdSpace D.E n).formTranslation (O.columnCount, O.detExp)).comp
    (componentOn n O.places.toFinset)

open scoped Classical in
variable (O) in
/-- A `(c, S)`-form, for labels `c` at the chosen places of the descent pair `O` and a set `S` of
places: an eigenform `f` on the larger space of `O`, of the weight `(O.columnCount, O.detExp)` of
the pair and of type `c`, with the level and character of the forms of `O` off `S` and its
conjugate, and with any level there. The level of `O` is maximal off the places of `O` and their
conjugates; `S` is meant to avoid these. `H` gives the Hecke polynomials of `f`. -/
structure IsFormOfType (c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X])
    (S : Set (FinPlace D.E)) (f : (stdSpace D.E n).forms (O.columnCount, O.detExp))
    (H : FinPlace D.E → ℂ[X]) : Prop where
  /-- The form `f` is a nonzero eigenform with Hecke polynomials `H` (`IsEigenform`). -/
  isEigenform : IsEigenform f.val H
  /-- At the places of `O`, the form `f` has the level and character of `O`. -/
  mem_levelSpace : f ∈ levelSpace (translationAtPlaces O)
    (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar
  /-- The form `f` is of type `c`: the idempotent `tupleIdem r c` of the labels fixes it, for the
  action `O.chosenGLRep` of `∏ GL_r(k_w)` over the chosen places `w`. -/
  tupleIdem_apply :
    (O.chosenGLRep (translationAtPlaces O)).asAlgebraHom (tupleIdem r c) ⟨f, mem_levelSpace⟩ =
      ⟨f, mem_levelSpace⟩
  /-- The form `f` has maximal level at each place `v` such that `v` and its conjugate avoid `S`
  and the places of `O`. -/
  mem_sphericalAt (v : FinPlace D.E) (hv : v ∉ S ∪ O.places) (hv_star : star v ∉ S ∪ O.places) :
    f.val ∈ sphericalAt (rightRegular ℂ (Gf D.E n) (WeylIndex n O.columnCount → ℂ)) v

/-- Let the labels `c` form a lift setting for `O` and the twist `ϑ` (`IsLiftSetting`), let the
modulus `ϑ.Q` be auxiliary (`IsAuxiliary`), and let `S` be a set of places outside `badPlaces D ℓ`,
the places dividing `ℓ p₀ p₁ N`. Let `f` be a `(c, S)`-form (`IsFormOfType`) and `R` attached to
its Hecke polynomials. Then the normalised representation `normalisedRep O R` is a representation
of a type (`IsRepOfType`): it is conjugate self-dual with jumps `normalisedJumps O` and level `ϑ.Q`,
`S` and their conjugates, and inertia at the chosen places acts through the roots of
`scaledTypePoly O c i * (X - 1) ^ O.rankDiff`. -/
theorem IsFormOfType.isRepOfType_normalisedRep [Nonempty n] {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} {S : Set (FinPlace D.E)}
    {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} {H : FinPlace D.E → ℂ[X]}
    (hf : IsFormOfType O c S f H) (h_lift : IsLiftSetting O c ϑ)
    (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) (hS : ∀ v ∈ S, v ∉ badPlaces D ℓ)
    {R : GalRep ℓ D.E n} (h_att : GaloisRep.Attached H R) :
    IsRepOfType O O.rankDiff (normalisedJumps O)
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
      (Set.conjClosure ϑ.Q ∪ S.conjClosure) (normalisedRep O R) := by
  classical
  have h_transl (k : Gf D.E n) (hk : k ∈ supportedOn n O.places) : translationAtPlaces O k =
      (stdSpace D.E n).formTranslation (O.columnCount, O.detExp) k :=
    congrArg (formTranslation _ _) (componentOn_places_eq_self hk)
  -- The idempotent fixes `f ≠ 0`, so it does not kill `f`, and `f` has the labels made from `c`.
  have h_ne : (O.chosenGLRep (translationAtPlaces O)).asAlgebraHom (tupleIdem r c)
      ⟨f, hf.mem_levelSpace⟩ ≠ 0 := by
    simpa [hf.tupleIdem_apply] using hf.isEigenform.left
  refine Selmer.isRepOfType_normalisedRep h_lift hf.isEigenform h_att
    (fun v h_exc h_chosen ↦ ?_) (hasProductLabel_of_tupleIdem_apply_ne_zero h_lift h_transl h_ne)
  -- A place neither chosen nor exceptional avoids `S` and `O.places`, as does its conjugate.
  obtain ⟨hv, hv_star⟩ : v ∉ S ∪ O.places ∧ star v ∉ S ∪ O.places := by
    simpa only [Subtype.range_coe] using notMem_and_star_notMem_range_union_places h_lift hQ
      (U := (Subtype.val : S → FinPlace D.E)) (fun k ↦ hS k k.property)
      (by rwa [Subtype.range_coe]) h_chosen
  exact hf.mem_sphericalAt v hv hv_star

/-- Fix a prime `ℓ` with an isomorphism `ιℓ : ℂ ≃ ℚ̄_ℓ`, data `D` (among them a CM field `D.E`, two
primes `p₀`, `p₁` given by `D.levelPrime`, and a level `N = D.N`), and a descent pair `O`: hermitian
spaces with bases `r` and `n`, `card r < card n`, with chosen and twist places, weights and a
character. The weight `(O.columnCount, O.detExp)` of its forms on the larger space is given by
column numbers and a power of the determinant. Let `c` be labels at the chosen places that form a
lift setting with the twist `ϑ`. Let `ϑ.Q` be auxiliary: its places have prime norm, neither they
nor their conjugates divide `ℓ p₀ p₁ N` (`badPlaces D ℓ`), and the conjugates are not in `ϑ.Q`.

Then there are jumps `J` and base data `B` of that weight with three properties.
* (a) The projections `typeProjection O c y` of forms `y` of `O` by the idempotent of the labels `c`
  are forms of `B` with no extra level.
* (b) If `y` is integral above `ℓ`, so is `D.chosenGroupOrder • typeProjection O c y`.
* (c) Let `u` be a finite family of places outside `badPlaces D ℓ`, let `x` be an eigensystem of `B`
  of level `u`, and `R = normalisedRep O x.galRep` its representation twisted by
  `normalizingAvatar O`, the avatar of the inverse of the character of `O` with weight `-card r`.
  Then `R` satisfies `IsRepOfType` with jumps `J`, the level being `ϑ.Q`, `range u` and their
  conjugates: it is conjugate self-dual up to twist, has the local properties of
  `IsConjSelfDualOfLevel` off the level, and inertia at the chosen places acts through the roots of
  `scaledTypePoly O c i` (`c i` with roots scaled according to `(O.tamePart _)⁻¹`) times
  `(X - 1) ^ O.rankDiff`. Each `g` in the inertia above `ϑ.Q` and its conjugate satisfies
  `(R g - ϑ.invAvatar g) (R g - 1) = 0`. -/
lemma exists_baseLevel [Nonempty n] {ϑ : D.Twist}
    {c : (i : O.ChosenIndex) → (ResField (O.chosenPlace i))[X]} (h_lift : IsLiftSetting O c ϑ)
    (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) :
    ∃ J : (D.E →+* ℂ) → Multiset ℤ,
      ∃ B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder,
      -- (a)
      (∀ y ∈ (typeProjection O c).range,
        y.toSmoothForm ∈ B.formsOfLevel (![] : Fin 0 → FinPlace D.E)) ∧
      -- (b)
      (∀ y : O.FormV, y.toSmoothForm ∈ BaseLevel.ellIntegralForms →
        D.chosenGroupOrder • (typeProjection O c y).toSmoothForm ∈ BaseLevel.ellIntegralForms) ∧
      -- (c)
      ∀ (K : Type) [Finite K] (u : K → FinPlace D.E), (∀ k : K, u k ∉ badPlaces D ℓ) →
        ∀ x ∈ B.Eigensystem u,
        let R : GalRep ℓ D.E n := normalisedRep O x.galRep
        -- `R` is a representation of a type for the scaled type polynomials of `c`,
        IsRepOfType O O.rankDiff J
          (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
          (Set.conjClosure ϑ.Q ∪ (range u).conjClosure) R ∧
        -- and inertia at the auxiliary places satisfies a quadratic relation
        ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
          ((R g).val - ϑ.invAvatar g • 1) * ((R g).val - 1) = 0 := by
  classical
  -- Let `π` act on forms through the components at the places `O.places` only. The space `Y`
  -- consists of the forms with the level and character of `O` under `π` that the idempotent `ρ` of
  -- the labels `c` fixes.
  let F : Submodule ℂ (Gf D.E n → WeylIndex n O.columnCount → ℂ) :=
    (stdSpace D.E n).forms (O.columnCount, O.detExp)
  let π : Representation ℂ (Gf D.E n) F :=
    ((stdSpace D.E n).formTranslation (O.columnCount, O.detExp)).comp
      (componentOn n O.places.toFinset)
  have hπ (k : Gf D.E n) (hk : k ∈ supportedOn n O.places) :
      π k = (stdSpace D.E n).formTranslation (O.columnCount, O.detExp) k :=
    congrArg (formTranslation _ _) (componentOn_places_eq_self hk)
  let V : Submodule ℂ F :=
    levelSpace π (levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl)) O.levelChar
  let ρ : Module.End ℂ V := (O.chosenGLRep π).asAlgebraHom (tupleIdem r c)
  let Y : Submodule ℂ F := (ρ.eqLocus 1).map V.subtype
  -- An operator that commutes with `π` on the maximal level commutes with `ρ`, so it keeps `Y`.
  have hY (T : Module.End ℂ F) (hT : ∀ k : stdLevel D.E n, Commute (π k) T) : Y ≤ Y.comap T := by
    rintro _ ⟨u, h_fixed : ρ u = u, rfl⟩
    obtain ⟨hTu, h_comm⟩ : ∃ hTu : T u.val ∈ V, (ρ ⟨T u.val, hTu⟩).val = T (ρ u).val :=
      exists_mem_levelSpace_chosenGLRep_map_eq hT (tupleIdem r c) u
    rw [h_fixed] at h_comm
    exact ⟨⟨T u.val, hTu⟩, Subtype.ext h_comm, rfl⟩
  let B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder :=
    { places := O.places.toFinset, forms := Y, map_mem_forms := hY
      exists_level := ⟨levelOf O.placeAt (descentResidueLevel O.toLevelPlaces O.incl), O.levelChar,
        isOpen_levelOf, V.map_subtype_le (ρ.eqLocus 1)⟩
      card_aut_dvd := D.card_classAut_dvd_chosenGroupOrder h_lift.card_le le_rfl }
  refine ⟨normalisedJumps O, B, fun y hy ↦ ?_,
    chosenGroupOrder_nsmul_typeProjection_mem_ellIntegralForms h_lift, ?_⟩
  · -- On the form of `y`, the idempotent `ρ` acts as `typeProjection O c`, which fixes `y`.
    let u : V := ⟨y.toSmoothForm, toSmoothForm_mem_levelSpace_componentOn y⟩
    have h_proj : (ρ u).val = (typeProjection O c y).toSmoothForm := by
      rw [coe_asAlgebraHom_chosenGLRep_apply, toSmoothForm_typeProjection]
      simp only [π, u, MonoidHom.comp_apply]
    rw [IsLiftSetting.typeProjection_eq_self_of_mem_range hy] at h_proj
    exact ⟨⟨u, Subtype.ext h_proj, rfl⟩, toSmoothForm_mem_levelSpace_repOff B rfl y⟩
  · -- The system `x` contains a nonzero form `u` in `Y`, an eigenform to which `x.galRep` is
    -- attached.
    rintro K _ U hU x ⟨f, ⟨hx, hf⟩, hf_ne⟩
    obtain ⟨u, hu, rfl⟩ : ∃ u : V, ρ u = u ∧ u.val = f := hf.left
    have h_eig : IsEigenform u.val.val x.heckePolyAt := x.isEigenform hx hf_ne
    have h_att : GaloisRep.Attached x.heckePolyAt x.galRep := x.attached_galRep hx hf_ne
    -- Off `range U`, the places of `O` and their conjugates, `u` has maximal level.
    have h_form : IsFormOfType O c (range U) u.val x.heckePolyAt := by
      refine ⟨h_eig, u.property, hu, fun v hv hv_star g ↦ ?_⟩
      exact congrArg Subtype.val (levelSpace_le_sphericalAt (by simpa [B] using hv)
        (by simpa [B] using hv_star) (BaseLevel.formsOfLevel_le_levelSpace hf) g)
    exact ⟨h_form.isRepOfType_normalisedRep h_lift hQ (forall_mem_range.2 hU) h_att,
      normalisedRep_quadratic_on_inertia h_lift hQ h_eig h_att
        (hasTwistParahoricType_levelSpace hπ u)⟩

end New.Selmer

end GrhPort2

-- New.Congruences.FirstOrder.DenominatorBound
section GrhPort3

/-!
# The bound for denominators

The bound that Ribet's method gives for the denominator of the orthogonal projection to `Z`: an
operator on `Z`, with eigenvalues of bounded valuation, takes the projection of every integral form
orthogonal to the false lifts to an integral form. `O` is a descent pair of hermitian spaces of
ranks `r < n` (`New.DescentPair`). `Z` is a subspace of its forms spanned by vectors in the ranges
of the idempotents `New.Selmer.typeProjection O c` of types `c` in lift setting.

The *chain* at a place of norm `q` is `∏ (X - q ^ i)`, `i < t'`, with `t' = O.rankDiff`.

* `New.Selmer.typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts`: a form orthogonal
  to the false lifts differs from its projection to `Z`, in each type, only outside the weak lifts.
* `New.Selmer.exists_operator_ellVal_le_liftValuationBound`: the bound for denominators. An operator
  on `Z` preserves the Hecke eigenspaces, has eigenvalues of valuation at most
  `New.Selmer.liftValuationBound` and takes projections of integral forms orthogonal to the false
  lifts to integral forms.
* `New.Selmer.denominatorLe_clearingBound`: if `Z` is spanned by lifts whose twisted main summands
  have small Selmer groups with divisible coefficients (`New.Selmer.IsLiftGenerator`), then
  `New.Selmer.DenominatorLe` holds with exponent `β log ℓ`, where
  `β = New.Selmer.clearingBound D ℓ`. Its operator is `D.chosenGroupOrder` times that of
  `exists_operator_ellVal_le_liftValuationBound` (`New.Selmer.exists_operator_det_clearingBound`).

Notions from other files:
* `New.Selmer.AbsGal`: the absolute Galois group of the CM field `D.E` of the data `D`.
* `New.Data.chosenGroupOrder`: the product, over the chosen places above `D.levelPrime 0` and
  `D.levelPrime 1`, of the orders of the groups `GL (D.r * D.t)` over the residue fields.
* `New.Patching.Isotypic`: a system, that is the space of forms with given Hecke eigenvalues at
  almost all places. `B.Eigensystem L` is the set of systems that contain a nonzero form of level
  `L` over the base data `B`; the base level is `L = ![]`.
* `New.Selmer.normalisedRep`: the twist of a Galois representation by the character
  `normalizingAvatar O`.
* `New.Selmer.IsAuxTwist`: the character is anticyclotomic, its modulus avoids the given places and
  its ramification has bounded valuation.

## Relation to the literature

For a twist with short Selmer groups, an operator of bounded ℓ-adic valuation clears the denominator
of the projection to theta lifts on integral forms orthogonal to the false lifts. The bound counts
local losses, class number, level, odd classes and congruences between the characters; the orders of
the even classes, where Vandiver's conjecture lives, do not enter. Ribet-type bounds, Taylor–Wiles
primes in the residually reducible case and the mass formula case are treated in the following
works. Related work: Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's
method for GL2, 2023; Dotto–Thorne, Modularity of residually reducible representations of rank 2,
2026; Martin–Wakatsuki, Mass formulas and Eisenstein congruences in higher rank, 2024.
-/

namespace New.Selmer

open Polynomial Fintype Module Filter Patching Isotypic Real LinearMap LevelPlaces.LevelForm
  Submodule IsLiftSetting NeZero OddPart PadicInt Units

/-- Let the prime `ℓ` exceed the square of `D.halfGap = D.r ^ 8`. Then some element `γ` of the
absolute Galois group of `D.E` has an `ℓ`-adic cyclotomic character `u` with `u ^ a - 1` a unit of
`ℤ_ℓ` for `0 < a < D.t`, where `D.t = 5 * D.r`. -/
lemma exists_isUnit_cyclotomicChar_pow_sub_one {P : Parameters} (D : Data P) {ℓ : ℕ} [ThePrime ℓ]
    (hℓ : D.halfGap ^ 2 < ℓ) :
    ∃ γ : AbsGal D, ∀ a ∈ Set.Ioo 0 D.t, IsUnit ((cyclotomicChar Ω ℓ γ ^ a).val - 1) := by
  -- Take `γ` in an inertia group of `ℚ` at `ℓ` whose cyclotomic character reduces to a generator
  -- `b` of `(ZMod ℓ)ˣ`.
  obtain ⟨b, hb⟩ : ∃ b : (ZMod ℓ)ˣ, orderOf b = Nat.card (ZMod ℓ)ˣ :=
    IsCyclic.exists_ofOrder_eq_natCard
  let A : ClosurePlace := (intQpBar ℓ).comap (IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl ℓ).toRingHom
  have hA : A.valuation ℓ < 1 := valuation_comap_intQpBar_lt_one _
  obtain ⟨γ, hγ, hγb⟩ : ∃ γ ∈ inertiaGroup Gal(Ω/ℚ) A,
      (cyclotomicChar Ω ℓ γ).val = (b : ZMod ℓ).val :=
    exists_inertia_cyclotomicChar_eq hA (ZMod.val_coe_unit_coprime b).symm
  -- `E` lies in the cyclotomic field of level `D.cyclotomicConductor`, prime to `ℓ`, so `γ` fixes
  -- `E`.
  have h_cond : D.cyclotomicConductor ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  have h_coprime : ℓ.Coprime D.cyclotomicConductor :=
    Nat.coprime_of_lt_prime (NeZero.ne _) (h_cond.trans_lt hℓ) Fact.out
  have h_fixes (x : D.E) : γ (algebraMap D.E Ω x) = algebraMap D.E Ω x :=
    D.algebraMap_mem_cycloField x
      ⟨γ, cyclotomicCharMod_eq_one_of_mem_inertiaGroup hγ (h_coprime.valuation_eq_one hA)⟩
  let σ : AbsGal D := {γ with commutes' := h_fixes}
  -- `σ` and `γ` are the same ring automorphism of `Ω`.
  have hσb : (cyclotomicChar Ω ℓ σ).val = (b : ZMod ℓ).val := hγb
  refine ⟨σ, fun a ⟨ha_pos, ha_lt⟩ ↦ IsUnit.of_map toZMod _ ?_⟩
  -- `b` has order `ℓ - 1` and `0 < a < t ≤ halfGap ^ 2 < ℓ`, so `b ^ a ≠ 1`.
  have h_order : orderOf (b : ZMod ℓ) = ℓ - 1 := by
    rw [orderOf_units, hb, Nat.card_units, Nat.card_zmod]
  have ht : D.t ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  have h_ne : (b : ZMod ℓ) ^ a ≠ 1 := pow_ne_one_of_lt_orderOf ha_pos.ne' (by lia)
  simpa [hσb, sub_eq_zero] using h_ne

/-- Some element `φ` of the absolute Galois group of `D.E` has an `ℓ`-adic cyclotomic character `u`
such that for `0 < a < D.t` the number `u ^ a - 1` divides, in `ℤ_ℓ`, the `ℓ`-part of
`D.chosenGroupOrder`, the product of the orders of `GL (D.r * D.t)` over the residue fields of the
chosen places. -/
lemma exists_cyclotomicChar_pow_sub_one_dvd_pow_padicValNat {P : Parameters} (D : Data P) (ℓ : ℕ)
    [ThePrime ℓ] :
    ∃ φ : AbsGal D, ∀ a ∈ Set.Ioo 0 D.t,
      (cyclotomicChar Ω ℓ φ ^ a).val - 1 ∣ ℓ ^ padicValNat ℓ D.chosenGroupOrder := by
  -- Take a Frobenius at a place `v` of norm `D.levelPrime i` not above `ℓ`.
  obtain ⟨v, i, -, ⟨-, hv⟩, hq⟩ : ∃ (v : FinPlace D.E) (i : Fin 2),
      D.IsChosen v ∧ v ∈ placesAboveM D \ placesDividing D.E ℓ ∧ v.q = D.levelPrime i :=
    exists_chosen_notMem_placesDividing D ℓ
  obtain ⟨φ, hφ⟩ : ∃ φ : AbsGal D, IsFrob (placeOver v) v.q φ :=
    v.isPlaceOver_placeOver.exists_isFrob (AbsGal D)
  have h_cyc : (cyclotomicChar Ω ℓ φ).val = D.levelPrime i := by
    rw [hφ.cyclotomicChar_eq ℓ (v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2 hv), hq]
  refine ⟨φ, fun a ⟨ha_pos, ha_lt⟩ ↦ ?_⟩
  have h_dvd : D.levelPrime i ^ a - 1 ∣ D.chosenGroupOrder :=
    levelPrime_pow_sub_one_dvd_chosenGroupOrder D ⟨ha_pos, ha_lt.le.trans D.nat_le_of_hasLogBound⟩
  calc (cyclotomicChar Ω ℓ φ ^ a).val - 1
      = ((D.levelPrime i ^ a - 1 : ℕ) : ℤ_[ℓ]) := by simp [h_cyc, NeZero.pos]
    _ ∣ (D.chosenGroupOrder : ℤ_[ℓ]) := Nat.cast_dvd_cast h_dvd
    _ ∣ ℓ ^ padicValNat ℓ D.chosenGroupOrder := by
      -- a nonzero `ℓ`-adic integer is a unit times the power of `ℓ` given by its valuation
      have h_ne : (D.chosenGroupOrder : ℤ_[ℓ]) ≠ 0 := NeZero.out
      rw [Nat.padicValNat_def]
      simpa [PadicInt.valuation] using (unitCoeff_spec h_ne).dvd

/-- There are `h`, at most the `ℓ`-adic valuation of `D.chosenGroupOrder` and zero unless
`ℓ ≤ D.halfGap ^ 2`, and a topological generator `γ` of the Galois group of `D.E` modulo the kernel
of the cyclotomic character such that `u ^ a - 1` divides `ℓ ^ h` in `ℤ_ℓ` for `0 < a < D.t`, where
`u` is the cyclotomic character of `γ`. -/
lemma exists_cyclotomicChar_pow_sub_one_dvd {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ] :
    ∃ h ≤ padicValNat ℓ D.chosenGroupOrder,
      (ℓ ≤ D.halfGap ^ 2 ∨ h = 0) ∧
      ∃ γ : AbsGal D, (cyclotomicChar Ω ℓ).IsGeneratorModKer γ ∧
        ∀ a ∈ Set.Ioo 0 D.t, (cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ ℓ ^ h := by
  have h_four : (2 ^ 2 : ℤ_[ℓ]) = 4 := by norm_num
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : AbsGal D, (cyclotomicChar Ω ℓ).IsGeneratorModKer g₀ :=
    exists_isGeneratorModKer (continuous_cyclotomicChar ℓ) fun g ↦ by
      simpa [h_four] using four_dvd_cyclotomicChar_sub_one g
  -- Any `γ` with the divisibility may be replaced by the generator `g₀`.
  have h_gen (a : ℕ) (γ : AbsGal D) :
      (cyclotomicChar Ω ℓ g₀ ^ a).val - 1 ∣ (cyclotomicChar Ω ℓ γ ^ a).val - 1 :=
    hg₀.pow_sub_one_dvd (continuous_cyclotomicChar ℓ) a γ
  rcases lt_or_ge (D.halfGap ^ 2) ℓ with hℓ | hℓ
  · obtain ⟨γ, hγ⟩ := exists_isUnit_cyclotomicChar_pow_sub_one D hℓ
    exact ⟨0, bot_le, .inr rfl, g₀, hg₀, fun a ha ↦ (h_gen a γ).trans (hγ a ha).dvd⟩
  · obtain ⟨φ, hφ⟩ := exists_cyclotomicChar_pow_sub_one_dvd_pow_padicValNat D ℓ
    exact ⟨padicValNat ℓ D.chosenGroupOrder, le_rfl, .inl hℓ, g₀, hg₀,
      fun a ha ↦ (h_gen a φ).trans (hφ a ha)⟩

/-- The system `x` (an isotypic space of forms for the descent pair `O`) is a weak lift: at every
Galois element the characteristic polynomial of its normalised representation has the root `1`. -/
def IsWeakLift {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair D.E r n)
    (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) : Prop :=
  ∀ g : AbsGal D, (normalisedRep O x.galRep g).val.charpoly.IsRoot 1

/-- The form `v` of the descent pair `O` is a nonzero form of the isotypic space `x`. -/
structure IsNonzeroIn {P : Parameters} {D : Data P} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {O : DescentPair D.E r n} (v : O.FormV)
    (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) : Prop where
  /-- The algebraic form `v.toSmoothForm` of `v` lies in `x`. -/
  mem : v.toSmoothForm ∈ x.val
  /-- The algebraic form `v.toSmoothForm` of `v` is not zero. -/
  ne_zero : v.toSmoothForm ≠ 0
/-- The system `x` lifts a row `R` (`IsMainSummandLike`: a representation of rank `r` with the
properties of a main summand): the trace of its normalised representation is that of `R` twisted
by `ϑ.invAvatar` plus the powers `e < O.rankDiff` of the inverse cyclotomic character. The twist
has a lattice on which some `γ` acts by a scalar `y` and, if `x = x₀`, its Selmer group with
divisible coefficients has length at most `sel`. -/
abbrev IsLiftWithTwistedLattice {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair D.E r n)
    (ϑ : D.Twist) (sel : ENNReal)
    (x₀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) : Prop :=
  ∃ (wt : (D.E →+* ℂ) → Multiset ℤ) (R : GalRep ℓ D.E r),
    IsMainSummandLike (n := r) D O.rankDiff wt R ∧
    HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x.galRep) ∧
    ∃ (γ : Gal(Ω/D.E)) (y : intQpBar ℓ), HasTwistedLattice ϑ.invAvatar R γ y ∧
      (x = x₀ → HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ y sel)


/-- The bound `sel + 2 t′ ram + r′ loc + err` for the valuations of the eigenvalues of the operator
that clears denominators. Here `r′ = card r`, `t′ = O.rankDiff`, `loc = localDefectBound D ℓ` and
`err = denominatorError D ℓ`; `ram` bounds the ramification of the twist and `sel` the lengths of
the Selmer groups. -/
noncomputable def liftValuationBound {P : Parameters} {D : Data P} (ℓ : ℕ) [ThePrime ℓ]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair D.E r n)
    (ram sel : ENNReal) : ENNReal :=
  sel + 2 * O.rankDiff * ram + card r * localDefectBound D ℓ + denominatorError D ℓ

/-- Let `ϑ` be an auxiliary twist of the data `D`, with ramification at most `ram` (`IsAuxTwist`):
the places of `ϑ.Q` and their conjugates avoid `badPlaces D ℓ`, and `ϑ.invAvatar`, the `ℓ`-adic
Galois character of `ϑ⁻¹`, is anticyclotomic with modulus `ϑ.Q`. Then `ϑ.invAvatar` kills the
inertia groups at the places in `placesAboveM D`, those above the two primes `D.levelPrime i`. -/
lemma invAvatar_eq_one_of_mem_inertiaAbove {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {ϑ : D.Twist} {ram : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram) {γ : AbsGal D}
    (hγ : γ ∈ inertiaAbove (placesAboveM D)) : ϑ.invAvatar γ = 1 := by
  obtain ⟨v, hv, h_inertia⟩ := hγ
  obtain ⟨h_aux : IsAuxiliary (badPlaces D ℓ) ϑ.Q,
    h_anti : IsFromU1 (placesDividing D.E ℓ) ϑ.Q ϑ.invAvatar, -⟩ := hϑ
  -- The place `v` is bad, and neither a place of an auxiliary set nor its conjugate is.
  have h_bad : v ∈ badPlaces D ℓ := placesDividing_union_subset_badPlaces D ℓ (.inr hv)
  have h_off : v ∉ Set.conjClosure (ϑ.Q : Set (FinPlace D.E)) := by
    rintro (h_mem | h_mem_star)
    · obtain ⟨h_notMem : v ∉ badPlaces D ℓ, -⟩ := h_aux v h_mem
      exact h_notMem h_bad
    · obtain ⟨-, -, -, h_notMem : star (star v) ∉ badPlaces D ℓ⟩ := h_aux (star v) h_mem_star
      exact h_notMem (by rwa [star_star])
  exact h_anti.eq_one_of_mem_inertiaAbove γ ⟨v, h_off, h_inertia⟩

/-- Let `ϑ` be an auxiliary twist of ramification at most `ram` and `B` base data whose systems, the
Hecke eigenspaces of level `![]`, have normalised Galois representations with integral
characteristic polynomials. Let `R` be a row of weights `wt` (`IsMainSummandLike`). For every `ν`
and `g` there is `δ` with trivial cyclotomic character such that, along the filter `mostFrobeniiAt`
at `δ ^ ℓ ^ ν * g`, a place `y.place` with Frobenius `y.frob` satisfies: (a) the place avoids
`badPlaces D ℓ` and is off the base level; (b) if the system `x` is a weak lift and its polynomial
at the Frobenius is congruent to `∏ (X - cyclotomicInv φ ^ i)`, `φ = y.frob`, `i < O.rankDiff`,
times some `S` with `1 ≤ ‖S 1‖`, then its Hecke polynomial at the place, with the variable rescaled
by `normalizingAvatar O φ` read in `ℂ` by the fixed isomorphism `ιℓ`, is the chain `∏ (X - q ^ i)`,
`q` the norm of the place, times a divisor of an integral `e` with `e 1 = 1`; (c) the characteristic
polynomial of the twist of `R` by `ϑ.invAvatar` at the Frobenius has a value of norm at least `1` at
`1`. -/
lemma exists_eventually_hasRootChain_mostFrobeniiAt {P : Parameters} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} {ϑ : D.Twist} {ram : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder)
    (h_int : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/D.E)) (i : ℕ),
      ‖(normalisedRep O x.val.galRep g).val.charpoly.coeff i‖ ≤ 1)
    {wt : (D.E →+* ℂ) → Multiset ℤ} {R : GalRep ℓ D.E r} (hR : IsMainSummandLike D O.rankDiff wt R)
    (ν : ℕ) (g : AbsGal D) :
    ∃ δ : Gal(Ω/D.E), cyclotomicChar Ω ℓ δ = 1 ∧
      ∀ᶠ y : FrobeniusDatum D.E in mostFrobeniiAt D.E (δ ^ ℓ ^ ν * g),
        -- (a)
        y.place ∉ badPlaces D ℓ ∧
        B.IsOffLevel ![] y.place ∧
        -- (b)
        (∀ x : B.Eigensystem ![], IsWeakLift O x.val →
          ∀ S : (PadicAlgCl ℓ)[X], 1 ≤ ‖S.eval 1‖ →
          (∀ k : ℕ, ‖(normalisedRep O x.val.galRep y.frob).val.charpoly.coeff k -
            (S * ∏ i ∈ Finset.range O.rankDiff,
              (X - C (cyclotomicInv ℓ D.E (PadicAlgCl ℓ) y.frob ^ i))).coeff k‖ < 1) →
          ∃ e : EllAdicIntegers[X],
            HasRootChain (x.val.heckePolyAt y.place) (e.map (algebraMap EllAdicIntegers ℂ))
              y.place.q (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ O.rankDiff ∧
            e.eval 1 = 1) ∧
        -- (c)
        1 ≤ ‖(ϑ.invAvatar y.frob • (R y.frob).val).charpoly.eval 1‖ := by
  -- The inertial `γ` acts on `R` by a scalar `y` of residually large order and is killed by the
  -- twist and by the cyclotomic character.
  obtain ⟨γ, ⟨v, ⟨hv_above, hv_off⟩, h_inertia⟩, y, hγy, hy⟩ :
      ∃ γ ∈ inertiaAbove (placesAboveM D \ placesDividing D.E ℓ),
      ∃ y : PadicAlgCl ℓ, (R γ : Matrix r r (PadicAlgCl ℓ)) = y • 1 ∧
        ∀ a j : ℕ, j ∈ Set.Icc 1 (4 * card r + 2) → ‖(y ^ ℓ ^ a) ^ j - 1‖ = 1 := by
    simpa only [pow_mul] using hR.exists_scalar_inertia
  have h_twist : ϑ.invAvatar γ = 1 :=
    invAvatar_eq_one_of_mem_inertiaAbove hϑ ⟨v, hv_above, h_inertia⟩
  have h_cyc : cyclotomicChar Ω ℓ γ = 1 :=
    cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨v, hv_off, h_inertia⟩
  -- Multiplying by a suitable power of `γ` moves the eigenvalues of the twist `T` away from `1`.
  let T (φ : AbsGal D) : Matrix r r (PadicAlgCl ℓ) := ϑ.invAvatar φ • (R φ).val
  have hT_cont : Continuous T := by
    obtain ⟨-, h_anti : IsFromU1 (placesDividing D.E ℓ) ϑ.Q ϑ.invAvatar, -⟩ := hϑ
    exact h_anti.isLocallyConstant.continuous.smul (continuous_val.comp hR.continuous)
  have hT_scale (i : ℕ) : T ((γ ^ i) ^ ℓ ^ ν * g) = (y ^ ℓ ^ ν) ^ i • T g := by
    simp [T, h_twist, hγy, _root_.smul_pow, smul_comm (ϑ.invAvatar g), pow_right_comm y]
  obtain ⟨i, hi⟩ : ∃ i : ℕ, ∀ᶠ φ : AbsGal D in nhds ((γ ^ i) ^ ℓ ^ ν * g),
      1 ≤ ‖(T φ).charpoly.eval 1‖ :=
    exists_eventually_one_le_norm_eval_charpoly hT_cont _ hT_scale (hy ν)
  let F : Filter (FrobeniusDatum D.E) := mostFrobeniiAt D.E ((γ ^ i) ^ ℓ ^ ν * g)
  have hF : F ≤ mostFrobenii D.E := inf_le_left
  have h_good : ∀ᶠ z : FrobeniusDatum D.E in F, z.place ∉ badPlaces D ℓ :=
    hF (eventually_mostFrobenii (badPlaces D ℓ).eventually_cofinite_notMem fun _ hz ↦ hz)
  have h_offLevel : ∀ᶠ z : FrobeniusDatum D.E in F, B.IsOffLevel ![] z.place :=
    hF (eventually_mostFrobenii B.eventually_isOffLevel fun _ hz ↦ hz)
  have h_away : ∀ᶠ z : FrobeniusDatum D.E in F, 1 ≤ ‖(T z.frob).charpoly.eval 1‖ :=
    mem_inf_of_right (preimage_mem_comap hi)
  refine ⟨γ ^ i, by simp [h_cyc], h_good.and (h_offLevel.and (.and ?_ h_away))⟩
  -- (b) concerns finitely many systems `x`.
  refine eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun h_weak ↦ ?_
  obtain ⟨f, ⟨hf, -⟩, hf_ne⟩ := x.prop
  exact hF (eventually_exists_hasRootChain hf hf_ne h_weak (h_int x))

/-- The auxiliary places of the Taylor–Wiles method. Let the types `c` form a lift setting for the
pair of hermitian spaces `O` and the auxiliary twist `ϑ` of ramification at most `ram`, and let the
systems of the base data `B` have integral characteristic polynomials. Let `x₀` lift the row `R` of
weights `wt`: the trace of its normalised representation is that of the twist of `R` plus the powers
`cyclotomicInv ^ e`, `e < O.rankDiff` (`HasLiftTrace`). Let `g₁` generate the Galois group of `D.E`
topologically modulo the kernel of the cyclotomic character, let `u ^ a - 1` divide `ℓ ^ h` in `ℤ_ℓ`
for `0 < a < D.t = 5 * D.r`, where `u` is the cyclotomic character of `g₁`, and let
`ℓ ≤ D.halfGap ^ 2` (`D.halfGap = D.r ^ 8`) or `h = 0`. Then there are a finite linear order `J` and
a monotone map `exponent` to the exponents `0 < e < O.rankDiff` such that for each `ν > 0` some
places `Q` of norm `1` modulo `ℓ ^ ν`, indexed by `J`, satisfy: (a) they form a triangle for the
generator `g₁⁻¹` (`IsPrimeTriangle`): the Frobenius elements of exponent `e` and finitely many test
points detect the Galois cohomology classes of twist `-e` unramified off `ℓ`, the powers `u ^ e`
being separated up to `ℓ ^ (D.halfGap * h)`, with total loss `D.halfGap ^ 22 * h`; (b) they avoid
`badPlaces D ℓ` and are off the base level, so are unramified for the forms of `B`; (c) for every
weak lift `x` of base level congruent to `x₀`, the Hecke polynomial at the place of index `j` and
norm `q`, with the variable rescaled by the normalising character, is the chain `∏ (X - q ^ i)`,
`i < O.rankDiff`, times a divisor of an integral `e j` that has value `1` at `1` and does not depend
on `x`. -/
lemma exists_taylorWilesPlaces_hasRootChain {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
    {ram : ENNReal} (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder)
    (h_int : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/D.E)) (i : ℕ),
      ‖(normalisedRep O x.val.galRep g).val.charpoly.coeff i‖ ≤ 1)
    {x₀ : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)} {wt : (D.E →+* ℂ) → Multiset ℤ}
    {R : GalRep ℓ D.E r} (hR : IsMainSummandLike D O.rankDiff wt R)
    (h_trace : HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x₀.galRep))
    {h : ℕ} {g₁ : AbsGal D} (hℓ : ℓ ≤ D.halfGap ^ 2 ∨ h = 0)
    (hg₁_gen : (cyclotomicChar Ω ℓ).IsGeneratorModKer g₁)
    (hg₁ : ∀ a ∈ Set.Ioo 0 D.t, (cyclotomicChar Ω ℓ g₁ ^ a).val - 1 ∣ ℓ ^ h) :
    ∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J)
      (exponent : J →o {e : Fin O.rankDiff // 0 < (e : ℕ)}),
      ∀ ν > (0 : ℕ), ∃ Q : TaylorWilesPlaces D.E J (ℓ ^ ν),
      -- (a)
      IsPrimeTriangle ν Q.place (fun j : J ↦ (Q.frobData j).isPlaceOver.tameGenerator)
        (fun j : J ↦ (Q.frobData j).frob) g₁⁻¹ O.rankDiff exponent (D.halfGap * h)
        (D.halfGap ^ 22 * h) ∧
      -- (b)
      (∀ j : J, Q.place j ∉ badPlaces D ℓ) ∧
      (∀ j : J, B.IsOffLevel ![] (Q.place j)) ∧
      -- (c)
      ∃ e : J → EllAdicIntegers[X], (∀ j : J, (e j).eval 1 = 1) ∧
        ∀ (j : J) (x : B.Eigensystem ![]),
        (∀ (g : Gal(Ω/D.E)) (k : ℕ), ‖(normalisedRep O x.val.galRep g).val.charpoly.coeff k -
          (normalisedRep O x₀.galRep g).val.charpoly.coeff k‖ < 1) →
        IsWeakLift O x.val →
        HasRootChain (x.val.heckePolyAt (Q.place j)) ((e j).map (algebraMap EllAdicIntegers ℂ))
          (Q.place j).q (ιℓ.symm (normalizingAvatar O (Q.frobData j).frob).val)⁻¹ O.rankDiff := by
  -- Apply `exists_isPrimeTriangle` to the set `W` of
  -- `exists_eventually_hasRootChain_mostFrobeniiAt`, and take for `e j` the product of the
  -- polynomials that `W` gives for the finitely many `x`.
  let χ (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) (g : Gal(Ω/D.E)) :
    (PadicAlgCl ℓ)[X] :=
    (normalisedRep O x.galRep g).val.charpoly
  let chain (g : Gal(Ω/D.E)) : (PadicAlgCl ℓ)[X] :=
    ∏ i ∈ Finset.range O.rankDiff, (X - C (cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ i))
  let twisted (g : Gal(Ω/D.E)) : (PadicAlgCl ℓ)[X] := (ϑ.invAvatar g • (R g).val).charpoly
  let Near : Type := {x : B.Eigensystem ![] //
    (∀ (g : Gal(Ω/D.E)) (k : ℕ), ‖(χ x g).coeff k - (χ x₀ g).coeff k‖ < 1) ∧ IsWeakLift O x.val}
  let HasShape (x : B.Eigensystem ![]) (y : FrobeniusDatum D.E) (e : EllAdicIntegers[X]) : Prop :=
    HasRootChain (x.val.heckePolyAt y.place) (e.map (algebraMap EllAdicIntegers ℂ)) y.place.q
      (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ O.rankDiff
  let W : Set (FrobeniusDatum D.E) := {y | y.place ∉ badPlaces D ℓ ∧ B.IsOffLevel ![] y.place ∧
    (∀ x : B.Eigensystem ![], IsWeakLift O x.val → ∀ S : (PadicAlgCl ℓ)[X], 1 ≤ ‖S.eval 1‖ →
      (∀ k : ℕ, ‖(χ x y.frob).coeff k - (S * chain y.frob).coeff k‖ < 1) →
      ∃ e : EllAdicIntegers[X], HasShape x y e ∧ e.eval 1 = 1) ∧
    1 ≤ ‖(twisted y.frob).eval 1‖}
  have hW (ν : ℕ) (g : AbsGal D) : ∃ δ : Gal(Ω/D.E), cyclotomicChar Ω ℓ δ = 1 ∧
      W ∈ mostFrobeniiAt D.E (δ ^ ℓ ^ ν * g) :=
    exists_eventually_hasRootChain_mostFrobeniiAt hϑ B h_int hR ν g
  obtain ⟨-, h_rank⟩ : card r ≤ D.r ∧ O.rankDiff ≤ D.t := hc.rank_le
  have h_gap : D.cyclotomicConductor + O.rankDiff < D.halfGap := by
    grw [h_rank]
    exact D.nat_lt_of_hasLogBound
  have h_inf_places : 4 ≤ D.f :=
    calc 4 ≤ D.m ^ 22 := D.nat_le_of_hasLogBound
      _ ≤ D.f := D.f_mem_Icc.1
  obtain ⟨J, hJ_fin, hJ_ord, exponent, h_places⟩ := exists_isPrimeTriangle O.rankDiff
    D.algebraMap_mem_cycloField h_gap hg₁_gen
    (fun a ha ↦ hg₁ a (Set.Ioo_subset_Ioo_right h_rank ha)) hℓ h_inf_places hW
  refine ⟨J, hJ_fin, hJ_ord, exponent, fun ν hν ↦ ?_⟩
  obtain ⟨Q, h_triangle, hQ : ∀ j : J, Q.frobData j ∈ W⟩ := h_places ν hν
  -- The polynomials of `x₀` are those of the twist of `R` times the chain, as the traces of all
  -- powers agree.
  have hx₀ (g : AbsGal D) : χ x₀ g = twisted g * chain g := by
    refine charpoly_eq_mul_of_trace_pow_add _ _ _ fun k ↦ ?_
    simpa [_root_.smul_pow, pow_right_comm] using h_trace (g ^ k)
  have h_good (j : J) : Q.place j ∉ badPlaces D ℓ := by
    obtain ⟨h_notMem, -⟩ := hQ j
    exact h_notMem
  have h_offLevel (j : J) : B.IsOffLevel ![] (Q.place j) := by
    obtain ⟨-, h_off, -⟩ := hQ j
    exact h_off
  -- So the condition in `W` applies with `S` the polynomial of the twist.
  have h_shape (j : J) (x : Near) :
      ∃ e : EllAdicIntegers[X], HasShape x.val (Q.frobData j) e ∧ e.eval 1 = 1 := by
    obtain ⟨-, -, h_hecke, h_away⟩ := hQ j
    obtain ⟨h_congr, h_weak⟩ := x.prop
    refine h_hecke x h_weak (twisted (Q.frobData j).frob) h_away fun k ↦ ?_
    rw [← hx₀]
    exact h_congr _ k
  choose e h_string he using h_shape
  have : Fintype Near := Fintype.ofFinite Near
  refine ⟨Q, h_triangle, h_good, h_offLevel, fun j ↦ ∏ x : Near, e j x,
    by simp [eval_prod, he], fun j x h_congr h_weak ↦ ?_⟩
  obtain ⟨S, hS, h_dvd⟩ := h_string j ⟨x, h_congr, h_weak⟩
  exact ⟨S, hS, h_dvd.trans (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)))⟩

/-- A continuous representation of a compact group over `ℚ̄_ℓ` keeps a lattice, so its
characteristic polynomials have integral coefficients. -/
lemma norm_charpoly_coeff_le_one_of_continuous {ℓ : ℕ} [ThePrime ℓ] {G n : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Fintype n] [DecidableEq n]
    {ρ : G →* GL n (PadicAlgCl ℓ)} (hρ : Continuous ρ) (g : G) (i : ℕ) :
    ‖(ρ g).val.charpoly.coeff i‖ ≤ 1 := by
  obtain ⟨O, u, hu⟩ : ∃ (O : CoeffRing ℓ) (u : G →* Matrix n n O), IsLatticeIn ρ u :=
    (eventually_exists_isLatticeIn hρ).exists
  simp [hu.charpoly_eq_map]

/-- Let `u x g` be matrices over `ℚ̄_ℓ` with integral characteristic polynomials, and suppose that
for each `x` some `u x g` does not have the eigenvalue `1`. Then for each `x` there is `elt x` such
that `det (1 - u x (elt x))` is a nonzero element `value x` of the valuation ring of `ℚ̄_ℓ`. -/
lemma exists_det_one_sub_ne_zero {ℓ : ℕ} [ThePrime ℓ] {Y G n : Type} [Fintype n] [DecidableEq n]
    (u : Y → G → Matrix n n (PadicAlgCl ℓ))
    (h_int : ∀ (x : Y) (g : G) (i : ℕ), ‖(u x g).charpoly.coeff i‖ ≤ 1)
    (h_reg : ∀ x : Y, ∃ g : G, ¬(u x g).charpoly.IsRoot 1) :
    ∃ (elt : Y → G) (value : Y → EllAdicIntegers),
      (∀ x : Y, algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value x) = (1 - u x (elt x)).det) ∧
      ∀ x : Y, value x ≠ 0 := by
  have h_eval (M : Matrix n n (PadicAlgCl ℓ)) : (1 - M).det = M.charpoly.eval 1 := by
    rw [Matrix.eval_charpoly, map_one]
  have h_exists (x : Y) : ∃ g : G, (1 - u x g).det ≠ 0 := by
    simpa only [h_eval, Polynomial.IsRoot.def] using h_reg x
  choose elt h_elt using h_exists
  have h_mem (x : Y) : (1 - u x (elt x)).det ∈ intQpBar ℓ := by
    rw [h_eval, Polynomial.eval_eq_sum_range]
    have h_coeff (i : ℕ) : (u x (elt x)).charpoly.coeff i ∈ intQpBar ℓ := h_int x (elt x) i
    exact sum_mem fun i _ ↦ mul_mem (h_coeff i) (pow_mem (one_mem _) i)
  let value (x : Y) : EllAdicIntegers := ⟨(1 - u x (elt x)).det, h_mem x⟩
  have h_value (x : Y) :
      algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value x) = (1 - u x (elt x)).det := rfl
  refine ⟨elt, value, h_value, fun x h_zero ↦ h_elt x ?_⟩
  rw [← h_value, h_zero, map_zero]

/-- Let `u x g` be matrices over `ℚ̄_ℓ` with integral characteristic polynomials, `x` in a finite
type. There are finitely many elements `elt k` and nonzero elements `value k` of the valuation ring
of `ℚ̄_ℓ` such that the product of the `value k - det (1 - u x (elt k))` vanishes at every `x` for
which some `u x g` does not have the eigenvalue `1`. -/
lemma exists_prod_sub_det_one_sub_eq_zero {ℓ : ℕ} [ThePrime ℓ] {Y G n : Type} [Finite Y] [Fintype n]
    [DecidableEq n] (u : Y → G → Matrix n n (PadicAlgCl ℓ))
    (h_int : ∀ (x : Y) (g : G) (i : ℕ), ‖(u x g).charpoly.coeff i‖ ≤ 1) :
    ∃ (K : Type) (_ : Fintype K) (elt : K → G) (value : K → EllAdicIntegers),
      (∀ k : K, value k ≠ 0) ∧
      ∀ x : Y, (∃ g : G, ¬(u x g).charpoly.IsRoot 1) →
        ∏ k : K,
          (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value k) - (1 - u x (elt k)).det) = 0 := by
  -- One factor for each such `x`.
  let Reg : Type := {x : Y // ∃ g : G, ¬(u x g).charpoly.IsRoot 1}
  obtain ⟨elt, value, h_value, h_ne⟩ : ∃ (elt : Reg → G) (value : Reg → EllAdicIntegers),
      (∀ x : Reg,
        algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value x) = (1 - u x.val (elt x)).det) ∧
      ∀ x : Reg, value x ≠ 0 :=
    exists_det_one_sub_ne_zero (fun (x : Reg) (g : G) ↦ u x.val g) (fun x ↦ h_int x.val)
      fun x ↦ x.prop
  refine ⟨Reg, Fintype.ofFinite Reg, elt, value, h_ne, fun x hx ↦ ?_⟩
  exact Finset.prod_eq_zero (i := ⟨x, hx⟩) (by simp) (sub_eq_zero.2 (h_value ⟨x, hx⟩))

/-- A nonzero `ℓ`-adic integer divides a positive power of `ℓ`. -/
lemma exists_dvd_prime_pow_succ {ℓ : ℕ} [ThePrime ℓ] {b : EllAdicIntegers} (hb : b.val ≠ 0) :
    ∃ ν : ℕ, b ∣ (ℓ : EllAdicIntegers) ^ (ν + 1) := by
  have h_finite : ellVal (ℓ := ℓ) b.val ≠ ⊤ := by simpa [ellVal] using hb
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ellVal (ℓ := ℓ) b.val < ν := ENNReal.exists_nat_gt h_finite
  have coe_eq (a : EllAdicIntegers) : a.val = algebraMap EllAdicIntegers (PadicAlgCl ℓ) a := rfl
  exact ⟨ν, dvd_iff_ellVal_le.mpr (hν.le.trans (by simp [coe_eq]))⟩

/-- The character `normalizingAvatar O` is unramified away from `ℓ`, so it is trivial at the tame
generator of a place `A` over `w ∤ ℓ`. -/
lemma normalizingAvatar_tameGenerator {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair D.E r n)
    {w : FinPlace D.E} {A : ClosurePlace} (hA : IsPlaceOver A w) (hw : ↑ℓ ∉ w.asIdeal) :
    (normalizingAvatar O hA.tameGenerator : PadicAlgCl ℓ) = 1 := by
  rw [normalizingAvatar_eq_of_isFrob_inv hA hw 0 (inv_mem hA.tameGenerator.prop), pow_zero]

/-- There is a common Ribet element for a finite family `sys` of systems, with normalised Galois
representations `N x`. Assume the following. The types `c` form a lift setting for `O` and the twist
`ϑ`, whose ramification is at most `ram`. The places `w j`, with tame generators `tame j` and
Frobenius elements `φ j`, form a triangle (`IsPrimeTriangle`) with bounds `D.halfGap * h` and
`D.halfGap ^ 22 * h`, where `h` is at most the valuation of `D.chosenGroupOrder`, the product of the
orders of general linear groups over the chosen residue fields. Each `N x` has the weights `wt` and
the type made from `c` and `O.rankDiff` eigenvalues `1` (`IsRepOfType`), and
`(N x g - ϑ.invAvatar g) (N x g - 1) = 0` on inertia above `ϑ.Q` and its conjugate. Each system in
`𝓧` lifts a row with a twisted lattice, and for `sys x₀` the Selmer length of the twisted row is at
most the finite `sel` (`IsLiftWithTwistedLattice`). The module `𝒥` holds `ℓ ^ ν` times all traces of
the `N x`, and the traces of the relations, with polynomials `e j` of value `1` at `1`, that tie
`tame j` to `φ j` (`IsTraceIdeal`). Then one family `f` of polynomials in the `X j` multiplies every
family `x ↦ det (1 - N x g)` into `𝒥`, has on `𝓧` no monomial properly dividing `∏ X j`, and has at
`x₀` a coefficient `d` of `∏ X j` with `D.chosenGroupOrder ^ 2 * d` of valuation at most
`liftValuationBound ℓ O ram sel`. -/
lemma exists_isCommonRibetElement_ellVal_le {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
    {ram : ENNReal} (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    {J : Type} [Fintype J] [LinearOrder J] {ν h : ℕ} {w : J → FinPlace D.E} {tame φ : J → AbsGal D}
    {exponent : J →o {e : Fin O.rankDiff // 0 < (e : ℕ)}} {g₀ : AbsGal D}
    (h_le : h ≤ padicValNat ℓ D.chosenGroupOrder)
    (h_tri : IsPrimeTriangle ν w tame φ g₀ O.rankDiff exponent (D.halfGap * h) (D.halfGap ^ 22 * h))
    {Y : Type} [Fintype Y] {sys : Y → Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    {wt : (D.E →+* ℂ) → Multiset ℤ}
    (h_isRepOfType : ∀ x : Y, IsRepOfType O O.rankDiff wt
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
      (Set.conjClosure ϑ.Q ∪ (Set.range w).conjClosure) (normalisedRep O (sys x).galRep))
    (h_quad : ∀ x : Y, ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
      ((normalisedRep O (sys x).galRep g).val - ϑ.invAvatar g • 1) *
        ((normalisedRep O (sys x).galRep g).val - 1) = 0)
    {𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp))} (x₀ : sys ⁻¹' 𝓧) {sel : ENNReal}
    (h_lift : ∀ x ∈ 𝓧, IsLiftWithTwistedLattice O ϑ sel (sys x₀) x)
    (h_sel_ne_top : sel ≠ ⊤) {S : Subalgebra EllAdicIntegers (Y → MvPolynomial J (PadicAlgCl ℓ))}
    {𝒥 : Submodule S (Y → MvPolynomial J (PadicAlgCl ℓ))} {e : J → EllAdicIntegers[X]}
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : AbsGal D) ↦ (normalisedRep O (sys x).galRep g).val)
      (ℓ ^ ν : EllAdicIntegers) tame φ (fun j : J ↦ j) e)
    (he : ∀ j : J, (e j).eval 1 = 1) :
    ∃ d : PadicAlgCl ℓ,
      IsCommonRibetElement 𝒥
        (fun (g : AbsGal D) (x : Y) ↦ (1 - (normalisedRep O (sys x).galRep g).val).det) x₀ d ∧
      ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * d) ≤ liftValuationBound ℓ O ram sel := by
  choose jumps R hR h_trace γ y h_lattice h_selmer using
    fun x : sys ⁻¹' 𝓧 ↦ h_lift (sys x) x.prop
  obtain ⟨d, hd, hd_le⟩ :=
    ribet_columns hc hϑ h_le h_tri h_isRepOfType h_quad hR h_trace h_lattice h𝒥 he
    x₀ (h_selmer x₀ rfl) h_sel_ne_top
  refine ⟨d, hd, ?_⟩
  calc ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * d)
      ≤ ellVal ((D.chosenGroupOrder : PadicAlgCl ℓ) ^ 2) + ellVal d := ellVal_mul_le
    _ = ellVal d + 2 * padicValNat ℓ D.chosenGroupOrder := by
        rw [ellVal_pow, ellVal_natCast (NeZero.ne _), add_comm, Nat.cast_ofNat]
    _ ≤ liftValuationBound ℓ O ram sel := hd_le

/-- The operator at a base system `x₀ ∈ 𝓧`. Let the types `c` form a lift setting for the pair `O`
and the twist `ϑ`, of ramification at most `ram`. Let each system in `𝓧` lift a row with a twisted
lattice, the Selmer length for `x₀` being at most the finite `sel`. Let `B` be base data. At every
level made of places outside `badPlaces D ℓ`, let each system of `B` have as normalised
representation `N x` one of the weights `wt` and the type made from `c` (`IsRepOfType`), with
`(N x g - ϑ.invAvatar g) (N x g - 1)` zero on inertia above `ϑ.Q` and its conjugate. Then at some
level `L` there are eigenvalues `s` such that: (a) `D.chosenGroupOrder ^ 2 * s x₀` has valuation at
most `liftValuationBound ℓ O ram sel = sel + 2 * O.rankDiff * ram + card r * localDefectBound D
ℓ + denominatorError D ℓ`; (b) if `l` and `y` are forms of base level, `D.chosenGroupOrder • l` is
integral, `y` is supported on `𝓧` and `l`, `y` have the same components outside the base systems
that are not weak lifts (weak lift: all characteristic polynomials have the root `1`), then
`D.chosenGroupOrder • D.chosenGroupOrder • B.diagOp s y` is integral. Here `B.diagOp s` scales each
system `x` by `s x`, and `D.chosenGroupOrder` is the product of the orders of general linear groups
over the chosen residue fields. -/
lemma exists_ellVal_le_and_diagOp_mem_ellIntegralForms {P : Parameters} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
    {ram : ENNReal} (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    {𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp))} {sel : ENNReal}
    {x₀ : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    (h_lift : ∀ x ∈ 𝓧, IsLiftWithTwistedLattice O ϑ sel x₀ x)
    (h_sel_ne_top : sel ≠ ⊤) {wt : (D.E →+* ℂ) → Multiset ℤ}
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder)
    (h_isRepOfType : ∀ (K : Type) [Finite K] (u : K → FinPlace D.E),
      (∀ k : K, u k ∉ badPlaces D ℓ) →
      ∀ x ∈ B.Eigensystem u, IsRepOfType O O.rankDiff wt
        (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
        (Set.conjClosure ϑ.Q ∪ (Set.range u).conjClosure) (normalisedRep O x.galRep))
    (h_quad : ∀ (K : Type) [Finite K] (u : K → FinPlace D.E), (∀ k : K, u k ∉ badPlaces D ℓ) →
      ∀ x ∈ B.Eigensystem u, ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
        ((normalisedRep O x.galRep g).val - ϑ.invAvatar g • 1) *
          ((normalisedRep O x.galRep g).val - 1) = 0)
    (hx₀ : x₀ ∈ 𝓧) (hx₀B : x₀ ∈ B.Eigensystem ![]) :
    ∃ J : Type, ∃ (_ : Finite J) (L : J → FinPlace D.E) (s : B.Eigensystem L → PadicAlgCl ℓ),
      -- (a)
      (∀ x : B.Eigensystem L, x.val = x₀ →
        ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * s x) ≤ liftValuationBound ℓ O ram sel) ∧
      -- (b)
      ∀ l ∈ B.formsOfLevel ![], D.chosenGroupOrder • l ∈ BaseLevel.ellIntegralForms →
        ∀ y ∈ B.formsOfLevel ![],
        (∀ s₁ : B.Eigensystem L → PadicAlgCl ℓ,
          (∀ x : B.Eigensystem L, x.val ∈ 𝓧 → s₁ x = 0) → B.diagOp s₁ y = 0) →
        (∀ s₁ : B.Eigensystem L → PadicAlgCl ℓ,
          (∀ x : B.Eigensystem L, x.val ∈ B.Eigensystem ![] → ¬IsWeakLift O x.val → s₁ x = 0) →
          B.diagOp s₁ l = B.diagOp s₁ y) →
        D.chosenGroupOrder • D.chosenGroupOrder • B.diagOp s y ∈ BaseLevel.ellIntegralForms := by
  -- Apply `exists_diagOp_mem_ellIntegralForms` to the functions `δ g x = det (1 - N x g)` and the
  -- product `δ₀ = ∏ k, (value k - δ (elt k))`, which vanishes at the base systems that are not weak
  -- lifts.
  let N (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) : GalRep ℓ D.E n :=
    normalisedRep O x.galRep
  have h_int {K : Type} [Finite K] {u : K → FinPlace D.E} (hu : ∀ k : K, u k ∉ badPlaces D ℓ)
      (x : B.Eigensystem u) (g : Gal(Ω/D.E)) (i : ℕ) : ‖(N x g).val.charpoly.coeff i‖ ≤ 1 :=
    norm_charpoly_coeff_le_one_of_continuous (h_isRepOfType K u hu x x.prop).continuous g i
  have h_int_base : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/D.E)) (i : ℕ),
      ‖(N x g).val.charpoly.coeff i‖ ≤ 1 := h_int (by simp)
  obtain ⟨K, _, elt, value, h_value_ne, h_factor⟩ :
      ∃ (K : Type) (_ : Fintype K) (elt : K → Gal(Ω/D.E)) (value : K → EllAdicIntegers),
        (∀ k : K, value k ≠ 0) ∧ ∀ x : B.Eigensystem ![], ¬IsWeakLift O x.val →
          ∏ k : K, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value k) -
            (1 - (N x (elt k)).val).det) = 0 := by
    simpa only [IsWeakLift, not_forall] using
      exists_prod_sub_det_one_sub_eq_zero (fun (x : B.Eigensystem ![]) g ↦ (N x g).val) h_int_base
  -- A triangle of places of level `ℓ ^ (ν + 1)`, a power that the constant `bound` divides.
  choose h h_le h_small g₁ hg₁_gen hg₁_dvd using exists_cyclotomicChar_pow_sub_one_dvd D ℓ
  choose τ₀ R₀ hR₀ h_trace₀ _ using h_lift x₀ hx₀
  choose J _ _ exponent h_places using
    exists_taylorWilesPlaces_hasRootChain hc hϑ B h_int_base hR₀ h_trace₀ h_small hg₁_gen hg₁_dvd
  let bound : EllAdicIntegers := (2 * (card n).factorial : ℕ) *
    ((∏ k : K, value k) * D.chosenGroupOrder ^ 2) ^ (card J + 1)
  have h_bound_ne : bound.val ≠ 0 := by
    have coe_eq (a : EllAdicIntegers) : a.val = algebraMap EllAdicIntegers (PadicAlgCl ℓ) a := rfl
    have h_prod : ∏ k : K, (value k).val ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ h_zero ↦ h_value_ne k (Subtype.ext h_zero)
    simpa [bound, NeZero.ne, coe_eq, map_ofNat] using h_prod
  choose ν h_dvd using exists_dvd_prime_pow_succ h_bound_ne
  choose Q h_tri h_good h_offLevel e he h_string using h_places (ν + 1) ν.succ_pos
  -- `N x` is the twist of `x.galRep` by `normalizingAvatar O`, which is continuous, so integral.
  let a : AbsGal D →* EllAdicIntegers :=
    ((coeHom (PadicAlgCl ℓ)).comp (normalizingAvatar O)).codRestrict (intQpBar ℓ)
      fun g ↦ (norm_eq_one_of_continuous (by fun_prop) g).le
  have h_twist : BaseLevel.IsGalRepTwist N a := fun _ _ ↦ rfl
  have h_tame (j : J) : a (Q.frobData j).isPlaceOver.tameGenerator = 1 := by
    obtain ⟨h_notMem, -⟩ := h_tri.isTameGeneratorFamily j
    exact Subtype.ext (normalizingAvatar_tameGenerator O (Q.frobData j).isPlaceOver h_notMem)
  have hx₀Q : x₀ ∈ B.Eigensystem Q.place := by
    obtain ⟨f, ⟨hf_sys, hf_level⟩, hf_ne⟩ := hx₀B
    exact ⟨f, ⟨hf_sys, B.formsOfLevel_base_le Q.place hf_level⟩, hf_ne⟩
  let 𝓨 : Set (B.Eigensystem Q.place) := Subtype.val ⁻¹' 𝓧
  let x₁ : 𝓨 := ⟨⟨x₀, hx₀Q⟩, hx₀⟩
  -- A base system at which `δ₀` does not vanish is a weak lift.
  have h_string' (j : J) (x : B.Eigensystem Q.place) (hx : x.val ∈ B.Eigensystem ![])
      (h_ne : ∏ k : K, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value k) -
        (1 - (N x (elt k)).val).det) ≠ 0)
      (h_cong : BaseLevel.IsCongruent N x.val x₀) :
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((e j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ O.rankDiff :=
    h_string j ⟨x, hx⟩ h_cong (not_not.1 (mt (h_factor ⟨x, hx⟩) h_ne))
  have h_rankDiff : O.rankDiff ≠ 0 := by simpa [Nat.sub_eq_zero_iff_le] using O.rank_lt
  have h_ribet
      (S : Subalgebra EllAdicIntegers (B.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ)))
      (𝒥 : Submodule S (B.Eigensystem Q.place → MvPolynomial J (PadicAlgCl ℓ)))
      (h𝒥 : IsTraceIdeal 𝒥 (fun x g ↦ (N x.val g).val) (ℓ ^ (ν + 1) : EllAdicIntegers)
        (fun j ↦ (Q.frobData j).isPlaceOver.tameGenerator) (fun j ↦ (Q.frobData j).frob)
        (fun j ↦ j) e) :
      ∃ d : PadicAlgCl ℓ, IsCommonRibetElement 𝒥
          (fun (g : Gal(Ω/D.E)) (x : B.Eigensystem Q.place) ↦ (1 - (N x.val g).val).det) x₁ d ∧
        ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * d) ≤ liftValuationBound ℓ O ram sel :=
    exists_isCommonRibetElement_ellVal_le hc hϑ h_le h_tri (𝓧 := 𝓧)
      (sys := fun x : B.Eigensystem Q.place ↦ x.val)
      (fun x ↦ h_isRepOfType J Q.place h_good x x.prop) (fun x ↦ h_quad J Q.place h_good x x.prop)
      x₁ h_lift h_sel_ne_top h𝒥 he
  refine (B.exists_diagOp_mem_ellIntegralForms Q h_offLevel h_twist h_tame
    (fun (g : Gal(Ω/D.E)) (x : B.Eigensystem Q.place) ↦ (1 - (N x.val g).val).det) elt value 𝓨 x₁ e
    h_rankDiff (h_int h_good) h_string' h_dvd h_ribet).elim fun s ⟨h_val, h_op⟩ ↦ ?_
  refine ⟨J, inferInstance, Q.place, s, fun x hx ↦ ?_, fun l hl hl_int y hy h_supp h_agree ↦ ?_⟩
  · obtain rfl : x = x₁ := Subtype.ext hx
    exact h_val
  · refine h_op l hl D.chosenGroupOrder hl_int y hy h_supp fun s' hs' ↦ ?_
    exact h_agree s' fun x hx h_not_weak ↦ hs' x (h_factor ⟨x, hx⟩ h_not_weak)

/-- There is a split place `w`, off the places of `O` and their conjugates, at which the Hecke
polynomial operator, evaluated at the number `O.liftHeckeRoot w` (the inverse of the largest root
`υ q ^ (O.rankDiff - 1)` of the chain that a theta lift has in its Hecke polynomial, with `q` the
norm of `w` and `υ` the Frobenius value of `O.charW`), kills every nonzero form `v` of base level
that lies in a system `x` which is a weak lift: at every Galois element the characteristic
polynomial of the normalised representation of `x` has the root `1`. -/
lemma exists_heckePolyOnForms_eq_zero {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp)
      D.chosenGroupOrder) :
    ∃ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure),
      ∀ (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) (v : O.FormV),
      v.toSmoothForm ∈ x.val ⊓ B.formsOfLevel ![] →
      v.toSmoothForm ≠ 0 →
      IsWeakLift O x →
      O.heckePolyOnForms hw hS (O.liftHeckeRoot w) v = 0 := by
  obtain ⟨w, ⟨-, -, hℓ, h_eigen⟩, hw, hS⟩ :
      ∃ w : FinPlace D.E, B.IsOffLevel ![] w ∧ w.IsSplit ∧ w ∉ O.places.conjClosure :=
    ((B.eventually_isOffLevel (L := ![])).and_frequently
      (frequently_isSplit_notMem_places O)).exists
  refine ⟨w, hw, hS, fun x v hv hv₀ h_weak ↦ ?_⟩
  have h_hecke : HasHeckePolyAt (toSmoothForm v :
    Gf D.E n → WeylIndex n (O.columnCount, O.detExp).1 → ℂ) w hw
      (x.heckePolyAt w) :=
    hasHeckePolyAt_of_mem_eigenformsAt (h_eigen x ⟨v.toSmoothForm, hv, hv₀⟩ hv) hw
  -- The numbers `O.charW.frobValue r w * q ^ i`, `i < O.rankDiff`, are roots of the Hecke
  -- polynomial of `v` at `w`. The last of them is `(O.liftHeckeRoot w)⁻¹`, so the reversed
  -- polynomial, by which `O.heckePolyOnForms` acts, vanishes at `O.liftHeckeRoot w`.
  have h_root : (x.heckePolyAt w).IsRoot (O.charW.frobValue r w * w.q ^ (O.rankDiff - 1)) :=
    isRoot_hecke_chain (mem_inf.1 hv).1 hv₀ h_weak hℓ h_hecke (by simp [O.rank_lt])
  obtain ⟨h_fix, t, h_poly, ht⟩ := h_hecke
  have h_root_ne : O.charW.frobValue r w * w.q ^ (O.rankDiff - 1) ≠ 0 := by
    refine mul_ne_zero ?_ (pow_ne_zero _ (Nat.cast_ne_zero.mpr w.q_ne_zero))
    unfold AutChar.frobValue HeckeChar.atUniformizer
    exact mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ (Complex.ofReal_ne_zero.2
      (Real.sqrt_pos.2 (Nat.cast_pos.mpr w.q_pos)).ne'))
  have h_eval : heckePolyEval n w t (O.liftHeckeRoot w) = 0 := by
    rw [h_poly, IsRoot.def, eval_heckePoly w t h_root_ne] at h_root
    rw [DescentPair.liftHeckeRoot]
    exact (mul_eq_zero.1 h_root).resolve_left (pow_ne_zero _ h_root_ne)
  rw [O.heckePolyOnForms_eq_smul hw hS (hasHeckePolynomial_of_heckeSplit h_fix ht), h_eval,
    zero_smul]

-- Keeps definitional checks from unfolding the finite products.
seal Finset.prod in
/-- Let `typeProjection O c` be the action on forms of the idempotent of the tuple of types `c`,
with range in the image of the element `E` of the group algebra. Let `Z` be stable under it and
under the Hecke polynomial operators `O.heckePolyOnForms`, and let `y` be orthogonal to the false
lifts: the forms in `Zᗮ` and the image of `E` that, at some split place, the Hecke polynomial
operator at its lift Hecke root `O.liftHeckeRoot`, the value expected of a lift, kills. If at one
split place `w` this operator kills the nonzero isotypic forms in the range of `typeProjection O c`
that lie outside `M`, then `typeProjection O c` takes the component of `y` orthogonal to `Z` into
`M`. -/
lemma typeProjection_sub_starProjection_mem {P : Parameters} {D : Data P} {r n : Type} [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z M : Submodule ℂ O.FormV} {y : O.FormV}
    (hZ_hecke : ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (ξ : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS ξ).invtSubmodule)
    (hZ_type : Z ∈ (typeProjection O c).invtSubmodule)
    (h_le : (typeProjection O c).range ≤ (O.groupAlgAction E).range)
    (hy : O.IsOrthogonalToFalseLifts E Zᗮ y)
    {w : FinPlace D.E} {hw : star w ≠ w} {hS : w ∉ O.places.conjClosure}
    (h_kill : ∀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp),
      ∀ v ∈ (typeProjection O c).range,
      IsNonzeroIn v x → v ∉ M → O.heckePolyOnForms hw hS (O.liftHeckeRoot w) v = 0) :
    typeProjection O c (y - Z.starProjection y) ∈ M := by
  -- Let `U` be the part of the range orthogonal to `Z`, and `K` the forms in `U` that the Hecke
  -- polynomial kills, which are false lifts. Then `U ⊓ Kᗮ ≤ M`, and the form lies in `U ⊓ Kᗮ`.
  let U : Submodule ℂ O.FormV := (typeProjection O c).range ⊓ Zᗮ
  let K : Submodule ℂ O.FormV := U ⊓ (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).ker
  have hU (u : FinPlace D.E) (hu : star u ≠ u) (hu_off : u ∉ O.places.conjClosure) (ξ : ℂ) :
      U ∈ (O.heckePolyOnForms hu hu_off ξ).invtSubmodule :=
    Sublattice.inf_mem (range_typeProjection_mem_invtSubmodule hu hu_off ξ)
      (orthogonal_mem_invtSubmodule_heckePolyOnForms hZ_hecke u hu hu_off ξ)
  have hK (u : FinPlace D.E) (hu : star u ≠ u) (hu_off : u ∉ O.places.conjClosure) (ξ : ℂ) :
      K ∈ (O.heckePolyOnForms hu hu_off ξ).invtSubmodule := by
    refine Sublattice.inf_mem (hU u hu hu_off ξ) fun v ↦ ?_
    -- The operators at `u` and `w` commute.
    simp +contextual [O.heckePolyOnForms_comm hw]
  have h_inf_le : U ⊓ Kᗮ ≤ M := by
    refine le_of_isotypic_mem (fun u hu hu_off ξ ↦ Sublattice.inf_mem (hU u hu hu_off ξ)
      (orthogonal_mem_invtSubmodule_heckePolyOnForms hK u hu hu_off ξ)) ?_
    rintro x v ⟨⟨hv_range, hv_orth⟩, hv_perp⟩ ⟨hx_mem, hx_ne⟩
    -- An isotypic `v` outside `M` would lie in `K`, so be orthogonal to itself.
    by_contra hM
    have hvK : v ∈ K := ⟨⟨hv_range, hv_orth⟩, h_kill x v hv_range ⟨hx_mem, hx_ne⟩ hM⟩
    exact inner_self_ne_zero.2 (ne_zero_of_map hx_ne) (hv_perp v hvK)
  have h_mem_U : typeProjection O c (y - Z.starProjection y) ∈ U :=
    ⟨mem_range_self _ _,
      isSymmetric_typeProjection.orthogonalComplement_mem_invtSubmodule hZ_type (by simp)⟩
  refine h_inf_le ⟨h_mem_U, ?_⟩
  rintro u ⟨⟨hu_range, hu_orth⟩, hu_ker⟩
  -- `typeProjection O c` is symmetric and fixes `u`; both `y` and its projection to `Z` are
  -- orthogonal to the false lifts at `w`, among which is `u`.
  have h_test : y - Z.starProjection y ∈ (O.falseLiftsAt hw hS E Zᗮ)ᗮ :=
    sub_mem (hy w hw hS) (orthogonal_le inf_le_right (by simp))
  have hu_false : u ∈ O.falseLiftsAt hw hS E Zᗮ := ⟨⟨h_le hu_range, hu_ker⟩, hu_orth⟩
  rw [← isSymmetric_typeProjection, typeProjection_eq_self_of_mem_range hu_range, h_test u hu_false]

/-- A lift generator of `Z`: a form in `Z`, in the range of an apt projection inside the image of
`E`, that lifts a system with a main summand whose twist by `ϑ.invAvatar` has a Selmer group with
divisible coefficients of length at most `sel` (`HasDivisibleSelmerLengthLe`). -/
structure IsLiftGenerator {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    (ϑ : D.Twist) {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    (O : DescentPair D.E r n) (E : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV)
    (sel : ENNReal) (y : O.FormV) : Prop where
  /-- The form lies in `Z`. -/
  mem : y ∈ Z
  /-- The form is in the range of `typeProjection O c` for a type `c` in lift setting, inside the
  image of `E`. -/
  exists_type : ∃ c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X],
    y ∈ (typeProjection O c).range ∧ IsLiftSetting O c ϑ ∧
    (typeProjection O c).range ≤ (O.groupAlgAction E).range
  /-- The form lifts a system with a main summand `R` for a pair `V` with
  `O.u1Char = V.u1Char * ϑ.toAutChar`, and the Selmer group with divisible coefficients of the
  twisted main summand has length at most `sel`. -/
  exists_hasLiftHeckePolynomial : ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial y z ∧
    ∃ (R : GalRep ℓ D.E r) (V : DescentPair D.E r n),
      IsMainSummand V z R ∧ O.u1Char = V.u1Char * ϑ.toAutChar ∧
      ∃ (γ : AbsGal D) (s : intQpBar ℓ), HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ s sel

/-- A lift generator for the bound `sel` on the length of its Selmer group is one for every larger
bound. -/
lemma IsLiftGenerator.mono {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel sel' : ENNReal} {y : O.FormV} (hy : IsLiftGenerator ϑ O E Z sel y) (h_le : sel ≤ sel') :
    IsLiftGenerator ϑ O E Z sel' y := by
  obtain ⟨z, hz, R, V, hR, hμ, γ, s, h_sel⟩ := hy.exists_hasLiftHeckePolynomial
  exact ⟨hy.mem, hy.exists_type, z, hz, R, V, hR, hμ, γ, s, h_sel.mono h_le⟩

/-- A lift (`O.HasLiftHeckePolynomial`: a form whose Hecke polynomials are those of the lift of some
eigenvalues `z`) is an eigenvector of every Hecke polynomial operator, so the span of a set of lifts
is stable under these operators. -/
lemma span_mem_invtSubmodule_heckePolyOnForms {P : Parameters} {D : Data P} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {S : Set O.FormV} (hS : ∀ y ∈ S, ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial y z)
    (w : FinPlace D.E) (hw : star w ≠ w) (hw_off : w ∉ O.places.conjClosure) (ξ : ℂ) :
    span ℂ S ∈ (O.heckePolyOnForms (w := w) hw hw_off ξ).invtSubmodule := by
  refine span_le.2 fun y hy ↦ ?_
  obtain ⟨z, hz⟩ : ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial y z := hS y hy
  change O.heckePolyOnForms hw hw_off ξ y ∈ span ℂ S
  rw [O.heckePolyOnForms_eq_smul hw hw_off (hz w hw hw_off) ξ]
  exact smul_mem _ _ (subset_span hy)

/-- Let `v` be a lift generator (`IsLiftGenerator`) for the pair of hermitian spaces `O`: a form in
`Z`, in the range of `typeProjection O c'` for some tuple of types `c'` compatible with the twist
`ϑ` (a lift setting) and with this range in the image of `E`, that lifts Hecke eigenvalues of a
rank-`r` main summand whose twisted Selmer group has length at most `sel`. Then for every `c`,
either `typeProjection O c` kills `v`, or `v` lies in its range and is a nonzero form of some system
`x`, a space of forms with given Hecke eigenvalues. -/
lemma IsLiftGenerator.typeProjection_eq_zero_or_mem_range {P : Parameters} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel : ENNReal} {v : O.FormV} (hv : IsLiftGenerator ϑ O E Z sel v)
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    typeProjection O c v = 0 ∨
      v ∈ (typeProjection O c).range ∧
      ∃ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp), IsNonzeroIn v x := by
  classical
  refine or_iff_not_imp_left.2 fun h_ne ↦ ⟨?_, ?_⟩
  · obtain ⟨c', hc', -⟩ := hv.exists_type
    obtain rfl : c = c' := by
      by_contra h_label_ne
      have h_orth : typeProjection O c * typeProjection O c' = 0 := by
        rw [← map_mul, tupleIdem_orthogonal.ortho h_label_ne, map_zero]
      apply h_ne
      rw [← typeProjection_eq_self_of_mem_range hc', ← End.mul_apply, h_orth, LinearMap.zero_apply]
    exact hc'
  · -- Otherwise the line of `v` has no nonzero isotypic form, so it lies in the kernel.
    by_contra h_none
    obtain ⟨z, hz, -⟩ := hv.exists_hasLiftHeckePolynomial
    have h_lifts : ∀ y ∈ ({v} : Set O.FormV), ∃ z : FinPlace D.E → ℕ → ℂ,
      O.HasLiftHeckePolynomial y z := by
      rintro y rfl
      exact ⟨z, hz⟩
    have h_line : span ℂ {v} ≤ (typeProjection O c).ker := by
      refine le_of_isotypic_mem (span_mem_invtSubmodule_heckePolyOnForms h_lifts) ?_
      rintro x y hy ⟨hy_mem, hy_ne⟩
      obtain ⟨a, rfl⟩ : ∃ a : ℂ, a • v = y := mem_span_singleton.1 hy
      rw [map_smul] at hy_mem hy_ne
      obtain ⟨ha, hv_ne⟩ := smul_ne_zero_iff.1 hy_ne
      exact absurd ⟨x, (smul_mem_iff _ ha).1 hy_mem, hv_ne⟩ h_none
    exact h_ne (h_line (mem_span_singleton_self v))

/-- Let `v` be a lift generator (`IsLiftGenerator`): a form in `Z`, of a type forming a lift setting
for `ϑ` whose forms all lie in the image of `E`, that lifts Hecke eigenvalues with a main summand
whose twist has a Selmer group of length at most `sel`. Let `v` be a nonzero form of the system `x`.
Then `x` lifts an `r`-dimensional Galois representation `R` with the properties of a main summand
for weights `wt` (`IsMainSummandLike`): the trace of the normalised representation of `x` is that of
`R` twisted by `ϑ.invAvatar`, the avatar of `ϑ⁻¹`, plus the first `O.rankDiff` powers of the inverse
cyclotomic character (`HasLiftTrace`). For some Galois element `γ` that acts on a lattice in the
twist by the scalar `y`, the Selmer group with divisible coefficients of the twist, with auxiliary
places `ϑ.Q`, has length at most `sel`. -/
lemma IsLiftGenerator.exists_isMainSummandLike {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Nonempty n] {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal} {v : O.FormV} (hv : IsLiftGenerator ϑ O E Z sel v)
    {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)} (hvx : IsNonzeroIn v x) :
    ∃ (wt : (D.E →+* ℂ) → Multiset ℤ) (R : GalRep ℓ D.E r),
      IsMainSummandLike (n := r) D O.rankDiff wt R ∧
      HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x.galRep) ∧
      ∃ (γ : AbsGal D) (y : intQpBar ℓ), HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ y sel := by
  obtain ⟨z, hz, R, V, ⟨⟨τ, hR⟩, h_trace⟩, hμ, γ, y, h_sel⟩ := hv.exists_hasLiftHeckePolynomial
  have h_lift : HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x.galRep) :=
    h_trace hμ hz (isEigenform hvx.mem hvx.ne_zero) (attached_galRep hvx.mem hvx.ne_zero)
  -- `V.rankDiff` and `O.rankDiff` are both `card n - card r` by definition.
  have hR_O : IsMainSummandLike D O.rankDiff τ R := hR
  exact ⟨τ, R, hR_O, h_lift, γ, y, h_sel⟩

/-- Let `w` be a split place such that neither `w` nor its conjugate lies in `O.places`, the places
of the level of the pair `O`, and let `ξ` be any complex number. The Hecke polynomial operator at
`w`, evaluated at `ξ`, preserves the span of the lift generators (`IsLiftGenerator`): the forms in
`Z`, of a type compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of
`E`, that lift Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length
at most `sel`. -/
lemma span_isLiftGenerator_mem_invtSubmodule_heckePolyOnForms {P : Parameters} {D : Data P}
    {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal} (w : FinPlace D.E) (hw : star w ≠ w)
    (hw_off : w ∉ O.places.conjClosure) (ξ : ℂ) :
    span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ∈
      (O.heckePolyOnForms (w := w) hw hw_off ξ).invtSubmodule := by
  refine span_mem_invtSubmodule_heckePolyOnForms (fun y hy ↦ ?_) w hw hw_off ξ
  obtain ⟨z, hz, -⟩ := IsLiftGenerator.exists_hasLiftHeckePolynomial hy
  exact ⟨z, hz⟩

/-- For every tuple `c` of types, the action `typeProjection O c` on forms of the idempotent of `c`
preserves the span of the lift generators (`IsLiftGenerator`): the forms in `Z`, of a type
compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of `E`, that lift
Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length at most
`sel`. -/
lemma span_isLiftGenerator_mem_invtSubmodule_typeProjection {P : Parameters} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel : ENNReal}
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ∈ (typeProjection O c).invtSubmodule := by
  refine span_le.2 fun v hv ↦ ?_
  change typeProjection O c v ∈ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}
  obtain h_zero | ⟨h_range, -⟩ := IsLiftGenerator.typeProjection_eq_zero_or_mem_range hv c
  · rw [h_zero]
    exact zero_mem _
  · rw [typeProjection_eq_self_of_mem_range h_range]
    exact subset_span hv

/-- Consider the span of the lift generators (`IsLiftGenerator`): the forms in `Z`, of a type
compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of `E`, that lift
Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length at most
`sel`. It is stable under the Hecke polynomial operators `O.heckePolyOnForms`, at every value `ξ`
and every split place `w` (`star w ≠ w`) such that neither `w` nor its conjugate lies in
`O.places`, the places of the level. It is also stable under `typeProjection O c`, the action on
forms of the idempotent of the tuple of types `c`. -/
lemma span_isLiftGenerator_mem_invtSubmodule {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel : ENNReal} (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    (∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (ξ : ℂ),
      span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ∈
        (O.heckePolyOnForms (w := w) hw hS ξ).invtSubmodule) ∧
    span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ∈ (typeProjection O c).invtSubmodule :=
  ⟨span_isLiftGenerator_mem_invtSubmodule_heckePolyOnForms,
    span_isLiftGenerator_mem_invtSubmodule_typeProjection c⟩

/-- Let the types `c` form a lift setting for the pair `O` and the twist `ϑ`, auxiliary for the bad
places with ramification at most `ram`. Let `Z` be stable under the Hecke polynomials and under
`typeProjection O c`, whose range lies in the image of `E`, and let `y` be orthogonal to the false
lifts: the forms in `Zᗮ` and the image of `E` that a Hecke polynomial at its lift Hecke root kills.
If every nonzero isotypic form in the range of `typeProjection O c` outside `M` belongs to a weak
lift, then `typeProjection O c (y - Z.starProjection y)` lies in `M`. -/
lemma typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts {P : Parameters}
    {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] (ϑ : D.Twist) {ram : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z M : Submodule ℂ O.FormV} {y : O.FormV}
    (hZ_hecke : ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure) (ξ : ℂ),
      Z ∈ (O.heckePolyOnForms (w := w) hw hS ξ).invtSubmodule)
    (hZ_type : Z ∈ (typeProjection O c).invtSubmodule)
    (h_le : (typeProjection O c).range ≤ (O.groupAlgAction E).range)
    (hy : O.IsOrthogonalToFalseLifts E Zᗮ y)
    (h_weak : ∀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp),
      ∀ v ∈ (typeProjection O c).range,
      IsNonzeroIn v x → v ∉ M → IsWeakLift O x) :
    typeProjection O c (y - Z.starProjection y) ∈ M := by
  -- One Hecke polynomial kills the forms of base level whose systems are weak lifts.
  have : Nonempty n := card_pos_iff.1 O.rank_lt.pos
  obtain ⟨h_aux, -⟩ := hϑ
  obtain ⟨B, h_base⟩ : ∃ B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp)
    D.chosenGroupOrder,
      ∀ v ∈ (typeProjection O c).range, v.toSmoothForm ∈ B.formsOfLevel ![] := by
    obtain ⟨_, B, h_base, -⟩ := exists_baseLevel hc h_aux
    exact ⟨B, h_base⟩
  obtain ⟨w, hw, hS, h_kill⟩ := exists_heckePolyOnForms_eq_zero B
  exact typeProjection_sub_starProjection_mem hZ_hecke hZ_type h_le hy fun x v hv hx hM ↦
    h_kill x v ⟨hx.mem, h_base v hv⟩ hx.ne_zero (h_weak x v hv hx hM)

/-- A form is integral at the place of `ℂ_ℓ` given by `ιℓ` (gauge at most `1` everywhere) if and
only if its algebraic form has `ℓ`-integral coordinates at the points integral above `ℓ`. -/
lemma mem_integralForms_ofIso_iff {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {y : O.FormV} :
    y ∈ integralForms (PadicPlace.ofIso ιℓ) ↔ y.toSmoothForm ∈ BaseLevel.ellIntegralForms := by
  constructor
  · intro hy g hg
    -- `using!` reads the value `y g` as the value of the algebraic form of `y`
    simpa [PadicPlace.ιₚ_ofIso]
      using! (weylGauge_le_one_iff (ι := PadicPlace.ofIso ιℓ) (y g) hg).1 (hy g)
  · intro hy
    refine weylGauge_le_one_of_integralAbove (ι := PadicPlace.ofIso ιℓ) _ fun g hg ↦ ?_
    simpa [PadicPlace.ιₚ_ofIso] using! hy g hg

/-- Let `v₀` be a lift generator for the bound `sel` on the Selmer length, and a nonzero form
(`IsNonzeroIn`) of the system `x₀`. Every system `x` that contains a nonzero lift generator, with no
bound on the Selmer length, lifts a row `R` (`IsMainSummandLike`) with a twisted lattice
(`HasTwistedLattice`): the trace of the normalised representation of `x` is that of `R` twisted by
`ϑ.invAvatar`, the avatar of `ϑ⁻¹`, plus the powers `e < O.rankDiff` of the inverse cyclotomic
character, some Galois element acts on a lattice in this twist by a scalar, and for `x = x₀` the
Selmer group with divisible coefficients of the twist can be taken of length at most `sel`. -/
lemma IsLiftGenerator.exists_isMainSummandLike_hasTwistedLattice {P : Parameters} {D : Data P}
    {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] [Nonempty n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV} {sel : ENNReal} {v₀ v : O.FormV}
    {x₀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    (hv₀ : IsLiftGenerator ϑ O E Z sel v₀) (hx₀ : IsNonzeroIn v₀ x₀)
    (hv : IsLiftGenerator ϑ O E Z ⊤ v) (hx : IsNonzeroIn v x) :
    ∃ (wt : (D.E →+* ℂ) → Multiset ℤ) (R : GalRep ℓ D.E r),
      IsMainSummandLike (n := r) D O.rankDiff wt R ∧
      HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x.galRep) ∧
      ∃ (γ : AbsGal D) (y : intQpBar ℓ), HasTwistedLattice ϑ.invAvatar R γ y ∧
        (x = x₀ → HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ y sel) := by
  by_cases h_eq : x = x₀
  · subst h_eq
    obtain ⟨τ, R, hR, h_trace, γ, y, h_sel⟩ := hv₀.exists_isMainSummandLike hx₀
    exact ⟨τ, R, hR, h_trace, γ, y, h_sel.hasTwistedLattice, fun _ ↦ h_sel⟩
  · obtain ⟨τ, R, hR, h_trace, γ, y, h_sel⟩ := hv.exists_isMainSummandLike hx
    exact ⟨τ, R, hR, h_trace, γ, y, h_sel.hasTwistedLattice, fun h ↦ absurd h h_eq⟩

/-- At each system `x`, `B.diagOp s' ∘ toSmoothForm ∘ typeProjection O c` multiplies a form of `x`
in the range of `typeProjection O c` by `ιℓ.symm (s' x)`. -/
lemma diagOp_toSmoothForm_typeProjection {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {B : BaseLevel (stdSpace D.E n) (O.columnCount,
      O.detExp) D.chosenGroupOrder}
    {J : Type} [Finite J] {L : J → FinPlace D.E}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (s' : B.Eigensystem L → PadicAlgCl ℓ) (x : B.Eigensystem L) {v : O.FormV}
    (hv : v ∈ (typeProjection O c).range) (hx : IsNonzeroIn v x.val) :
    B.diagOp s' (typeProjection O c v).toSmoothForm = ιℓ.symm (s' x) • v.toSmoothForm := by
  rw [typeProjection_eq_self_of_mem_range hv]
  exact B.diagOp_apply s' x hx.mem

/-- Let `L` be a family of places and `s` a function on `B.Eigensystem L`, the systems that contain
a nonzero form of level `L` over the base data `B`; the operator `B.diagOp s` scales each such
system `x` by `ιℓ.symm (s x)`. Let the forms of type `c`, the range of `typeProjection O c`, have
base level, and let `s` vanish at every system that contains a nonzero lift generator of `Z` for the
twist `ϑ`. Then `B.diagOp s` kills the component `typeProjection O c z` of type `c` of every form
`z` in the span of these lift generators. -/
lemma diagOp_typeProjection_eq_zero_of_mem_span {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel : ENNReal} {B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder}
    {J : Type} [Finite J] {L : J → FinPlace D.E}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (h_base : ∀ y ∈ (typeProjection O c).range, y.toSmoothForm ∈ B.formsOfLevel ![])
    {s : B.Eigensystem L → PadicAlgCl ℓ}
    (hs : ∀ x : B.Eigensystem L,
      (∃ v : O.FormV, IsLiftGenerator ϑ O E Z sel v ∧ IsNonzeroIn v x.val) → s x = 0)
    {z : O.FormV} (hz : z ∈ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}) :
    B.diagOp s (typeProjection O c z).toSmoothForm = 0 := by
  have h_ker : span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ≤
      (B.diagOp s ∘ₗ toSmoothForm ∘ₗ typeProjection O c).ker := by
    refine span_le.2 fun v hv ↦ mem_ker.2 ?_
    rcases IsLiftGenerator.typeProjection_eq_zero_or_mem_range hv c with h_zero | ⟨hvc, x, hvx⟩
    · simp [h_zero]
    · let x' : B.Eigensystem L :=
        ⟨x, v.toSmoothForm, ⟨hvx.mem, B.formsOfLevel_base_le L (h_base v hvc)⟩, hvx.ne_zero⟩
      simp [diagOp_toSmoothForm_typeProjection s x' hvc hvx, hs x' ⟨v, hv, hvx⟩]
  exact mem_ker.1 (h_ker hz)

/-- An operator for one lift generator. Let `ϑ` have ramification at most `ram` (`IsAuxTwist`), let
`Z` be spanned by lift generators for the bound `⊤`, and let `v₀ ≠ 0` be one for the finite `sel`.
Then a linear map `G` from the forms `O.FormV` to their algebraic forms has every lift generator as
an eigenvector, with an eigenvalue at `v₀` of `ℓ`-adic valuation at most
`liftValuationBound ℓ O ram sel`, which is `sel + 2 * O.rankDiff * ram + card r * localDefectBound D
ℓ + denominatorError D ℓ`. Let `y` be integral at `ιℓ` and orthogonal to the false lifts: the forms
in `Zᗮ` and the image of `E` that, at some split place, the Hecke polynomial at `O.liftHeckeRoot`
kills. Then every form whose algebraic form is `G` of the projection of `y` to `Z` is integral at
`ιℓ`. -/
lemma exists_linearMap_eq_smul_mem_integralForms {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] (ϑ : D.Twist) {ram sel : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z ⊤ y})
    {v₀ : O.FormV} (hv₀ : IsLiftGenerator ϑ O E Z sel v₀) (hv₀_ne : v₀ ≠ 0) :
    ∃ G : O.FormV →ₗ[ℂ] (stdSpace D.E n).forms (O.columnCount, O.detExp),
      (∀ v : O.FormV, IsLiftGenerator ϑ O E Z ⊤ v → ∃ μ : ℂ, G v = μ • v.toSmoothForm) ∧
      (∀ μ : ℂ, G v₀ = μ • v₀.toSmoothForm →
        ellVal (ℓ := ℓ) (ιℓ μ) ≤ liftValuationBound ℓ O ram sel) ∧
      ∀ y : O.FormV, y ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
        ∀ w : O.FormV, w.toSmoothForm = G (Z.starProjection y) →
          w ∈ integralForms (PadicPlace.ofIso ιℓ) := by
  -- For a type `c` of `v₀`, `G` is `D.chosenGroupOrder ^ 2` times
  -- `B.diagOp s ∘ toSmoothForm ∘ typeProjection O c`, with `s` from
  -- `exists_ellVal_le_and_diagOp_mem_ellIntegralForms`.
  set A : Set O.FormV := {y : O.FormV | IsLiftGenerator ϑ O E Z ⊤ y} with hA
  have hZ : span ℂ A = Z := span_eq_of_le _ (fun y hy ↦ IsLiftGenerator.mem hy) h_span
  let 𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) :=
    {x | ∃ v ∈ A, IsNonzeroIn v x}
  choose c hv₀c hc h_le using hv₀.exists_type
  have h_system : ∃ x₀ : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp),
    IsNonzeroIn v₀ x₀ := by
    have h_ne : typeProjection O c v₀ ≠ 0 :=
      (typeProjection_eq_self_of_mem_range hv₀c).trans_ne hv₀_ne
    obtain ⟨-, h_system⟩ := (hv₀.typeProjection_eq_zero_or_mem_range c).resolve_left h_ne
    exact h_system
  choose x₀ hx₀ using h_system
  have : Nonempty n := card_pos_iff.1 O.rank_lt.pos
  choose _ B h_base h_int h_col h_quad using exists_baseLevel hc hϑ.1
  have hx₀_mem : x₀ ∈ 𝓧 := ⟨v₀, hv₀.mono le_top, hx₀⟩
  have hx₀_base : x₀ ∈ B.Eigensystem ![] :=
    ⟨v₀.toSmoothForm, ⟨hx₀.mem, h_base v₀ hv₀c⟩, hx₀.ne_zero⟩
  choose J _ L s h_val h_op using exists_ellVal_le_and_diagOp_mem_ellIntegralForms hc hϑ (𝓧 := 𝓧)
    (x₀ := x₀)
    (fun x ⟨v, hv, hvx⟩ ↦ hv₀.exists_isMainSummandLike_hasTwistedLattice hx₀ hv hvx)
    h_sel_ne_top B h_col h_quad hx₀_mem hx₀_base
  -- `G s'` multiplies a form of type `c` at the system `x` by `s'` at `sys x`.
  let sys {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)} {v : O.FormV}
      (hv : v ∈ (typeProjection O c).range) (hx : IsNonzeroIn v x) : B.Eigensystem L :=
    ⟨x, v.toSmoothForm, ⟨hx.mem, B.formsOfLevel_base_le L (h_base v hv)⟩, hx.ne_zero⟩
  let G (s' : B.Eigensystem L → PadicAlgCl ℓ) :
      O.FormV →ₗ[ℂ] (stdSpace D.E n).forms (O.columnCount, O.detExp) :=
    B.diagOp s' ∘ₗ toSmoothForm ∘ₗ typeProjection O c
  obtain ⟨hT, hZc⟩ :=
    span_isLiftGenerator_mem_invtSubmodule (ϑ := ϑ) (E := E) (Z := Z) (sel := ⊤) c
  rw [← hA, hZ] at hT hZc
  refine ⟨(D.chosenGroupOrder : ℂ) ^ 2 • G s, fun v hv ↦ ?_, fun μ hμ ↦ ?_,
    fun y hy_int hy w hw_eq ↦ ?_⟩
  · rcases hv.typeProjection_eq_zero_or_mem_range c with h_zero | ⟨hvc, x, hvx⟩
    · exact ⟨0, by simp [G, h_zero]⟩
    · exact ⟨(D.chosenGroupOrder : ℂ) ^ 2 * ιℓ.symm (s (sys hvc hvx)),
        by simp [G, diagOp_toSmoothForm_typeProjection s (sys hvc hvx) hvc hvx, smul_smul]⟩
  · -- the eigenvalue at `v₀` is `D.chosenGroupOrder ^ 2` times the value of `s` at `x₀`
    have h_eq : μ = (D.chosenGroupOrder : ℂ) ^ 2 * ιℓ.symm (s (sys hv₀c hx₀)) := by
      refine smul_left_injective ℂ hx₀.ne_zero (hμ.symm.trans ?_)
      simp [G, diagOp_toSmoothForm_typeProjection s (sys hv₀c hx₀) hv₀c hx₀, smul_smul]
    rw [h_eq, map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply]
    exact h_val (sys hv₀c hx₀) rfl
  -- The component of type `c` of the projection of `y` is supported on `𝓧`.
  have h_supp (s' : B.Eigensystem L → PadicAlgCl ℓ)
      (hs' : ∀ x : B.Eigensystem L, x.val ∈ 𝓧 → s' x = 0) : G s' (Z.starProjection y) = 0 :=
    diagOp_typeProjection_eq_zero_of_mem_span h_base hs' (h_span (Z.starProjection_apply_mem y))
  -- It agrees with the component of type `c` of `y` at the weak lifts.
  have h_agree (s' : B.Eigensystem L → PadicAlgCl ℓ)
      (hs' : ∀ x : B.Eigensystem L, x.val ∈ B.Eigensystem ![] → ¬IsWeakLift O x.val → s' x = 0) :
      G s' y = G s' (Z.starProjection y) := by
    refine (LinearMap.sub_mem_ker_iff (f := G s')).1
      (typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts ϑ hϑ hc
      (M := (B.diagOp s' ∘ₗ toSmoothForm).ker) hT hZc h_le hy fun x v hv hx h_notMem ↦ ?_)
    by_contra h_notWeak
    have h_zero : s' (sys hv hx) = 0 :=
      hs' (sys hv hx) ⟨v.toSmoothForm, ⟨hx.mem, h_base v hv⟩, hx.ne_zero⟩ h_notWeak
    exact h_notMem (by simp [B.diagOp_apply s' (sys hv hx) hx.mem, h_zero])
  have h_ell : D.chosenGroupOrder • D.chosenGroupOrder • G s (Z.starProjection y) ∈
      BaseLevel.ellIntegralForms :=
    h_op _ (h_base _ ⟨y, rfl⟩) (h_int y (mem_integralForms_ofIso_iff.1 hy_int)) _
      (h_base _ ⟨Z.starProjection y, rfl⟩) h_supp h_agree
  rw [mem_integralForms_ofIso_iff, hw_eq]
  simpa [sq, mul_smul, Nat.cast_smul_eq_nsmul ℂ] using h_ell

/-- The operator `Λ` on `Z` preserves every eigenspace in `Z` of every Hecke polynomial at a split
place off the places of `O` and their conjugates. -/
def PreservesHeckeEigenspaces {P : Parameters} {D : Data P} {r n : Type} [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n} {Z : Submodule ℂ O.FormV}
    (Λ : Module.End ℂ Z) : Prop :=
  ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hw_off : w ∉ O.places.conjClosure) (ξ a : ℂ) (z : Z),
    O.heckePolyOnForms hw hw_off ξ z = a • (z : O.FormV) →
      O.heckePolyOnForms hw hw_off ξ (Λ z) = a • (Λ z : O.FormV)

/-- An operator on `Z` that is diagonal in a basis of lifts (`O.HasLiftHeckePolynomial`: Hecke
eigenforms that lift some system `z`) preserves the eigenspaces of the Hecke polynomials. -/
lemma preservesHeckeEigenspaces_toLin_diagonal {P : Parameters} {D : Data P} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {Z : Submodule ℂ O.FormV} {m : ℕ} (b : Basis (Fin m) ℂ Z)
    (hb : ∀ k : Fin m, ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial (b k : O.FormV) z)
      (μ : Fin m → ℂ) :
    PreservesHeckeEigenspaces (Matrix.toLin b b (Matrix.diagonal μ)) := by
  intro w hw hw_off ξ a z hz
  -- On `Z` the Hecke polynomial is diagonal in `b` as well, and diagonal operators commute.
  have h_eig (k : Fin m) : ∃ e : ℂ, O.heckePolyOnForms hw hw_off ξ (b k) = e • (b k : O.FormV) := by
    obtain ⟨z_k, hz_k⟩ := hb k
    exact ⟨_, O.heckePolyOnForms_eq_smul hw hw_off (hz_k w hw hw_off) ξ⟩
  choose e he using h_eig
  let T : Module.End ℂ Z := Matrix.toLin b b (Matrix.diagonal e)
  have h_lin : O.heckePolyOnForms hw hw_off ξ ∘ₗ Z.subtype = Z.subtype ∘ₗ T :=
    b.ext fun k ↦ by simp [T, Matrix.diagonal, he]
  have hT (z' : Z) : O.heckePolyOnForms hw hw_off ξ z' = T z' := LinearMap.congr_fun h_lin z'
  have h_comm :
      T * Matrix.toLin b b (Matrix.diagonal μ) = Matrix.toLin b b (Matrix.diagonal μ) * T :=
    b.ext fun k ↦ by simp [T, Matrix.diagonal, smul_smul, mul_comm]
  have hTz : T z = a • z := Subtype.ext ((hT z).symm.trans hz)
  rw [hT, ← Module.End.mul_apply, h_comm, Module.End.mul_apply, hTz, map_smul, Submodule.coe_smul]

/-- Bound for denominators. Let the twist `ϑ` have ramification at most `ram` (`IsAuxTwist`), let
`sel` be finite, and let `Z` be spanned by lift generators: forms in `Z`, of a type compatible with
`ϑ` (a lift setting) inside the image of the group-algebra element `E`, that lift Hecke eigenvalues
with main summands whose twisted Selmer groups with divisible coefficients have length at most
`sel`. Then an operator `Λ` on `Z` preserves the eigenspaces of the Hecke polynomials at the split
places off `O.places.conjClosure`, has eigenvalues of valuation at most
`liftValuationBound ℓ O ram sel`, which is `sel + 2 * O.rankDiff * ram + card r * localDefectBound D
ℓ + denominatorError D ℓ`, and takes to forms integral at `ιℓ` the projections to `Z` of forms
integral at `ιℓ` and orthogonal to the false lifts, which are the forms in `Zᗮ` and the image of `E`
that, at some split place, the Hecke polynomial at `O.liftHeckeRoot`, the value expected of a lift,
kills. Here `ιℓ` is the fixed isomorphism from `ℂ` to the algebraic closure of `ℚ_ℓ`. -/
theorem exists_operator_ellVal_le_liftValuationBound {P : Parameters} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] (ϑ : D.Twist) {ram sel : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}) :
    ∃ Λ : Module.End ℂ Z,
      PreservesHeckeEigenspaces Λ ∧
      (∀ μ : ℂ, Λ.HasEigenvalue μ → ellVal (ℓ := ℓ) (ιℓ μ) ≤ liftValuationBound ℓ O ram sel) ∧
      ∀ y : O.FormV, y ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
        (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ integralForms (PadicPlace.ofIso ιℓ) := by
  -- Choose a basis `b` of `Z` among the lift generators. The operators of
  -- `exists_linearMap_eq_smul_mem_integralForms` for the basis vectors, moved to `Z`, are diagonal
  -- in `b`, and one integral combination of them serves all basis vectors at once
  -- (`exists_diagonal_mem_norm_ge`).
  set A : Set O.FormV := {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}
  let ι : Type := Fin (finrank ℂ (span ℂ A))
  obtain ⟨ω, hωA, hω_span, h_indep⟩ : ∃ ω : ι → O.FormV, (∀ k : ι, ω k ∈ A) ∧
      span ℂ (Set.range ω) = span ℂ A ∧ LinearIndependent ℂ ω :=
    exists_fun_fin_finrank_span_eq ℂ A
  have h_eq : span ℂ (Set.range ω) = Z :=
    hω_span.trans (span_eq_of_le _ (fun y hy ↦ IsLiftGenerator.mem hy) h_span)
  let b : Basis ι ℂ Z := (Basis.span h_indep).map (LinearEquiv.ofEq _ _ h_eq)
  have hb (k : ι) : (b k : O.FormV) = ω k := by simp [b, Basis.span_apply]
  have h_span_top : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z ⊤ y} :=
    h_span.trans (span_mono fun y hy ↦ IsLiftGenerator.mono hy le_top)
  choose G hG_eig hG_bound hG_int using fun k : ι ↦
    exists_linearMap_eq_smul_mem_integralForms ϑ hϑ h_sel_ne_top h_span_top (hωA k)
      (h_indep.ne_zero k)
  have h_eigenvalue (k p : ι) : ∃ μ : ℂ, G k (ω p) = μ • (ω p).toSmoothForm :=
    hG_eig k (ω p) (IsLiftGenerator.mono (hωA p) le_top)
  choose eig h_eig using h_eigenvalue
  let Good : Set (Module.End ℂ Z) := {Λ | ∀ y : O.FormV,
    y ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
      (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ integralForms (PadicPlace.ofIso ιℓ)}
  have h_good (k : ι) : Matrix.toLin b b (Matrix.diagonal (eig k)) ∈ Good := by
    intro y hy_int hy
    -- both sides are linear in the vector of `Z` and agree on the basis `b`
    have h_lin : (toSmoothForm : O.FormV →ₗ[ℂ] (stdSpace D.E n).forms (O.columnCount, O.detExp)) ∘ₗ
        Z.subtype ∘ₗ Matrix.toLin b b (Matrix.diagonal (eig k)) = G k ∘ₗ Z.subtype :=
      b.ext fun p ↦ by simp [Matrix.diagonal, hb, h_eig]
    exact hG_int k y hy_int hy _ (LinearMap.congr_fun h_lin (Z.orthogonalProjectionOnto y))
  have h_comb (G' : ι → Module.End ℂ Z) (d : ι → PadicAlgCl ℓ) (hG' : ∀ p : ι, G' p ∈ Good)
      (hd : ∀ p : ι, ‖d p‖ ≤ 1) : ∑ p : ι, ιℓ.symm (d p) • G' p ∈ Good := by
    intro y hy_int hy
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul]
    have h_nnnorm (p : ι) : ‖d p‖₊ ≤ 1 := hd p
    exact sum_mem fun p _ ↦
      (integralForms _).smul_mem ⟨ιℓ.symm (d p), by simpa [PadicPlace.ιₚ_ofIso] using h_nnnorm p⟩
        (hG' p y hy_int hy)
  obtain ⟨μ, hμ_good, hμ_ge⟩ : ∃ μ : ι → ℂ, Matrix.toLin b b (Matrix.diagonal μ) ∈ Good ∧
      ∀ k : ι, ‖ιℓ (eig k k)‖ ≤ ‖ιℓ (μ k)‖ :=
    exists_diagonal_mem_norm_ge b h_comb eig h_good
  refine ⟨Matrix.toLin b b (Matrix.diagonal μ), ?_, fun ν hν ↦ ?_, hμ_good⟩
  · refine preservesHeckeEigenspaces_toLin_diagonal b (fun k ↦ ?_) μ
    obtain ⟨z, hz, -⟩ := IsLiftGenerator.exists_hasLiftHeckePolynomial (hωA k)
    exact ⟨z, by rwa [hb]⟩
  · obtain ⟨k, rfl⟩ : ∃ k : ι, μ k = ν := (hasEigenvalue_toLin_diagonal_iff μ b).1 hν
    calc ellVal (ιℓ (μ k)) ≤ ellVal (ιℓ (eig k k)) := ellVal_le_ellVal (hμ_ge k)
      _ ≤ liftValuationBound ℓ O ram sel := hG_bound k (eig k k) (h_eig k k)

/-- If `N * ιℓ μ` has `ℓ`-adic valuation at most `B` for every eigenvalue `μ` of `Λ`, then the
determinant of `N • Λ` has `ℓ`-adic norm at least `exp (-(finrank ℂ Z * (B * log ℓ)))`. -/
lemma exp_le_norm_det_smul_of_ellVal_le {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] [Module.Finite ℂ Z] (N : ℕ) (Λ : Module.End ℂ Z) (B : NNReal)
    (h_eig : ∀ μ : ℂ, Λ.HasEigenvalue μ → ellVal ((N : PadicAlgCl ℓ) * ιℓ μ) ≤ B) :
    exp (-(finrank ℂ Z * (B * log ℓ))) ≤ ‖ιℓ (LinearMap.det ((N : ℂ) • Λ))‖ := by
  -- The determinant is the product of the eigenvalues, each of norm at least `ε = ℓ ^ (-B)`.
  let ε : NNReal := ⟨exp (-(B * log ℓ)), (exp_pos _).le⟩
  have h_rpow : exp (-(B * log ℓ)) = (ℓ : ℝ) ^ (-(B : ℝ)) := by
    simp [rpow_def_of_pos, NeZero.pos, mul_comm]
  have h_eig' (μ : ℂ) (hμ : Λ.HasEigenvalue μ) : ε ≤ ‖(N : PadicAlgCl ℓ) * ιℓ μ‖₊ := by
    change exp (-(B * log ℓ)) ≤ ‖(N : PadicAlgCl ℓ) * ιℓ μ‖
    rw [h_rpow]
    exact ellVal_le_iff.1 (h_eig μ hμ)
  have h_pow : exp (-(finrank ℂ Z * (B * log ℓ))) = exp (-(B * log ℓ)) ^ finrank ℂ Z := by
    rw [← exp_nat_mul, mul_neg]
  rw [h_pow, LinearMap.det_smul, map_mul, map_pow, map_natCast]
  exact_mod_cast pow_finrank_le_nnnorm_det Λ _ h_eig'

/-- The operator form of the bound for denominators with the clearing bound. Let the twist `ϑ` have
ramification at most `twistError ℓ D`, the small number `(4 f + 3) r v_ℓ(N) + 2 ^ (-ℓ)` with
`N = D.chosenGroupOrder`, with respect to the places above `ℓ` and the level (`badPlaces D ℓ`), and
let `Z` be spanned by lift generators (`IsLiftGenerator`): forms in `Z` of suitable type that lift
Hecke eigenvalues with main summands whose twisted Selmer groups have length at most
`twistError ℓ D`. Then some operator `Λ` on `Z` has a determinant of `ℓ`-adic norm at least
`exp (-(finrank ℂ Z * (card r * (β * log ℓ))))`, where `β = clearingBound D ℓ` adds the local
losses, error terms and `v_ℓ(N)`. It takes the projection to `Z` of every form `y'` integral at `ιℓ`
and orthogonal to the false lifts to a form integral at `ιℓ`, whose pairings with the forms integral
at all places above `ℓ` are integral. -/
theorem exists_operator_det_clearingBound {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] (ϑ : D.Twist) (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D))
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z (twistError ℓ D) y}) :
    ∃ Λ : Module.End ℂ Z,
      exp (-(finrank ℂ Z * (card r * (clearingBound D ℓ * log ℓ)))) ≤ ‖ιℓ (LinearMap.det Λ)‖ ∧
      (∀ y' : O.FormV, y' ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y'
        →
        (Λ (Z.orthogonalProjectionOnto y') : O.FormV) ∈ integralForms (PadicPlace.ofIso ιℓ)) ∧
      ∀ y y' : O.FormV, (∀ j : PadicPlace ℓ, y ∈ integralForms j) →
        y' ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y' →
        ‖ιℓ (inner ℂ y (Λ (Z.orthogonalProjectionOnto y') : O.FormV))‖ ≤ 1 := by
  -- If no generator is nonzero, then `Z = ⊥` and the identity serves. Otherwise some generator
  -- exists; its lift-setting type bounds the rank and the automorphism groups, and
  -- `D.chosenGroupOrder • Λ` serves, with `Λ` of `exists_operator_ellVal_le_liftValuationBound`.
  set A : Set O.FormV := {y : O.FormV | IsLiftGenerator ϑ O E Z (twistError ℓ D) y}
  by_cases! h_gen : ∀ v ∈ A, v = 0
  · have h_bot : Z ≤ ⊥ := h_span.trans (span_eq_bot.2 h_gen).le
    have h_rank : finrank ℂ Z = 0 := Submodule.finrank_eq_zero.2 (eq_bot_iff.2 h_bot)
    have h_zero (z : Z) : (z : O.FormV) = 0 := (mem_bot ℂ).1 (h_bot z.prop)
    refine ⟨1, by simp [h_rank], fun y' _ _ ↦ ?_, fun y y' _ _ _ ↦ ?_⟩
    · rw [h_zero]
      exact zero_mem _
    · rw [h_zero, inner_zero_right, map_zero, norm_zero]
      exact zero_le_one
  obtain ⟨v, hv, -⟩ := h_gen
  obtain ⟨c, -, hc, -⟩ := IsLiftGenerator.exists_type hv
  have h_rank_pos : 1 ≤ card r := hc.odd.1.pos
  obtain ⟨h_r_le, h_rankDiff_le⟩ := hc.rank_le
  have h_budget : liftValuationBound ℓ O (twistError ℓ D) (twistError ℓ D) +
      padicValNat ℓ D.chosenGroupOrder ≤ card r * clearingBound D ℓ :=
    add_denominatorError_le_mul_clearingBound ⟨h_rank_pos, h_r_le⟩ h_rankDiff_le le_rfl le_rfl
  obtain ⟨Λ, -, h_eig, h_int⟩ :=
    exists_operator_ellVal_le_liftValuationBound ϑ hϑ ENNReal.coe_ne_top h_span
  refine ⟨(D.chosenGroupOrder : ℂ) • Λ, ?_, fun y' hy' hy'_test ↦ ?_, fun y y' hy hy' hy'_test ↦ ?_⟩
  · -- the determinant is the product of the eigenvalues, each of valuation at most
    -- `card r * clearingBound D ℓ`
    have h_val (μ : ℂ) (hμ : Λ.HasEigenvalue μ) :
        ellVal ((D.chosenGroupOrder : PadicAlgCl ℓ) * ιℓ μ) ≤ card r * clearingBound D ℓ := by
      grw [ellVal_mul_le, ellVal_natCast (NeZero.ne _), h_eig μ hμ, add_comm]
      exact h_budget
    calc exp (-(finrank ℂ Z * (card r * (clearingBound D ℓ * log ℓ))))
        = exp (-(finrank ℂ Z * (((card r * clearingBound D ℓ : NNReal) : ℝ) * log ℓ))) := by
          push_cast
          ring_nf
      _ ≤ ‖ιℓ (LinearMap.det ((D.chosenGroupOrder : ℂ) • Λ))‖ :=
          exp_le_norm_det_smul_of_ellVal_le _ Λ _ h_val
  · -- an integer multiple of an integral form is integral
    rw [LinearMap.smul_apply, Submodule.coe_smul, Nat.cast_smul_eq_nsmul ℂ]
    exact nsmul_mem (h_int y' hy' hy'_test) _
  · -- with the factor `D.chosenGroupOrder` the pairing is integral
    have h_pair : ‖(PadicPlace.ofIso ιℓ).ιₚ
        (D.chosenGroupOrder • inner ℂ y (Λ (Z.orthogonalProjectionOnto y') : O.FormV))‖ ≤ 1 :=
      y.norm_nsmul_inner_le_one _ (PadicPlace.ofIso ιℓ)
        (D.card_classAut_dvd_chosenGroupOrder hc.card_le levelOf_le_stdLevel) (hy _)
        (h_int y' hy' hy'_test)
    rw [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right_eq_smul,
      Nat.cast_smul_eq_nsmul ℂ]
    simpa [PadicPlace.ιₚ_ofIso, ← PadicComplex.norm_extends ℓ D.chosenGroupOrder] using h_pair

/-- Denominators for a good twist. Let `ι.ιℓ` be the isomorphism from `ℂ` to the algebraic closure
of `ℚ_ℓ` that `ι` chooses, and `ψ = ϑ.invAvatar` the `ℓ`-adic avatar of `ϑ⁻¹` for it. Let
`β = clearingBound D ℓ`, the sum of the local losses, the error terms and the valuation of
`D.chosenGroupOrder`; the small number `twistError ℓ D` is one of these terms. Assume: (i) the set
`ϑ.Q` is auxiliary for `ψ` and the places above `ℓ` and the level (`badPlaces D ℓ`), with
ramification at most `twistError ℓ D` (`IsAuxTwist`); (ii) `Z` is spanned by lift generators
(`IsLiftGenerator`): vectors of `Z` of a type `c` that forms a lift setting inside the image of `E`,
each lifting Hecke eigenvalues `z` with a main summand `R` for some pair `V` with
`O.u1Char = V.u1Char * ϑ.toAutChar`, where the Selmer group of `ψ R` with divisible coefficients has
length at most `twistError ℓ D`. Then `DenominatorLe` holds for `E` and `Z` with exponent `β log ℓ`:
some operator on `Z` with determinant of `ℓ`-adic norm at least
`exp (-(finrank ℂ Z * (card r * (β * log ℓ))))` takes the projection to `Z` of each form integral at
`ι.ιℓ` and orthogonal to the false lifts to a form that is integral at `ι.ιℓ` and has integral
pairings with the forms integral at all places above `ℓ`. -/
theorem denominatorLe_clearingBound {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    (ι : PadicIso ℓ) (ϑ : D.Twist)
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D))
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z (twistError ℓ D) y}) :
    DenominatorLe ι.ιℓ O E Z (clearingBound D ℓ * log ℓ) := by
  obtain ⟨Λ, h_det, h_int, h_pair⟩ := exists_operator_det_clearingBound ϑ hϑ h_span
  refine ⟨Λ, h_det, fun y hy hy_test ↦ ⟨?_, fun y' hy' ↦ ?_⟩⟩
  · exact h_int y hy hy_test
  · exact h_pair y' y hy' hy hy_test

end New.Selmer

end GrhPort3

-- Lib.Weil.DualPair.HolomorphicData
section GrhPort4

/-!
# Holomorphic data, functions of a level, and theta kernels modulo 𝔪 as level multipliers

This file sets up vocabulary for holomorphic automorphic functions on a unitary group over the CM
field E. It covers holomorphic data in the Fock space, adelic holomorphy, rapidly decreasing
functions of a given level, and additive characters of matrices modulo 𝔪. It also proves that
multiplication by a theta kernel `New.modKernel` preserves level N. Here the kernel's finite datum
is a function on matrices modulo 𝔪, and 𝔪 is generated by N. This needs the character `b` to have a
tame part that is trivial off the places of 𝔪.

## Main definitions and results

* `New.Rows.holomorphicData`: Fock vectors all of whose matrix coefficients on the first group are
  holomorphic of weight u. `New.Rows.prod_mem_holomorphicData` and
  `New.Rows.mem_holomorphicData_of_highestVector` give such vectors.
* `New.Rows.IsAdelicHol`: adelic functions holomorphic in the archimedean variable.
  `New.Rows.isAdelicHol_pairTheta` passes from a holomorphic vector to its theta kernel.
* `New.Rows.rapidOfLevel`: rapidly decreasing automorphic functions (members of `V.rapidFunctions`)
  of a given level. The set is closed under conjugation, and `New.Rows.mul_sum_mem_rapidOfLevel`
  treats products with linear combinations.
* `New.Rows.mul_modKernel_mem_rapidFunctions`, `New.Rows.mul_modKernel_mem_rapidOfLevel`:
  multiplying by the kernel in the first variable keeps rapid decay, and keeps the level `N` if `N`
  generates the modulus.

Notions from other files:
* `New.PairFock`: The Fock space for the signs s′_i s_j of the pair, at all infinite places.
* `New.Space`: A hermitian space over E; its automorphic functions live on the adelic group `New.G`,
  and `New.Space.IsRapid` is decay faster than every power of the height.
* `New.pairTheta`: The theta kernel θ(ω_{a,b}(g,h)f) of two hermitian spaces; `New.modKernel` is
  this kernel for the datum made of a function on matrices modulo 𝔪 and the Fock vector of a
  polynomial.
* `New.AutChar.HasWeight b e ψ`: The character b has weight e at the infinite places and tame part
  ψ, given by a character of each residue field.

## Relation to the literature

Known result: Harmonic highest vectors for (U(p,q), U(n)) give holomorphic vectors. Proves a special
case: highest vectors, such as products of leading minors, that are killed by each mixed
second derivative ∂²/∂x_{ca}∂x_{cb} with a, b of opposite signs have matrix coefficients that extend
holomorphically with an explicit weight. This hypothesis is stronger than pluriharmonic in the sense
of Kashiwara–Vergne, where only the sums over c must vanish. Source: M. Kashiwara, M. Vergne, On the
Segal–Shale–Weil representations and harmonic polynomials, Invent. Math. 44 (1978) 1–48, III 6.3,
7.2; M. G. Davidson, The harmonic representation of U(p,q) and its connection with the generalized
unit disk, Pacific J. Math. 129 (1987) 33–55.

See also `Lib.Weil.DualPair.ThetaLiftConvergence`.
-/

noncomputable section

/-!
## Holomorphic data, adelic holomorphy, functions of a level, characters

Conventions: `New.IsHolOfWeight s o u` is holomorphy of weight u for the Borel subgroup of the order
o. `New.IsPosFirstOrder s o` says that o is injective and puts the indices of sign +1 first.
`New.realPairWeil γ e` is the real Weil representation of the pair for characters of weights γ and
e.
-/

namespace New.Rows

open NumberField Matrix Norms.L2Operator MeasureTheory Fock Finset Space Submodule Int FockDualPair

variable {E n n' : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] (s : n → ℤˣ) [Fintype n'] [DecidableEq n']
  (s' : n' → ℤˣ) (o : n → ℤ) (u : InfinitePlace E → n → ℤ) (V : Space E n s)
  (γ e : InfinitePlace E → ℤ) (a : 𝓞 E) (F : G E s → ℂ)

/-- The additive character y ↦ ψ(tr(yu)) of matrices modulo 𝔪 attached to the matrix u, with ψ
the chosen primitive additive character of O_E/𝔪. -/
def traceChar [WeilData E] {𝔪 : Modulus E} (u : Matrix n n' 𝔪.ResidueRing)
    (y : Matrix n' n 𝔪.ResidueRing) : ℂ :=
  𝔪.primAddChar (y * u).trace

section

variable {E : Type} [Field E] [NumberField E] (s : n → ℤˣ) (s' : n' → ℤˣ) (o : n → ℤ)
  (u : InfinitePlace E → n → ℤ) (γ e : InfinitePlace E → ℤ)

/-- The coefficient `c_P(h, h') = ⟨v_P, ω(h, h') v_P⟩` of the Fock vector of a polynomial `P`, for
real points of the two groups and characters of weights `γ`, `e`. -/
def polyMatrixCoeff (γ e : InfinitePlace E → ℤ) (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (h : GInf E s) (h' : GInf E s') : ℂ :=
  fockInner (polyVector (realSigns E (homSigns s s')) P) (realPairWeil γ e (h, h') (polyVector _ P))

/-- The set of Fock vectors v such that x ↦ ℓ(Ω(x,1)v) is holomorphic of weight u for the
order o, for every bounded linear functional ℓ. Here Ω is `New.realPairWeil γ e`. -/
def holomorphicData : Set (PairFock E s s') :=
  {v : PairFock E s s' |
    ∀ ℓ : PairFock E s s' →L[ℂ] ℂ,
      IsHolOfWeight s o u fun x : InfinitePlace E → USign s ↦ ℓ (realPairWeil γ e (x, 1) v)}

end

variable {s}

/-- For every adelic g, the function h ↦ F(g·(h,1)) on the archimedean group is holomorphic of
weight u for the order o (`New.IsHolOfWeight`). -/
def IsAdelicHol {E : Type} [Field E] [NumberField E] [IsCMField E] (o : n → ℤ)
    (u : InfinitePlace E → n → ℤ) (F : G E s → ℂ) : Prop :=
  ∀ g : (InfinitePlace E → USign s) × Gf E n,
    IsHolOfWeight s o u fun x : InfinitePlace E → USign s ↦ F (g * (x, 1))

/-- The functions F that are continuous, left invariant under the rational points of V and right
invariant under the principal level K(a), and that decay rapidly (members of `V.rapidFunctions`). -/
def rapidOfLevel : Submodule ℂ (G E s → ℂ) :=
  V.rapidFunctions.toSubmodule ⊓
    Representation.invariants ((finRightRep E s).comp (principalLevel n a).subtype)

variable {s' o u V γ e a F}

/-- Let the second group be definite, let o put positive indices first, and let each parameter l w
order indices of equal sign as o does. Suppose that at each infinite place w the polynomial P w is a
joint highest vector (`IsJointHighest`) for the standard dual pair data `std 1 s (γ w) (-e w)`,
whose actions involve the integers γ w and −e w. That is, it is nonzero, K-highest of weight ν w on
the rows for the parameter l' w and of weight u w on the columns for −l w, and killed by each
∂²/∂x_{ca}∂x_{cb} for columns a, b of opposite signs. Then the product Q of the P w, in disjoint
sets of variables, is nonzero and its Fock vector v_Q lies in `holomorphicData s 1 o u γ e`. That
is, for every bounded linear functional ℓ, x ↦ ℓ(Ω(x,1)v_Q) is holomorphic of weight u for o, where
Ω = `realPairWeil γ e`. -/
lemma prod_mem_holomorphicData (ho : IsPosFirstOrder s o)
    {P : InfinitePlace E → MvPolynomial (n' × n) ℂ} {l' : InfinitePlace E → HCParam 1}
    {ν : InfinitePlace E → n' → ℤ} {l : InfinitePlace E → HCParam s}
    (hl_order : ∀ (w : InfinitePlace E) (a b : n), s a = s b → o a < o b → l w a < l w b)
    (hP : ∀ w : InfinitePlace E,
      (std (R := n') 1 s (γ w) (-e w)).IsJointHighest (l' w) (-l w) (P w) (ν w) (u w))
    {Q : MvPolynomial (InfinitePlace E × n' × n) ℂ}
    (hQ : Q = ∏ w : InfinitePlace E, (P w).rename fun x : n' × n ↦ (w, x)) :
    Q ≠ 0 ∧ polyVector (realSigns E (homSigns s 1)) Q ∈ holomorphicData s 1 o u γ e := by
  refine ⟨?_, fun (ℓ : PairFock E s 1 →L[ℂ] ℂ) ↦ ?_⟩
  · simp [hQ, prod_eq_zero_iff, Prod.mk_right_injective, fun w ↦ (hP w).ne_zero]
  let pair (w : InfinitePlace E) : FockDualPair s (1 : n' → ℤˣ) (n' × n) :=
    (std 1 s (γ w) (-e w)).swap
  -- `P w` is killed by all `E a b` with `o a < o b`, also when the signs of `a` and `b` differ.
  have highest (w : InfinitePlace E) :
      (toHCParam 1 (-o)).IsKHighest (pair w).oscRows (u w) (P w) := by
    obtain ⟨weight, killed⟩ := (hP w).isKHighest_cols
    refine ⟨weight, fun a b _ (h_neg_lt : -o b < -o a) ↦ ?_⟩
    have hab : o a < o b := neg_lt_neg_iff.mp h_neg_lt
    by_cases hs : s a = s b
    · exact killed a b hs (neg_lt_neg (hl_order w a b hs hab))
    -- As positive indices come first, `s a = 1` and `s b = -1`; then `E a b` is a sum of second
    -- derivatives, which vanish by `IsTermwiseHarmonic`.
    obtain ⟨ha, hb⟩ : s a = 1 ∧ s b = -1 := by
      have h_first : s b = 1 → s a = -1 → o b < o a := ho.2 b a
      grind [units_eq_one_or (s a), units_eq_one_or (s b)]
    have h_second (c : n') : MvPolynomial.pderiv (c, a) (MvPolynomial.pderiv (c, b) (P w)) = 0 :=
      (hP w).isTermwiseHarmonic_swap a b c hs
    simp [pair, swap_oscRows_E, pairSign, raiseOp, lowerOp, ne_of_apply_ne s hs, ha, hb, h_second]
  -- At each place the first group acts on Fock space by a continuous representation `ρ w` whose
  -- derivative on polynomial vectors is this action of matrices.
  let ρ (w : InfinitePlace E) :
      USign s →* fockSpace (pairSign 1 1 s) →L[ℂ] fockSpace (pairSign 1 (1 : n' → ℤˣ) s) :=
    detTwist ((pairHom (1 : n' → ℤˣ) s).comp (MonoidHom.inl (USign s) (USign 1))) (-e w)
  have rep (w : InfinitePlace E) : OscillatorRep (pair w) (ρ w) :=
    oscillatorPair_detTwist.column_rep
  -- The Fock vector of `Q` is the pure tensor of those of the `P w`, and the group acts factorwise.
  have h_factor (x : GInf E s) :
      realPairWeil γ e (x, 1) (polyVector (realSigns E (homSigns s 1)) Q) =
        piTensor fun w : InfinitePlace E ↦ ρ w (x w) (polyVector (pairSign 1 1 s) (P w)) := by
    simp [ρ, hQ, realPairWeil, pairHomInf, realWeil_piTensor, ← piTensor.map_smul_univ,
      ← piTensor_polyVector, -prod_inv_distrib]
  -- So its coefficient is a continuous multilinear form in the orbits of the highest vectors `P w`.
  simp only [h_factor]
  exact HCParam.IsKHighest.isHolOfWeight_coeffMap ho.1 highest
    (fun w ↦ (rep w).derives.isCoeffMap 1)
    (ℓ.compContinuousMultilinearMap piTensor) fun w _ ↦ (rep w).unitary_rep.1 _

/-- Let the linear map f to the Fock space intertwine the conjugate of the representation
`conjWeylRep κ e'` (on `WeylIndex n' κ → ℂ`, of highest weight given by κ, twisted by powers e′ of
the determinant; `highestVector κ l` is its highest vector for l) of the definite second group with
its Weil action, and let each l w be injective. If f of the highest vector for l is holomorphic of
weight u (in `holomorphicData`), so is every f(ξ). -/
lemma mem_holomorphicData_of_highestVector {κ : InfinitePlace E → ℕ → ℕ} {e' : InfinitePlace E → ℤ}
    {l : InfinitePlace E → n' → ℤ} {ξ : WeylIndex n' κ → ℂ}
    (f : (WeylIndex n' κ → ℂ) →ₗ[ℂ] PairFock E s 1)
    (h_inj : ∀ w : InfinitePlace E, (l w).Injective)
    (h_intertwine : ∀ (y : GInf E 1) (η : WeylIndex n' κ → ℂ),
      realPairWeil γ e (1, y) (f (star η)) = f (star (conjWeylRep (n := n') κ e' y η)))
    (h_top : f (highestVector κ l) ∈ holomorphicData s 1 o u γ e) :
    f ξ ∈ holomorphicData s 1 o u γ e := by
  -- The translates of the highest vector span the representation.
  obtain ⟨c, hc⟩ : ∃ c : GInf E 1 →₀ ℂ,
      (c.sum fun y z ↦ z • conjWeylRep κ e' y (highestVector κ l)) = star ξ :=
    Finsupp.mem_span_range_iff_exists_finsupp.1
      (eq_top_iff'.1 (span_translate_highestVector_eq_top h_inj e') (star ξ))
  intro ℓ
  -- So `f ξ` is a combination of the vectors `realPairWeil γ e (1, y) (f (highestVector κ l))`, and
  -- the two groups commute.
  have h_combination (x : GInf E s) : ℓ (realPairWeil γ e (x, 1) (f ξ)) =
      ∑ y ∈ c.support, star (c y) *
        ℓ (realPairWeil γ e (1, y) (realPairWeil γ e (x, 1) (f (highestVector κ l)))) := by
    simp [eq_star_of_eq_star hc, Finsupp.sum, ← h_intertwine, rep_apply_apply, star_highestVector]
  simp only [h_combination]
  exact IsHolOfWeight.sum (fun y ↦ star (c y)) fun y ↦ h_top (ℓ ∘L realPairWeil γ e (1, y))

/-- For automorphic characters `a`, `b` of weights γ, e (tame parts φ, ψ), a Fock vector `v` in
`holomorphicData s s' o u γ e` (so x ↦ ℓ(Ω(x,1)v) is holomorphic of weight `u` for the order
`o : n → ℤ`, for every bounded linear functional ℓ), f ∈ 𝒮(Hom(S,T)) (type `𝒮 (S.hom T)`), whose
joint datum v ⊗ f is `integrated (S.hom T) v f`, and a fixed k in the second group: the function
g ↦ `pairTheta S T a b (v ⊗ f) (g, k)` satisfies `IsAdelicHol o u`. That is, for every adelic g, the
function h ↦ θ(g·(h,1), k) on the archimedean group is holomorphic of weight `u` for the order
`o`. -/
lemma isAdelicHol_pairTheta [WeilData E] {S : Space E n s} {T : Space E n' s'} {a b : AutChar E}
    {φ ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {v : PairFock E s s'} {f : 𝒮 (S.hom T)}
    {k : G E s'} [AutChar.HasWeight a γ φ] (hv : v ∈ holomorphicData s s' o u γ e)
    [AutChar.HasWeight b e ψ] :
    IsAdelicHol o u fun g : G E s ↦ pairTheta S T a b (integrated (S.hom T) v f) (g, k) := by
  intro g
  -- A real point acts on the real datum `v` alone (`pairWeil_integrated`), so the kernel at
  -- `g * (x, 1)` is a fixed functional applied to `realPairWeil γ e (x, 1) v`.
  have h_eq (x : GInf E s) :
      pairTheta S T a b (integrated (S.hom T) v f) (g * (x, 1), k) =
        θ _ (pairWeil S T a b (g, k) (integrated (S.hom T) (realPairWeil γ e (x, 1) v) f)) := by
    simp [← pairWeil_integrated S T a b, rep_apply_apply, Prod.mk_one_one, pairTheta]
  simp only [h_eq]
  exact hv (θ _ ∘L pairWeil S T a b (g, k) ∘L (integrated _).flip f)

/-- For an element u of the archimedean group, the maximum over infinite places of the operator
norm of the matrix of u at that place. -/
abbrev maxOpNorm {E : Type} [Field E] [NumberField E] (u : GInf E s) : ℝ :=
  ‖fun w : InfinitePlace E ↦ ((u w).val : Matrix n n ℂ)‖

/-- A function has level a exactly when it is a rapidly decreasing automorphic function of V that
does not change under right translation by the principal level subgroup K(a). -/
lemma mem_rapidOfLevel_iff : F ∈ rapidOfLevel V a ↔
    F ∈ V.rapidFunctions ∧ ∀ k ∈ principalLevel n a, ∀ g : G E s, F (g * (1, k)) = F g :=
  and_congr_right' ⟨fun h k hk g ↦ congrFun (h ⟨k, hk⟩) g, fun h k ↦ funext (h k k.prop)⟩

/-- A function of level a (a member of `rapidOfLevel V a`) does not change under right translation
by an element of the principal level subgroup K(a). -/
lemma apply_mul_of_mem_rapidOfLevel (hF : F ∈ rapidOfLevel V a) :
    ∀ k ∈ principalLevel n a, ∀ g : G E s, F (g * (1, k)) = F g :=
  (mem_rapidOfLevel_iff.mp hF).2

/-- The complex conjugate of a rapidly decreasing automorphic function of level a is again one. -/
lemma star_mem_rapidOfLevel (hF : F ∈ rapidOfLevel V a) : star F ∈ rapidOfLevel V a := by
  obtain ⟨⟨aut, rapid⟩, invariant⟩ := mem_rapidOfLevel_iff.mp hF
  exact mem_rapidOfLevel_iff.mpr
    ⟨⟨aut.conj, by simpa [IsRapid] using rapid⟩, fun k hk g ↦ by simp [invariant k hk]⟩

/-- If each F · fᵢ is a rapidly decreasing automorphic function of level a, then so is the product
of F with the linear combination ∑ cᵢ fᵢ. -/
lemma mul_sum_mem_rapidOfLevel {ι : Type*} [Fintype ι] {f : ι → G E s → ℂ} {c : ι → ℂ}
    (h_mul : ∀ i : ι, F * f i ∈ rapidOfLevel V a) :
    (F * fun x : G E s ↦ ∑ i : ι, c i * f i x) ∈ rapidOfLevel V a := by
  have h_eq : (F * fun x : G E s ↦ ∑ i : ι, c i * f i x) = ∑ i : ι, c i • (F * f i) :=
    funext fun x ↦ by simp [mul_sum, mul_left_comm]
  simpa only [h_eq] using sum_smul_mem _ c fun i _ ↦ h_mul i

/-- If each F · fᵢ is a rapidly decreasing automorphic function of level a, then the integral of
F · ∑ cᵢ fᵢ over the automorphic quotient is ∑ cᵢ ∫ F · fᵢ. -/
lemma integral_mul_sum_const_mul {ι : Type*} [Fintype ι] {f : ι → G E s → ℂ} {c : ι → ℂ}
    (h_mul : ∀ i : ι, F * f i ∈ rapidOfLevel V a) :
    ∫ x : G E s, F x * ∑ i : ι, c i * f i x ∂V.quotMeasure =
      ∑ i : ι, c i * ∫ x : G E s, F x * f i x ∂V.quotMeasure := by
  have integrable (i : ι) : Integrable (fun x ↦ c i * (F * f i) x) V.quotMeasure :=
    let ⟨⟨aut, rapid⟩, _⟩ := mem_rapidOfLevel_iff.mp (h_mul i)
    (rapid.integrable aut.continuous).const_mul _
  simpa [mul_sum, mul_left_comm, ← integral_const_mul] using
    integral_finsetSum univ fun i _ ↦ integrable i

end New.Rows

/-!
## Theta kernels modulo 𝔪 as level multipliers

`modKernel S T a b 𝔪 Ψ Q` is the theta kernel of the spaces `S`, `T` and the characters `a`, `b` for
the function `Ψ` on matrices modulo `𝔪` and the Fock vector of the polynomial `Q`.
-/

namespace New.Rows

open NumberField

variable {E n n' : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n'] [WeilData E] {s : n → ℤˣ} {s' : n' → ℤˣ} {S : Space E n s} {T : Space E n' s'}
  {a b : AutChar E} {𝔪 : Modulus E}

/-- Let the character `b` have weight `e` and tame part `ψ`, trivial at the places outside `𝔪`. Then
the theta kernel `modKernel` does not change under right translation of the first variable by an
integral finite point `k` that reduces to `1` modulo `𝔪`. -/
lemma modKernel_mul_of_reductionGL_eq_one {e : InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (hb : AutChar.HasWeight b e ψ)
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) {k : stdLevel E n} (hk : 𝔪.reductionGL k = 1)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (g : G E s) (h : G E s') :
    modKernel S T a b 𝔪 Ψ Q (g * (1, k.val)) h = modKernel S T a b 𝔪 Ψ Q g h := by
  -- Such a `k` changes neither `Ψ` nor the factor given by `b`.
  have h_char : (b.val (detFin s k.val) : ℂ) = 1 := by
    simp [hb.apply_det_eq_charOfTamePart hψ k, hk]
  simp [modKernel_mul_stdLevel_left S T a b 𝔪 k, h_char, hk]

/-- Let the character `b` have weight `e` and tame part `ψ`, trivial at the places outside `𝔪`. If
`F` is a rapidly decreasing automorphic function, then so is the product of `F` with the theta
kernel `g ↦ modKernel S T a b 𝔪 Ψ Q g h`. -/
lemma mul_modKernel_mem_rapidFunctions {F : G E s → ℂ} {e : InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (hb : AutChar.HasWeight b e ψ)
    (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1) (hF : F ∈ S.rapidFunctions)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (h : G E s') :
    (F * fun g : G E s ↦ modKernel S T a b 𝔪 Ψ Q g h) ∈ S.rapidFunctions := by
  obtain ⟨hF_aut, hF_rapid⟩ := hF
  have h_aut : S.IsAutomorphic fun g : G E s ↦ modKernel S T a b 𝔪 Ψ Q g h := by
    -- The kernel is invariant under the open group of points that are `1` modulo `𝔪`.
    refine ⟨by fun_prop [modKernel], (pairThetaKer S T a b).theta_rat_mul,
      ⟨𝔪.levelOfSubgroup ⊥, IsLevel.isOpen⟩, ?_⟩
    rintro _ ⟨k, hk : 𝔪.reductionGL k = 1, rfl⟩ g
    exact modKernel_mul_of_reductionGL_eq_one hb hψ hk Ψ Q g h
  -- `F` decays rapidly and the kernel is of moderate growth.
  refine ⟨hF_aut.map₂ h_aut fun x y ↦ x * y, ?_⟩
  rw [mul_comm]
  exact hF_rapid.mul ((pairThetaKer S T a b).isModerate _ h)

/-- Let `𝔪` be the modulus generated by `N`, and let the character `b` have weight `e` and tame part
`ψ`, trivial at the places outside `𝔪`. If `F` is a rapidly decreasing automorphic function of
level `N`, then so is the product of `F` with the theta kernel `g ↦ modKernel S T a b 𝔪 Ψ Q g h`. -/
lemma mul_modKernel_mem_rapidOfLevel {N : 𝓞 E} {F : G E s → ℂ} (h𝔪 : 𝔪.ideal = Ideal.span {N})
    {e : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    [hb : AutChar.HasWeight b e ψ] (hψ : ∀ w : FinPlace E, w ∉ 𝔪.places → ψ w = 1)
    (hF : F ∈ rapidOfLevel S N) (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ)
    (Q : MvPolynomial (InfinitePlace E × n' × n) ℂ) (h : G E s') :
    (F * fun g : G E s ↦ modKernel S T a b 𝔪 Ψ Q g h) ∈ rapidOfLevel S N := by
  obtain ⟨hF_rapid, hF_level⟩ := mem_rapidOfLevel_iff.mp hF
  refine mem_rapidOfLevel_iff.mpr
    ⟨mul_modKernel_mem_rapidFunctions hb hψ hF_rapid Ψ Q h, fun k hk g ↦ ?_⟩
  -- An element of level `N` is integral and reduces to `1` modulo `𝔪`.
  have h_red : 𝔪.reductionGL ⟨k, hk.1⟩ = 1 := (𝔪.mem_principalLevel_iff h𝔪 _).mp hk
  simp [hF_level k hk, modKernel_mul_of_reductionGL_eq_one hb hψ h_red]

end New.Rows
end

end GrhPort4
