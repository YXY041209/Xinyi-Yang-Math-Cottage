module

public import GrhPort.G649_10
public import GrhPort.G659_7
public import GrhPort.G430_11
public import Lib.Adelic.Witt.WittTheorem
public import Lib.General.Analysis.MeanValueAndTaylor
public import Lib.General.LinearAlgebra.HermitianMatrices
public import GrhPort.G364_8

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.Determinant.Exchange.LargeTriple
section GrhPort0

/-!
# Parabolic theta terms, equal ranks, and the exchange identity for the large triple

The theta kernel of the dual pair (U(X), U(V)) is unfolded along a splitting of X over W₁ with an
isotropic frame. It becomes a sum of terms `New.Space.Splitting.thetaTerm` indexed by rational
matrices. Take a standard datum v ⊗ Φ, with v real and Φ an explicit function at the finite places
A. Its terms are computed at points n(c, z) m(q, g) of the parabolic subgroup. They are expressed
through the theta functional `New.Exchange.thetaOnRealData` of the smaller pair (W₁, V). For
V = V' ⊕ W₁ this functional factors as a product. Let `𝔠` be a tamely ramified character,
`V = V' ⊕ W₁`, and `X` equal to `W₁` plus a hyperbolic space. Then the identity between the theta
integrals `New.Exchange.thetaLarge` and `New.Exchange.thetaSmall` for standard data follows from an
identity of periods over `[U W₁]`, under conditions on the rank of `W₁`, the signs and the data,
when `W₁` splits off a hyperbolic plane.

## Main definitions and results

* `New.Exchange.thetaTerm_eq_and_centreCoeff_eq_zero`: the terms are integrable
  (`hasIntegrableTerms_localDatum_of_eq_stdDatum`), each is an explicit factor times a value of
  `New.Exchange.thetaOnRealData` (`thetaTerm_localDatum_of_eq_stdDatum`), and the Fourier
  coefficient of the theta integral at `j • T` (`j` the purely imaginary element of the Weil data)
  vanishes if some signs represent the Gram matrices of all points with non-zero real slice but do
  not represent the matrix T (`centreCoeff_thetaIntegral_localDatum_eq_zero`).
* `New.Exchange.thetaOnRealData_boxProd_eq_mul`: on a product of real data, the functional of the
  datum built from a vector for (W₁, V') and a vector for (W₁, W₁) is the one for (W₁, V') times the
  theta kernel `New.pairTheta` of the pair (W₁, W₁).
* `New.Exchange.thetaLarge_eq_apply_one_of_even_rank`: if `W₁` has even rank and splits off a
  hyperbolic plane, the theta integral of `(W₁, W₁)` on the datum `χ⁻¹ ∘ det` is constant.
* `New.Exchange.RowColExchangeIdentity`: the two theta integrals are proportional on the standard
  data `New.stdRowDatum` and `New.stdColDatum`, with a condition on the size of the factor.
* `New.Exchange.IsPeriodIdentity`: the identity of periods over `[U W₁]` between real slices.
* `New.Exchange.exists_thetaLarge_eq_smul_of_isPeriodIdentity`,
  `New.Exchange.rowColExchangeIdentity_of_periods`: the identity for `V = V' ⊕ W₁`, where `X` is
  `W₁` plus a hyperbolic space, follows from an identity of periods over `[U W₁]`, for one character
  and for all characters, when `W₁` splits off a hyperbolic plane.

Notions from other files:
* `New.Space.integrated`: the bounded bilinear map (v, f) ↦ v ⊗ f = ∫ v(y) ϱ(y)f dy, for v in the
  Fock space, f in 𝒮(V), y over real vectors in Fock coordinates.
* `New.Exchange.IntegralFrame.stdDatum`: for a frame with blocks K, I, L and a function G, the
  function y ↦ G(y (K|I)) on integral y, and 0 elsewhere.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work.
-/

/-!
## Terms of a standard datum at a point of the parabolic subgroup

`New.Exchange.namedVector` is the vector given by a function at the places A, read through π
(`New.Exchange.ReadsAt`), and the vacuum elsewhere. `New.Exchange.realSlice` is the slice of a real
datum for (X, V) at a point of Hom(isotropic frame, V), a real datum for (W₁, V).
-/

namespace New.Exchange

open Matrix WeilData MeasureTheory Space Splitting Fintype Prod SemilocalField

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b m : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m] {s : n → ℤˣ}
  {t : a → ℤˣ} {r : m → ℤˣ} {X : Space E m r} (W₁ : Space E n s) (D : X.Splitting W₁ b)
  (V : Space E a t)

/-- The functional v ↦ θ(ϱ(x) ω_{α,γ}(p) (v ⊗ F)) on real data v of the pair (W₁, V): the value of
the theta distribution θ at the Schwartz vector with real part v and
finite part given by a vector F, moved first by the Weil representation ω_{α,γ} = `pairWeil` with
characters α, γ at a point p of U(W₁) × U(V) and then by the Heisenberg translation ϱ by an adelic
matrix x. -/
noncomputable def thetaOnRealData (α γ : AutChar E) (F : 𝒮 (W₁.hom V)) (x : Matrix a n (𝔸 E))
    (p : G E s × G E t) :
    Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns s t))) →L[ℂ] ℂ :=
  θ (W₁.hom V) ∘L ϱ (W₁.hom V) (matrixToVec x) ∘L pairWeil W₁ V α γ p ∘L
    (integrated (W₁.hom V)).flip F

omit [WeilData E] in
/-- If at every infinite place `qᴴ T q` has the form `yᴴ diag(t') y` for some matrix `y`
(`RepresentedBy`), with `q` invertible, then so has `T`. -/
lemma RepresentedBy.of_conjTranspose_mul_mul {t' : b → ℤˣ} {T : Matrix b b (𝔸 E)} (q : GL b (𝔸 E))
    (h_rep : RepresentedBy t' (q.valᴴ * T * q.val)) : RepresentedBy t' T := by
  intro u
  obtain ⟨y, hy⟩ : ∃ y : Matrix b b ℂ,
      yᴴ * signMatrix t' * y = atRealPlace (q.valᴴ * T * q.val) u := h_rep u
  have h_inv : q⁻¹.valᴴ * (q.valᴴ * T * q.val) * q⁻¹.val = T := gram_inv_of_gram_eq rfl
  refine ⟨y * atRealPlace q⁻¹.val u, ?_⟩
  calc (y * atRealPlace q⁻¹.val u)ᴴ * signMatrix t' * (y * atRealPlace q⁻¹.val u)
      = (atRealPlace q⁻¹.val u)ᴴ * atRealPlace (q.valᴴ * T * q.val) u * atRealPlace q⁻¹.val u := by
        rw [gram_mul, hy]
    _ = (q⁻¹.valᴴ * (q.valᴴ * T * q.val) * q⁻¹.val).map (evalInf u) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        rfl
    _ = atRealPlace T u := by
        rw [h_inv]
        rfl

variable {W₁} in
/-- The real slice of `v` along `D` vanishes at every adelic matrix `x` whose Gram matrix for the
standard form with signs `t` is not represented by the signs `t'` at the infinite places. -/
def SlicesVanishOutside [IsBaseAdapted D] (t' : b → ℤˣ) (v : PairFock E r t) : Prop :=
  ∀ x : Matrix a b (𝔸 E), realSlice D V x v ≠ 0 → RepresentedBy t' (xᴴ * stdForm E t * x)

/-- Let the splitting `D` write `X` as `W₁` plus the spans of two dual isotropic frames; `D.k` is
one of the frames and `D.i` the embedding of `W₁`, as matrices over `E`, and `D.kAdelic`,
`D.iAdelic` are the same in the standard coordinates over the adeles. The point
`p = n(c, z) m(q, g)` of the parabolic subgroup of `D` maps the span of `(k | i)` to itself: the
coordinates `p⁻¹ X.x⁻¹ (k | i)` at `p`, times a block triangular matrix, give
`(D.kAdelic | D.iAdelic)`. Here `X.x` and `W₁.x` carry the forms of `X` and `W₁` to the standard
forms. -/
lemma coordMatrix_mul_fromBlocks_eq_fromCols (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E))
    (q : GL b (𝔸 E)) (g : G E s) :
    X.coordMatrix (D.radicalElement c z * D.levi (q, g)) (D.k.fromCols D.i) *
        fromBlocks q.val (cᴴ * stdForm E s * g.adeleMatrix) 0 (W₁.x.val * g.adeleMatrix) =
      D.kAdelic.fromCols D.iAdelic := by
  set p : G E r := D.radicalElement c z * D.levi (q, g)
  -- the frame times the triangular matrix is the image of the frame under `p`
  have h_image : X.x⁻¹.val * (D.k.fromCols D.i).map toAdele *
      fromBlocks q.val (cᴴ * stdForm E s * g.adeleMatrix) 0 (W₁.x.val * g.adeleMatrix) =
        p.adeleMatrix * D.kAdelic.fromCols D.iAdelic := by
    trans fromCols (D.kAdelic * q.val)
      (D.iAdelic * g.adeleMatrix + D.kAdelic * (cᴴ * stdForm E s * g.adeleMatrix))
    · simp [kAdelic, iAdelic, Space.ratMap, fromCols_map, fromCols_mul_fromBlocks,
        Matrix.mul_assoc, add_comm]
    · simp [p, G.adeleMatrix, G.ofMatrix, radicalElement, Splitting.levi, ↓mul_fromCols,
        Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul]
  rw [coordMatrix, Matrix.mul_assoc, h_image, ← Matrix.mul_assoc]
  simp [G.adeleMatrix]

section StandardDatum

variable {P : Finset (FinPlace E)} {A : Set (FinPlace E)} {π : 𝔸f E →+* LocProd P}
  [Nontrivial (LocProd P)] [IsBaseAdapted D] {Φ : Matrix a m (LocProd P) → ℂ}
  {Ω : Set (Matrix a m (LocProd P))} {v : PairFock E r t} {χ : MulChar (LocProd P) ℂ} {ε : ℂ}
  {N : Matrix (b ⊕ n) a (LocProd P)}

/-- Let D split X as W₁ plus a hyperbolic space with isotropic frame of size b. Let π map the finite
adeles onto the product `LocProd P` of the fields at a finite set P of places, reading the
components at the places A (`ReadsAt`), with O its subring of integral elements, and let (K I L) be
the image of the frame of D. Let v be a real Schwartz vector and
Φ(y) = ε 1_O(y) χ⁻¹(det (y (K|I) N)), for a number ε, a character χ and a fixed matrix N, be
Schwartz–Bruhat with support in a set Ω; here χ⁻¹ is `invOnUnits χ`, zero off the units of O. Then,
for any characters β, γ of the norm-one ideles in the Weil representation, the terms of the theta
kernel of v ⊗ Φ (vacuum at the other finite places) at n(c, z) m(q, g) are integrable over
[U(V)]. -/
lemma hasIntegrableTerms_localDatum_of_eq_stdDatum (hπ : ReadsAt A π) (β γ : AutChar E)
    (hΦ : Φ ∈ schwartzBruhat Ω)
    (hΦ_std : Φ = (adaptedFrame hπ D).stdDatum fun y : Matrix a (b ⊕ n) (LocProd P) ↦
      ε * invOnUnits χ (y * N).det)
    (hv : IsSchwartzVector v) (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E))
    (g : G E s) :
    D.HasIntegrableTerms V β γ (localDatum X V v Φ hπ)
      (D.radicalElement c z * D.levi (q, g)) := by
  -- `hasIntegrableTerms_integrated_schrodingerOp` asks that `y` times the frame `(k | i)` moved by
  -- the inverse of the point be right invertible (after `π`) where `Φ` is non-zero; there
  -- `det (y (K | I) N)` is a unit
  refine D.hasIntegrableTerms_integrated_schrodingerOp V β γ hπ.disjoint_star
    (hπ.isSchwartzBruhat hΦ) π hv fun y hy ↦ ?_
  let M : Matrix a a (LocProd P) :=
    (vecToMatrix y).map π * (D.kAdelic.fromCols D.iAdelic).map (π.comp (RingHom.snd _ _)) * N
  obtain ⟨-, d, -, h_det⟩ : IsIntegralUnit M.det := by
    refine by_contra fun h_not ↦ hy ?_
    simp only [M, fromCols_map] at h_not
    simp only [hΦ_std, IntegralFrame.stdDatum, invOnUnits, adaptedFrame, ite_eq_right h_not,
      mul_zero, ite_self]
  have h_inv : M * M⁻¹ = 1 := mul_nonsing_inv M (.of_mul_eq_one_right d h_det)
  -- the frame at the point enters `M`, so the right inverse is a triangular matrix times `N M⁻¹`
  simp only [M, ← coordMatrix_mul_fromBlocks_eq_fromCols W₁ D c z q g, Matrix.map_mul] at h_inv
  exact ⟨_, by simpa [← Matrix.mul_assoc, fromBlocks_map] using congrArg transpose h_inv⟩

open scoped Classical in
omit [Nontrivial (LocProd P)] in
/-- Let π read the components at the places A, with O the integral elements of its target, let (K I
L) be the local frame adapted to D, and let Φ(y) = ε 1_O(y) χ⁻¹(det (y (K|I) N)), for a number ε, a
character χ and a fixed matrix N, be Schwartz–Bruhat with support in a set Ω; here χ⁻¹ is
`invOnUnits χ`, zero off the units of O. Let x' be the standard coordinates of a rational matrix x,
and x' q = `scaleIdele E` • Y, with `scaleIdele E` the normalising idele of the Weil data. Let υ be
the splitting Hecke character of the Weil data and `upsilonU1` its restriction to the norm-one
ideles, and put β' = β `upsilonU1`^b, where b is the size of the isotropic frame. At the point
(`D.radicalElement c z * D.levi (q, g)`, k), the term of x in the theta kernel of v ⊗ Φ with
characters β' and γ is the product of ψ(½ tr(z xᴴJx)) χ_V(det q)⁻¹ |det q|^(a/2), where J = `V.J` is
the form of V, a is the rank of V and χ_V = `γ.spaceChar a` is the Hecke character u ↦ γ(u/ū)
υ(u)^(-a);
* `vacuumFactor`, the non-zero constant in the formula for the slices of the vacuum, if y, the
finite part of k⁻¹Y, is integral, and 0 otherwise;
* `thetaOnRealData`, the theta functional θ(ϱ(translation) ω_{β,γ}(g, k) (· ⊗ finite vector)) of the
pair (W₁, V), at the translation x' cᴴ J_s (J_s the standard form of W₁), for the finite vector that
is the slice of Φ at y at the places A and the vacuum elsewhere (`namedVector`), evaluated at the
real slice of v at k⁻¹Y (`realSlice`: v restricted to the maps sending the isotropic frame `D.k` to
k⁻¹Y). -/
lemma thetaTerm_localDatum_of_eq_stdDatum (hπ : ReadsAt A π) {β β' : AutChar E} (γ : AutChar E)
    (hΦ : Φ ∈ schwartzBruhat Ω)
    (hΦ_std : Φ = (adaptedFrame hπ D).stdDatum fun y : Matrix a (b ⊕ n) (LocProd P) ↦
      ε * invOnUnits χ (y * N).det)
    (hβ' : β' = β * upsilonU1 ^ card b) (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E))
    {q : GL b (𝔸 E)} (g : G E s) {x : Matrix a b E} {x' Y : Matrix a b (𝔸 E)}
    (hx : V.x⁻¹.val * x.map toAdele = x') (hY : x' * q.val = scaleIdele E • Y) (k : G E t) :
    let y : Matrix a b (𝔸f E) := (k⁻¹.adeleMatrix * Y).map Prod.snd
    D.thetaTerm V β' γ (localDatum X V v Φ hπ) (D.radicalElement c z * D.levi (q, g)) x k =
      stdAddChar E (toAdele 2⁻¹ * (z * (xᴴ * V.J * x).map toAdele).trace) *
        (((γ.spaceChar (card a)).val q.det : ℂ)⁻¹ * √(ideleAbs q.det) ^ card a *
          ((if IsIntMatrix (Ô E) y then (vacuumFactor (isAdapted_homSource D V)).val else 0) *
            thetaOnRealData W₁ V β γ
              (namedVector W₁ V (fun y' : Matrix a n (LocProd P) ↦ if IsIntMatrix O y'
                then ε * invOnUnits χ (fromCols (y.map π) y' * N).det else 0) hπ)
              (x' * cᴴ * stdForm E s) (g, k) (realSlice D V (k⁻¹.adeleMatrix * Y) v))) := by
  -- The point is `(D.radicalElement c z, 1) * (D.levi (q, g), k)` and acts in two steps.
  have h_split : ((D.radicalElement c z * D.levi (q, g), k) : G E r × G E t) =
      (D.radicalElement c z, 1) * (D.levi (q, g), k) := by simp
  -- the radical gives the factor `stdAddChar` and the Heisenberg operator at `x' cᴴ (stdForm E s)`
  rw [Splitting.thetaTerm, hβ', h_split, ← rep_apply_apply, homSlice_radicalElement,
    gram_at_point_eq_map, hx]
  -- the Levi element gives the character, the modulus and the value at `k⁻¹ x' q`
  rw [homSlice_levi, k⁻¹.adeleMatrix.mul_assoc, hY, Matrix.mul_smul]
  -- the value of `v ⊗ Φ` there splits into the real slice of `v` and the finite slice of `Φ`
  rw [hπ.homSlice_localDatum D V hΦ _ _ fun w _ ↦ congrFun hΦ_std w]
  simp_rw [map_smul]
  rfl

/-- Let `π` read the components at the places `A` (`ReadsAt`), with O the integral elements of its
target, let (K I L) be the local frame `adaptedFrame hπ D`, let `v` be a Schwartz vector, and let
`Φ(y) = ε 1_O(y) χ⁻¹(det (y (K|I) N))`, for a number `ε`, a character `χ` and a fixed matrix `N`, be
Schwartz–Bruhat with support in a set `Ω`. Suppose that the signs `t'` represent, at the real
places, the Gram matrix of every `x` with non-zero real slice of `v`, but do not represent `T`. Then
the Fourier coefficient at `j • T` of the theta integral of `v ⊗ Φ` vanishes at
`D.radicalElement c z * D.levi (q, g)`. Here `j` is the purely imaginary element of the Weil data,
and `centreCoeff T F p` is the mean of ψ(tr TM) F(z(M) p) over adelic matrices M modulo rational
ones, with z(M) in the centre of the unipotent radical. -/
lemma centreCoeff_thetaIntegral_localDatum_eq_zero (hπ : ReadsAt A π) (β γ : AutChar E)
    (hΦ : Φ ∈ schwartzBruhat Ω)
    (hΦ_std : Φ = (adaptedFrame hπ D).stdDatum fun y : Matrix a (b ⊕ n) (LocProd P) ↦
      ε * invOnUnits χ (y * N).det)
    (hv : IsSchwartzVector v) (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E))
    (g : G E s) {t' : b → ℤˣ} {T : Matrix b b E} (hT : ¬RepresentedBy t' (T.map toAdele))
    (h_slice : SlicesVanishOutside D V t' v) :
    D.centreCoeff ((j : E) • T) (thetaIntegral X V β γ (localDatum X V v Φ hπ))
      (D.radicalElement c z * D.levi (q, g)) = 0 := by
  -- The coefficient is a sum over the `x` with Gram matrix `T`, and each term is zero.
  set f : 𝒮 (X.hom V) := localDatum X V v Φ hπ with hf
  set p : G E r := D.radicalElement c z * D.levi (q, g) with hp
  have h_int : D.HasIntegrableTerms V β γ f p :=
    hasIntegrableTerms_localDatum_of_eq_stdDatum W₁ D V hπ β γ hΦ hΦ_std hv c z q g
  have h_sum : D.centreCoeff ((j : E) • T) (thetaIntegral X V β γ f) p =
      ∑' x : {x : Matrix a b E | xᴴ * V.J * x = T},
        ∫ k : G E t, D.thetaTerm V β γ f p x.val k ∂V.quotMeasure := by
    unfold thetaIntegral
    simpa using D.centreCoeff_integral_eq_tsum h_int continuous_const T
  suffices h_terms : ∀ (x : {x : Matrix a b E | xᴴ * V.J * x = T}) (k : G E t),
      D.thetaTerm V β γ f p x.val k = 0 by simp [h_sum, h_terms]
  rintro ⟨x, hx⟩ k
  -- write `q = scaleIdele E • q'` and put `Y = x' q'`, with `x'` the standard coordinates of `x`
  obtain ⟨q', hq'⟩ : ∃ q' : GL b (𝔸 E), scaleIdele E • q' = q := MulAction.surjective _ q
  let Y : Matrix a b (𝔸 E) := V.x⁻¹.val * x.map toAdele * q'.val
  have hY : V.x⁻¹.val * x.map toAdele * q.val = scaleIdele E • Y := by
    subst hq'
    exact Matrix.mul_smul ..
  -- the Gram matrix of `k⁻¹ Y` is congruent to `T` by `q'`, so the real slice there is zero
  have h_gram : (k⁻¹.adeleMatrix * Y)ᴴ * stdForm E t * (k⁻¹.adeleMatrix * Y) =
      q'.valᴴ * T.map toAdele * q'.val := by
    rw [gram_mul, G.conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix, gram_mul,
      gram_at_point_eq_map, hx]
  have h_zero : realSlice D V (k⁻¹.adeleMatrix * Y) v = 0 :=
    by_contra fun h_ne ↦ hT (.of_conjTranspose_mul_mul q'
      (by simpa only [h_gram] using h_slice _ h_ne))
  -- the term is a multiple of `thetaOnRealData` at that slice
  have hβ : β = β / upsilonU1 ^ card b * upsilonU1 ^ card b := (div_mul_cancel β _).symm
  rw [hf, hp, thetaTerm_localDatum_of_eq_stdDatum W₁ D V hπ γ hΦ hΦ_std hβ c z g rfl hY k, h_zero,
    map_zero, mul_zero, mul_zero, mul_zero]

end StandardDatum

open scoped Classical in
/-- Let D be an adapted splitting of X (signs r, indices m) over W₁ with isotropic frame of size b,
and V a space with signs t and rank a; `G E r`, `G E t` are their adelic unitary groups and
`PairFock E r t` the space of real data of the pair. Let π : 𝔸_f → `LocProd P` read the components
at the places A, with O the integral elements, let (K I L) be the local frame of D and χ a
multiplicative character of `LocProd P`. Let v be a Schwartz vector and let
Φ(y) = ε 1_O(y) χ⁻¹(det (y (K|I) N)), with a number ε and a fixed matrix N, be Schwartz–Bruhat with
support in a set Ω; here χ⁻¹ is `invOnUnits χ`, zero off the units of O. Put β' = β υ^b
(υ = `upsilonU1`), f = v ⊗ Φ and p = `D.radicalElement c z * D.levi (q, g)`; β', γ are the two
characters of the Weil representation of (X, V), and β, γ those left for (W₁, V).
(a) The terms of the theta kernel of f at p are integrable over [U(V)]; (b) with x' the standard
coordinates of x and x' q = `scaleIdele E` • Y, the term of x at k is ψ(½ tr(z xᴴJx)) χ_V(det q)⁻¹
|det q|^(a/2), χ_V = `γ.spaceChar a`, times `vacuumFactor` or 0 (as y, the finite part of k⁻¹Y, is
or is not integral), times the theta functional `thetaOnRealData` of (W₁, V) for the slice of Φ at y
with vacuum elsewhere (`namedVector`), evaluated at the real slice of v at k⁻¹Y; (c) if all x with
non-zero real slice have Gram matrix represented by the signs t' at the real places
(`SlicesVanishOutside`), and T is not, then the Fourier coefficient at `j • T` of the theta integral
of f vanishes at p (`j` is the purely imaginary element of the Weil data). -/
lemma thetaTerm_eq_and_centreCoeff_eq_zero {P : Finset (FinPlace E)} {A : Set (FinPlace E)}
    {π : 𝔸f E →+* LocProd P} [Nontrivial (LocProd P)] (hπ : ReadsAt A π) [IsBaseAdapted D]
    {Φ : Matrix a m (LocProd P) → ℂ} {Ω : Set (Matrix a m (LocProd P))} {v : PairFock E r t}
    {β β' : AutChar E} (γ : AutChar E) (χ : MulChar (LocProd P) ℂ) (ε : ℂ)
    (N : Matrix (b ⊕ n) a (LocProd P)) (hΦ : Φ ∈ schwartzBruhat Ω)
    (hΦ_std : Φ = (adaptedFrame hπ D).stdDatum fun y : Matrix a (b ⊕ n) (LocProd P) ↦
      ε * invOnUnits χ (y * N).det)
    (hv : IsSchwartzVector v) (hβ' : β' = β * upsilonU1 ^ card b)
    (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E)) (g : G E s) :
    let f : 𝒮 (X.hom V) := localDatum X V v Φ hπ
    let p : G E r := D.radicalElement c z * D.levi (q, g)
    -- (a)
    (D.HasIntegrableTerms V β' γ f p ∧
      -- (b)
      ∀ (x : Matrix a b E) (x' Y : Matrix a b (𝔸 E)),
        V.x⁻¹.val * x.map toAdele = x' → x' * q.val = scaleIdele E • Y → ∀ k : G E t,
        let y : Matrix a b (𝔸f E) := (k⁻¹.adeleMatrix * Y).map Prod.snd
        D.thetaTerm V β' γ f p x k =
          stdAddChar E (toAdele 2⁻¹ * (z * (xᴴ * V.J * x).map toAdele).trace) *
            (((γ.spaceChar (card a)).val q.det : ℂ)⁻¹ * √(ideleAbs q.det) ^ card a *
              ((if IsIntMatrix (Ô E) y then (vacuumFactor (isAdapted_homSource D V)).val else 0) *
                thetaOnRealData W₁ V β γ
                  (namedVector W₁ V (fun y' : Matrix a n (LocProd P) ↦ if IsIntMatrix O y'
                    then ε * invOnUnits χ (fromCols (y.map π) y' * N).det else 0) hπ)
                  (x' * cᴴ * stdForm E s) (g, k) (realSlice D V (k⁻¹.adeleMatrix * Y) v)))) ∧
    -- (c)
    ∀ (t' : b → ℤˣ) (T : Matrix b b E), ¬RepresentedBy t' (T.map toAdele) →
      SlicesVanishOutside D V t' v →
      D.centreCoeff ((j : E) • T) (thetaIntegral X V β' γ f) p = 0 := by
  exact ⟨⟨hasIntegrableTerms_localDatum_of_eq_stdDatum W₁ D V hπ β' γ hΦ hΦ_std hv c z q g,
      fun x x' Y hx hY ↦ thetaTerm_localDatum_of_eq_stdDatum W₁ D V hπ γ hΦ hΦ_std hβ' c z g hx hY⟩,
    fun t' T ↦ centreCoeff_thetaIntegral_localDatum_eq_zero W₁ D V hπ β' γ hΦ hΦ_std hv c z q g⟩

/-!
## A product formula for the theta functional on real data
-/

/-- Take the pair (W₁, V' ⊕ W₁), the datum built from a vector f for (W₁, V') and a vector F for
(W₁, W₁), the translation (c; 0), the point (g, u ⊕ l) and a product φ ⊗ v of real data. Here
`New.Exchange.thetaOnRealData` sends a real datum to θ(ϱ(translation) ω(point) (real datum ⊗ finite
vector)), with θ the theta distribution, ϱ the Heisenberg translation and ω the Weil representation
with the two given characters. With characters α, αβ it is a product of two factors. The first is
`New.Exchange.thetaOnRealData` for (W₁, V') with characters α, β at f, c, (g, u), φ. The second is
the theta kernel `New.pairTheta` of (W₁, W₁) with characters α, α at (g, l), for the datum v ⊗ F. -/
lemma thetaOnRealData_boxProd_eq_mul {E n b : Type} {s : n → ℤˣ} {t' : b → ℤˣ}
    [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
    {W₁ : Space E n s} (V' : Space E b t') (α β : AutChar E) (f : 𝒮 (W₁.hom V')) (F : 𝒮 (W₁.hom W₁))
    (c : Matrix b n (𝔸 E)) (g : G E s) (u : G E t') (φ : PairFock E s t') (v : PairFock E s s)
    (l : G E s) :
    thetaOnRealData W₁ (V'.sum W₁) α (α * β) (boxProd (homSigns_sum_target signs_comp_refl) f F)
        (fromRows c 0) (g, G.sum (u, l))
        (Fock.realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) φ v) =
      thetaOnRealData W₁ V' α β f c (g, u) φ *
        pairTheta W₁ W₁ α α (integrated (W₁.hom W₁) v F) (g, l) := by
  -- The datum is a product along `V'.sum W₁`, and `pairWeil`, the Heisenberg operator `ϱ` and `θ`
  -- act factor by factor; on the second factor the translation is by `0`.
  let box : 𝒮 (W₁.hom V') → 𝒮 (W₁.hom W₁) → 𝒮 (W₁.hom (V'.sum W₁)) :=
    (boxProd (homSigns_sum_target signs_comp_refl) · ·)
  have h_weil (f₁ : 𝒮 (W₁.hom V')) (f₂ : 𝒮 (W₁.hom W₁)) :
      pairWeil W₁ (V'.sum W₁) α (β * α) (g, G.sum (u, l)) (box f₁ f₂) =
        box (pairWeil W₁ V' α β (g, u) f₁) (pairWeil W₁ W₁ α α (g, l) f₂) :=
    pairWeil_boxProd_target (hs := rfl) (h_block := by simp) ..
  have h_heis (f₁ : 𝒮 (W₁.hom V')) (f₂ : 𝒮 (W₁.hom W₁)) :
      ϱ (W₁.hom (V'.sum W₁)) (matrixToVec (fromRows c 0)) (box f₁ f₂) =
        box (ϱ (W₁.hom V') (matrixToVec c) f₁) f₂ :=
    (rho_boxProd ..).trans (congrArg (box _) (Heisenberg.Rep.rho_zero_apply ..))
  simp only [thetaOnRealData, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [← boxProd_integrated, mul_comm α β, h_weil, h_heis, pairTheta]
  exact theta_boxProd_target (hs := rfl) (h_block := rfl) ..

end New.Exchange

/-!
## Equal ranks, and the exchange identity for the large triple from an identity of periods

`[U W]` is the quotient of the adelic unitary group of `W` by its rational points. Integrals over it
are taken against the measure `W.quotMeasure`.
-/

namespace New.Exchange

open Matrix WeilData MeasureTheory SemilocalField Fintype Space Splitting RingHom

variable {E : Type} [Field E] [CMType E] [WeilData E] {n a b m : Type} [Fintype n]
  [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ} {r : m → ℤˣ} (X : Space E m r)
  {W₁ : Space E n s} {W : Space E a t} (D : X.Splitting W₁ b) (D₁ : W₁.Splitting W Unit)
  [IsBaseAdapted D] (V : Space E a t) (V' : Space E b t') {μ : NumberField.InfinitePlace E → ℤ}
  (𝔠 : SplitTameChar E μ)

/-- Equal ranks: let `W₁` have even rank and let the adapted splitting `D₁` split a hyperbolic plane
off `W₁`. For a tame character `𝔠`, the theta integral `thetaLarge` with both spaces equal to `W₁`,
on a real Schwartz vector `v` and the datum `χ⁻¹ ∘ det` at the ramified places
(`stdColDatum 𝔠.semilocalChar 1`), is constant on `U(W₁)`. -/
theorem thetaLarge_eq_apply_one_of_even_rank [IsBaseAdapted D₁] {v : PairFock E s s}
    (hn : 2 ∣ card n) (hv : IsSchwartzVector v) (g : G E s) :
    thetaLarge W₁ W₁ 𝔠 v (stdColDatum 𝔠.semilocalChar 1) g = thetaLarge W₁ W₁ 𝔠 v
      (stdColDatum 𝔠.semilocalChar 1) 1 := by
  -- The theta integral `F` is automorphic and right invariant at `𝔠.ramifiedPlaces` and under
  -- `stdLevel` off `𝔠.ramifiedPlaces`. Its constant term along `D₁` at `D₁.levi (u, x)` does not
  -- depend on `u`, so it is constant by `IsAutFunction.apply_eq_apply_one`.
  obtain ⟨d, hd⟩ : ∃ d : ℕ, card a = 2 * d := ⟨card a / 2, by grind [D₁.card_eq]⟩
  let σ : Empty ⊕ n ≃ n := .emptySum Empty n
  -- the constant term at `D₁.levi (u, x)` is a function `F₀` of `x` alone
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : G E t → ℂ, ∀ (u : (𝔸 E)ˣ) (x : G E t),
      planeConstantTerm 𝔠 W₁ D₁ σ v (0 : Matrix Empty a (LocProd 𝔠.ramifiedPlaces)) u x = F₀ x := by
    obtain ⟨C, -, h_plane⟩ :=
      exists_planeConstantTerm_eq_thetaLarge_cone D₁ D₁ σ (.emptySum Empty a) ⟨d, hd⟩ μ (z := d)
        (by omega)
    obtain ⟨γ, -, hγ⟩ := h_plane 𝔠
    exact ⟨_, fun u x ↦ hγ v hv 0 nofun u x (.inr rfl)⟩
  obtain ⟨M, 𝒟, h𝒟, h_diff⟩ :=
    exists_isEquivariantLift_eq_thetaLarge_sub_smul W₁ W₁ (stdSpace E Empty) 𝔠 σ hn hv
      Fock.isSchwartzVector_vacVector 0
  set F : G E s → ℂ := thetaLarge W₁ W₁ 𝔠 v (stdRowDatum σ 𝔠.semilocalChar 0) with hF
  obtain ⟨h_mem, h_val⟩ : stdColDatum 𝔠.semilocalChar 0 ∈ M ∧ 𝒟 (stdColDatum 𝔠.semilocalChar 0) =
    F := by
    simpa using h_diff (.of_discrete _) (areMatched_stdRowDatum_stdColDatum (s := 0) σ nofun)
  -- At `𝔠.ramifiedPlaces`, matrices with no column are all equal, and the factor is `1`.
  have h_on (k : Gf E n) (hk : k ∈ Gf.supportedOn n 𝔠.ramifiedPlaces) (x : G E s) :
    F (x * (1, k)) = F x := by
    obtain ⟨-, h_law⟩ := h𝒟.map_translate h_mem k hk
    simpa [h_val, fun y : Matrix n Empty (LocProd 𝔠.ramifiedPlaces) ↦
      Subsingleton.elim ((atPlaces 𝔠.ramifiedPlaces k).val * y) y] using h_law x
  have h_off : HasLevel F (stdLevel E n ⊓ Gf.trivialOn n 𝔠.ramifiedPlaces) := by
    simpa only [h_val] using h𝒟.invariant_off _ h_mem
  have h_aut : IsAutFunction W₁ F := by simpa only [h_val] using h𝒟.isAutFunction h_mem
  -- with no first block, the row datum of `F` is `stdColDatum 𝔠.semilocalChar 1` by definition
  change F g = F 1
  refine h_aut.apply_eq_apply_one D₁ 𝔠.nonempty h_on h_off (fun h_left ↦ ⟨F₀, fun u x ↦ ?_⟩) g
  -- If `F` is invariant under the radical, it equals its constant term.
  have h_scalar : GeneralLinearGroup.scalar Unit u.det = u := by ext : 2; simp
  simp [← hF₀ u.det x, planeConstantTerm, ← hF, h_left, h_scalar]

/-- The squared absolute value at `1` of the theta integral `thetaLarge` of the pair `(X, X)`, for
the real vector `v` and the datum `χ⁻¹ ∘ det` on integral invertible matrices, divided by `L_*(e)`
with `e` half the rank of `X`, rounded down. Here `L_*(e) = lValueProdInt 𝔠 e` is
`∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2` for `ν = 𝔠.character` and
`S = 𝔠.ramifiedPlaces`. -/
noncomputable def equalRankThetaRatio
    (v : Heisenberg.IsVacuum.Model (Fock.realHeisenberg (realSigns E (homSigns r r)))) : ℝ :=
  ‖thetaLarge X X 𝔠 v (stdColDatum 𝔠.semilocalChar 1) 1‖ ^ 2 / lValueProdInt 𝔠 (card m / 2)

/-- The exchange identity for standard data. The real vectors `v` and `y` are Schwartz vectors (all
weighted norms finite), and there is a real `C` such that for every tame character `𝔠` of weight `μ`
some `c : ℂ` satisfies (a) `C * ‖c‖ ^ 2 = L_*(rk V - rk X / 2) * ℓ 𝔠`, with the half rounded down,
and (b) for all integral `z`, the theta integral of `(X, V)` on `v` and the row datum of `z` is `c`
times the theta integral of `(X, V')` on `y` and the column datum of `z`. Here
`L_*(e) = lValueProdInt 𝔠 e` is `∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2` for `e ≥ 0`,
`ν = 𝔠.character`, `S = 𝔠.ramifiedPlaces`, and `L_*(-e) = L_*(e)⁻¹`. The row datum sends `x` to
`χ⁻¹ ∘ det` of the matrix with the rows of `z` and `x`, ordered by `σ`; the column datum sends `x`
to `χ⁻¹ (det (z x))`; both vanish unless `x` is integral and the determinant is a unit. No sign is
asked of `C`; by (a) it is positive as soon as `ℓ 𝔠 > 0` for one `𝔠`. -/
def RowColExchangeIdentity (μ : NumberField.InfinitePlace E → ℤ) (σ : b ⊕ a ≃ m)
    (v : PairFock E r t) (y : PairFock E r t') (ℓ : SplitTameChar E μ → ℝ) : Prop :=
  IsSchwartzVector v ∧ IsSchwartzVector y ∧
  ∃ C : ℝ, ∀ 𝔠 : SplitTameChar E μ, ∃ c : ℂ,
    -- (a) the size of the factor
    C * ‖c‖ ^ 2 = lValueProdInt 𝔠 (card a - card m / 2) * ℓ 𝔠 ∧
    -- (b) the two theta integrals are proportional on standard data
    ∀ z : Matrix b m (LocProd 𝔠.ramifiedPlaces), IsIntMatrix O z →
      thetaLarge X V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar z) = c • thetaSmall X V' 𝔠 y
        (stdColDatum 𝔠.semilocalChar z)

omit [WeilData E] in
/-- The image in `U(V' ⊕ W₁)` of the group `W₁.Γ` of rational points of the second summand consists
of the rational points of the sum that fix the first block of columns `(1; 0)`. -/
lemma mem_map_sum_iff_fixes_cols (k : G E (t' ⊕ᵥ s)) :
    k ∈ W₁.Γ.map (G.sum.comp (MonoidHom.inr (G E t') (G E s))) ↔
      ∃ γ : U (V'.sum W₁).J,
        γ.val.val * fromRows (1 : Matrix b b E) (0 : Matrix n b E) = fromRows 1 0 ∧
        (V'.sum W₁).ratEmbed γ = k := by
  have h_fixes (γ : U (fromBlocks V'.J 0 0 W₁.J)) : (∃ w : U W₁.J, U.sum rfl (1, w) = γ) ↔
      γ.val.val * fromRows (1 : Matrix b b E) (0 : Matrix n b E) = fromRows 1 0 := by
    have h_cols : γ.val.val * fromRows (1 : Matrix b b E) (0 : Matrix n b E) =
        γ.val.val.toCols₁ := by ext; simp [Matrix.mul_apply, Matrix.one_apply]
    simpa only [h_cols] using (New.U.exists_sum_eq_iff_toCols_eq rfl).2 V'.isUnit_J
  -- the form of `V'.sum W₁` is `fromBlocks V'.J 0 0 W₁.J` by definition
  erw [← exists_congr fun γ ↦ and_congr_left' (h_fixes γ)]
  simp [Γ, sum_ratEmbed, -Subtype.exists]

omit [WeilData E] [Fintype b] [DecidableEq b] in
/-- The finite part of `k⁻¹ Y` is the inverse of the finite component of `k` times the finite part
of `Y`. -/
lemma map_snd_adeleMatrix_inv_mul (k : G E t) (Y : Matrix a b (𝔸 E)) :
    (k⁻¹.adeleMatrix * Y).map Prod.snd =
      ((k.2⁻¹ : GL a (𝔸f E)) : Matrix a a (𝔸f E)) * Y.map Prod.snd :=
  Matrix.map_mul (f := RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))

/-- Let `Y k` be unitary at the finite places, with `k` in `GL_b(Ô E)`. Suppose that the finite part
of the inverse of `(y ⊕ y') (h, u)` maps the columns `(Y, 0)` to integral ones. Then some block
diagonal translate of `u` lies in `stdLevel`, the stabiliser of the standard lattice. -/
lemma exists_blockSumOne_mul_mem_stdLevel {Y : GL b (𝔸 E)} {k : GL b (𝔸f E)}
    (hk : k ∈ intGL b (Ô E))
    (hY : Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) * k ∈ U 1) {y : G E t'}
    {y' : G E s} {h : GInf E (t' ⊕ᵥ s)} {u : U (1 : Matrix (b ⊕ n) (b ⊕ n) (𝔸f E))}
    (h_int : IsIntMatrix (Ô E) (((G.sum (y, y') * (h, u))⁻¹.adeleMatrix *
      fromRows Y.val (0 : Matrix n b (𝔸 E))).map Prod.snd)) :
    ∃ u₀ : U (1 : Matrix b b (𝔸f E)) × U (1 : Matrix n n (𝔸f E)),
      U.blockSumOne u₀ * u ∈ stdLevel E (b ⊕ n) := by
  -- Witt's theorem over `Ô E`: some `g₀ ∈ stdLevel` moves the first columns `Z` of `u⁻¹ w` to
  -- those of `1`, so `g₀ u⁻¹ w` lies in the second block.
  rw [map_snd_adeleMatrix_inv_mul] at h_int
  let Yk : Gf E b := ⟨Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) * k, hY⟩
  let w : Gf E b × Gf E n := (y.2⁻¹ * Yk, y'.2⁻¹)
  let Z : Matrix (b ⊕ n) b (𝔸f E) := fun j i ↦ (u⁻¹ * U.blockSumOne w).val.val j (Sum.inl i)
  let Z₀ : Matrix (b ⊕ n) b (𝔸f E) := fromRows 1 0
  have hZ_int : IsIntMatrix (Ô E) Z := by
    simpa [Z, w, Yk, G.sum, U.sum, blockGL, IsIntMatrix, ← fromCols_fromRows_eq_fromBlocks,
      Matrix.mul_assoc, fromRows_map, fromCols_mul_fromRows] using h_int.mul hk.isIntMatrix
  have hZ_orth : Zᴴ * (1 : Matrix (b ⊕ n) (b ⊕ n) (𝔸f E)) * Z = 1 :=
    (congrArg toBlocks₁₁ (u⁻¹ * U.blockSumOne w).prop).trans (by simp [← fromBlocks_one])
  have hZ₀_int : IsIntMatrix (Ô E) Z₀ := by simp [Z₀, IsIntMatrix, ite_mem, Matrix.one_apply]
  have hZ₀_orth : Z₀ᴴ * (1 : Matrix (b ⊕ n) (b ⊕ n) (𝔸f E)) * Z₀ = 1 := by
    simp [Z₀, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  obtain ⟨g₀, hg₀, h_cols⟩ : ∃ g₀ ∈ stdLevel E (b ⊕ n), g₀.val.val * Z = Z₀ :=
    witt_Ô_of_orthonormal hZ_orth hZ₀_orth hZ_int hZ₀_int
  obtain ⟨w', hw'⟩ : ∃ w' : Gf E n, U.blockSumOne (1, w') = g₀ * (u⁻¹ * U.blockSumOne w) :=
    ((New.U.exists_sum_eq_iff_toCols_eq fromBlocks_one).2 isUnit_one).mpr h_cols
  have h_eq : U.blockSumOne ((1, w') / w) * u = g₀ := by
    rw [map_div, hw', ← mul_assoc, mul_div_cancel_right, inv_mul_cancel_right]
  exact ⟨(1, w') / w, by rwa [h_eq]⟩

open scoped Classical in
/-- Let `x` in `GL_b(𝔸_f)` have integral entries. The vector of `𝒮(Hom(W₁, V' ⊕ W₁))` given at the
places `𝔠.ramifiedPlaces` by `y ↦ ε χ⁻¹(det ((x; 0) | y))` on integral `y` is `ε χ⁻¹(det x)` times
the product of the vacuum of `(W₁, V')` with the vector of the datum `χ⁻¹ ∘ det` of `(W₁, W₁)`. Here
`χ⁻¹` is `invOnUnits 𝔠.semilocalChar`, which vanishes off the units of `O`. -/
lemma namedVector_det_fromCols_eq_boxProd (ε : ℂ) {x : GL b (𝔸f E)} (hx : IsIntMatrix (Ô E) x.val) :
    namedVector W₁ (V'.sum W₁) (fun y : Matrix (b ⊕ n) n (LocProd 𝔠.ramifiedPlaces) ↦
      if IsIntMatrix O y then
        ε * invOnUnits 𝔠.semilocalChar (fromCols
          ((fromRows x.val 0).map (evalPlaces 𝔠.ramifiedPlaces)) y).det
        else 0) 𝔠.readsAt =
      (ε * invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces x.det)) •
        Space.boxProd (homSigns_sum_target signs_comp_refl) (W₁.hom V').vacElem
          (namedVector W₁ W₁ (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt) := by
  -- the determinant is block triangular and `invOnUnits 𝔠.semilocalChar` is multiplicative on `O`
  have h_det (y : Matrix (b ⊕ n) n (LocProd 𝔠.ramifiedPlaces)) (hy : IsIntMatrix O y.toRows₂) :
      invOnUnits 𝔠.semilocalChar (fromCols ((fromRows x.val 0).map (evalPlaces 𝔠.ramifiedPlaces))
        y).det =
        invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces x.val.det) * invOnUnits
          𝔠.semilocalChar y.toRows₂.det := by
    have h_blocks : fromCols ((fromRows x.val 0).map (evalPlaces 𝔠.ramifiedPlaces)) y =
        fromBlocks (x.val.map (evalPlaces 𝔠.ramifiedPlaces)) y.toRows₁ 0 y.toRows₂ := by
      ext (i | i) (j | j) <;> simp
    rw [h_blocks, det_fromBlocks_zero₂₁, ← invOnUnits_mul (evalPlaces_mem_O _ hx.det_mem)
      hy.det_mem, RingHom.map_det, RingHom.mapMatrix_apply]
  rw [← (W₁.hom V').projOn_vacElem, ← schrodingerOp_boxIndicator 𝔠.readsAt.disjoint_star,
    boxProd_schrodingerOp _ 𝔠.readsAt.disjoint_star
      (hΨ' := 𝔠.readsAt.isSchwartzBruhat (stdColDatum_mem_schwartzBruhat _ .one)) rfl,
    smul_schrodingerOp, namedVector]
  congr with y
  -- both sides vanish unless the two blocks of rows of `y` are integral
  simp [mem_integralBox, IsIntMatrix, ← 𝔠.readsAt.mem_iff, stdColDatum, ← ite_and, mul_assoc]
  exact if_ctx_congr and_comm (fun ⟨h_int, _⟩ ↦ congrArg (ε * ·) (h_det _ h_int)) fun _ ↦ rfl

open scoped Classical in
/-- For `x` in `GL_b(𝔸f E)`, the vector named at the conjugates of the places `𝔠.ramifiedPlaces` by
the constant `χ⁻¹ (det x̄)` on integral matrices is that constant times the vacuum of `Hom(W₁, V')`.
This is the finite slice of the datum of the small side. -/
lemma namedVector_det_star_eq_vacElem (x : GL b (𝔸f E)) :
    namedVector W₁ V' (fun y : Matrix b n (LocProd 𝔠.ramifiedPlaces) ↦ if IsIntMatrix O y then
        invOnUnits 𝔠.semilocalChar (x.val.map
          ((evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E)))).det
        else 0) 𝔠.readsAt.star =
      invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces (star x.det)) •
        (W₁.hom V').vacElem := by
  set π : 𝔸f E →+* LocProd 𝔠.ramifiedPlaces :=
    (evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E))
  have h_reads : ReadsAt (star ⁻¹' 𝔠.ramifiedPlaces) π := 𝔠.readsAt.star
  have h_det : (x.val.map π).det = evalPlaces 𝔠.ramifiedPlaces (star x.det) :=
    (π.map_det x.val).symm
  -- both sides are named by the same multiple of the indicator of the integral matrices
  rw [h_det, ← projOn_vacElem, ← schrodingerOp_boxIndicator h_reads.disjoint_star,
    smul_schrodingerOp, namedVector]
  congr with y
  have h_box : IsIntMatrix O ((vecToMatrix y).map π) ↔ y ∈ integralBox (b × n)
    (star ⁻¹' 𝔠.ramifiedPlaces) := by
    simp [IsIntMatrix, mem_integralBox, h_reads.mem_iff, vecToMatrix]
  simp only [Pi.smul_apply, boxIndicator, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact if_congr h_box rfl rfl

omit [WeilData E] in
/-- If `x` is integral and `x * k` is unitary for some `k` in `GL_b(Ô E)`, then `det x` is a unit at
every finite place. -/
lemma det_mem_idelesUnitOff_of_mul_mem {x k : GL b (𝔸f E)} (hk : k ∈ intGL b (Ô E))
    (hx : IsIntMatrix (Ô E) x.val) (hxk : x * k ∈ U 1) : x.det ∈ idelesUnitOff ∅ := by
  have h_mem : (⟨x * k, hxk⟩ : Gf E b) ∈ stdLevel E b := mem_stdLevel.2 (hx.mul hk.isIntMatrix)
  exact idelesUnitOff_empty.ge
    ⟨hx.det_mem, ((mul_mem_cancel_right hk).1 h_mem).isIntMatrix_inv.det_mem⟩

omit [WeilData E] in
/-- Let `𝔠` be a tame character, `χ` its component `semilocalChar` on the product `LocProd` of the
fields at its ramified places, read by `readsAt` there and by `readsAt.star`, through conjugation,
at the conjugate places. Let `D` be an adapted splitting; `adaptedFrame` is the image of its frames
(K I L) at these places, with `dualL` the L-block of the dual frame. Then the transpose of
`y ↦ χ⁻¹ (det (dualL y))` on integral `y` equals the datum `stdDatum` of the conjugate frame:
integral `y ↦ χ⁻¹ ∘ det` of the first block of columns of `y (K|I)`. -/
lemma stdColDatum_transpose_eq_stdDatum :
    (fun y : Matrix b m (LocProd 𝔠.ramifiedPlaces) ↦
      stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL yᵀ) =
      (adaptedFrame 𝔠.readsAt.star D).stdDatum fun y : Matrix b (b ⊕ n) (LocProd 𝔠.ramifiedPlaces) ↦
        1 * invOnUnits 𝔠.semilocalChar
          (y * fromRows (1 : Matrix b b (LocProd 𝔠.ramifiedPlaces))
            (0 : Matrix n b (LocProd 𝔠.ramifiedPlaces))).det := by
  classical
  -- the finite part of `stdForm E r` is `1`, so `dualL` is the conjugate transpose of the block `K`
  have h_block : (adaptedFrame 𝔠.readsAt D).dualLᵀ = (adaptedFrame 𝔠.readsAt.star D).K :=
    Matrix.ext fun i j ↦ congrArg (evalPlaces 𝔠.ramifiedPlaces)
      (show (D.lCoord j i).2 = star (D.kAdelic i j).2 by simp [lCoord, stdForm])
  funext y
  have h_det : ((adaptedFrame 𝔠.readsAt D).dualL * yᵀ).det =
      (y * (adaptedFrame 𝔠.readsAt.star D).K).det := by
    rw [← det_transpose, transpose_mul, transpose_transpose, h_block]
  rw [stdColDatum, IntegralFrame.stdDatum, h_det]
  exact if_congr forall_comm (by simp [fromCols_mul_fromRows]) rfl

omit [WeilData E] in
/-- The first block of columns of `V' ⊕ W₁` has Gram matrix the form of `V'`. -/
lemma gram_sum_fromRows_one_zero :
    (fromRows (1 : Matrix b b E) (0 : Matrix n b E))ᴴ * (V'.sum W₁).J *
      fromRows (1 : Matrix b b E) (0 : Matrix n b E) = V'.J := by
  simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]

omit [IsBaseAdapted D] in
/-- Let `𝔠` be a tame character, `χ` its component `semilocalChar` at the places `𝔠.ramifiedPlaces`,
read through `𝔠.readsAt`. Let the splitting `D` split `X` as `W₁` plus a hyperbolic space, and let
`σ` order the rows of a square matrix made of `b` and `a` rows. Unfolded along `D`, the theta kernel
of `(X, V)` has one term `thetaTerm` for each rational matrix `x`, a function of `P` in `G E r` and
`k` in `G E t`. Take the characters `rankTwist 𝔠.character⁻¹ m = ν⁻¹ υ ^ ⌊rk X / 2⌋`
(`ν = 𝔠.character`, `υ` the splitting character of the Weil data) and any `γ`, and the datum
(`localDatum`) with real part `v` in the Fock space `PairFock`, the row datum `stdRowDatum` of an
integral matrix `z₀` at the ramified places, and the vacuum elsewhere. Then the term does not change
when `k` is multiplied on the right by a finite point `u` in `stdLevel`, the stabiliser of the
standard lattice. -/
lemma thetaTerm_stdRowDatum_mul_of_mem_stdLevel (σ : b ⊕ a ≃ m) {v : PairFock E r t} {γ : AutChar E}
    {z₀ : Matrix b m (LocProd 𝔠.ramifiedPlaces)} (hz₀ : IsIntMatrix O z₀) {u : Gf E a}
    (hu : u ∈ stdLevel E a) (P : G E r) (x : Matrix a b E) (k : G E t) :
    D.thetaTerm V (rankTwist 𝔠.character⁻¹ m) γ
      (localDatum X V v (stdRowDatum σ 𝔠.semilocalChar z₀) 𝔠.readsAt) P x
        (k * (1, u)) =
      D.thetaTerm V (rankTwist 𝔠.character⁻¹ m) γ
        (localDatum X V v (stdRowDatum σ 𝔠.semilocalChar z₀) 𝔠.readsAt) P x
        k := by
  have h_split : ((P, k * (1, u)) : G E r × G E t) = (P, k) * (1, (u : G E t)) := by simp
  rw [Splitting.thetaTerm, Splitting.thetaTerm, h_split, ← rep_apply_apply,
    pairWeil_stdRowDatum_eq_self σ hz₀ hu rfl]

open scoped Classical in
/-- The term at the rational matrix `(1; 0)` of the theta kernel of `(X, V' ⊕ W₁)` for the row
datum, assumed to be `ε` times the standard datum of the frame adapted to `D`. Let
`q = scaleIdele • V'.x * Y` and `γ = ν⁻¹ υ ^ ⌊rk X / 2⌋` (`rankTwist`, with `ν = 𝔠.character` and
`υ` the splitting character of the Weil data), and let `a` be the rank `card (b ⊕ n)` of `V' ⊕ W₁`.
At `(radicalElement c z * levi (q, g), k)`, whose first entry is the point n(c, z) m(q, g) of the
parabolic subgroup, the term is the product of
* `ψ(½ tr(z V'.J)) (γ.spaceChar a)(det q)⁻¹ |det q| ^ (a / 2)`;
* `vacuumFactor` if the finite part `y` of `k⁻¹ (Y; 0)` is integral at all finite places, and `0`
  otherwise;
* `thetaOnRealData`, the theta functional of `(W₁, V' ⊕ W₁)` for the finite slice of the datum at
  `y` with vacuum elsewhere (`namedVector`), moved by `(g, k)` and the translation by
  `(V'.x⁻¹; 0) cᴴ J_s`, evaluated at the real slice of `v` at `k⁻¹ (Y; 0)`. -/
lemma thetaTerm_stdRowDatum_eq {σ' : b ⊕ b ⊕ n ≃ m} (v : PairFock E r (t' ⊕ᵥ s)) {ε : ℂ}
    (h_std : stdRowDatum σ' 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL =
      (adaptedFrame 𝔠.readsAt D).stdDatum fun x :
        Matrix (b ⊕ n) (b ⊕ n) (LocProd 𝔠.ramifiedPlaces) ↦
        ε * invOnUnits 𝔠.semilocalChar x.det)
    (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (g : G E s) (Y : GL b (𝔸 E))
    (k : G E (t' ⊕ᵥ s)) {y : Matrix (b ⊕ n) b (𝔸f E)}
    (hy : (k⁻¹.adeleMatrix * fromRows Y.val (0 : Matrix n b (𝔸 E))).map Prod.snd = y) :
    let q : GL b (𝔸 E) := scaleIdele E • V'.x * Y
    let γ : AutChar E := rankTwist 𝔠.character⁻¹ m
    D.thetaTerm (V'.sum W₁) γ γ
        (localDatum X (V'.sum W₁) v (stdRowDatum σ' 𝔠.semilocalChar
          (adaptedFrame 𝔠.readsAt D).dualL) 𝔠.readsAt)
        (D.radicalElement c z * D.levi (q, g)) (fromRows 1 0) k =
      stdAddChar E (toAdele 2⁻¹ * (z * V'.J.map toAdele).trace) *
        (((γ.spaceChar (card (b ⊕ n))).val q.det : ℂ)⁻¹ * √(ideleAbs q.det) ^ card (b ⊕ n) *
          ((if IsIntMatrix (Ô E) y then (vacuumFactor (isAdapted_homSource D (V'.sum W₁))).val
              else 0) *
            thetaOnRealData W₁ (V'.sum W₁) (rankTwist 𝔠.character⁻¹ n) γ
              (namedVector W₁ (V'.sum W₁)
                (fun y' : Matrix (b ⊕ n) n (LocProd 𝔠.ramifiedPlaces) ↦ if IsIntMatrix O y' then
                  ε * invOnUnits 𝔠.semilocalChar
                    (fromCols (y.map (evalPlaces 𝔠.ramifiedPlaces)) y').det else 0) 𝔠.readsAt)
              (fromRows V'.x.inv 0 * cᴴ * stdForm E s) (g, k)
              (realSlice D (V'.sum W₁) (k⁻¹.adeleMatrix * fromRows (m₂ := n) Y.val 0) v))) := by
  intro q γ
  subst hy
  -- the standard coordinates of the columns `(1, 0)`
  have h_coord : (V'.sum W₁).x⁻¹.val *
      (fromRows (1 : Matrix b b E) (0 : Matrix n b E)).map toAdele = fromRows V'.x.inv 0 := by
    simp [sum, blockGL, fromRows_map, fromBlocks_mul_fromRows]
  have h_scale : fromRows V'.x.inv (0 : Matrix n b (𝔸 E)) * q.val =
      scaleIdele E • fromRows Y.val (0 : Matrix n b (𝔸 E)) := by simp [q]
  simpa only [gram_sum_fromRows_one_zero, mul_one] using
    thetaTerm_localDatum_of_eq_stdDatum W₁ D (V'.sum W₁) 𝔠.readsAt γ (v := v) (N := 1) (β' := γ)
      (stdRowDatum_mem σ' 𝔠.semilocalChar) (by simpa using h_std) (rankTwist_eq_mul_of_splitting D)
        c z g
      h_coord h_scale k

open scoped Classical in
/-- The term at `1` of the small theta kernel, that of `(X, V')`. Its datum is the standard column
datum of the frame adapted to `D`, transposed, as `V'` indexes rows here, and read at the conjugates
of the ramified places through conjugation (`readsAt.star`). Let `q = scaleIdele E • V'.x * Y`, with
`scaleIdele E` the normalising idele of the Weil data. Let `υ` be the splitting Hecke character of
the Weil data and `upsilonU1` its restriction to the norm-one ideles, so that
`rankTwist ν m = ν upsilonU1 ^ ⌊card m / 2⌋`, and put `γ = upsilonU1 ^ b` with `b` the rank of `V'`.
The term at `(radicalElement c z * levi (q, g), k)` is the product of
* `ψ(½ tr(z V'.J)) χ_{V'}(det q)⁻¹ |det q| ^ (b / 2)`, where `χ_{V'} = γ.spaceChar b` is the Hecke
  character `u ↦ γ(u / ū) υ(u) ^ (-b)`;
* `vacuumFactor`, the non-zero constant in the formula for the slices of the vacuum, or `0`, as the
  finite part `y` of `k⁻¹ Y` is integral or not; `thetaOnRealData`, the theta functional of
  `(W₁, V')` moved by `(g, k)` and by the translation `V'.x⁻¹ cᴴ J_s`, for the finite slice of the
  datum at `y` with vacuum elsewhere (`namedVector`; on the slice variable `y₂` it is constant where
  `y₂` is integral), evaluated at the real slice of `v'` at `k⁻¹ Y`. -/
lemma thetaTerm_stdColDatum_eq (v' : PairFock E r t')
    (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (g : G E s) (Y : GL b (𝔸 E)) (k : G E t')
    {y : Matrix b b (𝔸f E)} (hy : (k⁻¹.adeleMatrix * Y.val).map Prod.snd = y) :
    let q : GL b (𝔸 E) := scaleIdele E • V'.x * Y
    let γ : AutChar E := upsilonU1 ^ card b
    D.thetaTerm V' (rankTwist 𝔠.character m) γ
        (localDatum X V' v' (fun w : Matrix b m (LocProd 𝔠.ramifiedPlaces) ↦
          stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL wᵀ) 𝔠.readsAt.star)
        (D.radicalElement c z * D.levi (q, g)) 1 k =
      stdAddChar E (toAdele 2⁻¹ * (z * V'.J.map toAdele).trace) *
        (((γ.spaceChar (card b)).val q.det : ℂ)⁻¹ * √(ideleAbs q.det) ^ card b *
          ((if IsIntMatrix (Ô E) y then (vacuumFactor (isAdapted_homSource D V')).val else 0) *
            thetaOnRealData W₁ V' (rankTwist 𝔠.character n) γ
              (namedVector W₁ V'
                (fun y₂ : Matrix b n (LocProd 𝔠.ramifiedPlaces) ↦ if IsIntMatrix O y₂ then
                  invOnUnits 𝔠.semilocalChar
                    (y.map ((evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E)))).det else 0)
                𝔠.readsAt.star)
              (V'.x⁻¹.val * cᴴ * stdForm E s) (g, k)
              (realSlice D V' (k⁻¹.adeleMatrix * Y.val) v'))) := by
  intro q γ
  subst hy
  have h_coord : V'.x⁻¹.val * (1 : Matrix b b E).map toAdele = V'.x⁻¹.val := by simp
  have h_scale : V'.x⁻¹.val * q.val = scaleIdele E • Y.val := by simp [q]
  simpa only [mul_one, conjTranspose_one, one_mul, fromCols_mul_fromRows, Matrix.mul_zero,
    add_zero] using
    thetaTerm_localDatum_of_eq_stdDatum W₁ D V' 𝔠.readsAt.star γ (v := v')
      (β' := rankTwist 𝔠.character m)
      (stdColDatum_mem_schwartzBruhat 𝔠.semilocalChar
        (adaptedFrame 𝔠.readsAt D).blockRelations.isIntMatrix_dualL).transpose_mem_schwartzBruhat
      (stdColDatum_transpose_eq_stdDatum X D 𝔠) (rankTwist_eq_mul_of_splitting D) c z g
      h_coord h_scale k

/-- The determinant of `B` read at the infinite places. -/
noncomputable def infiniteDet (B : GL b (𝔸 E)) : (NumberField.InfinitePlace E → ℂ)ˣ :=
  B.det.map (MonoidHom.fst (NumberField.InfinitePlace E → ℂ) (𝔸f E))

omit [WeilData E] in
/-- The component of `infiniteDet B` at `w` is the determinant of the component of `B` at `w`. -/
lemma infiniteDet_apply (B : GL b (𝔸 E)) (w : NumberField.InfinitePlace E) :
    (infiniteDet B).val w = (atRealPlace B.val w).det :=
  (evalInf w).map_det B.val

omit [WeilData E] in
/-- The determinant of an adelic matrix `B` is the product of its part at the infinite places and
the determinant of the finite part `x` of `B`. -/
lemma det_eq_realIdele_mul_finIdeleIncl {B : GL b (𝔸 E)} {x : GL b (𝔸f E)}
    (hx : B.val.map Prod.snd = x.val) : B.det = realIdele (infiniteDet B) * finIdeleIncl x.det := by
  ext : 2
  · simp [infiniteDet]
  · simpa [← hx] using (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)).map_det B.val

/-- The identity of periods over `[U W₁]` for a tame character `𝔠` of weight `μ` (an integer for
each infinite place) and real data `v` of `(X, V' ⊕ W₁)` and `v'` of `(X, V')`, with weight function
`ρ` and period `I₀`. For each real point `h` there is `p` in `U V' × U W₁` with the following
property for all invertible `B`, characters `β`, vectors `f`, matrices `x` and points `g`, `y`. Take
the slice of `v` at `(p h)⁻¹ (B, 0)`, where `p` is read at the infinite places, and move it by `p h`
in the real Weil representation `realPairWeil`, in which `p h` acts by its Fock operator times
`∏_w det ^ (⌊n / 2⌋ - μ w)`. Integrate over `u ∈ [U W₁]` its theta functional for the vector
`f ⊠ (χ⁻¹ ∘ det)` at `(x, 0)` and `(g, y ⊕ u)`, with characters `γ` and `γ β`. The result is
`ρ h * I₀ / (ν(z / z̄) |z|^(n/2))` times the theta functional for `f` at `x` and `(g, y)`, with
characters `γ` and `β`, of the slice of `v'` at `B`. Here `z` is the idele equal to `det B` at the
infinite places and to `1` at the finite places, `ν` is `𝔠.character`, `n` is the rank of `W₁`, and
`γ = rankTwist ν⁻¹ n` is `ν⁻¹ υ ^ ⌊n / 2⌋` with `υ` the splitting character of the Weil data. -/
def IsPeriodIdentity (v : PairFock E r (t' ⊕ᵥ s)) (v' : PairFock E r t')
    (ρ : GInf E (t' ⊕ᵥ s) → ℝ) (I₀ : ℂ) : Prop :=
  let γ : AutChar E := rankTwist 𝔠.character⁻¹ n
  ∀ h : GInf E (t' ⊕ᵥ s), ∃ p : G E t' × G E s,
    ∀ (B : GL b (𝔸 E)) (β : AutChar E) (f : 𝒮 (W₁.hom V')) (x : Matrix b n (𝔸 E)) (g : G E s)
      (y : G E t'),
      ∫ u : G E s, thetaOnRealData W₁ (V'.sum W₁) γ (γ * β)
          (Space.boxProd (homSigns_sum_target signs_comp_refl) f
            (namedVector W₁ W₁ (stdColDatum 𝔠.semilocalChar 1) 𝔠.readsAt))
          (fromRows x 0) (g, G.sum (y, u))
          (realPairWeil (fun w : NumberField.InfinitePlace E ↦ card n / 2 - μ w) 0
            (1, (G.sum p).1 * h) (realSlice D (V'.sum W₁)
              (G.adeleMatrix ((G.sum p).1 * h, 1)⁻¹ * fromRows B.val (0 : Matrix n b (𝔸 E))) v))
          ∂W₁.quotMeasure =
        ρ h * I₀ / (𝔠.character.baseChange.val (realIdele (infiniteDet B)) *
            √(ideleAbs (realIdele (infiniteDet B))) ^ card n) *
          thetaOnRealData W₁ V' γ β f x (g, y) (realSlice D V' B v')

/-- `thetaOnRealData` is homogeneous in the vector `F`. -/
lemma thetaOnRealData_smul (α γ : AutChar E) (κ : ℂ) (F : 𝒮 (W₁.hom V)) (x : Matrix a n (𝔸 E))
    (p : G E s × G E t) (φ : PairFock E s t) :
    thetaOnRealData W₁ V α γ (κ • F) x p φ = κ * thetaOnRealData W₁ V α γ F x p φ := by
  simp [thetaOnRealData]

/-- Let `𝔠` be a tame character of weight `μ`, `ν = 𝔠.character` and `υ` the splitting character of
the Weil data; write `n` also for the rank of `W₁`. The functional `thetaOnRealData` sends a real
datum `φ` in the Fock space `PairFock` of `(W₁, V)` to `θ(ϱ(x) ω(g, k) (φ ⊗ F))`. Here `θ` is the
theta distribution, `ϱ` the Heisenberg translation by `x`, and `ω` the Weil representation of the
pair with characters `rankTwist 𝔠.character⁻¹ n = ν⁻¹ υ ^ ⌊n / 2⌋` and `γ`. For `w ∈ GInf`, a point
of the unitary group at the infinite places, let `(w, 1)` be the point of `G E t` equal to `w` at
the infinite places and to `1` at the finite places. Multiplying `k` on the right by `(w, 1)` has
the same effect as moving `φ` by `w` in the real Weil representation `realPairWeil`. There `w` acts
by its Fock operator times `∏_τ det (w τ) ^ (⌊n / 2⌋ - μ τ)`. -/
lemma thetaOnRealData_mul_real (γ : AutChar E) (F : 𝒮 (W₁.hom V)) (x : Matrix a n (𝔸 E))
    (g : G E s) (k : G E t) (w : GInf E t) (φ : PairFock E s t) :
    thetaOnRealData W₁ V (rankTwist 𝔠.character⁻¹ n) γ F x (g, k * (w, 1)) φ =
      thetaOnRealData W₁ V (rankTwist 𝔠.character⁻¹ n) γ F x (g, k)
        (realPairWeil (fun τ : NumberField.InfinitePlace E ↦ card n / 2 - μ τ) 0 (1, w) φ) := by
  have h_split : ((g, k * (w, 1)) : G E s × G E t) = (g, k) * (1, w, 1) := by simp
  simp only [h_split, thetaOnRealData, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ← rep_apply_apply, pairWeil_integrated_right, sub_eq_add_neg]
  rfl

omit [WeilData E] in
/-- The inverse of `(y ⊕ y') k` maps the columns `(Y, 0)` to `k⁻¹ (y⁻¹ Y, 0)`. -/
lemma adeleMatrix_inv_sum_mul_mul_fromRows (y : G E t') (y' : G E s) (k : G E (t' ⊕ᵥ s))
    (Y : Matrix b b (𝔸 E)) :
    (G.sum (y, y') * k)⁻¹.adeleMatrix * fromRows Y (0 : Matrix n b (𝔸 E)) =
      k⁻¹.adeleMatrix * fromRows (y⁻¹.adeleMatrix * Y) (0 : Matrix n b (𝔸 E)) := by
  simp [← map_inv, Matrix.mul_assoc, fromBlocks_mul_fromRows]

open scoped Classical in
/-- Let `D` split `X` as `W₁`, of even rank `n`, plus a hyperbolic space, let `lFrame` be the
L-block of the dual frame at the ramified places of `𝔠`, and let
`p = radicalElement c z * levi (q, g)` with `q = scaleIdele • V'.x * Y`, where the finite part of
`Y` times some `k ∈ GL_b(Ô E)` (`intGL`) is in the unitary group `U 1` of the form `1`. Let
`IsPeriodIdentity` hold: at every real point, the integral over `[U W₁]` (for `quotMeasure`) of the
theta functional of the moved slice of `v` is the weight `ρ` times the period `I₀`, divided by
`ν(ζ / ζ̄) |ζ| ^ (n / 2)` for the infinite part `ζ` of a determinant, times that of the slice of
`v'`; here `ν = 𝔠.character`. Let the row datum of `lFrame` be `ε` times the standard datum of the
frame. For a point `(gInf, u)` of `U (V' ⊕ W₁)` there is `k'` in `U V' × U W₁` such that the term at
`(1; 0)` of the large theta kernel at `p`, integrated over the translates of `k' (gInf, u)` by
`U V' × [U W₁]`, equals `ρ gInf * (κ₀ ε ν(d₀ / d̄₀) I₀)` times the integral over `U V'` of the term
at `1` of the small theta kernel; it is zero if no block diagonal translate `blockSumOne u₀ * u`
lies in `stdLevel`. The constants `d₀` and `κ₀` depend only on the spaces and `D`. -/
lemma exists_integral_thetaTerm_eq_of_periods {σ' : b ⊕ b ⊕ n ≃ m} {v : PairFock E r (t' ⊕ᵥ s)}
    {v' : PairFock E r t'} {ρ : GInf E (t' ⊕ᵥ s) → ℝ} {I₀ ε : ℂ} (hn : 2 ∣ card n)
    (h_period : IsPeriodIdentity X D V' 𝔠 v v' ρ I₀)
    (h_std : stdRowDatum σ' 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL =
      (adaptedFrame 𝔠.readsAt D).stdDatum fun x :
        Matrix (b ⊕ n) (b ⊕ n) (LocProd 𝔠.ramifiedPlaces) ↦
        ε * invOnUnits 𝔠.semilocalChar x.det)
    (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (g : G E s) {Y : GL b (𝔸 E)} {k : GL b (𝔸f E)}
    (hk : k ∈ intGL b (Ô E))
    (hY : Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) * k ∈ U 1)
    (gInf : GInf E (t' ⊕ᵥ s)) (u : Gf E (b ⊕ n)) :
    let p : G E r := D.radicalElement c z * D.levi (scaleIdele E • V'.x * Y, g)
    let lFrame : Matrix b m (LocProd 𝔠.ramifiedPlaces) := (adaptedFrame 𝔠.readsAt D).dualL
    let d₀ : (𝔸 E)ˣ := (scaleIdele E • V'.x).det
    let κ₀ : ℂ := vacuumFactor (isAdapted_homSource D (V'.sum W₁)) /
      vacuumFactor (isAdapted_homSource D V') * √(ideleAbs d₀) ^ card n
    ∃ k' : G E t' × G E s,
      ∫ y : G E t', ∫ y' : G E s,
          D.thetaTerm (V'.sum W₁) (rankTwist 𝔠.character⁻¹ m) (rankTwist 𝔠.character⁻¹ m)
            (localDatum X (V'.sum W₁) v (stdRowDatum σ' 𝔠.semilocalChar lFrame) 𝔠.readsAt) p
              (fromRows 1 0)
            (G.sum (y, y') * (G.sum k' * (gInf, u))) ∂W₁.quotMeasure =
        (if ∃ u₀ : Gf E b × Gf E n, U.blockSumOne u₀ * u ∈ stdLevel E (b ⊕ n) then (ρ gInf : ℂ)
          else 0) * (κ₀ * ε * 𝔠.character.baseChange.val d₀ * I₀ *
            ∫ y : G E t', D.thetaTerm V' (rankTwist 𝔠.character m) (upsilonU1 ^ card b)
              (localDatum X V' v' (fun w : Matrix b m (LocProd 𝔠.ramifiedPlaces) ↦
                stdColDatum 𝔠.semilocalChar lFrame wᵀ)
                𝔠.readsAt.star) p 1 y) := by
  intro p lFrame d₀ κ₀
  obtain ⟨N, hN⟩ := hn
  have h_lFrame : IsIntMatrix O lFrame :=
    (adaptedFrame 𝔠.readsAt D).blockRelations.isIntMatrix_dualL
  split_ifs with hu
  swap
  · -- If `u` is not in `(U V' × U W₁) * stdLevel`, no lattice condition holds and all terms vanish.
    use 1
    simp only [p, lFrame, map_one, one_mul, thetaTerm_stdRowDatum_eq X D V' 𝔠 v h_std c z g Y _ rfl,
      ite_eq_right fun h_int ↦ hu (exists_blockSumOne_mul_mem_stdLevel hk hY h_int), zero_mul,
      mul_zero, integral_zero]
  -- Otherwise translate by `(δ₁, δ₂)` at infinity and `(u₁, u₂)` at the finite places; compare at
  -- each `y ∈ U V'`.
  obtain ⟨⟨δ₁, δ₂⟩, h_identity⟩ := h_period gInf
  obtain ⟨⟨u₁, u₂⟩, hu₀⟩ := hu
  let k' : G E t' × G E s := ((δ₁.1, u₁), (δ₂.1, u₂))
  use k'
  simp_rw [← integral_const_mul]
  congr with y
  -- `x` is the finite part of `B = y⁻¹ Y`
  let B : GL b (𝔸 E) := y⁻¹.toUnitary * Y
  let x : GL b (𝔸f E) := y.2⁻¹ * Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))
  -- The standard datum is fixed by `stdLevel`, so the finite part of the translate drops out.
  let w : G E (t' ⊕ᵥ s) := ((G.sum (δ₁, δ₂)).1 * gInf, 1)
  have h_translate (y' : G E s) : G.sum (y, y') * (G.sum k' * (gInf, u)) =
      G.sum (y, y') * w * (1, U.blockSumOne (u₁, u₂) * u) := by
    simp [w, k', G.sum]
  have h_fin_small : (y⁻¹.adeleMatrix * Y.val).map Prod.snd = x.val :=
    map_snd_adeleMatrix_inv_mul y Y.val
  have h_fin_large (y' : G E s) : ((G.sum (y, y') * w)⁻¹.adeleMatrix *
      fromRows Y.val (0 : Matrix n b (𝔸 E))).map Prod.snd = fromRows x.val 0 := by
    rw [map_snd_adeleMatrix_inv_mul]
    simp [w, G.sum, U.sum, x, blockGL, fromRows_map, fromBlocks_mul_fromRows]
  have h_int_iff : IsIntMatrix (Ô E) (fromRows x.val (0 : Matrix n b (𝔸f E))) ↔
      IsIntMatrix (Ô E) x.val := by simp [IsIntMatrix]
  simp_rw [h_translate, thetaTerm_stdRowDatum_mul_of_mem_stdLevel X D _ 𝔠 σ' h_lFrame hu₀, p,
    lFrame,
    fun y' : G E s ↦ thetaTerm_stdRowDatum_eq X D V' 𝔠 v h_std c z g Y _ (h_fin_large y'),
    thetaTerm_stdColDatum_eq X D V' 𝔠 v' c z g Y y h_fin_small, h_int_iff, integral_const_mul]
  -- Both terms vanish unless `x` is integral, and then `det x` is a unit.
  split_ifs with hx
  on_goal 2 => ring
  have det_unit : x.det ∈ idelesUnitOff ∅ :=
    det_mem_idelesUnitOff_of_mul_mem hk hx (by simp [x, mul_assoc, mul_mem, hY])
  -- The finite slices are multiples of the vector in `h_identity` and of the vacuum.
  rw [namedVector_det_fromCols_eq_boxProd V' 𝔠 ε hx, namedVector_det_star_eq_vacElem V' 𝔠 x,
    rankTwist_eq_mul_of_splitting D]
  -- Bring the integrand over `[U W₁]` into the form of `h_identity`: the real point `w` acts
  -- through the real slice.
  have h_slice (y' : G E s) : (G.sum (y, y') * w)⁻¹.adeleMatrix * fromRows (m₂ := n) Y.val 0 =
      w⁻¹.adeleMatrix * fromRows (m₂ := n) B.val 0 := adeleMatrix_inv_sum_mul_mul_fromRows ..
  simp_rw [h_slice, w, thetaOnRealData_mul_real, thetaOnRealData_smul, fromRows_mul,
    Matrix.zero_mul, integral_const_mul]
  rw [h_identity B]
  -- Compare the scalars: `det B = det Y / det y` splits into an infinite and a finite factor;
  -- `det y` is unitary and `det x` is a unit of `Ô E`, so both have absolute value `1`.
  have det_inf : realIdele (infiniteDet B) = B.det * (finIdeleIncl x.det)⁻¹ := eq_mul_inv_of_mul_eq
    (det_eq_realIdele_mul_finIdeleIncl (Matrix.map_mul (f := RingHom.snd _ _))).symm
  have det_y : y.toUnitary.val.det = Unitary.toUnits y.det := Units.ext rfl
  have abs_inf : ideleAbs (realIdele (infiniteDet B)) = ideleAbs Y.det := by
    rw [det_inf]
    simp [B, det_y, ideleAbs_eq_one_of_mem_unitary, ideleAbs_finIdeleIncl_eq_one det_unit]
  -- on a unit `ζ` of `Ô E`, `χ⁻¹ (ζ̄) = χ⁻¹ (ζ) * ν (ζ / ζ̄)`
  have cut_star : invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces x.det) *
    𝔠.character.baseChange.finPart x.det =
      invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces (star x.det)) :=
    eq_of_div_eq_one (𝔠.invOnUnits_mul_finPart_div_star_eq_one det_unit)
  -- the two functionals of `(W₁, V')` differ by the factor `ν (det y) ^ 2`
  have h_twist (β : AutChar E) (f : 𝒮 (W₁.hom V')) (c' : Matrix b n (𝔸 E)) (φ : PairFock E s t') :
      thetaOnRealData W₁ V' (rankTwist 𝔠.character n) β f c' (g, y) φ =
        (𝔠.character.val y.det : ℂ) ^ 2 * thetaOnRealData W₁ V' (rankTwist 𝔠.character⁻¹ n) β f c'
          (g, y) φ := by
    simp [thetaOnRealData, rankTwist, pairWeil, sq, mul_assoc]
  rw [abs_inf, det_inf, ← cut_star, h_twist]
  simp [HeckeChar.finPart, rankTwist, AutChar.spaceChar, AutChar.baseChange_toUnits, det_y, κ₀, hN,
    B, G.adeleMatrix, Matrix.mul_assoc]
  field (disch := simp)

/-- Let `D` split `X` as `W₁` plus a hyperbolic space, let `𝔠` be a tame character, let `v` be a
Schwartz vector in the real (Fock) data `PairFock` of `(X, V' ⊕ W₁)`, and take the row datum
`stdRowDatum` of the L-block of the dual frame of `D` at the ramified places of `𝔠`. At the point
`radicalElement c z * levi (q, g)` of the parabolic subgroup, (a) the terms of the large theta
kernel, that of `(X, V' ⊕ W₁)`, are integrable, and (b) the Fourier coefficient of `thetaLarge` at
`j • T`, with `j` the purely imaginary element of the Weil data, vanishes under two conditions: `T`
is not of the form `yᴴ diag(t') y` at some infinite place (`¬RepresentedBy`), while the Gram matrix
of every `x` at which the real slice of `v` is non-zero has this form at all infinite places. -/
lemma hasIntegrableTerms_and_centreCoeff_thetaLarge_eq_zero (σ' : b ⊕ b ⊕ n ≃ m)
    {v : PairFock E r (t' ⊕ᵥ s)} (hv : IsSchwartzVector v) (c : Matrix n b (𝔸 E))
    (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E)) (g : G E s) :
    let Φ : Matrix (b ⊕ n) m (LocProd 𝔠.ramifiedPlaces) → ℂ :=
      stdRowDatum σ' 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL
    let p : G E r := D.radicalElement c z * D.levi (q, g)
    D.HasIntegrableTerms (V'.sum W₁) (rankTwist 𝔠.character⁻¹ m) (rankTwist 𝔠.character⁻¹ m)
        (localDatum X (V'.sum W₁) v Φ 𝔠.readsAt) p ∧
      ∀ T : Matrix b b E, ¬RepresentedBy t' (T.map toAdele) →
        SlicesVanishOutside D (V'.sum W₁) t' v →
        D.centreCoeff ((j : E) • T) (thetaLarge X (V'.sum W₁) 𝔠 v Φ) p = 0 := by
  obtain ⟨ε, -, h_std⟩ := (adaptedFrame 𝔠.readsAt D).exists_stdRowDatum_eq_stdDatum
    (χ := 𝔠.semilocalChar) σ'
  obtain ⟨⟨h_int, -⟩, h_zero⟩ := thetaTerm_eq_and_centreCoeff_eq_zero W₁ D (V'.sum W₁) 𝔠.readsAt
    (rankTwist 𝔠.character⁻¹ m) 𝔠.semilocalChar ε 1 (stdRowDatum_mem σ' 𝔠.semilocalChar)
      (by simpa using h_std) hv
    (rankTwist_eq_mul_of_splitting (ν := 𝔠.character⁻¹) D) c z q g
  exact ⟨h_int, h_zero t'⟩

/-- Let `D` split `X` as `W₁` plus a hyperbolic space, `V'` have rank `b` and signs `t'`, and `𝔠` be
a tame character. Let `v'` be a Schwartz vector in the real (Fock) data `PairFock` of `(X, V')` and
take the column datum `stdColDatum` for the L-block `l` of the dual frame of `D`, used at the
conjugates of the ramified places. At the point `radicalElement c z * levi (q, g)`, (a) the terms of
the small theta kernel, that of `(X, V')`, are integrable, and (b) the Fourier coefficient of
`thetaSmall` at `j • T`, with `j` the purely imaginary element of the Weil data, vanishes if the
signs `t'` do not represent `T` at the infinite places. -/
lemma hasIntegrableTerms_and_centreCoeff_thetaSmall_eq_zero {v' : PairFock E r t'}
    (hv' : IsSchwartzVector v') (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E))
    (g : G E s) :
    let Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ :=
      stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL
    let p : G E r := D.radicalElement c z * D.levi (q, g)
    D.HasIntegrableTerms V' (rankTwist 𝔠.character m) (upsilonU1 ^ card b)
        (localDatum X V' v' (fun y : Matrix b m (LocProd 𝔠.ramifiedPlaces) ↦ Ψ yᵀ) 𝔠.readsAt.star) p
          ∧
      ∀ T : Matrix b b E, ¬RepresentedBy t' (T.map toAdele) →
        D.centreCoeff ((j : E) • T) (thetaSmall X V' 𝔠 v' Ψ) p = 0 := by
  obtain ⟨⟨h_int, -⟩, h_zero⟩ := thetaTerm_eq_and_centreCoeff_eq_zero W₁ D V' 𝔠.readsAt.star
    (upsilonU1 ^ card b) 𝔠.semilocalChar 1 (fromRows 1 0)
      (stdColDatum_mem_schwartzBruhat 𝔠.semilocalChar
      (adaptedFrame 𝔠.readsAt D).blockRelations.isIntMatrix_dualL).transpose_mem_schwartzBruhat
    (stdColDatum_transpose_eq_stdDatum X D 𝔠) hv' (rankTwist_eq_mul_of_splitting D) c z q g
  -- the Gram matrix of any `x` in `V'` is represented by `t'`
  exact ⟨h_int, fun T hT ↦ h_zero t' T hT fun x _ w ↦ ⟨atRealPlace x w, gram_atRealPlace x w⟩⟩

/-- Let the adapted splitting `D` split `X` as `W₁`, of even rank, plus a hyperbolic space, and let
`σ' : b ⊕ b ⊕ n ≃ m` order the rows of a row datum. Let `v`, `v'` be Schwartz vectors in the real
(Fock) data `PairFock` of `(X, V' ⊕ W₁)`, `(X, V')` and let `ρ ≥ 0` be nonzero near `1`. The real
class of `V'` consists of the matrices of the form `yᴴ diag(t') y` at every infinite place
(`RepresentedBy t'`). Suppose that the real slices of `v` vanish at the points with Gram matrix
outside this class, or that `t' = -1` and the signs `s` contain a `1` with at most half of them
(`negCount`) equal to `-1`. Then there is `K > 0` such that, for every tame character `𝔠` of weight
`μ` (`SplitTameChar`), if `IsPeriodIdentity` holds with weight `ρ` and period `I₀`, there is a
number `C` with `‖C‖ = K * ‖I₀‖` and the following property. At the point
`radicalElement c z * levi (q, g)` the Fourier coefficient at `j • T` of `thetaLarge`, the theta
integral of `(X, V' ⊕ W₁)` on `v` and the row datum `stdRowDatum σ'` of the frame
`(adaptedFrame 𝔠.readsAt D).dualL`, is `C` times that of `thetaSmall`, the one of `(X, V')` on `v'`
and the column datum `stdColDatum` of that frame, if `(T, q)` is a test pair for `V'`: (a) `T` is
the form of `V'` and `q` is `scaleIdele E` times a basis of a lattice that is self-dual for `T`, or
(b) `T` is invertible and outside the real class of `V'`. -/
lemma exists_centreCoeff_eq_mul_of_isPeriodIdentity {σ' : b ⊕ b ⊕ n ≃ m}
    {v : PairFock E r (t' ⊕ᵥ s)}
    {v' : PairFock E r t'} (hn : 2 ∣ card n) {ρ : GInf E (t' ⊕ᵥ s) → ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ_ne_near_one : ∀ᶠ h : GInf E (t' ⊕ᵥ s) in nhds 1, ρ h ≠ 0) (hv : IsSchwartzVector v)
    (hv' : IsSchwartzVector v')
    (h_vanish_or_signs : SlicesVanishOutside D (V'.sum W₁) t' v ∨
      t' = -1 ∧ (∃ i : n, s i = 1) ∧ 2 * negCount s ≤ card n) :
    ∃ K : ℝ, 0 < K ∧ ∀ (𝔠 : SplitTameChar E μ) (I₀ : ℂ), IsPeriodIdentity X D V' 𝔠 v v' ρ I₀ →
      ∃ C : ℂ, ‖C‖ = K * ‖I₀‖ ∧
      ∀ (T : Matrix b b E) (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E))
          (g : G E s), IsSelfDualTestPair V' T q →
        D.centreCoeff ((j : E) • T)
            (thetaLarge X (V'.sum W₁) 𝔠 v
              (stdRowDatum σ' 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL))
            (D.radicalElement c z * D.levi (q, g)) =
          C * D.centreCoeff ((j : E) • T)
            (thetaSmall X V' 𝔠 v' (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL))
            (D.radicalElement c z * D.levi (q, g)) := by
  -- In case (a) each coefficient is the integral of one term of the theta kernel. The integral for
  -- the large side is unfolded in stages through `U V' × U W₁`, with the weight `ρ`, and the inner
  -- integral is computed by `exists_integral_thetaTerm_eq_of_periods`.
  classical
  -- the weight `ρ`, cut off at the finite places
  let ρ' : G E (t' ⊕ᵥ s) → ℂ := fun g ↦
    if ∃ u₀ : U 1 × U 1, U.blockSumOne u₀ * g.2 ∈ stdLevel E (b ⊕ n) then ρ g.1 else 0
  have hρ'_nonneg (g : G E (t' ⊕ᵥ s)) : 0 ≤ (ρ' g).re := by
    simpa [ρ', apply_ite Complex.re] using ite_nonneg (hρ₀ g.1) le_rfl
  have hρ'_ne : ∀ᶠ g : G E (t' ⊕ᵥ s) in nhds 1, (ρ' g).re ≠ 0 := by
    refine (hρ_ne_near_one.prod_nhds (isOpen_stdLevel.mem_nhds (one_mem _))).mono
      fun g ⟨hg_inf, hg_fin⟩ ↦ ?_
    unfold ρ'
    rwa [ite_eq_left ⟨1, by rwa [map_one, one_mul]⟩]
  -- `R ≠ 0` is the constant of unfolding in stages for `ρ'`
  obtain ⟨R, hR, h_stages⟩ := exists_integral_stages_eq_mul W₁.Γ volume volume volume G.sum
    G.isClosedEmbedding_sum ρ' hρ'_nonneg hρ'_ne
  let d₀ : (𝔸 E)ˣ := (scaleIdele E • V'.x).det
  let κ₀ : ℂ := vacuumFactor (isAdapted_homSource D (V'.sum W₁)) /
    vacuumFactor (isAdapted_homSource D V') * √(ideleAbs d₀) ^ card n
  refine ⟨‖R * κ₀‖, norm_pos_iff.2 (mul_ne_zero hR (by simp [κ₀])), fun 𝔠 I₀ h_period ↦ ?_⟩
  -- up to a constant `ε` of norm `1`, the row datum is the standard datum of the local frame of `D`
  obtain ⟨ε, hε, h_std⟩ := (adaptedFrame 𝔠.readsAt D).exists_stdRowDatum_eq_stdDatum
    (χ := 𝔠.semilocalChar) σ'
  refine ⟨R * (κ₀ * ε * 𝔠.character.baseChange.val d₀ * I₀),
    by simp [hε, mul_assoc, Circle.norm_coe],
    fun T c z q g hT ↦ ?_⟩
  obtain ⟨int_large, zero_large⟩ :=
    hasIntegrableTerms_and_centreCoeff_thetaLarge_eq_zero X D V' 𝔠 σ' hv c z q g
  obtain ⟨int_small, zero_small⟩ :=
    hasIntegrableTerms_and_centreCoeff_thetaSmall_eq_zero X D V' 𝔠 hv' c z q g
  obtain ⟨Y, k, hk, rfl, hY, rfl⟩ | ⟨h_unit, h_real⟩ := hT
  · -- At `V'.J` each coefficient is the integral of one term: that of `fromRows 1 0`, whose
    -- stabiliser is `W₁.Γ`, and that of `1`, whose stabiliser is trivial.
    obtain ⟨inv_large, integrable_large, coeff_large⟩ :=
      D.centreCoeff_eq_integral_stabilizer int_large continuous_const (by simp)
        (by simpa only [gram_sum_fromRows_one_zero] using V'.isUnit_J)
        (mem_map_sum_iff_fixes_cols V')
    obtain ⟨-, -, coeff_small⟩ := D.centreCoeff_eq_integral_stabilizer int_small continuous_const
      (by simp) (x₀ := 1) (S := ⊥) (by simp) (by simp [eq_comm])
    simp only [mul_one, conjTranspose_one, one_mul, quotMeasure_bot, gram_sum_fromRows_one_zero]
      at inv_large integrable_large coeff_large coeff_small
    -- Unfold the integral over `W₁.Γ \ U (V' ⊕ W₁)` in stages through `U V' × U W₁`.
    have h_unfold := h_stages _ (by unfold Splitting.thetaTerm; fun_prop) inv_large
      integrable_large _ fun ⟨h, u⟩ ↦
        exists_integral_thetaTerm_eq_of_periods X D V' 𝔠 hn h_period h_std c z g hk hY h u
    rw [← coeff_small, ← mul_assoc R] at h_unfold
    exact coeff_large.trans h_unfold
  · -- Outside the real class both coefficients vanish: for the large side either by the support
    -- of the slices or, when `t' = -1`, by the signs (`centreCoeff_eq_zero_of_not_representedBy`).
    rw [zero_small T h_real, mul_zero]
    obtain h_supp | ⟨ht', ⟨i, hi⟩, h_neg⟩ := h_vanish_or_signs
    · exact zero_large T h_real h_supp
    refine centreCoeff_eq_zero_of_not_representedBy (.inr i) (fun τ ↦ ?_) hi (by simp [ht'])
      (rankTwist_eq_mul_of_splitting D) h_unit (by rwa [← ht']) int_large
    obtain ⟨N, hN⟩ : ∃ N : ℕ, card n = 2 * N := hn
    suffices (N : ℤ) < negCount (-s) + μ τ by simpa [hN]
    linarith [negCount_neg_add s, 𝔠.weight_pos τ]

/-- Let `D` split `X` as `W₁` plus a hyperbolic space, where `W₁` has even rank, and let `D₁` split
`W₁` as `W` plus a hyperbolic plane. Let both splittings be adapted. Let `v`, `v'` be Schwartz
vectors in the real (Fock) data `PairFock` of `(X, V' ⊕ W₁)`, `(X, V')` and let `ρ ≥ 0` be nonzero
near `1`. Suppose that the real slices of `v` vanish at the points whose Gram matrix is not
represented by the signs `t'` of `V'`, or that `t' = -1` and the signs `s` of `W₁` contain a `1`
with at most half of them equal to `-1`. Then there is `K > 0` such that for every tame character
`𝔠` of weight `μ`, if `IsPeriodIdentity` holds with weight `ρ` and period `I₀`, then there is a
number `C` with `‖C‖ = K * ‖I₀‖` such that for every integral `z` at the ramified places the theta
integral `thetaLarge` of `(X, V' ⊕ W₁)` on `v` and the row datum `stdRowDatum σ' χ z` (`χ⁻¹ ∘ det`
of the rows of `z` and the variable, ordered by `σ'`, where `χ = 𝔠.semilocalChar`) is `C` times the
theta integral `thetaSmall` of `(X, V')` on `v'` and the column datum `x ↦ χ⁻¹ (det (z x))`. -/
lemma exists_thetaLarge_eq_smul_of_isPeriodIdentity [IsBaseAdapted D₁] {σ' : b ⊕ b ⊕ n ≃ m}
    {v : PairFock E r (t' ⊕ᵥ s)} {v' : PairFock E r t'} (hn : 2 ∣ card n)
    {ρ : GInf E (t' ⊕ᵥ s) → ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ_ne_near_one : ∀ᶠ h : GInf E (t' ⊕ᵥ s) in nhds 1, ρ h ≠ 0)
    (hv : IsSchwartzVector v) (hv' : IsSchwartzVector v')
    (h_vanish_or_signs : SlicesVanishOutside D (V'.sum W₁) t' v ∨
      t' = -1 ∧ (∃ i : n, s i = 1) ∧ 2 * negCount s ≤ card n) :
    ∃ K : ℝ, 0 < K ∧ ∀ (𝔠 : SplitTameChar E μ) (I₀ : ℂ), IsPeriodIdentity X D V' 𝔠 v v' ρ I₀ →
      ∃ C : ℂ, ‖C‖ = K * ‖I₀‖ ∧ ∀ z : Matrix b m (LocProd 𝔠.ramifiedPlaces), IsIntMatrix O z →
        thetaLarge X (V'.sum W₁) 𝔠 v (stdRowDatum σ' 𝔠.semilocalChar z) =
          C • thetaSmall X V' 𝔠 v' (stdColDatum 𝔠.semilocalChar z) := by
  -- The difference `𝒟` of the two sides is a linear map on data for `V'`. At one standard datum
  -- it vanishes at self-dual lattices (`exists_centreCoeff_eq_mul_of_isPeriodIdentity`);
  -- `IsEquivariantLift.apply_eq_zero_of_areMatched` then gives `𝒟 = 0` on all standard data.
  obtain ⟨K, hK, h_coeff⟩ :=
    exists_centreCoeff_eq_mul_of_isPeriodIdentity X D V' (μ := μ) (σ' := σ') hn hρ₀ hρ_ne_near_one
      hv hv'
      h_vanish_or_signs
  refine ⟨K, hK, fun 𝔠 I₀ h_period ↦ ?_⟩
  obtain ⟨C, hC, coeff_eq⟩ := h_coeff 𝔠 I₀ h_period
  have hm : 2 ∣ card m := (dvd_add hn (dvd_mul_right 2 _)).trans D.card_eq.symm.dvd
  obtain ⟨M, 𝒟, h_rep, h𝒟⟩ := exists_isEquivariantLift_eq_thetaLarge_sub_smul X (V'.sum W₁) V' 𝔠 σ'
    hm hv hv' C
  have 𝒟_std {z : Matrix b m (LocProd 𝔠.ramifiedPlaces)} (hz : IsIntMatrix O z) :
      stdColDatum 𝔠.semilocalChar z ∈ M ∧ 𝒟 (stdColDatum 𝔠.semilocalChar z) =
        thetaLarge X (V'.sum W₁) 𝔠 v (stdRowDatum σ' 𝔠.semilocalChar z) -
          C • thetaSmall X V' 𝔠 v' (stdColDatum 𝔠.semilocalChar z) :=
    h𝒟 (stdColDatum_mem_schwartzBruhat _ hz).1 (areMatched_stdRowDatum_stdColDatum σ' hz)
  refine ⟨C, hC, fun z hz ↦ sub_eq_zero.1 ?_⟩
  set z₀ : Matrix b m (LocProd 𝔠.ramifiedPlaces) := (adaptedFrame 𝔠.readsAt D).dualL
  have hz₀ : IsIntMatrix O z₀ := (adaptedFrame 𝔠.readsAt D).blockRelations.isIntMatrix_dualL
  obtain ⟨h_mem₀, h_diff₀⟩ := 𝒟_std hz₀
  rw [← (𝒟_std hz).right]
  refine h_rep.apply_eq_zero_of_areMatched D D₁ V' (fun T c y q g hT ↦ ?_) h_mem₀
    (stdColDatum_mem_schwartzBruhat _ hz).1 (areMatched_stdRowDatum_stdColDatum σ' hz)
  -- the coefficient of `𝒟` at `z₀` is the difference of the two sides of `coeff_eq`
  let F : G E r → ℂ := thetaLarge X (V'.sum W₁) 𝔠 v (stdRowDatum σ' 𝔠.semilocalChar z₀)
  let F' : G E r → ℂ := thetaSmall X V' 𝔠 v' (stdColDatum 𝔠.semilocalChar z₀)
  let p : G E r := D.radicalElement c y * D.levi (q, g)
  have hF : IsAutFunction X F :=
    (𝔠.readsAt.isTargetBounded hv (stdRowDatum_mem σ' 𝔠.semilocalChar)).isAutFunction_thetaIntegral
  have hF' : IsAutFunction X F' := (𝔠.readsAt.star.isTargetBounded hv'
    (stdColDatum_mem_schwartzBruhat 𝔠.semilocalChar hz₀).transpose_mem_schwartzBruhat
    ).isAutFunction_thetaIntegral
  calc D.centreCoeff ((j : E) • T) (𝒟 (stdColDatum 𝔠.semilocalChar z₀)) p
      = D.centreCoeff ((j : E) • T) F p - C * D.centreCoeff ((j : E) • T) F' p := by
        simpa only [h_diff₀, mul_one] using
          D.centreCoeff_mul_right_sub_smul hF hF' C 1 ((j : E) • T) p
    _ = 0 := sub_eq_zero.2 (coeff_eq T c y q g hT)

/-- Let the adapted splittings `D` and `D₁` split `X` as `W₁` plus a hyperbolic space and `W₁`, of
even rank, as `W` plus a hyperbolic plane. Let `V = V' ⊕ W₁`, let `v`, `v'` be Schwartz vectors in
the real (Fock) data `PairFock` of `(X, V)`, `(X, V')`, and let `ρ ≥ 0` be nonzero near `1`. Suppose
(a): for every tame character `𝔠` of weight `μ`, `IsPeriodIdentity` holds with weight `ρ` and period
`period 𝔠`. Suppose (b): either the real slices of `v` vanish at the points whose Gram matrix is not
represented by the signs `t'` of `V'`, or `t' = -1` and the signs `s` of `W₁` contain a `1` with at
most half of them equal to `-1`. Then `RowColExchangeIdentity` holds with
`ℓ 𝔠 = ‖period 𝔠‖ ^ 2 / L_*(n / 2)`: there is a real `C` such that for every `𝔠` some `c : ℂ` has
`C * ‖c‖ ^ 2 = L_*(rk V - rk X / 2) * ℓ 𝔠` and, for all integral `z`, the theta integral
`thetaLarge` of `(X, V)` on `v` and the row datum of `z` is `c` times the theta integral
`thetaSmall` of `(X, V')` on `v'` and the column datum `x ↦ χ⁻¹ (det (z x))`. Here `n` is the rank
of `W₁` and `L_*(e) = lValueProdInt 𝔠 e` is `∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ i ≤ e} |L^S(i, ν)| ^ 2`
for `ν = 𝔠.character` and `S = 𝔠.ramifiedPlaces`. -/
lemma rowColExchangeIdentity_of_periods [IsBaseAdapted D₁] {σ' : b ⊕ b ⊕ n ≃ m}
    {v : PairFock E r (t' ⊕ᵥ s)} {v' : PairFock E r t'} (period : SplitTameChar E μ → ℂ)
    (hn : 2 ∣ card n) {ρ : GInf E (t' ⊕ᵥ s) → ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ_ne_near_one : ∀ᶠ h : GInf E (t' ⊕ᵥ s) in nhds 1, ρ h ≠ 0) (hv : IsSchwartzVector v)
      (hv' : IsSchwartzVector v')
    (h_period : ∀ 𝔠 : SplitTameChar E μ, IsPeriodIdentity X D V' 𝔠 v v' ρ (period 𝔠))
    (h_vanish_or_signs : SlicesVanishOutside D (V'.sum W₁) t' v ∨
      t' = -1 ∧ (∃ i : n, s i = 1) ∧ 2 * negCount s ≤ card n) :
    RowColExchangeIdentity X (V'.sum W₁) V' μ σ' v v' fun 𝔠 : SplitTameChar E μ ↦
      ‖period 𝔠‖ ^ 2 / lValueProdInt 𝔠 (card n / 2) := by
  obtain ⟨K, hK, h_identity⟩ :=
    exists_thetaLarge_eq_smul_of_isPeriodIdentity X D D₁ V' (μ := μ) (σ' := σ') hn hρ₀
      hρ_ne_near_one hv hv'
      h_vanish_or_signs
  choose C hC h_eq using fun 𝔠 : SplitTameChar E μ ↦ h_identity 𝔠 (period 𝔠) (h_period 𝔠)
  refine ⟨hv, hv', K⁻¹ ^ 2, fun 𝔠 ↦ ⟨C 𝔠, ?_, h_eq 𝔠⟩⟩
  -- `K` cancels, and `card (b ⊕ n) - card m / 2 = card n / 2`
  have h_rank : (card (b ⊕ n) : ℤ) - card m / 2 = card n / 2 := by grind [card_sum, D.card_eq]
  rw [hC, h_rank]
  field [(lValueProdInt_pos 𝔠 (card n / 2)).ne']

end New.Exchange

end GrhPort0

-- New.Determinant.Exchange.RealVectors
section GrhPort1

/-!
# Smooth local Witt theorem and the exchange identity for `V' ⊕ W₁` and `V'`

Construction of the data at the real places for the identity `New.Exchange.RowColExchangeIdentity`
between the theta integrals of the pairs `(X, V' ⊕ W₁)` and `(X, V')`, where `X` splits over `W₁`.

* `New.Exchange.exists_isSchwartzVector_realSlice_eq`: a Schwartz Fock vector whose slices are a
  bump function times `realWeil 1 v`, scaled so that its slice at 0 for the opposite splitting is
  `v`.
* `New.Exchange.exists_contDiff_witt`: a local form of Witt's theorem for spans: frames near a
  nondegenerate frame `x` lie in the span of a unitary image of `x` that depends smoothly on them.
* `New.Exchange.exists_rowColExchangeIdentity_sum`: two vectors for which
  `New.Exchange.RowColExchangeIdentity` holds for these two pairs, one of them with a prescribed
  slice at 0.

Notions from other files:
* `New.Space.Splitting`: a decomposition V = (lE^p ⊕ kE^p) ⊥ iV₀ with dual isotropic frames l, k and
  an isometric embedding i of V₀; `New.Space.Splitting.symm` exchanges k and l. It is adapted
  (`New.Exchange.IsBaseAdapted`) if the frames are orthonormal at the infinite places and integral
  at the finite ones.
* `New.PairFock E s t`: the Fock space of matrices whose `(i, j)` coordinate has the sign
  `t i * s j`, repeated at every infinite place. These signs are `New.homSigns s t`, and repeating
  them at every place is `New.realSigns`.
* `New.realPairWeil γ γ'`: the Weil representation on this Fock space, restricted to a pair of
  unitary groups at the infinite places, twisted by the powers of the determinants with exponents
  `γ` on the second and `-γ'` on the first.
* `New.Exchange.IsSchwartzVector`: all moments of the Fock vector are finite.
* `New.Exchange.realSlice`: the slice of a vector in the mixed Schrödinger–Fock model of an adapted
  splitting.
* `New.Exchange.RowColExchangeIdentity`: two theta integrals are proportional on admissible data,
  with a formula for the absolute value of the factor.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work. See
`Lib.Adelic.Witt.IwasawaDecomposition` for sources.
-/

namespace New.Exchange

open Matrix NumberField MeasureTheory Complex Fock Space Filter ContDiff Norms.Elementwise Finset
  Function Splitting Measure MixedModel GeneralLinearGroup ENNReal IsHermitianInvolution U

variable {E n a b m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}

/-- Let `τ ≥ 0` be smooth, compactly supported and nonzero at some `y`, and let `v` be a Schwartz
vector for `(W₁, V')`. Then there are a complex number `κ` and a Schwartz vector `Λ` for `(X, V')`
whose slice at each `x` is `τ x • κ` times `realWeil 1 v`, and whose slice at `0` for `D.symm`, the
splitting with the two isotropic frames exchanged, is `v`. -/
lemma exists_isSchwartzVector_realSlice_eq (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : a → ℤˣ}
    (V' : Space E a t') (τ : (InfinitePlace E × a × b → ℂ) → ℝ) (hτ : ContDiff ℝ ∞ τ)
    {v : fockSpace (realSigns E (homSigns s t'))} (hv : IsSchwartzVector v)
    (hsupp : HasCompactSupport τ) (hτ₀ : 0 ≤ τ) (y : InfinitePlace E × a × b → ℂ) (hy : τ y ≠ 0) :
    ∃ (κ : ℂ) (Λ : fockSpace (realSigns E (homSigns r t'))),
      IsSchwartzVector Λ ∧
      realSlice D.symm V' 0 Λ = v ∧
      ∀ x : InfinitePlace E × a × b → ℂ,
        (isAdapted_homSource D V').mixedModel.slice x Λ = (τ x • κ) • realWeil 1 v := by
  -- Choose `κ` so that `τ κ` and the Gaussian slices of the vacuum have the same integral. The
  -- slice at `0` for `D.symm` is the integral of all slices, so the section `τ κ • v` gives `v`.
  have hpos : 0 < ∫ x, τ x ∂normalizedVolume _ :=
    hτ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hsupp hτ₀ hy
  set 𝓜 := (isAdapted_homSource D V').mixedModel
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ,
      ∫ x, 𝓜.slice x Fock.vacVector 0 ∂normalizedVolume _ = (∫ x, τ x ∂normalizedVolume _ : ℝ) *
        κ :=
    ⟨_, (mul_div_cancel₀ _ (ofReal_ne_zero.2 hpos.ne')).symm⟩
  obtain ⟨Λ, hΛ, hslice⟩ := 𝓜.exists_isSchwartzVector_slice_eq (hτ.smul_const κ) hsupp.smul_right
    (u := fun _ ↦ 1) contDiff_const hv
  -- It is enough to compare the two vectors after tensoring with zero terms.
  refine ⟨κ, Λ, hΛ, eq_of_integrated_zeroTerm_eq (isAdapted_homSource D.symm V') fun f ↦ ?_, hslice⟩
  -- Both sides are integrals of slices for `volume`, which is a multiple of the Haar measure
  -- `vacuumMeasure` moved by `star g`, for the change of frame `g`.
  let g : GL (a × b) (𝔸 E) := adaptedHomBasis b V'
  have : MeasurableConstSMul (GL (a × b) (𝔸 E)) (a × b → 𝔸 E) :=
    ContinuousConstSMul.toMeasurableConstSMul
  let ν : Measure (a × b → 𝔸 E) := DomMulAct.mk (star g) • vacuumMeasure
  obtain ⟨c, hc⟩ : ∃ c : NNReal, volume = c • ν := ⟨_, isAddLeftInvariant_eq_smul volume ν⟩
  let term (x : a × b → 𝔸 E) : 𝒮 (X.hom V') → 𝒮 (W₁.hom V') :=
    (D.homSource V').slice ((g⁻¹ : GL (a × b) (𝔸 E)).valᴴ *ᵥ x)
  suffices h : ∫ x, term x ((X.hom V').integrated Λ f) ∂vacuumMeasure =
      ∫ x, (W₁.hom V').integrated v (term x ((X.hom V').projReal f)) ∂vacuumMeasure by
    calc _ = (D.symm.homSource V').zeroTerm ((X.hom V').integrated Λ f) :=
        (zeroTerm_integrated (isAdapted_homSource D.symm V') Λ f).symm
      _ = ∫ x, (D.homSource V').slice x ((X.hom V').integrated Λ f) :=
        symm_homSource_zeroTerm_eq_integral D V' _
      _ = ∫ x,
          (W₁.hom V').integrated v ((D.homSource V').slice x ((X.hom V').projReal f)) := by
        simpa [hc, ν, term, integral_domSMul, star, -coe_units_inv] using congrArg (c • ·) h
      _ = (W₁.hom V').integrated v ((D.symm.homSource V').zeroTerm ((X.hom V').projReal f)) := by
        rw [symm_homSource_zeroTerm_eq_integral,
          ← (integrated _ v).integral_comp_comm (by fun_prop)]
  -- In real and finite coordinates, both integrands are a function of the real variable times the
  -- same function `ψ` of the finite one.
  have term_eq (Φ : PairFock E r t') (x : a × b → 𝔸 E) : term x ((X.hom V').integrated Φ f) =
      (W₁.hom V').integrated (𝓜.slice (realCoord x) Φ) ((D.homSource V').slice
        (g⁻¹.valᴴ *ᵥ fun i ↦ (0, (x i).2)) ((X.hom V').projReal f)) :=
    slice_integrated (isAdapted_homSource D V') x Φ f
  let ψ (x : a × b → 𝔸f E) : 𝒮 (W₁.hom V') :=
    (W₁.hom V').integrated v ((D.homSource V').slice
      (g.val⁻¹ᴴ *ᵥ fun i ↦ (0, (WeilData.scaleIdele E).val.2 * x i)) ((X.hom V').projReal f))
  let μ := (normalizedVolume (InfinitePlace E × a × b)).prod (latticeMeasure E (a × b))
  -- Split off the real integrals (Fubini) and compare them by `hκ`.
  have h : ∫ x, ((τ x.1 : ℂ) * κ) • ψ x.2 ∂μ = ∫ x, 𝓜.slice x.1 Fock.vacVector 0 • ψ x.2 ∂μ := by
    rw [integral_prod_smul (fun x ↦ (τ x : ℂ) * κ) ψ, integral_mul_const, integral_complex_ofReal,
      integral_prod_smul (fun x ↦ 𝓜.slice x Fock.vacVector 0) ψ, hκ]
  -- Here `projReal` is `integrated` at the vacuum, so `term_eq` applies to both sides.
  simp only [term_eq]
  -- Insert the slice of `Λ` and split the adelic variable into real and finite parts.
  simpa [g, (adelicSum E 1).integral_eq_integral_prod, adelicSum, realCoord.eq_unfold, hslice]
    using h

/-- Taking the slice at `0` is onto on Schwartz vectors. Every Schwartz vector `v` (all moments
finite) in the Fock space `PairFock E s t'` of `(W₁, V')` is the slice at `0` of a Schwartz vector
in the Fock space `PairFock E r t'` of `(X, V')`. -/
lemma exists_isSchwartzVector_realSlice_zero_eq (A : X.Splitting W₁ b) [IsBaseAdapted A]
    {t' : a → ℤˣ} (V' : Space E a t') {v : PairFock E s t'} (hv : IsSchwartzVector v) :
    ∃ w : PairFock E r t', IsSchwartzVector w ∧ realSlice A V' 0 w = v := by
  -- Prescribe the slices along `A.symm`, with the standard smooth bump function. The splitting
  -- opposite to `A.symm` is `A` by definition.
  let τ : (InfinitePlace E × a × b → ℂ) → ℝ := ExistsContDiffBumpBase.u
  have hτ_zero : τ 0 ≠ 0 := (ExistsContDiffBumpBase.u_support _).ge (by simp)
  obtain ⟨-, w, hw, hw_zero, -⟩ := exists_isSchwartzVector_realSlice_eq A.symm V' τ
    (ExistsContDiffBumpBase.u_smooth _) hv (ExistsContDiffBumpBase.u_compact_support _)
    ExistsContDiffBumpBase.u_nonneg 0 hτ_zero
  exact ⟨w, hw, hw_zero⟩

/-- A smooth local form of Witt's theorem, for spans. Let `J` be Hermitian and `x` a frame
(a matrix of column vectors) with invertible Gram matrix `xᴴ * J * x`. There are elements `k y` of
the unitary group `U J`, indexed by all frames `y`, such that the matrix of `k y` is a smooth
function of `y` and, for `y` near `x`, the columns of `y` are linear combinations of those of
`k y * x`. -/
theorem exists_contDiff_witt {J : Matrix m m ℂ} (hJ : Jᴴ = J) {x : Matrix m b ℂ}
    (hdet : (xᴴ * J * x).det ≠ 0) :
    ∃ k : Matrix m b ℂ → U J,
      ContDiff ℝ ∞ (fun y : Matrix m b ℂ ↦ (k y : Matrix m m ℂ)) ∧
      ∀ᶠ y : Matrix m b ℂ in nhds x, ∃ c : Matrix b b ℂ, (k y : Matrix m m ℂ) * x * c = y := by
  -- `L a` lies in the Lie algebra of `U J`, and `a - L a` keeps the span of `x`. The map
  -- `T a = exp (L a) * (a - L a)` has derivative the identity at `1`, so it has a local inverse
  -- `A`; apply `A` to a matrix `z y` near `1` with `z y * x = y`.
  let w : Matrix b m ℂ := (xᴴ * J * x)⁻¹ * xᴴ
  have hw (y : Matrix m b ℂ) : y * w * J * x = y := by
    rw [Matrix.mul_assoc] at hdet
    simp [w, hdet, Matrix.mul_assoc]
  let L (a : Matrix m m ℂ) : Matrix m m ℂ := (a * x * w - x * w * aᴴ) * J
  have hL (a : Matrix m m ℂ) : L a ∈ unitaryLie J := by
    simp [unitaryLie, L, w, hJ, conjTranspose_nonsing_inv, Matrix.mul_assoc, sub_mul, mul_sub]
  have hL_span (a : Matrix m m ℂ) : (a - L a) * x = x * (w * aᴴ * J * x) := by
    simp only [L, Matrix.sub_mul, hw, _root_.sub_sub_cancel, Matrix.mul_assoc x]
  let T (a : Matrix m m ℂ) : Matrix m m ℂ := NormedSpace.exp (L a) * (a - L a)
  have hL₁ : L 1 = 0 := by simp [L]
  have hT₁ : T 1 = 1 := by simp [T, hL₁]
  have hT' : HasFDerivAt T (ContinuousLinearEquiv.refl ℝ _).toContinuousLinearMap 1 := by
    obtain ⟨L', hL'⟩ := (by fun_prop : ContDiff ℝ 1 L).differentiable_one 1
    open Norms.L2Operator in
      -- The product rule gives `(id - L') + L'`.
      refine ((HasFDerivAt.comp 1 (by simpa [hL₁] using hasFDerivAt_exp_zero) hL').fun_mul'
        ((hasFDerivAt_id 1).fun_sub hL')).congr_fderiv ?_
      simp only [Function.comp_apply, hL₁, NormedSpace.exp_zero, sub_zero, id, one_smul,
        MulOpposite.op_one]
      exact sub_add_cancel _ L'
  obtain ⟨A, hA, hTA⟩ : ∃ A, ContDiff ℝ ∞ A ∧ ∀ᶠ z in nhds 1, T (A z) = z := by
    have hT : ContDiffAt ℝ ω T 1 := by fun_prop
    obtain ⟨A, hA, h_eq⟩ := exists_contDiff_eventuallyEq (hT.to_localInverse hT' (by simp))
    rw [← hT₁]
    exact ⟨A, hA, (h_eq.fun_comp T).trans (HasStrictFDerivAt.eventually_right_inverse _)⟩
  let z (y : Matrix m b ℂ) : Matrix m m ℂ := 1 - (x - y) * w * J
  have hz : Tendsto z (nhds x) (nhds 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp [z])
  refine ⟨fun y ↦ expU ⟨L (A (z y)), hL _⟩, by
    have h1 : ContDiff ℝ ∞ (fun y : Matrix m b ℂ ↦ NormedSpace.exp (L (A (z y)))) :=
      (by fun_prop : ContDiff ℝ ∞ fun a : Matrix m m ℂ ↦ NormedSpace.exp (L a)).comp
        (hA.comp (by fun_prop : ContDiff ℝ ∞ z))
    simpa using h1,
    (hz.eventually hTA).mono fun y hy ↦ ⟨w * (A (z y))ᴴ * J * x, ?_⟩⟩
  calc NormedSpace.exp (L (A (z y))) * x * (w * (A (z y))ᴴ * J * x)
    _ = T (A (z y)) * x := by rw [Matrix.mul_assoc, ← hL_span, ← Matrix.mul_assoc]
    _ = z y * x := by rw [hy]
    _ = y := by simp [z, Matrix.sub_mul, hw]

/-- The external product `realBoxProd he v w` of two Schwartz Fock vectors (all moments finite), for
a splitting `e` of the coordinates compatible with the signs, is a Schwartz vector. -/
lemma isSchwartzVector_realBoxProd {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁]
    [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {ε : ι → ℤˣ} {ε₁ : ι₁ → ℤˣ} {ε₂ : ι₂ → ℤˣ}
    {e : ι₁ ⊕ ι₂ ≃ ι}
    (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) {v : fockSpace ε₁} {w : fockSpace ε₂} (hv : IsSchwartzVector v)
    (hw : IsSchwartzVector w) : IsSchwartzVector (realBoxProd he v w) := by
  -- `realBoxProd he v w` is an iterated integral of translates of the vacuum, against `w` and then
  -- `v`; padding a vector with zeros does not increase its maximum norm.
  intro N
  have pad_left (x : ι₁ → ℂ) : ‖(realCoordSum he).equiv (x, 0)‖ₑ ≤ ‖x‖ₑ := by
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe, pi_nnNorm_le_iff]
    intro i
    have hcoe : (realCoordSum he).equiv (x, 0) i = (x ⊕ᵥ 0) (e.symm i) := rfl
    rw [hcoe]
    rcases _h : e.symm i with j | k
    · simpa using nnNorm_le_pi_nnNorm x j
    · simp
  have pad_right (y : ι₂ → ℂ) : ‖(realCoordSum he).equiv (0, y)‖ₑ ≤ ‖y‖ₑ := by
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_le_coe, pi_nnNorm_le_iff]
    intro i
    have hcoe : (realCoordSum he).equiv (0, y) i = ((0 : ι₁ → ℂ) ⊕ᵥ y) (e.symm i) := rfl
    rw [hcoe]
    rcases _h : e.symm i with j | k
    · simp
    · simpa using nnNorm_le_pi_nnNorm y k
  let inner : fockSpace ε := ∫ y, w y • realHeisenbergOp ((realCoordSum he).equiv (0, y))
    Fock.vacVector
    ∂normalizedVolume ι₂
  have inner_le : fockMoment N inner ≤
      fockMoment N (Fock.vacVector : fockSpace ε) * fockMoment N w := by
    refine (fockMoment_integral_le _).trans (lintegral_fockMoment_smul_le fun y ↦ ?_)
    grw [fockMoment_realHeisenbergOp_le, pad_right, mul_comm]
  have outer_le : fockMoment N (realBoxProd he v w) ≤
      fockMoment N (Fock.vacVector : fockSpace ε) * fockMoment N w * fockMoment N v := by
    refine (fockMoment_integral_le _).trans (lintegral_fockMoment_smul_le fun x ↦ ?_)
    change fockMoment N (realHeisenbergOp ((realCoordSum he).equiv (x, 0)) inner) ≤ _
    grw [fockMoment_realHeisenbergOp_le, pad_left, inner_le, mul_comm]
  exact ne_top_of_le_ne_top (mul_ne_top (mul_ne_top (isSchwartzVector_vacVector N) (hw N)) (hv N))
    outer_le

/-- Matrix inversion agrees, near a matrix `A₀` of nonzero determinant, with a function that is
smooth on all matrices. -/
lemma exists_contDiff_eventuallyEq_inv {A₀ : Matrix b b ℂ} (hdet : A₀.det ≠ 0) :
    ∃ γ : Matrix b b ℂ → Matrix b b ℂ,
      ContDiff ℝ ∞ γ ∧ γ =ᶠ[nhds A₀] fun A : Matrix b b ℂ ↦ A⁻¹ := by
  -- The inverse is the adjugate, a polynomial in the entries, divided by the determinant.
  have det_smooth : ContDiffAt ℝ ω (fun A : Matrix b b ℂ ↦ A.det) A₀ := by
    simp only [det_apply]
    fun_prop
  have adjugate_smooth : ContDiffAt ℝ ω (fun A : Matrix b b ℂ ↦ A.adjugate) A₀ := by
    refine contDiffAt_pi.2 fun i : b ↦ contDiffAt_pi.2 fun j : b ↦ ?_
    simp only [adjugate_apply, det_apply, updateRow_apply, prod_ite]
    fun_prop
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact exists_contDiff_eventuallyEq ((det_smooth.inv hdet).smul adjugate_smooth)

/-- If `x * A` has an invertible Gram matrix for `J` and equals `g * x₀ * c` with `g` in the unitary
group `U J`, then `x` has the same form `g * x₀ * c'`, and `c'` carries the Gram matrix of `x₀` to
that of `x`. -/
lemma exists_mul_mul_eq_and_gram_eq {J : Matrix m m ℂ} (g : U J) {x₀ x : Matrix m b ℂ}
    {A c : Matrix b b ℂ}
    (hc : (g : Matrix m m ℂ) * x₀ * c = x * A) (hdet : ((x * A)ᴴ * J * (x * A)).det ≠ 0) :
    ∃ c' : Matrix b b ℂ,
      (g : Matrix m m ℂ) * x₀ * c' = x ∧ c'ᴴ * (x₀ᴴ * J * x₀) * c' = xᴴ * J * x := by
  rw [gram_mul, det_mul] at hdet
  have hx : (g : Matrix m m ℂ) * x₀ * (c * A⁻¹) = x := by
    simp [← Matrix.mul_assoc, hc, right_ne_zero_of_mul hdet]
  exact ⟨c * A⁻¹, hx, by conv_rhs => rw [← hx, gram_mul, U.gram_invariant]⟩

/-- Smooth data for Witt's theorem near a frame `x₀`, for a form `J`: a function `γ` on square
matrices, unitary elements `k y` indexed by frames `y`, and a bump function `σ` on families of
frames. For each member `y` of a family at which `σ` does not vanish, `γ` inverts the Gram matrix of
`y` and `y` lies in the span of `k y * x₀`. -/
structure IsWittBump {ι : Type*} [Fintype ι] (J : Matrix m m ℂ) (x₀ : Matrix m b ℂ)
    (γ : Matrix b b ℂ → Matrix b b ℂ) (k : Matrix m b ℂ → U J) (σ : (ι → Matrix m b ℂ) → ℝ) :
    Prop where
  /-- `γ` is smooth. -/
  contDiff_inv : ContDiff ℝ ∞ γ
  /-- `γ` inverts the Gram matrix of `x₀`. -/
  inv_gram_base : γ (x₀ᴴ * J * x₀) = (x₀ᴴ * J * x₀)⁻¹
  /-- The matrix of `k y` is a smooth function of `y`. -/
  contDiff_unitary : ContDiff ℝ ∞ fun y : Matrix m b ℂ ↦ (k y : Matrix m m ℂ)
  /-- `σ` is smooth. -/
  contDiff_bump : ContDiff ℝ ∞ σ
  /-- `σ` has compact support. -/
  hasCompactSupport_bump : HasCompactSupport σ
  /-- `σ` is nonnegative. -/
  bump_nonneg : ∀ x : ι → Matrix m b ℂ, 0 ≤ σ x
  /-- `σ` is `1` at the constant family `x₀`. -/
  bump_base : σ (fun _ : ι ↦ x₀) = 1
  /-- Where `σ` does not vanish, each frame `y` lies in the span of `k y * x₀`. -/
  exists_mul_eq : ∀ x : ι → Matrix m b ℂ, σ x ≠ 0 → ∀ i : ι,
    ∃ c : Matrix b b ℂ, (k (x i) : Matrix m m ℂ) * x₀ * c = x i
  /-- Where `σ` does not vanish, `γ` inverts the Gram matrix of each frame. -/
  inv_gram : ∀ x : ι → Matrix m b ℂ, σ x ≠ 0 → ∀ i : ι,
    γ ((x i)ᴴ * J * x i) = ((x i)ᴴ * J * x i)⁻¹
  /-- Where `σ` does not vanish, the Gram matrix of each frame is invertible. -/
  det_gram_ne_zero : ∀ x : ι → Matrix m b ℂ, σ x ≠ 0 → ∀ i : ι, ((x i)ᴴ * J * x i).det ≠ 0

/-- For `J` Hermitian and a frame `x₀` with invertible Gram matrix there are a smooth function `γ`,
elements `k y` of `U J` depending smoothly on the frame `y` and a bump function `σ`, equal to 1 at
the constant family `x₀`, such that for each member `y` of a family where `σ` is nonzero `γ` inverts
the invertible Gram matrix of `y` and `y` lies in the span of `k y * x₀` (`IsWittBump`). -/
lemma exists_contDiff_witt_and_bump {ι : Type*} [Fintype ι] {J : Matrix m m ℂ} (hJ : Jᴴ = J)
    {x₀ : Matrix m b ℂ} (hdet : (x₀ᴴ * J * x₀).det ≠ 0) :
    ∃ (γ : Matrix b b ℂ → Matrix b b ℂ) (k : Matrix m b ℂ → U J) (σ : (ι → Matrix m b ℂ) → ℝ),
      IsWittBump J x₀ γ k σ := by
  obtain ⟨γ, γ_smooth, γ_inv⟩ := exists_contDiff_eventuallyEq_inv hdet
  obtain ⟨k, k_smooth, span_near⟩ := exists_contDiff_witt hJ hdet
  have gram_near : ∀ᶠ y : Matrix m b ℂ in nhds x₀,
      γ (yᴴ * J * y) = (yᴴ * J * y)⁻¹ ∧ (yᴴ * J * y).det ≠ 0 :=
    Continuous.tendsto (f := fun y : Matrix m b ℂ ↦ yᴴ * J * y) (by fun_prop) x₀
      (γ_inv.and (ContinuousAt.eventually_ne (by fun_prop) hdet))
  obtain ⟨σ, σ_supp, σ_cpt, σ_smooth, σ_range, σ_one⟩ :=
    exists_contDiff_tsupport_subset
      (nhds_pi.le (eventually_pi fun _ : ι ↦ span_near.and gram_near))
  have near (x : ι → Matrix m b ℂ) (hx : σ x ≠ 0) (i : ι) :
      (∃ c : Matrix b b ℂ, (k (x i) : Matrix m m ℂ) * x₀ * c = x i) ∧
        γ ((x i)ᴴ * J * x i) = ((x i)ᴴ * J * x i)⁻¹ ∧ ((x i)ᴴ * J * x i).det ≠ 0 :=
    σ_supp (subset_closure hx) i
  simp only [forall_and] at near
  obtain ⟨span_supp, inv_supp, det_supp⟩ := near
  exact ⟨γ, k, σ, γ_smooth, γ_inv.eq_of_nhds, k_smooth, σ_smooth, σ_cpt,
    fun x ↦ (σ_range ⟨x, rfl⟩).1, σ_one, span_supp, inv_supp, det_supp⟩

omit [DecidableEq m] in
/-- The `J`-orthogonal projection `x * (xᴴ * J * x)⁻¹ * xᴴ * J * x₀` of `x₀` to the span of a frame
`x` does not change when `x` is multiplied on the right by an invertible matrix. -/
lemma mul_gram_inv_mul_of_isUnit_det (J : Matrix m m ℂ) (x x₀ : Matrix m b ℂ) {C : Matrix b b ℂ}
    (hC : IsUnit C.det) :
    x * C * (((x * C)ᴴ * J * (x * C))⁻¹ * ((x * C)ᴴ * J * x₀)) =
      x * ((xᴴ * J * x)⁻¹ * (xᴴ * J * x₀)) := by
  have hC' : IsUnit Cᴴ.det := by simpa using hC
  rw [gram_mul, Matrix.mul_inv_rev, Matrix.mul_inv_rev, conjTranspose_mul]
  simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hC,
    nonsing_inv_mul_cancel_left _ _ hC']

/-- Let `g`, `k` be unitary for the diagonal form with signs `t' ⊕ᵥ s` and `u` unitary for the form
with signs `t'`. If `k * x₀ * u = g⁻¹ * x₀`, where `x₀ = fromRows 1 0` is the frame of the first
summand, then `g * k * diag(u, 1)` fixes `x₀` and so is `diag(1, q)` with `q` unitary for `s`. -/
lemma exists_sum_one_eq_mul_mul_sum {t' : b → ℤˣ}
    {g k : U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {u : U (signMatrix t' : Matrix b b ℂ)}
    (h_frame : (k : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
        (u : Matrix b b ℂ) =
      (↑g⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) :
    ∃ q : U (signMatrix s : Matrix n n ℂ),
      U.sum (signMatrix_sum t' s) (1, q) = g * k * U.sum (signMatrix_sum t' s) (u, 1) := by
  refine (mem_range_sum_right (signMatrix_sum t' s) isUnit).2 ?_
  have h_fix : (g : Matrix (b ⊕ n) (b ⊕ n) ℂ) * ((k : Matrix (b ⊕ n) (b ⊕ n) ℂ) *
      fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * (u : Matrix b b ℂ)) = fromRows 1 0 := by
    simp [h_frame, ← Matrix.mul_assoc]
  simpa [U.sum, ← fromCols_fromRows_eq_fromBlocks, Matrix.mul_assoc] using h_fix

/-- The coordinates at the infinite places of an `a × b` matrix, read as one complex matrix for each
place. -/
noncomputable def placeMatrices (E a b : Type) [Field E] [CMType E] [Fintype a] [Fintype b] :
    (InfinitePlace E × a × b → ℂ) ≃L[ℝ] InfinitePlace E → Matrix a b ℂ :=
  (LinearEquiv.curry ℝ ℂ (InfinitePlace E) (a × b) ≪≫ₗ LinearEquiv.piCongrRight
    fun _ : InfinitePlace E ↦ LinearEquiv.curry ℝ ℂ a b).toContinuousLinearEquiv

/-- The real slice at an adelic matrix `x` is the slice at its coordinates at infinity. -/
lemma realSlice_eq_slice_placeMatrices_symm (D : X.Splitting W₁ b) [IsBaseAdapted D] {t : a → ℤˣ}
    (V : Space E a t) (x : Matrix a b (𝔸 E)) :
    realSlice D V x =
      (isAdapted_homSource D V).mixedModel.slice ((placeMatrices E a b).symm (atRealPlace x)) :=
  rfl

/-- For a function `γ` that inverts Gram matrices, the projection of the frame `fromRows 1 0` of the
first summand to the span of the frame `x`, orthogonal for the form with signs `t' ⊕ᵥ s`. -/
def frameProjection {t' : b → ℤˣ} (γ : Matrix b b ℂ → Matrix b b ℂ) (x : Matrix (b ⊕ n) b ℂ) :
    Matrix (b ⊕ n) b ℂ :=
  x * (γ (xᴴ * signMatrix (t' ⊕ᵥ s) * x) * (xᴴ * signMatrix (t' ⊕ᵥ s) * fromRows 1 0))

/-- The family `x` of frames moved by the inverses of the unitary elements `k (y v)`. -/
def unitaryMovedFrame {t' : b → ℤˣ}
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (y x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : InfinitePlace E → Matrix (b ⊕ n) b ℂ :=
  fun v : InfinitePlace E ↦ (↑(k (y v))⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x v

/-- For families `y`, `x` of frames, one for each infinite place `w`, unitary elements `k y` indexed
by frames, a constant `κ` and vectors `v`, `v₁` in the Fock spaces `PairFock` of the signs `(s, t')`
and `(s, s)`, the vector `(σ y * σ x' * κ * ∏ w, conj (det (x' w)₁) ^ (2 * M w)) • ω (1, k ∘ y) (v ⊠
v₁)`, where `x' w = (k (y w))⁻¹ * x w` (`unitaryMovedFrame`), `(x' w)₁` is its upper square block,
`ω` is the real Weil representation `realPairWeil` twisted by `det ^ (j - M w)` on the unitary group
of `t' ⊕ᵥ s`, and `⊠` is the external product `realBoxProd`. In the applications `t'` and `s` are
the signs of spaces `V'` and `W₁`, `j` is half the rank of `W₁`, `M` is the weight of a character,
and this vector is a prescribed slice for the pair `(X, V' ⊕ W₁)`. -/
noncomputable def exchangeSection {t' : b → ℤˣ}
    (σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ)
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (j : ℕ) (M : InfinitePlace E → ℕ) (κ : ℂ) (v : PairFock E s t') (v₁ : PairFock E s s)
    (y x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : PairFock E s (t' ⊕ᵥ s) :=
  ((σ y * σ (unitaryMovedFrame k y x)) •
      ((∏ w : InfinitePlace E, (unitaryMovedFrame k y x w).toRows₁ᴴ.det ^ (M w * 2)) * κ)) •
    realPairWeil (fun w : InfinitePlace E ↦ (j : ℤ) - M w) 0 (1, k ∘ y)
      (realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁)

/-- Let `σ ≥ 0` be a smooth compactly supported function on families of frames in `V' ⊕ W₁`, equal
to 1 at the frame `(1, 0)` of `V'`, let `N` be a family of exponents and `v` a Schwartz vector (all
moments finite) in the Fock space `PairFock E s t'` of `(W₁, V')`. There are `κ` and a Schwartz
vector `Λ` for `(X, V')` whose slice at an adelic matrix with infinite components `x w`
(`atRealPlace`) is `σ (x, 0) * ‖∏ w, det (x w) ^ N w‖ ^ 2 * κ` times `v`, and whose slice at 0 for
`D.symm`, the splitting with the two isotropic frames exchanged, is `v`. -/
lemma exists_isSchwartzVector_realSlice_bump (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : b → ℤˣ}
    (V' : Space E b t') (N : InfinitePlace E → ℕ)
    {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ_cpt : HasCompactSupport σ) (hσ₀ : ∀ x : InfinitePlace E → Matrix (b ⊕ n) b ℂ, 0 ≤ σ x)
    (hσ₁ : σ (fun _ : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) = 1)
    {v : PairFock E s t'} (hv : IsSchwartzVector v) :
    ∃ (κ : ℂ) (Λ : PairFock E r t'),
      IsSchwartzVector Λ ∧
      realSlice D.symm V' 0 Λ = v ∧
      ∀ x : Matrix b b (𝔸 E), realSlice D V' x Λ =
        ((σ (fun w : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) 0 * atRealPlace x w) *
          ‖∏ w : InfinitePlace E, (atRealPlace x w).det ^ N w‖ ^ 2) • κ) • v := by
  let C := placeMatrices E b b
  let τ (x : InfinitePlace E → Matrix b b ℂ) : ℝ :=
    σ (fun w ↦ fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * x w) * ‖∏ w, (x w).det ^ N w‖ ^ 2
  have τ_smooth : ContDiff ℝ ∞ (τ ∘ C) := by
    refine .mul (by fun_prop) (.norm_sq ℂ ?_)
    simp only [det_apply]
    fun_prop
  -- `x` is recovered from the frame `(x, 0)`, which lies in the support of `σ`.
  have τ_cpt : HasCompactSupport (τ ∘ C) := by
    refine (hσ_cpt.image_of_continuous (C.symm ∘ fun (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) w ↦
      (fromRows 1 0 : Matrix (b ⊕ n) b ℂ)ᴴ * x w)).closure_of_subset fun x hx ↦
      ⟨fun w ↦ fromRows 1 0 * C x w, subset_closure (left_ne_zero_of_mul hx), ?_⟩
    simp [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  obtain ⟨κ, Λ, hΛ, hΛ₀, hΛ_slice⟩ := exists_isSchwartzVector_realSlice_eq D V' (τ ∘ C) τ_smooth hv
    τ_cpt
    (fun _ ↦ mul_nonneg (hσ₀ _) (sq_nonneg _)) (C.symm fun _ ↦ 1) (by simp [τ, hσ₁])
  exact ⟨κ, Λ, hΛ, hΛ₀, fun x ↦ by simp [realSlice_eq_slice_placeMatrices_symm, hΛ_slice, τ, C]⟩

/-- Let `σ` be smooth with compact support, `z` and `k` smooth maps on frames, and `v`, `v₁`
Schwartz vectors (all moments finite) in the Fock spaces `PairFock` of `(W₁, V')` and `(W₁, W₁)`.
Then some Schwartz vector `Φ` in the Fock space of `(X, V' ⊕ W₁)` has slice
`exchangeSection σ k j M κ v v₁ y x` at every adelic matrix with infinite components `x`, for
`y = z ∘ x`. -/
lemma exists_isSchwartzVector_exchangeSection (D : X.Splitting W₁ b) [IsBaseAdapted D] {t' : b → ℤˣ}
    (V' : Space E b t') {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hσ_cpt : HasCompactSupport σ)
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    (hk : ContDiff ℝ ∞ fun y : Matrix (b ⊕ n) b ℂ ↦ (k y : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    {z : Matrix (b ⊕ n) b ℂ → Matrix (b ⊕ n) b ℂ} (hz : ContDiff ℝ ∞ z)
    (j : ℕ) (M : InfinitePlace E → ℕ) (κ : ℂ) {v : PairFock E s t'} {v₁ : PairFock E s s}
    (hv : IsSchwartzVector v) (hv₁ : IsSchwartzVector v₁) :
    ∃ Φ : fockSpace (realSigns E (homSigns r (t' ⊕ᵥ s))),
      IsSchwartzVector Φ ∧
      ∀ x : Matrix (b ⊕ n) b (𝔸 E), realSlice D (V'.sum W₁) x Φ =
        exchangeSection σ k j M κ v v₁ (z ∘ atRealPlace x) (atRealPlace x) := by
  let C := placeMatrices E (b ⊕ n) b
  let S (y : Matrix (b ⊕ n) b ℂ) : Matrix (b ⊕ n) (b ⊕ n) ℂ := k y
  replace hk : ContDiff ℝ ∞ S := hk
  let w (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) := unitaryMovedFrame k (z ∘ x) x
  -- The scalar of the section, times the determinant factor of `realPairWeil`.
  let τ (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : ℂ := (σ (z ∘ x) * σ (w x)) •
    ((∏ p, star (w x p).toRows₁.det ^ (M p * 2)) * κ *
      ((∏ p, (S (z (x p))).det ^ j) * ∏ p, star (S (z (x p))).det ^ M p))
  have section_eq (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) :
      exchangeSection σ k j M κ v v₁ (z ∘ x) x = τ x • realWeil (pairHomInf (1, k ∘ z ∘ x))
        (realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁) := by
    simp [exchangeSection, τ, w, S, realPairWeil, ← smul_assoc, -real_smul, zpow_sub₀, division_def,
      inv_eq_conj, GeneralLinearGroup.det_ne_zero, prod_mul_distrib]
  -- `τ` is `σ * σ` times a polynomial in the entries of `x` and `k (z x)` and their conjugates.
  have τ_smooth : ContDiff ℝ ∞ (τ ∘ C) := by
    have w_eq (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) : w x = fun p ↦
        signMatrix (t' ⊕ᵥ s) * (S (z (x p)))ᴴ * signMatrix (t' ⊕ᵥ s) * x p :=
      funext fun p ↦ congrArg (· * x p) (U.coe_inv IsHermitianInvolution.mul_self _)
    simp [τ, w_eq, comp_def, det_apply, -real_smul, Matrix.mul_assoc]
    fun_prop
  -- On the support, `x = k y * w x` with `y = z ∘ x` and `w x` in the support of `σ`.
  have τ_cpt : HasCompactSupport (τ ∘ C) := by
    refine ((hσ_cpt.prod hσ_cpt).image_of_continuous
      (C.symm ∘ fun (p, q) v ↦ S (p v) * q v)).closure_of_subset fun x hx ↦ ?_
    have hσ_ne : σ (z ∘ C x) ≠ 0 ∧ σ (w (C x)) ≠ 0 := mul_ne_zero_iff.1 (left_ne_zero_of_smul hx)
    exact ⟨(z ∘ C x, w (C x)), closure_prod_eq.le (subset_closure hσ_ne),
      by simp [S, w, unitaryMovedFrame]⟩
  -- The entries of the unitary matrix are entries of `k (z x)` or `0`.
  have u_smooth : ContDiff ℝ ∞ fun x ↦ (pairHomInf (1, k ∘ z ∘ C x) : USign
      (realSigns E (homSigns s (t' ⊕ᵥ s)))).val.val := by
    refine contDiff_pi' fun p ↦ contDiff_pi' fun q ↦ ?_
    suffices ContDiff ℝ ∞ fun x ↦
        if p.1 = q.1 then if p.2.2 = q.2.2 then S (z (C x p.1)) p.2.1 q.2.1 else 0 else 0 by
      simpa [pairHomInf, blockDiagonal_apply, pairHom, S, Matrix.one_apply]
    split_ifs <;> fun_prop
  obtain ⟨Φ, hΦ, hΦ_slice⟩ := exists_isSchwartzVector_slice_eq
    (isAdapted_homSource D (V'.sum W₁)).mixedModel
    τ_smooth τ_cpt u_smooth (isSchwartzVector_realBoxProd _ hv hv₁)
  refine ⟨Φ, hΦ, fun x ↦ ?_⟩
  rw [realSlice_eq_slice_placeMatrices_symm, hΦ_slice, section_eq, Function.comp_apply,
    C.apply_symm_apply]

omit [WeilData E] in
/-- For families `y`, `x` of frames, one for each infinite place `w`, and vectors `v₀`, `v₁` in the
Fock spaces `PairFock` of the signs `(s, t')` and `(s, s)`, the value `exchangeSection σ k j M κ v₀
v₁ y x` is `(σ y * σ x' * κ * ∏ w, conj (det (x' w)₁) ^ (2 * M w)) • ω (1, k ∘ y) (v₀ ⊠ v₁)`, where
`x' w = (k (y w))⁻¹ * x w` (`unitaryMovedFrame`), `(x' w)₁` is its upper square block, `ω` is the
real Weil representation `realPairWeil` twisted by `det ^ (j - M w)` on the unitary group of `t' ⊕ᵥ
s`, and `⊠` is the external product `realBoxProd`. Write `frameProjection γ x` for the projection of
the frame `(1, 0)` to the span of the frame `x`, with `γ` in the place of the inversion of the Gram
matrix. If `γ` inverts the Gram matrices of the frames on which `σ` is nonzero and of each `x w`,
then in the section with second argument `A w = x w * C w` (`C w` invertible) and first argument the
projections for `A`, these may be replaced by the projections for `x`. -/
lemma exchangeSection_frameProjection_mul {t' : b → ℤˣ}
    {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ} {γ : Matrix b b ℂ → Matrix b b ℂ}
    (k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hγ_supp : ∀ y : InfinitePlace E → Matrix (b ⊕ n) b ℂ, σ y ≠ 0 → ∀ w : InfinitePlace E,
      γ ((y w)ᴴ * signMatrix (t' ⊕ᵥ s) * y w) = ((y w)ᴴ * signMatrix (t' ⊕ᵥ s) * y w)⁻¹)
    (j : ℕ) (M : InfinitePlace E → ℕ) (κ : ℂ) (v₀ : PairFock E s t') (v₁ : PairFock E s s)
    (x : InfinitePlace E → Matrix (b ⊕ n) b ℂ) (C : InfinitePlace E → GL b ℂ)
    (hγx : ∀ w : InfinitePlace E,
      γ ((x w)ᴴ * signMatrix (t' ⊕ᵥ s) * x w) = ((x w)ᴴ * signMatrix (t' ⊕ᵥ s) * x w)⁻¹) :
    exchangeSection σ k j M κ v₀ v₁
        (frameProjection (t' := t') (s := s) γ ∘ fun w : InfinitePlace E ↦ x w * (C w).val)
        (fun w : InfinitePlace E ↦ x w * (C w).val) =
      exchangeSection σ k j M κ v₀ v₁ (frameProjection (t' := t') (s := s) γ ∘ x)
        (fun w : InfinitePlace E ↦ x w * (C w).val) := by
  set A : InfinitePlace E → Matrix (b ⊕ n) b ℂ := fun w ↦ x w * (C w).val
  rcases forall_or_exists_not fun y ↦ σ (unitaryMovedFrame k y A) = 0 with hσ_zero | ⟨y, hy⟩
  · simp [exchangeSection, hσ_zero]
  -- It is enough to see that `A w` and `x w` give the same projection; `congr` would unfold
  -- `exchangeSection` and the Weil representation, so the projections are rewritten directly.
  have hproj : ∀ w : InfinitePlace E, frameProjection (t' := t') (s := s) γ (A w) =
      frameProjection (t' := t') (s := s) γ (x w) := by
    intro w
    have hγA : γ ((A w)ᴴ * signMatrix (t' ⊕ᵥ s) * A w) = ((A w)ᴴ * signMatrix (t' ⊕ᵥ s) * A w)⁻¹ := by
      simpa only [unitaryMovedFrame, U.gram_invariant] using hγ_supp _ hy w
    unfold frameProjection
    rw [hγA, hγx w]
    exact mul_gram_inv_mul_of_isUnit_det _ (x w) _ (isUnits_det_units _)
  have hproj' : frameProjection (t' := t') (s := s) γ ∘ A =
      frameProjection (t' := t') (s := s) γ ∘ x := funext hproj
  rw [hproj']

omit [CMType E] [WeilData E] in
/-- If each frame `(h v)⁻¹ * fromRows 1 0` is `k v * fromRows 1 0 * c` with `c` carrying the form
with signs `t'` to its Gram matrix, then `c` is a unitary `u v`, and for some unitary `q v` one has
`diag(u v, (q v)⁻¹) * h v * k v = 1`. -/
lemma exists_unitary_pair_of_frame {t' : b → ℤˣ}
    (h k : InfinitePlace E → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ))
    (hframe : ∀ v : InfinitePlace E, ∃ c : Matrix b b ℂ,
      (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c =
        (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
      cᴴ * signMatrix t' * c = signMatrix t') :
    ∃ (u : InfinitePlace E → U (signMatrix t' : Matrix b b ℂ))
      (q : InfinitePlace E → U (signMatrix s : Matrix n n ℂ)),
      ∀ v : InfinitePlace E,
        (k v : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
            (u v : Matrix b b ℂ) =
          (↑(h v)⁻¹ : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) ∧
        U.sum (signMatrix_sum t' s) (u v, (q v)⁻¹) * h v * k v = 1 := by
  choose c hc c_gram using hframe
  choose u hu_eq using fun v ↦ exists_U_coe_eq (c_gram v)
  simp only [← hu_eq] at hc
  choose q hq using fun v ↦ exists_sum_one_eq_mul_mul_sum (hc v)
  refine ⟨u, q, fun v ↦ ⟨hc v, ?_⟩⟩
  have hhk : h v * k v = U.sum (signMatrix_sum t' s) ((1, q v) * (u v, 1)⁻¹) := by
    rw [map_mul, map_inv, hq, mul_inv_cancel_right]
  simp [mul_assoc, hhk, ← map_mul, Prod.mk_one_one]

omit [WeilData E] in
/-- Let `𝔠` be a tame character (`SplitTameChar`) of weight `μ ≥ 0` with automorphic character
`ν = 𝔠.character` of the norm-one ideles, so that `ν` has weight `μ w` at each infinite place `w`,
and let `z` be the idele with infinite part `ζ` and finite part 1. Then the product of the
`conj (ζ w) ^ (2 μ w)` is `‖∏ ζ w ^ (j + μ w)‖ ^ 2 / (ν(z / z̄) |z| ^ j)`. -/
lemma prod_conj_pow_eq_norm_div {μ : InfinitePlace E → ℕ}
    (𝔠 : SplitTameChar E fun w : InfinitePlace E ↦ (μ w : ℤ)) (j : ℕ) (ζ : (InfinitePlace E → ℂ)ˣ) :
    ∏ w : InfinitePlace E, star (ζ.val w) ^ (μ w * 2) =
      (‖∏ w : InfinitePlace E, ζ.val w ^ (j + μ w)‖ ^ 2 : ℝ) /
        ((𝔠.character.baseChange.val (ζ.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E))) : ℂ) *
          √(ideleAbs (ζ.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E)))) ^ (2 * j)) := by
  set z := ζ.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E))
  set P : ℂ := ∏ w, ζ.val w with hP
  set Q : ℂ := ∏ w, ζ.val w ^ μ w with hQ
  have hP₀ : (‖P‖ : ℂ) ≠ 0 := by simp [hP, prod_eq_zero_iff, (ζ.isUnit.apply _).ne_zero]
  have hQ₀ : Q ≠ 0 := by simp [hQ, prod_eq_zero_iff, (ζ.isUnit.apply _).ne_zero]
  have h_char : (𝔠.character.baseChange.val z : ℂ) = Q ^ 2 / ‖Q‖ ^ 2 := by
    simp [z, hQ, 𝔠.hasWeight.baseChange_apply_inf, _root_.zpow_mul, div_pow, ← prod_pow,
      pow_right_comm _ 2]
  have h_abs : √(ideleAbs z) = ‖P‖ := by
    simp [z, hP, ideleAbs_eq_prod_of_v_eq_one, prod_pow, prod_nonneg]
  have h_lhs : ∏ w, star (ζ.val w) ^ (μ w * 2) = star Q ^ 2 := by simp [hQ, pow_mul, prod_pow]
  have h_num : ∏ w, ζ.val w ^ (j + μ w) = P ^ j * Q := by
    simp [hP, hQ, pow_add, prod_mul_distrib, prod_pow]
  have h_conj : star Q = ‖Q‖ ^ 2 / Q := by rw [eq_div_iff hQ₀, star_def, conj_mul']
  push_cast [h_lhs, h_char, h_abs, h_num, h_conj, norm_mul, norm_pow]
  field

omit [WeilData E] in
/-- For families `y`, `x` of frames, one for each infinite place `w`, and vectors `v`, `v₁` in the
Fock spaces `PairFock` of the signs `(s, t')` and `(s, s)`, the value `exchangeSection σ k j M κ v
v₁ y x` is `(σ y * σ x' * κ * ∏ w, conj (det (x' w)₁) ^ (2 * M w)) • ω (1, k ∘ y) (v ⊠ v₁)`, where
`x' w = (k (y w))⁻¹ * x w` (`unitaryMovedFrame`), `(x' w)₁` is its upper square block, `ω` is the
real Weil representation `realPairWeil` twisted by `det ^ (j - M w)` on the unitary group of `t' ⊕ᵥ
s`, and `⊠` is the external product `realBoxProd` (its first argument is the proof that the signs
split accordingly). Suppose that `g * (k ∘ y) = 1` and `x' = (B, 0)` whenever `σ y ≠ 0`. Then `ω (1,
g)` carries this value to `σ y * σ (B, 0) * κ * ∏ w, conj (det (B w)) ^ (2 * M w)` times `v ⊠ v₁`.
-/
lemma realPairWeil_exchangeSection {t' : b → ℤˣ} {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    (j : ℕ) (M : InfinitePlace E → ℕ) (κ : ℂ) (v : PairFock E s t') (v₁ : PairFock E s s)
    {y x : InfinitePlace E → Matrix (b ⊕ n) b ℂ} {g : GInf E (t' ⊕ᵥ s)}
    {B : InfinitePlace E → Matrix b b ℂ} (hg : σ y ≠ 0 → g * (k ∘ y) = 1)
    (hx : σ y ≠ 0 → unitaryMovedFrame k y x = fun w : InfinitePlace E ↦ fromRows (B w) 0) :
    realPairWeil (fun w : InfinitePlace E ↦ (j : ℤ) - M w) 0 (1, g)
        (exchangeSection σ k j M κ v v₁ y x) =
      ((σ y * σ fun w : InfinitePlace E ↦ fromRows (B w) 0) •
          ((∏ w : InfinitePlace E, star (B w).det ^ (M w * 2)) * κ)) •
        realBoxProd (realSigns_comp_split (homSigns_sum_target signs_comp_refl)) v v₁ := by
  by_cases hσ : σ y = 0
  · simp [exchangeSection, hσ]
  rw [exchangeSection, map_smul, ← mul_apply_eq_comp, ← map_mul, hx hσ]
  simp [hg hσ, Prod.mk_one_one]

omit [WeilData E] in
/-- Let `h` be a point of `GInf E (t' ⊕ᵥ s)`, the unitary group for the signs `t' ⊕ᵥ s` at the
infinite places. Let `u`, `q` be points of `GInf E t'` and `GInf E s`. All three are completed by
`1` at the finite places to adelic points, and `G.sum` is the block sum of `u` and `q`. At each
infinite place `w`, the adelic matrix `(diag(u, q) * h)⁻¹ * fromRows B 0` has component
`h⁻¹ * fromRows 1 0 * u⁻¹ * B`. -/
lemma atRealPlace_inv_sum_mul_fromRows {t' : b → ℤˣ} (u : GInf E t') (q : GInf E s)
    (h : GInf E (t' ⊕ᵥ s)) (B : Matrix b b (𝔸 E)) (w : InfinitePlace E) :
    atRealPlace (G.adeleMatrix ((G.sum ((u, 1), q, 1)).1 * h, 1)⁻¹ * fromRows (m₂ := n) B 0) w =
      (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) *
        ((↑(u⁻¹ w) : Matrix b b ℂ) * atRealPlace B w) := by
  rw [← Matrix.mul_assoc]
  ext
  -- `↓`: expand the products into sums of entries before the factors are rewritten.
  simp [G.sum, ↓Matrix.mul_apply, Prod.fst_sum, U.sum, blockGL, Matrix.one_apply]

/-- The Gram matrix of the frame `fromRows 1 0` of the first summand, for the form with signs
`t' ⊕ᵥ s`, is the form with signs `t'`. -/
lemma gram_signMatrix_fromRows_one_zero (t' : b → ℤˣ) (s : n → ℤˣ) :
    (fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ))ᴴ * signMatrix (t' ⊕ᵥ s) *
      fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) = signMatrix t' := by
  simp [← signMatrix_sum, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows]

omit [WeilData E] in
/-- Let `γ`, `k`, `σ` be smooth Witt data near `x₀ = fromRows 1 0` for the form with signs `t' ⊕ᵥ s`
(`IsWittBump`): for each member `z` of a family of frames where the bump function `σ` is nonzero,
`γ` inverts the Gram matrix of `z` and `z` lies in the span of `k z * x₀`, with `k z` unitary. Let
`y w = frameProjection γ (x w)` be the projection of `x₀` to the span of the frame `x w`, with `γ`
in the place of the inverse Gram matrix. If `σ y ≠ 0`, then `x w = k (y w) * x₀ * c` for a matrix
`c` that carries the form with signs `t'` to the Gram matrix of `x w`. -/
lemma IsWittBump.exists_mul_fromRows_mul_eq_of_ne_zero
    {t' : b → ℤˣ} {γ : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : IsWittBump (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) γ k σ)
    {x : InfinitePlace E → Matrix (b ⊕ n) b ℂ}
    (hx : σ (frameProjection (t' := t') (s := s) γ ∘ x) ≠ 0) (w : InfinitePlace E) :
    ∃ c : Matrix b b ℂ,
      (k (frameProjection (t' := t') (s := s) γ (x w)) : Matrix (b ⊕ n) (b ⊕ n) ℂ) *
        fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ) * c = x w ∧
      cᴴ * signMatrix t' * c = (x w)ᴴ * signMatrix (t' ⊕ᵥ s) * x w := by
  obtain ⟨c, hc⟩ := hW.exists_mul_eq _ hx w
  rw [← gram_signMatrix_fromRows_one_zero t' s]
  exact exists_mul_mul_eq_and_gram_eq _ hc (hW.det_gram_ne_zero _ hx w)

omit [WeilData E] in
/-- Let `γ`, `k`, `σ` be smooth Witt data near `x₀ = fromRows 1 0` for the form with signs `t' ⊕ᵥ s`
(`IsWittBump`); in particular `γ` inverts the Gram matrix of `x₀` and the bump function `σ` is `1`
at the constant family `x₀`. For `h` near `1` in `GInf`, the product of the unitary groups of the
form over the infinite places, `σ` does not vanish at the family of projections `frameProjection γ`
of `x₀` to the spans of the frames `(h w)⁻¹ * x₀`, formed with `γ` in the place of the inverse Gram
matrix. -/
lemma IsWittBump.eventually_bump_frameProjection_ne_zero
    {t' : b → ℤˣ} {γ : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : IsWittBump (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) γ k σ) :
    ∀ᶠ h : GInf E (t' ⊕ᵥ s) in nhds 1,
      σ (frameProjection (t' := t') (s := s) γ ∘ fun w : InfinitePlace E ↦
        (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * (fromRows 1 0 : Matrix (b ⊕ n) b ℂ)) ≠ 0 := by
  have γ_smooth : ContDiff ℝ ∞ γ := hW.contDiff_inv
  have σ_smooth : ContDiff ℝ ∞ σ := hW.contDiff_bump
  let x₀ : Matrix (b ⊕ n) b ℂ := fromRows 1 0
  have proj_base : frameProjection (t' := t') (s := s) γ x₀ = x₀ := by
    change x₀ * (γ (x₀ᴴ * signMatrix (t' ⊕ᵥ s) * x₀) * (x₀ᴴ * signMatrix (t' ⊕ᵥ s) * x₀)) = x₀
    rw [hW.inv_gram_base, gram_signMatrix_fromRows_one_zero]
    simp [IsHermitianInvolution.det_ne_zero]
  refine (Continuous.tendsto (by fun_prop [frameProjection]) 1).eventually_ne ?_
  simp [comp_def, x₀, proj_base, hW.bump_base]

/-- Let `γ`, `k`, `σ` be smooth Witt data near `x₀ = fromRows 1 0` (`IsWittBump`): for frames `y`
where the bump function `σ` is nonzero, `y` lies in the span of `k y * x₀` with `k y` unitary, and
`γ` inverts the Gram matrix of `y`; `frameProjection γ x` is the projection of `x₀` to the span of
`x`, formed with `γ`. Let `D` be an adapted Witt decomposition of the Hermitian space `X` as `W₁`
plus `card b` hyperbolic planes, let `W₁` have rank `2 j` and split off a hyperbolic plane by `D₁`,
let `V'` have rank `card b`, and let `𝔠` be a tame character of weight `μ`, with automorphic
character `ν = 𝔠.character`. Let `v₁` be a Schwartz vector (all moments finite). Suppose that the
slice of `Φ` at `x` is `exchangeSection` at `x` and `y = frameProjection γ ∘ x`, namely
`(σ y * σ x' * κ * ∏ w, conj (det (x' w)₁) ^ (2 * μ w)) • ω (1, k ∘ y) (v ⊠ v₁)`, where
`x' w = (k (y w))⁻¹ * x w` (`unitaryMovedFrame`), `(x' w)₁` is its upper square block, `ω` is the
real Weil representation `realPairWeil` twisted by `det ^ (j - μ w)` on the unitary group of
`t' ⊕ᵥ s`, and `⊠` is the external product `realBoxProd`, and that the slice of `Λ` at `x` is
`σ (x, 0) * ‖∏ w, det (x w) ^ (j + μ w)‖ ^ 2 * κ` times `v`. Then `IsPeriodIdentity` holds: for each
`h` at infinity there is `p` in `U V' × U W₁` such that for all invertible `B` the theta functional
of the slice of `Φ` at `(p h)⁻¹ (B, 0)`, moved by `p h` and integrated over the adelic quotient of
`U W₁`, is `ρ h * I₀ / (ν(z / z̄) |z| ^ j)` times the theta functional of the slice of `Λ` at `B`.
Here `z` is the idele with infinite part `det B` and finite part 1, `ρ h` is `σ` at the projections
of `x₀` to the spans of `(h w)⁻¹ * x₀`, and the period `I₀` is the value at `1` of the theta
integral `thetaLarge` over `U W₁` with real part `v₁` and, at the ramified places of `𝔠`, the
function `stdColDatum`. -/
lemma IsWittBump.isPeriodIdentity {t' : b → ℤˣ} {γ : Matrix b b ℂ → Matrix b b ℂ}
    {k : Matrix (b ⊕ n) b ℂ → U (signMatrix (t' ⊕ᵥ s) : Matrix (b ⊕ n) (b ⊕ n) ℂ)}
    {σ : (InfinitePlace E → Matrix (b ⊕ n) b ℂ) → ℝ}
    (hW : IsWittBump (signMatrix (t' ⊕ᵥ s)) (fromRows 1 0) γ k σ)
    (D : X.Splitting W₁ b) [IsBaseAdapted D] {t : a → ℤˣ} {W : Space E a t}
    (D₁ : W₁.Splitting W Unit) [IsBaseAdapted D₁] (V' : Space E b t') {j : ℕ}
    (hj : Fintype.card n = 2 * j) {μ : InfinitePlace E → ℕ}
    (𝔠 : SplitTameChar E fun w : InfinitePlace E ↦ (μ w : ℤ)) {κ : ℂ} {v : PairFock E s t'}
    {v₁ : PairFock E s s} (hv₁ : IsSchwartzVector v₁) {Φ : PairFock E r (t' ⊕ᵥ s)}
    {Λ : PairFock E r t'}
    (hΦ : ∀ x : Matrix (b ⊕ n) b (𝔸 E), realSlice D (V'.sum W₁) x Φ = exchangeSection σ k j μ κ v v₁
      (frameProjection (t' := t') (s := s) γ ∘ atRealPlace x) (atRealPlace x))
    (hΛ : ∀ x : Matrix b b (𝔸 E), realSlice D V' x Λ =
      ((σ (fun w : InfinitePlace E ↦ fromRows (1 : Matrix b b ℂ) 0 * atRealPlace x w) *
        ‖∏ w : InfinitePlace E, (atRealPlace x w).det ^ (j + μ w)‖ ^ 2) • κ) • v) :
    IsPeriodIdentity X D V' 𝔠 Φ Λ
      (fun h : GInf E (t' ⊕ᵥ s) ↦ σ (frameProjection (t' := t') (s := s) γ ∘
        fun w : InfinitePlace E ↦ (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) *
          fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)))
      (thetaLarge W₁ W₁ 𝔠 v₁ (stdColDatum 𝔠.semilocalChar 1) 1) := by
  -- Fix `h` and let `y` be these projections. If `σ y ≠ 0`, then `h * k y` keeps the span of `x₀`,
  -- so it is block diagonal. Its blocks give a point at which the moved slice of `Φ` is a multiple
  -- of the product vector of `v` and `v₁`.
  intro h
  let x₀ : Matrix (b ⊕ n) b ℂ := fromRows 1 0
  let x₁ (w : InfinitePlace E) : Matrix (b ⊕ n) b ℂ := (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x₀
  have gram₁ (w : InfinitePlace E) : (x₁ w)ᴴ * signMatrix (t' ⊕ᵥ s) * x₁ w = signMatrix t' := by
    rw [U.gram_invariant, gram_signMatrix_fromRows_one_zero]
  have γ_inv (w : InfinitePlace E) : γ ((x₁ w)ᴴ * signMatrix (t' ⊕ᵥ s) * x₁ w) =
      ((x₁ w)ᴴ * signMatrix (t' ⊕ᵥ s) * x₁ w)⁻¹ := by
    rw [gram₁, ← gram_signMatrix_fromRows_one_zero t' s, hW.inv_gram_base]
  let y : InfinitePlace E → Matrix (b ⊕ n) b ℂ := frameProjection (t' := t') (s := s) γ ∘ x₁
  obtain ⟨u, q, huq⟩ : ∃ (u : GInf E t') (q : GInf E s), σ y ≠ 0 → ∀ w : InfinitePlace E,
      (k (y w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x₀ * (u w : Matrix b b ℂ) = x₁ w ∧
        U.sum (signMatrix_sum t' s) (u w, (q w)⁻¹) * h w * k (y w) = 1 := by
    by_cases hσ : σ y = 0
    · simp [hσ]
    have hframe (w : InfinitePlace E) : ∃ c : Matrix b b ℂ,
        (k (y w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * x₀ * c = x₁ w ∧
          cᴴ * signMatrix t' * c = signMatrix t' :=
      (hW.exists_mul_fromRows_mul_eq_of_ne_zero hσ w).imp fun c hc ↦
        hc.imp_right (·.trans (gram₁ w))
    obtain ⟨u, q, huq⟩ := exists_unitary_pair_of_frame h (k ∘ y) hframe
    exact ⟨u, q, fun _ ↦ huq⟩
  refine ⟨((u, 1), q⁻¹, 1), fun B β f x g y' ↦ ?_⟩
  -- The slice of `Φ` is read at `A = h⁻¹ x₀ u⁻¹ B`, which spans the same space as `x₁ = h⁻¹ x₀`.
  let C (w : InfinitePlace E) : GL b ℂ := (u⁻¹ w).val * B.map (evalInf w)
  have C_val (w : InfinitePlace E) :
      (C w).val = (↑(u⁻¹ w) : Matrix b b ℂ) * atRealPlace B.val w := rfl
  let p : GInf E (t' ⊕ᵥ s) := (G.sum ((u, 1), q⁻¹, 1)).1 * h
  have re_A : atRealPlace (G.adeleMatrix (p, 1)⁻¹ * fromRows (m₂ := n) B.val 0) =
      fun w ↦ x₁ w * (C w).val := funext (atRealPlace_inv_sum_mul_fromRows u q⁻¹ h B.val)
  -- The group elements cancel, the moved frame is `(B, 0)`, and the period splits off `v₁`.
  have cancel (hσ : σ y ≠ 0) : p * (k ∘ y) = 1 := funext fun w ↦ (huq hσ w).2
  have moved_frame (hσ : σ y ≠ 0) : unitaryMovedFrame k y (fun w ↦ x₁ w * (C w).val) =
      fun w ↦ fromRows (atRealPlace B.val w) 0 :=
    funext fun w ↦ by simp [unitaryMovedFrame, C_val, ← (huq hσ w).1, Matrix.mul_assoc, x₀]
  have weight_eq : (fun w ↦ (Fintype.card n : ℤ) / 2 - μ w) = fun w ↦ (j : ℤ) - μ w := by simp [hj]
  rw [hΦ, hΛ, re_A, exchangeSection_frameProjection_mul k hW.inv_gram j μ κ v v₁ x₁ C γ_inv,
    weight_eq, realPairWeil_exchangeSection j μ κ v v₁ cancel moved_frame]
  simp only [map_smul, smul_eq_mul, integral_const_mul, thetaOnRealData_boxProd_eq_mul]
  -- The factor of `v₁` integrates to a theta integral that does not depend on `g`.
  rw [← thetaLarge_eq_apply_one_of_even_rank D₁ 𝔠 (Dvd.intro j hj.symm) hv₁ g]
  simp only [thetaIntegral, ← infiniteDet_apply, y, x₁, x₀, prod_conj_pow_eq_norm_div 𝔠 j, hj,
    real_smul, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  push_cast
  ring

/-- Let `D` be an adapted Witt decomposition of the Hermitian space `X` (signs `r`) as `W₁` (signs
`s`) plus `card b` hyperbolic planes, where `W₁` has even rank and an adapted splitting `D₁` along
an isotropic line, and let `V'` be a space with basis indexed by `b` and signs `t'`. Let `v` and
`v₁` be Schwartz vectors for `(W₁, V')` and `(W₁, W₁)`. Then there are vectors `Φ` for
`(X, V' ⊕ W₁)` and `Λ` for `(X, V')` with two properties. The slice `realSlice` of `Λ` at `0`, its
value at `0` in the mixed Schrödinger–Fock model of the splitting `D.symm` with the isotropic frames
exchanged, is `v`. And `RowColExchangeIdentity` holds: `Φ`, `Λ` are Schwartz and there is a real `C`
such that for each tame character `𝔠` of weight `μ` some `c : ℂ` has `C * ‖c‖ ^ 2 = lValueProdInt 𝔠
(rk (V' ⊕ W₁) - rk X / 2) * equalRankThetaRatio W₁ 𝔠 v₁`, and for all integral `z` the theta
integral of `Φ` and the row datum of `z` is `c` times that of `Λ` and the column datum of `z`. With
`χ` the character of `𝔠` at its ramified places, these data are `x ↦ χ⁻¹ (det)` of the matrix with
the rows of `z` and `x` ordered by `e`, and `x ↦ χ⁻¹ (det (z * x))`. -/
theorem exists_rowColExchangeIdentity_sum (D : X.Splitting W₁ b) [IsBaseAdapted D] {t : a → ℤˣ}
    {t' : b → ℤˣ} {W : Space E a t} (D₁ : W₁.Splitting W Unit) [IsBaseAdapted D₁]
    (V' : Space E b t') (e : b ⊕ b ⊕ n ≃ m) (hn : 2 ∣ Fintype.card n) (μ : InfinitePlace E → ℤ)
    {v : PairFock E s t'} {v₁ : PairFock E s s} (hv : IsSchwartzVector v)
    (hv₁ : IsSchwartzVector v₁) :
    ∃ (Φ : fockSpace (realSigns E (homSigns r (t' ⊕ᵥ s)))) (Λ : PairFock E r t'),
      realSlice D.symm V' 0 Λ = v ∧
      RowColExchangeIdentity X (V'.sum W₁) V' μ e Φ Λ fun 𝔠 : SplitTameChar E μ ↦
        equalRankThetaRatio W₁ 𝔠 v₁ := by
  -- A smooth unitary `k y` moves the span of `x₀ = fromRows 1 0` onto that of a nearby frame `y`.
  -- The vectors have bump functions as slices, the one for `V' ⊕ W₁` twisted by `k`, and
  -- `rowColExchangeIdentity_of_periods` compares periods.
  obtain ⟨j, hj⟩ : ∃ j : ℕ, Fintype.card n = 2 * j := exists_eq_mul_right_of_dvd hn
  obtain ⟨γ, k, σ, hW⟩ := exists_contDiff_witt_and_bump (ι := InfinitePlace E)
    (J := signMatrix (t' ⊕ᵥ s)) (x₀ := fromRows (1 : Matrix b b ℂ) (0 : Matrix n b ℂ)) isHermitian
    (by simp [gram_signMatrix_fromRows_one_zero, IsHermitianInvolution.det_ne_zero])
  let z : Matrix (b ⊕ n) b ℂ → Matrix (b ⊕ n) b ℂ := frameProjection (t' := t') (s := s) γ
  have γ_smooth : ContDiff ℝ ∞ γ := hW.contDiff_inv
  have z_smooth : ContDiff ℝ ∞ z := by fun_prop [frameProjection]
  let M : InfinitePlace E → ℕ := Int.toNat ∘ μ
  obtain ⟨κ, Λ, hΛ, Λ_zero, Λ_slice⟩ :=
    exists_isSchwartzVector_realSlice_bump D V' (fun w ↦ j + M w)
      hW.contDiff_bump hW.hasCompactSupport_bump hW.bump_nonneg hW.bump_base hv
  obtain ⟨Φ, hΦ, Φ_slice⟩ := exists_isSchwartzVector_exchangeSection D V' hW.contDiff_bump
    hW.hasCompactSupport_bump hW.contDiff_unitary z_smooth j M κ hv hv₁
  -- Where the slice of `Φ` is nonzero, the frame is `k x₀ c`, and `c` represents its Gram matrix.
  have h_vanish : SlicesVanishOutside D (V'.sum W₁) t' Φ := fun x hx w ↦ by
    have hσ : σ (z ∘ atRealPlace x) ≠ 0 := fun h₀ ↦ hx (by simp [Φ_slice, exchangeSection, h₀])
    obtain ⟨c, -, hc⟩ := hW.exists_mul_fromRows_mul_eq_of_ne_zero hσ w
    exact ⟨c, hc.trans (gram_atRealPlace _ w)⟩
  let ρ (h : GInf E (t' ⊕ᵥ s)) : ℝ := σ (z ∘ fun w ↦
    (↑(h⁻¹ w) : Matrix (b ⊕ n) (b ⊕ n) ℂ) * (fromRows 1 0 : Matrix (b ⊕ n) b ℂ))
  have h_period (𝔠 : SplitTameChar E μ) :
      IsPeriodIdentity X D V' 𝔠 Φ Λ ρ (thetaLarge W₁ W₁ 𝔠 v₁ (stdColDatum 𝔠.semilocalChar 1)
        1) := by
    lift μ to InfinitePlace E → ℕ using fun w ↦ (𝔠.weight_pos w).le
    exact hW.isPeriodIdentity D D₁ V' hj 𝔠 hv₁ Φ_slice Λ_slice
  exact ⟨Φ, Λ, Λ_zero, rowColExchangeIdentity_of_periods X D D₁ V' _ hn (fun _ ↦ hW.bump_nonneg _)
    hW.eventually_bump_frameProjection_ne_zero hΦ hΛ h_period (.inl h_vanish)⟩

end New.Exchange

end GrhPort1

-- Lib.SiegelWeil.Tower.TestVector
section GrhPort2

/-!
# The test vector of the zeta integral

Let `H` be a hyperbolic plane over the CM field `E`. At each infinite place the Fock space
`New.PairFock` of `Hom(H, H)` has two positive coordinates, the diagonal ones. The test vector is
the Fock vector of the product of their `m w`-th powers. Its cone integrand for the pair `(H, H)`
over `(0, 0)` is the vacuum times the integrand of a zeta integral: the test function
`∏ conj (a w) ^ (2 m w) exp (-|a w|²)` times a character and a power of `|a|`.

* `New.Exchange.tateVector`: the test vector.
* `New.Exchange.realPairWeil_tateVector`: the maximal compact subgroup of the target group fixes it.
* `New.Exchange.coneIntegrand_tateVector`: its cone integrand, in either model, is an explicit
  positive function times the vacuum.

Notions from other files:
* `New.Fock.polyVector`: the Fock vector x ↦ P(ζ(x))·exp(−|x|²/2) of a polynomial P, where ζ(x)_i is
  x̄_i at positive and x_i at negative coordinates.
* `New.Fock.MixedModel`: a decomposition y = La + Iw + Kb of the large space, with a map `slice a`
  from the large Fock space to the small one.
* `Splitting.IsAdapted 1 b`: the adelic frame `D.frameAt 1 b = (l b*⁻¹, k b, ι)` of a splitting
  `D` has orthonormal columns at the infinite places and integral entries at the finite ones.
* `New.Exchange.coneIntegrand`: the integrand of the cone integral, `lineTermReal A X β a` applied
  to the translate of a vector by the compact part, times a character and a power of `|a|`.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.

Part of a known result: analytic continuation and functional equation of Hecke `L`-functions. See
`Lib.SiegelWeil.Tower.FunctionalEquation`. Up to a scaling of the variable the test function is that
of J. Tate, Fourier analysis in number fields and Hecke's zeta-functions (thesis, 1950), §2.5.
-/

noncomputable section

namespace New.Exchange

open Matrix MeasureTheory Complex WeilData Fock Space Splitting MvPolynomial Finset Fintype
  Heisenberg IsVacuum MixedModel Prod

open NumberField (InfinitePlace)

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {W : Space E n s} {W' : Space E n' s'} {D : W.Splitting W' r}

section Frame

variable {b : GL r (𝔸 E)}

omit [WeilData E] in
/-- Let `D` split `W` as `W'` plus hyperbolic planes indexed by `r`, and let it be adapted at `1`
to `b`: at each infinite place `w` the frame `D.frameAt 1 b` of `W` has orthonormal columns (and it
is integral at the finite places). This frame is square, so its rows are orthonormal as well. -/
lemma frameAt_real_mul_conjTranspose (h : D.IsAdapted 1 b) (w : InfinitePlace E) :
    atRealPlace (D.frameAt 1 b) w * (atRealPlace (D.frameAt 1 b) w)ᴴ = 1 := by
  obtain ⟨h_orthonormal, -⟩ : IsOrthoIntegral (D.frameAt 1 b) := h
  exact (mul_eq_one_comm_of_card_eq ((r ⊕ r) ⊕ n') n ℂ (by simp +arith [D.card_eq])).1
    (h_orthonormal w)

omit [WeilData E] in
/-- Let `D` split `W` as `W'` plus hyperbolic planes indexed by `r`, with an adapted frame
`F = D.frameAt 1 b`. At an infinite place `w`, with `S` the diagonal matrix of the signs `s` of
`W`, we have `S F = F T`, where `T` is the block diagonal matrix of the exchange of the two lines of
each plane and of the signs `s'` of `W'`. -/
lemma signMatrix_mul_frameAt_real (h : D.IsAdapted 1 b) (w : InfinitePlace E) :
    signMatrix s * atRealPlace (D.frameAt 1 b) w = atRealPlace (D.frameAt 1 b) w *
      fromBlocks (n := r ⊕ r) (fromBlocks 0 1 1 0) 0 0 (signMatrix s') := by
  have h_gram : (atRealPlace (D.frameAt 1 b) w)ᴴ * signMatrix s * atRealPlace (D.frameAt 1 b) w =
      fromBlocks (n := r ⊕ r) (fromBlocks 0 1 1 0) 0 0 (signMatrix s') := by
    rw [gram_atRealPlace, gram_frameAt]
    simp [stdForm, signMatrix, fromBlocks_map]
  simp [← h_gram, ← Matrix.mul_assoc, frameAt_real_mul_conjTranspose h]

omit [Fintype n] in
/-- The projection `posProj s` on the coordinates of sign `1` is `(1 + signMatrix s) / 2`, where
`signMatrix s` is the diagonal matrix of the signs. -/
lemma posProj_eq : posProj s = (2⁻¹ : ℂ) • (1 + signMatrix s) := by
  rw [signMatrix_eq_posProj_sub]
  module

/-- The vector `L a + I z + K c` with coordinates `a`, `z`, `c` in the directions `L`, `I`, `K` of
the real mixed model of a splitting `D` adapted at `1` to `b`. -/
def framePoint (h : D.IsAdapted 1 b) (a : InfinitePlace E × r → ℂ) (z : InfinitePlace E × n' → ℂ)
    (c : InfinitePlace E × r → ℂ) : InfinitePlace E × n → ℂ :=
  h.mixedModel.L *ᵥ a + h.mixedModel.I *ᵥ z + h.mixedModel.K *ᵥ c

/-- Let `D.frameAt 1 b` be an adapted frame. The point `framePoint h a z c`, which is
`L a + I z + K c`, is the image under the infinite components `realMatrix` of this frame of its
three blocks of coordinates, put side by side at each place in the order `a`, `c`, `z`. -/
lemma framePoint_eq_mulVec (h : D.IsAdapted 1 b) (a : InfinitePlace E × r → ℂ)
    (z : InfinitePlace E × n' → ℂ) (c : InfinitePlace E × r → ℂ) :
    framePoint h a z c = realMatrix (D.frameAt 1 b) *ᵥ
      fun ((w, i) : InfinitePlace E × ((r ⊕ r) ⊕ n')) ↦
        (vecToMatrix a w ⊕ᵥ vecToMatrix c w ⊕ᵥ vecToMatrix z w) i := by
  ext ⟨w, i⟩
  simp [vecToMatrix, framePoint, IsAdapted.mixedModel, mulVec, dotProduct, sum_prod_type,
    Splitting.frameAt, realMatrix, blockDiagonal, G.adeleMatrix_one, add_right_comm]

/-- At the infinite place `w`, the point `framePoint h a z c`, which is `L a + I z + K c`, is the
image under the component at `w` of the adapted frame `D.frameAt 1 b` of the three blocks of
coordinates at `w`. -/
lemma framePoint_apply (h : D.IsAdapted 1 b) (a : InfinitePlace E × r → ℂ)
    (z : InfinitePlace E × n' → ℂ) (c : InfinitePlace E × r → ℂ) (w : InfinitePlace E) (l : n) :
    framePoint h a z c (w, l) =
      (atRealPlace (D.frameAt 1 b) w *ᵥ (vecToMatrix a w ⊕ᵥ vecToMatrix c w ⊕ᵥ vecToMatrix z w))
        l := by
  rw [framePoint_eq_mulVec h]
  simp [realMatrix, mulVec, dotProduct, blockDiagonal, sum_prod_type]

/-- The projection `posProj` on the positive coordinates sends the point `L a + I z + K c`
(`framePoint h a z c`) to the point with `a` and `c` replaced by their midpoint and `z` by its
positive projection, because the matrix of signs exchanges `L` and `K`. -/
lemma posProj_mulVec_framePoint (h : D.IsAdapted 1 b) (a : InfinitePlace E × r → ℂ)
    (z : InfinitePlace E × n' → ℂ) (c : InfinitePlace E × r → ℂ) :
    posProj (realSigns E s) *ᵥ framePoint h a z c =
      framePoint h (midpoint ℂ a c) (posProj (realSigns E s') *ᵥ z) (midpoint ℂ a c) := by
  ext ⟨w, l⟩
  let T : Matrix ((r ⊕ r) ⊕ n') ((r ⊕ r) ⊕ n') ℂ :=
    fromBlocks (n := r ⊕ r) (fromBlocks 0 1 1 0) 0 0 (signMatrix s')
  let x : (r ⊕ r) ⊕ n' → ℂ := vecToMatrix a w ⊕ᵥ vecToMatrix c w ⊕ᵥ vecToMatrix z w
  -- At the place `w` the projection `(1 + signMatrix s) / 2` is `(1 + T) / 2` in the frame.
  have h_mul : posProj s * atRealPlace (D.frameAt 1 b) w =
      atRealPlace (D.frameAt 1 b) w * (2⁻¹ : ℂ) • (1 + T) := by
    simp [posProj_eq, T, Matrix.add_mul, Matrix.mul_add, signMatrix_mul_frameAt_real h]
  have h_half : ((2⁻¹ : ℂ) • (1 + T)) *ᵥ x =
      (vecToMatrix (midpoint ℂ a c) w ⊕ᵥ vecToMatrix (midpoint ℂ a c) w) ⊕ᵥ
        vecToMatrix (posProj (realSigns E s') *ᵥ z) w := by
    ext ((i | i) | i) <;> simp [T, x, vecToMatrix, midpoint_eq_smul_add, posProj_eq, signMatrix,
      smul_mulVec, add_mulVec, fromBlocks_mulVec, mulVec_diagonal, mul_add, add_comm]
  calc (posProj (realSigns E s) *ᵥ framePoint h a z c) (w, l)
      = ((posProj s * atRealPlace (D.frameAt 1 b) w) *ᵥ x) l := by
        rw [← mulVec_mulVec, posProj, posProj, mulVec_diagonal, mulVec_diagonal, framePoint_apply h]
    _ = framePoint h (midpoint ℂ a c) (posProj (realSigns E s') *ᵥ z) (midpoint ℂ a c) (w, l) := by
        rw [h_mul, ← mulVec_mulVec, h_half, framePoint_apply h]

/-- The matrix of signs exchanges `L` and `K`, so on a point `L a + I z + K a`
(`framePoint h a z a`) it acts through the middle coordinate `z` only. -/
lemma signMatrix_mulVec_framePoint (h : D.IsAdapted 1 b) (a : InfinitePlace E × r → ℂ)
    (z : InfinitePlace E × n' → ℂ) :
    signMatrix (realSigns E s) *ᵥ framePoint h a z a =
      framePoint h a (signMatrix (realSigns E s') *ᵥ z) a := by
  simp only [signMatrix_eq_posProj_sub, sub_mulVec, one_mulVec, posProj_mulVec_framePoint h,
    midpoint_self]
  simp only [framePoint, mulVec_sub]
  abel

/-- The difference of two points `L a + I z + K c` (`framePoint h a z c`) is the point of the
differences of their coordinates. -/
lemma framePoint_sub (h : D.IsAdapted 1 b) (a a' c c' : InfinitePlace E × r → ℂ)
    (z z' : InfinitePlace E × n' → ℂ) :
    framePoint h a z c - framePoint h a' z' c' = framePoint h (a - a') (z - z') (c - c') := by
  simp only [framePoint, mulVec_sub]
  abel

/-- The columns of `L`, `K` and `I` of an adapted splitting are orthonormal, so the inner product of
the points `L a + I u + K a` and `L c + I z + K c` (both `framePoint`) is `2 ⟨a, c⟩ + ⟨u, z⟩`. -/
lemma star_framePoint_dotProduct (h : D.IsAdapted 1 b) (a c : InfinitePlace E × r → ℂ)
    (u z : InfinitePlace E × n' → ℂ) :
    star (framePoint h a u a) ⬝ᵥ framePoint h c z c = 2 * star a ⬝ᵥ c + star u ⬝ᵥ z := by
  rw [framePoint_eq_mulVec h, framePoint_eq_mulVec h, star_mulVec_dotProduct, mulVec_mulVec,
    conjTranspose_realMatrix_mul_self _ h, one_mulVec]
  -- It remains to split the sum over the three blocks of coordinates.
  simp [vecToMatrix, sum_prod_type, sum_add_distrib, two_mul, dotProduct]

/-- A vector `y` in the positive coordinates (fixed by `posProj`) is a point `L c + I z + K c`
(`framePoint`) whose middle coordinate `z` is positive. -/
lemma exists_framePoint_eq_of_posProj_eq (h : D.IsAdapted 1 b) {y : InfinitePlace E × n → ℂ}
    (hy : posProj (realSigns E s) *ᵥ y = y) :
    ∃ (c : InfinitePlace E × r → ℂ) (z : InfinitePlace E × n' → ℂ),
      framePoint h c (posProj (realSigns E s') *ᵥ z) c = y := by
  obtain ⟨A, Z, C, h_span⟩ := h.mixedModel.exists_decomp
  -- In the coordinates of `y` in the frame, projecting takes the midpoint of those on `L` and `K`.
  have h_decomp : framePoint h (A *ᵥ y) (Z *ᵥ y) (C *ᵥ y) = y := h_span y
  exact ⟨midpoint ℂ (A *ᵥ y) (C *ᵥ y), Z *ᵥ y, by rw [← posProj_mulVec_framePoint h, h_decomp, hy]⟩

/-- Let `y` be a vector in the positive coordinates, and translate the vacuum (the Gaussian) by it
with the Heisenberg operator `realHeisenbergOp y`. The value at `u` of the slice at `a` of this
translate, in the mixed model of the adapted splitting, is the value of the translate at the point
`framePoint h (-a) u (-a)`, that is `-L a + I u - K a`. -/
lemma slice_realHeisenbergOp_vacElem_apply (h : D.IsAdapted 1 b) (a : InfinitePlace E × r → ℂ)
    (u : InfinitePlace E × n' → ℂ) {y : InfinitePlace E × n → ℂ}
    (hy : posProj (realSigns E s) *ᵥ y = y) :
    h.mixedModel.slice a (realHeisenbergOp y vacElem) u =
      (realHeisenbergOp y vacElem : fockSpace (realSigns E s)) (framePoint h (-a) u (-a)) := by
  obtain ⟨c, z₀, rfl⟩ := exists_framePoint_eq_of_posProj_eq h hy
  set z : InfinitePlace E × n' → ℂ := posProj (realSigns E s') *ᵥ z₀
  have h_slice : h.mixedModel.slice a (realHeisenbergOp (framePoint h c z c) vacElem) u =
      (realHeisenberg 1).β (a + (a + c)) c * cexp (-(star (a + c) ⬝ᵥ (a + c))) *
        ((realHeisenberg (realSigns E s')).β z u * realVac (u - z)) := by
    rw [framePoint, slice_realHeisenbergOp, two_nsmul, add_assoc a a c]
    simp [slice_vac, IsVacuum.smul_apply, heisenbergOp_apply, vacElem_apply, mul_assoc]
  -- Both sides are exponentials. It remains to compare the exponents.
  rw [h_slice, heisenbergOp_apply, vacElem_apply, framePoint_sub]
  simp only [realHeisenberg, realVac, signMatrix_mulVec_framePoint h, star_framePoint_dotProduct h,
    signMatrix_one, one_mulVec, ← exp_add]
  congr 1
  simp only [star_add, star_sub, star_neg, add_dotProduct, dotProduct_add, sub_dotProduct,
    dotProduct_sub, neg_dotProduct, dotProduct_neg]
  ring

/-- Let `e` split the coordinates `ι`, with signs `ε`, into `ι₁` and `ι₂`. The external product
`realBoxProd` of the translate of the vacuum by `y` with the vacuum is the translate of the vacuum
by the vector `(y, 0)`. -/
lemma realBoxProd_realHeisenbergOp_vacVector {ι ι₁ ι₂ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] {ε : ι → ℤˣ} {ε₁ : ι₁ → ℤˣ}
    {ε₂ : ι₂ → ℤˣ} {e : ι₁ ⊕ ι₂ ≃ ι} (he : ε ∘ e = ε₁ ⊕ᵥ ε₂) (y : ι₁ → ℂ) :
    realBoxProd he (realHeisenbergOp y vacVector) vacVector =
      realHeisenbergOp ((realCoordSum he).equiv (y, 0)) vacVector := by
  show (realCoordSum he).tmul (heisenbergOp y vacElem) vacElem =
    heisenbergOp ((realCoordSum he).equiv (y, 0)) vacElem
  simp [← OrthogonalSum.tmul_vacElem (realCoordSum he), OrthogonalSum.heisenbergOp_tmul]

/-- Let `P` be a polynomial in the positive coordinates and `polyVector` its Fock vector
`P(ζ) exp(-|·|² / 2)`. In the mixed model of an adapted splitting, the value at `u` of the slice at
`a` of this vector is its value at the point `framePoint h (-a) u (-a)`, that is
`-L a + I u - K a`. -/
lemma slice_polyVector_apply (h : D.IsAdapted 1 b) (a : InfinitePlace E × r → ℂ)
    (u : InfinitePlace E × n' → ℂ)
    (P : MvPolynomial {i : InfinitePlace E × n // realSigns E s i = 1} ℂ) :
    h.mixedModel.slice a (polyVector (realSigns E s) (rename Subtype.val P)) u =
      polyVector (realSigns E s) (rename Subtype.val P) (framePoint h (-a) u (-a)) := by
  -- Both sides are bounded functionals on the Fock space of the positive coordinates, tensored
  -- with the vacuum. So it is enough to treat the translates of the vacuum by positive vectors.
  have h_signs : realSigns E s ∘ Equiv.sumCompl (fun i ↦ realSigns E s i = 1) =
      (realSigns E s ∘ Subtype.val) ⊕ᵥ (realSigns E s ∘ Subtype.val) :=
    Sum.comp_elim (realSigns E s) Subtype.val Subtype.val
  let Φ : fockSpace (fun i : {i // realSigns E s i = 1} ↦ realSigns E s i) →L[ℂ] ℂ :=
    (valueAt u ∘L h.mixedModel.slice a - valueAt (framePoint h (-a) u (-a))) ∘L
      (realBoxProd h_signs).flip Fock.vacVector
  have h_functional : Φ = 0 := by
    refine hom_ext fun y ↦ ?_
    have h_positive : posProj (realSigns E s) *ᵥ (realCoordSum h_signs).equiv (y, 0) =
        (realCoordSum h_signs).equiv (y, 0) := by
      ext i
      by_cases hi : realSigns E s i = 1 <;> simp [realCoordSum, posProj, mulVec_diagonal, hi]
    simp [Φ, valueAt_apply, realBoxProd_realHeisenbergOp_vacVector,
      slice_realHeisenbergOp_vacElem_apply h a u h_positive]
  have h_box : realBoxProd h_signs
      (polyVector (fun i : {i // realSigns E s i = 1} ↦ realSigns E s i) P) vacVector =
      polyVector (realSigns E s) (rename Subtype.val P) := by
    simp [← polyVector_one, realBoxProd_polyVector, Function.comp_def]
  simpa [Φ, h_box, sub_eq_zero, valueAt_apply] using DFunLike.congr_fun h_functional
    (polyVector (fun i : {i // realSigns E s i = 1} ↦ realSigns E s i) P)

end Frame

/-- The test vector on `Hom(W, W)`, for a space `W` with signs `s` (the signs on `Hom(W, W)` are
`homSigns s s`, and the diagonal coordinates are positive for them): the Fock vector of the product,
over the infinite places `w`, of the `m w`-th powers of the diagonal variables at `w`. -/
def tateVector (s : n → ℤˣ) (m : InfinitePlace E → ℕ) : PairFock E s s :=
  polyVector (realSigns E (homSigns s s)) (∏ w : InfinitePlace E, ∏ i : n, X (w, i, i) ^ m w)

omit [WeilData E] in
/-- All weighted norms of the test vector are finite (`IsSchwartzVector`). -/
lemma isSchwartzVector_tateVector (s : n → ℤˣ) (m : InfinitePlace E → ℕ) :
    IsSchwartzVector (tateVector s m) :=
  fun N ↦ fockMoment_polyVector_ne_top N _

omit [WeilData E] in
/-- Let the signs `s` take each of the values `1` and `-1` once. Let the components of `g`, a point
of the archimedean unitary group `GInf E s`, preserve the lines of each sign (`blockDiagAlg s` is
the algebra of matrices commuting with the signs). Then `(1, g)`, acting in the real Weil
representation `realPairWeil` of the pair with weight `0` on the source and
`targetWeight n m = 1 - m` on the target, fixes the test vector, which is the Fock vector of
`∏ w, ∏ i, X (w, i, i) ^ m w`. -/
lemma realPairWeil_tateVector (hs : Function.Bijective s) (m : InfinitePlace E → ℕ) {g : GInf E s}
    (hg : ∀ w : InfinitePlace E, (g w : Matrix n n ℂ) ∈ blockDiagAlg s) :
    realPairWeil (targetWeight n fun w : InfinitePlace E ↦ m w) 0 (1, g) (tateVector s m) =
      tateVector s m := by
  -- Each `g w` is diagonal. It multiplies the polynomial by `det (g w) ^ m w`, and the character of
  -- the vacuum is the inverse of this number.
  classical
  have h_diag (w : InfinitePlace E) : (g w : Matrix n n ℂ).IsDiag :=
    fun i j hij ↦ mem_blockDiagAlg.1 (hg w) i j (hs.injective.ne hij)
  have h_det (w : InfinitePlace E) :
      ∏ i : n, (g w : Matrix n n ℂ) i i = (g w : Matrix n n ℂ).det := by
    simpa using congrArg det (h_diag w).diagonal_diag
  have h_column (w : InfinitePlace E) (i : n) :
      ∑ j, (g w : Matrix n n ℂ) j i • (X (w, j, i) : MvPolynomial (InfinitePlace E × n × n) ℂ) =
        (g w : Matrix n n ℂ) i i • X (w, i, i) :=
    Fintype.sum_eq_single i fun j hj ↦ by rw [h_diag w hj, zero_smul]
  have h_exponent (w : InfinitePlace E) (σ : ℤˣ) :
      targetWeight n (fun w ↦ m w) w - Nat.card {i : n // s i = -σ} = -m w := by
    rw [Nat.card_eq_one_iff_exists.2 (by simpa [ExistsUnique] using hs.existsUnique (-σ)),
      targetWeight, card_of_bijective hs, card_units_int]
    simp
  have h_character (w : InfinitePlace E) :
      ∏ σ ∈ ({1, -1} : Finset ℤˣ), principalMinor (g w) (fun i ↦ s i = σ) ^ (-m w : ℤ) =
        ((g w : Matrix n n ℂ).det ^ m w)⁻¹ := by
    rw [det_eq_prod_principalMinor (hg w), UnitsInt.univ, prod_zpow, _root_.zpow_neg, zpow_natCast]
  rw [tateVector, realPairWeil_polyVector _ _ (fun w ↦ by simp) hg, ← map_smul]
  simp only [Pi.one_apply, OneMemClass.coe_one, Units.val_one, principalMinor_one, _root_.one_zpow,
    mul_one, h_exponent, h_character]
  -- The substitution scales the diagonal variable `X (w, i, i)` by the entry `g w i i`, so it
  -- multiplies the polynomial by `∏ w, det (g w) ^ m w`.
  have h_scaled : ∏ w : InfinitePlace E, ∏ i : n,
      ((g w : Matrix n n ℂ) i i • (X (w, i, i) : MvPolynomial (InfinitePlace E × n × n) ℂ)) ^ m w =
        (∏ w, (g w : Matrix n n ℂ).det ^ m w) • ∏ w, ∏ i : n, X (w, i, i) ^ m w := by
    simp [smul_pow, prod_smul, prod_pow, h_det]
  simp [Matrix.one_apply, h_column, h_scaled, prod_ne_zero_iff, (g _ : GL n ℂ).det_ne_zero]

variable [IsEmpty n] (A : W'.Splitting W Unit) [IsBaseAdapted A]

/-- Let `A` be a base-adapted splitting (`IsBaseAdapted A`, which makes each
`lineTermSplitting A A β` adapted at `1`) of `W'` along a line over a space `W` of rank zero, and
take the frame of `lineTermSplitting A A β`, the splitting of `Hom(W', W')` over `Hom(W, W)` for the
model `β` (one of the two sides of Poisson's formula on the line). Let `x` be `a` on the line (the
right summand of the index set `LineIndex`) and `0` elsewhere. The diagonal entries at the infinite
place `w` of the point `framePoint h (-x) u (-x)`, for the adapted frame `h` of this splitting, are
`-a w`. -/
lemma framePoint_lineTermSplitting_diag (β : Bool) (a : InfinitePlace E → ℂ)
    (u : InfinitePlace E × n × n → ℂ) (w : InfinitePlace E) (i : n') :
    let x : InfinitePlace E × LineIndex n n → ℂ :=
      fun p : InfinitePlace E × LineIndex n n ↦ a p.1 * p.2.isRight.toNat
    framePoint (isAdapted_lineTermSplitting A A β) (-x) u (-x) (w, i, i) = -a w := by
  -- In either model the two columns for the line are the projections of `W'` on `k` and on `l`.
  -- Their sum is the identity, because `W = 0`.
  intro x
  have h_real : (A.kAdelic i ()).1 w * (A.kCoord () i).1 w +
      (A.lAdelic i ()).1 w * (A.lCoord () i).1 w = 1 := by
    simpa [Matrix.mul_apply, univ_eq_empty] using
      congrArg (fun M ↦ evalInf w (M i i)) A.sum_frame_mul_coord_eq_one
  -- A diagonal entry of the point sees only the two columns of the line, and in either model these
  -- are the products of frame and coordinate on `k` and on `l`.
  have h_value : framePoint (isAdapted_lineTermSplitting A A β) (-x) u (-x) (w, i, i) =
      -((A.kAdelic i ()).1 w * (A.kCoord () i).1 w * a w) +
        -((A.lAdelic i ()).1 w * (A.lCoord () i).1 w * a w) := by
    rw [framePoint_eq_mulVec, frameAt_lineTermSplitting]
    cases β <;> simp [x, realMatrix, mulVec, dotProduct, blockDiagonal, sum_prod_type, vecToMatrix,
      univ_eq_empty, add_comm]
  linear_combination h_value - a w * h_real

/-- Let `W` have rank zero (`n` is empty), let `W'` have rank two (`hn`), and let `A` be a
base-adapted splitting of `W'` over `W` along one line (`IsBaseAdapted A`, so that
`lineTermSplitting A A β` is adapted at `1`). For either of the two models `β` of Poisson's formula
on the line, the real line term `lineTermReal A A β a` is the slice, in the real mixed model of
`Hom(W', W')` over `Hom(W, W)`, at the point with coordinates `a` on the line and `0` elsewhere. It
sends the test vector `tateVector s' m` to `exp (-∑ |a w|²) ∏ conj (a w) ^ (2 m w)` times the
vacuum, where `tateVector s' m` is the Fock vector of the product over the infinite places `w` of
the `m w`-th powers of the diagonal variables at `w`. -/
lemma lineTermReal_tateVector (hn : Fintype.card n' = 2) (m : InfinitePlace E → ℕ) (β : Bool)
    (a : InfinitePlace E → ℂ) :
    lineTermReal A A β a (tateVector s' m) =
      (Real.exp (-∑ w : InfinitePlace E, ‖a w‖ ^ 2) *
        ∏ w : InfinitePlace E, star (a w) ^ (2 * m w) : ℂ) • vacVector := by
  -- The map is the slice at `x` in an adapted frame. So on polynomials in the positive coordinates,
  -- among them the diagonal ones, it evaluates at the point `y`.
  ext u
  let x : InfinitePlace E × LineIndex n n → ℂ :=
    fun p : InfinitePlace E × LineIndex n n ↦ a p.1 * p.2.isRight.toNat
  let y : InfinitePlace E × n' × n' → ℂ :=
    framePoint (isAdapted_lineTermSplitting A A β) (-x) u (-x)
  have h_eval (P : MvPolynomial
      {i : InfinitePlace E × n' × n' // realSigns E (homSigns s' s') i = 1} ℂ) :
      lineTermReal A A β a (polyVector _ (rename Subtype.val P)) u =
        (polyVector _ (rename Subtype.val P) : PairFock E s' s') y := by
    rw [lineTermReal]
    exact slice_polyVector_apply (isAdapted_lineTermSplitting A A β) x u P
  -- The polynomial `1` gives the vacuum, so this compares the Gaussians at `y` and at `u`.
  have h_vac : realVac y = Real.exp (-∑ w : InfinitePlace E, ‖a w‖ ^ 2) * realVac u := by
    -- The slice of the vacuum at `x` is `exp (-|x|²)` times the vacuum, and `|x|² = ∑ |a w|²`.
    simpa [lineTermReal, star_dotProduct_self_eq_sum, slice_vac, x, sum_prod_type, mul_pow,
      vacElem_apply,
      IsVacuum.smul_apply] using (h_eval 1).symm
  have h_pos (w : InfinitePlace E) (i : n') : realSigns E (homSigns s' s') (w, i, i) = 1 := by
    simp [pairSign]
  have h_coord (w : InfinitePlace E) (i : n') :
      holomorphicCoord (realSigns E (homSigns s' s')) y (w, i, i) = -star (a w) := by
    simp [holomorphicCoord_eq, h_pos, y, x, framePoint_lineTermSplitting_diag]
  calc lineTermReal A A β a (tateVector s' m) u
      = tateVector s' m y := by
        simpa only [tateVector, map_prod, map_pow, rename_X]
          using h_eval (∏ w, ∏ i, X ⟨(w, i, i), h_pos w i⟩ ^ m w)
    _ = ((Real.exp (-∑ w, ‖a w‖ ^ 2) * ∏ w, star (a w) ^ (2 * m w) : ℂ) •
          (vacVector : PairFock E s s)) u := by
      simp only [tateVector, polyVector_apply, map_prod, map_pow, eval_X, h_coord, prod_const,
        card_univ, hn, pow_right_comm _ _ 2, neg_sq, pow_mul, h_vac, IsVacuum.smul_apply,
        vacElem_apply]
      ring

/-- Let `A` be a base-adapted splitting (`IsBaseAdapted A`, so each `lineTermSplitting A A β` is
adapted at `1`) of `W'` along a line over a space of rank zero, and let the signs `s'` of `W'` take
each of the values `1` and `-1` once. The cone integrand `coneIntegrand` at `p = (κ, a)` is the
phase `∏ (a w / |a w|) ^ (2 m w)` times `|a| ^ z` times the line term at `a` of the translate by
`κ`; here `κ` is in the maximal compact group and `|a|` is the module of the idele with components
`a w` at infinity and `1` at the finite places. For the test vector `tateVector s' m`, the Fock
vector of `∏ X (w, i, i) ^ m w`, in either of the two models `β` of Poisson's formula on the line
and for every real exponent `z`, it is the vacuum times the number
`exp (-∑ |a w|²) |a| ^ z ∏ |a w| ^ (2 m w)`. -/
theorem coneIntegrand_tateVector (hs : Function.Bijective s') (m : InfinitePlace E → ℕ) (β : Bool)
    (z : ℝ) (p : maxCompact E s' × (InfinitePlace E → ℂ)ˣ) :
    coneIntegrand A A (fun w : InfinitePlace E ↦ m w) β z (tateVector s' m) p =
      (Real.exp (-∑ w : InfinitePlace E, ‖p.2.val w‖ ^ 2) * ideleAbs (realIdele p.2) ^ z *
        ∏ w : InfinitePlace E, normSq (p.2.val w) ^ m w) • vacVector := by
  -- The compact part `κ` fixes the test vector, and the phase in `coneIntegrand` turns
  -- `conj (a w) ^ (2 * m w)` into `normSq (a w) ^ m w`.
  obtain ⟨κ, a⟩ := p
  have h_phase (w : InfinitePlace E) :
      (a.val w / ‖a.val w‖) ^ (2 * m w : ℤ) * star (a.val w) ^ (2 * m w) =
        (normSq (a.val w) ^ m w : ℝ) := by
    have h_sq : (a.val w / ‖a.val w‖) ^ 2 * star (a.val w) ^ 2 = normSq (a.val w) := by
      rw [← mul_pow, div_mul_eq_mul_div, star_def, mul_conj', normSq_eq_norm_sq, ofReal_pow]
      field_simp [piUnits_val_apply_ne_zero]
    rw [ofReal_pow, ← h_sq, mul_pow, ← pow_mul, ← pow_mul]
    norm_cast
  rw [coneIntegrand, realPairWeil_tateVector hs m fun w ↦ mem_maxCompactU.1 (κ.prop.1 w trivial),
    lineTermReal_tateVector A ((card_of_bijective hs).trans card_units_int), smul_smul,
    ← Complex.coe_smul]
  congr 1
  -- It remains to absorb the phase at each place.
  simp only [ofReal_mul, ofReal_prod, ← h_phase, prod_mul_distrib]
  ring

end New.Exchange

end

end GrhPort2

-- Lib.SiegelWeil.Tower.FunctionalEquation
section GrhPort3

/-!
# The functional equation of the `L`-function of a tamely ramified character

Tate's argument for the base change of a character of `[U(1)]` of positive weight `μ` that is tamely
ramified at split places. The zeta integral `𝒵` of `exists_zetaIntegral`, whose values `𝒵(x)` and
`𝒵(1 - x)` are for `x ≥ 1` the same expression in `x` up to a constant factor, is evaluated at the
test function `∏ conj (a w) ^ (2 μ w) exp (-|a w|²)` (see `Lib.SiegelWeil.Tower.TestVector`). It
continues `L` to real `x > -min μ` and compares the absolute values at `z` and `1 - z` for
`1 ≤ z < min μ + 1`. As `L` has no zero at real `x ≥ 1`, the extension has no zero at the integers
`j > -min μ` (`exists_analytic_extension_ne_zero`). The file also computes the theta kernels of
pairs in which one space is `0`.

Notions from other files:
* `Space E n s`: a hermitian space over the field `E` with basis indexed by `n` and signs `s`;
  `stdSpace E Empty` is the space `0`, `W.θ` the theta functional and `W.vacElem` the vacuum.
* `pairTheta W V α β f`: the theta kernel of `(W, V)` twisted by the characters `α` and `β`;
  `localDatum W V v Φ 𝔠.readsAt` is the datum with archimedean part `v`, the function `Φ` at the
  ramified places of `𝔠` and the vacuum elsewhere; `thetaLarge W V 𝔠 v Φ` integrates the kernel at
  this datum over `[U(V)]`.
* `SplitTameChar E μ`: a character `ν` of `[U(1)]` of positive weight `μ`, tamely ramified exactly
  at a non-empty set `S` of split places; `ν.L S` is its `L`-function without `S ∪ S̄`.

## Relation to the literature

Known result: analytic continuation and functional equation of Hecke `L`-functions. Only real
arguments `x > -min μ` and absolute values are treated. Source: J. Tate, Fourier analysis in number
fields and Hecke's zeta-functions (thesis, 1950), §2.5 and Main Theorem 4.4.1.
-/

noncomputable section

namespace New.Exchange

open MeasureTheory Measure Real Finset Fintype Fock Space Set

open NumberField (InfinitePlace)

/-- For `c > 0`, the function `exp (-y²) y ^ (2 c) (1 + log² y)` is bounded above on `y > 0`. -/
lemma exists_exp_neg_sq_mul_rpow_mul_one_add_log_sq_le {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, ∀ y > (0 : ℝ), rexp (-y ^ 2) * (y ^ 2) ^ c * (1 + log y ^ 2) ≤ B := by
  obtain ⟨C, M, hC, h_poly⟩ : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧
      ∀ y : ℝ, 0 < y → (y ^ 2) ^ c * (1 + log y ^ 2) ≤ C * (1 + y) ^ M :=
    exists_sq_rpow_mul_one_add_log_sq_le hc
  refine ⟨C * rexp (M + M ^ 2), fun y hy ↦ ?_⟩
  have h_exp : (1 + y) ^ M ≤ rexp (M * y) := by
    grw [exp_nat_mul, add_comm, add_one_le_exp]
  have h_exponent : -y ^ 2 + M * y ≤ M + M ^ 2 := by
    nlinarith [sq_nonneg (y - M), sq_nonneg y, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  calc rexp (-y ^ 2) * (y ^ 2) ^ c * (1 + log y ^ 2)
      ≤ rexp (-y ^ 2) * (C * rexp (M * y)) := by grw [mul_assoc, h_poly y hy, h_exp]
    _ = C * rexp (-y ^ 2 + M * y) := by rw [exp_add, mul_left_comm]
    _ ≤ C * rexp (M + M ^ 2) := by gcongr

/-- For exponents `c x > 0`, the function `a ↦ ∏ x, exp (-|a x|²) |a x| ^ (2 c x)` is integrable for
the Haar measure of the group `(ι → ℂ)ˣ`: the integrals that define the `Γ`-factors converge. -/
lemma integrable_prod_exp_neg_sq_mul_rpow {ι : Type} [Fintype ι] {c : ι → ℝ}
    (hc : ∀ x : ι, 0 < c x) :
    Integrable (fun a : (ι → ℂ)ˣ ↦ ∏ x : ι, rexp (-‖a.val x‖ ^ 2) * (‖a.val x‖ ^ 2) ^ c x)
      haar := by
  -- Each factor is at most a constant times `(1 + log² |a x|)⁻¹`.
  choose B hB using fun x : ι ↦ exists_exp_neg_sq_mul_rpow_mul_one_add_log_sq_le (hc x)
  have h_sq (x : ι) : Continuous fun a : (ι → ℂ)ˣ ↦ ‖a.val x‖ ^ 2 :=
    ((continuous_apply x).comp Units.continuous_val).norm.pow 2
  have h_cont : Continuous fun a : (ι → ℂ)ˣ ↦
      ∏ x : ι, rexp (-‖a.val x‖ ^ 2) * (‖a.val x‖ ^ 2) ^ c x :=
    continuous_finsetProd _ fun x _ ↦
      (h_sq x).neg.rexp.mul ((h_sq x).rpow_const fun _ ↦ .inr (hc x).le)
  have h_le (a : (ι → ℂ)ˣ) :
      ‖∏ x : ι, rexp (-‖a.val x‖ ^ 2) * (‖a.val x‖ ^ 2) ^ c x‖ ≤
        (∏ x : ι, B x) * ∏ x : ι, (1 + log ‖a.val x‖ ^ 2)⁻¹ := by
    rw [norm_of_nonneg (by positivity), ← prod_mul_distrib]
    refine prod_le_prod₀ (fun x _ ↦ by positivity) fun x _ ↦ ?_
    rw [le_mul_inv_iff₀ (by positivity)]
    exact hB x ‖a.val x‖ (norm_pos_iff.2 (piUnits_val_apply_ne_zero a x))
  exact (integrable_prod_inv_one_add_log_sq.const_mul (∏ x : ι, B x)).mono'
    h_cont.aestronglyMeasurable (.of_forall h_le)

section Archimedean

variable {E : Type} [Field E] [CMType E]

variable (E) in
/-- The test function times the archimedean component of a character of weight `m`: the integrand
of the archimedean zeta integral without the factor `|a| ^ x`, where `|a| = ∏ w, |a w|²`. -/
def gammaWeight (m : InfinitePlace E → ℕ) (a : (InfinitePlace E → ℂ)ˣ) : ℝ :=
  rexp (-∑ w : InfinitePlace E, ‖a.val w‖ ^ 2) *
    ∏ w : InfinitePlace E, Complex.normSq (a.val w) ^ m w

variable (E) in
/-- The archimedean zeta integral `∫ gammaWeight E m a * |a| ^ x` of the test function at real `x`,
where `ideleAbs (realIdele a) = |a| = ∏ w, |a w|²`. Classically (not proved here), for `x > -min m`,
it is a constant times `∏ Γ(x + m w)`; only its positivity and analyticity are proved and used. -/
def gammaIntegral (m : InfinitePlace E → ℕ) (x : ℝ) : ℝ :=
  ∫ a : (InfinitePlace E → ℂ)ˣ, gammaWeight E m a * ideleAbs (realIdele a) ^ x ∂haar

variable {m : InfinitePlace E → ℕ} {k : ℕ}

/-- The integrand `gammaWeight E m a * |a| ^ x` of the archimedean zeta integral is integrable for
`x > -k`, where `k ≤ m w` for every infinite place `w` and `|a| = ∏ w, |a w|²`. -/
lemma integrable_gammaWeight_mul_rpow (hk : ∀ w : InfinitePlace E, k ≤ m w) {x : ℝ}
    (hx : -(k : ℝ) < x) :
    Integrable (fun a : (InfinitePlace E → ℂ)ˣ ↦ gammaWeight E m a * ideleAbs (realIdele a) ^ x)
      haar := by
  have h_pos (w : InfinitePlace E) : 0 < m w + x := by
    linarith [(Nat.cast_le (α := ℝ)).2 (hk w)]
  refine (integrable_prod_exp_neg_sq_mul_rpow h_pos).congr (.of_forall fun a ↦ ?_)
  have h_sq (w : InfinitePlace E) : 0 < ‖a.val w‖ ^ 2 := by
    simp [piUnits_val_apply_ne_zero a w]
  have h_abs : ideleAbs (realIdele a) = ∏ w : InfinitePlace E, ‖a.val w‖ ^ 2 := by
    simp [ideleAbs, finAdele_one_apply]
  change ∏ w : InfinitePlace E, rexp (-‖a.val w‖ ^ 2) * (‖a.val w‖ ^ 2) ^ (m w + x) =
    gammaWeight E m a * ideleAbs (realIdele a) ^ x
  simp only [gammaWeight, h_abs, ← finsetProd_rpow _ _ (fun w _ ↦ (h_sq w).le),
    rpow_add (h_sq _), rpow_natCast, prod_mul_distrib, ← exp_sum, sum_neg_distrib,
    Complex.normSq_eq_norm_sq, mul_assoc]

lemma gammaWeight_pos (a : (InfinitePlace E → ℂ)ˣ) : 0 < gammaWeight E m a :=
  mul_pos (exp_pos _) <| prod_pos fun w _ ↦
    pow_pos (Complex.normSq_pos.2 (piUnits_val_apply_ne_zero a w)) (m w)

/-- The archimedean zeta integral `gammaIntegral E m x` is positive for `x > -k`, where `k ≤ m w`
for every infinite place `w`. -/
lemma gammaIntegral_pos (hk : ∀ w : InfinitePlace E, k ≤ m w) {x : ℝ} (hx : -(k : ℝ) < x) :
    0 < gammaIntegral E m x := by
  have h_pos (a : (InfinitePlace E → ℂ)ˣ) : 0 < gammaWeight E m a * ideleAbs (realIdele a) ^ x :=
    mul_pos (gammaWeight_pos a) (rpow_pos_of_pos ideleAbs_pos x)
  rw [gammaIntegral, integral_pos_iff_support_of_nonneg (fun a ↦ (h_pos a).le)
    (integrable_gammaWeight_mul_rpow hk hx), Function.support_eq_univ fun a ↦ (h_pos a).ne']
  simp [pos_iff_ne_zero, NeZero.ne]

/-- The archimedean zeta integral `gammaIntegral E m x` is analytic in the real variable `x > -k`,
where `k ≤ m w` for every infinite place `w`. -/
lemma analyticOnNhd_gammaIntegral (hk : ∀ w : InfinitePlace E, k ≤ m w) :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ (gammaIntegral E m x : ℂ)) (Ioi (-(k : ℝ))) := by
  intro x hx
  obtain ⟨x₀, hx₀, h_lt⟩ := exists_between (mem_Ioi.1 hx)
  have h_int {y : ℝ} (hy : -(k : ℝ) < y) : Integrable (fun a : (InfinitePlace E → ℂ)ˣ ↦
      (gammaWeight E m a : ℂ) * (ideleAbs (realIdele a) ^ y : ℝ)) haar :=
    ((integrable_gammaWeight_mul_rpow hk hy).ofReal (𝕜 := ℂ)).congr
      (.of_forall fun a ↦ Complex.ofReal_mul _ _)
  -- The integral is a Mellin transform, hence analytic between `x₀` and `x + 1`.
  have h_strip : AnalyticOnNhd ℝ (fun y : ℝ ↦ ∫ a : (InfinitePlace E → ℂ)ˣ,
      (gammaWeight E m a : ℂ) * (ideleAbs (realIdele a) ^ y : ℝ) ∂haar) (Ioo x₀ (x + 1)) := by
    obtain ⟨-, -, h_analytic⟩ := analyticOnNhd_integral_mul_rpow (fun _ ↦ ideleAbs_pos)
      continuous_ideleAbs_realIdele.measurable (h_int hx₀).hasFiniteIntegral
      (h_int (y := x + 1) (by linarith))
    exact h_analytic
  simp only [gammaIntegral, ← integral_complex_ofReal, Complex.ofReal_mul]
  exact h_strip x ⟨h_lt, lt_add_one x⟩

end Archimedean

variable {E : Type} [Field E] [CMType E]
/-- For the tame part `χ` of a split tame character `𝔠`, the standard datum
`stdColDatum 𝔠.semilocalChar 1`, which sends an integral matrix `y` with unit determinant to
`χ⁻¹ (det y)` and all other matrices to zero, has the value `1` at the identity matrix. -/
lemma stdColDatum_one_one {n : Type} [Fintype n] [DecidableEq n] {μ : InfinitePlace E → ℤ}
    (𝔠 : SplitTameChar E μ) :
    stdColDatum 𝔠.semilocalChar 1 (1 : Matrix n n (LocProd 𝔠.ramifiedPlaces)) = 1 := by
  simp [stdColDatum, IsIntMatrix.one, invOnUnits, IsIntegralUnit]

variable [WeilData E]

/-- For a space `W` of rank zero, the operator `W.schrodingerOp 𝔠.ramifiedPlaces Φ` (a combination
of Heisenberg operators at the ramified places `𝔠.ramifiedPlaces` that represents the function `Φ`
of finite adelic vectors) sends the vacuum `W.vacElem` to `Φ 0` times the vacuum. -/
lemma schrodingerOp_vacElem_of_isEmpty {n : Type} [Fintype n] [DecidableEq n] [IsEmpty n]
    {s : n → ℤˣ} (W : Space E n s) {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
    (Φ : (n → 𝔸f E) → ℂ) :
    W.schrodingerOp 𝔠.ramifiedPlaces Φ W.vacElem = Φ 0 • W.vacElem := by
  -- In rank zero `Φ` is a constant, so it is a multiple of the indicator function `boxIndicator`.
  have hΦ : Φ = Φ 0 • boxIndicator n 𝔠.ramifiedPlaces := by
    funext x
    simp [Subsingleton.eq_zero x, boxIndicator_apply]
  conv_lhs => rw [hΦ, map_smul, _root_.smul_apply,
    schrodingerOp_boxIndicator 𝔠.readsAt.disjoint_star, projOn_vacElem]

/-- The theta integral `thetaLarge W V 𝔠 v Φ g` is homogeneous in the archimedean part `v` of the
datum. -/
lemma thetaLarge_smul {n r : Type} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {s : n → ℤˣ} {t : r → ℤˣ} (W : Space E n s) (V : Space E r t) {μ : InfinitePlace E → ℤ}
    (𝔠 : SplitTameChar E μ) (c : ℂ) (v : PairFock E s t)
    (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ) (g : G E s) :
    thetaLarge W V 𝔠 (c • v) Φ g = c * thetaLarge W V 𝔠 v Φ g := by
  simp only [thetaIntegral, pairTheta, localDatum, map_smul, _root_.smul_apply, smul_eq_mul,
    integral_const_mul]

/-- Let `A` be an adapted splitting (orthonormal at the infinite places, integral at the finite
ones) of `W'` into a hyperbolic plane and a space `W` of rank zero, and let the signs `s'` of `W'`
take each of the values `1` and `-1` once. On either side `β` of Poisson's formula, the integral
over the maximal compact subgroup and the archimedean ideles of the cone integrand with exponent
`x`, at the test vector `tateVector s' m` (the product of the `m w`-th powers of the diagonal Fock
variables), is the vacuum `vacVector` of the archimedean Fock space times `gammaIntegral E m x`
times the volume of the compact subgroup. -/
lemma integral_coneIntegrand_tateVector {n n' : Type} [Fintype n] [DecidableEq n] [IsEmpty n]
    [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ} {W : Space E n s}
    {W' : Space E n' s'} (A : W'.Splitting W Unit) [IsBaseAdapted A] (hs : Function.Bijective s')
    (m : InfinitePlace E → ℕ) (β : Bool) (x : ℝ) :
    ∫ p : maxCompact E s' × (InfinitePlace E → ℂ)ˣ,
        coneIntegrand A A (fun w : InfinitePlace E ↦ m w) β x (tateVector s' m) p ∂haar.prod haar =
      ((gammaIntegral E m x * (haar : Measure (maxCompact E s')).real univ : ℝ) : ℂ) •
        vacVector := by
  let f (a : (InfinitePlace E → ℂ)ˣ) : ℝ := gammaWeight E m a * ideleAbs (realIdele a) ^ x
  -- The integrand does not depend on the compact variable, whose integral gives the volume.
  have h_integrand (p : maxCompact E s' × (InfinitePlace E → ℂ)ˣ) :
      coneIntegrand A A (fun w : InfinitePlace E ↦ m w) β x (tateVector s' m) p =
        f p.2 • vacVector := by
    rw [coneIntegrand_tateVector A hs, mul_right_comm]
    rfl
  simp only [h_integrand, integral_smul_const, integral_fun_snd f, smul_eq_mul, f,
    gammaIntegral, mul_comm, Complex.coe_smul]

section RankZero

variable {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- For a hermitian space `W` of rank zero (`n` empty) over a CM field `E` with Weil data, the theta
functional `W.θ` takes the value `1` on the vacuum `W.vacElem` (the Gaussian times twisted lattice
indicator, as an element of 𝒮(W)). -/
lemma theta_vacElem_of_isEmpty (W : Space E n s) [IsEmpty n] : W.θ W.vacElem = 1 := by
  rw [theta_apply, vacElem_apply_eq_prod_lineTheta (fun _ ↦ Subsingleton.elim _ _), univ_eq_empty,
    Finset.prod_empty]

/-- Take the datum with the Fock vector `x` as archimedean part and the function `Φ` at the ramified
places of `𝔠`. The theta kernel of the pair `(W, 0)`, twisted by characters `α`, `β` of `[U(1)]`,
at this datum and at adelic unitary elements `(g, h)` is `β (det g)⁻¹ * Φ 0` times the theta
functional of the space `Hom(W, 0)` at the image of the vacuum under the integrated operator of
`x`. -/
lemma pairTheta_target_zero (W : Space E n s) (α β : AutChar E) {μ : InfinitePlace E → ℤ}
    (𝔠 : SplitTameChar E μ) (x : PairFock E s (1 : Empty → ℤˣ))
    (Φ : Matrix Empty n (LocProd 𝔠.ramifiedPlaces) → ℂ) (g : G E s) (h : G E (1 : Empty → ℤˣ)) :
    pairTheta W (stdSpace E Empty) α β (localDatum W (stdSpace E Empty) x Φ 𝔠.readsAt) (g, h) =
      (β.val g.det : ℂ)⁻¹ * Φ 0 * (W.hom (stdSpace E Empty)).θ
        ((W.hom (stdSpace E Empty)).integrated x (W.hom (stdSpace E Empty)).vacElem) := by
  -- The space `H` of homomorphisms is `0`: the group acts trivially and `Φ` is read at `0`.
  set H : Space E (Empty × n) (homSigns s 1) := W.hom (stdSpace E Empty)
  have h_datum : localDatum W (stdSpace E Empty) x Φ 𝔠.readsAt =
      H.integrated x (Φ 0 • H.vacElem) := by
    rw [localDatum, schrodingerOp_vacElem_of_isEmpty, congrArg Φ (Subsingleton.eq_zero _)]
  rw [pairTheta, pairWeil_apply, Subsingleton.eq_one (G.onHom (g, h)), h_datum,
    Subsingleton.eq_one h]
  simp [H, mul_assoc]

/-- The theta kernel of the pair `(0, W)` twisted by `α` and `β`, at the datum with the vacuum as
archimedean part and the function `Ψ` at the ramified places of `𝔠`, is `α (det g) * Ψ 0`. -/
lemma pairTheta_source_zero (W : Space E n s) (α β : AutChar E) {μ : InfinitePlace E → ℤ}
    (𝔠 : SplitTameChar E μ) (Ψ : Matrix n Empty (LocProd 𝔠.ramifiedPlaces) → ℂ)
    (h : G E (1 : Empty → ℤˣ)) (g : G E s) :
    pairTheta (stdSpace E Empty) W α β
        (localDatum (stdSpace E Empty) W vacVector Ψ 𝔠.readsAt) (h, g) =
      α.val g.det * Ψ 0 := by
  -- The space `H` of homomorphisms is `0`: the group acts trivially and `Ψ` is read at `0`.
  let H : Space E (n × Empty) (homSigns 1 s) := (stdSpace E Empty).hom W
  have h_datum : localDatum (stdSpace E Empty) W vacVector Ψ 𝔠.readsAt = Ψ 0 • H.vacElem := by
    rw [localDatum, schrodingerOp_vacElem_of_isEmpty, congrArg Ψ (Subsingleton.eq_zero _)]
    simp only [H, map_smul, projReal_eq_self_of_mem_finitePart, vacElem_mem_finitePart]
  rw [pairTheta, pairWeil_apply, Subsingleton.eq_one (G.onHom (h, g)), h_datum,
    Subsingleton.eq_one h, map_one, one_apply_eq_self, map_smul, map_smul,
    theta_vacElem_of_isEmpty H]
  simp

/-- For the pair `(W, 0)`, the theta integral at `1` of the datum with the vacuum as archimedean
part and the function `Φ` at the ramified places of `𝔠` is the volume of `[U(0)]`, the domain of
integration, times `Φ 0`. -/
lemma thetaLarge_stdSpace_empty_vacVector_one (W : Space E n s) {μ : InfinitePlace E → ℤ}
    (𝔠 : SplitTameChar E μ) (Φ : Matrix Empty n (LocProd 𝔠.ramifiedPlaces) → ℂ) :
    thetaLarge W (stdSpace E Empty) 𝔠 vacVector Φ 1 =
      (stdSpace E Empty).quotMeasure.real univ * Φ 0 := by
  have h_kernel (h : G E (1 : Empty → ℤˣ)) :
      pairTheta W (stdSpace E Empty) (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n)
        (localDatum W (stdSpace E Empty) vacVector Φ 𝔠.readsAt) (1, h) = Φ 0 := by
    simp only [pairTheta_target_zero, map_one, Circle.coe_one, inv_one, one_mul,
      projReal_eq_self_of_mem_finitePart, vacElem_mem_finitePart, theta_vacElem_of_isEmpty, mul_one]
  simp only [thetaLarge, thetaIntegral, h_kernel, integral_const, Complex.real_smul]

end RankZero

/-- For each weight `m` there are positive reals `a`, `a'` with the following property for every
split tame character `𝔠 = (ν, S)` of weight `m` (weight positive everywhere, tame part nontrivial
exactly on a nonempty finite set `S` of places disjoint from its conjugate). There exist `κ ≠ 0`,
`ε` with `‖ε‖ = a`, `ε'` with `‖ε'‖ = a'`, and a function `𝒵` analytic on all of ℝ (in the proof,
the zeta integral of the test function) such that for `x ≥ 1` both `𝒵(x)/ε` and `𝒵(1 - x)/ε'` equal
`|α₀| ^ x ∏_{w ∈ S} q_w ^ (x - 1/2) L^S(x, ν) · gammaIntegral E m x · κ`. Here `α₀ = scaleIdele E`
is the idele of the Weil data that fixes the measures, `q_w` is the order of the residue field at
`w`, and `gammaIntegral E m x` is the archimedean zeta integral; classically, though not proved or
used here, it is a constant times `∏_w Γ(x + m w)`. -/
lemma exists_analyticOnNhd_eq_L_mul_gammaIntegral (m : InfinitePlace E → ℕ) :
    ∃ a a' : ℝ, 0 < a ∧ 0 < a' ∧
      ∀ 𝔠 : SplitTameChar E fun w : InfinitePlace E ↦ m w,
      ∃ (κ ε ε' : ℂ) (𝒵 : ℝ → ℂ), κ ≠ 0 ∧ ‖ε‖ = a ∧ ‖ε'‖ = a' ∧
        AnalyticOnNhd ℝ 𝒵 univ ∧
        ∀ x ≥ (1 : ℝ),
          𝒵 x = ε *
            (ideleAbs (WeilData.scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces,
              (w.val.q : ℝ) ^ (x - 1 / 2) : ℝ) *
              𝔠.character.L 𝔠.ramifiedPlaces x * (gammaIntegral E m x * κ) ∧
          𝒵 (1 - x) = ε' *
            (ideleAbs (WeilData.scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces,
              (w.val.q : ℝ) ^ (x - 1 / 2) : ℝ) *
              𝔠.character.L 𝔠.ramifiedPlaces x * (gammaIntegral E m x * κ) := by
  -- Remove a plane from both spaces of the pair `(H, H)`, where `H` is the hyperbolic plane; what
  -- remains is the space `Z = 0`, and the cone integral of the test vector is the vacuum
  -- `vacVector` of the archimedean Fock space times `gammaIntegral E m x` times a volume.
  let Z : Space E Empty 1 := stdSpace E Empty
  let A : (hyperbolicSum Unit Z).Splitting Z Unit := removePlanes Unit Z
  let s : (Unit ⊕ Unit) ⊕ Empty → ℤˣ := Sum.elim (hyperbolicSigns Unit) 1
  have h_signs : Function.Bijective s := by decide
  obtain ⟨a, ha, h_zeta⟩ := exists_zetaIntegral A A (Equiv.emptySum Empty _)
    (Equiv.emptySum Empty Empty) (by simp) fun w : InfinitePlace E ↦ m w
  -- The side `true` of Poisson's formula gives `𝒵(x)`, the side `false` gives `𝒵(1 - x)`.
  refine ⟨a true, a false, ha true, ha false, fun 𝔠 ↦ ?_⟩
  obtain ⟨ε, hε, h_continuation⟩ := h_zeta 𝔠
  -- Take the test vector, the empty matrix, the idele `1` and the identity of the group.
  obtain ⟨𝒵, h_analytic, -, h_value⟩ :=
    h_continuation (tateVector s m) (isSchwartzVector_tateVector s m) 0 nofun 1 1 (.inl rfl)

  let Φ : Matrix Empty Empty (LocProd 𝔠.ramifiedPlaces) → ℂ := stdColDatum 𝔠.semilocalChar 1
  -- There is only one empty matrix.
  have h_datum : stdRowDatum (Equiv.emptySum Empty Empty) 𝔠.semilocalChar 0 = Φ :=
    funext fun _ ↦ congrArg Φ (Subsingleton.elim _ _)
  have h_zero : Φ 0 = 1 := (congrArg Φ (Subsingleton.elim 0 1)).trans (stdColDatum_one_one 𝔠)
  have h_theta : thetaLarge Z Z 𝔠 vacVector Φ 1 ≠ 0 := by
    rw [thetaLarge_stdSpace_empty_vacVector_one, h_zero, mul_one]
    have : SecondCountableTopology (G E (1 : Empty → ℤˣ)) := inferInstance
    exact Complex.ofReal_ne_zero.2 measureReal_univ_ne_zero
  have : R1Space (maxCompact E s) := inferInstance
  let κ : ℂ := (haar : Measure (maxCompact E s)).real univ * thetaLarge Z Z 𝔠 vacVector Φ 1
  have h_cone (β : Bool) (x : ℝ) :
      thetaLarge Z Z 𝔠 (∫ p : maxCompact E s × (InfinitePlace E → ℂ)ˣ,
        coneIntegrand A A (fun w ↦ m w) β x (tateVector s m) p ∂haar.prod haar) Φ 1 =
        gammaIntegral E m x * κ := by
    rw [integral_coneIntegrand_tateVector A h_signs, thetaLarge_smul, Complex.ofReal_mul, mul_assoc]
  have h_side (β : Bool) {x : ℝ} (hx : 1 ≤ x) : 𝒵 (cond β x (1 - x)) = ε β *
      (ideleAbs (WeilData.scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ^ (x - 1 / 2) :
        ℝ) *
        𝔠.character.L 𝔠.ramifiedPlaces x * (gammaIntegral E m x * κ) := by
    rw [h_value β x hx, h_datum, h_cone]
  exact ⟨κ, ε true, ε false, 𝒵,
    mul_ne_zero (Complex.ofReal_ne_zero.2 measureReal_univ_ne_zero) h_theta, hε true, hε false,
    h_analytic, fun x hx ↦ ⟨h_side true hx, h_side false hx⟩⟩

/-- The factor `|α₀| ^ x ∏ q_w ^ (x - 1/2)` of the zeta integral is analytic in `x`. Here `α₀` is
`WeilData.scaleIdele E` and `q_w` is the order of the residue field at the ramified place `w` of
`𝔠`. -/
lemma analyticAt_ideleAbs_rpow_mul_prod_rpow {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
    (x : ℝ) :
    AnalyticAt ℝ (fun y : ℝ ↦ ((ideleAbs (WeilData.scaleIdele E) ^ y *
      ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ^ (y - 1 / 2) : ℝ) : ℂ)) x := by
  have h_scale : AnalyticAt ℝ (fun y : ℝ ↦ ideleAbs (WeilData.scaleIdele E) ^ y) x := by
    simp only [rpow_def_of_pos ideleAbs_pos]
    fun_prop
  have h_place (w : 𝔠.ramifiedPlaces) : AnalyticAt ℝ (fun y : ℝ ↦ (w.val.q : ℝ) ^ (y - 1 / 2))
    x := by
    simp only [rpow_def_of_pos (show (0 : ℝ) < w.val.q by simp [FinPlace.q_bounds])]
    fun_prop
  exact (Complex.ofRealCLM.analyticAt _).comp
    (h_scale.mul (Finset.analyticAt_fun_prod _ fun w _ ↦ h_place w))

/-- Functional equation in absolute values, on a real interval (a special case of the main theorem
of Tate's thesis). Let `k ≤ μ w` for every infinite place `w`. For a split tame character
`𝔠 = (ν, S)` of weight `μ` the function `L^S(x, ν)` of `x ≥ 1` extends to an analytic function `Λ`
of real `x > -k`, and `L♯(1 - z) = C z * L♯(z)` for real `1 ≤ z < k + 1`. Here
`L♯(z) = ‖L^S(z, ν)‖ ∏_{w ∈ S} q_w ^ (z - 1/2)` is `lSharp 𝔠 z`, `L♯(1 - z)` is formed with `Λ`,
and `C z > 0` does not depend on the character. -/
theorem exists_analytic_extension_functional_equation {μ : InfinitePlace E → ℤ} {k : ℕ}
    (hk : ∀ w : InfinitePlace E, k ≤ μ w) :
    ∃ C : ℝ → ℝ, (∀ z ∈ Ico (1 : ℝ) (k + 1), 0 < C z) ∧
      ∀ 𝔠 : SplitTameChar E μ, ∃ Λ : ℝ → ℂ,
        AnalyticOnNhd ℝ Λ (Ioi (-(k : ℝ))) ∧
        (∀ x ≥ (1 : ℝ), Λ x = 𝔠.character.L 𝔠.ramifiedPlaces x) ∧
        ∀ z ∈ Ico (1 : ℝ) (k + 1),
          ‖Λ (1 - z)‖ * ∏ w : 𝔠.ramifiedPlaces,
            (w.val.q : ℝ) ^ (1 - z - 1 / 2) = C z * lSharp 𝔠 z := by
  obtain ⟨m, rfl⟩ : ∃ m : InfinitePlace E → ℕ, μ = fun w : InfinitePlace E ↦ (m w : ℤ) :=
    ⟨fun w ↦ (μ w).toNat, funext fun w ↦
      (Int.toNat_of_nonneg ((Nat.cast_nonneg k).trans (hk w))).symm⟩
  replace hk (w : InfinitePlace E) : k ≤ m w := Nat.cast_le.1 (hk w)
  -- `a` and `a'` are the absolute values of the factors in the formulas for `𝒵(x)`, `𝒵(1 - x)`.
  obtain ⟨a, a', ha, ha', h_zeta⟩ := exists_analyticOnNhd_eq_L_mul_gammaIntegral m
  let α : ℝ := ideleAbs (WeilData.scaleIdele E)
  have hα (x : ℝ) : 0 < α ^ x := rpow_pos_of_pos ideleAbs_pos x
  have h_left {z : ℝ} (hz : z ∈ Ico (1 : ℝ) (k + 1)) : -(k : ℝ) < 1 - z := by linarith [hz.2]
  have h_right {x : ℝ} (hx : 1 ≤ x) : -(k : ℝ) < x := by linarith [Nat.cast_nonneg (α := ℝ) k]
  let C (z : ℝ) : ℝ := a' * α ^ z * gammaIntegral E m z /
    (a * α ^ (1 - z) * gammaIntegral E m (1 - z))
  have h_pos {c x : ℝ} (hc : 0 < c) (hx : -(k : ℝ) < x) : 0 < c * α ^ x * gammaIntegral E m x :=
    mul_pos (mul_pos hc (hα x)) (gammaIntegral_pos hk hx)
  refine ⟨C, fun z hz ↦ div_pos (h_pos ha' (h_right hz.1)) (h_pos ha (h_left hz)), fun 𝔠 ↦ ?_⟩
  obtain ⟨κ, ε, ε', 𝒵, hκ, hε, hε', h_analytic, h_value⟩ := h_zeta 𝔠
  let Q (x : ℝ) : ℝ := ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ^ (x - 1 / 2)
  have hQ (x : ℝ) : 0 < Q x := prod_pos fun w _ ↦ rpow_pos_of_pos (by simp [FinPlace.q_bounds]) _
  -- Divide `𝒵` by the product `F` of its factors other than `L`, which is analytic without zeros.
  let F (x : ℝ) : ℂ := ε * (α ^ x * Q x : ℝ) * (gammaIntegral E m x * κ)
  have hF_norm {x : ℝ} (hx : -(k : ℝ) < x) :
      ‖F x‖ = a * (α ^ x * Q x) * (gammaIntegral E m x * ‖κ‖) := by
    simp [F, hε, abs_of_pos, hα, hQ, gammaIntegral_pos hk hx]
  have hF_ne {x : ℝ} (hx : -(k : ℝ) < x) : F x ≠ 0 := by
    simp [F, (hα x).ne', (hQ x).ne', (gammaIntegral_pos hk hx).ne',
      hκ, norm_ne_zero_iff.1 (hε.trans_ne ha.ne')]
  have hF_analytic : AnalyticOnNhd ℝ F (Ioi (-(k : ℝ))) :=
    fun x hx ↦ (analyticAt_const.mul (analyticAt_ideleAbs_rpow_mul_prod_rpow 𝔠 x)).mul
      ((analyticOnNhd_gammaIntegral hk x hx).mul analyticAt_const)
  refine ⟨fun x ↦ 𝒵 x / F x, (h_analytic.mono (subset_univ _)).div hF_analytic fun x ↦ hF_ne,
    fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · change 𝒵 x / F x = 𝔠.character.L 𝔠.ramifiedPlaces x
    rw [div_eq_iff (hF_ne (h_right hx)), (h_value x hx).1]
    ring
  · have h_dual : ‖𝒵 (1 - z)‖ =
        a' * (α ^ z * Q z) * ‖𝔠.character.L 𝔠.ramifiedPlaces z‖ * (gammaIntegral E m z * ‖κ‖) := by
      have h_eq : 𝒵 (1 - z) = ε' * (α ^ z * Q z : ℝ) * 𝔠.character.L 𝔠.ramifiedPlaces z *
          (gammaIntegral E m z * κ) := (h_value z hz.1).2
      simp [h_eq, hε', abs_of_pos, hα, hQ, gammaIntegral_pos hk (h_right hz.1)]
    -- Both products over the ramified places are values of `Q`.
    change ‖𝒵 (1 - z) / F (1 - z)‖ * Q (1 - z) = C z * (‖𝔠.character.L 𝔠.ramifiedPlaces z‖ * Q z)
    simp only [norm_div, h_dual, hF_norm (h_left hz), C]
    field_simp [(hQ _).ne']

/-- Let `k ≤ μ w` for every infinite place `w`, and let `𝔠 = (ν, S)` be a split tame character of
weight `μ`. The `L`-function `L^S(x, ν)` of `x ≥ 1`, written `𝔠.character.L 𝔠.ramifiedPlaces x`,
extends to an analytic function `Λ` of real `x > -k` that has no zero at the integers `j > -k`. -/
theorem exists_analytic_extension_ne_zero {μ : InfinitePlace E → ℤ} {k : ℕ}
    (hk : ∀ w : InfinitePlace E, k ≤ μ w) (𝔠 : SplitTameChar E μ) :
    ∃ Λ : ℝ → ℂ, AnalyticOnNhd ℝ Λ (Ioi (-(k : ℝ))) ∧
      (∀ x ≥ (1 : ℝ), Λ x = 𝔠.character.L 𝔠.ramifiedPlaces x) ∧
      ∀ j : ℤ, -(k : ℤ) < j → Λ j ≠ 0 := by
  obtain ⟨C, hC, h_extension⟩ := exists_analytic_extension_functional_equation hk
  obtain ⟨Λ, h_analytic, h_eq, h_equation⟩ := h_extension 𝔠
  refine ⟨Λ, h_analytic, h_eq, fun j hj h_zero ↦ ?_⟩
  obtain h_pos | h_nonpos := lt_or_ge 0 j
  · have h_one : (1 : ℝ) ≤ j := by exact_mod_cast h_pos
    exact 𝔠.L_ne_zero h_one ((h_eq j h_one).symm.trans h_zero)
  · -- The functional equation carries `j ≤ 0` to `1 - j ≥ 1`.
    have h_mem : (1 - j : ℝ) ∈ Ico (1 : ℝ) (k + 1) :=
      ⟨by simpa using h_nonpos, by
        linarith [show -(k : ℝ) < j by exact_mod_cast hj]⟩
    have h_value : C (1 - j) * lSharp 𝔠 (1 - j) = 0 := by simp [← h_equation _ h_mem, h_zero]
    exact (mul_pos (hC _ h_mem) (lSharp_pos 𝔠 h_mem.1)).ne' h_value

end New.Exchange

end

end GrhPort3

-- Lib.Adelic.Witt.SmoothWitt
section GrhPort4

/-!
# Smooth families of isometries that carry an isotropic vector to its neighbours

Let `x₀` and `y₀` be isotropic vectors of a hermitian space over `ℂ` that are not orthogonal.
Elements of the unitary group that depend smoothly on `x` carry `y₀` to `x` for isotropic `x` near
`x₀` (they are built as quasi-reflections). For a form given by signs, each such element, composed
with the inverse of the one at `x₀`, carries `x₀` itself to `x`.

The notions used in the statements:
* `U J` is the unitary group of a matrix `J`: the invertible `g` with `gᴴ * J * g = J`.
* `signMatrix ε` is the diagonal matrix of the signs `ε i`, and `USign ε = U (signMatrix ε)`.

## Relation to the literature

Known result: Witt's extension theorem for hermitian forms, here in a smooth local form for
isotropic vectors. See also `Lib.Adelic.Witt.IwasawaDecomposition`.
-/

namespace New.Exchange

open Matrix ContDiff Norms.Elementwise Filter

variable {m : Type} [Fintype m] [DecidableEq m]

/-- For every neighbourhood `N` of `x₀` in a finite-dimensional real normed space there is a
smooth map of the whole space into `N` that is the identity near `x₀`. -/
lemma exists_contDiff_mem_eventually_eq_self {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {x₀ : X} {N : Set X} (hN : N ∈ nhds x₀) :
    ∃ ρ : X → X, ContDiff ℝ ∞ ρ ∧ (∀ x : X, ρ x ∈ N) ∧ ∀ᶠ x : X in nhds x₀, ρ x = x := by
  obtain ⟨r, hr, h_ball⟩ := Metric.mem_nhds_iff.1 hN
  let b : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun x ↦ x₀ + b x • (x - x₀), ?_, fun x ↦ h_ball ?_, ?_⟩
  · exact contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg b.nonneg]
    rcases lt_or_ge ‖x - x₀‖ r with h_near | h_far
    · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt h_near
    · rwa [b.zero_of_le_dist (h_far.trans_eq (dist_eq_norm x x₀).symm), zero_mul]
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp [hx]

/-- Let `J` be an invertible hermitian matrix, and let `x₀` and `y₀` be isotropic and not
orthogonal for the form `(v, w) ↦ star v ⬝ᵥ J *ᵥ w`. There are elements `k x` of the unitary
group `U J` of this form, smooth in `x`, with `k x *ᵥ y₀ = x` for all isotropic `x` near `x₀`. -/
lemma exists_contDiff_carrying_isotropic {J : Matrix m m ℂ} (hJ : Jᴴ = J) (hJ_unit : IsUnit J)
    {x₀ y₀ : m → ℂ} (hx₀ : star x₀ ⬝ᵥ J *ᵥ x₀ = 0) (hy₀ : star y₀ ⬝ᵥ J *ᵥ y₀ = 0)
    (h_pair : star x₀ ⬝ᵥ J *ᵥ y₀ ≠ 0) :
    ∃ k : (m → ℂ) → U J, ContDiff ℝ ∞ (fun x : m → ℂ ↦ (k x : Matrix m m ℂ)) ∧
      ∀ᶠ x : m → ℂ in nhds x₀, star x ⬝ᵥ J *ᵥ x = 0 → (k x : Matrix m m ℂ) *ᵥ y₀ = x := by
  -- The quasi-reflection along `y₀ - x` with denominator `σ x` is defined where `σ x ≠ 0`;
  -- compose it with a smooth map into that set that is the identity near `x₀`.
  let σ (x : m → ℂ) : ℂ := star x ⬝ᵥ J *ᵥ x / 2 - star x ⬝ᵥ J *ᵥ y₀
  have hσ_smooth : ContDiff ℝ ∞ σ := by
    simp only [σ, dotProduct, mulVec, Pi.star_apply, RCLike.star_def]
    fun_prop
  have hσ_trace (x : m → ℂ) : σ x + star (σ x) = star (y₀ - x) ⬝ᵥ J *ᵥ (y₀ - x) := by
    simp only [σ, star_sub, star_div₀, star_dotProduct_mulVec_comm hJ, star_ofNat, mulVec_sub,
      sub_dotProduct,
      dotProduct_sub, hy₀]
    ring
  have hσ_ne : ∀ᶠ x in nhds x₀, σ x ≠ 0 :=
    hσ_smooth.continuous.continuousAt.eventually_ne (by simpa [σ, hx₀] using h_pair)
  obtain ⟨ρ, hρ_smooth, hρ_ne, hρ_eq⟩ := exists_contDiff_mem_eventually_eq_self hσ_ne
  refine ⟨fun x ↦ quasiReflection hJ hJ_unit (y₀ - ρ x) (.mk0 (σ (ρ x)) (hρ_ne x))
    (hσ_trace (ρ x)), ?_, ?_⟩
  · have h_inv : ContDiff ℝ ∞ fun x ↦ (σ (ρ x))⁻¹ := (hσ_smooth.comp hρ_smooth).inv hρ_ne
    refine contDiff_pi' fun i ↦ contDiff_pi' fun j ↦ ?_
    suffices h_entry : ContDiff ℝ ∞ fun x ↦ (1 : Matrix m m ℂ) i j - (σ (ρ x))⁻¹ *
        ((y₀ i - ρ x i) * ∑ l, starRingEnd ℂ (y₀ l - ρ x l) * J l j) by
      simpa [quasiReflection, vecMulVec_apply, vecMul, dotProduct] using h_entry
    fun_prop
  · filter_upwards [hρ_eq, hσ_ne] with x hx h_ne h_iso
    have h_form : star (y₀ - x) ⬝ᵥ J *ᵥ y₀ = σ x := by simp [σ, hy₀, h_iso]
    -- the quasi-reflection subtracts from `y₀` the vector `y₀ - x`, with coefficient `1`;
    -- `-star_sub` keeps the form in the shape of `h_form`
    suffices h_reflect : y₀ - ((σ x)⁻¹ * (star (y₀ - x) ⬝ᵥ J *ᵥ y₀)) • (y₀ - x) = x by
      simpa [quasiReflection, hx, sub_mulVec, smul_mulVec, vecMulVec_mulVec, ← dotProduct_mulVec,
        smul_smul, -star_sub] using h_reflect
    rw [h_form, inv_mul_cancel₀ h_ne, one_smul, sub_sub_cancel]

/-- Let `x₀ ≠ 0` be isotropic for the form of `signMatrix ε`, the diagonal matrix of the signs `ε`.
There are elements `k x` of its unitary group `USign ε`, smooth in `x`, that carry `x₀` to `x` for
all isotropic `x` near `x₀`. -/
lemma exists_contDiff_eventually_mulVec_eq {ε : m → ℤˣ} {x₀ : m → ℂ} (h_ne : x₀ ≠ 0)
    (h_iso : star x₀ ⬝ᵥ signMatrix ε *ᵥ x₀ = 0) :
    ∃ k : (m → ℂ) → USign ε, ContDiff ℝ ∞ (fun x : m → ℂ ↦ (k x : Matrix m m ℂ)) ∧
      ∀ᶠ x : m → ℂ in nhds x₀,
        star x ⬝ᵥ signMatrix ε *ᵥ x = 0 → (k x : Matrix m m ℂ) *ᵥ x₀ = x := by
  -- Pass from `x₀` to `J x₀`, which is isotropic and not orthogonal to `x₀`, and from there to `x`.
  let J : Matrix m m ℂ := signMatrix ε
  have hJ : Jᴴ = J := IsHermitianInvolution.isHermitian
  have hJJ : J *ᵥ J *ᵥ x₀ = x₀ := by rw [mulVec_mulVec, IsHermitianInvolution.mul_self, one_mulVec]
  have hy_iso : star (J *ᵥ x₀) ⬝ᵥ J *ᵥ J *ᵥ x₀ = 0 := by
    rwa [hJJ, star_mulVec, hJ, ← dotProduct_mulVec]
  have h_pair : star x₀ ⬝ᵥ J *ᵥ J *ᵥ x₀ ≠ 0 := by
    open ComplexOrder in rwa [hJJ, Ne, dotProduct_star_self_eq_zero]
  obtain ⟨r, hr_smooth, hr⟩ : ∃ r : (m → ℂ) → U J, ContDiff ℝ ∞ (fun x ↦ (r x : Matrix m m ℂ)) ∧
      ∀ᶠ x in nhds x₀, star x ⬝ᵥ J *ᵥ x = 0 → (r x : Matrix m m ℂ) *ᵥ J *ᵥ x₀ = x :=
    exists_contDiff_carrying_isotropic hJ IsHermitianInvolution.isUnit h_iso hy_iso h_pair
  have hr₀ : (↑(r x₀)⁻¹ : Matrix m m ℂ) *ᵥ x₀ = J *ᵥ x₀ :=
    calc _ = (↑(r x₀)⁻¹ : Matrix m m ℂ) *ᵥ (r x₀ : Matrix m m ℂ) *ᵥ J *ᵥ x₀ := by
          rw [hr.self_of_nhds h_iso]
      _ = J *ᵥ x₀ := by rw [mulVec_mulVec, Subgroup.coe_inv, Units.inv_mul, one_mulVec]
  refine ⟨fun x ↦ r x * (r x₀)⁻¹, contDiff_matrix_mul.comp (hr_smooth.prodMk contDiff_const), ?_⟩
  filter_upwards [hr] with x h_carry hx
  rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, hr₀, h_carry hx]

end New.Exchange

end GrhPort4

-- Lib.Weil.MixedModel.TargetZeroTerm
section GrhPort5

/-!
# Zero terms of the mixed models of the Weil representation at the real places

The hermitian space `W'` splits as an isotropic line, `W` and a dual line (the splitting
`A : W'.Splitting W Unit`), and `V'` splits as an isotropic line `B`, `V` and a dual line (the
splitting `X : V'.Splitting V Unit`). This file studies the zero term along `Hom(W, B)` of slices of
vectors in the mixed models of the Weil representation at the real places.

## Main definitions and results

* `New.Exchange.realTargetZeroTerm W X`: the zero term along `Hom(W, B)` at the real places.
* `New.Exchange.lineTermReal_true_eq_realTargetZeroTerm`: the real part of the line term is this
  zero term of a slice.
* `New.Exchange.exists_realTargetZeroTerm_eq`: every Schwartz vector is such a zero term.
* `New.Exchange.realSlice_realPairWeil`, `New.Exchange.exists_realTargetZeroTerm_realPairWeil`: real
  points of the target group act on slices, and those with `lineVector X` as an eigenvector at every
  place act on zero terms when `2 ∣ card n`.

Notions from other files:
* `New.Space.Splitting V' V p`: a decomposition of `V'` into isotropic frames `l`, `k` with `p`
  columns and an isometric copy of `V`; `kAdelic`, `lAdelic`, `iAdelic` are its adelic frames, and
  `IsBaseAdapted` says that together they are orthonormal at the infinite places and integral at the
  finite places.
* `homSource`, `homTarget`: the splittings of `Hom(W', V')` over `Hom(W, V')` and of `Hom(W, V')`
  over `Hom(W, V)` induced by `A` and by `X`; `zeroTerm` is the zero term of a splitting.
* `IsAdapted.mixedModel`: the mixed model at the real places of a splitting adapted to a basis; its
  `slice` at a point, and `realSlice` for the splitting `homSource`, map the Fock space `PairFock`
  of one space of homomorphisms to that of a smaller one.
* `lineTerm`, `lineTermReal`: the operator that translates along the line and takes both zero terms,
  and its real part; `realPairWeil γ γ'` is the real Weil action of a pair with weights.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

namespace New.Exchange

/-!
## The zero term along `Hom(W, B)` at the real places

The real part `lineTermReal A X true a` of the line term is the zero term along `Hom(W, B)` of the
slice along `A` at `a` times the frame of `B` (`lineTermReal_true_eq_realTargetZeroTerm`). Every
Schwartz vector for `(W, V)` is such a zero term (`exists_realTargetZeroTerm_eq`).
-/

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)

section TargetZeroTerm

open Matrix Kronecker NumberField Fintype Fock Space Splitting WeilData

variable (W) in
/-- The change of basis that makes the frame of `X.homTarget W` orthonormal and integral. -/
def adaptedTargetBasis : GL (Unit × n) (𝔸 E) :=
  kroneckerGL 1 (transposeGL W.dualFrame⁻¹)

variable (W) in
omit [WeilData E] in
/-- In the basis `adaptedTargetBasis W`, the frame of the splitting `X.homTarget W` of `Hom(W, V')`
has the column blocks `X.lAdelic ⊗ₖ stdForm E s` (`stdForm E s` is the diagonal matrix of the signs
`s`), `X.kAdelic ⊗ₖ 1` and `X.iAdelic ⊗ₖ 1`. -/
lemma frameAt_homTarget :
    (X.homTarget W).frameAt 1 (adaptedTargetBasis W) =
      ((X.lAdelic ⊗ₖ stdForm E s).fromCols (X.kAdelic ⊗ₖ 1)).fromCols (X.iAdelic ⊗ₖ 1) := by
  have h_l : (X.homTarget W).lAdelic = X.lAdelic ⊗ₖ W.x.valᵀ := by
    simp [lAdelic, homTarget, hom, map_kronecker, ← mul_kronecker_mul]
  have h_basis : (adaptedTargetBasis W).val = 1 ⊗ₖ W.dualFrame⁻¹.valᵀ := rfl
  have h_inv : (adaptedTargetBasis W)⁻¹.val = 1 ⊗ₖ W.dualFrame.valᵀ := rfl
  have h_dual : W.x.valᵀ * W.dualFrame.valᵀᴴ = stdForm E s := by
    have h_pair : W.dualFrame.valᴴ * W.x.val = stdForm E s := by
      simp [dualFrame, Matrix.mul_assoc]
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, h_pair, stdForm,
      diagonal_transpose]
  rw [Splitting.frameAt, h_l, homTarget_kAdelic, homTarget_iAdelic, h_basis, h_inv,
    conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, h_dual, ← transpose_mul,
    Units.inv_mul]
  simp

variable (W) in
omit [WeilData E] in
/-- If the frames of `X` are orthonormal at the infinite places and integral (`IsBaseAdapted`), the
splitting `X.homTarget W` is adapted at `1` to the basis `adaptedTargetBasis W`. -/
lemma isAdapted_homTarget [IsBaseAdapted X] :
    (X.homTarget W).IsAdapted 1 (adaptedTargetBasis W) := by
  -- Up to signs on the columns and a reordering `e` of them, the frame of the induced splitting is
  -- `F ⊗ₖ 1`, where `F` is the frame of `X`.
  let F : Matrix r' ((Unit ⊕ Unit) ⊕ r) (𝔸 E) :=
    (X.lAdelic.fromCols X.kAdelic).fromCols X.iAdelic
  let e : ((Unit × n) ⊕ (Unit × n)) ⊕ (r × n) → ((Unit ⊕ Unit) ⊕ r) × n :=
    (Equiv.sumProdDistrib (Unit ⊕ Unit) r n).symm ∘
      Sum.map (Equiv.sumProdDistrib Unit Unit n).symm id
  let ε : ((Unit × n) ⊕ (Unit × n)) ⊕ (r × n) → ℤˣ := (fun x ↦ s x.2) ⊕ᵥ 1 ⊕ᵥ 1
  have h_kron : IsOrthoIntegral (F ⊗ₖ (1 : Matrix n n (𝔸 E))ᴴᵀ) :=
    IsOrthoIntegral.kronecker IsBaseAdapted.isOrthoIntegral .one
  refine h_kron.of_eq_submatrix_mul e (.of_stdForm ε) (Matrix.ext ?_)
    (by simp [e, Function.Injective])
  rw [frameAt_homTarget]
  simp +contextual [F, e, ε, stdForm, diagonal_apply, Matrix.one_apply, ← Pi.one_def,
    Prod.mk_one_one, ite_eq_iff']

variable (W) in
/-- The zero term along `Hom(W, B)` at the real places, where `B` is the isotropic line of `X`. -/
def realTargetZeroTerm [IsBaseAdapted X] : PairFock E s t' →L[ℂ] PairFock E s t :=
  (isAdapted_homTarget W X).mixedModel.slice 0

/-- Let `x` be an adelic matrix with finite part zero. The term `A.homSlice` at `scaleIdele E • x`
of the datum `integrated v f` (real part `v`, finite part `f`) is the datum with real part the slice
of `v` at `x` and finite part the zero term of the real vacuum projection of `f`. -/
lemma homSlice_integrated_of_real [IsBaseAdapted A] {x : Matrix r' Unit (𝔸 E)}
    (hx : ∀ (i : r') (j : Unit), (x i j).2 = 0) (v : PairFock E s' t') (f : 𝒮 (W'.hom V')) :
    A.homSlice V' (scaleIdele E • x) ((W'.hom V').integrated v f) =
      (W.hom V').integrated (realSlice A V' x v)
        ((A.homSource V').zeroTerm ((W'.hom V').projReal f)) := by
  have h_real : realCoord (matrixToVec (scaleIdele E • x)) = fun p ↦ (matrixToVec x p.2).1 p.1 := by
    simp [funext_iff, realCoord, Units.smul_def, matrixToVec, scaleIdele_fst_apply_ne_zero]
  have h_fin : (fun i ↦ ((0, (matrixToVec (scaleIdele E • x) i).2) : 𝔸 E)) = 0 := by
    simp [funext_iff, Units.smul_def, matrixToVec, hx, Prod.mk_zero_zero]
  rw [homSlice_eq_adapted_slice, slice_integrated (isAdapted_homSource A V'), h_real,
    h_fin, mulVec_zero, slice_zero, realSlice]

/-- Let `A` and `X` be base-adapted splittings of `W'` over `W` and of `V'` over `V` along a single
hyperbolic plane, and let `B` be the isotropic line of `X`. Then in the model `β = true`, where the
line term is the slice along `A` followed by the zero term along `Hom(W, B)`, the real part of the
line term at the real point `a` sends `v` to the following. First take the slice `realSlice A V'` of
`v` along `A` at the real point `a • X.kAdelic`, where `X.kAdelic` is the frame of `B`. Then take
the zero term of this slice along `Hom(W, B)` (`realTargetZeroTerm`). -/
lemma lineTermReal_true_eq_realTargetZeroTerm [IsBaseAdapted A] [IsBaseAdapted X]
    (a : InfinitePlace E → ℂ) (v : PairFock E s' t') :
    lineTermReal A X true a v =
      realTargetZeroTerm W X (realSlice A V' (((a, 0) : 𝔸 E) • X.kAdelic) v) := by
  -- Compute the term at the real adele `x` of a datum with real part `v` in one step (`h_one`) and
  -- in two steps, first along `A` (`h_slice`) and then along `Hom(W, B)`. The finite parts agree.
  let D : (W'.hom V').Splitting (W.hom V) (LineIndex n r) := lineTermSplitting A X true
  have h_adapted : D.IsAdapted 1 (lineTermBasis W V) := isAdapted_lineTermSplitting A X true
  refine eq_of_integrated_zeroTerm_eq h_adapted fun f ↦ ?_
  let x : 𝔸 E := (scaleIdele E).val * (a, 0)
  -- At `a = 0` the line term is the composite of the two zero terms, and the term of `D` is its
  -- zero term.
  have h_zero (f : 𝒮 (W'.hom V')) :
      D.zeroTerm f = (X.homTarget W).zeroTerm ((A.homSource V').zeroTerm f) := by
    simpa [lineTerm, homSlice, slice_zero, matrixToVec_zero, ← Pi.zero_def] using
      congr_arg (· f) (lineTerm_eq_slice A X true 0).symm
  -- The zero term of a datum with the vacuum as real part has the vacuum as real part.
  have h_vac : (A.homSource V').zeroTerm ((W'.hom V').projReal f) =
      (W.hom V').projReal ((A.homSource V').zeroTerm ((W'.hom V').projReal f)) := by
    simpa [MixedModel.slice_vac] using zeroTerm_integrated (isAdapted_homSource A V') vacVector f
  have h_one : lineTerm A X true x ((W'.hom V').integrated v f) =
      (W.hom V).integrated (lineTermReal A X true a v) (D.zeroTerm ((W'.hom V').projReal f)) := by
    let y : LineIndex n r → 𝔸 E := 0 ⊕ᵥ matrixToVec (scalar Unit x)
    have h_coord : realCoord y = fun p ↦ a p.1 * p.2.isRight.toNat := by
      ext ⟨w, i | i⟩ <;> simp [y, x, realCoord, matrixToVec, scaleIdele_fst_apply_ne_zero]
    have h_fin : (fun i ↦ ((0, (y i).2) : 𝔸 E)) = 0 := by
      simp [funext_iff, y, x, matrixToVec]
    rw [lineTerm_eq_slice, slice_integrated h_adapted, lineTermReal, h_coord, h_fin,
      mulVec_zero, slice_zero]
  have h_slice : A.homSlice V' (x • X.kAdelic) ((W'.hom V').integrated v f) =
      (W.hom V').integrated (realSlice A V' (((a, 0) : 𝔸 E) • X.kAdelic) v)
        ((A.homSource V').zeroTerm ((W'.hom V').projReal f)) := by
    -- `x • X.kAdelic` is `scaleIdele E` times a point with finite part zero.
    rw [mul_smul]
    exact homSlice_integrated_of_real A (by simp) v f
  rw [← h_one, lineTerm, ite_eq_left rfl, ContinuousLinearMap.comp_apply, h_slice,
    zeroTerm_integrated (isAdapted_homTarget W X), ← h_vac, ← h_zero, realTargetZeroTerm]

open Norms.Elementwise in
/-- Let `X` split `V'` as `V` plus one hyperbolic plane, and let it be base-adapted
(`IsBaseAdapted X`): the adelic matrix with column blocks `lAdelic`, `kAdelic`, `iAdelic` has
orthonormal columns at every infinite place and integral entries at every finite place. Then every
Schwartz vector `v` for `(W, V)` is the zero term at the real places along `Hom(W, B)`
(`realTargetZeroTerm`) of some Schwartz vector `v'` for `(W, V')`. Here a Schwartz vector is an
element of the Fock space of `Hom(W, V)` (resp. `Hom(W, V')`) at the infinite places whose weighted
norms are all finite (`IsSchwartzVector`), and `B` is the isotropic line of `X`. -/
lemma exists_realTargetZeroTerm_eq [IsBaseAdapted X] {v : PairFock E s t}
    (hv : IsSchwartzVector v) :
    ∃ v' : PairFock E s t', IsSchwartzVector v' ∧ realTargetZeroTerm W X v' = v := by
  -- Prescribe the slices `β x • v` for a bump function `β` with `β 0 = 1`.
  let β : ContDiffBump (0 : InfinitePlace E × Unit × n → ℂ) := default
  obtain ⟨v', hv', h_slice⟩ : ∃ v' : PairFock E s t', IsSchwartzVector v' ∧
      ∀ x : InfinitePlace E × Unit × n → ℂ,
        (isAdapted_homTarget W X).mixedModel.slice x v' = (β x : ℂ) • realWeil 1 v :=
    (isAdapted_homTarget W X).mixedModel.exists_isSchwartzVector_slice_eq
      (τ := fun x ↦ β x) (Complex.ofRealCLM.contDiff.comp β.contDiff)
      (β.hasCompactSupport.comp_left Complex.ofReal_zero) (u := fun _ ↦ 1) contDiff_const hv
  have h_one : β 0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)
  refine ⟨v', hv', ?_⟩
  calc realTargetZeroTerm W X v' = (isAdapted_homTarget W X).mixedModel.slice 0 v' := by
        rw [realTargetZeroTerm]
    _ = (β 0 : ℂ) • realWeil 1 v := h_slice 0
    _ = v := by simp [h_one]

end TargetZeroTerm

/-!
## Real points of the target group on slices and zero terms

The slice along `A` of `h v` at `x` is `h` applied to the slice of `v` at `h⁻¹ x`, for real `h`
(`realSlice_realPairWeil`). A real point that preserves the line `B` acts on the zero term along
`Hom(W, B)` through a real point of `U(V)`, a phase and a power of the modulus
(`exists_realTargetZeroTerm_realPairWeil`). Both statements are the real parts of the adelic laws of
the mixed models.
-/

section RealSliceLaws

open Matrix NumberField Fintype Fock Space Splitting WeilData

omit [WeilData E] in
/-- Changing the weight on the target group multiplies the action by powers of determinants: for a
real point `h` of `U(V)`, `realPairWeil γ 0 (1, h)` is `∏ w, det (h w) ^ (γ w - δ w)` times
`realPairWeil δ 0 (1, h)`. -/
lemma realPairWeil_target_eq_smul (γ δ : InfinitePlace E → ℤ) (h : GInf E t) (v : PairFock E s t) :
    realPairWeil γ 0 (1, h) v =
      (∏ w : InfinitePlace E, (h w : Matrix r r ℂ).det ^ (γ w - δ w)) •
        realPairWeil δ 0 (1, h) v := by
  simp [realPairWeil_apply_apply, smul_smul, ← Finset.prod_mul_distrib, ← zpow_add₀,
    GeneralLinearGroup.det_ne_zero]

/-- A real point `h` of the target group `U(V')` moves the slice at `x` to the slice at `h⁻¹ x`:
the slice at `x` of `realPairWeil (γ + 1) 0 (1, h) v` is `realPairWeil γ 0 (1, h)` of the slice of
`v` at `h⁻¹ x`. -/
lemma realSlice_realPairWeil [IsBaseAdapted A] (γ : InfinitePlace E → ℤ) (h : GInf E t')
    (x : Matrix r' Unit (𝔸 E)) (v : PairFock E s' t') :
    realSlice A V' x (realPairWeil (fun w : InfinitePlace E ↦ γ w + 1) 0 (1, h) v) =
      realPairWeil γ 0 (1, h) (realSlice A V' (G.adeleMatrix ((h, 1) : G E t')⁻¹ * x) v) := by
  -- Slices see only the real part `x₀` of `x`. The adelic law, for characters of weights `1` and
  -- `0`, gives the case `γ = 0`; other weights differ by powers of `det h` on both sides.
  let x₀ : Matrix r' Unit (𝔸 E) := x.map fun a ↦ (a.1, 0)
  let y₀ : Matrix r' Unit (𝔸 E) := G.adeleMatrix ((h, 1) : G E t')⁻¹ * x₀
  have hy₀ (i : r') (j : Unit) : (y₀ i j).2 = 0 := by simp [y₀, x₀, Matrix.mul_apply, Prod.snd_sum]
  -- `realSlice` reads only the real parts of the entries of its point
  have h_real : realSlice A V' x = realSlice A V' x₀ := rfl
  have h_slice : realSlice A V' (G.adeleMatrix ((h, 1) : G E t')⁻¹ * x) = realSlice A V' y₀ := by
    simp [realSlice, y₀, x₀, matrixToVec, Matrix.mul_apply, Prod.fst_sum]
  have h_one : realSlice A V' x₀ (realPairWeil 1 0 (1, h) v) =
      realPairWeil 0 0 (1, h) (realSlice A V' y₀ v) := by
    refine eq_of_integrated_zeroTerm_eq (isAdapted_homSource A V') fun f ↦ ?_
    have h_move (F : 𝒮 (W'.hom V')) :
        A.homSlice V' (scaleIdele E • x₀) (pairWeil W' V' upsilonU1 1 (1, h, 1) F) =
          pairWeil W V' 1 1 (1, h, 1) (A.homSlice V' (scaleIdele E • y₀) F) := by
      simpa [y₀, Prod.mk_one_one] using A.homSlice_levi V' 1 1 1 1 (h, 1) (scaleIdele E • x₀) F
    -- `pairWeil_integrated_right` finds the weight of the trivial character as an instance.
    have h_weight : (1 : AutChar E).HasWeight 0 1 := AutChar.HasWeight.one
    rw [← homSlice_integrated_of_real A (by simp [x₀]),
      ← pairWeil_integrated_right (a := upsilonU1) (b := 1), h_move,
      homSlice_integrated_of_real A hy₀, pairWeil_integrated_right]
  rw [realPairWeil_target_eq_smul (fun w : InfinitePlace E ↦ γ w + 1) 1,
    realPairWeil_target_eq_smul γ 0, map_smul, h_real, h_slice, h_one]
  simp only [Pi.one_apply, Pi.zero_apply, add_sub_cancel_right, sub_zero]

/-- The component at the infinite place `w` of the vector that spans the isotropic line of `X`. -/
def lineVector (w : InfinitePlace E) : r' → ℂ := fun i : r' ↦ (X.kAdelic i ()).1 w

/-- If a real point `g` of `U(V')` acts on the frame of the line `B` by `m`, its block
`X.iCoord * g * X.iAdelic` on `V` (where `X.iCoord * X.iAdelic = 1`) is a real point of `U(V)`. -/
lemma exists_real_block_of_actsOnFrame {g : GInf E t'} {m : Matrix Unit Unit (𝔸 E)}
    (h_frame : X.ActsOnFrame (g, 1) m) :
    ∃ h : GInf E t,
      X.iCoord * (G.adeleMatrix ((g, 1) : G E t') * X.iAdelic) = G.adeleMatrix
        ((h, 1) : G E t) := by
  -- The block comes from the Levi decomposition of the stabiliser of `B`.
  obtain ⟨⟨h, k⟩, h_block⟩ :
      ∃ g₀ : G E t, g₀.adeleMatrix = X.iCoord * (G.adeleMatrix ((g, 1) : G E t') * X.iAdelic) := by
    obtain ⟨-, -, -, g₀, -, -, h_block⟩ := X.exists_eq_radicalElement_mul_levi h_frame
    exact ⟨g₀, h_block⟩
  -- The finite part of the block is `X.iCoord * X.iAdelic = 1`.
  obtain rfl : k = 1 := by
    have h_coord : X.iCoord * X.iAdelic = 1 := by simp [X.coord_mul_frame]
    refine Gf.val_ext _ _ (Units.ext (Matrix.ext fun i j ↦ ?_))
    have h_entry : (G.adeleMatrix ((h, k) : G E t) i j).2 = ((X.iCoord * X.iAdelic) i j).2 := by
      simp [h_block, Matrix.mul_apply, Prod.snd_sum, G.adeleMatrix_snd, Matrix.one_apply]
    simpa [h_coord, G.adeleMatrix_snd, Gf.coe_one, Matrix.one_apply, apply_ite Prod.snd] using h_entry
  exact ⟨h, h_block.symm⟩

/-- Let `card n` be even, and let the real point `g` of `U(V')` multiply the vector `lineVector X w`
spanning the line `B` at each infinite place `w` by a number `a w ≠ 0`. Then there is a real point
`h` of `U(V)` such that, under the zero term along `Hom(W, B)`, `g` with the weight
`targetWeight n μ` (at `w`: `card n / 2 - μ w`) acts as `h` with the same weight, times the phase
`∏ w, (a w / |a w|) ^ (-2 μ w)` and the power `card n / 2` of the idele norm of `a`. -/
lemma exists_realTargetZeroTerm_realPairWeil [IsBaseAdapted X] (hn : 2 ∣ card n)
    (μ : InfinitePlace E → ℤ) {g : GInf E t'} {a : (InfinitePlace E → ℂ)ˣ}
    (hg : ∀ w : InfinitePlace E,
      (g w : Matrix r' r' ℂ) *ᵥ lineVector X w = a.val w • lineVector X w) :
    ∃ h : GInf E t, ∀ v : PairFock E s t',
      realTargetZeroTerm W X (realPairWeil (targetWeight n μ) 0 (1, g) v) =
        ((∏ w : InfinitePlace E, (a.val w / ‖a.val w‖) ^ (-2 * μ w)) *
            √(ideleAbs (realIdele a)) ^ card n) •
          realPairWeil (targetWeight n μ) 0 (1, h) (realTargetZeroTerm W X v) := by
  -- The point `(g, 1)` acts on the frame of `B` by the idele `(a, 1)`. Its block on `V` is a real
  -- point `h`, and `det g = (a / star a) det h`. The adelic law for the zero term gives the claim
  -- in the weight `card n / 2`; the determinants give the phase for general `μ`.
  let m : GL Unit (𝔸 E) := GeneralLinearGroup.scalar Unit (realIdele a)
  have h_frame : X.ActsOnFrame (g, 1) m.val := by
    refine Matrix.ext fun i j ↦ Prod.ext (funext fun w ↦ ?_) ?_
    · simpa [m, Matrix.mul_apply, Prod.fst_sum, G.adeleMatrix_fst, mulVec, dotProduct, lineVector,
        mul_comm] using congrFun (hg w) i
    · simp [m, Matrix.mul_apply, Prod.snd_sum, G.adeleMatrix_snd, Matrix.one_apply]
  obtain ⟨h, h_block⟩ : ∃ h : GInf E t,
      X.iCoord * (G.adeleMatrix ((g, 1) : G E t') * X.iAdelic) = G.adeleMatrix ((h, 1) : G E t) :=
    exists_real_block_of_actsOnFrame X h_frame
  let u (w : InfinitePlace E) : ℂ := a.val w / ‖a.val w‖
  have h_det (w : InfinitePlace E) :
      (g w : Matrix r' r' ℂ).det = u w ^ (2 : ℤ) * (h w : Matrix r r ℂ).det := by
    have h_adelic : G.det ((g, 1) : G E t') = divStar m.det * G.det ((h, 1) : G E t) :=
      X.det_eq_divStar_mul (g, 1) (h, 1) m h_frame h_block
    have h_div : (divStar m.det : 𝔸 E).1 w = u w ^ (2 : ℤ) := by
      have h_inv : a⁻¹.val w = (a.val w)⁻¹ := eq_inv_of_mul_eq_one_left (congrFun a.inv_mul w)
      have h_quotient : (divStar m.det : 𝔸 E).1 w = a.val w / starRingEnd ℂ (a.val w) := by
        simp [coe_divStar, m, div_eq_mul_inv, ← map_inv]
      rw [h_quotient, zpow_two, div_mul_div_comm, ← sq (‖a.val w‖ : ℂ), ← Complex.mul_conj',
        mul_div_mul_left _ _ (piUnits_val_apply_ne_zero a w)]
    calc (g w : Matrix r' r' ℂ).det = (G.det ((g, 1) : G E t') : 𝔸 E).1 w := by rw [det_fst]
      _ = (divStar m.det : 𝔸 E).1 w * (G.det ((h, 1) : G E t) : 𝔸 E).1 w := by
        rw [h_adelic, Submonoid.coe_mul, Prod.fst_mul, Pi.mul_apply]
      _ = u w ^ (2 : ℤ) * (h w : Matrix r r ℂ).det := by rw [h_div, det_fst]
  have h_phase (w : InfinitePlace E) : (g w : Matrix r' r' ℂ).det ^ (-μ w) =
      u w ^ (-2 * μ w) * (h w : Matrix r r ℂ).det ^ (-μ w) := by
    rw [h_det, mul_zpow, ← _root_.zpow_mul, mul_neg, neg_mul]
  let c : ℂ := √(ideleAbs (realIdele a)) ^ card n
  have h_zero (v : PairFock E s t') :
      realTargetZeroTerm W X
          (realPairWeil (fun _ : InfinitePlace E ↦ (card n / 2 : ℕ)) 0 (1, g) v) =
        c • realPairWeil (fun _ : InfinitePlace E ↦ (card n / 2 : ℕ)) 0 (1, h)
          (realTargetZeroTerm W X v) := by
    refine eq_of_integrated_zeroTerm_eq (isAdapted_homTarget W X) fun f ↦ ?_
    let χ : AutChar E := upsilonU1 ^ (card n / 2)
    have hχ : χ.spaceChar (card n) = 1 := by
      simpa [rankTwist] using spaceChar_rankTwist (ν := (1 : AutChar E)) hn
    -- the adelic law of the zero term for `(g, 1)`; the character in its scalar factor is trivial
    have h_move (F : 𝒮 (W.hom V')) :
        (X.homTarget W).zeroTerm (pairWeil W V' χ upsilonU1 (1, g, 1) F) =
          c • pairWeil W V χ 1 (1, h, 1) ((X.homTarget W).zeroTerm F) := by
      simpa [hχ, m, c] using X.homTarget_zeroTerm_pairWeil W χ 1 (g, 1) (h, 1) m h_frame h_block 1 F
    rw [realTargetZeroTerm, ← zeroTerm_integrated,
      ← pairWeil_integrated_right (a := χ) (b := upsilonU1), h_move,
      zeroTerm_integrated (isAdapted_homTarget W X), pairWeil_integrated_right, map_smul,
      _root_.smul_apply]
  refine ⟨h, fun v ↦ ?_⟩
  rw [realPairWeil_target_eq_smul (targetWeight n μ) fun _ : InfinitePlace E ↦ (card n / 2 : ℕ),
    map_smul, h_zero,
    realPairWeil_target_eq_smul (targetWeight n μ) fun _ : InfinitePlace E ↦ (card n / 2 : ℕ),
    smul_smul, smul_smul, mul_right_comm, ← Finset.prod_mul_distrib]
  simp only [targetWeight, add_sub_cancel_left, Pi.neg_apply, h_phase, u, c]

end RealSliceLaws

end New.Exchange

end

end GrhPort5

-- New.Determinant.Exchange.ConeImage
section GrhPort6

/-!
# The image of the cone integral

Let `W' = W ⊕ H` and `V' = V ⊕ H`, with adapted splittings and isotropic lines `A` and `B` in the
hyperbolic planes, and let the rank of `W` be even. For `0 < z`, every Schwartz vector `v` for
`(W, V)` has a Schwartz vector `v'` for `(W', V')` such that the cone integral of `v'` and `v` have
the same theta integrals on standard data (`exists_thetaLarge_cone_eq`). Up to a positive factor
that is analytic in `z`, one `v'` serves for all `z > 0` (`exists_thetaLarge_cone_eq_mul`). The
slices of this `v'` along `A` (its values in the mixed model attached to `A`, as a function of a
vector of `V'` at the infinite places) are `β x • k x v^B`, where `v` is the zero term of `v^B`
along `Hom(W, B)`, `β` is a bump function near the vector `x_B` that spans `B`, and the smooth
family `k x` carries `x_B` to `x` for isotropic `x` in the support of `β`.

In the code `A` and `X` are the splittings of `W'` and `V'` that define the two lines, the adelic
vector `x_B` that spans `B` is `X.kAdelic`, and `lineVector X w` is its component at the infinite
place `w`. The word real refers to the components at the infinite places of `E`.

* `PairFock E s t` is the Fock space of the pair with signs `s` and `t`; a vector is Schwartz
  (`IsSchwartzVector`) if all its weighted norms are finite.
* `realPairWeil γ γ'` is the Weil representation of the real points `GInf` of the two unitary groups
  on this space, with `(x, y)` twisted by `det y ^ γ * det x ^ (-γ')`.
* A splitting is adapted (`IsBaseAdapted`) if its adelic frames are orthonormal at the infinite
  places and integral at the finite places.
* `cone A X μ z v'` is the integral of `coneIntegrand A X μ true z v'` over the pairs `(κ, a)` of a
  point of the maximal compact subgroup `maxCompact E t'` of `U(V')` and a family of non-zero
  complex numbers indexed by the infinite places.
* `thetaLarge W V 𝔠 v Φ` is the theta integral over `[U(V)]` of the datum with real part `v` and
  component `Φ` at the ramified places of `𝔠`, as a function on `U(W)`.
* A `SplitTameChar E μ` is a tamely ramified character of weight `μ`, all `μ w > 0`, of the norm-one
  adeles, with a non-empty set of ramified places that contains no conjugate of one of its places;
  so the ramified places are split over the totally real subfield.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work.
-/

noncomputable section

namespace New.Exchange

open Matrix NumberField MeasureTheory Measure Fintype Fock Space Splitting WeilData ContDiff
  Norms.Elementwise
variable {E : Type} [Field E] [CMType E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)

/-- The component `lineVector X w` at an infinite place `w` of the vector `x_B` that spans the
isotropic line of the splitting `X` is non-zero. -/
lemma lineVector_ne_zero (w : InfinitePlace E) : lineVector X w ≠ 0 := by
  intro h_zero
  have h_dual : ((X.kCoord * X.kAdelic) () ()).1 w = 1 := by simp [X.coord_mul_frame]
  have h_entry (i : r') : (X.kAdelic i ()).1 w = 0 := congrFun h_zero i
  simp [Matrix.mul_apply, Prod.fst_sum, h_entry] at h_dual

lemma sum_norm_sq_lineVector_pos (w : InfinitePlace E) : 0 < ∑ i : r', ‖lineVector X w i‖ ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, lineVector X w i ≠ 0 := Function.ne_iff.1 (lineVector_ne_zero X w)
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩

/-- Let `X.kAdelic` be the adelic vector `x_B` that spans the isotropic line of the splitting `X`,
and `lineVector X w` its component at the infinite place `w`. This component is isotropic for the
Hermitian form with signs `t'`. -/
lemma lineVector_isotropic (w : InfinitePlace E) :
    star (lineVector X w) ⬝ᵥ signMatrix t' *ᵥ lineVector X w = 0 := by
  have h_gram : X.kAdelicᴴ * stdForm E t' * X.kAdelic = 0 := by
    simp [← lCoord.eq_1, X.coord_mul_frame]
  have h_real : (atRealPlace X.kAdelic w)ᴴ * signMatrix t' * atRealPlace X.kAdelic w = 0 := by
    simp [gram_atRealPlace, h_gram]
  simpa [Matrix.mul_apply, dotProduct, mulVec, lineVector, signMatrix, diagonal, mul_assoc] using
    congrFun₂ h_real () ()

variable [WeilData E]

/-- The component at the infinite places of a point `κ` of the maximal compact subgroup of the
adelic unitary group for the signs `t'`. -/
abbrev maxCompactInf (κ : maxCompact E t') : GInf E t' := (κ : G E t').1

/-- The isotropic vector `κ⁻¹ x_B a` of `p = (κ, a)`, where `x_B` is the vector that spans the
isotropic line of `X`, with components `lineVector X w` at the infinite places `w`. It is written in
the coordinates of the slices along a line of the source: its entry at `(w, i, ())` is the `i`-th
entry at the infinite place `w`. -/
def conePoint (p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) : InfinitePlace E × r' × Unit → ℂ :=
  fun q ↦ ((↑(maxCompactInf p.1 q.1)⁻¹ : Matrix r' r' ℂ) *ᵥ p.2.val q.1 • lineVector X q.1) q.2.1

omit [WeilData E] in
/-- Let `lineVector X w` be the component at the infinite place `w` of the vector `x_B` that spans
the isotropic line of `X`. The coordinates of `conePoint X (κ, a)` at `w` are those of
`κ⁻¹ x_B a`, that is of `a w • lineVector X w` multiplied by the inverse of `κ` at `w`. -/
lemma conePoint_apply (κ : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ) (w : InfinitePlace E)
    (i : r') : conePoint X (κ, a) (w, i, ()) =
      ((↑(maxCompactInf κ w)⁻¹ : Matrix r' r' ℂ) *ᵥ a.val w • lineVector X w) i := rfl

omit [WeilData E] in
lemma continuous_conePoint : Continuous (conePoint X) := by
  refine continuous_pi fun q ↦ ?_
  have h_coord : Continuous fun p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ ↦ p.2.val q.1 :=
    (continuous_apply q.1).comp Units.continuous_val.snd'
  simp only [conePoint, mulVec, dotProduct, Pi.smul_apply]
  fun_prop

omit [WeilData E] in
/-- A point of the adelic maximal compact subgroup is a unitary matrix at each infinite place. -/
lemma maxCompact_fst_mem_maxCompactU (κ : maxCompact E t') (w : InfinitePlace E) :
    maxCompactInf κ w ∈ maxCompactU t' := (Subgroup.mem_prod.1 κ.property).1 w (Set.mem_univ w)

omit [WeilData E] in
/-- Let `x_B` be the vector that spans the isotropic line of the splitting `X` of `V'`, with
components `lineVector X w`, so that `conePoint X (κ, a)` is `κ⁻¹ x_B a`. A point `κ` of the
maximal compact subgroup of `U(V')` keeps lengths: at each infinite place `w`, the squared length
of `κ⁻¹ x_B a` is `‖a w‖ ^ 2` times that of `x_B`. -/
lemma sum_norm_sq_conePoint (κ : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ)
    (w : InfinitePlace E) : ∑ i : r', ‖conePoint X (κ, a) (w, i, ())‖ ^ 2 =
      ‖a.val w‖ ^ 2 * ∑ i : r', ‖lineVector X w i‖ ^ 2 := by
  let K : Matrix r' r' ℂ := ↑(maxCompactInf κ w)⁻¹
  let y : r' → ℂ := a.val w • lineVector X w
  have h_unitary : Kᴴ * K = 1 := by
    simpa [K] using mem_U.1 (inv_mem (maxCompact_fst_mem_maxCompactU κ w))
  have h_dot : star (K *ᵥ y) ⬝ᵥ K *ᵥ y = star y ⬝ᵥ y := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h_unitary, one_mulVec]
  calc ∑ i, ‖(K *ᵥ y) i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
        rwa [star_dotProduct_self_eq_sum, star_dotProduct_self_eq_sum, Complex.ofReal_inj] at h_dot
    _ = ‖a.val w‖ ^ 2 * ∑ i, ‖lineVector X w i‖ ^ 2 := by simp [y, Finset.mul_sum, mul_pow]

/-- Let `A` be an adapted splitting and `x_B = X.kAdelic` the adelic vector that spans the isotropic
line of `X`, with components `lineVector X w` at the infinite places. Here `realSlice A V'` sends a
vector for `(W', V')` to its value, a vector for `(W, V')`, at a given adelic vector of `V'` in the
mixed model attached to `A`. For `κ⁻¹ x_B a`, with `κ` replaced by its infinite component and `a`
extended by `0` at the finite places, this is the slice of that mixed model at the point
`conePoint X (κ, a)`, the coordinates of `κ⁻¹ x_B a` at the infinite places. -/
lemma realSlice_eq_slice_conePoint [IsBaseAdapted A] (κ : maxCompact E t')
    (a : (InfinitePlace E → ℂ)ˣ) :
    realSlice A V'
        (G.adeleMatrix ((maxCompactInf κ, 1) : G E t')⁻¹ * (((a.val, 0) : 𝔸 E) • X.kAdelic)) =
      (isAdapted_homSource A V').mixedModel.slice (conePoint X (κ, a)) := by
  rw [realSlice]
  congr with q
  simp [conePoint, matrixToVec, Matrix.mul_apply, mulVec, dotProduct, lineVector, Prod.fst_sum,
    G.adeleMatrix_fst]

omit [WeilData E] in
/-- A function `ρ` of `(κ, a)`, with `κ` in `maxCompact E t'`, that vanishes unless
`1 / 2 ≤ ‖a w‖ ^ 2 ≤ 2` at every infinite place `w`, has compact support. -/
lemma hasCompactSupport_of_norm_sq_mem_Icc {ρ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ}
    (hρ : ∀ (κ : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ), ρ (κ, a) ≠ 0 →
      ∀ w : InfinitePlace E, ‖a.val w‖ ^ 2 ∈ Set.Icc (2⁻¹ : ℝ) 2) :
    HasCompactSupport ρ := by
  let annulus : Set ℂ := {c | ‖c‖ ^ 2 ∈ Set.Icc (2⁻¹ : ℝ) 2}
  have h_annulus : IsCompact annulus :=
    (isCompact_closedBall 0 2).of_isClosed_subset (isClosed_Icc.preimage (by fun_prop))
      fun c hc ↦ mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg c, hc.2])
  have h_zero : 0 ∉ annulus := by norm_num [annulus]
  have h_units : Set.univ.pi (fun _ : InfinitePlace E ↦ annulus) ⊆ Set.range Units.val :=
    fun a ha ↦ Pi.isUnit_iff.2 fun w ↦ (ne_of_mem_of_not_mem (ha w trivial) h_zero).isUnit
  have h_compact : IsCompact (Units.val ⁻¹' Set.univ.pi fun _ : InfinitePlace E ↦ annulus) :=
    Units.isOpenEmbedding_val.isCompact_preimage' (isCompact_univ_pi fun _ ↦ h_annulus) h_units
  exact .of_support_subset_isCompact (isCompact_univ.prod h_compact)
    fun ⟨κ, a⟩ h_ne ↦ ⟨Set.mem_univ κ, fun w _ ↦ hρ κ a h_ne w⟩

/-- A real function `ρ` of the pairs `p = (κ, a)` has a positive Mellin transform if for all real
`z` the integral of `ρ (κ, a) |a| ^ z` converges and is positive. Here `|a|` is the module of the
idele that is `a` at the infinite places and `1` elsewhere. -/
structure HasPosMellinTransform (ρ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ) : Prop where
  /-- The integral of `ρ (κ, a) |a| ^ z` converges. -/
  integrable (z : ℝ) : Integrable (fun p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ ↦
    ρ p * ideleAbs (realIdele p.2) ^ z) (haar.prod haar)
  /-- The integral of `ρ (κ, a) |a| ^ z` is positive. -/
  integral_pos (z : ℝ) : 0 < ∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
    ρ p * ideleAbs (realIdele p.2) ^ z ∂haar.prod haar

omit [WeilData E] in
/-- Let `ρ` have a positive Mellin transform: for all real `z` the integral of `ρ (κ, a) |a| ^ z`
converges and is positive. Then `(κ, a) ↦ ρ (κ, a) |a| ^ (m / 2)` has one too: the factor shifts the
exponent by `m / 2`. -/
lemma HasPosMellinTransform.mul_sqrt_pow {ρ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ}
    (hρ : HasPosMellinTransform ρ) (m : ℕ) :
    HasPosMellinTransform fun p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ ↦
      ρ p * √(ideleAbs (realIdele p.2)) ^ m := by
  have h_shift (z : ℝ) (p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) :
      ρ p * √(ideleAbs (realIdele p.2)) ^ m * ideleAbs (realIdele p.2) ^ z =
        ρ p * ideleAbs (realIdele p.2) ^ (m / 2 + z : ℝ) := by
    rw [Real.rpow_add ideleAbs_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ideleAbs_pos.le,
      mul_assoc, one_div_mul_eq_div]
  exact ⟨fun z ↦ by simpa only [h_shift] using hρ.integrable (m / 2 + z),
    fun z ↦ by simpa only [h_shift] using hρ.integral_pos (m / 2 + z)⟩

omit [WeilData E] in
/-- Let `x_B` be the vector that spans the isotropic line of the splitting `X`, with components
`lineVector X w`, so that `conePoint X (κ, a)` is `κ⁻¹ x_B a` for `κ` in the maximal compact
subgroup `maxCompact E t'` of `U(V')`. Let `β ≥ 0` be continuous, non-zero at `x_B`, and zero unless
the squared length at each infinite place is within a factor `2` of that of `x_B`. Then for all real
`z` the integral of `β (κ⁻¹ x_B a) |a| ^ z` over the pairs `(κ, a)` converges and is positive. -/
lemma hasPosMellinTransform_comp_conePoint {β : (InfinitePlace E × r' × Unit → ℂ) → ℝ}
    (hβ : Continuous β) (hβ_nonneg : ∀ x : InfinitePlace E × r' × Unit → ℂ, 0 ≤ β x)
    (hβ_ne_zero : β (conePoint X 1) ≠ 0)
    (hβ_shell : ∀ x : InfinitePlace E × r' × Unit → ℂ, β x ≠ 0 → ∀ w : InfinitePlace E,
      ∑ i : r', ‖x (w, i, ())‖ ^ 2 ∈ Set.Icc (2⁻¹ * ∑ i : r', ‖lineVector X w i‖ ^ 2)
        (2 * ∑ i : r', ‖lineVector X w i‖ ^ 2)) :
    HasPosMellinTransform (β ∘ conePoint X) := by
  let ρ (z : ℝ) (p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) : ℝ :=
    β (conePoint X p) * ideleAbs (realIdele p.2) ^ z
  have hρ_cont (z : ℝ) : Continuous (ρ z) := (hβ.comp (continuous_conePoint X)).mul
    (continuous_ideleAbs_realIdele.snd'.rpow_const fun _ ↦ .inl ideleAbs_pos.ne')
  have hρ_supp (z : ℝ) : HasCompactSupport (ρ z) := by
    refine hasCompactSupport_of_norm_sq_mem_Icc fun κ a h_ne w ↦ ?_
    simpa only [sum_norm_sq_conePoint, Set.mem_Icc,
      mul_le_mul_iff_left₀ (sum_norm_sq_lineVector_pos X w)] using
      hβ_shell (conePoint X (κ, a)) (left_ne_zero_of_mul h_ne) w
  refine ⟨fun z ↦ (hρ_cont z).integrable_of_hasCompactSupport (hρ_supp z), fun z ↦ ?_⟩
  exact (hρ_cont z).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (hρ_supp z)
    (fun _ ↦ mul_nonneg (hβ_nonneg _) (Real.rpow_nonneg ideleAbs_pos.le z))
    (by simpa [ρ] using hβ_ne_zero)

omit [WeilData E] in
/-- Let the splitting `X` of `V'` define the isotropic line spanned by `x_B`, with components
`lineVector X w`, and write `conePoint X (κ, a) = κ⁻¹ x_B a` for `κ` in the maximal compact subgroup
of the unitary group `U(V')`. There are a smooth compactly supported function `β` and a smooth
family `k x` of real points of `U(V')` such that `ρ (κ, a) = β (κ⁻¹ x_B a)` has a positive Mellin
transform and, for `x = κ⁻¹ x_B a` with `β x ≠ 0`, the point `κ * k x` multiplies `x_B` by `a` at
each infinite place. -/
lemma exists_hasPosMellinTransform_mulVec_eq_smul :
    ∃ (β : (InfinitePlace E × r' × Unit → ℂ) → ℝ)
      (k : (InfinitePlace E × r' × Unit → ℂ) → GInf E t'),
      ContDiff ℝ ∞ β ∧
      HasCompactSupport β ∧
      (∀ w : InfinitePlace E,
        ContDiff ℝ ∞ fun x : InfinitePlace E × r' × Unit → ℂ ↦ (k x w : Matrix r' r' ℂ)) ∧
      HasPosMellinTransform (β ∘ conePoint X) ∧
      ∀ (κ : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ), β (conePoint X (κ, a)) ≠ 0 →
        ∀ w : InfinitePlace E,
          (↑(maxCompactInf κ w * k (conePoint X (κ, a)) w) : Matrix r' r' ℂ) *ᵥ lineVector X w =
            a.val w • lineVector X w := by
  -- Take the family place by place, and `β ≥ 0` supported where it carries `x_B` to `x` wherever
  -- `x` is isotropic and where the squared length at each place is within a factor `2` of that of
  -- `x_B`.
  let Carries (w : InfinitePlace E) (g : USign t') (y : r' → ℂ) : Prop :=
    star y ⬝ᵥ signMatrix t' *ᵥ y = 0 → (g : Matrix r' r' ℂ) *ᵥ lineVector X w = y
  have h_family (w : InfinitePlace E) : ∃ k : (r' → ℂ) → USign t',
      ContDiff ℝ ∞ (fun y ↦ (k y : Matrix r' r' ℂ)) ∧
        ∀ᶠ y in nhds (lineVector X w), Carries w (k y) y :=
    exists_contDiff_eventually_mulVec_eq (lineVector_ne_zero X w) (lineVector_isotropic X w)
  choose k hk h_near using h_family
  let x₀ (q : InfinitePlace E × r' × Unit) : ℂ := lineVector X q.1 q.2.1
  let col (w : InfinitePlace E) (x : InfinitePlace E × r' × Unit → ℂ) (i : r') : ℂ := x (w, i, ())
  let len (y : r' → ℂ) : ℝ := ∑ i, ‖y i‖ ^ 2
  let shell (w : InfinitePlace E) : Set ℝ :=
    Set.Icc (2⁻¹ * len (lineVector X w)) (2 * len (lineVector X w))
  have h_shell (w : InfinitePlace E) : ∀ᶠ y in nhds (lineVector X w), len y ∈ shell w :=
    have h_len : 0 < len (lineVector X w) := sum_norm_sq_lineVector_pos X w
    (by fun_prop : ContinuousAt len _) (Icc_mem_nhds (by linarith) (by linarith))
  let good : Set (InfinitePlace E × r' × Unit → ℂ) :=
    {x | ∀ w, Carries w (k w (col w x)) (col w x) ∧ len (col w x) ∈ shell w}
  have h_good : good ∈ nhds x₀ := Filter.eventually_all.2 fun w ↦
    (by fun_prop : ContinuousAt (col w) x₀).eventually ((h_near w).and (h_shell w))
  obtain ⟨β, hβ_good, hβ_supp, hβ, hβ_range, hβ_one⟩ :
      ∃ β : (InfinitePlace E × r' × Unit → ℂ) → ℝ, tsupport β ⊆ good ∧ HasCompactSupport β ∧
        ContDiff ℝ ∞ β ∧ Set.range β ⊆ Set.Icc 0 1 ∧ β x₀ = 1 :=
    exists_contDiff_tsupport_subset h_good
  have h_carry (x : InfinitePlace E × r' × Unit → ℂ) (hx : β x ≠ 0) (w : InfinitePlace E) :
      Carries w (k w (col w x)) (col w x) := (hβ_good (subset_closure hx) w).1
  have h_len (x : InfinitePlace E × r' × Unit → ℂ) (hx : β x ≠ 0) (w : InfinitePlace E) :
      len (col w x) ∈ shell w := (hβ_good (subset_closure hx) w).2
  have h_base : conePoint X 1 = x₀ := funext fun q ↦ by simp [conePoint, maxCompactInf, x₀]
  have h_mellin : HasPosMellinTransform (β ∘ conePoint X) :=
    hasPosMellinTransform_comp_conePoint X hβ.continuous (fun x ↦ (hβ_range ⟨x, rfl⟩).1)
      (by simp [h_base, hβ_one]) h_len
  refine ⟨β, fun x w ↦ k w (col w x), hβ, hβ_supp, fun w ↦ (hk w).comp (by fun_prop), h_mellin,
    fun κ a h_ne w ↦ ?_⟩
  -- The point `x = κ⁻¹ x_B a` is isotropic, so `k x` carries `x_B` to it.
  let κw : USign t' := maxCompactInf κ w
  let y : r' → ℂ := col w (conePoint X (κ, a))
  have hy : y = (↑κw⁻¹ : Matrix r' r' ℂ) *ᵥ a.val w • lineVector X w :=
    funext (conePoint_apply X κ a w)
  have h_back : (κw : Matrix r' r' ℂ) *ᵥ y = a.val w • lineVector X w := by
    rw [hy, mulVec_mulVec, Subgroup.coe_inv, Units.mul_inv, one_mulVec]
  have h_iso : star y ⬝ᵥ signMatrix t' *ᵥ y = 0 := by
    rw [← mem_U.1 κw.prop, ← mulVec_mulVec, ← mulVec_mulVec, ← star_mulVec_dotProduct, h_back]
    simp [mulVec_smul, lineVector_isotropic X w]
  have h_image : (k w y : Matrix r' r' ℂ) *ᵥ lineVector X w = y := h_carry _ h_ne w h_iso
  rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, h_image, h_back]

/-- Slices along an adapted splitting `A` can be prescribed: for `β` smooth of compact support, a
smooth family `k x` of real points of `U(V')` and a Schwartz vector `v` for `(W, V')`, some Schwartz
vector `v'` for `(W', V')` has the slice `β x • k x v` at every `x`. -/
lemma exists_slice_eq_smul_realPairWeil [IsBaseAdapted A] (γ : InfinitePlace E → ℤ)
    {β : (InfinitePlace E × r' × Unit → ℂ) → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβ_supp : HasCompactSupport β) {k : (InfinitePlace E × r' × Unit → ℂ) → GInf E t'}
    (hk : ∀ w : InfinitePlace E,
      ContDiff ℝ ∞ fun x : InfinitePlace E × r' × Unit → ℂ ↦ (k x w : Matrix r' r' ℂ))
    {v : PairFock E s t'} (hv : IsSchwartzVector v) :
    ∃ v' : PairFock E s' t', IsSchwartzVector v' ∧ ∀ x : InfinitePlace E × r' × Unit → ℂ,
      (isAdapted_homSource A V').mixedModel.slice x v' = β x • realPairWeil γ 0 (1, k x) v := by
  -- `realPairWeil` is `realWeil` times powers of the determinants, which are absorbed into `β`.
  have h_entry (w : InfinitePlace E) (i j : r') :
      ContDiff ℝ ∞ fun x ↦ (k x w : Matrix r' r' ℂ) i j := contDiff_pi.1 (contDiff_pi.1 (hk w) i) j
  have h_zpow (w : InfinitePlace E) :
      ContDiff ℝ ∞ fun x ↦ (k x w : Matrix r' r' ℂ).det ^ γ w := by
    have h_det : ContDiff ℝ ∞ fun x ↦ (k x w : Matrix r' r' ℂ).det := by
      simp only [det_apply]
      fun_prop
    cases γ w with
    | ofNat m => simpa using h_det.pow m
    | negSucc m =>
      simp only [zpow_negSucc]
      exact (h_det.pow (m + 1)).inv fun x ↦ pow_ne_zero _ (GeneralLinearGroup.det_ne_zero _)
  have h_scalar : ContDiff ℝ ∞ fun x ↦ β x • ∏ w, (k x w : Matrix r' r' ℂ).det ^ γ w :=
    hβ.smul (contDiff_prod fun w _ ↦ h_zpow w)
  have h_family : ContDiff ℝ ∞ fun x ↦ (pairHomInf ((1 : GInf E s), k x) :
      Matrix (InfinitePlace E × r' × n) (InfinitePlace E × r' × n) ℂ) := by
    refine contDiff_pi' fun ⟨w, i, a⟩ ↦ contDiff_pi' fun ⟨w', j, b⟩ ↦ ?_
    obtain rfl | h_ne := eq_or_ne w w'
    · simpa [pairHomInf, blockDiagonal_apply, pairHom, Matrix.one_apply] using
        (h_entry w i j).mul (contDiff_const (c := (1 : Matrix n n ℂ) a b))
    · simp [pairHomInf, blockDiagonal_apply, h_ne, contDiff_const]
  obtain ⟨v', hv', h_slice⟩ :=
    (isAdapted_homSource A V').mixedModel.exists_isSchwartzVector_slice_eq h_scalar
      hβ_supp.smul_right h_family hv
  exact ⟨v', hv', fun x ↦ by simp [h_slice, realPairWeil_apply_apply, mul_smul]⟩

/-- Let the splittings `A` and `X` be adapted and the rank of `W` even. There is a function `ρ` of
`(κ, a)` such that `ρ (κ, a) |a| ^ z` has a positive integral for all real `z`, with the following
property. Each Schwartz vector `v` for `(W, V)` has a Schwartz vector `v'` for `(W', V')` such that
the integrand `coneIntegrand A X μ true z v'` of the cone integral of `v'`, with weight `μ` and
exponent `z`, is at each `(κ, a)` the multiple `ρ (κ, a) |a| ^ z` of a translate of `v` by a real
point `h` of `U(V)`. -/
theorem exists_coneIntegrand_eq_smul [IsBaseAdapted A] [IsBaseAdapted X] (μ : InfinitePlace E → ℤ)
    (hn : 2 ∣ card n) :
    ∃ ρ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ,
      HasPosMellinTransform ρ ∧
      ∀ v : PairFock E s t, IsSchwartzVector v → ∃ v' : PairFock E s' t', IsSchwartzVector v' ∧
        ∀ (z : ℝ) (κ : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ), ∃ h : GInf E t,
          coneIntegrand A X μ true z v' (κ, a) =
            (ρ (κ, a) * ideleAbs (realIdele a) ^ z) •
              realPairWeil (targetWeight n μ) 0 (1, h) v := by
  -- Write `v` as the zero term of `vB` and prescribe the slices `β x • k x vB` of `v'`.
  let γ : InfinitePlace E → ℤ := targetWeight n μ
  obtain ⟨β, k, hβ, hβ_supp, hk, h_mellin, h_line⟩ := exists_hasPosMellinTransform_mulVec_eq_smul X
  refine ⟨fun p ↦ β (conePoint X p) * √(ideleAbs (realIdele p.2)) ^ card n,
    h_mellin.mul_sqrt_pow (card n), fun v hv ↦ ?_⟩
  obtain ⟨vB, hvB, rfl⟩ := exists_realTargetZeroTerm_eq (W := W) X hv
  obtain ⟨v', hv', h_slice⟩ := exists_slice_eq_smul_realPairWeil A γ hβ hβ_supp hk hvB
  refine ⟨v', hv', fun z κ a ↦ ?_⟩
  let κInf : GInf E t' := maxCompactInf κ
  let x : InfinitePlace E × r' × Unit → ℂ := conePoint X (κ, a)
  let N : ℝ := ideleAbs (realIdele a)
  let u (w : InfinitePlace E) : ℂ := a.val w / ‖a.val w‖
  have h_weight : targetWeight n' μ = fun w ↦ γ w + 1 := by grind [A.card_eq, card_unit]
  -- For `x = κ⁻¹ x_B a`, the line term is the zero term along `Hom(W, B)` of the slice of `κ v'`
  -- at `x_B a`, and this slice is `β x • κ k x vB`.
  have h_term : lineTermReal A X true a (realPairWeil (fun w ↦ γ w + 1) 0 (1, κInf) v') =
      β x • realTargetZeroTerm W X (realPairWeil γ 0 (1, κInf * k x) vB) := by
    rw [lineTermReal_true_eq_realTargetZeroTerm, realSlice_realPairWeil,
      realSlice_eq_slice_conePoint,
      h_slice]
    simp only [ContinuousLinearMap.map_smul_of_tower, rep_apply_apply, Prod.mk_mul_mk, one_mul, x]
  rw [coneIntegrand, h_weight, h_term]
  by_cases h_zero : β x = 0
  · exact ⟨1, by simp [x, h_zero]⟩
  -- The point `κ k x` multiplies `x_B` by `a`, so under the zero term it acts through `U(V)`, with
  -- a power of `|a|` and a phase that cancels the one in the integrand.
  obtain ⟨h, h_levi⟩ : ∃ h : GInf E t, ∀ v : PairFock E s t',
      realTargetZeroTerm W X (realPairWeil γ 0 (1, κInf * k x) v) =
        ((∏ w, u w ^ (-2 * μ w)) * √N ^ card n) •
          realPairWeil γ 0 (1, h) (realTargetZeroTerm W X v) :=
    exists_realTargetZeroTerm_realPairWeil X hn μ (h_line κ a h_zero)
  have h_phase : (∏ w, u w ^ (2 * μ w)) * ∏ w, u w ^ (-2 * μ w) = 1 := by
    simp [u, Finset.prod_ne_zero_iff, zpow_ne_zero, piUnits_val_apply_ne_zero]
  have h_scalar : (∏ w, u w ^ (2 * μ w)) * (N ^ z : ℝ) * β x *
      ((∏ w, u w ^ (-2 * μ w)) * √N ^ card n) = (β x * √N ^ card n * N ^ z : ℝ) := by
    push_cast
    linear_combination (N ^ z : ℝ) * β x * √N ^ card n * h_phase
  exact ⟨h, by rw [h_levi, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, h_scalar]⟩

/-- The theta integral `thetaLarge W V 𝔠 v Φ`, a function of a point `g` of `U(W)`, is the integral
over `[U(V)]` for the datum with real part `v` and component `Φ` at the ramified places of `𝔠`. It
does not change when a real point `h` of `U(V)` acts on `v` by the Weil representation twisted by
`det ^ targetWeight n μ`, where `targetWeight n μ w = ⌊#n / 2⌋ - μ w`. Here `𝔠` is a split tame
character: a tamely ramified character of weight `μ`, with all `μ w > 0`, of the norm-one adeles,
whose non-empty set `𝔠.ramifiedPlaces` of ramified places contains no conjugate of one of its
places, so that these places are split. `Φ` is a function on the matrices over the product of the
completions at these places. -/
lemma thetaLarge_realPairWeil (μ : InfinitePlace E → ℤ) (𝔠 : SplitTameChar E μ) (h : GInf E t)
    (v : PairFock E s t) (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ) (g : G E s) :
    thetaLarge W V 𝔠 (realPairWeil (targetWeight n μ) 0 (1, h) v) Φ g = thetaLarge W V 𝔠 v Φ g := by
  let a : AutChar E := rankTwist 𝔠.character⁻¹ n
  let f : 𝒮 (W.hom V) := localDatum W V v Φ 𝔠.readsAt
  have h_move : thetaIntegral W V a a (pairWeil W V a a (1, h, 1) f) g =
      thetaIntegral W V a a f (g * 1) := thetaIntegral_pairWeil (1, h, 1) g
  simpa +unfoldPartialApp only [pairWeil_integrated_right, mul_one, thetaLarge, localDatum, a, f,
    targetWeight, Pi.neg_apply, sub_eq_add_neg] using h_move

/-- Let `A` and `X` be adapted splittings `W' = W ⊕ H` and `V' = V ⊕ H` with `H` a hyperbolic plane,
let the rank of `W` be even, and let `σ` identify `b ⊕ r` with the index set of `W`. There is a
positive analytic function `B` on the real line such that each Schwartz vector `v` for `(W, V)` has
a Schwartz vector `v'` for `(W', V')` with this property: for all `z > 0`, the theta integrals over
`[U(V)]` of `cone A X μ z v'` are `B z` times those of `v`. This holds at every adelic point `g` of
`U(W)`, for every character `𝔠` of weight `μ` (all `μ w > 0`) of the norm-one adeles that is tamely
ramified exactly at a non-empty set of split places, containing no place together with its
conjugate, and for every standard datum `stdRowDatum σ 𝔠.semilocalChar y` at these places. -/
theorem exists_thetaLarge_cone_eq_mul [IsBaseAdapted A] [IsBaseAdapted X]
    (μ : InfinitePlace E → ℤ) {b : Type} [Fintype b] [DecidableEq b] (σ : b ⊕ r ≃ n)
    (hn : 2 ∣ card n) :
    ∃ B : ℝ → ℝ, (∀ z : ℝ, 0 < B z) ∧ AnalyticOnNhd ℝ (fun z : ℝ ↦ (B z : ℂ)) Set.univ ∧
      ∀ v : PairFock E s t, IsSchwartzVector v → ∃ v' : PairFock E s' t', IsSchwartzVector v' ∧
        ∀ z > (0 : ℝ), ∀ (𝔠 : SplitTameChar E μ) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
          (g : G E s),
          thetaLarge W V 𝔠 (cone A X μ z v') (stdRowDatum σ 𝔠.semilocalChar y) g =
            B z * thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g := by
  obtain ⟨ρ, hρ, h_image⟩ := exists_coneIntegrand_eq_smul A X μ hn
  refine ⟨fun z ↦ ∫ p, ρ p * ideleAbs (realIdele p.2) ^ z ∂haar.prod haar, hρ.integral_pos,
    fun z _ ↦ ?_, fun v hv ↦ ?_⟩
  · -- A Mellin transform that converges for every exponent is analytic.
    have h_complex (x : ℝ) : Integrable
        (fun p ↦ (ρ p : ℂ) * (ideleAbs (realIdele p.2) ^ x : ℝ)) (haar.prod haar) :=
      mod_cast (hρ.integrable x).ofReal (𝕜 := ℂ)
    obtain ⟨-, -, h_strip⟩ := analyticOnNhd_integral_mul_rpow (fun _ ↦ ideleAbs_pos)
      (continuous_ideleAbs_realIdele.measurable.comp measurable_snd)
      (h_complex (z - 1)).hasFiniteIntegral (h_complex (z + 1))
    simpa only [← integral_complex_ofReal, Complex.ofReal_mul] using h_strip z (by simp)
  -- Exchange the cone integral with the integral over `[U(V)]`, which takes the same value at
  -- `v` and at its translates.
  obtain ⟨v', hv', h_integrand⟩ := h_image v hv
  refine ⟨v', hv', fun z hz 𝔠 y g ↦ ?_⟩
  let Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ := stdRowDatum σ 𝔠.semilocalChar y
  have h_inner (p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) :
      ∫ h, coneKernel 𝔠 A X σ v' y g true z (h, p) ∂V.quotMeasure =
        (ρ p * ideleAbs (realIdele p.2) ^ z) • thetaLarge W V 𝔠 v Φ g := by
    obtain ⟨h, h_eq⟩ : ∃ h : GInf E t, coneIntegrand A X μ true z v' p =
        (ρ p * ideleAbs (realIdele p.2) ^ z) • realPairWeil (targetWeight n μ) 0 (1, h) v :=
      h_integrand z p.1 p.2
    simp only [coneKernel, h_eq, ContinuousLinearMap.map_smul_of_tower, integral_smul,
      integral_stdKernelForm, thetaLarge_realPairWeil, Φ]
  calc _ = ∫ p, coneKernel 𝔠 A X σ v' y g true z p ∂V.quotMeasure.prod (haar.prod haar) :=
      (integral_coneKernel A X y g true hv' hz).symm
    _ = ∫ p, (ρ p * ideleAbs (realIdele p.2) ^ z) • thetaLarge W V 𝔠 v Φ g ∂haar.prod haar := by
      rw [integral_prod_symm _ (integrable_coneKernel A X y g true hv' hz), funext h_inner]
    _ = (∫ p, ρ p * ideleAbs (realIdele p.2) ^ z ∂haar.prod haar : ℝ) * thetaLarge W V 𝔠 v Φ g := by
      rw [integral_smul_const, Complex.real_smul]

/-- Let the splittings `A` and `X` be adapted, the rank of `W` even and `0 < z`, and let `σ`
identify `b ⊕ r` with the index set of `W`. Each Schwartz vector `v` for `(W, V)` has a Schwartz
vector `v'` for `(W', V')` such that the cone integral `cone A X μ z v'` and `v` have the same theta
integrals over `[U(V)]`, at every adelic point `g` of `U(W)`. This holds for every split tame
character `𝔠` of weight `μ`, that is a character of the norm-one adeles, tamely ramified exactly at
a non-empty set of split places that contains no place together with its conjugate, and for every
standard datum `stdRowDatum σ 𝔠.semilocalChar y` at these places: the function that sends `x` to
`𝔠.semilocalChar⁻¹` of the determinant of the matrix with rows `y` and `x`, ordered by `σ`, if that
matrix is integrally invertible, and to zero otherwise. -/
theorem exists_thetaLarge_cone_eq [IsBaseAdapted A] [IsBaseAdapted X] (μ : InfinitePlace E → ℤ)
    {b : Type} [Fintype b] [DecidableEq b] (σ : b ⊕ r ≃ n) (hn : 2 ∣ card n) {z : ℝ} (hz : 0 < z)
    {v : PairFock E s t} (hv : IsSchwartzVector v) :
    ∃ v' : PairFock E s' t', IsSchwartzVector v' ∧
      ∀ (𝔠 : SplitTameChar E μ) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s),
        thetaLarge W V 𝔠 (cone A X μ z v') (stdRowDatum σ 𝔠.semilocalChar y) g =
          thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g := by
  -- Apply `exists_thetaLarge_cone_eq_mul` to `(B z)⁻¹ • v`.
  obtain ⟨B, hB, -, h_image⟩ := exists_thetaLarge_cone_eq_mul A X μ σ hn
  have hB_ne : (B z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hB z).ne'
  have h_schwartz : IsSchwartzVector ((B z : ℂ)⁻¹ • v) := fun N ↦ by
    simpa only [fockMoment_smul] using ENNReal.mul_ne_top enorm_ne_top (hv N)
  obtain ⟨v', hv', h_cone⟩ := h_image ((B z : ℂ)⁻¹ • v) h_schwartz
  refine ⟨v', hv', fun 𝔠 y g ↦ ?_⟩
  calc _ = B z * thetaLarge W V 𝔠 ((B z : ℂ)⁻¹ • v) (stdRowDatum σ 𝔠.semilocalChar y) g :=
         h_cone z hz 𝔠 y g
    _ = thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g := by
      simp only [← integral_stdKernelForm, map_smul, smul_eq_mul, integral_const_mul,
        mul_inv_cancel_left₀ hB_ne]

end New.Exchange

end

end GrhPort6

-- New.Determinant.Exchange.RemovingPlanes
section GrhPort7

/-!
# Change of point and sign, and descent of the exchange identity by removing hyperbolic planes

This file records how forms and theta integrals behave under passage to opposite signs and under
change of point. It also descends the exchange identity `New.Exchange.RowColExchangeIdentity`
between theta integrals from a pair of large spaces to the pair with hyperbolic planes removed. For
any number of planes there is a space with an adapted splitting over a given space `W`.

## Main definitions and results

* `New.Exchange.isForm_neg_iff_and_integral_neg`: passing to the opposite signs (`G.neg`, the
  identity on matrices) preserves forms of a given type and integrals over the quotient, if it
  matches the rational points of the two spaces.
* `New.Exchange.exists_thetaLarge_thetaSmall_eq_circle_mul`: triples of spaces with the same signs
  have the same integrals `thetaLarge` and `thetaSmall`, up to one translation and numbers of
  modulus one.
* `New.Exchange.RowColExchangeIdentity.cone`: the identity descends along one plane of adapted
  splittings, to the cone integral of the real vector, if `rk W` is even and `rk V ≥ rk W / 2`;
  `New.Exchange.RowColExchangeIdentity.dualCone` is the case `rk V < rk W / 2`, on the other side of
  Poisson's formula.
* `New.Exchange.exists_rowColExchangeIdentity_removing_planes`: the identity descends along the
  planes of an adapted splitting, if `rk W` is even and `V'` has as many more negative signs than
  `V` as planes.

Notions from other files:
* `New.Exchange.RowColExchangeIdentity W V U μ σ x y ℓ`: the real vectors `x`, `y` are Schwartz
  vectors (all their weighted norms are finite), and for every tame character `𝔠` of weight `μ` the
  theta integrals `thetaLarge` over `[U(V)]` and `thetaSmall` over `[U(U)]` are proportional on
  standard data, with a factor `c` such that `D |c| ^ 2` is
  `lValueProdInt 𝔠 (rk V - rk W / 2) * ℓ 𝔠` for a constant `D` that does not depend on `𝔠`. The
  bijection `σ : b ⊕ r ≃ n` of the index sets of `U`, `V`, `W` orders the rows of the standard data.
* `New.Space.Splitting`: a decomposition V = (lE^p ⊕ kE^p) ⊥ iV₀ over E: isotropic frames l, k with
  l*Jk = 1, an isometry i from V₀ orthogonal to both, and rk V = rk V₀ + 2p.
* `New.Exchange.realSlice A U x`: the slice at `x` of a real vector for `(W', U)` in the mixed model
  of the splitting `A` of `W'` over `W`, a real vector for `(W, U)`; at `x = 0` it is the zero term.
* `New.stdColDatum χ z`: the standard datum `y ↦ χ⁻¹(det (z y))`, supported on the integral `y` for
  which this determinant is a unit.

## Relation to the literature

See `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

namespace New.Exchange

/-! ## Forms and theta integrals under change of point and sign -/

section ChangeOfSpace

open Matrix MeasureTheory Space G

variable {E : Type} [Field E] [CMType E] {n a : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] {s : n → ℤˣ} {t : a → ℤˣ}

attribute [mk_iff] IsForm Space.IsAutomorphic

/-- `G.neg` carries the rational points of `W` onto those of the opposite space `W.neg`, whose point
is a scalar multiple of that of `W`. -/
lemma neg_mem_neg_Gamma_iff [WeilData E]
    (W : Space E n s) (g : G E s) : G.neg g ∈ W.neg.Γ ↔ g ∈ W.Γ := by
  simp [Space.neg, Space.mem_Gamma_iff_range]

/-- Let `W` and `S` be Hermitian spaces with opposite signs `s`, `-s`, and let `G.neg` carry the
rational points `W.Γ` onto `S.Γ`. Let `typeKernel l s` be the product over the infinite places `w`
of the discrete series kernels with doubled parameters `l w`. Then `F` is a form of type
`typeKernel l (-s)` on `S` if and only if its pull-back along `G.neg` is a form of type
`typeKernel l s` on `W`, and integrals over the two quotients agree under this pull-back. -/
lemma isForm_neg_iff_and_integral_neg (W : Space E n s) (S : Space E n (-s))
    (hΓ : ∀ g : G E s, G.neg g ∈ S.Γ ↔ g ∈ W.Γ) :
    -- (a) forms correspond under `G.neg`
    (∀ (l : NumberField.InfinitePlace E → n → ℤ) (F : G E (-s) → ℂ),
      W.IsForm (typeKernel l s) (fun g : G E s ↦ F (G.neg g)) ↔ S.IsForm (typeKernel l (-s)) F) ∧
    -- (b) so do the measures on the quotients
    ∀ F : G E (-s) → ℂ,
      ∫ g : G E (-s), F g ∂S.quotMeasure = ∫ g : G E s, F (G.neg g) ∂W.quotMeasure := by
  -- `U (signMatrix (-s))` is the same subgroup as `U (signMatrix s)`, with the same Haar measure.
  have h_group : U (signMatrix s : Matrix n n ℂ) = U (signMatrix (-s)) := by simp [U]
  -- This is stated for any proof `h_mem` that the subgroups agree, as that proof changes below.
  have h_haar (h_mem : ∀ g : GL n ℂ, g ∈ U (signMatrix s) ↔ g ∈ U (signMatrix (-s))) :
      MeasurePreserving (Equiv.subtypeEquivRight h_mem : USign s ≃ USign (-s)) :=
    measurePreserving_haarU 1 1 (-1) _ (by simp) (by simp)
  -- Both claims hold by definition once the subgroup and its measure are identified. To see this,
  -- unfold the notions that mention `s` until it enters only through these two and the relation
  -- `s i = s j`, which is the same for `-s`. Some occurrences are in types, so `delta` is used.
  simp_rw [isForm_iff, isAutomorphic_iff, quotMeasure]
  generalize W.Γ = Γ' at *
  delta HasLevel realConv typeKernel dsKernel formalDegree dsCoeff blockDiagPart flenstedJensen
    kTypeNormSq lowestKType haarK maxCompactU G.neg USign G GInf measureSpaceU at *
  simp_rw [Pi.neg_apply, neg_inj]
  -- The group occurs in types, so it is made a variable `H` (with the instance proofs about it)
  -- before it is replaced by the group for `-s`; then `G.neg` is the identity.
  generalize_proofs at *
  generalize U (signMatrix s) = H, haarU (signMatrix s) = μ' at *
  subst h_group
  obtain rfl : S.Γ = Γ' := Subgroup.ext hΓ
  obtain rfl : μ' = haarU (signMatrix (-s)) := Measure.map_id.symm.trans (h_haar (by simp)).map_eq
  exact ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl⟩

/-- Let the points `W.x`, `W₁.x` differ by a rational matrix `c` on the left and an adelic unitary
element `k` on the right, and likewise those of `V` and `V₁` by `c'` and `k'`. Then the rational
vectors (`ratVectors`) of the space `W.hom V` of `a × n` matrices are rational for `W₁`, `V₁` with
their points multiplied on the right by `k`, `k'` (`Space.move`). -/
lemma mem_ratVectors_hom_move {W W₁ : Space E n s} {V V₁ : Space E a t}
    {c : GL n E} {k : G E s} {c' : GL a E} {k' : G E t}
    (hk : W.x = (c.map toAdele)⁻¹ * W₁.x * k.toUnitary)
    (hk' : V.x = (c'.map toAdele)⁻¹ * V₁.x * k'.toUnitary)
    {y : a × n → 𝔸 E} (hy : y ∈ (W.hom V).ratVectors) :
    y ∈ ((W₁.move k).hom (V₁.move k')).ratVectors := by
  obtain ⟨x, hx⟩ : ∃ x : Matrix a n E, x.map toAdele = V.x.val * vecToMatrix y * W.x⁻¹.val :=
    mem_ratVectors_hom.1 hy
  -- The rational matrix `x` goes to `c' x c⁻¹`.
  refine mem_ratVectors_hom.2 ⟨c'.val * x * c⁻¹.val, ?_⟩
  calc (c'.val * x * c⁻¹.val).map toAdele
    _ = (c'.map toAdele).val * x.map toAdele * (c.map toAdele)⁻¹.val := by
      rw [Matrix.map_mul, Matrix.map_mul, ← map_inv]
      rfl
    _ = (V₁.move k').x.val * vecToMatrix y * (W₁.move k).x⁻¹.val := by
      simp only [hx, hk, hk', move, _root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc,
        ← (c'.map toAdele).val.mul_assoc, Units.mul_inv, Matrix.mul_one, Matrix.one_mul]

variable [WeilData E]

/-- Let the points of `W` and `W₁` differ by a rational matrix `c` on the left and by `k` in the
adelic unitary group on the right, and let `V`, `V₁` have the same signs. Let the semilocal field
`F` be read off from the finite adeles at the places `A` by `π` (`ReadsAt`). For any characters `α`,
`β`, consider the datum with real part `v`, the function `Φ` of the components in `F`, and the
vacuum at the other places. Its theta integral for `(W, V)` at `g` is `u` times that for `(W₁, V₁)`
at `k * g`, where `u` has modulus one and does not depend on `v`, `Φ`, `g`. -/
lemma exists_circle_thetaIntegral_localDatum_eq_mul (W W₁ : Space E n s) (V V₁ : Space E a t)
    (c : GL n E) (k : G E s) (hk : W.x = (c.map toAdele)⁻¹ * W₁.x * k.toUnitary) (α β : AutChar E)
    {F : Type} [SemilocalField F] {A : Set (FinPlace E)} {π : 𝔸f E →+* F} (hπ : ReadsAt A π) :
    ∃ u : Circle, ∀ (v : PairFock E s t) (Φ : Matrix a n F → ℂ) (g : G E s),
      thetaIntegral W V α β (localDatum W V v Φ hπ) g =
        u * thetaIntegral W₁ V₁ α β (localDatum W₁ V₁ v Φ hπ) (k * g) := by
  -- Landherr's theorem gives `c'`, `k'` that move `V₁` to `V`. Left translation by `(k, k')`
  -- carries the theta kernel of `(W, V)` to that of `(W₁, V₁)`, up to the value
  -- `β (det k) / α (det k')` of the characters.
  obtain ⟨c', k', hc', hk', emb_conj⟩ :
      ∃ (c' : GL a E) (k' : G E t) (hc' : c'.valᴴ * V₁.J * c'.val = V.J),
        V.x = (c'.map toAdele)⁻¹ * V₁.x * k'.toUnitary ∧
        ∀ γ : U V.J, V₁.ratEmbed (U.conj c' hc' γ) = k' * V.ratEmbed γ * k'⁻¹ :=
    V₁.exists_x_eq_and_ratEmbed_conj_eq V
  -- A space enters `θ` only through its rational vectors.
  have θ_eq (f : 𝒮 ((W₁.move k).hom (V₁.move k'))) :
      (W.hom V).θ f = ((W₁.move k).hom (V₁.move k')).θ f := by
    simpa using theta_eq_theta_omega (g := 1)
      (fun y hy ↦ by simpa using mem_ratVectors_hom_move hk hk' hy) f
  let u : Circle := β.val k.det / α.val k'.det
  refine ⟨u, fun v Φ g ↦ ?_⟩
  let kernel₁ (h : G E t) : ℂ := pairTheta W₁ V₁ α β (localDatum W₁ V₁ v Φ hπ) (k * g, h)
  -- The datum and the Weil representation depend on the spaces only through their signs.
  have h_datum : localDatum W V v Φ hπ = localDatum W₁ V₁ v Φ hπ := by
    delta localDatum schrodingerOp
    rfl
  have kernel_eq (h : G E t) :
      pairTheta W V α β (localDatum W V v Φ hπ) (g, h) = u * kernel₁ (k' * h) :=
    calc pairTheta W V α β (localDatum W V v Φ hπ) (g, h)
      _ = pairTheta (W₁.move k) (V₁.move k') α β (localDatum W₁ V₁ v Φ hπ) (g, h) := by
        rw [h_datum]
        exact θ_eq (pairWeil W V α β (g, h) (localDatum W₁ V₁ v Φ hπ))
      _ = u * kernel₁ (k' * h) := by rw [pairTheta_move, Circle.coe_div, div_eq_mul_inv]
  -- Translation by `k'` identifies the quotients by `V.Γ` and by `V₁.Γ = k' V.Γ k'⁻¹`.
  have Γ_conj (γ : G E t) : γ ∈ V.Γ ↔ MulAut.conj k' γ ∈ V₁.Γ := by
    simp [Γ, reindex_equiv (U.conj _ hc'), emb_conj]
  have kernel₁_inv (γ : V₁.Γ) (h : G E t) : kernel₁ (γ • h) = kernel₁ h :=
    (pairThetaKer W₁ V₁ α β).swap.theta_rat_mul γ γ.property h
  have same_distrib : ProbabilityTheory.IdentDistrib (fun h : G E t ↦ kernel₁ (k' * h)) kernel₁
      V.quotMeasure V₁.quotMeasure :=
    identDistrib_orbitMeasure_comp (measurePreserving_count ((MulAut.conj k').subtypeEquiv Γ_conj))
      (measurePreserving_mul_left _ k') (by simp [Subgroup.smul_def, mul_assoc]) kernel₁_inv
  calc thetaIntegral W V α β (localDatum W V v Φ hπ) g
    _ = ∫ h, u * kernel₁ (k' * h) ∂V.quotMeasure := by
      unfold thetaIntegral
      exact congrArg (fun F : G E t → ℂ ↦ ∫ h, F h ∂V.quotMeasure) (funext kernel_eq)
    _ = u * thetaIntegral W₁ V₁ α β (localDatum W₁ V₁ v Φ hπ) (k * g) := by
      rw [integral_const_mul, same_distrib.integral_eq]
      rfl

/-- Let the points of `W` and `W₁` differ by a rational matrix `c` on the left and `k` in the adelic
unitary group on the right, and let `V`, `V₁` have the same signs. Let `𝔠` be a character of
`[U(1)]` of weight `μ` at the infinite places, tamely ramified at a finite set `𝔠.ramifiedPlaces`
of split places. For a vector `v` of the Fock space and a function `Φ` of matrices over the product
`LocProd` of the completions at these places, `thetaLarge W V 𝔠 v Φ` is the theta integral over
`[U(V)]` of the datum that is `v` at the infinite places, `Φ` at the ramified places and the vacuum
elsewhere. Its value at `g` is `u` times the value for `(W₁, V₁)` at `k * g`, where `u` has modulus
one and does not depend on `v`, `Φ`, `g`. -/
lemma exists_thetaLarge_eq_mul_thetaLarge (W W₁ : Space E n s) (V V₁ : Space E a t)
    (c : GL n E) (k : G E s) (hk : W.x = (c.map toAdele)⁻¹ * W₁.x * k.toUnitary)
    {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) :
    ∃ u : Circle, ∀ (v : PairFock E s t) (Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (g : G E s),
      thetaLarge W V 𝔠 v Φ g = u * thetaLarge W₁ V₁ 𝔠 v Φ (k * g) :=
  exists_circle_thetaIntegral_localDatum_eq_mul W W₁ V V₁ c k hk (rankTwist 𝔠.character⁻¹ n)
    (rankTwist 𝔠.character⁻¹ n) 𝔠.readsAt

/-- Let `W, W₁`, `V, V₁` and `V', V'₁` be pairs of Hermitian spaces with the same signs. For a split
tame character `𝔠` there are two theta integrals on the adelic unitary group `G E s` of `W`, of data
with real part a vector of the Fock space `PairFock`, a given function at `𝔠.ramifiedPlaces` and the
vacuum at other places. There is a point `γ` of `G E s`, depending on the spaces only, such that for
every `𝔠` the integrals `thetaLarge` for `(W₁, V₁)` and `thetaSmall` for `(W₁, V'₁)` at `g` are, up
to numbers of modulus one, those for `(W, V)` and `(W, V')` at `γ * g`. -/
theorem exists_thetaLarge_thetaSmall_eq_circle_mul (W W₁ : Space E n s) (V V₁ : Space E a t)
    {b : Type} [Fintype b] [DecidableEq b] {t' : b → ℤˣ} (V' V'₁ : Space E b t') :
    ∃ γ : G E s, ∀ {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ),
      (∃ u : Circle, ∀ (v : PairFock E s t) (Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ)
        (g : G E s),
        thetaLarge W₁ V₁ 𝔠 v Φ g = u * thetaLarge W V 𝔠 v Φ (γ * g)) ∧
      ∃ u' : Circle, ∀ (v' : PairFock E s t') (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ)
        (g : G E s),
        thetaSmall W₁ V'₁ 𝔠 v' Ψ g = u' * thetaSmall W V' 𝔠 v' Ψ (γ * g) := by
  -- Landherr's theorem moves the point of `W` to that of `W₁`; then both integrals are cases of
  -- `exists_circle_thetaIntegral_localDatum_eq_mul`.
  obtain ⟨c, γ, -, hγ, -⟩ := W.exists_x_eq_and_ratEmbed_conj_eq W₁
  refine ⟨γ, fun 𝔠 ↦ ⟨exists_thetaLarge_eq_mul_thetaLarge W₁ W V₁ V c γ hγ 𝔠, ?_⟩⟩
  exact (exists_circle_thetaIntegral_localDatum_eq_mul W₁ W V'₁ V' c γ hγ (rankTwist 𝔠.character n)
    (WeilData.upsilonU1 ^ Fintype.card b) 𝔠.readsAt.star).imp
      fun u' h_move v' Ψ g ↦ h_move v' (fun y ↦ Ψ yᵀ) g

end ChangeOfSpace

/-!
## Descent of the exchange identity along hyperbolic planes

The identity passes from `(W ⊕ H, V ⊕ H, U)` to `(W, V, U)` by taking constant terms along the new
isotropic line. On the side of `U` only the zero vector contributes
(`integral_thetaSmall_lineRadical_eq_mul_thetaSmall`); on the side of `V ⊕ H` the constant term is a
cone integral. Throughout, `New.Exchange.realSlice A U 0` gives the zero term along `A` of real
data.
-/

section RemovingPlanes

open Matrix Fintype Space Splitting Fock MeasureTheory MixedModel

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' p b : Type} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r']
  [DecidableEq r'] [Fintype p] [DecidableEq p] [Fintype b] [DecidableEq b] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {u : b → ℤˣ} {W : Space E n s} {W' : Space E n' s'}

variable (p W) in
/-- Let the signs `t` have the rank and the number of minus signs (`negCount`) of `W` plus `card p`
hyperbolic planes. Then there is a space `W'` with signs `t` and a splitting of `W'` over `W` with
frames indexed by `p` that is adapted (orthonormal at the infinite places, integral at the finite
places). -/
lemma exists_isBaseAdapted (t : r → ℤˣ) (h_rank : card r = card n + 2 * card p)
    (h_neg : negCount t = card p + negCount s) :
    ∃ (W' : Space E r t) (A : W'.Splitting W p), IsBaseAdapted A := by
  -- Relabel `hyperbolicSum p W` along a bijection of index sets that matches the signs.
  obtain ⟨ε, hε⟩ : ∃ ε : r ≃ (p ⊕ p) ⊕ n, (hyperbolicSigns p ⊕ᵥ s) ∘ ε = t :=
    exists_equiv_comp_eq_of_negCount_eq (by simpa +arith)
      (by simpa [negCount_sumElim, negCount_one_and_neg_one])
  let W' : Space E r t := (hyperbolicSum p W).reindex ε.symm hε
  let A : W'.Splitting W p := splittingOfGram (submatrix 1 ε id) (by simp [W']) h_rank
  -- The frame of `A` is that of `removePlanes` with the rows permuted.
  refine ⟨W', A,
    ⟨.of_eq_submatrix_mul .one ε.symm (IsBaseAdapted.isOrthoIntegral (D := removePlanes p W)) ?_⟩⟩
  simp [W', A, ← ext_iff, Matrix.mul_apply, lAdelic, kAdelic, iAdelic, Space.ratMap, removePlanes,
    splittingOfGram, Space.reindex, val_reindexGL_apply, reindex_equiv ε.symm, Matrix.one_apply]

/-- Let `A`, `B` be adapted splittings of `W'` over `W`, and suppose that (`hBA`) the isotropic
frame `B.k` consists of the columns `e` of `A.k` and the inclusions `B.i`, `A.i` of `W` are equal.
Then `A`, `B` have the same zero term (`realSlice` at `0`) on real vectors for `(W', U)`. -/
lemma realSlice_zero_congr (U : Space E b u) (A : W'.Splitting W p) [IsBaseAdapted A]
    {B : W'.Splitting W r} {e : r → p} (hBA : B.k = A.k.submatrix id e ∧ B.i = A.i)
    [IsBaseAdapted B] :
    realSlice A U 0 = realSlice B U 0 := by
  -- The columns of `B.k` are columns of the isotropic frame `A.k`, so `B.k` is orthogonal to `A.k`.
  obtain ⟨h_frame, h_incl⟩ := hBA
  have h_orth : B.kᴴ * W'.J * A.k = 0 := by
    rw [h_frame]
    exact congrArg (·.submatrix e id) A.gram_kk
  simp [realSlice, matrixToVec_zero, ← Pi.zero_def, IsAdapted.mixedModel,
    A.zeroTerm_homSource_congr U h_orth h_incl]

/-- Let `A` split `card p` hyperbolic planes off `W'`, with complement `W`, and let `B` split
`card r` planes off `W`, with complement `V'`, both adapted. For a vector `y` of the Fock space of
`(W', U)`, the zero term along the composite splitting is the zero term along `B` of its zero term
along `A`. -/
lemma realSlice_zero_comp (U : Space E b u) (V' : Space E r' t') (A : W'.Splitting W p)
    (B : W.Splitting V' r) [IsBaseAdapted A] [IsBaseAdapted B] (y : PairFock E s' u) :
    realSlice (A.comp B) U 0 y = realSlice B U 0 (realSlice A U 0 y) := by
  -- Compare the adelic data with these real parts; for adelic data zero terms compose.
  refine eq_of_integrated_zeroTerm_eq (isAdapted_homSource (A.comp B) U) fun f ↦
    (zeroTerm_integrated (isAdapted_homSource (A.comp B) U) y f).symm.trans ?_
  -- The zero term of a datum with the vacuum as real part has the vacuum as real part.
  have h_vac : (A.homSource U).zeroTerm ((W'.hom U).projReal f) =
      (W.hom U).projReal ((A.homSource U).zeroTerm ((W'.hom U).projReal f)) := by
    simpa [slice_vac] using zeroTerm_integrated (isAdapted_homSource A U) Fock.vacVector f
  rw [zeroTerm_homSource_comp, zeroTerm_homSource_comp,
    zeroTerm_integrated (isAdapted_homSource A U), zeroTerm_integrated (isAdapted_homSource B U),
    ← h_vac]
  simp only [realSlice, matrixToVec_zero, Pi.zero_apply, Prod.fst_zero, ← Pi.zero_def]

section OnePlane

omit [WeilData E] in
/-- Let `A` split a hyperbolic plane off `W'`, with complement `W`, and let `dualI` be the matrix of
the projection to `W` in the frame of `A` read at the ramified places `𝔠.ramifiedPlaces` of `𝔠`
(`adaptedFrame`). For an integral matrix `z` at these places the function equal to
`𝔠.semilocalChar⁻¹(det (z dualI wᵀ))` at integral `w` with this determinant a unit, and zero
elsewhere, that is the standard datum of `z dualI` read on transposes, is a Schwartz–Bruhat function
supported on the matrices of full rank. -/
lemma stdColDatum_mul_transpose_mem_schwartzBruhat (A : W'.Splitting W Unit) [IsBaseAdapted A]
    {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
    {z : Matrix b n (LocProd 𝔠.ramifiedPlaces)} (hz : IsIntMatrix SemilocalField.O z) :
    (fun w : Matrix b n' (LocProd 𝔠.ramifiedPlaces) ↦
      stdColDatum 𝔠.semilocalChar (z * (adaptedFrame 𝔠.readsAt A).dualI) wᵀ) ∈
      schwartzBruhat {w : Matrix b n' (LocProd 𝔠.ramifiedPlaces) | HasLeftInv wᵀ} :=
  (stdColDatum_mem_schwartzBruhat 𝔠.semilocalChar
    (hz.mul (adaptedFrame 𝔠.readsAt
      A).blockRelations.isIntMatrix_dualI)).transpose_mem_schwartzBruhat

open scoped Classical in
/-- Let `A` split one hyperbolic plane off `W'`, with complement `W`, and let `z` be an integral
matrix at the ramified places of the tame character `𝔠`. Take the datum for `(W', U)` with real part
`y` and the standard datum of `z ∘ pr_W`, read on transposes at the conjugates of these places. Its
slice along `A` at `WeilData.scaleIdele E • x` vanishes unless the finite part of `x` is integral.
In that case it is the nonzero constant `vacuumFactor` of `A`, by which slices multiply the vacuum,
times the datum for `(W, U)` with real part the slice of `y` at `x` and the standard datum of `z`,
read in the same way. -/
lemma homSlice_localDatum_stdColDatum (U : Space E b u) (A : W'.Splitting W Unit)
    [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
    (y : PairFock E s' u) {z : Matrix b n (LocProd 𝔠.ramifiedPlaces)}
    (hz : IsIntMatrix SemilocalField.O z) (x : Matrix b Unit (𝔸 E)) :
    A.homSlice U (WeilData.scaleIdele E • x)
        (localDatum W' U y (fun w : Matrix b n' (LocProd 𝔠.ramifiedPlaces) ↦
          stdColDatum 𝔠.semilocalChar (z * (adaptedFrame 𝔠.readsAt A).dualI) wᵀ) 𝔠.readsAt.star) =
      (if IsIntMatrix (Ô E) (x.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))) then
          (vacuumFactor (isAdapted_homSource A U)).val else 0) •
        localDatum W U (realSlice A U x y)
          (fun w : Matrix b n (LocProd 𝔠.ramifiedPlaces) ↦ stdColDatum 𝔠.semilocalChar z wᵀ)
            𝔠.readsAt.star := by
  -- The projection to `W` read at `𝔠.ramifiedPlaces` is the transpose of the inclusion read at the
  -- conjugates.
  have h_frame : (adaptedFrame 𝔠.readsAt A).dualI = (adaptedFrame 𝔠.readsAt.star A).Iᵀ := by
    ext i j w : 3
    simp [adaptedFrame, iCoord, stdForm, evalPlaces_apply, starRingEnd_apply, finAdele_star_apply]
  have h_int {m : Type} (w : Matrix b m (LocProd 𝔠.ramifiedPlaces)) :
      IsIntMatrix SemilocalField.O wᵀ ↔ IsIntMatrix SemilocalField.O w := forall_comm
  -- In the frame of `A` the datum reads only the block of columns along `W`.
  let blockDatum (w : Matrix b (Unit ⊕ n) (LocProd 𝔠.ramifiedPlaces)) : ℂ :=
    invOnUnits 𝔠.semilocalChar (z * w.toCols₂ᵀ).det
  have h_std (w : Matrix b n' (LocProd 𝔠.ramifiedPlaces)) :
      stdColDatum 𝔠.semilocalChar (z * (adaptedFrame 𝔠.readsAt A).dualI) wᵀ =
        (adaptedFrame 𝔠.readsAt.star A).stdDatum blockDatum w := by
    simp only [blockDatum, stdColDatum, IntegralFrame.stdDatum, h_int, h_frame, mul_fromCols,
      toCols₂_fromCols, transpose_mul, Matrix.mul_assoc]
  rw [𝔠.readsAt.star.homSlice_localDatum A U
    (stdColDatum_mul_transpose_mem_schwartzBruhat A 𝔠 hz) x y fun w _ ↦ h_std w]
  simp only [blockDatum, stdColDatum, h_int, toCols₂_fromCols]

/-- Let `X` split a hyperbolic plane off `U`, with complement `U₀`, and let `z` be an integral
matrix at the ramified places of the tame character `𝔠`. The standard datum `stdColDatum χ z`, for
the character `χ = 𝔠.semilocalChar` at these places, sends an integral `w` with `det (z w)` a unit
to `χ⁻¹ (det (z w))` and any other `w` to zero, so it lives on matrices of full rank. Take the datum
for `(W, U)` with real part `v` and this function on transposes, read at the conjugate places
(`𝔠.readsAt.star`), and translate it by `(g, h)` in the Weil representation with characters `α`,
`β`. The theta functional of `Hom(W, U₀)` vanishes on its zero term along the isotropic line `X.k`,
the datum for `(W, U₀)` whose theta function is the mean over adelic translations along this line,
modulo rational ones. -/
lemma theta_zeroTerm_stdColDatum_eq_zero (U : Space E b u) {μ : NumberField.InfinitePlace E → ℤ}
    {m : Type} [Fintype m] [DecidableEq m] {u₀ : m → ℤˣ} {U₀ : Space E m u₀}
    (X : U.Splitting U₀ Unit) (𝔠 : SplitTameChar E μ) {z : Matrix b n (LocProd 𝔠.ramifiedPlaces)}
    (hz : IsIntMatrix SemilocalField.O z) (α β : AutChar E) (g : G E s) (h : G E u)
    (v : PairFock E s u) :
    θ (W.hom U₀) ((X.homTarget W).zeroTerm (pairWeil W U α β (g, h)
      (localDatum W U v (fun w : Matrix b n (LocProd 𝔠.ramifiedPlaces) ↦
        stdColDatum 𝔠.semilocalChar z wᵀ) 𝔠.readsAt.star))) = 0 := by
  -- The functional `ℓ` is invariant under the translations along `x = h⁻¹ X.kAdelic`, so it kills
  -- data supported on matrices that do not annihilate `x`.
  let ℓ : 𝒮 (W.hom U) →L[ℂ] ℂ :=
    θ (W.hom U₀) ∘L (X.homTarget W).zeroTerm ∘L pairWeil W U α β (g, h)
  let x : Matrix b Unit (𝔸 E) := h⁻¹.adeleMatrix * X.kAdelic
  have h_inv (a : Unit × n → 𝔸 E) (f : 𝒮 (W.hom U)) :
      ℓ (ϱ (W.hom U) (shiftMatrix s x 1 *ᵥ a) f) = ℓ f := by
    -- `(g, h)` turns the translation along `x` into one along the isotropic line of `X`.
    let a' := matrixToVec (vecToMatrix a * stdForm E s * g⁻¹.adeleMatrix * W.dualFrame.inv)
    have h_shift : pairWeil W U α β (g, h) (ϱ (W.hom U) (shiftMatrix s x 1 *ᵥ a) f) =
        ϱ (W.hom U) ((X.homTarget W).kAdelic *ᵥ a') (pairWeil W U α β (g, h) f) := by
      simp [x, a', rho_pairWeil, homTarget_kAdelic, kronecker_mulVec_eq_matrixToVec,
        vecToMatrix_matrixToVec, G.adeleMatrix, Matrix.mul_assoc]
    simp only [ℓ, ContinuousLinearMap.comp_apply, h_shift, zeroTerm_rho_kAdelic]
  let π : 𝔸f E →+* LocProd 𝔠.ramifiedPlaces :=
    (evalPlaces 𝔠.ramifiedPlaces).comp (starRingEnd (𝔸f E))
  let Ψ (w : b × n → 𝔸f E) : ℂ := stdColDatum 𝔠.semilocalChar z ((vecToMatrix w).map π)ᵀ
  have hπ : ReadsAt (star ⁻¹' 𝔠.ramifiedPlaces) π := 𝔠.readsAt.star
  have h_mem : (fun w ↦ stdColDatum 𝔠.semilocalChar z wᵀ) ∈
      schwartzBruhat {w : Matrix b n (LocProd 𝔠.ramifiedPlaces) | HasLeftInv wᵀ} :=
    (stdColDatum_mem_schwartzBruhat 𝔠.semilocalChar hz).transpose_mem_schwartzBruhat
  -- A matrix in the support has full rank, so it does not annihilate `x ≠ 0`.
  have h_supp (w : b × n → 𝔸f E) (hw : Ψ w ≠ 0) :
      (x.map (RingHom.snd _ _))ᴴ *
        (vecToMatrix w * (1 : Matrix n n (𝔸 E)).map (RingHom.snd _ _)) ≠ 0 := by
    obtain ⟨-, -, h_subset⟩ := h_mem
    have h_ne : X.k ≠ 0 := fun h_zero ↦ by simpa [h_zero] using X.gram_lk
    exact U.coordMatrix_mul_ne_zero (by simpa using h_ne) 1 (h_subset hw)
  have h_kill (f : 𝒮 (W.hom U)) :
      ℓ (Space.schrodingerOp (W.hom U) (star ⁻¹' 𝔠.ramifiedPlaces) Ψ f) = 0 :=
    map_schrodingerOp_eq_zero_of_invariant hπ.disjoint_star (hΨ := hπ.isSchwartzBruhat h_mem) x 1
      h_inv
      h_supp f
  -- The datum is `Ψ` at the conjugates of the places `𝔠.ramifiedPlaces`, tensored with `v` and
  -- vacuum elsewhere.
  change ℓ (localDatum W U v (fun w ↦ stdColDatum 𝔠.semilocalChar z wᵀ) hπ) = 0
  simpa [Ψ, localDatum, integrated_schrodingerOp] using h_kill _

/-- One plane, the side of `U`. Let `A` split one hyperbolic plane off `W'`, with complement `W`,
and be adapted. Let `y` be a real Schwartz vector and `z` an integral matrix at the ramified places
of `𝔠`. The constant term along `A`, at the point `(1, g)` of the Levi subgroup, of the theta
integral for `(W', U)` of `y` and the standard datum of `z ∘ pr_W` is the constant `vacuumFactor`
times the theta integral for `(W, U)` of the zero term `realSlice A U 0 y` and the standard datum of
`z`. -/
lemma integral_thetaSmall_lineRadical_eq_mul_thetaSmall (U : Space E b u) (A : W'.Splitting W Unit)
    [IsBaseAdapted A]
    {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) {y : PairFock E s' u}
    (hy : IsSchwartzVector y) {z : Matrix b n (LocProd 𝔠.ramifiedPlaces)}
    (hz : IsIntMatrix SemilocalField.O z) (g : G E s) :
    ∫ q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E),
      thetaSmall W' U 𝔠 y (stdColDatum 𝔠.semilocalChar (z * (adaptedFrame 𝔠.readsAt A).dualI))
        (lineRadical A q * A.levi (1, g)) ∂radicalMeasure =
      (vacuumFactor (isAdapted_homSource A U)).val *
        thetaSmall W U 𝔠 (realSlice A U 0 y) (stdColDatum 𝔠.semilocalChar z) g := by
  classical
  -- The constant term is a sum over rational vectors `x` of `U`, of which only the isotropic ones
  -- contribute. The term `x = 0` is the right side; the others vanish, since the standard datum
  -- lives on matrices of full rank. Both sides are integrals over `[U(U)]`; compare at `h`.
  let f' : 𝒮 (W'.hom U) := localDatum W' U y
    (fun w ↦ stdColDatum 𝔠.semilocalChar (z * (adaptedFrame 𝔠.readsAt A).dualI) wᵀ) 𝔠.readsAt.star
  simp only [thetaSmall, rankTwist_eq_mul_of_splitting A]
  have h_bounded : IsTargetBounded W' U f' :=
    𝔠.readsAt.star.isTargetBounded hy (stdColDatum_mul_transpose_mem_schwartzBruhat A 𝔠 hz)
  rw [integral_thetaIntegral_lineRadical A _ _ h_bounded, thetaIntegral, ← integral_const_mul]
  congr with h
  let α : AutChar E := rankTwist 𝔠.character n
  let β : AutChar E := WeilData.upsilonU1 ^ card b
  let F : 𝒮 (W'.hom U) := pairWeil W' U (α * WeilData.upsilonU1 ^ card Unit) β (A.levi (1, g), h) f'
  have h_levi (x : Matrix b Unit (𝔸 E)) :
      A.homSlice U x F = pairWeil W U α β (g, h) (A.homSlice U (h⁻¹.adeleMatrix * x) f') := by
    rw [A.homSlice_levi]
    simp
  -- The slices of `f'` are multiples of data for `(W, U)` with the standard datum of `z`.
  have h_slice (x : Matrix b Unit (𝔸 E)) : ∃ (c : ℂ) (v : PairFock E s u), A.homSlice U x f' =
      c • localDatum W U v (fun w ↦ stdColDatum 𝔠.semilocalChar z wᵀ) 𝔠.readsAt.star := by
    rw [← smul_inv_smul (WeilData.scaleIdele E) x]
    exact ⟨_, _, homSlice_localDatum_stdColDatum U A 𝔠 y hz _⟩
  have h_nonzero (x : b → E) (hx : x ≠ 0) : constTermAt A (replicateCol Unit x) F = 0 := by
    -- `constTermAt` is zero by definition at an anisotropic vector.
    by_cases! h_iso : (replicateCol Unit x)ᴴ * U.J * replicateCol Unit x ≠ 0
    · exact ite_eq_right h_iso
    -- An isotropic `x` is the frame of a splitting `X` of `U`.
    obtain ⟨m, s₀, U₀, X, hX⟩ := exists_splitting U (.of_ne_zero hx) h_iso
    have h_term : constTermAt A X.k F =
        θ (W.hom U₀) ((X.homTarget W).zeroTerm (A.homSlice U X.kAdelic F)) := by
      simpa [lineTerm] using constTermAt_smul_k A X one_ne_zero (f := F)
    obtain ⟨c, v, h_eq⟩ := h_slice (h⁻¹.adeleMatrix * X.kAdelic)
    simp only [← hX, h_term, h_levi, h_eq, map_smul, theta_zeroTerm_stdColDatum_eq_zero U X 𝔠 hz,
      smul_zero]
  refine (tsum_eq_single 0 h_nonzero).trans ?_
  have h_zero : A.homSlice U 0 f' = (vacuumFactor (isAdapted_homSource A U)).val •
      localDatum W U (realSlice A U 0 y) (fun w ↦ stdColDatum 𝔠.semilocalChar z wᵀ)
        𝔠.readsAt.star := by
    simpa [f', IsIntMatrix] using homSlice_localDatum_stdColDatum U A 𝔠 y hz 0
  rw [replicateCol_zero, constTermAt_zero, h_levi, Matrix.mul_zero, h_zero]
  simp [α, β, pairTheta]

/-- The exchange identity `RowColExchangeIdentity W V U μ σ x y ℓ` says that `x`, `y` are Schwartz
vectors of the Fock spaces of `(W, V)`, `(W, U)` and that there is a real `D` such that, for every
tame character `𝔠` of `[U(1)]` of weight `μ`, the theta integral of `(W, V)` at `x` is `c` times
that of `(W, U)` at `y` on standard data (rows ordered by the bijection `σ`), where
`D |c| ^ 2 = L(rk V - rk W / 2) ℓ(𝔠)` and `L = lValueProdInt 𝔠` is a product of `L`-values of `𝔠`.
It depends on `V` only through its signs: the theta integrals of two spaces `V`, `V₁` with the same
signs differ by a factor of modulus one. -/
lemma RowColExchangeIdentity.congr_second_space (U : Space E b u)
    {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} {V : Space E r t} (V₁ : Space E r t) {σ : b ⊕ r ≃ n}
    {x : PairFock E s t} {y : PairFock E s u} (h_rel : RowColExchangeIdentity W V U μ σ x y ℓ) :
    RowColExchangeIdentity W V₁ U μ σ x y ℓ := by
  obtain ⟨hx, hy, D, h_rel⟩ := h_rel
  refine ⟨hx, hy, D, fun 𝔠 ↦ ?_⟩
  obtain ⟨a, h_move⟩ : ∃ a : Circle, ∀ (v : PairFock E s t)
      (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ) (g : G E s),
      thetaLarge W V₁ 𝔠 v Φ g = a * thetaLarge W V 𝔠 v Φ g := by
    simpa using exists_thetaLarge_eq_mul_thetaLarge W W V₁ V 1 1 (by simp) 𝔠
  -- The factor `c` for `V` is replaced by `a * c`, which has the same modulus.
  obtain ⟨c, h_norm, h_eq⟩ := h_rel 𝔠
  refine ⟨a * c, by simpa [Circle.norm_coe] using h_norm, fun z hz ↦ funext fun g ↦ ?_⟩
  simp [h_move, h_eq z hz, mul_assoc]

/-- The exchange identity `RowColExchangeIdentity W V U μ σ x y ℓ` says: for every split tame
character `𝔠` of `[U(1)]` of weight `μ`, the theta integral `thetaLarge` of `(W, V)` at the Fock
vector `x` is `c` times the theta integral of `(W, U)` at `y` on standard data, with
`D |c| ^ 2 = L(rk V - rk W / 2) ℓ(𝔠)` for a `D` independent of `𝔠` and the product of `L`-values
`L = lValueProdInt 𝔠`. The standard datum `stdRowDatum σ χ w` is `χ⁻¹ ∘ det` of the matrix with the
rows of `w` and of the argument, ordered by `σ`, where that matrix is integrally invertible over the
product `LocProd` of the completions at the ramified places, and zero elsewhere.

Let `A` and `X` be splittings `W' = W ⊕ H` and `V' = V ⊕ H`, where `H` is a hyperbolic plane, both
adapted (frames orthonormal at infinite, integral at finite places). Suppose that for every `𝔠` the
constant term along `A` of the theta integral of `(W', V')` (`planeConstantTerm`) is `γ ≠ 0` times
the theta integral of `(W, V)` at the cone integral of `x` with exponent `z > 0` on the side `β` of
Poisson's formula (the integral of `coneIntegrand` over the maximal compact subgroup for `V'` and
the torus at the infinite places: `β = true` gives `cone`, `β = false` gives `dualCone`), where
`|γ| ^ 2 L(e) = C L(e + 1)` for `e = rk V - rk W / 2`. The constant term is formed from the standard
datum of `w dualI` (`dualI` is the projection to `W`) at `(1, g)`, the other side from that of `w`
at `g`, for integral matrices `w` and adelic unitary `g`. Then the identity for `(W', V', U)` at
`x`, `y` gives the identity for `(W, V, U)`, with the same `ℓ`, at the cone integral of `x` and the
zero term `realSlice A U 0 y`, the value of `y` at `0` in the mixed model of `A`. -/
lemma RowColExchangeIdentity.of_planeConstantTerm_eq (U : Space E b u) {V' : Space E r' t'}
    (A : W'.Splitting W Unit) [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} {V : Space E r t}
    (X : V'.Splitting V Unit) [IsBaseAdapted X] (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'} {β : Bool}
    {z : ℝ} (hz_pos : 0 < z) {C : ℝ} {x : PairFock E s' t'} {y : PairFock E s' u}
    (h_term : ∀ 𝔠 : SplitTameChar E μ, ∃ γ ≠ (0 : ℂ),
      ‖γ‖ ^ 2 * lValueProdInt 𝔠 (card r - card n / 2) =
        C * lValueProdInt 𝔠 (card r - card n / 2 + 1) ∧
      ∀ w : Matrix b n (LocProd 𝔠.ramifiedPlaces), IsIntMatrix SemilocalField.O w → ∀ g : G E s,
        planeConstantTerm 𝔠 V' A σ' x w 1 g =
          γ * thetaLarge W V 𝔠
            (∫ q : maxCompact E t' × (NumberField.InfinitePlace E → ℂ)ˣ,
              coneIntegrand A X μ β z x q ∂.prod .haar .haar)
            (stdRowDatum σ 𝔠.semilocalChar w) g)
    (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    RowColExchangeIdentity W V U μ σ
      (∫ q : maxCompact E t' × (NumberField.InfinitePlace E → ℂ)ˣ,
        coneIntegrand A X μ β z x q ∂.prod .haar .haar)
      (realSlice A U 0 y) ℓ := by
  obtain ⟨hx, hy, D, h_rel⟩ := h_rel
  let κ : ℂˣ := vacuumFactor (isAdapted_homSource A U)
  refine ⟨isSchwartzVector_integral_coneIntegrand A X μ β hz_pos hx,
    isSchwartzVector_slice _ _ hy, D * C / ‖κ.val‖ ^ 2, fun 𝔠 ↦ ?_⟩
  obtain ⟨γ, hγ_ne, hγ, h_const⟩ := h_term 𝔠
  obtain ⟨c, hc : D * ‖c‖ ^ 2 = lValueProdInt 𝔠 (card r' - card n' / 2) * ℓ 𝔠, h_eq⟩ := h_rel 𝔠
  refine ⟨c * κ / γ, ?_, fun w hw ↦ funext fun g ↦ mul_left_cancel₀ hγ_ne ?_⟩
  · have h_rank : (card r' - card n' / 2 : ℤ) = card r - card n / 2 + 1 := by
      grind [A.card_eq, X.card_eq, card_unit]
    calc D * C / ‖κ.val‖ ^ 2 * ‖c * κ / γ‖ ^ 2 = C * (D * ‖c‖ ^ 2) / ‖γ‖ ^ 2 := by simp [field]
      _ = C * lValueProdInt 𝔠 (card r - card n / 2 + 1) * ℓ 𝔠 / ‖γ‖ ^ 2 := by
          rw [hc, h_rank, mul_assoc]
      _ = lValueProdInt 𝔠 (card r - card n / 2) * ℓ 𝔠 := by
          rw [← hγ]
          field
  · -- Take constant terms along `A` of the identity for `(W', V', U)`.
    rw [← h_const w hw g]
    calc planeConstantTerm 𝔠 V' A σ' x w 1 g
      _ = c * ∫ q, thetaSmall W' U 𝔠 y
          (stdColDatum 𝔠.semilocalChar (w * (adaptedFrame 𝔠.readsAt A).dualI))
          (lineRadical A q * A.levi (1, g)) ∂radicalMeasure := by
        simp only [planeConstantTerm, Pi.smul_apply, smul_eq_mul, integral_const_mul, map_one,
          h_eq _ (hw.mul (adaptedFrame 𝔠.readsAt A).blockRelations.isIntMatrix_dualI)]
      _ = c * (κ * thetaSmall W U 𝔠 (realSlice A U 0 y) (stdColDatum 𝔠.semilocalChar w) g) := by
        rw [integral_thetaSmall_lineRadical_eq_mul_thetaSmall U A 𝔠 hy hw]
      _ = γ * ((c * κ / γ) •
          thetaSmall W U 𝔠 (realSlice A U 0 y) (stdColDatum 𝔠.semilocalChar w)) g := by
        rw [Pi.smul_apply, smul_eq_mul]
        field

/-- Removing a plane by the cone integral. Let `W` have even rank, let `A` and `X` be splittings
`W' = W ⊕ H` and `V' = V ⊕ H` with a hyperbolic plane `H`, both adapted, and let
`rk V - rk W / 2 = z` be a natural number. The identity for `(W', V', U)` at `x`, `y` gives the
identity for `(W, V, U)`, with the same `ℓ`, at the cone integral of `x` with exponent `z + 1` and
the zero term of `y`, its value at `0` in the mixed model of `A`. -/
theorem RowColExchangeIdentity.cone (U : Space E b u) {V' : Space E r' t'} (A : W'.Splitting W Unit)
    [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ} {ℓ : SplitTameChar E μ → ℝ}
    {V : Space E r t} (X : V'.Splitting V Unit) [IsBaseAdapted X] (σ : b ⊕ r ≃ n)
    {σ' : b ⊕ r' ≃ n'} (hn_even : 2 ∣ card n) {z : ℕ} (h_rank : (card r - card n / 2 : ℤ) = z)
    {x : PairFock E s' t'} {y : PairFock E s' u}
    (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    RowColExchangeIdentity W V U μ σ (cone A X μ (z + 1) x) (realSlice A U 0 y) ℓ := by
  obtain ⟨C, hC_pos, h_plane⟩ :=
    exists_planeConstantTerm_eq_thetaLarge_cone A X σ' σ hn_even μ h_rank
  -- `cone` is the integral of `coneIntegrand` on the side `β = true`.
  unfold Exchange.cone
  refine h_rel.of_planeConstantTerm_eq U A X σ (β := true) (by positivity) (C := C ^ 2) fun 𝔠 ↦ ?_
  obtain ⟨γ, hγ : ‖γ‖ = C * lSharp 𝔠 (z + 1), h_term⟩ := h_plane 𝔠
  have h_const (w : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (hw : IsIntMatrix SemilocalField.O w)
      (g : G E s) :
      planeConstantTerm 𝔠 V' A σ' x w 1 g =
        γ * thetaLarge W V 𝔠 (Exchange.cone A X μ (z + 1) x) (stdRowDatum σ 𝔠.semilocalChar w) g :=
    h_term x h_rel.left w hw 1 g (.inl rfl)
  have hγ_pos : 0 < ‖γ‖ := (mul_pos hC_pos (lSharp_pos 𝔠 (by simp))).trans_eq hγ.symm
  refine ⟨γ, norm_pos_iff.1 hγ_pos, ?_, h_const⟩
  rw [h_rank, hγ, lValueProdInt_succ]
  ring

/-- Removing a plane by the cone integral on the other side of Poisson's formula. Let `W` have even
rank, let `A`, `X` be splittings `W' = W ⊕ H`, `V' = V ⊕ H` with a hyperbolic plane `H`, both
adapted, and let `rk V - rk W / 2 = -z - 1 < 0`. The identity for `(W', V', U)` at `x`, `y` gives
the identity for `(W, V, U)`, with the same `ℓ`, at `dualCone A X μ (z + 1) x` and the zero term
`realSlice A U 0 y` of `y`, its value at `0` in the mixed model of `A`. -/
theorem RowColExchangeIdentity.dualCone (U : Space E b u) {V' : Space E r' t'}
    (A : W'.Splitting W Unit) [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} {V : Space E r t} (X : V'.Splitting V Unit) [IsBaseAdapted X]
    (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'} (hn_even : 2 ∣ card n) {z : ℕ}
    (h_rank : (card r - card n / 2 : ℤ) = -(z + 1)) {x : PairFock E s' t'} {y : PairFock E s' u}
    (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    RowColExchangeIdentity W V U μ σ (dualCone A X μ (z + 1) x) (realSlice A U 0 y) ℓ := by
  obtain ⟨C, hC_pos, h_plane⟩ :=
    exists_planeConstantTerm_eq_thetaLarge_dualCone A X σ' σ hn_even μ h_rank
  -- `dualCone` is the integral of `coneIntegrand` on the side `β = false`.
  refine h_rel.of_planeConstantTerm_eq U A X σ (β := false) (by positivity) (C := C ^ 2) fun 𝔠 ↦ ?_
  obtain ⟨γ, hγ : ‖γ‖ = C * lSharp 𝔠 (z + 1), h_term⟩ := h_plane 𝔠
  have h_const (w : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (hw : IsIntMatrix SemilocalField.O w)
      (g : G E s) :
      planeConstantTerm 𝔠 V' A σ' x w 1 g =
        γ * thetaLarge W V 𝔠 (Exchange.dualCone A X μ (z + 1) x) (stdRowDatum σ 𝔠.semilocalChar w)
          g :=
    h_term x h_rel.left w hw 1 g (.inl rfl)
  have hγ_pos : 0 < ‖γ‖ := (mul_pos hC_pos (lSharp_pos 𝔠 (by simp))).trans_eq hγ.symm
  refine ⟨γ, norm_pos_iff.1 hγ_pos, ?_, h_const⟩
  have h_ratio : ‖γ‖ ^ 2 * lValueProdInt 𝔠 (-(z + 1)) = C ^ 2 * lValueProdInt 𝔠 (-z) := by
    rw [hγ, lValueProdInt_neg]
    ring
  simpa [h_rank] using h_ratio

/-- Removing a plane. Let `W` have even rank, let `A` be a splitting `W' = W ⊕ H` with a hyperbolic
plane `H` that is adapted, let `V'` have one negative sign more than `V`, and let the bijections
`σ`, `σ'`, which order the rows of the data, say that `rk U + rk V = rk W` and
`rk U + rk V' = rk W'`. The identity for `(W', V', U)` at `x`, `y` gives the identity for
`(W, V, U)`, with the same `ℓ`, at some `x₀` and the zero term of `y`, its value at `0` in the mixed
model of `A`. -/
lemma exists_rowColExchangeIdentity_removing_plane (U : Space E b u) (V' : Space E r' t')
    (A : W'.Splitting W Unit) [IsBaseAdapted A] {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} (V : Space E r t) (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'}
    (h_negCount : negCount t' = 1 + negCount t) (hn_even : 2 ∣ card n) {x : PairFock E s' t'}
    {y : PairFock E s' u} (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    ∃ x₀ : PairFock E s t, RowColExchangeIdentity W V U μ σ x₀ (realSlice A U 0 y) ℓ := by
  -- Replace `V'` by a space `V₁` with the same signs that splits over `V`.
  have h_card : card r' = card r + 2 * card Unit := by
    grind [A.card_eq, card_congr σ, card_congr σ', card_sum]
  obtain ⟨V₁, X, _⟩ := exists_isBaseAdapted Unit V t' h_card (by simp [h_negCount])
  -- The sign of `rk V - rk W / 2` decides on which side of Poisson's formula the cone is formed.
  obtain ⟨z, hz | hz⟩ : ∃ z : ℕ,
      (card r - card n / 2 : ℤ) = z ∨ (card r - card n / 2 : ℤ) = -(z + 1) := by
    cases (card r - card n / 2 : ℤ) <;> simp [Int.negSucc_eq]
  · exact ⟨_, (h_rel.congr_second_space U V₁).cone U A X σ hn_even hz⟩
  · exact ⟨_, (h_rel.congr_second_space U V₁).dualCone U A X σ hn_even hz⟩

end OnePlane

/-- Removing `card p ≥ 1` planes. Let `W` have even rank, let `A` split `W'` as `W` plus `card p`
hyperbolic planes and be adapted, let `V'` have `card p` more negative signs than `V`, and let the
bijections `σ`, `σ'`, which order the rows of the data, say that `rk U + rk V = rk W` and
`rk U + rk V' = rk W'`. The identity for `(W', V', U)` at `x`, `y` gives the identity for
`(W, V, U)`, with the same `ℓ`, at some `x₀` and the zero term `realSlice A U 0 y` of `y`, its value
at `0` in the mixed model of `A`. -/
lemma exists_rowColExchangeIdentity_removing_planes (U : Space E b u) (V' : Space E r' t')
    (A : W'.Splitting W p) [IsBaseAdapted A] [Nonempty p] {μ : NumberField.InfinitePlace E → ℤ}
    {ℓ : SplitTameChar E μ → ℝ} (V : Space E r t) (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'}
    (h_negCount : negCount t' = card p + negCount t) (hn_even : 2 ∣ card n) {x : PairFock E s' t'}
    {y : PairFock E s' u} (h_rel : RowColExchangeIdentity W' V' U μ σ' x y ℓ) :
    ∃ x₀ : PairFock E s t, RowColExchangeIdentity W V U μ σ x₀ (realSlice A U 0 y) ℓ := by
  -- Strong induction on the number of planes.
  induction' hd : card p using Nat.strongRec with d ih generalizing p n n' r r'
  obtain _ | _ | d := d
  · cases card_ne_zero hd
  · -- One plane: index it by `Unit`.
    let e : Unit ≃ p := equivOfCardEq (by simp [hd])
    obtain ⟨B, _, hBA⟩ := exists_isBaseAdapted_reindex A e
    rw [realSlice_zero_congr U A hBA]
    exact exists_rowColExchangeIdentity_removing_plane U V' B V σ (by simp [h_negCount, hd]) hn_even
      h_rel
  · -- `B` removes `d + 1` planes, down to `W` plus one plane; `removePlanes` removes the last one.
    let e : Fin (d + 1) ⊕ Fin 1 ≃ p := finSumFinEquiv.trans (equivFinOfCardEq hd).symm
    obtain ⟨B, _, hBA⟩ : ∃ B : W'.Splitting (hyperbolicSum (Fin 1) W) (Fin (d + 1)),
        IsBaseAdapted B ∧ (B.comp (removePlanes (Fin 1) W)).k = A.k.submatrix id e ∧
          (B.comp (removePlanes (Fin 1) W)).i = A.i :=
      exists_isBaseAdapted_comp_removePlanes A e
    -- The partner of `W` plus one plane is `Y`, the space `V` plus one plane.
    let Y := hyperbolicSum (Fin 1) V
    let τ : b ⊕ (Fin 1 ⊕ Fin 1) ⊕ r ≃ (Fin 1 ⊕ Fin 1) ⊕ n :=
      equivOfCardEq (by simp +arith [← card_congr σ])
    have h_neg : negCount (hyperbolicSigns (Fin 1) ⊕ᵥ t) = card (Fin 1) + negCount t := by
      simp [negCount_sumElim, negCount_one_and_neg_one]
    obtain ⟨x₁, h_above⟩ : ∃ x₁ : PairFock E (hyperbolicSigns (Fin 1) ⊕ᵥ s)
      (hyperbolicSigns (Fin 1) ⊕ᵥ t),
        RowColExchangeIdentity (hyperbolicSum (Fin 1) W) Y U μ τ x₁ (realSlice B U 0 y) ℓ :=
      ih (d + 1) (by simp) V' B Y τ (by simp +arith [h_negCount, hd, h_neg])
        (by simpa using hn_even.add (dvd_refl 2)) h_rel
        (card_fin _)
    rw [realSlice_zero_congr U A hBA, realSlice_zero_comp]
    exact ih 1 (by simp) Y (removePlanes (Fin 1) W) V σ h_neg hn_even h_above (card_fin _)

end RemovingPlanes

end New.Exchange

end GrhPort7

-- New.Determinant.Exchange.VanishingDescends
section GrhPort8

/-!
# Vanishing of theta integrals descends along hyperbolic planes

If the theta integral of `(W ⊕ H, V ⊕ H)` vanishes on all Schwartz vectors and standard data, so
does that of `(W, V)`, provided `W` has even rank and `rk V - rk W / 2 ≥ -k` for a natural number
`k ≤ min μ`. The constant term along the new isotropic line is a value of Tate's integral, and for
the vectors of `exists_thetaLarge_cone_eq_mul` this integral is, by analytic continuation, the theta
integral of `(W, V)` times factors that do not vanish at the value in question.

Notions from other files:
* `thetaLarge W V 𝔠 v Φ`: the theta integral over `[U(V)]` of `v ⊗ Φ`, a function on `G E s`;
* `stdRowDatum σ χ y`: the finite datum `x ↦ χ⁻¹ (det (y; x))`, supported where the square matrix
  `(y; x)`, with rows ordered by `σ`, is invertible and integral;
* `SplitTameChar E μ`: a tame character of weight `μ`, ramified at a finite set of split places;
* `negCount s`: the number of signs `-1` among `s`.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work.
-/

noncomputable section

namespace New.Exchange

open MeasureTheory Fintype Space Set
open NumberField (InfinitePlace)

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' b : Type} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r']
  [DecidableEq r'] [Fintype b] [DecidableEq b] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ}
  {t' : r' → ℤˣ} {μ : InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ}

variable (𝔠) in
/-- Let `W` and `V` be hermitian spaces over `E` with bases indexed by `n` and `r` and with signs
`s` and `t` at the infinite places. The theta integral of `(W, V)` for the split tame character `𝔠`,
a function on the adelic unitary group `G E s` of `W`, vanishes on all Schwartz vectors `v` (all
Fock moments finite) of the Fock space `PairFock E s t` of `Hom(W, V)` and all standard data
`stdRowDatum σ 𝔠.semilocalChar y`. Here `y` is any integral `b × n` matrix over the product of the
completions at the ramified places `𝔠.ramifiedPlaces`, and `σ` orders the rows of `y` and of an
`r × n` matrix into a square matrix. -/
def ThetaLargeVanishes (W : Space E n s) (V : Space E r t) (σ : b ⊕ r ≃ n) : Prop :=
  ∀ v : PairFock E s t, IsSchwartzVector v →
    ∀ y : Matrix b n (LocProd 𝔠.ramifiedPlaces), IsIntMatrix SemilocalField.O y →
      ∀ g : G E s, thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g = 0

omit [Fintype b] [DecidableEq b] in
/-- Let `W`, `W₁` be hermitian spaces with the same signs `s`, and `V`, `V₁` with the same signs
`t`. If, for the split tame character `𝔠`, the theta integral of `(W, V)` at every point of the
unitary group of `W` vanishes on all Schwartz vectors and all standard data, so does that of
`(W₁, V₁)`. -/
lemma ThetaLargeVanishes.congr_spaces {W : Space E n s} {V : Space E r t} {σ : b ⊕ r ≃ n}
    (h_zero : ThetaLargeVanishes 𝔠 W V σ) (W₁ : Space E n s) (V₁ : Space E r t) :
    ThetaLargeVanishes 𝔠 W₁ V₁ σ := by
  obtain ⟨γ, h_transport⟩ := exists_thetaLarge_thetaSmall_eq_circle_mul W W₁ V V₁ V V₁
  -- The integral of `(W₁, V₁)` at `g` is `u` times that of `(W, V)` at `γ * g`.
  obtain ⟨u, h_eq_mul⟩ := (h_transport 𝔠).left
  intro v hv y hy g
  rw [h_eq_mul, h_zero v hv y hy, mul_zero]

/-- Adding a hyperbolic plane, with signs `hyperbolicSigns Unit` (one `+1` and one `-1`), to signs
`ε` adds one negative sign. -/
lemma negCount_sumElim_hyperbolicSigns_unit {m : Type} [Fintype m] (ε : m → ℤˣ) :
    negCount (Sum.elim (hyperbolicSigns Unit) ε) = negCount ε + 1 := by
  simp +arith [negCount_sumElim, negCount_one_and_neg_one]

/-- Descent along one hyperbolic plane `H`. Let `A` and `X` be adapted splittings (orthonormal at
the infinite and integral at the finite places) `W' = W ⊕ H` and `V' = V ⊕ H` of hermitian spaces.
Let `W` be of even rank and `-k ≤ rk V - rk W / 2`, with `k ≤ μ w` at every infinite place `w`,
where `μ` is the weight of the split tame character `𝔠`.

If at every point of the unitary group of `W'` the theta integral of `(W', V')` vanishes on all
Schwartz vectors (finite weighted norms) and all data `stdRowDatum σ' 𝔠.semilocalChar y'`, then at
every point `g` of the unitary group of `W` that of `(W, V)` vanishes on all Schwartz vectors and
all data `stdRowDatum σ 𝔠.semilocalChar y`. Here `y'` and `y` are arbitrary integral matrices at
the ramified places of `𝔠`, with rows indexed by `b` and columns by the bases of `W'` and `W`; the
orderings `σ` and `σ'` of these rows and those indexed by the basis of `V`, respectively `V'`, into
a square matrix are arbitrary. -/
theorem ThetaLargeVanishes.of_add_plane {k : ℕ} {W : Space E n s} {W' : Space E n' s'}
    {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
    [IsBaseAdapted A] [IsBaseAdapted X] (σ : b ⊕ r ≃ n) {σ' : b ⊕ r' ≃ n'} (hn_even : 2 ∣ card n)
    (hk_le : ∀ w : InfinitePlace E, k ≤ μ w) (h_range : -(k : ℤ) ≤ card r - card n / 2)
    (h_zero : ThetaLargeVanishes 𝔠 W' V' σ') : ThetaLargeVanishes 𝔠 W V σ := by
  intro v hv y hy g
  -- Tate's integral of a suitable vector `v'` of `(W', V')` is a product of simple factors and the
  -- theta integral of `(W, V)` at `v`. Its value at `e + 1`, for `e = rk V - rk W / 2`, where these
  -- factors are non-zero, is a constant term of the theta integral of `(W', V')`, hence zero.
  let I : ℂ := thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g
  obtain ⟨B, hB_pos, hB_analytic, h_image⟩ :=
    exists_thetaLarge_cone_eq_mul A X μ σ hn_even
  -- For `x > 0` the theta integral of `(W, V)` at the cone integral of `v'` is `B x * I`.
  obtain ⟨v', hv', h_cone⟩ := h_image v hv
  -- `Λ` continues the L-function `x ↦ 𝔠.character.L 𝔠.ramifiedPlaces x` analytically to `x > -k`.
  obtain ⟨Λ, hΛ_analytic, hΛ_eq, hΛ_ne⟩ := exists_analytic_extension_ne_zero hk_le 𝔠
  obtain ⟨a, ha_pos, h_zeta⟩ := exists_zetaIntegral A X σ' σ hn_even μ
  obtain ⟨ε, hε_norm, h_zeta_char⟩ := h_zeta 𝔠
  let P (x : ℝ) : ℝ :=
    ideleAbs (WeilData.scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ^ (x - 1 / 2)
  let e : ℤ := card r - card n / 2
  obtain ⟨𝒵, h𝒵_analytic, h_constantTerm_eq, h_tate_eq⟩ :
      ∃ 𝒵 : ℝ → ℂ, AnalyticOnNhd ℝ 𝒵 univ ∧ planeConstantTerm 𝔠 V' A σ' v' y 1 g = 𝒵 (e + 1) ∧
        ∀ (β : Bool) (x : ℝ), 1 ≤ x → 𝒵 (cond β x (1 - x)) =
          ε β * P x * 𝔠.character.L 𝔠.ramifiedPlaces x *
            thetaLarge W V 𝔠 (∫ p, coneIntegrand A X μ β x v' p ∂Measure.haar.prod Measure.haar)
              (stdRowDatum σ 𝔠.semilocalChar y) g :=
    h_zeta_char v' hv' y hy 1 g (Or.inl rfl)
  -- For `x ≥ 1`, hence for `x > -k`, Tate's integral of `v'` is `ε P(x) Λ(x) B(x) I`.
  let R (x : ℝ) : ℂ := ε true * P x * Λ x * (B x * I)
  have h_product : EqOn 𝒵 R (Ioi (-(k : ℝ))) := by
    have h_analytic : AnalyticOnNhd ℝ R (Ioi (-(k : ℝ))) := fun x hx ↦
      ((analyticAt_const.mul (analyticAt_ideleAbs_rpow_mul_prod_rpow 𝔠 x)).mul
        (hΛ_analytic x hx)).mul ((hB_analytic x (mem_univ x)).mul analyticAt_const)
    have h_two_mem : (2 : ℝ) ∈ Ioi (-(k : ℝ)) :=
      mem_Ioi.2 ((neg_nonpos.2 k.cast_nonneg).trans_lt two_pos)
    refine (h𝒵_analytic.mono (subset_univ _)).eqOn_of_preconnected_of_eventuallyEq h_analytic
      isPreconnected_Ioi h_two_mem ?_
    filter_upwards [Ici_mem_nhds one_lt_two] with x hx
    -- For `β = true`, `cond β x (1 - x)` is `x` and the integral of `coneIntegrand` is `cone`.
    simp only [R, I]
    rw [hΛ_eq x hx, ← h_cone x (one_pos.trans_le hx) 𝔠 y g]
    exact h_tate_eq true x hx
  -- At `e + 1` it is the constant term of a function that vanishes.
  have h_lower : -(k : ℤ) < e + 1 := by omega
  have h_tate_zero : 𝒵 (e + 1 : ℤ) = 0 := by
    have h_int := hy.mul (adaptedFrame 𝔠.readsAt A).blockRelations.isIntMatrix_dualI
    simp [← h_constantTerm_eq, planeConstantTerm, h_zero v' hv' _ h_int]
  -- Every factor other than `I` is non-zero there.
  have h_R_zero : R (e + 1 : ℤ) = 0 :=
    (h_product (mem_Ioi.2 (mod_cast h_lower))).symm.trans h_tate_zero
  have hε_ne : ε true ≠ 0 := norm_pos_iff.1 ((ha_pos true).trans_eq (hε_norm true).symm)
  have hP_pos : 0 < P (e + 1 : ℤ) := mul_pos (Real.rpow_pos_of_pos ideleAbs_pos _)
    (Finset.prod_pos fun w _ ↦ Real.rpow_pos_of_pos (by simp [FinPlace.q_bounds]) _)
  show I = 0
  simpa only [R, mul_eq_zero, Complex.ofReal_eq_zero, hε_ne, hP_pos.ne', hΛ_ne _ h_lower,
    (hB_pos _).ne', false_or] using h_R_zero

/-- Descent along any positive number `j` of hyperbolic planes `H`. Let the hermitian space `W'`
have the rank and number of negative signs of `W ⊕ H ^ j`, and let `V'` have the number of negative
signs of `V ⊕ H ^ j`; its rank is then that of `V ⊕ H ^ j` too, by `σ` and `σ'`. Let `W` be of even
rank and `-k ≤ rk V - rk W / 2`, where `k ≤ μ w` at every infinite place `w` and `μ` is the weight
of the split tame character `𝔠`.

If at every point of the unitary group of `W'` the theta integral of `(W', V')` vanishes on all
Schwartz vectors and all data `stdRowDatum σ' 𝔠.semilocalChar y'`, then at every point of the
unitary group of `W` that of `(W, V)` vanishes on all Schwartz vectors and all data
`stdRowDatum σ 𝔠.semilocalChar y`. Integrality at the ramified places of `𝔠` is the only condition
on the matrices `y'` and `y`; their rows are indexed by `b`, and `σ`, `σ'` order these rows and
those indexed by the basis of `V`, respectively `V'`, into a square matrix. -/
theorem ThetaLargeVanishes.of_add_planes {k : ℕ} {W' : Space E n' s'} {V' : Space E r' t'}
    {σ' : b ⊕ r' ≃ n'} (h_zero : ThetaLargeVanishes 𝔠 W' V' σ')
    (hk_le : ∀ w : InfinitePlace E, k ≤ μ w) {j : ℕ} (hj : 1 ≤ j) (W : Space E n s)
    (V : Space E r t) (σ : b ⊕ r ≃ n) (hn_even : 2 ∣ card n)
    (h_range : -(k : ℤ) ≤ card r - card n / 2) (h_rank : card n' = card n + 2 * j)
    (h_negCount_W : negCount s' = j + negCount s) (h_negCount_V : negCount t' = j + negCount t) :
    ThetaLargeVanishes 𝔠 W V σ := by
  induction j, hj using Nat.le_induction generalizing n r with
  | base =>
    have h_card_W : card b + card r = card n := card_sum.symm.trans (card_congr σ)
    have h_card_W' : card b + card r' = card n' := card_sum.symm.trans (card_congr σ')
    obtain ⟨W₁, A, _⟩ := exists_isBaseAdapted Unit W s' (by simp [h_rank]) (by simp [h_negCount_W])
    have h_rank_V : card r' = card r + 2 := by omega
    obtain ⟨V₁, X, _⟩ :=
      exists_isBaseAdapted Unit V t' (by simp [h_rank_V]) (by simp [h_negCount_V])
    exact (h_zero.congr_spaces W₁ V₁).of_add_plane A X σ hn_even hk_le h_range
  | succ j _ ih =>
    -- Descend to `(H ⊕ W, H ⊕ V)`, then remove the last plane.
    have h_card : card (b ⊕ r) = card n := card_congr σ
    let τ : b ⊕ (Unit ⊕ Unit) ⊕ r ≃ (Unit ⊕ Unit) ⊕ n := equivOfCardEq (by simp +arith [← h_card])
    -- One plane raises each rank by two and each number of negative signs by one.
    have h_card_W : card ((Unit ⊕ Unit) ⊕ n) = card n + 2 := by simp +arith
    have h_card_V : card ((Unit ⊕ Unit) ⊕ r) = card r + 2 := by simp +arith
    have h_neg_W : negCount (Sum.elim (hyperbolicSigns Unit) s) = negCount s + 1 :=
      negCount_sumElim_hyperbolicSigns_unit s
    have h_neg_V : negCount (Sum.elim (hyperbolicSigns Unit) t) = negCount t + 1 :=
      negCount_sumElim_hyperbolicSigns_unit t
    have h_above : ThetaLargeVanishes 𝔠 (hyperbolicSum Unit W) (hyperbolicSum Unit V) τ :=
      ih (hyperbolicSum Unit W) (hyperbolicSum Unit V) τ (by omega) (by omega) (by omega)
        (by omega) (by omega)
    exact h_above.of_add_plane (removePlanes Unit W) (removePlanes Unit V) σ hn_even hk_le h_range

end New.Exchange

end
end GrhPort8
