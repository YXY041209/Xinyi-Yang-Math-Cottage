module

public import GrhPort.G418_11
public import GrhPort.G351_7
public import GrhPort.G246_9
public import GrhPort.G364_8
public import Lib.Base
public import GrhPort.G389_6
public import GrhPort.G222_8
public import GrhPort.G395_9
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import GrhPort.G372_8
public import GrhPort.G404_7
public import Lib.Adelic.Hecke.Basic

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.Weil.MixedModel.Slices
section GrhPort0

/-!
# Real, named and finite slices of data in the mixed model of an adapted splitting

For a splitting `D` of `V` over `V₀` adapted at the point 1 in a basis `t` (`D.IsAdapted 1 t`), the
adelic mixed model separates into a real part and a finite part. Vectors named by a function `Φ` of
their components at finitely many finite places have slices that are scalar multiples of named
vectors when `Φ` factors in an adapted frame. For `Φ` standard in an integral frame, orthogonality
of characters then gives the source term explicitly.

## Main definitions and results

* `New.Space.Splitting.IsAdapted.mixedModel`: the mixed Schrödinger–Fock model v ↦ v[a]
  (`New.Fock.MixedModel`) at the infinite places that D induces.
* `New.Exchange.zeroTerm_integrated`: the zero term of v ⊗ f is v[0] ⊗ (zero term of f°).
* `New.Exchange.slice_integrated`: the slice at `(t⁻¹)ᴴ x` of v ⊗ f is the real slice of v at
  the real part of x tensored with the slice of f° at the finite part.
* `New.Exchange.ReadsAt.lift`: a chosen continuous additive section of the map `π` that reads the
  components at `S`.
* `New.Exchange.slice_localDatum`: if `Φ` factors in an adapted frame, a slice is a scalar times
  a named vector.
* `New.Exchange.adaptedFrame`: a base-adapted splitting gives, through `π`, an integral frame over
  `F` in three blocks.
* `New.Exchange.ReadsAt.homSlice_localDatum`: the source term of `v ⊗ Φ` for `Φ` that is standard
  in that frame at the matrices whose first block is `π` of the finite part of the given point.

Notions from other files:
* `New.Space.Splitting`: A decomposition V = (lE^p ⊕ kE^p) ⊥ ιV₀ over E: isotropic frames l, k with
  l*Jk = 1 for the hermitian form J of V, an isometry ι from V₀ orthogonal to both, and
  rk V = rk V₀ + 2p.
* `New.Space.Splitting.IsAdapted`: `D.IsAdapted g t` says that the matrix g⁻¹(l tᴴ⁻¹, k t, ι) of
  adelic frames has orthonormal columns at the infinite places and integral finite part.
* `New.𝔸`: The product of one copy of ℂ for each infinite place of E with the finite adeles 𝔸_f:
  the adele ring of E when E is totally complex.
* `New.Space.Splitting.slice`: the slice `f ↦ f[x]` at `x ∈ 𝔸^p`, a bounded map from 𝒮(V) to
  𝒮(V₀).
* `New.Exchange.IsBaseAdapted`: The adelic frame (l, k, ι) of the splitting has orthonormal columns
  at every infinite place and integral entries at every finite place.
* `New.Exchange.IntegralFrame`: An integral invertible matrix cut into column blocks (K I L), with
  its integral inverse cut into row blocks K′, I′, L′. `adaptedFrame h D` is the frame (k, ι, l) of
  an adapted splitting read through π.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

noncomputable section

namespace New.Exchange

/-!
## The real mixed model of an adapted splitting

Conventions: `New.Space.integrated V v f` = v ⊗ f is the integral of v(y) ϱ(y) f over the real
vectors y, so it puts the Fock vector v in place of the real vacuum. f° = `New.Space.projReal V f`
is the real vacuum projection.
-/

section AdaptedMixedModel

open Matrix NumberField WeilData Fock Space Splitting Prod Heisenberg IsVacuum

variable {E : Type _} [Field E] [CMType E] [WeilData E] {n n₀ p : Type} [Fintype n] [DecidableEq n]
  [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
  {V : Space E n s} {V₀ : Space E n₀ s₀} {D : V.Splitting V₀ p} {t : GL p (𝔸 E)}

@[simp]
lemma scaleIdele_fst_apply_ne_zero (v : InfinitePlace E) : (scaleIdele E).val.1 v ≠ 0 :=
  Units.ne_zero _

/-- For a splitting adapted at `1`, the nonzero constant `c` such that the mixed term `D.slice x` at
`x` of the vacuum of `V` is `c * ‖vacuumFn (tᴴ x)‖ ^ 2` times the vacuum of `V₀`
(`slice_vacElem_eq_vacuumFactor_smul`). It is chosen from `IsAdapted.slice_omega_vacElem`. -/
noncomputable def vacuumFactor (h : D.IsAdapted 1 t) : ℂˣ :=
  Units.mk0 h.slice_omega_vacElem.choose h.slice_omega_vacElem.choose_spec.1

/-- The defining property of `vacuumFactor`: if the splitting `D` of `V` over `V₀` is adapted at
`1` in the basis `t`, the mixed term at `x` of the vacuum of `V` is
`vacuumFactor hD * ‖vacuumFn (tᴴ x)‖ ^ 2` times the vacuum of `V₀`, where `vacuumFn` is the standard
vacuum function on adelic vectors. -/
lemma slice_vacElem_eq_vacuumFactor_smul (hD : D.IsAdapted 1 t) (x : p → 𝔸 E) :
    D.slice x V.vacElem =
      ((vacuumFactor hD : ℂ) * (‖vacuumFn (t.valᴴ *ᵥ x)‖ : ℂ) ^ 2) • V₀.vacElem := by
  simpa [vacuumFactor] using hD.slice_omega_vacElem.choose_spec.2 x

/-- If `D` is adapted at `1`, two vectors `v` and `u` of the Fock space of `V₀` are equal as soon
as `V₀.integrated v` and `V₀.integrated u` (the operators `f ↦ v ⊗ f`) agree on all zero terms
`D.zeroTerm (V.projReal f)` of projections on the real vacuum of `V`. -/
lemma eq_of_integrated_zeroTerm_eq (hD : D.IsAdapted 1 t) {v u : fockSpace (realSigns E s₀)}
    (h_eq : ∀ f : 𝒮 V, V₀.integrated v (D.zeroTerm (V.projReal f)) =
      V₀.integrated u (D.zeroTerm (V.projReal f))) :
    v = u := by
  -- At the vacuum, whose zero term is a nonzero multiple of the vacuum of `V₀`, the hypothesis says
  -- that `V₀.integrated (v - u)` kills `V₀.vacElem`; now take inner products.
  have h_zeroTerm : D.zeroTerm V.vacElem = (vacuumFactor hD : ℂ) • V₀.vacElem := by
    simpa [← slice_zero, vacuumFn] using slice_vacElem_eq_vacuumFactor_smul hD 0
  have h_kill : V₀.integrated (v - u) V₀.vacElem = 0 := by
    simpa [h_zeroTerm, sub_eq_zero] using h_eq V.vacElem
  refine sub_eq_zero.1 (eq_zero_of_modelInner_self (?_ : fockInner (v - u) (v - u) = 0))
  simpa [h_kill, -map_sub] using
    (V₀.dataInner_integrated (v - u) (v - u) V₀.vacElem V₀.vacElem).symm

/-- The mixed Schrödinger–Fock model at the infinite places of a splitting `D` adapted at `1` in
the basis `t`. Its three blocks of directions are the real parts of `l tᴴ⁻¹`, `ι` and `k t`. The
slice at `a` is the translation by `l tᴴ⁻¹ a` followed by the map of Fock spaces that the zero term
induces (`New.Space.Splitting.IsAdapted.exists_apply_zero_omega_integrated_eq`). -/
@[local simp]
noncomputable def _root_.New.Space.Splitting.IsAdapted.mixedModel (h : D.IsAdapted 1 t) :
    MixedModel (realSigns E s) (realSigns E s₀) (InfinitePlace E × p) := by
  -- `T` is the map of Fock spaces with `D.zeroTerm (V.integrated v f) = V₀.integrated (T v)
  -- (D.zeroTerm (V.projReal f))` (`hT`). The two laws of `slice` are tested against such vectors by
  -- `eq_of_integrated_zeroTerm_eq`.
  choose T hT using by simpa [↓ Splitting.slice] using h.exists_apply_zero_omega_integrated_eq
                         isMixedLaw_slice
  refine
    { L := realMatrix (D.lAdelic * t⁻¹.1ᴴ)
      K := realMatrix (D.kAdelic * t.1)
      I := realMatrix D.iAdelic
      slice a := T.comp (realHeisenbergOp (realMatrix (D.lAdelic * t⁻¹.1ᴴ) *ᵥ a))
      exists_decomp :=
        ⟨realMatrix (t.1ᴴ * D.lCoord), realMatrix D.iCoord, realMatrix (t⁻¹.1 * D.kCoord),
          fun y ↦ ?_⟩
      slice_realHeisenbergOp a a' w b v := eq_of_integrated_zeroTerm_eq h fun f ↦ ?_
      slice_vac a := eq_of_integrated_zeroTerm_eq h ?_ }
  · -- The real part of the adelic decomposition of the identity, read through the injective
    -- `realVec`.
    apply (injective_iff_map_eq_zero (realVec (E := E))).2 (by simp_all [realVec, funext_iff])
    have h_vec : (D.lAdelic * D.lCoord + D.iAdelic * D.iCoord + D.kAdelic * D.kCoord) *ᵥ realVec y =
        realVec y := by
      rw [add_rotate, add_comm (D.iAdelic * _), D.sum_frame_mul_coord_eq_one, one_mulVec]
    simpa [↓map_add, ↓ realVec_realMatrix_mulVec, ↓ conjTranspose_nonsing_inv, Matrix.mul_assoc,
      add_mulVec] using h_vec
  · -- Write the real bicharacter as the adelic one; then the claim is the adelic law
    -- `isMixedLaw_slice` at real vectors.
    have h_β (x y : InfinitePlace E × p → ℂ) :
        (stdAddChar E (toAdele (j / 2) * Star.star (realVec y) ⬝ᵥ realVec x) : ℂ) =
          (realHeisenberg 1).β x y := by
      simpa [↓ adelicHeisenberg] using! (adelicSum E (n := p) 1).beta_equiv (x, 0) (y, 0)
    rw [two_nsmul a, add_assoc a a a', ← h_β]
    simpa [← hT, ↓ conjTranspose_nonsing_inv, ↓ integrated_realHeisenbergOp,
      ↓ realVec_realMatrix_mulVec, mulVec_add, ↓ Splitting.slice, ↓ adelicHeisenberg,
      ↓ star_mulVec_dotProduct] using
      D.isMixedLaw_slice (t⁻¹.1ᴴ *ᵥ _)
        (D.lAdelic *ᵥ t⁻¹.1ᴴ *ᵥ _ + D.iAdelic *ᵥ _ + D.kAdelic *ᵥ t.1 *ᵥ _) _
  · -- The vacuum becomes the Gaussian.
    simpa [← hT, ↓ integrated_realHeisenbergOp, ↓ realVec_realMatrix_mulVec, ↓ Splitting.slice]
      using h.omega_projReal_of_isMixedLaw isMixedLaw_slice _

/-- If `D` is adapted at `1`, the zero term of `v ⊗ f` (written `V.integrated v f`) is
`v' ⊗ f'`, where `v'` is the slice at `0` of `v` in the real mixed model and `f'` is the zero term
of the projection of `f` on the real vacuum. -/
lemma zeroTerm_integrated (hD : D.IsAdapted 1 t) (v : fockSpace (realSigns E s)) (f : 𝒮 V) :
    D.zeroTerm (V.integrated v f) =
      V₀.integrated (hD.mixedModel.slice 0 v) (D.zeroTerm (V.projReal f)) := by
  -- at the point `0` the slice is the map chosen in `mixedModel`
  simpa [↓ slice] using (hD.exists_apply_zero_omega_integrated_eq isMixedLaw_slice).choose_spec v f

/-- If `D` is adapted at `1` in the basis `t`, the mixed term at `(t⁻¹)ᴴ x` of `v ⊗ f` (written
`V.integrated v f`) is `v' ⊗ f'`, where `v'` is the slice of `v` in the real mixed model at the
real coordinates of `x` and `f'` is the mixed term at `(t⁻¹)ᴴ` times the finite part of `x` of the
projection of `f` on the real vacuum. -/
lemma slice_integrated (hD : D.IsAdapted 1 t) (x : p → 𝔸 E) (v : fockSpace (realSigns E s))
    (f : 𝒮 V) :
    D.slice (t⁻¹.valᴴ *ᵥ x) (V.integrated v f) =
      V₀.integrated (hD.mixedModel.slice (realCoord x) v)
        (D.slice (t⁻¹.valᴴ *ᵥ fun i : p ↦ (0, (x i).2)) (V.projReal f)) := by
  -- Split `x` into its real part, whose Heisenberg operator is absorbed into `v`, and its finite
  -- part, whose operator commutes with `integrated` and `projReal`; then apply
  -- `zeroTerm_integrated`.
  set xfin : p → 𝔸 E := fun i ↦ (0, (x i).2)
  set y : n → 𝔸 E := D.lAdelic *ᵥ t⁻¹.valᴴ *ᵥ xfin
  set a : InfinitePlace E × n → ℂ := realMatrix (D.lAdelic * t⁻¹.valᴴ) *ᵥ realCoord x
  have hy_real : ∀ i : n, (y i).1 = 0 := by simp [y, xfin, mulVec_eq_sum, ↓ fst_sum]
  have h_split : V.ϱ (D.lAdelic *ᵥ t⁻¹.valᴴ *ᵥ x) (V.integrated v f) =
      V.integrated (realHeisenbergOp a v) (V.ϱ y f) := by
    rw [integrated_realHeisenbergOp, ← V.rho_integrated v f hy_real]
    simp [a, y, xfin, ↓ realVec_realMatrix_mulVec, ← mulVec_add, realVec_realCoord_add, Rep.mul,
      ↓ star_mulVec_dotProduct, Matrix.mul_assoc, adelicHeisenberg]
  have h_proj : V.projReal (V.ϱ y f) = V.ϱ y (V.projReal f) :=
    (V.rho_integrated IsVacuum.vacElem f hy_real).symm
  calc D.slice (t⁻¹.valᴴ *ᵥ x) (V.integrated v f)
      = D.zeroTerm (V.integrated (realHeisenbergOp a v) (V.ϱ y f)) := by
        rw [slice, ContinuousLinearMap.comp_apply, h_split]
    _ = V₀.integrated (hD.mixedModel.slice 0 (realHeisenbergOp a v))
          (D.zeroTerm (V.ϱ y (V.projReal f))) := by rw [zeroTerm_integrated hD, h_proj]
    _ = V₀.integrated (hD.mixedModel.slice (realCoord x) v)
          (D.slice (t⁻¹.valᴴ *ᵥ xfin) (V.projReal f)) := by simp [a, y, slice]

end AdaptedMixedModel

/-!
## The real part of the terms along a line in each space

`New.Exchange.lineTermReal` is the map of Fock spaces that the operator `New.Exchange.lineTerm`
induces at the infinite places: a slice of the real mixed model
`New.Space.Splitting.IsAdapted.mixedModel` of the splitting `New.Exchange.lineTermSplitting`, taken
at a point supported on the last coordinate.
-/

section TwoLineRealPart

open NumberField

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
  [IsBaseAdapted A] [IsBaseAdapted X]

/-- For a source space with finite basis `n` and a character of weight `μ`, the weight
`⌊#n / 2⌋ - μ w` in which the real points of the target group act at the infinite place `w`. -/
abbrev targetWeight (n : Type) [Fintype n] (μ : InfinitePlace E → ℤ) (w : InfinitePlace E) : ℤ :=
  (Fintype.card n / 2 : ℕ) + (-μ) w

/-- For base-adapted splittings `A` of `W'` over `W` and `X` of `V'` over `V` along lines, the real
part of the operator `lineTerm A X β a` (`β` selects one of its two models): the slice, in the real
mixed model of the splitting `lineTermSplitting A X β` of `Hom(W', V')` over `Hom(W, V)`, at the
point with coordinates `a` on the last coordinate (the line) and `0` elsewhere. -/
@[irreducible]
noncomputable def lineTermReal (β : Bool) (a : InfinitePlace E → ℂ) :
    Fock.fockSpace (realSigns E (homSigns s' t')) →L[ℂ]
      Fock.fockSpace (realSigns E (homSigns s t)) :=
  (isAdapted_lineTermSplitting A X β).mixedModel.slice fun p ↦ a p.1 * p.2.isRight.toNat

end TwoLineRealPart

end New.Exchange

/-!
## The real slice of a datum in the mixed model

For an adapted splitting `D` of `X` into a hyperbolic part and `W₁` (`New.Space.Splitting`,
`New.Exchange.IsBaseAdapted`), a vector of the Fock space `New.PairFock` of the pair `(X, V)` is
read in the mixed model as a function of a matrix `x` with values in the Fock space of `(W₁, V)`.
-/

/-- The slice of a real datum for (X, V) at the real part of the adelic matrix x: its value in the
mixed model attached to the splitting of Hom(X, V) induced by the base-adapted splitting D of X
over W₁, a real datum for (W₁, V). -/
noncomputable def New.Exchange.realSlice {E : Type} [Field E] [CMType E] [WeilData E]
    {n a b m : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {r : m → ℤˣ}
    {X : Space E m r} {W₁ : Space E n s} (D : X.Splitting W₁ b) (V : Space E a t) [IsBaseAdapted D]
    (x : Matrix a b (𝔸 E)) : PairFock E r t →L[ℂ] PairFock E s t :=
  (isAdapted_homSource D V).mixedModel.slice fun p ↦ (matrixToVec x p.2).1 p.1

namespace New.Exchange

/-!
## Slices of named data in the mixed model

A vector of the global model is named by a function `Φ` of the components at a set `S` of finite
places (`New.Exchange.namedVector`). The components are read by a ring map `π : 𝔸f E →+* F`
(`New.Exchange.ReadsAt`) into a product of local fields `F` with integers `O`
(`New.SemilocalField`).
-/

section NamedSlices

open Matrix MeasureTheory SemilocalField Space Splitting WeilData stdLattice

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} {p : Type _} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r']
  [DecidableEq r'] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ}
  {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'} {T : Space E r t} {T' : Space E r' t'}
  {F : Type} [V : SemilocalField F] {S : Set (FinPlace E)} {π : 𝔸f E →+* F}

/-- A chosen continuous additive section of `π` that takes `π x` to `idem S * x`, where `idem S` is
the idempotent of `𝔸f E` that is 1 at the places of `S` and 0 elsewhere
(`ReadsAt.continuous_lift_and_apply_lift`). -/
def ReadsAt.lift (h : ReadsAt S π) : F →+ 𝔸f E := h.exists_section.2.choose

omit [WeilData E] in
lemma ReadsAt.continuous_lift_and_apply_lift (h : ReadsAt S π) :
    Continuous h.lift ∧ (∀ y : F, π (h.lift y) = y) ∧ ∀ x : 𝔸f E, h.lift (π x) = idem S * x :=
  h.exists_section.2.choose_spec

omit [WeilData E] in
lemma ReadsAt.continuous_lift (h : ReadsAt S π) : Continuous h.lift :=
  h.continuous_lift_and_apply_lift.1

omit [WeilData E] in
lemma ReadsAt.apply_lift (h : ReadsAt S π) (y : F) : π (h.lift y) = y := by
  obtain ⟨-, h_section, -⟩ := h.continuous_lift_and_apply_lift
  exact h_section y

omit [WeilData E] in
lemma ReadsAt.lift_apply (h : ReadsAt S π) (x : 𝔸f E) : h.lift (π x) = idem S * x := by
  obtain ⟨-, -, h_idem⟩ := h.continuous_lift_and_apply_lift
  exact h_idem x

/-- The additive character `y ↦ selfDualAddChar E (σ y)` of `F` (`selfDualAddChar E` is the
character of `𝔸f E` for which `Ô E` is self-dual), where `σ = h.lift` is a chosen section of `π`
with `σ (π x) = idem S * x`. -/
def ReadsAt.ψ (h : ReadsAt S π) : AddChar F ℂ := (selfDualAddChar E).compAddMonoidHom h.lift

lemma ReadsAt.psi_apply (h : ReadsAt S π) (z : 𝔸f E) : h.ψ (π z) = selfDualAddChar E (idem S * z) :=
  congrArg (selfDualAddChar E) (h.lift_apply z)

/-- If `π` reads the components at `S`, the induced character `h.ψ` of `F` has conductor the ring
of integers `O`: it is continuous, and `h.ψ (t * ·)` is trivial on `O` exactly for `t ∈ O`. -/
lemma ReadsAt.hasIntegralConductor_psi (h : ReadsAt S π) : HasIntegralConductor h.ψ := by
  refine ⟨continuous_selfDualAddChar.comp h.continuous_lift, fun t ↦ ?_⟩
  -- Write `t = π x`; the claim becomes the self-duality of `Ô E` for `idem S * x`.
  have π_surj : Function.Surjective π := fun y ↦ ⟨h.lift y, h.apply_lift y⟩
  obtain ⟨x, rfl⟩ := π_surj t
  rw [h.mem_iff, ← forall_selfDualAddChar_mul_eq_one_iff]
  constructor
  · intro h_triv u hu
    have hu_mem : π u ∈ O := (h.mem_iff u).2 (mul_mem (idem_mem_Ô S) hu)
    calc selfDualAddChar E (idem S * x * u) = h.ψ (π x * π u) := by
          rw [← map_mul, h.psi_apply, mul_assoc]
      _ = 1 := h_triv (π u) hu_mem
  · intro h_triv s hs
    obtain ⟨u, rfl⟩ := π_surj s
    calc h.ψ (π x * π u) = selfDualAddChar E (idem S * x * (idem S * u)) := by
          rw [← map_mul, h.psi_apply, mul_mul_mul_comm, idem_mul_self]
      _ = 1 := h_triv (idem S * u) ((h.mem_iff u).1 hs)

omit [WeilData E] [DecidableEq p] in
/-- If `π : 𝔸f E →+* F` reads the components at `S`, then applying it coordinatewise carries the
Haar measure of finite adelic vectors (mass one on the integral vectors), restricted to the
vectors integral at the places outside `S`, to the volume on `p → F`. -/
lemma ReadsAt.measurePreserving_comp (h : ReadsAt S π) :
    MeasurePreserving (fun b : p → 𝔸f E ↦ π ∘ b)
      ((latticeMeasure E p).restrict (integralBox p Sᶜ)) volume := by
  have π_cont : Continuous π := h.exists_section.1
  have h_meas : Measurable fun b : p → 𝔸f E ↦ π ∘ b := by fun_prop
  refine ⟨h_meas, ?_⟩
  -- Translations by the lifts `h.lift ∘ z` preserve the box, so the image measure is proportional
  -- to the volume; the preimage of `O ^ p` in the box is the lattice, and both have mass one.
  have h_lift :
      HasAddStableLifts (π.toAddMonoidHom.compLeft p) (integralBox p Sᶜ : Set (p → 𝔸f E)) :=
    fun z ↦ ⟨h.lift ∘ z, by
      simp [mem_integralBox, idem_compl, sub_mul, ← h.lift_apply, h.apply_lift, funext_iff]⟩
  have h_pre : (fun b : p → 𝔸f E ↦ π ∘ b) ⁻¹' Set.univ.pi (fun _ ↦ (O : Subring F)) ∩
      (integralBox p Sᶜ : Set (p → 𝔸f E)) = stdLattice E p := by
    simp [← integralBox_compl_inter (S := S), Set.ext_iff, h.mem_iff, mem_integralBox, and_comm]
  have h_proportional :
      (volume : Measure (p → F)) (Set.univ.pi fun _ ↦ (O : Subring F)) •
          ((latticeMeasure E p).restrict (integralBox p Sᶜ)).map (fun b : p → 𝔸f E ↦ π ∘ b) =
        latticeMeasure E p (stdLattice E p) • (volume : Measure (p → F)).neg := by
    rw [← h_pre]
    exact measure_smul_map_restrict_eq_smul_neg (latticeMeasure E p) volume h_meas
      isOpen_integralBox.measurableSet h_lift (.univ_pi fun _ ↦ isCompact_O.measurableSet)
  simpa [volume_O, volume_pi, latticeMeasure_stdLattice] using h_proportional

open scoped Classical in
/-- Suppose that at the points with coordinates `(π x, z, y)` in the frame `D.frameAt 1 u` a
continuous function `Φ` is the product of the `f i (z i)`, cut off to `O`, times `Ψ y`. Then the
partial Fourier integral `sliceDatum` of `Φ` at the finite part of `x` is the product of the Fourier
integrals of the `f i` over `O` times `Ψ`. -/
lemma ReadsAt.sliceDatum_eq_prod_setIntegral_smul (h : ReadsAt S π)
    {D : (W'.hom T').Splitting (W.hom T) p} {u : GL p (𝔸 E)} {Φ : Matrix r' n' F → ℂ}
    (hΦ_cont : Continuous Φ) (x : p → 𝔸 E) {Ψ : Matrix r n F → ℂ} (f : p → F → ℂ)
    (h_prod : ∀ (y : Matrix r n F) (z : p → F),
      Φ (vecToMatrix ((D.frameAt 1 u).map (fun a : 𝔸 E ↦ π a.2) *ᵥ
          ((fun a : 𝔸 E ↦ π a.2) ∘ x ⊕ᵥ z ⊕ᵥ matrixToVec y))) =
        (∏ i : p, if z i ∈ O then f i (z i) else 0) * Ψ y) :
    D.sliceDatum S 1 u (fun y : r' × n' → 𝔸f E ↦ Φ ((vecToMatrix y).map π))
        (fun i : p ↦ (x i).2) =
      (∏ i : p, ∫ t : F in V.O, h.ψ (π (Star.star (x i).2) * t) * f i t) •
        fun y : r × n → 𝔸f E ↦ Ψ ((vecToMatrix y).map π) := by
  ext y
  let c : p → F := fun i ↦ π (Star.star (x i).2)
  let g : (p → F) → ℂ := fun z ↦ (∏ i, h.ψ (c i * z i)) *
    Φ (vecToMatrix ((D.frameAt 1 u).map (fun a : 𝔸 E ↦ π a.2) *ᵥ
      ((fun a : 𝔸 E ↦ π a.2) ∘ x ⊕ᵥ z ⊕ᵥ matrixToVec ((vecToMatrix y).map π))))
  have hg : Continuous g := by
    have hψ_cont : Continuous h.ψ := h.hasIntegralConductor_psi.1
    simp only [g, vecToMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    fun_prop
  have hψ_sum (z : p → F) : h.ψ (∑ i, z i) = ∏ i, h.ψ (z i) :=
    map_prod h.ψ.toMonoidHom (fun i ↦ Multiplicative.ofAdd (z i)) Finset.univ
  have h_factor (z : p → F) : g z = (∏ i, Set.indicator (V.O : Set F)
      (fun t ↦ h.ψ (c i * t) * f i t) (z i)) * Ψ ((vecToMatrix y).map π) := by
    simp [g, h_prod, Set.indicator_apply, ← mul_assoc, ← Finset.prod_mul_distrib]
  -- the integrand of `sliceDatum` is `g ∘ π`; by `h_prod`, `g` factors over the coordinates
  calc D.sliceDatum S 1 u (fun y ↦ Φ ((vecToMatrix y).map π)) (fun i ↦ (x i).2) y
      = ∫ b : p → 𝔸f E in (integralBox p Sᶜ : Set (p → 𝔸f E)),
          g (π ∘ b) ∂latticeMeasure E p := by
        simp [g, c, sliceDatum, finFrameVector, ← h.psi_apply, ↓dotProduct_smul, vecToMatrix,
          Matrix.map, dotProduct, mulVec, hψ_sum, matrixToVec]
    _ = ∫ z, g z := h.measurePreserving_comp.hasLaw.integral_comp hg.aestronglyMeasurable
    _ = (∏ i, ∫ t : F in V.O, h.ψ (c i * t) * f i t) * Ψ ((vecToMatrix y).map π) := by
      simp only [h_factor, integral_mul_const, integral_fintype_prod_volume_eq_prod,
        integral_indicator isCompact_O.measurableSet]

open scoped Classical in
/-- The slice `D.slice` at `u⁻¹ᴴ (scaleIdele E • x)` of a datum `v ⊗ Φ` (`localDatum`: real
part `v`, named by the Schwartz–Bruhat function `Φ` of the components read through `π`;
`scaleIdele E` is the fixed scaling idele). Here `D` is adapted in the basis `u`, with adelic frame
`D.frameAt 1 u`. Suppose that at the points with coordinates `(π x, z, y)` in this frame the
function `Φ` is the product of the `f i (z i)`, cut off to `O`, times `Ψ y`. Then the slice is the
datum of `Ψ` and of the real slice of `v`, times the constant `vacuumFactor` (replaced by zero
unless the finite part of `x` is integral off `S.conjClosure`) and the Fourier integrals of the
`f i` over `O`. -/
lemma slice_localDatum (h : ReadsAt S π) {D : (W'.hom T').Splitting (W.hom T) p}
    {u : GL p (𝔸 E)} (hu : D.IsAdapted 1 u) {Φ : Matrix r' n' F → ℂ}
    {U : Set (Matrix r' n' F)} (hΦ : Φ ∈ schwartzBruhat U) (x : p → 𝔸 E) (v : PairFock E s' t')
    {Ψ : Matrix r n F → ℂ} (f : p → F → ℂ)
    (h_prod : ∀ (y : Matrix r n F) (z : p → F),
      Φ (vecToMatrix ((D.frameAt 1 u).map (fun a : 𝔸 E ↦ π a.2) *ᵥ
          ((fun a : 𝔸 E ↦ π a.2) ∘ x ⊕ᵥ z ⊕ᵥ matrixToVec y))) =
        (∏ i : p, if z i ∈ O then f i (z i) else 0) * Ψ y) :
    D.slice (u⁻¹.valᴴ *ᵥ scaleIdele E • x) (localDatum W' T' v Φ h) =
      ((if ∀ i : p, idem S.conjClosureᶜ * (x i).2 ∈ Ô E then (vacuumFactor hu : ℂ) else 0) *
          ∏ i : p, ∫ t : F in V.O, h.ψ (π (star (x i).2) * t) * f i t) •
        localDatum W T
          (hu.mixedModel.slice (fun q : NumberField.InfinitePlace E × p ↦ (x q.2).1 q.1) v)
          Ψ h := by
  -- `slice_integrated` splits off the real part. For the finite part,
  -- `omega_schrodingerOp_of_isMixedLaw` says that the slice of a named vector is the slice of the
  -- vacuum off `S.conjClosure` (the first factor), named by the partial Fourier integral
  -- `sliceDatum` at the places of `S` (the second factor and `Ψ`).
  let xf : p → 𝔸f E := fun i ↦ (x i).2
  have h_real : realCoord (scaleIdele E • x) = fun q ↦ (x q.2).1 q.1 := by
    simp [funext_iff, realCoord, Units.smul_def]
  have h_fin : (fun i ↦ (0, ((scaleIdele E • x) i).2)) = finVec xf := rfl
  have h_vac :
      D.slice (u.1⁻¹ᴴ *ᵥ finVec (idem S.conjClosureᶜ • xf))
          (ω (W'.hom T') 1 (W'.hom T').vacElem) =
        (if ∀ i, idem S.conjClosureᶜ * (x i).2 ∈ Ô E then (vacuumFactor hu : ℂ) else 0) •
          (W.hom T).vacElem := by
    have h_norm : ‖vacuumFn (u.1ᴴ *ᵥ u.1⁻¹ᴴ *ᵥ finVec (idem S.conjClosureᶜ • xf))‖ =
        if ∀ i, idem S.conjClosureᶜ * (x i).2 ∈ Ô E then 1 else 0 := by
      simp [vacuumFn, finVec, ← conjTranspose_mul, xf, apply_ite norm, Circle.norm_coe]
    rw [map_one, one_apply_eq_self, slice_vacElem_eq_vacuumFactor_smul hu, h_norm]
    split_ifs <;> simp
  have h_ev : D.sliceDatum S 1 u (fun y ↦ Φ ((vecToMatrix y).map π)) xf =
      (∏ i, ∫ t in V.O, h.ψ (π (star (x i).2) * t) * f i t) • fun y ↦ Ψ ((vecToMatrix y).map π) :=
    h.sliceDatum_eq_prod_setIntegral_smul hΦ.1.continuous x f h_prod
  have h_name :
      D.slice (u.1⁻¹ᴴ *ᵥ finVec xf) (ω (W'.hom T') 1
          ((W'.hom T').schrodingerOp S (fun y ↦ Φ ((vecToMatrix y).map π)) (W'.hom T').vacElem)) =
        (∏ i, ∫ t : F in V.O, h.ψ (π (star (x i).2) * t) * f i t) •
          (if ∀ i, idem S.conjClosureᶜ * (x i).2 ∈ Ô E then (vacuumFactor hu : ℂ) else 0) •
            (W.hom T).schrodingerOp S (fun y ↦ Ψ ((vecToMatrix y).map π)) (W.hom T).vacElem := by
    rw [hu.omega_schrodingerOp_of_isMixedLaw isMixedLaw_slice xf (W'.hom T').vacElem h.disjoint_star
      (h.isSchwartzBruhat hΦ), projOn_vacElem, h_vac, h_ev, ← smul_schrodingerOp, map_smul]
  simp only [map_one, one_apply_eq_self, ← coe_units_inv] at h_name
  rw [slice_integrated hu, projReal_eq_self_of_mem_finitePart (schrodingerOp_mem_finitePart ..),
    h_real,
    h_fin,
    mul_comm, mul_smul, ← map_smul, ← map_smul, h_name]

/-- For a base-adapted splitting `A`, the images under `π` of the finite parts of the adelic frame
`(k, ι, l)` and of its dual frame, as mutually inverse integral matrices over `F`. -/
def adaptedFrame (h : ReadsAt S π) (A : W'.Splitting W p) [k : IsBaseAdapted A] :
    IntegralFrame F n' n p where
  K := A.kAdelic.map (π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)))
  L := A.lAdelic.map (π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)))
  I := A.iAdelic.map (π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)))
  dualK := A.kCoord.map (π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)))
  dualL := A.lCoord.map (π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)))
  dualI := A.iCoord.map (π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)))
  isIntMatrix_and_mul_eq_one := by
                          -- The matrices are square by `A.card_eq`, so one of the two products
                          -- suffices. Three claims remain: the frame and its dual are integral, and
                          -- their product is one.
                          simp +arith [↓mul_eq_one_comm_of_card_eq _ n', A.card_eq, ← add_assoc,
                            fromCols_mul_fromRows]
                          obtain ⟨-, h_int⟩ := k.isOrthoIntegral
                          refine ⟨?_, ?_, ?_⟩
                          · -- the frame is integral
                            simp_all [IsIntMatrix, h.mem_iff, mul_mem]
                          · -- so is the dual frame, which is made of conjugate transposes of the
                            -- frame
                            simp_all [IsIntMatrix, h.mem_iff, mul_mem, kCoord, iCoord, lCoord,
                              star_mem_Ô, stdForm]
                          · -- apply `π` to the finite part of the decomposition of the identity
                            simpa [map_add, -RingHom.coe_comp] using! congrArg
                              (π.comp (RingHom.snd (NumberField.InfinitePlace E → ℂ)
                                (𝔸f E))).mapMatrix
                              A.sum_frame_mul_coord_eq_one

end NamedSlices

/-!
## Slices of data standard in an integral frame

`New.Exchange.ReadsAt.homSlice_localDatum` computes the term `New.Space.Splitting.homSlice` of a
datum `v ⊗ Φ` (`New.Exchange.localDatum`) for a base-adapted splitting `D`
(`New.Exchange.IsBaseAdapted`), when the function `Φ` of the components at `S` agrees with a
standard datum (`New.Exchange.IntegralFrame.stdDatum`) of the integral frame of `D` on the matrices
with the given first block.
-/

section FiniteSlices

open Matrix MeasureTheory SemilocalField Fintype WeilData IntegralFrame

variable {E : Type} [Field E] [CMType E] [WeilData E] {n : Type} {a : Type _} {b m : Type}
  [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}
  {F : Type} [SemilocalField F] {S : Set (FinPlace E)} {π : 𝔸f E →+* F}

/-- A matrix has entries in `O` exactly when its three blocks of coordinates in an integral frame
do. -/
lemma IntegralFrame.isIntMatrix_iff_blocks (A : IntegralFrame F m n b) (z : Matrix a m F) :
    IsIntMatrix O z ↔
      IsIntMatrix O (z * A.K) ∧ IsIntMatrix O (z * A.I) ∧ IsIntMatrix O (z * A.L) := by
  have h_blocks : A.BlockRelations := A.blockRelations
  refine ⟨fun hz ↦ ⟨hz.mul h_blocks.isIntMatrix_K, hz.mul h_blocks.isIntMatrix_I,
    hz.mul h_blocks.isIntMatrix_L⟩, fun ⟨hK, hI, hL⟩ ↦ ?_⟩
  obtain ⟨-, -, h_inverse, -⟩ := A.isIntMatrix_and_mul_eq_one
  have h_one : A.K * A.dualK + (A.I * A.dualI + A.L * A.dualL) = 1 := by
    rwa [fromCols_mul_fromRows, fromCols_mul_fromRows] at h_inverse
  rw [show z = z * A.K * A.dualK + (z * A.I * A.dualI + z * A.L * A.dualL) by
    simp only [Matrix.mul_assoc, ← Matrix.mul_add, h_one, Matrix.mul_one]]
  exact (hK.mul h_blocks.isIntMatrix_dualK).add
    ((hI.mul h_blocks.isIntMatrix_dualI).add (hL.mul h_blocks.isIntMatrix_dualL))

/-- The matrix with blocks of coordinates `k`, `w`, `l` in the frame `A` has first block `k`. -/
lemma IntegralFrame.blocks_mul_K (A : IntegralFrame F m n b) (k l : Matrix a b F)
    (w : Matrix a n F) : (k * A.dualK + l * A.dualL + w * A.dualI) * A.K = k := by
  simp [Matrix.add_mul, Matrix.mul_assoc, A.blockRelations.dualK_mul_K,
    A.blockRelations.dualL_mul_K,
    A.blockRelations.dualI_mul_K]

open scoped Classical in
/-- At the matrix with blocks of coordinates `k`, `w`, `l` in the frame `A`, the function
`A.stdDatum G` is `G (k, w)` if the three blocks are integral and `0` otherwise. -/
lemma IntegralFrame.stdDatum_blocks (A : IntegralFrame F m n b) (G : Matrix a (b ⊕ n) F → ℂ)
    (k l : Matrix a b F) (w : Matrix a n F) :
    A.stdDatum G (k * A.dualK + l * A.dualL + w * A.dualI) =
      if IsIntMatrix O k ∧ IsIntMatrix O w ∧ IsIntMatrix O l then G (fromCols k w) else 0 := by
  have h_blocks : A.BlockRelations := A.blockRelations
  have hI : (k * A.dualK + l * A.dualL + w * A.dualI) * A.I = w := by
    simp [Matrix.add_mul, Matrix.mul_assoc, h_blocks.dualK_mul_I, h_blocks.dualL_mul_I,
      h_blocks.dualI_mul_I]
  have hL : (k * A.dualK + l * A.dualL + w * A.dualI) * A.L = l := by
    simp [Matrix.add_mul, Matrix.mul_assoc, h_blocks.dualK_mul_L, h_blocks.dualL_mul_L,
      h_blocks.dualI_mul_L]
  simp only [stdDatum, A.isIntMatrix_iff_blocks (k * A.dualK + l * A.dualL + w * A.dualI),
    mul_fromCols,
    A.blocks_mul_K k l w, hI, hL]

open scoped Classical in
/-- Orthogonality of characters: the integral of `t ↦ h.ψ (c * t)` over `O` is `1` if `c` lies in
`O` and `0` otherwise, since `h.ψ` has conductor `O` and `O` has volume one. -/
lemma ReadsAt.setIntegral_psi_mul (h : ReadsAt S π) (c : F) :
    ∫ t : F in (O : Subring F), h.ψ (c * t) = if c ∈ O then 1 else 0 := by
  obtain ⟨-, h_conductor⟩ := h.hasIntegralConductor_psi
  simpa [volume_O, Measure.real, h_conductor] using
    setIntegral_char (ν := volume) (M := O.toAddSubgroup) isOpen_O (χ := fun t ↦ h.ψ (c * t))
      fun s t ↦ by rw [mul_add, h.ψ.map_add_eq_mul]

omit [WeilData E] in
/-- A finite adele `c` is integral exactly when it is integral off `S` and its conjugate, on the
conjugate of `S` (read by `π (star c)`), and on `S` (read by `π c`). -/
lemma ReadsAt.mem_Ô_iff (h : ReadsAt S π) (c : 𝔸f E) :
    c ∈ Ô E ↔ idem S.conjClosureᶜ * c ∈ Ô E ∧ π (Star.star c) ∈ O ∧ π c ∈ O := by
  have h_star : π (Star.star c) ∈ O ↔ idem (Star.star ⁻¹' S) * c ∈ Ô E := h.star.mem_iff c
  rw [h_star, h.mem_iff, idem_mul_mem_Ô, idem_mul_mem_Ô, idem_mul_mem_Ô, mem_Ô]
  refine ⟨fun hc ↦ ⟨fun w _ ↦ hc w, fun w _ ↦ hc w, fun w _ ↦ hc w⟩, ?_⟩
  rintro ⟨h_off, h_conj, h_on⟩ w
  by_cases hw : w ∈ S.conjClosure
  · exact hw.elim (h_on w) (h_conj w)
  · exact h_off w hw

open scoped Classical in
/-- Let `Φ` be a Schwartz–Bruhat function, and write `y` for the finite part of `x`. Suppose that
on the matrices `w` whose first block in the frame of `D` is `π y`, the function `Φ` is `G` of the
first two blocks if `w` is integral and `0` otherwise (`stdDatum`). Then `D.homSlice` (translate
by the map that is the given point on the `k`-frame, then take the zero term) of `v ⊗ Φ`
(`localDatum`) at `scaleIdele E • x` is zero unless `y` is integral; then it is `vacuumFactor`
times the real slice of `v` at `x` tensored with the function `z ↦ G (π y, z)` on integral `z`. -/
lemma ReadsAt.homSlice_localDatum [Fintype a] [DecidableEq a]
    (D : X.Splitting W₁ b) (V : Space E a t) (h : ReadsAt S π)
    [IsBaseAdapted D] {G : Matrix a (b ⊕ n) F → ℂ} {Φ : Matrix a m F → ℂ} {U : Set (Matrix a m F)}
    (hΦ : Φ ∈ schwartzBruhat U) (x : Matrix a b (𝔸 E)) (v : PairFock E r t)
    (h_std : ∀ w : Matrix a m F,
      w * (adaptedFrame h D).K =
          (x.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))).map π →
        Φ w = (adaptedFrame h D).stdDatum G w) :
    D.homSlice V (scaleIdele E • x) (localDatum X V v Φ h) =
      (if IsIntMatrix (Ô E) (x.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))) then
          (vacuumFactor (isAdapted_homSource D V) : ℂ) else 0) •
        localDatum W₁ V (realSlice D V x v)
          (fun z : Matrix a n F ↦ if IsIntMatrix O z then
            G (fromCols ((x.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))).map π) z)
          else 0) h := by
  -- Along the frame of `D`, with first block `π y`, the function `Φ` factors as indicators of `O`
  -- times `Ψ`. Then `slice_localDatum` applies, and orthogonality of characters evaluates the
  -- Fourier integrals.
  set y : Matrix a b (𝔸f E) := x.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E))
  set A : IntegralFrame F m n b := adaptedFrame h D
  let f : a × b → F → ℂ := fun i _ ↦ if π (matrixToVec y i) ∈ O then 1 else 0
  let Ψ : Matrix a n F → ℂ := fun z ↦ if IsIntMatrix O z then G (fromCols (y.map π) z) else 0
  -- the point at which `slice_localDatum` reads `Φ`, in the dual basis of the frame
  have h_point (w : Matrix a n F) (z : a × b → F) :
      vecToMatrix
          (((D.homSource V).frameAt 1 (adaptedHomBasis b V)).map (fun c : 𝔸 E ↦ π c.2) *ᵥ
            ((fun c : 𝔸 E ↦ π c.2) ∘ matrixToVec x ⊕ᵥ z ⊕ᵥ matrixToVec w)) =
        y.map π * A.dualK + vecToMatrix z * A.dualL + w * A.dualI := by
    ext i j
    -- both sides are sums over the same blocks, up to the order of the terms
    simp [frameAt_homSource, stdForm, dotProduct, mulVec, vecToMatrix, sum_prod_type, diagonal,
      apply_ite, Matrix.one_apply]
    ac_rfl
  -- that point has blocks `π y`, `w`, `vecToMatrix z`, so `h_std` and `stdDatum_blocks` evaluate
  -- `Φ`
  have h_factor (w : Matrix a n F) (z : a × b → F) :
      Φ (y.map π * A.dualK + vecToMatrix z * A.dualL + w * A.dualI) =
        (∏ i : a × b, if z i ∈ O then f i (z i) else 0) * Ψ w := by
    have h_prod : (∏ i : a × b, if z i ∈ O then f i (z i) else 0) =
        if IsIntMatrix O (y.map π) ∧ IsIntMatrix O (vecToMatrix z) then 1 else 0 := by
      simp only [f, ← ite_and, Fintype.prod_boole]
      simp [IsIntMatrix, forall_and, matrixToVec, vecToMatrix, and_comm]
    rw [h_std _ (A.blocks_mul_K (y.map π) (vecToMatrix z) w), A.stdDatum_blocks, h_prod]
    simp [Ψ, ← ite_and, and_assoc, and_comm]
  -- integrality off `S` and its conjugate, on the conjugate and on `S` is integrality everywhere
  have h_scalar (c : ℂ) :
      (if ∀ i : a × b, idem S.conjClosureᶜ * (matrixToVec x i).2 ∈ Ô E then c else 0) *
          ∏ i : a × b,
            ∫ t : F in (O : Subring F), h.ψ (π (Star.star (matrixToVec x i).2) * t) * f i t =
        if IsIntMatrix (Ô E) y then c else 0 := by
    have h_coord (i : a × b) : (matrixToVec x i).2 = matrixToVec y i := rfl
    have h_int : IsIntMatrix (Ô E) y ↔
        (∀ i : a × b, idem S.conjClosureᶜ * matrixToVec y i ∈ Ô E) ∧
          ∀ i : a × b, π (Star.star (matrixToVec y i)) ∈ O ∧ π (matrixToVec y i) ∈ O := by
      simp [IsIntMatrix, h.mem_Ô_iff (y _ _), forall_and, matrixToVec]
    have h_integral (i : a × b) :
        ∫ t : F in (O : Subring F), h.ψ (π (Star.star (matrixToVec y i)) * t) * f i t =
          if π (Star.star (matrixToVec y i)) ∈ O ∧ π (matrixToVec y i) ∈ O then 1 else 0 := by
      rw [integral_mul_const, h.setIntegral_psi_mul, ite_zero_mul_ite_zero, mul_one]
    simp only [h_coord, h_integral, h_int, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
  have h_scale : matrixToVec (scaleIdele E • x) = scaleIdele E • matrixToVec x := rfl
  have h_real : (isAdapted_homSource D V).mixedModel.slice
      (fun q : NumberField.InfinitePlace E × (a × b) ↦ (matrixToVec x q.2).1 q.1) v =
      realSlice D V x v := rfl
  rw [homSlice_eq_adapted_slice, h_scale, slice_localDatum h (isAdapted_homSource D V) hΦ
    (matrixToVec x) v f fun w z ↦ (congrArg Φ (h_point w z)).trans (h_factor w z), h_scalar, h_real]

end FiniteSlices

end New.Exchange

end

end GrhPort0

-- Lib.SiegelWeil.Tower.RealConeIntegral
section GrhPort1

/-!
# The real cone integral

The archimedean Tate integral of a Fock vector over the cone of real isotropic vectors of
`V' = V ⊕ H`, and its convergence in every moment for positive real exponents.

Throughout, `A` and `X` split a hyperbolic plane off `W'` and `V'`, with complements `W` and `V`.

* `PairFock E s t` is the Fock space of `Hom(W, V)` at the infinite places, the type
  `fockSpace (realSigns E (homSigns s t))` that `coneIntegrand` takes values in.
* `lineTermReal A X β a` maps the Fock space of `Hom(W', V')` to that of `Hom(W, V)`; it is the
  archimedean part of the term at `a` in Poisson's formula on the line, on the side that the Boolean
  `β` names.
* `fockMoment N v = ∫ (1 + ‖y‖) ^ N ‖v y‖ dy` is the `N`-th moment of `v`, and `IsSchwartzVector v`
  says that all moments of `v` are finite.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

namespace New.Exchange

open Matrix NumberField MeasureTheory Measure Fock Fintype Finset Real ENNReal Space
variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
  [IsBaseAdapted A] [IsBaseAdapted X] (μ : InfinitePlace E → ℤ)

/-- The idele with archimedean component `a` and finite component `1`. -/
abbrev realIdele (a : (InfinitePlace E → ℂ)ˣ) : (𝔸 E)ˣ :=
  a.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E))

omit [WeilData E] in
/-- The idele norm of the idele with archimedean component `a` and finite component `1` is
`∏ w, ‖a w‖ ^ 2`. -/
lemma ideleAbs_realIdele_eq_prod (a : (InfinitePlace E → ℂ)ˣ) :
    ideleAbs (realIdele a) = ∏ w : InfinitePlace E, ‖a.val w‖ ^ 2 := by
  simp [ideleAbs]

omit [WeilData E] in
lemma continuous_ideleAbs_realIdele :
    Continuous fun a : (InfinitePlace E → ℂ)ˣ ↦ ideleAbs (realIdele a) :=
  continuous_ideleAbs.comp ((Continuous.prodMk_left (Y := 𝔸f E) 1).units_map _)

/-- The integrand of the cone integral at `p = (k, a)`, with `k` in the maximal compact subgroup of
`U(V')`: the line term `lineTermReal A X β a` of `k v`, times the character
`∏ w, (a w / |a w|) ^ (2 μ w)` and the power `z` of the idele norm of `a`. Here `k` acts through its
archimedean component, as the element `(1, k)` of `U(W') × U(V')` in the Weil representation with
weight `targetWeight n' μ` on `U(V')` and `0` on `U(W')`. The two values of `β` give the terms on
the two sides of Poisson's formula on the line (`tsum_lineTerm`). -/
def coneIntegrand (β : Bool) (z : ℝ) (v : PairFock E s' t')
    (p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) : fockSpace (realSigns E (homSigns s t)) :=
  ((∏ w : InfinitePlace E, (p.2.val w / ‖p.2.val w‖) ^ (2 * μ w)) *
      (ideleAbs (realIdele p.2) ^ z : ℝ)) •
    lineTermReal A X β p.2 (realPairWeil (targetWeight n' μ) 0 (1, (p.1 : G E t').1) v)

/-- The cone integral: the real Tate integral of `v`, with exponent `z`, over the cone of the
isotropic vectors `k⁻¹ x a`, where `x` spans the isotropic line `X.k` of `V'`, `k` runs over the
maximal compact subgroup of `U(V')` and `a` over the archimedean ideles `(E ⊗ ℝ)ˣ`. -/
def cone (z : ℝ) (v : PairFock E s' t') : PairFock E s t :=
  ∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ, coneIntegrand A X μ true z v p ∂haar.prod haar

/-- The cone integral formed with the terms on the other side of Poisson's formula on the line. -/
def dualCone (z : ℝ) (v : PairFock E s' t') : PairFock E s t :=
  ∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ, coneIntegrand A X μ false z v p ∂haar.prod haar

/-- For `z > 0` the function `y ^ (2 z) (1 + log² y)` of `y > 0` is at most a constant times a power
of `1 + y`. -/
lemma exists_sq_rpow_mul_one_add_log_sq_le {z : ℝ} (hz : 0 < z) :
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ y : ℝ, 0 < y →
      (y ^ 2) ^ z * (1 + Real.log y ^ 2) ≤ C * (1 + y) ^ M := by
  let k : ℕ := 2 * ⌈z⌉₊
  refine ⟨1 + z⁻¹ ^ 2, k + 2, by positivity, fun y hy ↦ ?_⟩
  have h_one : (1 : ℝ) ≤ 1 + y := by linarith
  have h_pow : (y ^ 2) ^ z ≤ (1 + y) ^ k := by
    grw [show y ≤ 1 + y by linarith, pow_mul, ← Real.rpow_natCast _ ⌈z⌉₊]
    exact rpow_le_rpow_of_exponent_le (one_le_pow₀ h_one) (Nat.le_ceil z)
  -- For `y ≤ 1` use `|log y * y ^ z| ≤ z⁻¹`, for `y ≥ 1` use `0 ≤ log y ≤ y`.
  have h_log : (y ^ 2) ^ z * Real.log y ^ 2 ≤ z⁻¹ ^ 2 + (1 + y) ^ k * y ^ 2 := by
    obtain h_le | h_ge := le_total y 1
    · have h_small : |Real.log y * y ^ z| ≤ z⁻¹ := by
        simpa using (abs_log_mul_self_rpow_lt y z hy h_le hz).le
      calc (y ^ 2) ^ z * Real.log y ^ 2 = |Real.log y * y ^ z| ^ 2 := by
            rw [sq_abs, mul_pow, mul_comm, ← rpow_pow_comm hy.le]
        _ ≤ z⁻¹ ^ 2 + (1 + y) ^ k * y ^ 2 := le_add_of_le_of_nonneg (by gcongr) (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      gcongr
      exacts [log_nonneg h_ge, log_le_self hy.le]
  calc (y ^ 2) ^ z * (1 + Real.log y ^ 2) ≤ z⁻¹ ^ 2 * 1 + (1 + y) ^ k * (1 + y ^ 2) := by
        linarith [h_pow, h_log]
    _ ≤ z⁻¹ ^ 2 * (1 + y) ^ (k + 2) + (1 + y) ^ k * (1 + y) ^ 2 := by
        gcongr
        exacts [one_le_pow₀ h_one, by nlinarith]
    _ = (1 + z⁻¹ ^ 2) * (1 + y) ^ (k + 2) := by ring

omit [WeilData E] in
/-- For `z > 0` the power `(∏ w, ‖a w‖ ^ 2) ^ z` is at most a power of `1 + ‖a‖` times a constant
multiple of `∏ w, (1 + log² ‖a w‖)⁻¹`, for `a` with nonzero coordinates. -/
lemma exists_prod_norm_sq_rpow_le {z : ℝ} (hz : 0 < z) :
    ∃ (c : ℝ) (M : ℕ), 0 ≤ c ∧ ∀ a : (InfinitePlace E → ℂ)ˣ,
      (∏ w : InfinitePlace E, ‖a.val w‖ ^ 2) ^ z ≤
        (1 + ‖a.val‖) ^ M * (c * ∏ w : InfinitePlace E, (1 + Real.log ‖a.val w‖ ^ 2)⁻¹) := by
  obtain ⟨c, m, hc, h_log⟩ := exists_sq_rpow_mul_one_add_log_sq_le hz
  let d : ℕ := Fintype.card (InfinitePlace E)
  refine ⟨c ^ d, m * d, by positivity, fun a ↦ ?_⟩
  have h_place (w : InfinitePlace E) :
      (‖a.val w‖ ^ 2) ^ z ≤ (1 + ‖a.val‖) ^ m * c * (1 + log ‖a.val w‖ ^ 2)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity)]
    grw [h_log _ (norm_pos_iff.2 (piUnits_val_apply_ne_zero a w)), norm_le_pi_norm, mul_comm]
  rw [← finsetProd_rpow _ _ (by simp) z]
  calc ∏ w, (‖a.val w‖ ^ 2) ^ z ≤ ∏ w, (1 + ‖a.val‖) ^ m * c * (1 + log ‖a.val w‖ ^ 2)⁻¹ := by
        gcongr with w
        exact h_place w
    _ = (1 + ‖a.val‖) ^ (m * d) * (c ^ d * ∏ w, (1 + log ‖a.val w‖ ^ 2)⁻¹) := by
        rw [prod_mul_distrib, prod_const, card_univ, mul_pow, ← pow_mul, mul_assoc]

/-- The line term `lineTermReal A X β a v`, the slice of the Fock vector `v` at the point `a` of the
isotropic line, decays rapidly in `a`, in every moment: `(1 + ‖a‖) ^ M` times its `N`-th moment
`fockMoment N` is at most a finite constant, independent of `a` and `v`, times the `(N + M)`-th
moment of `v`. -/
lemma exists_fockMoment_lineTermReal_le (β : Bool) (N M : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : InfinitePlace E → ℂ) (v : PairFock E s' t'),
      (1 + ‖a‖ₑ) ^ M * fockMoment N (lineTermReal A X β a v) ≤ C * fockMoment (N + M) v := by
  -- The bound holds in the mixed model through which `lineTermReal` is defined, at the point `y`
  -- with coordinate `a w` at `(w, .inr _)` and `0` elsewhere.
  obtain ⟨C, hC, h_slice⟩ : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (y : InfinitePlace E × LineIndex n r → ℂ) (v : PairFock E s' t'),
        (1 + ‖y‖ₑ) ^ M * fockMoment N ((isAdapted_lineTermSplitting A X β).mixedModel.slice y v) ≤
          C * fockMoment (N + M) v :=
    (isAdapted_lineTermSplitting A X β).mixedModel.exists_fockMoment_slice_le N M
  refine ⟨C, hC, fun a v ↦ ?_⟩
  let y : InfinitePlace E × LineIndex n r → ℂ := fun p ↦ a p.1 * p.2.isRight.toNat
  have h_norm : ‖a‖ₑ ≤ ‖y‖ₑ :=
    enorm_le_iff_norm_le.2 <| (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun w ↦ by
      simpa [y] using norm_le_pi_norm y (w, .inr 0)
  calc (1 + ‖a‖ₑ) ^ M * fockMoment N (lineTermReal A X β a v)
      ≤ (1 + ‖y‖ₑ) ^ M * fockMoment N (lineTermReal A X β a v) := by grw [h_norm]
    _ ≤ C * fockMoment (N + M) v := by
        rw [lineTermReal]
        exact h_slice y v

/-- The `N`-th moment of the cone integrand at `(k, a)` is `(∏ w, ‖a w‖ ^ 2) ^ z` times the moment
of the line term at `a` of `k v`: the phases and determinants have modulus `1`. On the right the
archimedean component `(k : G E t').1` of `k`, paired with `1 : GInf E s'` on the `W'` side, acts on
`Hom(W', V')` by composition (`pairHomInf`), and on the Fock space by the Weil representation
`realWeil`. -/
lemma fockMoment_coneIntegrand (β : Bool) (z : ℝ) (v : PairFock E s' t') (N : ℕ)
    (k : maxCompact E t') (a : (InfinitePlace E → ℂ)ˣ) :
    fockMoment N (coneIntegrand A X μ β z v (k, a)) =
      ‖(∏ w : InfinitePlace E, ‖a.val w‖ ^ 2) ^ z‖ₑ * fockMoment N
        (lineTermReal A X β a (realWeil (pairHomInf ((1 : GInf E s'), (k : G E t').1)) v)) := by
  simp only [coneIntegrand, realPairWeil_apply_apply, map_smul, smul_smul, fockMoment_smul,
    ideleAbs_realIdele_eq_prod]
  congr 1
  exact enorm_eq_iff_norm_eq.2 (by simp)

/-- Let `A` and `X` be base-adapted splittings, by one hyperbolic plane, of `W'` over `W` and of
`V'` over `V`. For `p = (k, a)`, with `k` in the maximal compact subgroup of `U(V')` and
`a ∈ (InfinitePlace E → ℂ)ˣ`, `coneIntegrand A X μ β z v p` is the line term `lineTermReal A X β a`
of `k v` (`k` acting through the Weil representation), times `∏ w, (a w / |a w|) ^ (2 μ w)` and the
`z`-th power of the idele norm of `a`. For `z > 0` and a Schwartz Fock vector `v` (all moments
`fockMoment N v` finite), there is a function `φ` of `p`, integrable for the product Haar measure,
such that the `N`-th moment of `coneIntegrand A X μ β z v p` is at most `‖φ p‖ₑ` for every `p`. -/
lemma exists_integrable_fockMoment_coneIntegrand_le (β : Bool) {z : ℝ} (hz : 0 < z)
    {v : PairFock E s' t'} (hv : IsSchwartzVector v) (N : ℕ) :
    ∃ φ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ, Integrable φ (haar.prod haar) ∧
      ∀ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        fockMoment N (coneIntegrand A X μ β z v p) ≤ ‖φ p‖ₑ := by
  -- The moment at `(k, a)` is at most a continuous function of `k`, which runs over a compact
  -- group, times `∏ w, (1 + log² ‖a w‖)⁻¹`: the scalar factor grows polynomially in `a` and the
  -- vector decays rapidly.
  obtain ⟨c, M, hc, h_scalar⟩ := exists_prod_norm_sq_rpow_le (E := E) hz
  obtain ⟨C, hC, h_decay⟩ := exists_fockMoment_lineTermReal_le A X β N M
  let L (a : (InfinitePlace E → ℂ)ˣ) : ℝ := c * ∏ w, (1 + log ‖a.val w‖ ^ 2)⁻¹
  have hL : Integrable L haar := integrable_prod_inv_one_add_log_sq.const_mul c
  -- `K k` is `C` times the bound of `fockMoment_realWeil_le` for the moment of `k v`.
  let u (k : maxCompact E t') : USign (realSigns E (homSigns s' t')) :=
    pairHomInf ((1 : GInf E s'), (k : G E t').1)
  let m₀ : ℝ≥0∞ := fockMoment (N + M) (Fock.vacVector : PairFock E s' t')
  open Norms.Operator in
  let K (k : maxCompact E t') : ℝ≥0∞ := C * (‖realMultiplier (u k)‖ₑ *
    ((1 + ‖(u k).val.val‖ₑ) ^ (N + M) * m₀ * fockMoment (N + M) v))
  have hK (k : maxCompact E t') : K k ≠ ⊤ := by
    simp [K, m₀, mul_eq_top, hC, hv (N + M), isSchwartzVector_vacVector (N + M)]
  have hK_cont : Continuous fun k : maxCompact E t' ↦ (K k).toReal := by
    -- In terms of the matrix entries of `k`, the multiplier is a product of minors.
    -- `fun_prop` has no lemma for `New.Fock.pairHom`, so unfold it with `coe_pairHom` first.
    simp [K, u, toReal_add, pairHomInf, realMultiplier, coe_pairHom]
    fun_prop [kroneckerMap]
  refine ⟨fun p ↦ (K p.1).toReal * L p.2,
    .mul_prod (DiscreteSeries.integrable_of_compactSpace hK_cont) hL, fun ⟨k, a⟩ ↦ ?_⟩
  have h_enorm : ‖(∏ w, ‖a.val w‖ ^ 2) ^ z‖ₑ ≤ (1 + ‖a.val‖ₑ) ^ M * ‖L a‖ₑ := by
    have h_abs : |(∏ w, ‖a.val w‖ ^ 2) ^ z| ≤ (1 + ‖a.val‖) ^ M * |L a| := by
      simpa (disch := positivity) only [abs_of_nonneg, L] using h_scalar a
    simpa [← toReal_le_toReal, mul_eq_top, toReal_add] using h_abs
  calc fockMoment N (coneIntegrand A X μ β z v (k, a))
      = ‖(∏ w, ‖a.val w‖ ^ 2) ^ z‖ₑ * fockMoment N (lineTermReal A X β a (realWeil (u k) v)) :=
        fockMoment_coneIntegrand A X μ β z v N k a
    _ ≤ (1 + ‖a.val‖ₑ) ^ M * fockMoment N (lineTermReal A X β a (realWeil (u k) v)) *
        ‖L a‖ₑ := by grw [h_enorm, mul_right_comm]
    _ ≤ C * fockMoment (N + M) (realWeil (u k) v) * ‖L a‖ₑ := by grw [h_decay]
    _ ≤ K k * ‖L a‖ₑ := by grw [fockMoment_realWeil_le]
    _ = ‖(K k).toReal * L a‖ₑ := by rw [enorm_mul (K k).toReal, enorm_toReal (hK k)]

/-- For `z > 0` the cone integrand is continuous in `p = (k, a)`. -/
lemma continuous_coneIntegrand (β : Bool) {z : ℝ} (hz : 0 < z) (v : PairFock E s' t') :
    Continuous (coneIntegrand A X μ β z v) := by
  have h_coord (w : InfinitePlace E) :
      Continuous fun p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ ↦ p.2.val w :=
    (continuous_apply w).comp Units.continuous_val.snd'
  -- Unfolded, the line term is a continuous linear map applied to a Heisenberg translate of `k v`.
  unfold coneIntegrand lineTermReal Splitting.IsAdapted.mixedModel
  dsimp
  simp only [ideleAbs_realIdele_eq_prod]
  fun_prop (disch := simp)

/-- Convergence of the cone integral. Let `A` and `X` be base-adapted splittings, by one hyperbolic
plane, of `W'` over `W` and of `V'` over `V`. For `p = (k, a)`, with `k` in the maximal compact
subgroup of `U(V')` and `a ∈ (InfinitePlace E → ℂ)ˣ`, `coneIntegrand A X μ β z v p` is the line term
`lineTermReal A X β a` of `k v` (`k` acting through the Weil representation), times
`∏ w, (a w / |a w|) ^ (2 μ w)` and the `z`-th power of the idele norm of `a`. For `z > 0` and a
vector `v` all of whose moments are finite (`IsSchwartzVector v`), this integrand is integrable for
the product Haar measure, and its integral over all `p` again has all moments finite. -/
lemma integrable_coneIntegrand (β : Bool) {z : ℝ} (hz : 0 < z) {v : PairFock E s' t'}
    (hv : IsSchwartzVector v) :
    Integrable (coneIntegrand A X μ β z v) (haar.prod haar) ∧
      IsSchwartzVector (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        coneIntegrand A X μ β z v p ∂haar.prod haar) := by
  have h_moment (N : ℕ) : ∫⁻ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
      fockMoment N (coneIntegrand A X μ β z v p) ∂haar.prod haar ≠ ⊤ := by
    obtain ⟨φ, hφ, h_le⟩ := exists_integrable_fockMoment_coneIntegrand_le A X μ β hz hv N
    exact ((lintegral_mono h_le).trans_lt hφ.hasFiniteIntegral).ne
  exact isSchwartzVector_integral (continuous_coneIntegrand A X μ β hz v).aestronglyMeasurable
    h_moment

/-- For `z > 0` and a vector `v` all of whose moments are finite, all moments of the integral of the
cone integrand are finite. -/
lemma isSchwartzVector_integral_coneIntegrand (β : Bool) {z : ℝ} (hz : 0 < z) {v : PairFock E s' t'}
    (hv : IsSchwartzVector v) :
    IsSchwartzVector (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
      coneIntegrand A X μ β z v p ∂haar.prod haar) :=
  (integrable_coneIntegrand A X μ β hz hv).right

end New.Exchange

end

end GrhPort1

-- Lib.SiegelWeil.Tower.FiniteTateIntegral
section GrhPort2

/-!
# Products of `L`-values and Tate's integral at the finite places

This file defines the product `L_*` of partial Hecke `L`-values of a split tame character and the
factor `L♯`, a single value `|L^S(z, ν)|` times powers of the `q_w`. It proves the recursions for
`L_*`, in which `L♯ ^ 2` is the factor. It defines the finite factor `New.Exchange.lineFinFactor` of
the datum along the line. For `x > 1` it computes Tate's integral over the finite ideles as a
partial `L`-value. It also proves a lemma that unfolds a sum over `Eˣ` against the integral over the
idele classes, in the variable `a` or `ā⁻¹` of either side of Poisson's formula.

## Main definitions and results

* `New.Exchange.lValueProd_succ`: The recursion `L_*(z + 1) = L♯(z + 1) ^ 2 * L_*(z)` for natural
  `z`.
* `New.Exchange.integral_finTateIntegrand`: For `x > 1` and a Haar measure `ρ`, Tate's integrand
  `finTateIntegrand 𝔠 x` over the finite ideles is integrable. It is the finite factor times the
  base change of `ν = 𝔠.character` times the `x`-th power of the module. Its integral is the partial
  `L`-value `L^S(x, ν)`, for `S = 𝔠.ramifiedPlaces`, times the `ρ`-volume of the unit ideles
  `idelesUnitOff ∅`.

Notions from other files:
* `𝔠 : SplitTameChar E μ` is a character `𝔠.character` of `[U(1)]` of positive weight `μ`, tamely
  ramified exactly on a finite set `𝔠.ramifiedPlaces` of places disjoint from its conjugate;
  `𝔠.semilocalChar` is `t ↦ ν(t / t̄)` on the product `LocProd 𝔠.ramifiedPlaces` of the completions
  at `𝔠.ramifiedPlaces`.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

namespace New.Exchange

open MeasureTheory Measure WeilData SemilocalField Space Fintype Real Complex Set
open NumberField (InfinitePlace)

section

variable {E : Type} [Field E] [CMType E] {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)

/-! ### Products of `L`-values -/

/-- For a set `S` of finite places of `E`, with residue cardinalities `q_w`, and a character `ν` of
`[U(1)]`, the product `L_*(e) = ∏_{w ∈ S} q_w ^ (e ^ 2) ∏_{1 ≤ z ≤ e} |L^S(z, ν)| ^ 2`, where
`L^S(z, ν) = ν.L S z` is the Euler product of the base change of `ν` outside `S ∪ S̄`. -/
def lValueProd (S : Set (FinPlace E)) (ν : AutChar E) (e : ℕ) : ℝ :=
  (∏ᶠ w ∈ S, FinPlace.q w : ℕ) ^ e ^ 2 * ∏ z ∈ Finset.Icc 1 e, ‖ν.L S z‖ ^ 2

/-- `L_*(e)` for the character `𝔠.character` and its set `𝔠.ramifiedPlaces` of ramified places,
extended to every integer `e` by `L_*(-e) = L_*(e)⁻¹`. -/
def lValueProdInt (e : ℤ) : ℝ := lValueProd 𝔠.ramifiedPlaces 𝔠.character e.toNat / lValueProd
  𝔠.ramifiedPlaces 𝔠.character (-e).toNat

/-- `L♯(z) = |L^S(z, ν)| ∏_{w ∈ S} q_w ^ (z - 1/2)` for `ν = 𝔠.character` and
`S = 𝔠.ramifiedPlaces`. It is used only for `z ≥ 1`, as `𝔠.character.L` is an Euler product and not
its analytic continuation. -/
def lSharp (z : ℝ) : ℝ := ‖𝔠.character.L 𝔠.ramifiedPlaces z‖ * ∏ w : 𝔠.ramifiedPlaces,
  (w.val.q : ℝ) ^ (z - 1 / 2)

theorem SplitTameChar.weight_ne_zero (𝔠 : SplitTameChar E μ) : μ ≠ 0 := fun h ↦
  (𝔠.weight_pos (Classical.arbitrary _)).ne' (congrFun h _)

/-- The partial `L`-function of a split tame character has no zero on `[1, ∞)`, because the weight
of the character is not zero. -/
theorem SplitTameChar.L_ne_zero {z : ℝ} (hz : 1 ≤ z) : 𝔠.character.L 𝔠.ramifiedPlaces z ≠ 0 :=
  𝔠.hasWeight.L_ne_zero 𝔠.ramifiedPlaces.finite_toSet 𝔠.weight_ne_zero hz

theorem lSharp_pos {z : ℝ} (hz : 1 ≤ z) : 0 < lSharp 𝔠 z :=
  mul_pos (norm_pos_iff.2 (𝔠.L_ne_zero hz))
    (Finset.prod_pos fun w _ ↦ rpow_pos_of_pos (by simp [FinPlace.q_bounds]) _)

/-- The recursion `L_*(z + 1) = L♯(z + 1) ^ 2 * L_*(z)` for natural `z`. -/
theorem lValueProd_succ (z : ℕ) :
    lValueProd 𝔠.ramifiedPlaces 𝔠.character (z + 1) = lSharp 𝔠 (z + 1) ^ 2 * lValueProd
      𝔠.ramifiedPlaces 𝔠.character z := by
  let Q : ℝ := ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ)
  have h_norm : ((∏ᶠ w ∈ (𝔠.ramifiedPlaces : Set (FinPlace E)), FinPlace.q w : ℕ) : ℝ) = Q := by
    rw [finprod_mem_coe_finset, Nat.cast_prod, ← Finset.prod_coe_sort]
  have h_power : (Q ^ ((z : ℝ) + 1 - 1 / 2)) ^ 2 = Q ^ (2 * z + 1) := by
    rw [← rpow_mul_natCast (by positivity), ← rpow_natCast]
    grind
  rw [lValueProd, lValueProd, lSharp, finsetProd_rpow _ _ fun w _ ↦ Nat.cast_nonneg _, mul_pow,
    h_power, h_norm, Finset.prod_Icc_succ_top (by simp), Nat.cast_succ]
  ring

theorem lValueProd_pos (e : ℕ) : 0 < lValueProd 𝔠.ramifiedPlaces 𝔠.character e := by
  induction e with
  | zero => simp [lValueProd]
  | succ e ih => simp [lValueProd_succ, ih, pow_pos (lSharp_pos 𝔠 (z := e + 1) (by simp))]

theorem lValueProdInt_pos (e : ℤ) : 0 < lValueProdInt 𝔠 e :=
  div_pos (lValueProd_pos 𝔠 _) (lValueProd_pos 𝔠 _)

theorem lValueProdInt_natCast (z : ℕ) : lValueProdInt 𝔠 z = lValueProd 𝔠.ramifiedPlaces 𝔠.character
  z := by
  simp [lValueProdInt, lValueProd]

theorem lValueProdInt_neg_natCast (z : ℕ) :
    lValueProdInt 𝔠 (-z) = (lValueProd 𝔠.ramifiedPlaces 𝔠.character z)⁻¹ := by
  simp [lValueProdInt, lValueProd]

/-- For a split tame character `𝔠` of `[U(1)]` over the CM field `E`, with character
`ν = 𝔠.character` and ramified set `S = 𝔠.ramifiedPlaces`, this gives a recursion for every natural
`z`. The value `lValueProdInt 𝔠 (z + 1)`, written `L_*(z + 1)`, equals `L♯(z + 1)² · L_*(z)`. Here
`L♯(z) = |L^S(z, ν)| ∏_{w ∈ S} q_w ^ (z - 1/2)` is `lSharp 𝔠 z`, and `L_*` is extended to all
integers by `L_*(-e) = L_*(e)⁻¹`. -/
theorem lValueProdInt_succ (z : ℕ) :
    lValueProdInt 𝔠 (z + 1) = lSharp 𝔠 (z + 1) ^ 2 * lValueProdInt 𝔠 z := by
  rw [← Int.natCast_succ, lValueProdInt_natCast, lValueProdInt_natCast, lValueProd_succ]

/-- For natural `z`, `L_*(-z) = L♯(z + 1) ^ 2 * L_*(-z - 1)`, which computes `L_*` at the
nonpositive integers by downward recursion. Here `L_*` (`lValueProdInt`) is the value for the
character `𝔠.character` and its set `𝔠.ramifiedPlaces` of ramified places, extended to all integers
by `L_*(-e) = L_*(e)⁻¹`. Also `L♯(z) = |L^S(z, ν)| ∏_{w ∈ S} q_w ^ (z - 1/2)` (`lSharp`). -/
theorem lValueProdInt_neg (z : ℕ) :
    lValueProdInt 𝔠 (-z) = lSharp 𝔠 (z + 1) ^ 2 * lValueProdInt 𝔠 (-(z + 1)) := by
  rw [← Int.natCast_succ, lValueProdInt_neg_natCast, lValueProdInt_neg_natCast, lValueProd_succ,
    mul_inv, mul_inv_cancel_left₀ (pow_pos (lSharp_pos 𝔠 (by simp)) 2).ne']

/-! ### Tate's integral at the finite places -/

open scoped Classical in
/-- The finite factor of the datum along the line, shifted by `p`. Let `S = 𝔠.ramifiedPlaces` and
let `χ = 𝔠.semilocalChar` be the tame character on the completions at `S`. At a finite adele `a`
that is integral off `S ∪ S̄` the value is `χ⁻¹(a) χ(ā p)`, read as `0` unless `a` and `ā p` are
units at `S` (the quotient by `0` is `0`). At other adeles it is `0`. -/
def lineFinFactor (p : LocProd 𝔠.ramifiedPlaces) (a : 𝔸f E) : ℂ :=
  if idem (conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)))ᶜ * a ∈ Ô E then
    invOnUnits 𝔠.semilocalChar (evalPlaces 𝔠.ramifiedPlaces a) / invOnUnits 𝔠.semilocalChar
      (evalPlaces 𝔠.ramifiedPlaces (star a) * p)
  else 0

lemma lineFinFactor_zero (p : LocProd 𝔠.ramifiedPlaces) : lineFinFactor 𝔠 p 0 = 0 := by
  simp [lineFinFactor, invOnUnits, IsIntegralUnit]

/-- There is a finite idele `c` of module `∏_{w ∈ S} q_w⁻¹`, `S = 𝔠.ramifiedPlaces`, such that the
finite factor shifted by the uniformisers `ϖ` at `S` is the translate by `c` of the unshifted
one. -/
lemma exists_lineFinFactor_uniformizer_eq : ∃ c : (𝔸f E)ˣ,
    finIdeleAbs c⁻¹ = ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ∧
    ∀ a : 𝔸f E, lineFinFactor 𝔠 ϖ.val a = lineFinFactor 𝔠 1 (a * c) := by
  classical
  -- `c` is `1` at the places outside `S̄`, and `c̄` is the uniformiser at `S`.
  obtain ⟨c, hc_one, hc_star, hc_abs⟩ := exists_idele_star_eq_uniformizer 𝔠
  have hc_eval : evalPlaces 𝔠.ramifiedPlaces c = 1 := funext fun w ↦
    hc_one w (𝔠.star_notMem w w.prop)
  refine ⟨c, hc_abs, fun a ↦ ?_⟩
  -- Off `S̄` the components of `c` are `1`, so `c` does not change the integrality condition.
  have h_int : idem (conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)))ᶜ * (a * c) ∈ Ô E ↔
      idem (conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)))ᶜ * a ∈ Ô E := by
    simp +contextual [idem_mul_mem_Ô, finAdele_mul_apply, hc_one]
  simp only [lineFinFactor, h_int, map_mul, star_mul', hc_eval, hc_star, mul_one]

/-- On the support of the finite factor an adele is integral off `S ∪ S̄` and a unit at `S ∪ S̄`,
where `S = 𝔠.ramifiedPlaces`. -/
lemma valuation_of_lineFinFactor_ne_zero {a : 𝔸f E} (ha : lineFinFactor 𝔠 1 a ≠ 0) :
    (∀ w ∉ conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)), Valued.v (a w) ≤ 1) ∧
      ∀ w ∈ conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)), Valued.v (a w) = 1 := by
  -- The condition of the `if` holds, and numerator and denominator are both nonzero.
  obtain ⟨h_int, h_unit, h_unit_star⟩ : idem (conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)))ᶜ *
    a ∈ Ô E ∧
      IsIntegralUnit (evalPlaces 𝔠.ramifiedPlaces a) ∧ IsIntegralUnit
        (evalPlaces 𝔠.ramifiedPlaces (star a)) := by
    simp only [lineFinFactor, invOnUnits, mul_one] at ha
    grind
  rw [isIntegralUnit_iff_v_eq_one] at h_unit h_unit_star
  refine ⟨idem_mul_mem_Ô.1 h_int, fun w hw ↦ hw.elim (fun hw ↦ h_unit ⟨w, hw⟩) fun hw ↦ ?_⟩
  -- The valuation of `a` at `w` is that of `ā` at the conjugate place, which lies in `S`.
  have h_star : Valued.v ((star a) (star w)) = 1 := h_unit_star ⟨star w, hw⟩
  rwa [v_star_apply, star_star] at h_star

/-- On the finite ideles that are units at all places, the finite factor is the inverse of the
finite part of the base change `x ↦ ν(x / x̄)` of `ν = 𝔠.character`. -/
lemma lineFinFactor_mul_finPart {u : (𝔸f E)ˣ} (hu : u ∈ idelesUnitOff ∅) :
    lineFinFactor 𝔠 1 u * 𝔠.character.baseChange.finPart u = 1 := by
  rw [lineFinFactor, ite_eq_left (idem_mul_mem_Ô.2 fun w _ ↦
    (mem_idelesUnitOff.1 hu w (by simp)).le),
    mul_one, div_mul_eq_mul_div, 𝔠.invOnUnits_mul_finPart_div_star_eq_one hu]

/-- On integral adeles the finite factor depends only on the components at `S ∪ S̄`,
`S = 𝔠.ramifiedPlaces`. -/
lemma lineFinFactor_congr {a a' : 𝔸f E} (ha : a ∈ Ô E) (ha' : a' ∈ Ô E)
    (h_eq : ∀ w ∈ conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)), a' w = a w) :
    lineFinFactor 𝔠 1 a' = lineFinFactor 𝔠 1 a := by
  have h_eval : evalPlaces 𝔠.ramifiedPlaces a' = evalPlaces 𝔠.ramifiedPlaces a := funext fun w ↦
    h_eq w (by simp)
  have h_eval_star : evalPlaces 𝔠.ramifiedPlaces (star a') = evalPlaces 𝔠.ramifiedPlaces (star a) :=
    funext fun w ↦ by simp [evalPlaces, evalAt_apply, finAdele_star_apply, h_eq]
  have h_int {x : 𝔸f E} (hx : x ∈ Ô E) :
      idem (conjClosure (𝔠.ramifiedPlaces : Set (FinPlace E)))ᶜ * x ∈ Ô E :=
    idem_mul_mem_Ô.2 fun w _ ↦ mem_Ô.1 hx w
  rw [lineFinFactor, lineFinFactor, ite_eq_left (h_int ha), ite_eq_left (h_int ha'), h_eval,
    h_eval_star]

/-- The integrand of Tate's integral over the finite ideles: the finite factor times the base change
of `𝔠.character` times the `x`-th power of the module. -/
def finTateIntegrand (x : ℝ) (a : (𝔸f E)ˣ) : ℂ :=
  lineFinFactor 𝔠 1 a * 𝔠.character.baseChange.finPart a * (finIdeleAbs a ^ x : ℝ)

lemma measureReal_idelesUnitOff_empty_pos (ρ : Measure (𝔸f E)ˣ) [IsHaarMeasure ρ] :
    0 < ρ.real (idelesUnitOff (K := E) ∅) :=
  ENNReal.toReal_pos ((isOpen_idelesUnitOff ∅).measure_ne_zero ρ ⟨1, one_mem _⟩)
    isCompact_idelesUnitOff_empty.measure_ne_top

/-- For `x > 1` and a Haar measure `ρ`, Tate's integrand `finTateIntegrand 𝔠 x` over the finite
ideles is integrable. It is the finite factor times the base change of `ν = 𝔠.character` times the
`x`-th power of the module. Its integral is the partial `L`-value `L^S(x, ν)`, for
`S = 𝔠.ramifiedPlaces`, times the `ρ`-volume of the unit ideles `idelesUnitOff ∅`. -/
lemma integral_finTateIntegrand (ρ : Measure (𝔸f E)ˣ) [IsHaarMeasure ρ] {x : ℝ} (hx : 1 < x) :
    Integrable (finTateIntegrand 𝔠 x) ρ ∧
      ∫ a : (𝔸f E)ˣ, finTateIntegrand 𝔠 x a ∂ρ = 𝔠.character.L 𝔠.ramifiedPlaces x * ρ.real
        (idelesUnitOff (K := E) ∅) := by
  -- The finite factor satisfies the three conditions on the test function of Tate's integral.
  obtain ⟨-, h_tate⟩ := 𝔠.hasWeight.isHeckeOfType.tate_integral (conjClosure 𝔠.ramifiedPlaces)
    (fun a ↦ lineFinFactor 𝔠 1 a) univ ρ isOpen_univ (mem_univ 1)
    (h_supp := fun a ↦ valuation_of_lineFinFactor_ne_zero 𝔠)
    (h_units := fun u hu ↦ by simp [lineFinFactor_mul_finPart 𝔠 hu])
    (h_local := fun a a' ↦ lineFinFactor_congr 𝔠)
  unfold finTateIntegrand AutChar.L
  simpa only [inter_univ] using h_tate x hx

/-- The partial `L`-function of a split tame character is continuous on `[1, ∞)`, as a character of
nonzero weight is not trivial. -/
lemma continuousOn_L : ContinuousOn (𝔠.character.L 𝔠.ramifiedPlaces) (Ici 1) := by
  have h_hecke : IsHeckeOfType 𝔠.character.baseChange.finPart (2 • μ) := 𝔠.hasWeight.isHeckeOfType
  exact (h_hecke.exists_hasPrimeDensity (by simp [Finite.star])
    (h_hecke.ne_one (smul_ne_zero two_ne_zero 𝔠.weight_ne_zero))).1

/-! ### Unfolding over the idele classes -/

variable (E) in
/-- The variable of Tate's integral on the two sides of Poisson's formula: `a` itself for
`β = true`, and `ā⁻¹` for `β = false`. -/
def poissonVariable (β : Bool) : (𝔸 E)ˣ ≃ₜ* (𝔸 E)ˣ :=
  cond β (.refl (𝔸 E)ˣ) ⟨.inv (𝔸 E)ˣ * starMulAut, continuous_star.inv, continuous_inv.star⟩

lemma poissonVariable_true (a : (𝔸 E)ˣ) : poissonVariable E true a = a := rfl

lemma poissonVariable_false (a : (𝔸 E)ˣ) : poissonVariable E false a = (star a)⁻¹ := rfl

/-- The base change `x ↦ ν(x / x̄)` of a character `ν` of `[U(1)]` has the same value at `a` and at
the Poisson variable `poissonVariable E β a`, which is `a` or `ā⁻¹`. -/
lemma baseChange_poissonVariable (ν : AutChar E) (β : Bool) (a : (𝔸 E)ˣ) :
    ν.baseChange.val (poissonVariable E β a) = ν.baseChange.val a := by
  cases β
  · have h_div : divStar (star a)⁻¹ = divStar a :=
      Subtype.ext (by simp [coe_divStar, mul_comm, ← star_inv])
    exact congrArg ν.val h_div
  · rw [poissonVariable_true]

lemma ideleAbs_poissonVariable_false (a : (𝔸 E)ˣ) :
    ideleAbs (poissonVariable E false a) = (ideleAbs a)⁻¹ := by
  rw [poissonVariable_false, map_inv, ideleAbs_star]

variable (E) in
/-- The isomorphism that splits an idele into its archimedean and its finite part. -/
def ideleParts : (𝔸 E)ˣ ≃ₜ* (InfinitePlace E → ℂ)ˣ × (𝔸f E)ˣ :=
  { MulEquiv.prodUnits, Homeomorph.prodUnits with }

lemma realIdele_mul_finIdeleIncl_ideleParts (a : (𝔸 E)ˣ) :
    realIdele (ideleParts E a).1 * finIdeleIncl (ideleParts E a).2 = a :=
  Units.ext (Prod.fst_mul_snd _)

variable (E) in
/-- Haar measure on the ideles, read in the variable `a` or `ā⁻¹` of either side of Poisson's
formula and split by `ideleParts` into the archimedean and the finite part, is the product of the
Haar measure `haar` on the archimedean ideles and a Haar measure `ρ` on the finite ideles. -/
lemma exists_haar_ideleParts (β : Bool) : ∃ ρ : Measure (𝔸f E)ˣ, IsHaarMeasure ρ ∧
    MeasurePreserving ((poissonVariable E β).trans (ideleParts E)) haar (haar.prod ρ) := by
  -- The image of Haar measure is a positive multiple of the product of two Haar measures.
  let e : (𝔸 E)ˣ ≃ₜ* (InfinitePlace E → ℂ)ˣ × (𝔸f E)ˣ := (poissonVariable E β).trans (ideleParts E)
  let m : Measure ((InfinitePlace E → ℂ)ˣ × (𝔸f E)ˣ) := haar.prod haar
  have : IsHaarMeasure m := prod.instIsHaarMeasure haar haar
  let c : NNReal := haarScalarFactor (haar.map e) m
  have h_map : haar.map e = haar.prod (c • haar) :=
    (isMulLeftInvariant_eq_smul (haar.map e) m).trans (prod_smul_right c).symm
  exact ⟨c • haar, .nnreal_smul haar (haarScalarFactor_pos_of_isHaarMeasure (haar.map e) m).ne',
    by fun_prop, h_map⟩

/-- The principal idele of a unit of `E`. -/
abbrev principalAdeleUnit (ξ : Eˣ) : (𝔸 E)ˣ := ξ.map (toAdele (E := E)).toMonoidHom

variable (E) in
/-- The principal ideles can be listed by a bijection `J` from `Eˣ` so that the Poisson variable
(`a` or `ā⁻¹`) at the idele `J ξ` is the principal idele of `ξ`. -/
lemma exists_equiv_principalAdeleUnits (β : Bool) : ∃ J : Eˣ ≃ principalAdeleUnits E,
    ∀ ξ : Eˣ, poissonVariable E β (J ξ) = principalAdeleUnit ξ := by
  let J : Eˣ ≃ principalAdeleUnits E :=
    .ofInjective principalAdeleUnit (Units.map_injective (toAdele (E := E)).injective)
  cases β
  · -- List by `ξ ↦ ξ̄⁻¹`; conjugation commutes with the embedding of `E` in the adeles.
    refine ⟨(Equiv.inv Eˣ * starMulAut.toEquiv).trans J, fun ξ ↦ ?_⟩
    have h_star : star (principalAdeleUnit (star ξ)⁻¹) = (principalAdeleUnit ξ)⁻¹ :=
      Units.ext (eq_star_of_eq_star (star_toAdele _).symm).symm
    change poissonVariable E false (principalAdeleUnit (star ξ)⁻¹) = principalAdeleUnit ξ
    rw [poissonVariable_false, h_star, inv_inv]
  · exact ⟨J, fun ξ ↦ rfl⟩

/-- A measure-preserving map `φ : X₁ × X₂ → Z₁ × Z₂` stays measure preserving when two parameters
`y₁` and `y₂` are carried along. -/
lemma measurePreserving_prod_parameters {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type} [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSpace Z₁]
    [MeasurableSpace Z₂] {ξ₁ : Measure X₁} {ξ₂ : Measure X₂} {ζ₁ : Measure Z₁} {ζ₂ : Measure Z₂}
    [SFinite ξ₁] [SFinite ξ₂] [SFinite ζ₁] [SFinite ζ₂] {φ : X₁ × X₂ → Z₁ × Z₂}
    (hφ : MeasurePreserving φ (ξ₁.prod ξ₂) (ζ₁.prod ζ₂)) (m₁ : Measure Y₁) (m₂ : Measure Y₂)
    [SFinite m₁] [SFinite m₂] :
    MeasurePreserving
      (fun ((((x₁, y₁), y₂), x₂) : ((X₁ × Y₁) × Y₂) × X₂) ↦
        ((y₁, y₂, (φ (x₁, x₂)).1), (φ (x₁, x₂)).2))
      (((ξ₁.prod m₁).prod m₂).prod ξ₂) ((m₁.prod (m₂.prod ζ₁)).prod ζ₂) := by
  have h_source : MeasurePreserving (fun (((x₁, y₁), y₂), x₂) ↦ ((y₁, y₂), x₁, x₂))
      (((ξ₁.prod m₁).prod m₂).prod ξ₂) ((m₁.prod m₂).prod (ξ₁.prod ξ₂)) :=
    (measurePreserving_prodAssoc (m₁.prod m₂) ξ₁ ξ₂).comp
      ((measurePreserving_swap.comp (measurePreserving_prodAssoc ξ₁ m₁ m₂)).prod (.id ξ₂))
  have h_target : MeasurePreserving (fun ((y₁, y₂), z₁, z₂) ↦ ((y₁, y₂, z₁), z₂))
      ((m₁.prod m₂).prod (ζ₁.prod ζ₂)) ((m₁.prod (m₂.prod ζ₁)).prod ζ₂) :=
    ((measurePreserving_prodAssoc m₁ m₂ ζ₁).prod (.id ζ₂)).comp
      (measurePreserving_prodAssoc (m₁.prod m₂) ζ₁ ζ₂).symm
  exact h_target.comp (((MeasurePreserving.id (m₁.prod m₂)).prod hφ).comp h_source)

/-- Unfolding a sum over `Eˣ` against the integral over the idele classes (computed by the
measure `quotMeasure` on the ideles), with parameters in two further measure spaces `Y₁` and `Y₂`.
Suppose that Haar measure on the ideles, read in the variable `poissonVariable E β a` (`a` or `ā⁻¹`)
and split by `ideleParts` into the archimedean and the finite part, is the product of Haar measure
and `ρ`. If the term at `ξ` of `Θ` is a product `Z * ζ` of integrable functions of the two parts of
`ξ * poissonVariable E β a * c`, then `Θ` is integrable and its integral is the product of the
integrals of `Z` and `ζ`. -/
lemma integral_ideleClass_tsum {β : Bool} {ρ : Measure (𝔸f E)ˣ} [SFinite ρ]
    (hρ : MeasurePreserving ((poissonVariable E β).trans (ideleParts E)) haar (haar.prod ρ))
    {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {m₁ : Measure Y₁} {m₂ : Measure Y₂}
    [SFinite m₁] [SFinite m₂] {Z : Y₁ × Y₂ × (InfinitePlace E → ℂ)ˣ → ℂ} {ζ : (𝔸f E)ˣ → ℂ}
    (hZ : Integrable Z (m₁.prod (m₂.prod haar))) (hζ : Integrable ζ ρ) (c : (𝔸 E)ˣ)
    {Θ : ((𝔸 E)ˣ × Y₁) × Y₂ → ℂ}
    (hΘ : ∀ (a : (𝔸 E)ˣ) (y₁ : Y₁) (y₂ : Y₂), Θ ((a, y₁), y₂) = ∑' ξ : Eˣ,
      Z (y₁, y₂, (ideleParts E (principalAdeleUnit ξ * poissonVariable E β a * c)).1) *
        ζ (ideleParts E (principalAdeleUnit ξ * poissonVariable E β a * c)).2) :
    Integrable Θ ((((principalAdeleUnits E).quotMeasure haar).prod m₁).prod m₂) ∧
      ∫ p : ((𝔸 E)ˣ × Y₁) × Y₂, Θ p ∂(((principalAdeleUnits E).quotMeasure haar).prod m₁).prod m₂ =
        (∫ p : Y₁ × Y₂ × (InfinitePlace E → ℂ)ˣ, Z p ∂m₁.prod (m₂.prod haar)) *
          ∫ a : (𝔸f E)ˣ, ζ a ∂ρ := by
  let j : (𝔸 E)ˣ ≃ₜ* (𝔸 E)ˣ := poissonVariable E β
  set m := (((principalAdeleUnits E).quotMeasure haar).prod m₁).prod m₂
  -- The idele classes times the principal ideles give the ideles; translate, then split.
  let φ (q : (𝔸 E)ˣ × principalAdeleUnits E) : (InfinitePlace E → ℂ)ˣ × (𝔸f E)ˣ :=
    ideleParts E (j (q.2 • q.1 * j.symm c))
  let T : (((𝔸 E)ˣ × Y₁) × Y₂) × principalAdeleUnits E →
      (Y₁ × Y₂ × (InfinitePlace E → ℂ)ˣ) × (𝔸f E)ˣ :=
    fun (((a, y₁), y₂), ξ) ↦ ((y₁, y₂, (φ (a, ξ)).1), (φ (a, ξ)).2)
  have hφ : MeasurePreserving φ (((principalAdeleUnits E).quotMeasure haar).prod count)
      (haar.prod ρ) := hρ.comp (measurePreserving_orbitMeasure.mul_right _ (j.symm c))
  have hT : MeasurePreserving T (m.prod count) ((m₁.prod (m₂.prod haar)).prod ρ) :=
    measurePreserving_prod_parameters hφ m₁ m₂
  obtain ⟨J, hJ⟩ := exists_equiv_principalAdeleUnits E β
  have h_sum : Θ = fun p ↦ ∫ ξ, Z (T (p, ξ)).1 * ζ (T (p, ξ)).2 ∂count := by
    funext ⟨⟨a, y₁⟩, y₂⟩
    rw [hΘ, integral_count_eq_tsum, ← J.tsum_eq]
    simp [T, φ, Subgroup.smul_def, hJ, j]
  obtain ⟨h_int, h_value⟩ : Integrable (fun q ↦ Z (T q).1 * ζ (T q).2) (m.prod count) ∧
      ∫ p, ∫ ξ, Z (T (p, ξ)).1 * ζ (T (p, ξ)).2 ∂count ∂m =
        ∫ z, Z z.1 * ζ z.2 ∂(m₁.prod (m₂.prod haar)).prod ρ := hT.fubini (hZ.mul_prod hζ)
  rw [h_sum, ← integral_prod_mul]
  exact ⟨h_int.integral_prod_left, h_value⟩

end

end New.Exchange

end

end GrhPort2

-- Lib.General.Groups.IndexOfProduct
section GrhPort3

/-!
# The index of a product of subgroups is the product of the indices

One lemma of group theory, `New.Seesaw.index_pi_univ`: in a finite product of groups, the index of a
product of subgroups is the product of their indices (an infinite index is read as `0`).

## Relation to the literature

Known result: the index of a product of subgroups in a finite product of groups is the product of
the indices. Mathlib's `Subgroup.index_pi` is the case where all the factors are the same group.
-/

/-- In a finite product of groups `G i`, the index of the product `∏ i, H i` of subgroups
`H i ≤ G i` is the product of the indices of the `H i`. An infinite index is read as `0`. -/
lemma New.Seesaw.index_pi_univ {I : Type*} {G : I → Type*} [Fintype I] [∀ i : I, Group (G i)]
    (H : ∀ i : I, Subgroup (G i)) :
    (Subgroup.pi Set.univ H).index = ∏ i : I, (H i).index := by
  -- The cosets of a product subgroup are the tuples of cosets.
  have cosets : (∀ i : I, G i ⧸ H i) ≃ (∀ i : I, G i) ⧸ Subgroup.pi Set.univ H :=
    (Setoid.piQuotientEquiv fun i : I ↦ QuotientGroup.leftRel (H i)).trans
      (Quotient.congrRight fun x y ↦ by rw [QuotientGroup.leftRel_pi H])
  simp only [Subgroup.index_eq_card]
  rw [← Nat.card_congr cosets, Nat.card_pi]

end GrhPort3

-- New.Determinant.Norms.VectorKernel
section GrhPort4

/-!
# The theta kernel of a descent pair with values in the weight representation

For a descent pair `O : New.DescentPair` with spaces `W` and `V`, the theta kernels of the data
`v_{P_ξ} ⊗ Ψ_bl ⊗ vac = O.fockDatum ξ` depend linearly on the vector `ξ` of the representation of
weight `(O.columnCount, O.detExp)`. Here `v_{P_ξ}` is the Fock vector of the polynomial
`P_ξ = O.fockPoly ξ`, and `Ψ_bl ⊗ vac = O.blockDatum` is the finite datum: a block datum at the
places of the level and the vacuum at the other finite places. So there is one kernel `θ_W(g, h)`
with values in this representation such that the kernel of `O.fockDatum ξ` is `⟨ξ̄, θ_W(g, h)⟩`. The
pairing `⟨ζ, η⟩` is `New.gramForm ζ η`, conjugate linear in `ζ`.

## Main definitions and results

* `New.DescentPair.vectorKernel`, `New.DescentPair.gramForm_vectorKernel`: the kernel `θ_W(g, h)`
  and its defining property.
* `New.DescentPair.vectorKernelForm`: the function `θ_W(g, ·)` as an algebraic form on `V`.
* `New.DescentPair.normalizedDescent_eq_inner_vectorKernelForm`: the normalized descent
  `New.DescentPair.normalizedDescent` of a form `Ξ` on `V` has the value `⟨θ_W(g, ·), Ξ⟩` at `g`.

Notions from other files:
* `New.DescentPair`: the data of a space `W` of signs `O.signs`, an embedding of its index set in
  that of `V = I_n`, weights and a character, from which `(O.columnCount, O.detExp)` and the level
  are built.
* `New.WeylIndex n κ`: the index set of the coordinates of the representation of weight `κ`, on
  which `New.weylGramOver` is the Gram matrix of `New.gramForm`.
* `New.G E s`, `New.Gf E n`: the adelic unitary group of signs `s` and the finite part of that of
  the standard definite space `New.stdSpace E n = I_n`.
* `New.stdClassSum K f`: the sum of `f` over the double cosets of the rational points and `K`, each
  weighted by the inverse of the order of its automorphism group.
-/

noncomputable section

namespace New.DescentPair

open Matrix Space ComplexConjugate ComplexOrder

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] (O : DescentPair E r n)

/-- The value at `ξ` of the linear form `O.conjKernel g h` is the conjugate of the theta kernel at
`(g, h)` of `O.fockDatum (star ξ)`. The kernel `New.pairTheta` is formed with the characters
`O.charW` and `O.charV` at the point `(g, 1, h)`, whose component `(1, h)` in `U(V)(𝔸)` is trivial
at the infinite places. -/
lemma conjKernel_apply (g : G E O.signs) (h : Gf E n) (ξ : WeylIndex n O.columnCount → ℂ) :
    O.conjKernel g h ξ =
      conj (pairTheta O.W (stdSpace E n) O.charW O.charV (O.fockDatum (star ξ)) (g, 1, h)) := rfl

/-- The normalized descent `O.normalizedDescent Ξ` of a form `Ξ` on `V = stdSpace E n` has at `g`
the value `∑ O.conjKernel g h (Ξ h) / #(Γ ∩ h K h⁻¹)`, where `h` runs over chosen representatives of
the double cosets `Γ \ U(V)(𝔸_f) / K` of the rational points `Γ` and the level
`K = O.levelGroup`. -/
lemma normalizedDescent_apply (Ξ : O.FormV) (g : G E O.signs) :
    O.normalizedDescent Ξ g = stdClassSum O.levelGroup fun h : Gf E n ↦ O.conjKernel g h (Ξ h) :=
      rfl

/-- The theta kernel `θ_W(g, h)` with values in the representation of weight
`(O.columnCount, O.detExp)`, for `g` in `U(W)(𝔸)` and a finite point `h` of `U(V)`. It is the vector
whose pairing with `ζ` is the theta kernel of the datum `O.fockDatum (star ζ)` at `(g, h)`
(`New.DescentPair.gramForm_vectorKernel`). -/
def vectorKernel (g : G E O.signs) (h : Gf E n) : WeylIndex n O.columnCount → ℂ :=
  weylGramOver⁻¹ *ᵥ fun i : WeylIndex n O.columnCount ↦ conj (O.conjKernel g h (Pi.single i 1))

/-- For every coordinate vector `ζ` of the representation of weight `(O.columnCount, O.detExp)`, the
Gram pairing `⟨ζ, θ_W(g, h)⟩` is the theta kernel `New.pairTheta` of `O.fockDatum (star ζ)` at
`(g, 1, h)`. -/
lemma gramForm_vectorKernel (g : G E O.signs) (h : Gf E n) (ζ : WeylIndex n O.columnCount → ℂ) :
    gramForm ζ (O.vectorKernel g h) =
      pairTheta O.W (stdSpace E n) O.charW O.charV (O.fockDatum (star ζ)) (g, 1, h) := by
  have isUnit_det_gram : IsUnit (weylGramOver : Matrix (WeylIndex n O.columnCount)
    (WeylIndex n O.columnCount) ℂ).det :=
    (isUnit_iff_isUnit_det _).1 weylGramOver_posDef.isUnit
  calc gramForm ζ (O.vectorKernel g h)
      = conj (∑ i : WeylIndex n O.columnCount, ζ i * O.conjKernel g h (Pi.single i 1)) := by
        simp [gramForm_apply, vectorKernel, mul_nonsing_inv _ isUnit_det_gram, dotProduct]
    _ = conj (O.conjKernel g h ζ) := by
        conv_rhs => rw [pi_eq_sum_univ' ζ, map_sum]
        simp only [map_smul, smul_eq_mul]
    _ = pairTheta O.W (stdSpace E n) O.charW O.charV (O.fockDatum (star ζ)) (g, 1, h) :=
        Complex.conj_conj _

/-- The pairing of the kernel vector `θ_W(g, h) = O.vectorKernel g h` with `ξ` in the Gram form,
conjugate linear in its first argument, is `O.conjKernel g h ξ`, the conjugate of the theta kernel
at `(g, h)` of `O.fockDatum (star ξ)`. -/
lemma gramForm_vectorKernel_left (g : G E O.signs) (h : Gf E n)
    (ξ : WeylIndex n O.columnCount → ℂ) :
    gramForm (O.vectorKernel g h) ξ = O.conjKernel g h ξ := by
  rw [← conj_gramForm, gramForm_vectorKernel, conjKernel_apply]

/-- Let `O` be a descent pair over a CM field `E` with Weil data, let `g` be an adelic point of the
unitary group of `W`, whose signs are `O.signs`, and `x` a finite point of `U(V)`. For rational `γ`
in `U(V)` and `k` in the level `O.levelGroup`, `θ_W(g, γ x k) = c(k) ρ(γ) θ_W(g, x)`. Here
`θ_W = O.vectorKernel` and `stdEmbFin γ` is the image of `γ` in the finite points. With
`k⁺ = O.colsPlus`, `k⁻ = O.colsMinus` and `N` the rank of `V`, the representation `ρ` has at an
infinite place `τ` the weight with `O.columnCount τ i = k⁺(τ, i) + k⁻(τ, N - i)` columns of height
`i` and the power `O.detExp τ = -∑_{1 ≤ i < N} k⁻(τ, i)` of the determinant. The character
`c = O.levelChar` sends `k` to the product, over the places `w` of the family `O.twistPlace`, of
`(O.tamePart w)⁻¹ (det k_w)`. Here `O.tamePart w` is a multiplicative character of the residue field
at `w`, and `k_w` is the diagonal block of the reduction of `k` at `w` whose rows and columns are
indexed by the image of `O.incl : r ↪ n`, the embedding of the basis indices of `W` in those of
`V`. -/
lemma vectorKernel_equivariant (γ : U (stdSpace E n).J) (k : O.levelGroup) (g : G E O.signs)
    (x : Gf E n) :
    O.vectorKernel g (stdEmbFin γ * x * k.val) =
      O.levelChar k • (stdSpace E n).weightRep O.columnCount O.detExp γ (O.vectorKernel g x) := by
  -- The operator `c(k) ρ(γ)` is unitary for the Gram form and onto, so it is enough to pair both
  -- sides with its values; there `conjKernel_equivariant` applies.
  set ρ : Representation ℂ (U (stdSpace E n).J) (WeylIndex n O.columnCount → ℂ) :=
    (stdSpace E n).weightRep O.columnCount O.detExp with hρ
  set c : ℂ := O.levelChar k with hc
  have h_norm : conj c * c = 1 := by
    rw [hc, Complex.conj_mul', (LevelPlaces.isOfFinOrder_level_char k).norm_eq_one]
    simp
  have h_unitary (u v : WeylIndex n O.columnCount → ℂ) :
    gramForm (c • ρ γ u) (c • ρ γ v) = gramForm u v := by
    rw [map_smul, LinearMap.map_smulₛₗ₂, smul_smul, mul_comm, h_norm, one_smul, hρ,
      weightRep_apply, gramForm_conjWeylRep]
  refine ext_gramForm_left fun ζ ↦ ?_
  obtain ⟨v, rfl⟩ : ∃ v : WeylIndex n O.columnCount → ℂ, c • ρ γ v = ζ :=
    ⟨conj c • ρ γ⁻¹ ζ, by rw [map_smul, smul_smul, mul_comm, h_norm, one_smul, ρ.self_inv_apply]⟩
  calc gramForm (c • ρ γ v) (O.vectorKernel g (stdEmbFin γ * x * k.val))
      = conj (O.conjKernel g x v) := by
        rw [← conj_gramForm, gramForm_vectorKernel_left, O.conjKernel_equivariant]
    _ = gramForm (c • ρ γ v) (c • ρ γ (O.vectorKernel g x)) := by
        rw [h_unitary, ← gramForm_vectorKernel_left, conj_gramForm]

/-- For a rational point `γ` of `U(V)`, where `V = stdSpace E n` and `stdEmbFin γ` is the image of
`γ` in the finite points, `θ_W(g, γ x) = ρ(γ) θ_W(g, x)`. With `k⁺ = O.colsPlus`, `k⁻ = O.colsMinus`
and `N` the rank of `V`, the representation `ρ` has at an infinite place `τ` the weight with
`O.columnCount τ i = k⁺(τ, i) + k⁻(τ, N - i)` columns of height `i` and the power
`O.detExp τ = -∑_{1 ≤ i < N} k⁻(τ, i)` of the determinant. -/
lemma vectorKernel_rational_mul (γ : U (stdSpace E n).J) (g : G E O.signs) (x : Gf E n) :
    O.vectorKernel g (stdEmbFin γ * x) =
      (stdSpace E n).weightRep O.columnCount O.detExp γ (O.vectorKernel g x) := by
  simpa using O.vectorKernel_equivariant γ 1 g x

/-- For `g` in `U(W)(𝔸)`, the kernel `θ_W(g, ·) = O.vectorKernel g` transforms under right
translation by the level `O.levelGroup` of `U(V)` by the character `O.levelChar`. -/
lemma vectorKernel_mul_level (k : O.levelGroup) (g : G E O.signs) (x : Gf E n) :
    O.vectorKernel g (x * k.val) = O.levelChar k • O.vectorKernel g x := by
  simpa using O.vectorKernel_equivariant 1 k g x

/-- For `g` in `U(W)(𝔸)`, the function `θ_W(g, ·) = O.vectorKernel g` as an element of `O.FormV`,
the algebraic forms on `V`: smooth functions on the finite points of `U(V)` with values in the
representation of weight `(O.columnCount, O.detExp)` that are equivariant under the rational points
and transform by `O.levelChar` under the level `O.levelGroup`. -/
def vectorKernelForm (g : G E O.signs) : O.FormV :=
  have h_level (k : O.levelGroup) :
      rightRegular ℂ (Gf E n) (WeylIndex n O.columnCount → ℂ) k.val (O.vectorKernel g) =
        O.levelChar k • O.vectorKernel g :=
    funext (O.vectorKernel_mul_level k g)
  ⟨⟨O.vectorKernel g, mem_smoothFunctions_of_eigen O.levelChar isOpen_levelOf h_level,
      fun (γ : U (stdSpace E n).J) (x : Gf E n) ↦ O.vectorKernel_rational_mul γ g x⟩,
    fun k : O.levelGroup ↦ Subtype.ext (h_level k)⟩

lemma vectorKernelForm_apply (g : G E O.signs) (h : Gf E n) :
    O.vectorKernelForm g h = O.vectorKernel g h := rfl

/-- Let `Ξ` be an algebraic form on `V`. The normalized descent `O.normalizedDescent Ξ` has at `g`
the value `⟨θ_W(g, ·), Ξ⟩`, the inner product of the form `θ_W(g, ·) = O.vectorKernelForm g` with
`Ξ`. -/
lemma normalizedDescent_eq_inner_vectorKernelForm (Ξ : O.FormV) (g : G E O.signs) :
    O.normalizedDescent Ξ g = inner ℂ (O.vectorKernelForm g) Ξ := by
  have h_sum : O.normalizedDescent Ξ g =
      stdClassSum O.levelGroup fun h : Gf E n ↦ gramForm (O.vectorKernelForm g h) (Ξ h) := by
    simp only [normalizedDescent_apply, vectorKernelForm_apply, gramForm_vectorKernel_left]
  exact h_sum.trans (LevelPlaces.LevelForm.innerAt_eq_stdClassSum 1 (O.vectorKernelForm g) Ξ).symm

end New.DescentPair

end

end GrhPort4

-- Lib.Weil.DualPair.GaloisLaw
section GrhPort5

/-!
# Semilinear maps intertwining the Weil action up to σΔ/Δ

This file gives an abstract form of the Galois law for the Weil representation. A map `L` on the
data `𝒮 V` that is semilinear along `σ : ℂ →+* ℂ` may keep the finite part and turn the finite
Heisenberg translation by `x` into that by `b x`, where `σ` takes `ψ z` to `ψ (b b̄ z)` for the
additive character `ψ = New.stdLattice.selfDualAddChar E` of the finite adeles. Such a map also
intertwines the Weil action, on the finite part and for finite points, up to the factor σ(Δ_f)/Δ_f,
with Δ_f the finite multiplier `New.finMultiplier`. Writing `b = u a` with `u` unitary and `a` a
unit of `Ô`, the laws are first proved for `ω(u)⁻¹ L`, which scales translations by `a`. Finite
vectors are read through `finVec x = (0, α x)`, with `α` the idele of the Weil data.

## Main definitions and results

* `New.Space.ScalesTranslations`: the property of a `σ`-semilinear map to keep the finite part and
  to turn the finite translation by `x` into that by `b x`, while `σ` takes `selfDualAddChar E z` to
  `selfDualAddChar E (b b̄ z)`; `New.Space.ScalesTranslations.map_omega` is its law for `ω`, and
  `New.Space.ScalesTranslations.exists_map_schrodingerOp` its law for the vacuum and for the vectors
  `V.schrodingerOp R Ψ V.vacElem` with `Ψ` Schwartz–Bruhat at a set `R` of finite places.
* `New.multiplierRatio`: The factor `σ (Δ g) / Δ g`, for the multiplier `Δ = New.finMultiplier` of a
  finite unitary point `g`.

Notions from other files:
* `New.Space.ϱ`, `New.Space.ω`, `New.Space.vacElem`: The Heisenberg operators, the Weil
  representation and the vacuum vector of the space of data `New.𝒮 V`.
* `New.scalarFin` (`Lib.Weil.DualPair.FiniteAction`): the scalar matrices, as a homomorphism from
  the finite adeles of norm one to `Gf E n`.

## Relation to the literature

Known result: Galois action on CM theta functions and on the finite Weil representation. Here it is
stated for semilinear maps on the finite part of the data that scale the Heisenberg translations,
with an explicit factor; such a map is built from Taylor series of theta functions in
`New.UpperBound.Kernels.JetConjugatesAndBounds`. Source: G. Shimura, Theta functions with complex
multiplication, Duke Math. J. 43 (1976) 673-696; for the rationality of the Weil representation, J.
Trias, On the rationality of the Weil representation and the local theta correspondence, arXiv
2601.16141.
-/

noncomputable section

namespace New

open Matrix ComplexConjugate WeilData stdLattice Submodule Unitary Complex Space

unseal finitePart

variable {E : Type} [Field E] [CMType E] [WeilData E] {n : Type} [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {V : Space E n s} (σ : ℂ →+* ℂ) (g : Gf E n)

/-! ### The factor σΔ/Δ -/

/-- The factor `σ (Δ g) / Δ g`, for the multiplier `Δ = New.finMultiplier` of a finite unitary point
`g`. -/
noncomputable def multiplierRatio : ℂ := σ (finMultiplier g) / finMultiplier g

/-- An embedding `σ` of `ℂ` into itself fixes the product of the finite multiplier `Δ g` and its
conjugate, which is a natural number. -/
lemma map_finMultiplier_mul_conj :
    σ (finMultiplier g) * σ (conj (finMultiplier g)) =
      finMultiplier g * conj (finMultiplier g) := by
  -- `finMultiplier g * conj (finMultiplier g) = ‖finMultiplier g‖ ^ 2` is a lattice index, so a
  -- natural number (`norm_finMultiplier_sq`).
  simp [← map_mul, mul_conj', ← ofReal_pow, norm_finMultiplier_sq]

/-- Let E be a CM field with Weil data, σ a ring endomorphism of ℂ, and g a point of the finite
adelic unitary group `Gf E n`. Then the square of `multiplierRatio σ g` = σ(Δ g)/Δ g, where
Δ = `New.finMultiplier` is the multiplier of g, equals υ(det g)/σ(υ(det g)). Here `detFin 1 g` is
the determinant of g as a norm-one adele (that of (1, g) in G, all signs being 1), and
υ = `upsilonU1` is the splitting character of the Weil data restricted to norm-one ideles. -/
lemma multiplierRatio_sq :
    multiplierRatio σ g ^ 2 = upsilonU1.val (detFin 1 g) / σ (upsilonU1.val (detFin 1 g)) := by
  -- `conj (Δ g) / Δ g` is `υ (det g)`, and `σ` fixes `Δ g * conj (Δ g)`.
  have h_det : Unitary.toUnits (detFin 1 g) = finIdeleIncl g.val.det := by
    refine Units.ext (Prod.ext ?_ (G.det_snd (1, g)))
    exact (det_fst (1, g)).trans (funext fun w ↦ by simp)
  have h_ratio : conj (finMultiplier g) = upsilonU1.val (detFin 1 g) * finMultiplier g := by
    rw [upsilonU1_apply, h_det, upsilon_mul_finMultiplier]
  have h_norm : σ (finMultiplier g) ^ 2 * σ (upsilonU1.val (detFin 1 g)) =
      upsilonU1.val (detFin 1 g) * finMultiplier g ^ 2 := by
    have h_fixed := map_finMultiplier_mul_conj σ g
    rw [h_ratio, map_mul] at h_fixed
    linear_combination h_fixed
  rwa [multiplierRatio, div_pow, div_eq_div_iff (pow_ne_zero 2 (finMultiplier_ne_zero g)) (by simp)]

/-- As `σ` fixes the natural number `‖Δ g‖ ^ 2`, it takes `Δ g / ‖Δ g‖ ^ 2`, the constant in the
expansion of `ω(g) vacElem` into translates, to `σ (Δ g) / Δ g` (`multiplierRatio`) times itself.
Here `Δ = finMultiplier` is the multiplier of the Weil action at finite points. -/
lemma map_finMultiplier_div_norm_sq :
    σ (finMultiplier g / ‖finMultiplier g‖ ^ 2) =
      multiplierRatio σ g * (finMultiplier g / ‖finMultiplier g‖ ^ 2) := by
  have h_index : σ ((‖finMultiplier g‖ : ℂ) ^ 2) = (‖finMultiplier g‖ : ℂ) ^ 2 := by
    rw [← ofReal_pow, norm_finMultiplier_sq, ofReal_natCast, map_natCast]
  rw [map_div₀, h_index, multiplierRatio, div_mul_div_cancel₀ (finMultiplier_ne_zero g)]

/-! ### The scale is a unitary adele times a unit -/

variable {σ}

/-- Let `selfDualAddChar` be the additive character of the finite adeles for which `Ô` is self-dual.
If a ring endomorphism `σ` of `ℂ` takes `selfDualAddChar z` to `selfDualAddChar (t z)` for all `z`,
then `t` is a unit at every finite place. -/
lemma v_eq_one_of_map_selfDualAddChar {t : 𝔸f E}
    (hψ : ∀ z : 𝔸f E, σ (selfDualAddChar E z) = selfDualAddChar E (t * z))
    (w : FinPlace E) : Valued.v (t w) = 1 := by
  -- As `Ô` is its own dual under `selfDualAddChar`, `t z` is integral exactly when `z` is.
  have h_dual (z : 𝔸f E) : t * z ∈ Ô E ↔ z ∈ Ô E := by
    rw [← forall_selfDualAddChar_mul_eq_one_iff, ← forall_selfDualAddChar_mul_eq_one_iff z]
    simp_rw [mul_assoc t, ← hψ, map_eq_one_iff σ σ.injective]
  have h_single (z : 𝔸f E) (x : LocField w) :
      z * singleAdele w x ∈ Ô E ↔ Valued.v (x * z w) ≤ 1 := by
    rw [mem_Ô, ← and_forall_ne w]
    -- `map_mul` would split `Valued.v (x * z w)`, so it is left out.
    simp +contextual [mul_comm x, -map_mul]
  have h_local (x : LocField w) : Valued.v (x * t w) ≤ 1 ↔ Valued.v x ≤ 1 := by
    rw [← h_single, h_dual, ← one_mul (singleAdele w x), h_single]
    simp
  -- Test this with `x = 1` and with the inverse of a uniformiser.
  refine LE.le.eq_of_not_lt (by simpa using (h_local 1).2 (by simp)) ?_
  rw [← v_uniformizer_inv_mul_le_one_iff, h_local, ← mul_one (uniformizer w).val⁻¹,
    v_uniformizer_inv_mul_le_one_iff]
  simp

/-- If `R ∩ R̄ = ∅` and `b b̄` is a unit at every finite place, then `b` is the product of an adele
of norm one and a unit `a` of the ring `Ô` of integral finite adeles that equals 1 at the places of
`R` (`idem R` is the idempotent adele that is 1 exactly at `R`). -/
lemma exists_unitary_mul_unit {b : 𝔸f E} {R : Set (FinPlace E)} (hR : R.IsConjDisjoint)
    (hb : ∀ w : FinPlace E, Valued.v ((b * star b) w) = 1) :
    ∃ (u : unitary (𝔸f E)) (a : (Ô E)ˣ), b = u.val * a.val ∧ idem R * a.val = idem R := by
  -- A unit `x` of `Ô` has the norm of `b`. It is changed to a unit `a` of the same norm that is
  -- `1` on `R`, and then `u = b / a`.
  obtain ⟨x, hx⟩ : ∃ x : (Ô E)ˣ, star x.val.val * x.val.val = b * star b :=
    exists_unit_star_mul_self_eq (star_mul_star b b) hb
  -- `cut y` is `1` on `R`, `y ȳ` on `R̄` and `y` elsewhere; it is multiplicative and has
  -- the same norm as `y`.
  let e : 𝔸f E := idem R
  have h_idem : e * e = e := idem_mul_self R
  have h_idem_star : star e * star e = star e := by rw [← star_mul', h_idem]
  have h_disj : e * star e = 0 := idem_mul_star hR
  let cut (y : 𝔸f E) : 𝔸f E := y + e * (1 - y) - star (e * (1 - y)) * y
  have h_mem {y : 𝔸f E} (hy : y ∈ Ô E) : cut y ∈ Ô E :=
    have h_part : e * (1 - y) ∈ Ô E := mul_mem (idem_mem_Ô R) (sub_mem (one_mem _) hy)
    sub_mem (add_mem hy h_part) (mul_mem (star_mem_Ô h_part) hy)
  have h_norm (y : 𝔸f E) : cut y * star (cut y) = y * star y := by
    simp only [cut, star_sub, star_add, star_mul', star_star, star_one]
    grind -- uses that `e` and `star e` are orthogonal idempotents
  have h_mul (y z : 𝔸f E) : cut y * cut z = cut (y * z) := by
    simp only [cut, star_sub, star_mul', star_one]
    grind
  have h_cut_on (y : 𝔸f E) : e * cut y = e := by
    simp only [cut, star_mul']
    grind
  have h_inv : cut x.val * cut x⁻¹.val = 1 := by
    simp only [h_mul, ← Subring.coe_mul, x.mul_inv, Subring.coe_one]
    simp [cut]
  let a : (Ô E)ˣ := .mkOfMulEqOne ⟨_, h_mem x.val.2⟩ ⟨_, h_mem x⁻¹.val.2⟩ (Subtype.ext h_inv)
  -- `a` has the norm of `x`, which is that of `b`, so `b / a` has norm `1`.
  have h_norm_x : cut x.val * star (cut x.val) = b * star b := by rw [h_norm, mul_comm, hx]
  have h_unitary : b * cut x⁻¹.val * star (b * cut x⁻¹.val) = 1 := by
    rw [star_mul', mul_mul_mul_comm, ← h_norm_x, mul_mul_mul_comm, ← star_mul', h_inv, star_one,
      one_mul]
  have h_eq : b = b * cut x⁻¹.val * cut x.val := by
    rw [mul_assoc, mul_comm (cut x⁻¹.val), h_inv, mul_one]
  exact ⟨⟨b * cut x⁻¹.val, (mul_comm _ _).trans h_unitary, h_unitary⟩, a, h_eq, h_cut_on _⟩

/-! ### Maps that scale finite translations -/

omit [WeilData E] in
lemma scalarFin_mulVec (u : unitary (𝔸f E)) (x : n → 𝔸f E) :
    (scalarFin n u).val.val *ᵥ x = u.val • x := by
  simp [scalarFin]

/-- Let `Λ = stdLattice E n`. A unit `a` of the ring `Ô` of integral finite adeles permutes the
cosets of `Λ ∩ g⁻¹ Λ` in `Λ`. Hence it does not change the sum of the translates of the vacuum by
`g q` (`finHeisenbergOp` is the normalised finite Heisenberg operator), `q` running over these
cosets; this sum is `ω(g) vacElem` up to a scalar (`New.Space.omega_vacElem_sum`). -/
lemma Space.finsum_finHeisenbergOp_unit_smul (a : (Ô E)ˣ) (g : Gf E n) :
    ∑ᶠ q : stdLattice E n ⧸
        ((stdLattice E n).comap g.val.val.mulVecLin).addSubgroupOf (stdLattice E n),
      V.finHeisenbergOp (a.val.val • g.val.val *ᵥ q.out.val) V.vacElem =
    ∑ᶠ q : stdLattice E n ⧸
        ((stdLattice E n).comap g.val.val.mulVecLin).addSubgroupOf (stdLattice E n),
      V.finHeisenbergOp (g.val.val *ᵥ q.out.val) V.vacElem := by
  let Λ : AddSubgroup (n → 𝔸f E) := stdLattice E n
  let Λ' : AddSubgroup Λ := (Λ.comap g.val.val.mulVecLin).addSubgroupOf Λ
  -- Multiplication by `a` is an automorphism `mulUnit` of `Λ` that preserves `Λ' = Λ ∩ g⁻¹ Λ`.
  let mulUnit : Λ ≃+ Λ :=
    { toFun x := ⟨a.val.val • x.val, smul_mem_stdLattice a.val.2 x.2⟩
      invFun x := ⟨a⁻¹.val.val • x.val, smul_mem_stdLattice a⁻¹.val.2 x.2⟩
      left_inv x := Subtype.ext (inv_smul_smul a x.val)
      right_inv x := Subtype.ext (smul_inv_smul a x.val)
      map_add' x y := Subtype.ext (smul_add a.val.val x.val y.val) }
  have h_map : Λ'.map mulUnit = Λ' := AddSubgroup.ext fun x ↦ by
    rw [AddSubgroup.map_equiv_eq_comap_symm]
    change g.val.val *ᵥ a⁻¹.val.val • x.val ∈ Λ ↔ g.val.val *ᵥ x.val ∈ Λ
    rw [mulVec_smul]
    exact ⟨fun h ↦ by simpa [smul_smul, ← Subring.coe_mul] using smul_mem_stdLattice a.val.2 h,
      smul_mem_stdLattice a⁻¹.val.2⟩
  -- The term at a coset times `a` is the term at the coset moved by `mulUnit`.
  let perm : Λ ⧸ Λ' ≃+ Λ ⧸ Λ' := QuotientAddGroup.congr Λ' Λ' mulUnit h_map
  have h_term (q : Λ ⧸ Λ') : V.finHeisenbergOp (a.val.val • g.val.val *ᵥ q.out.val) V.vacElem =
      V.finHeisenbergOp (g.val.val *ᵥ (perm q).out.val) V.vacElem := by
    have h_rep : QuotientAddGroup.mk (mulUnit q.out) = perm q := congrArg perm q.out_eq'
    rw [← mulVec_smul]
    exact (V.finHeisenbergOp_mulVec_out_vacElem h_rep).symm
  exact finsum_eq_of_bijective perm perm.bijective h_term

/-- The `σ`-semilinear map `L` on the data of `V` scales finite translations by the finite adele
`b`: it keeps the finite part, spanned by the translates of the vacuum, and turns the translation by
`x` into that by `b x` there, and `σ` acts on the additive character `selfDualAddChar` as
multiplication by `b b̄` does. -/
structure Space.ScalesTranslations (V : Space E n s) (σ : ℂ →+* ℂ) (b : 𝔸f E)
    (L : 𝒮 V →ₛₗ[σ] 𝒮 V) : Prop where
  /-- `σ` takes `selfDualAddChar z` to `selfDualAddChar (b b̄ z)`. -/
  map_selfDualAddChar (z : 𝔸f E) : σ (selfDualAddChar E z) = selfDualAddChar E (b * star b * z)
  /-- `L` maps the finite part to itself. -/
  map_mem {f : 𝒮 V} (hf : f ∈ V.finitePart) : L f ∈ V.finitePart
  /-- On the finite part, `L ϱ(x) = ϱ(b x) L` for the finite vectors `finVec x`. -/
  map_rho {f : 𝒮 V} (hf : f ∈ V.finitePart) (x : n → 𝔸f E) :
    L (V.ϱ (finVec x) f) = V.ϱ (finVec (b • x)) (L f)

namespace Space.ScalesTranslations

variable {V : Space E n s} {σ : ℂ →+* ℂ} {b : 𝔸f E} {L : 𝒮 V →ₛₗ[σ] 𝒮 V} {f : 𝒮 V}

/-- Suppose the `σ`-semilinear map `L` on 𝒮(V) scales finite translations by `b`: it keeps the
finite part (the span of the translates of the vacuum under the finite Heisenberg operators), turns
the translation by `x` into that by `b x` there, and `σ` acts on `selfDualAddChar` as multiplication
by `b b̄` does. Then for `f` in the finite part, `L (finHeisenbergOp x f) = finHeisenbergOp (b x) (L
f)`, because `σ` takes the phase `semichar x` to `semichar (b x)`. Here `finHeisenbergOp x` is
`semichar x • ϱ (finVec x)`, with the phase `semichar x` = ψ(c₀ x*x / 2), c₀ = `traceOneAdele`. -/
lemma map_finHeisenbergOp (hL : V.ScalesTranslations σ b L) (hf : f ∈ V.finitePart) (x : n → 𝔸f E) :
    L (V.finHeisenbergOp x f) = V.finHeisenbergOp (b • x) (L f) := by
  have h_phase : σ (semichar x) = semichar (b • x) := by
    simp only [semichar, hL.map_selfDualAddChar, star_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring_nf
  simp only [finHeisenbergOp, _root_.smul_apply, map_smulₛₗ, h_phase, hL.map_rho hf]

/-- Let `L` be a `σ`-semilinear map on `𝒮 V` that scales finite translations by `u a`, where `a` is
a finite adele and `u` a finite adele of norm one. This means L keeps the finite part spanned by the
translates of the vacuum, turns the translation by x there into the translation by `u a x`, and σ
acts on `selfDualAddChar` as multiplication by (ua)(ua)‾ does. Then `ω(1, u⁻¹) ∘ L` scales finite
translations by `a`, where `ω` is the Weil representation and `scalarFin n u` is the scalar matrix u
in `Gf E n`. -/
lemma omega_inv_comp {u : unitary (𝔸f E)} {a : 𝔸f E} (hL : V.ScalesTranslations σ (u * a) L) :
    V.ScalesTranslations σ a ((V.ω (1, (scalarFin n u)⁻¹)).toLinearMap ∘ₛₗ L) where
  map_selfDualAddChar z := by
    rw [hL.map_selfDualAddChar, star_mul', mul_mul_mul_comm, mul_star_self_of_mem u.2, one_mul]
  map_mem hf := omega_mem_finitePart _ (hL.map_mem hf)
  map_rho {f} hf x := by
    have h_scalar : (scalarFin n u)⁻¹.val.val *ᵥ (u.val * a) • x = a • x := by
      simp [mul_smul, ← scalarFin_mulVec u]
    change V.ω (1, (scalarFin n u)⁻¹) (L (V.ϱ (finVec x) f)) =
      V.ϱ (finVec (a • x)) (V.ω (1, (scalarFin n u)⁻¹) (L f))
    rw [hL.map_rho hf, omega_rho, mulVec_finVec, ← h_scalar]
    rfl

/-- If `L` scales finite translations by a unit of the ring `Ô` of integral finite adeles, it sends
the vacuum vector `vacElem` to a multiple of itself. -/
lemma exists_map_vacElem_of_unit {a : (Ô E)ˣ} (hL : V.ScalesTranslations σ a.val.val L) :
    ∃ c : ℂ, L V.vacElem = c • V.vacElem := by
  -- The translations by the lattice fix the vacuum, hence its image.
  have h_fix (y : n → 𝔸f E) (hy : y ∈ stdLattice E n) :
      V.finHeisenbergOp y (L V.vacElem) = L V.vacElem :=
    calc _ = V.finHeisenbergOp (a.val.val • a⁻¹.val.val • y) (L V.vacElem) := by
          simp [smul_smul, ← Subring.coe_mul]
      _ = L (V.finHeisenbergOp (a⁻¹.val.val • y) V.vacElem) :=
        (hL.map_finHeisenbergOp vacElem_mem_finitePart _).symm
      _ = L V.vacElem := by rw [finHeisenbergOp_vacElem (smul_mem_stdLattice a⁻¹.val.2 hy)]
  simpa [Prod.mk_one_one] using exists_eq_smul_omega_vacElem (g := 1)
    (hL.map_mem vacElem_mem_finitePart) (by simpa using h_fix)

/-- If `L` scales finite translations by a unit of `Ô`, then `L ω(g) = (σ (Δ g) / Δ g) ω(g) L` on
the finite part, the span of the translates of the vacuum. Here `Δ = finMultiplier` is the
multiplier of the Weil representation `ω`, and `multiplierRatio σ g` is this factor. -/
lemma map_omega_of_unit {a : (Ô E)ˣ} (hL : V.ScalesTranslations σ a.val.val L) (g : Gf E n)
    (hf : f ∈ V.finitePart) :
    L (V.ω (1, g) f) = multiplierRatio σ g • V.ω (1, g) (L f) := by
  obtain ⟨c, hc⟩ := hL.exists_map_vacElem_of_unit
  -- For the vacuum, expand `ω(g) vacElem` into translates over the finitely many cosets of `Λ'`;
  -- `L` multiplies their sum by `c`, as `a` permutes the cosets.
  let Λ : AddSubgroup (n → 𝔸f E) := stdLattice E n
  let Λ' : AddSubgroup Λ := (Λ.comap g.val.val.mulVecLin).addSubgroupOf Λ
  have h_finite : Finite (Λ ⧸ Λ') :=
    Nat.finite_of_card_ne_zero (isCompact_stdLattice.relIndex_ne_zero_add
      (isOpen_stdLattice.preimage (f := g.val.val.mulVec) (by fun_prop)))
  have h_term (y : n → 𝔸f E) :
      L (V.finHeisenbergOp y V.vacElem) = c • V.finHeisenbergOp (a.val.val • y) V.vacElem := by
    rw [hL.map_finHeisenbergOp vacElem_mem_finitePart, hc, map_smul]
  have h_sum : L (∑ᶠ q : Λ ⧸ Λ', V.finHeisenbergOp (g.val.val *ᵥ q.out.val) V.vacElem) =
      c • ∑ᶠ q : Λ ⧸ Λ', V.finHeisenbergOp (g.val.val *ᵥ q.out.val) V.vacElem := by
    simp only [map_finsum L (Set.toFinite _), h_term]
    rw [← smul_finsum, finsum_finHeisenbergOp_unit_smul]
  have h_vac : L (V.ω (1, g) V.vacElem) = multiplierRatio σ g • V.ω (1, g) (L V.vacElem) := by
    rw [hc, map_smul, omega_vacElem_sum, map_smulₛₗ, h_sum, map_finMultiplier_div_norm_sq, mul_smul,
      smul_comm c]
  -- Both sides turn the translation by `x` into that by `a g x`, and the translates span.
  induction hf using span_induction with
  | mem _ h_gen =>
    obtain ⟨x, rfl⟩ := h_gen
    rw [omega_finHeisenbergOp, hL.map_finHeisenbergOp
      (omega_mem_finitePart g vacElem_mem_finitePart), h_vac,
      hL.map_finHeisenbergOp vacElem_mem_finitePart, omega_finHeisenbergOp, map_smul, mulVec_smul]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx, smul_comm (σ r)]

omit [DecidableEq n] in
/-- Let `σ` take `selfDualAddChar z` to `selfDualAddChar (a ā z)`, where `a` is `1` on the set `R`
of places. Then `σ` takes the translate by `y` of the box function above `R` to its translate by
`a y`. Here `schrodingerAct R y` is the translation in the Schrödinger model at `R`,
`boxIndicator n R` the indicator of the vectors integral at `R`, and `idem R` the adele that is `1`
exactly at `R`. -/
lemma _root_.New.map_schrodingerAct_boxIndicator {a : 𝔸f E} {R : Set (FinPlace E)}
    (hψ : ∀ z : 𝔸f E, σ (selfDualAddChar E z) = selfDualAddChar E (a * star a * z))
    (ha : idem R * a = idem R) (y : n → 𝔸f E) :
    σ ∘ schrodingerAct R y (boxIndicator n R) = schrodingerAct R (a • y) (boxIndicator n R) := by
  -- Above `R` the vectors `y` and `a y` agree, so only the character sees the change.
  ext x
  have h_cut (z : n → 𝔸f E) : idem R • (z + a • y) = idem R • (z + y) := by simp [smul_smul, ha]
  have h_box : σ (boxIndicator n R (x + y)) = boxIndicator n R (x + a • y) := by
    classical
    simp [integralBox, smul_smul, ha, apply_ite σ]
  have h_phase : a * star a * (half * star y ⬝ᵥ idem R • (x + (x + y))) =
      half * star (a • y) ⬝ᵥ idem R • (x + (x + a • y)) := by
    rw [← add_assoc, ← add_assoc, h_cut, star_smul, smul_dotProduct, dotProduct_smul]
    linear_combination (star a * half * star y ⬝ᵥ (x + x + y)) * ha
  simp only [schrodingerAct, Function.comp_apply, LinearMap.pi_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, map_mul, hψ, h_phase, h_box]

/-- Let `L` scale finite translations by an adele `a` that is `1` on a set `R` of places disjoint
from its conjugate, and let `L vacElem = c vacElem`, `vacElem` being the vacuum vector. Then
`L (Ψ ⊗ vacElem) = c ((σ ∘ Ψ) ⊗ vacElem)` for `Ψ` Schwartz–Bruhat at the places of `R`. Here
`Ψ ⊗` is `V.schrodingerOp R Ψ`, the operator on data with component `Ψ` at these places. -/
lemma map_schrodingerOp_of_map_vacElem {a : 𝔸f E} (hL : V.ScalesTranslations σ a L)
    {R : Set (FinPlace E)} (hR : R.IsConjDisjoint) (ha : idem R * a = idem R) {c : ℂ}
    (hc : L V.vacElem = c • V.vacElem) {Ψ : (n → 𝔸f E) → ℂ} (hΨ : IsSchwartzBruhat R Ψ) :
    L (V.schrodingerOp R Ψ V.vacElem) = c • V.schrodingerOp R (σ ∘ Ψ) V.vacElem := by
  -- `Ψ` is a combination of translates of the box function, which name the translates of the
  -- vacuum by `ϱ` (`schrodingerOp_schrodingerAct_boxIndicator`); `L` scales both by `a`.
  obtain ⟨d, rfl : ∑ y ∈ d.support, d y • schrodingerAct R y (boxIndicator n R) = Ψ⟩ :=
    mem_range_schrodingerCombination hR hΨ
  have h_term (y : n → 𝔸f E) :
      L (V.schrodingerOp R (schrodingerAct R y (boxIndicator n R)) V.vacElem) =
        c • V.schrodingerOp R (schrodingerAct R (a • y) (boxIndicator n R)) V.vacElem := by
    rw [schrodingerOp_schrodingerAct_boxIndicator hR, schrodingerOp_schrodingerAct_boxIndicator hR,
      projOn_vacElem, hL.map_rho vacElem_mem_finitePart, hc, map_smul, smul_comm a]
  have h_sum : σ ∘ ∑ y ∈ d.support, d y • schrodingerAct R y (boxIndicator n R) =
      ∑ y ∈ d.support, σ (d y) • schrodingerAct R (a • y) (boxIndicator n R) := by
    simp [funext_iff, ← map_schrodingerAct_boxIndicator hL.map_selfDualAddChar ha]
  simp [h_sum, h_term, Finset.smul_sum, smul_comm c]

/-- For `R` disjoint from its conjugate, the scale `b` is a unitary adele times a unit of `Ô` that
is `1` on `R`. -/
lemma exists_eq_unitary_mul_unit (hL : V.ScalesTranslations σ b L) {R : Set (FinPlace E)}
    (hR : R.IsConjDisjoint) :
    ∃ (u : unitary (𝔸f E)) (a : (Ô E)ˣ), b = u.val * a.val ∧ idem R * a.val = idem R :=
  exists_unitary_mul_unit hR (v_eq_one_of_map_selfDualAddChar hL.map_selfDualAddChar)

/-- Suppose the `σ`-semilinear map `L` on 𝒮(V) scales finite translations by the finite adele `b`:
it keeps the finite part spanned by the translates of the vacuum, turns the translation by `x` into
that by `b x` there, and `σ` acts on `selfDualAddChar` as multiplication by `b b̄` does. Then `b` is
a unit of the finite adeles. -/
lemma isUnit (hL : V.ScalesTranslations σ b L) : IsUnit b := by
  obtain ⟨u, a, rfl, -⟩ := hL.exists_eq_unitary_mul_unit (R := ∅) disjoint_bot_left
  exact isUnit_coe.mul (a.isUnit.map (Ô E).subtype)

/-- Let `L` be a `σ`-semilinear map on the data of `V` that scales finite translations by the finite
adele `b`: it preserves the finite part (spanned by the translates of the vacuum), turns translation
by `x` into translation by `b x` there, and `σ` acts on `selfDualAddChar` as multiplication by
`b b̄` does. Then for a finite point `g` and `f` in the finite part,
`L (ω(1, g) f) = (σ (Δ g) / Δ g) • ω(1, g) (L f)`, where `Δ = finMultiplier` is the multiplier of
the Weil representation. This is the Galois law for the finite Weil representation. -/
theorem map_omega (hL : V.ScalesTranslations σ b L) (g : Gf E n) (hf : f ∈ V.finitePart) :
    L (V.ω (1, g) f) = multiplierRatio σ g • V.ω (1, g) (L f) := by
  -- Write `b = u a`; the law holds for `ω(u)⁻¹ L`, and `u` is central.
  obtain ⟨u, a, rfl, -⟩ := hL.exists_eq_unitary_mul_unit (R := ∅) disjoint_bot_left
  have h_unit : V.ω (1, (scalarFin n u)⁻¹) (L (V.ω (1, g) f)) =
      multiplierRatio σ g • V.ω (1, g) (V.ω (1, (scalarFin n u)⁻¹) (L f)) :=
    hL.omega_inv_comp.map_omega_of_unit g hf
  simpa [rep_apply_apply, (Seesaw.commute_scalarFin g).left_comm, Prod.mk_one_one] using
    congrArg (V.ω (1, scalarFin n u)) h_unit

/-- Let `L` be `σ`-semilinear and scale finite translations, and let `R` be a set of places disjoint
from its conjugate. There are a number `c` and a unitary adele `u`, acting as a scalar matrix, with
`L vacElem = c ω(u) vacElem` and `L (Ψ ⊗ vacElem) = c ω(u) ((σ ∘ Ψ) ⊗ vacElem)` for all `Ψ`
Schwartz–Bruhat above `R`, where `Ψ ⊗` is `V.schrodingerOp R Ψ`. -/
theorem exists_map_schrodingerOp (hL : V.ScalesTranslations σ b L) {R : Set (FinPlace E)}
    (hR : R.IsConjDisjoint) :
    ∃ (c : ℂ) (u : unitary (𝔸f E)),
      L V.vacElem = c • V.ω (1, scalarFin n u) V.vacElem ∧
      ∀ Ψ : (n → 𝔸f E) → ℂ, IsSchwartzBruhat R Ψ →
        L (V.schrodingerOp R Ψ V.vacElem) = c • V.ω (1, scalarFin n u)
          (V.schrodingerOp R (σ ∘ Ψ) V.vacElem) := by
  -- Write `b = u a` with `a = 1` on `R`, and apply `ω(u)` to the laws for `ω(u)⁻¹ L`.
  obtain ⟨u, a, rfl, ha⟩ := hL.exists_eq_unitary_mul_unit hR
  obtain ⟨c, hc⟩ := hL.omega_inv_comp.exists_map_vacElem_of_unit
  have h_move {f f' : 𝒮 V} (h : V.ω (1, (scalarFin n u)⁻¹) (L f) = c • f') :
      L f = c • V.ω (1, scalarFin n u) f' := by
    simpa [rep_apply_apply, Prod.mk_one_one] using congrArg (V.ω (1, scalarFin n u)) h
  exact ⟨c, u, h_move hc, fun Ψ hΨ ↦ h_move
    (hL.omega_inv_comp.map_schrodingerOp_of_map_vacElem hR ha hc hΨ)⟩

end Space.ScalesTranslations

end New

end

end GrhPort5

-- New.Derivatives.Vacuum.ShortVectors
section GrhPort6

/-!
# Tight frames in `𝔞₀`

A tight frame of length `h` is a finite family of vectors `y` of the lattice `𝔞₀`, counted with
multiplicities, such that `∑ y, (y† z) y = h z` for all `z`: a resolution of `h`.

* `New.Parameters.exists_isTightFrame_coprime`: a tight frame in `𝔞₀` of a length `h` prime to `q₁`,
  namely `New.Parameters.dualResolutionFactor`.
* `New.Parameters.exists_isTightFrame_of_coprime`: this frame and the powers of `ζ` give tight
  frames of every length `m ≥ q₁ h + R (q₁ + h)` with multiplicities at least `R`.
* `New.Data.exists_short_isTightFrame_coprime`: the length `h` is at most the weight `b`, and the
  two frames contain a vector `y` with `HasUnitLinearForm`.
* `New.Data.exists_isTightFrame`: a tight frame of length `p₀ p₁ = D.M` with large multiplicities,
  where `p₀` and `p₁` are the two primes `D.levelPrime 0` and `D.levelPrime 1` of the data.

The powers of `ζ` are a tight frame of length `q₁`. The frame of length `h` comes from the powers of
`ζ⁻¹` and the orbits `ζ ^ k * τ(e i)` of a multiple `e i` in `𝔞₀` of their dual basis for the
Hermitian form `y'† y`, by replacing some pairs of members by their sums; the cross terms add
`β ^ j + conj β ^ j` to the length, which makes it prime to `q₁`.

Notions from other files:
* `P.E s` is the field `E = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity
  of order `q₁ = P.q₁ s = P.q₀ * towerDeg s`; here `q₀ = P.q₀` is the fixed modulus of the
  parameters and `towerDeg s = 3 ^ (log₃ s + 5) * 2 ^ s`. `P.zetaInt s` is `ζ` as an element of
  `𝓞 E`. For admissible data `D` the exponent `s` is `D.towerExp`, so that `D.E = P.E D.towerExp`.
* `P.Φ s` is the set of infinite places of `E`, a group isomorphic to `Gal(E/K)` by
  `P.galOfPlace s`; `Φ τ` is the complex embedding of `E` chosen at the infinite place `τ`.
* `finiteImage id y ∈ Ô E` says that `y` lies in the lattice `𝔞₀ = E ∩ α Ô`, where `α` is the idele
  of the Weil data and `Ô` is the ring of integral finite adeles.
* `P.periodFactor s` is a complex number; by `norm_iota_periodFactor` its absolute value at an
  embedding `ιₚ : ℂ →+* ℂ_[p]` is given by the idele `α`.
* `β = (1 + √-d) / 2` is `quadGen d` in `ℂ`, `QuadField.betaK d` in `𝓞 K` and `P.betaKInE s` in
  `𝓞 E`.

In comments `P'(ζ)` is `P.relDifferentGen s`, the value at `ζ` of the derivative of the cyclotomic
polynomial of order `q₁`; `φ(q₁)` is the totient of `q₁`, `j` is the least integer with
`2 ^ j ≥ q₁`, and `y'† y = ∑ τ, τ(y) conj τ(y')`.
-/

open Polynomial Finset ComplexConjugate NumberField

namespace New

section Families

variable {E I J : Type} [Field E] [CMType E] [WeilData E] [Fintype I] [Fintype J]

/-- The lattice of the `x` with `finiteImage id x = α⁻¹ x` integral at every finite place, that is
`E ∩ α Ô`, is closed under addition. -/
lemma finiteImage_add_mem {x y : E} (hx : finiteImage id x ∈ Ô E) (hy : finiteImage id y ∈ Ô E) :
    finiteImage id (x + y) ∈ Ô E := by
  simpa [finiteImage, mul_add] using add_mem hx hy

/-- The lattice of the `y` with `finiteImage id y = α⁻¹ y` integral at every finite place, that is
`E ∩ α Ô`, is closed under multiplication by integers of `E`. -/
lemma finiteImage_mul_mem (a : 𝓞 E) {y : E} (hy : finiteImage id y ∈ Ô E) :
    finiteImage id (a * y) ∈ Ô E := by
  simpa [finiteImage, mul_left_comm] using mul_mem (algebraMap_mem_Ô.2 a.isIntegral_coe) hy

omit [Fintype I] in
/-- A finite sum of products `z i * conj (z i)` equals the real number `r` if and only if `r` is the
sum of the squared norms. -/
lemma sum_mul_conj_eq_ofReal_iff (t : Finset I) (z : I → ℂ) (r : ℝ) :
    ∑ i ∈ t, z i * conj (z i) = r ↔ r = ∑ i ∈ t, ‖z i‖ ^ 2 := by
  simp [Complex.mul_conj', ← Complex.ofReal_inj, eq_comm]

/-- The disjoint union of a tight frame `w` with multiplicities `m` and frame bound `M` and a tight
frame `w'` with multiplicities `m'` and frame bound `M'` is a tight frame with frame bound `M + M'`.
This disjoint union is the family `Sum.elim w w'` with multiplicities `Sum.elim m m'`. -/
lemma IsTightFrame.sumElim {w : I → E} {w' : J → E} {m : I → ℕ} {m' : J → ℕ} {M M' : ℕ}
    (hw : IsTightFrame w m M) (hw' : IsTightFrame w' m' M') :
    IsTightFrame (Sum.elim w w') (Sum.elim m m') (M + M') := by
  refine ⟨Sum.forall.2 ⟨hw.finiteImage_mem, hw'.finiteImage_mem⟩, fun σ τ ↦ ?_⟩
  simp [Fintype.sum_sum_type, hw.sum_mul_conj, hw'.sum_mul_conj, ite_add_ite]

/-- The disjoint union of finitely many tight frames `v i` of lengths `L i`, all with multiplicities
`1`, is a tight frame of length `∑ i, L i`. -/
lemma IsTightFrame.join_family {v : I → J → E} {L : I → ℕ}
    (hv : ∀ i : I, IsTightFrame (v i) 1 (L i)) :
    IsTightFrame (fun x : I × J ↦ v x.1 x.2) 1 (∑ i : I, L i) := by
  refine ⟨fun ⟨i, j⟩ ↦ (hv i).finiteImage_mem j, fun σ τ ↦ ?_⟩
  have h_sum (i : I) : ∑ j, Φ σ (v i j) * conj (Φ τ (v i j)) = if σ = τ then ↑(L i) else 0 := by
    simpa using (hv i).sum_mul_conj σ τ
  simp [Fintype.sum_prod_type, h_sum]

/-- Let `w` be a tight frame of length `M` with multiplicities `1`, meaning each member is taken
once. Let `pair` select disjoint pairs of members, indexed by `J`. Suppose the cross terms of all
pairs add up to `t` times the identity matrix for an integer `t`. Then `M + t` is a natural number
`L`, and the unpaired members together with the sums of the pairs are a tight frame of length
`L`. -/
lemma IsTightFrame.replace_pairs {w : I → E} {M : ℕ} [DecidableEq I] (hw : IsTightFrame w 1 M)
    (pair : J ⊕ J ↪ I) {t : ℤ}
    (h_cross : ∀ σ τ : InfinitePlace E,
      ∑ j : J, Φ σ (w (pair (.inl j))) * conj (Φ τ (w (pair (.inr j)))) +
        ∑ j : J, Φ σ (w (pair (.inr j))) * conj (Φ τ (w (pair (.inl j)))) =
          if σ = τ then (t : ℂ) else 0) :
    ∃ L : ℕ, (L : ℤ) = M + t ∧
      IsTightFrame (Sum.elim (fun i : ↥(univ.map pair)ᶜ ↦ w i)
        fun j : J ↦ w (pair (.inl j)) + w (pair (.inr j))) 1 L := by
  set v : ↥(univ.map pair)ᶜ ⊕ J → E :=
    Sum.elim (fun i ↦ w i) fun j : J ↦ w (pair (.inl j)) + w (pair (.inr j)) with hv
  have h_sum (σ τ : InfinitePlace E) :
      ∑ x, Φ σ (v x) * conj (Φ τ (v x)) = if σ = τ then ((M + t : ℤ) : ℂ) else 0 := by
    let g (i : I) : ℂ := Φ σ (w i) * conj (Φ τ (w i))
    have h_old : ∑ i, g i = if σ = τ then (M : ℂ) else 0 := by simpa using hw.sum_mul_conj σ τ
    calc ∑ x, Φ σ (v x) * conj (Φ τ (v x)) = ∑ i, g i + if σ = τ then (t : ℂ) else 0 := by
          rw [← h_cross, ← sum_compl_add_sum (univ.map pair) g, ← sum_coe_sort (univ.map pair)ᶜ]
          simp only [hv, g, sum_map, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add,
            add_mul, mul_add, sum_add_distrib]
          ring
      _ = _ := by rw [h_old]; split_ifs <;> simp
  -- A diagonal entry is a sum of squared absolute values.
  have h_nonneg : 0 ≤ M + t := by
    obtain ⟨σ⟩ : Nonempty (InfinitePlace E) := inferInstance
    have h_real : ((M + t : ℤ) : ℝ) = ∑ x, ‖Φ σ (v x)‖ ^ 2 :=
      (sum_mul_conj_eq_ofReal_iff univ (fun x ↦ Φ σ (v x)) _).1 (by simpa using h_sum σ σ)
    have h_cast_nonneg : (0 : ℝ) ≤ (M + t : ℤ) := by
      rw [h_real]
      positivity
    exact_mod_cast h_cast_nonneg
  lift (M : ℤ) + t to ℕ using h_nonneg with L hL
  refine ⟨L, rfl, Sum.forall.2 ⟨fun i ↦ hw.finiteImage_mem i, fun j ↦ ?_⟩, fun σ τ ↦ ?_⟩
  · exact finiteImage_add_mem (hw.finiteImage_mem _) (hw.finiteImage_mem _)
  · simpa using h_sum σ τ

end Families

/-- Let `d` be a prime with `d ≡ 7 mod 8`. An element of `K = ℚ(√-d)` fixed by complex conjugation
is rational. -/
lemma QuadField.exists_algebraMap_eq_of_star_eq {d : ℕ} [PrimeSevenModEight d] {a : QuadField d}
    (ha : star a = a) : ∃ q : ℚ, algebraMap ℚ (QuadField d) q = a := by
  -- The maximal real subfield of the quadratic field `K` does not contain `√-d`, so it is `ℚ`.
  let R : IntermediateField ℚ (QuadField d) :=
    (maximalRealSubfield (QuadField d)).toIntermediateField (by simp)
  have h_mem {x : QuadField d} : x ∈ R ↔ star x = x := mem_maximalRealSubfield_iff_star_eq
  have h_prime : (Module.finrank ℚ (QuadField d)).Prime := by
    simp [QuadField.finrank_eq_two, Nat.prime_two]
  have h_sqrt : QuadField.sqrtNegD d ∉ R := by
    simp [h_mem, neg_eq_self, Subtype.ext_iff, NeZero.ne]
  rcases (IntermediateField.isSimpleOrder_of_finrank_prime ℚ (QuadField d) h_prime).eq_bot_or_eq_top
    R with h_bot | h_top
  · exact IntermediateField.mem_bot.1 (h_bot.le (h_mem.2 ha))
  · exact absurd (h_top.ge IntermediateField.mem_top) h_sqrt

/-- Let `d` be a prime with `d ≡ 7 mod 8`. If a complex number `z` lies in `quadInt d`, the ring of
integers of `K = ℚ(√-d)` as a subring of `ℂ`, and is real, then `z` is a rational integer. -/
lemma exists_eq_intCast_of_mem_quadInt_of_conj_eq {d : ℕ} [PrimeSevenModEight d] {z : ℂ}
    (hz : z ∈ quadInt d) (h_real : conj z = z) : ∃ n : ℤ, z = n := by
  obtain ⟨a, rfl⟩ : ∃ a : 𝓞 (QuadField d), ((a : QuadField d) : ℂ) = z := RingHom.mem_range.1 hz
  have ha_real : star (a : QuadField d) = a :=
    Subtype.ext ((QuadField.coe_star_eq_conj d a).trans h_real)
  obtain ⟨q, hq⟩ : ∃ q : ℚ, algebraMap ℚ (QuadField d) q = a :=
    QuadField.exists_algebraMap_eq_of_star_eq ha_real
  have h_int : IsIntegral ℤ q := by
    rw [← isIntegral_algebraMap_iff (B := QuadField d), hq]
    exact a.isIntegral_coe
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, algebraMap ℤ ℚ n = q :=
    IsIntegrallyClosed.algebraMap_eq_of_integral h_int
  exact ⟨n, by simp [← hq]⟩

namespace Parameters

variable {P : Parameters} {s : ℕ}

open scoped Classical in
/-- An element `y` of `E` lies in the lattice `𝔞₀`, that is `finiteImage id y ∈ Ô E`, if and only if
`relDifferentGen * y` is integral at the finite places dividing `betaKInE = (1 + √-d) / 2` and `y`
is integral at the other finite places. Here `relDifferentGen` generates the different of `E/K`. -/
lemma finiteImage_mem_iff {y : P.E s} :
    finiteImage id y ∈ Ô (P.E s) ↔
      ∀ w : FinPlace (P.E s), w.valuation (P.E s)
        ((if P.betaKInE s ∈ w.asIdeal then (P.relDifferentGen s : P.E s) else 1) * y) ≤ 1 := by
  refine mem_Ô.trans (forall_congr' fun w ↦ ?_)
  by_cases hw : P.betaKInE s ∈ w.asIdeal <;> simp [finiteImage, WeilData.α, α, hw]

/-- For the automorphism `galOfPlace τ` of `E/K` named by the infinite place `τ`, the valuation of
`τ(y)` at the finite place `w` is the valuation of `y` at `τ • w`, the preimage of `w` under `τ`. -/
lemma valuation_galOfPlace (τ : P.Φ s) (w : FinPlace (P.E s)) (y : P.E s) :
    w.valuation (P.E s) (P.galOfPlace s τ y) = (τ • w).valuation (P.E s) y := by
  let g : P.E s →+* P.E s := P.galOfPlace s τ
  have h_place : w.comap g = τ • w := rfl
  rw [← v_algebraMap_eq_valuation, ← v_algebraMap_eq_valuation,
    ← v_locMap_eq_of_surjective g h_place (P.galOfPlace s τ).surjective, locMap_algebraMap,
    RingHom.coe_coe]

/-- Let `P` be the parameters, `s` a natural number and `E = P.E s = K(ζ)`. The lattice
`𝔞₀ = E ∩ α Ô` of the `y` with `finiteImage id y = α⁻¹ y` integral at every finite place, `α` being
the idele of the Weil data, is stable under the automorphism `galOfPlace τ` of `E/K` named by any
infinite place `τ`. -/
lemma finiteImage_galOfPlace_mem (τ : P.Φ s) {y : P.E s} (hy : finiteImage id y ∈ Ô (P.E s)) :
    finiteImage id (P.galOfPlace s τ y) ∈ Ô (P.E s) := by
  classical
  -- The condition on `τ(y)` at `w` is the condition on `y` at `τ • w`.
  refine finiteImage_mem_iff.2 fun w ↦ ?_
  have h_fixed : galOfPlaceInt τ (P.betaKInE s) = P.betaKInE s :=
    RingOfIntegers.ext ((P.galOfPlace s τ).commutes _)
  have h_different : w.valuation (P.E s) (P.relDifferentGen s : P.E s) =
      (τ • w).valuation (P.E s) (P.relDifferentGen s : P.E s) := by
    rw [← valuation_galOfPlace, ← coe_galOfPlaceInt,
      valuation_map_relDifferentGen _ (MulAction.injective _)]
  have h_bound : (τ • w).valuation (P.E s)
      ((if P.betaKInE s ∈ w.asIdeal then (P.relDifferentGen s : P.E s) else 1) * y) ≤ 1 := by
    simpa only [mem_asIdeal_smul_iff, h_fixed] using finiteImage_mem_iff.1 hy (τ • w)
  split_ifs at h_bound ⊢ <;> simpa [valuation_galOfPlace, h_different] using h_bound

/-- Every embedding `Φ τ` of the CM type maps `betaKInE` to `quadGen d = (1 + i √d) / 2`. -/
lemma phi_betaKInE (τ : P.Φ s) : Φ τ (P.betaKInE s : P.E s) = quadGen P.d :=
  P.phi_algebraMap s τ _

/-- Take `y` in the lattice `𝔞₀ = E ∩ α Ô`, with `α` the idele of the Weil data and `Ô` the integral
finite adeles; that is, `finiteImage id y = α⁻¹ y` lies in `Ô E`. Then the sum of `‖Φ τ y‖ ^ 2` over
the infinite places `τ` of `E`, with `Φ` the CM type, is a natural number: it is an integer of `K`,
real and nonnegative. -/
lemma exists_natCast_eq_sum_norm_sq {y : P.E s} (hy : finiteImage id y ∈ Ô (P.E s)) :
    ∃ ν : ℕ, (ν : ℝ) = ∑ τ : InfinitePlace (P.E s), ‖Φ τ y‖ ^ 2 := by
  have h_real : conj (∑ τ, Φ τ y * conj (Φ τ y)) = ∑ τ, Φ τ y * conj (Φ τ y) := by
    simp [mul_comm]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∑ τ, Φ τ y * conj (Φ τ y) = n :=
    exists_eq_intCast_of_mem_quadInt_of_conj_eq (sum_mul_conj_mem_quadInt hy hy) h_real
  have hn_real : (n : ℝ) = ∑ τ, ‖Φ τ y‖ ^ 2 :=
    (sum_mul_conj_eq_ofReal_iff univ (fun τ ↦ Φ τ y) n).1 (mod_cast hn)
  have hn_nonneg : (0 : ℝ) ≤ n := (sum_nonneg fun τ _ ↦ sq_nonneg _).trans_eq hn_real.symm
  lift n to ℕ using mod_cast hn_nonneg
  exact ⟨n, mod_cast hn_real⟩

/-- The orbit of `y`: the family of the vectors `ζ ^ i * τ(y)`, indexed by the pairs `(i, τ)` with
`0 ≤ i < q₁` and `τ` an infinite place, read as an element of `Gal(E/K)` by `galOfPlace`. -/
noncomputable def orbit (y : P.E s) (x : Fin (P.q₁ s) × P.Φ s) : P.E s :=
  P.ζ s ^ x.1.val * P.galOfPlace s x.2 y

/-- Let `y` lie in the lattice `𝔞₀ = E ∩ α Ô`, that is `finiteImage id y ∈ Ô E`, and let the natural
number `ν` be the sum of the `|τ(y)| ^ 2` over the CM type. Then the vectors `w = ζ ^ i * ρ(y)` with
`i < q₁` and `ρ` in `Gal(E/K)`, each taken once, are a tight frame of length `q₁ ν`: they lie in
`𝔞₀` and satisfy `∑ w, σ(w) conj (τ(w)) = q₁ ν δ(σ, τ)` for `σ`, `τ` in the CM type. -/
lemma isTightFrame_orbit {y : P.E s} (hy : finiteImage id y ∈ Ô (P.E s)) {ν : ℕ}
    (hν : (ν : ℝ) = ∑ τ : InfinitePlace (P.E s), ‖Φ τ y‖ ^ 2) :
    IsTightFrame (orbit y) 1 (P.q₁ s * ν) := by
  refine ⟨fun ⟨i, ρ⟩ ↦ ?_, fun σ τ ↦ ?_⟩
  · change finiteImage id ((P.zetaInt s ^ i.val : 𝓞 (P.E s)) * P.galOfPlace s ρ y) ∈ Ô (P.E s)
    exact finiteImage_mul_mem _ (finiteImage_galOfPlace_mem ρ hy)
  -- The sum over `i` leaves a diagonal matrix, by the orthogonality of the powers of `ζ`.
  obtain ⟨-, h_pow⟩ : IsTightFrame (fun i : Fin (P.q₁ s) ↦ P.ζ s ^ i.val) 1 (P.q₁ s) :=
    isTightFrame_pow isPrimitiveRoot_zeta
  have h_split : ∑ x, Φ σ (orbit y x) * conj (Φ τ (orbit y x)) =
      (if σ = τ then (P.q₁ s : ℂ) else 0) * ∑ ρ, Φ (σ * ρ) y * conj (Φ (τ * ρ) y) := by
    rw [← h_pow σ τ, sum_mul_sum, Fintype.sum_prod_type]
    simp only [orbit, map_mul, ← phi_mul, Pi.one_apply, Nat.cast_one, one_mul, mul_mul_mul_comm]
  have h_diag : ∑ ρ, Φ (τ * ρ) y * conj (Φ (τ * ρ) y) = ν :=
    calc ∑ ρ, Φ (τ * ρ) y * conj (Φ (τ * ρ) y)
        = ∑ ρ, Φ ρ y * conj (Φ ρ y) :=
          Equiv.sum_comp (Equiv.mulLeft τ) fun ρ ↦ Φ ρ y * conj (Φ ρ y)
      _ = ν := mod_cast (sum_mul_conj_eq_ofReal_iff univ (fun ρ ↦ Φ ρ y) ν).2 hν
  simp only [Pi.one_apply, Nat.cast_one, one_mul, h_split]
  split_ifs with h
  · rw [h, h_diag, Nat.cast_mul (P.q₁ s)]
  · rw [zero_mul]

/-- The least integer `j` with `2 ^ j ≥ q₁`. -/
abbrev ceilLogQ₁ (P : Parameters) (s : ℕ) : ℕ := Nat.clog 2 (P.q₁ s)

/-- The quotient of the cyclotomic polynomial of order `q₁` by `X - ζ`, over the integers of `E`. -/
noncomputable def cyclotomicQuotient (P : Parameters) (s : ℕ) : (𝓞 (P.E s))[X] :=
  cyclotomic (P.q₁ s) (𝓞 (P.E s)) /ₘ (X - C (P.zetaInt s))

/-- The vector `e i`: the `i`-th coefficient of `cyclotomicQuotient`, divided by the value
`relDifferentGen` at `ζ` of the derivative of the cyclotomic polynomial and multiplied by
`conj β ^ j`, where `β = betaKInE = (1 + √-d) / 2` and `j = ceilLogQ₁`. Without `conj β ^ j`
these are, for `i < φ(q₁)`, the basis of `E/K` dual to the powers of `ζ` under the trace
(`trace_coeff_cyclotomicQuotient_div_mul_pow`). -/
noncomputable def dualVector (P : Parameters) (s i : ℕ) : P.E s :=
  star (P.betaKInE s : P.E s) ^ P.ceilLogQ₁ s * (P.cyclotomicQuotient s).coeff i /
    P.relDifferentGen s

/-- `X - ζ`, with `ζ = P.zetaInt s` the primitive root of unity of order `q₁` in `𝓞 E`, times
`cyclotomicQuotient` is the cyclotomic polynomial of order `q₁`. -/
lemma X_sub_C_mul_cyclotomicQuotient :
    (X - C (P.zetaInt s)) * P.cyclotomicQuotient s = cyclotomic (P.q₁ s) (𝓞 (P.E s)) :=
  mul_divByMonic_eq_iff_isRoot.2 (isPrimitiveRoot_zetaInt.isRoot_cyclotomic (NeZero.pos _))

lemma natDegree_cyclotomicQuotient :
    (P.cyclotomicQuotient s).natDegree = (P.q₁ s).totient - 1 := by
  simp [cyclotomicQuotient, natDegree_divByMonic _ (monic_X_sub_C _), natDegree_cyclotomic]

lemma monic_cyclotomicQuotient : (P.cyclotomicQuotient s).Monic := by
  refine (monic_X_sub_C (P.zetaInt s)).of_mul_monic_left ?_
  simpa [X_sub_C_mul_cyclotomicQuotient] using cyclotomic.monic (P.q₁ s) (𝓞 (P.E s))

/-- Euler's formula. Let `b i` for `i < φ(q₁)` be the coefficients of `cyclotomicQuotient`, the
quotient over `𝓞 E` of the cyclotomic polynomial of order `q₁` by `X - ζ`, and let
`P'(ζ) = relDifferentGen` be the value at `ζ` of the derivative of the cyclotomic polynomial. The
elements `b i / P'(ζ)` are the basis of `E/K` dual to the powers `ζ ^ k` for the trace form. -/
lemma trace_coeff_cyclotomicQuotient_div_mul_pow (i k : Fin (P.q₁ s).totient) :
    Algebra.trace P.K (P.E s)
        ((P.cyclotomicQuotient s).coeff i / P.relDifferentGen s * P.ζ s ^ k.val) =
      if k = i then 1 else 0 := by
  -- The cyclotomic polynomial of order `q₁` is the minimal polynomial of `ζ` over `K`.
  let pb : PowerBasis P.K (P.E s) := isPrimitiveRoot_zeta.powerBasis P.K
  have h_gen : pb.gen = P.ζ s := isPrimitiveRoot_zeta.powerBasis_gen P.K
  have h_minpoly : minpoly P.K pb.gen = cyclotomic (P.q₁ s) P.K := by
    rw [h_gen, ← isPrimitiveRoot_zeta.minpoly_eq_cyclotomic_of_irreducible
      (P.irreducible_cyclotomic s)]
  have h_dim : (P.q₁ s).totient = pb.dim := by
    rw [← pb.natDegree_minpoly, h_minpoly, natDegree_cyclotomic]
  have h_quotient : minpolyDiv P.K pb.gen =
      (P.cyclotomicQuotient s).map (algebraMap (𝓞 (P.E s)) (P.E s)) := by
    rw [minpolyDiv, h_minpoly, cyclotomicQuotient, map_divByMonic _ (monic_X_sub_C _)]
    simp [h_gen]
  have h_deriv : aeval pb.gen (derivative (minpoly P.K pb.gen)) = P.relDifferentGen s := by
    rw [h_minpoly, aeval_def, eval₂_eq_eval_map, ← derivative_map]
    simp [h_gen, relDifferentGen, ← eval_map_apply, ← derivative_map]
  have h_dual : pb.basis.traceDual (i.cast h_dim) =
      (P.cyclotomicQuotient s).coeff i / P.relDifferentGen s := by
    simp [Module.Basis.traceDual_powerBasis_eq, h_quotient, h_deriv]
  simpa [h_dual, h_gen] using pb.basis.trace_traceDual_mul (i.cast h_dim) (k.cast h_dim)

/-- The vectors `e i = dualVector i` are `conj β ^ j` times the basis of `E/K` dual to the powers of
`ζ` under the trace. For `σ`, `τ` in `P.Φ s`, the infinite places of `E`, the sum of
`σ(e i) * conj τ(ζ ^ (-i))` over `i < φ(q₁)` is `conj β ^ j` for `σ = τ` and `0` otherwise. -/
lemma sum_dualVector_mul_conj (σ τ : P.Φ s) :
    ∑ i : Fin (P.q₁ s).totient, Φ σ (P.dualVector s i) * conj (Φ τ ((P.ζ s)⁻¹ ^ i.val)) =
      if σ = τ then conj (quadGen P.d) ^ P.ceilLogQ₁ s else 0 := by
  -- By Euler's formula the square matrices of the conjugates of the two dual bases have
  -- product `1` in one order, hence also in the other.
  let A : Matrix (Fin (P.q₁ s).totient) (P.Φ s) ℂ :=
    .of fun i ρ ↦ Φ ρ ((P.cyclotomicQuotient s).coeff i / P.relDifferentGen s : P.E s)
  let B : Matrix (P.Φ s) (Fin (P.q₁ s).totient) ℂ := .of fun ρ k ↦ Φ ρ (P.ζ s ^ k.val)
  have h_dual : A * B = 1 := by
    ext i k
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, ← map_mul, ← coe_trace_eq_sum,
      trace_coeff_cyclotomicQuotient_div_mul_pow, Matrix.one_apply, eq_comm (a := i)]
    split_ifs <;> simp
  have h_card : Fintype.card (Fin (P.q₁ s).totient) = Fintype.card (P.Φ s) := by
    rw [Fintype.card_fin, ← IsCyclotomicExtension.finrank (P.E s) (P.irreducible_cyclotomic s),
      ← IsGalois.card_aut_eq_finrank, ← Nat.card_congr (P.galOfPlace s).toEquiv,
      Nat.card_eq_fintype_card]
  have h_swap : B * A = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ ℂ h_card).1 h_dual
  calc ∑ i : Fin (P.q₁ s).totient, Φ σ (P.dualVector s i) * conj (Φ τ ((P.ζ s)⁻¹ ^ i.val))
      = conj (quadGen P.d) ^ P.ceilLogQ₁ s * (B * A) τ σ := by
        simp only [A, B, Matrix.mul_apply, mul_sum, Matrix.of_apply, dualVector, ← star_zeta,
          map_mul,
          map_div₀, map_pow, map_star_complex, phi_betaKInE, starRingEnd_apply, star_star]
        exact sum_congr rfl fun i _ ↦ by ring
    _ = _ := by simp [h_swap, Matrix.one_apply, eq_comm]

/-- The conjugate transpose of `sum_dualVector_mul_conj`. For the vectors `e i = dualVector i`, the
sum of `σ(ζ ^ (-i)) * conj τ(e i)` over `i < φ(q₁)` is `β ^ j` for `σ = τ` and `0` otherwise. -/
lemma sum_mul_conj_dualVector (σ τ : P.Φ s) :
    ∑ i : Fin (P.q₁ s).totient, Φ σ ((P.ζ s)⁻¹ ^ i.val) * conj (Φ τ (P.dualVector s i)) =
      if σ = τ then quadGen P.d ^ P.ceilLogQ₁ s else 0 := by
  simpa [mul_comm, apply_ite conj, eq_comm (a := τ)] using
    congrArg conj (sum_dualVector_mul_conj τ σ)

/-- `q₁` divides `((d + 1) / 4) ^ j = (β conj β) ^ j`, where `β = (1 + √-d) / 2` and
`j = ceilLogQ₁` is the least integer with `2 ^ j ≥ q₁`. -/
lemma q₁_dvd_pow_ceilLogQ₁ : P.q₁ s ∣ ((P.d + 1) / 4) ^ P.ceilLogQ₁ s := by
  -- Every prime of `q₁` divides `(d + 1) / 4` and has exponent at most `j` in `q₁`.
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p k hp h_dvd ↦ ?_
  obtain rfl | hk_pos := k.eq_zero_or_pos
  · exact one_dvd _
  have hk_le : k ≤ P.ceilLogQ₁ s := (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    calc 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      _ ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) h_dvd
      _ ≤ 2 ^ P.ceilLogQ₁ s := Nat.le_pow_clog one_lt_two _
  exact pow_dvd_pow_of_dvd_of_le
    (P.dvd_d_add_one_div_four_of_dvd_q₁ hp ((dvd_pow_self p hk_pos.ne').trans h_dvd)) hk_le

/-- Let `β = betaKInE = (1 + √-d) / 2`, let `P'(ζ) = relDifferentGen` be the value at `ζ` of the
derivative of the cyclotomic polynomial of order `q₁`, and let `j = ceilLogQ₁` be the least integer
with `2 ^ j ≥ q₁`. The vector `e i = dualVector i` is `conj β ^ j a / P'(ζ)`, where `a` is the
`i`-th coefficient of the quotient of that polynomial by `X - ζ`. It lies in the lattice
`𝔞₀ = E ∩ α Ô`. -/
lemma finiteImage_dualVector_mem (i : ℕ) : finiteImage id (P.dualVector s i) ∈ Ô (P.E s) := by
  refine finiteImage_mem_iff.2 fun w ↦ ?_
  set j : ℕ := P.ceilLogQ₁ s
  set a : 𝓞 (P.E s) := (P.cyclotomicQuotient s).coeff i
  split_ifs with hw
  · -- At the places dividing `β = betaKInE` the factor `relDifferentGen` clears the denominator.
    have h_clear :
        P.relDifferentGen s * P.dualVector s i = (star (P.betaKInE s) ^ j * a : 𝓞 (P.E s)) := by
      rw [dualVector, mul_div_cancel₀ _ (P.relDifferentGen_ne_zero s), ← coe_star_ringOfIntegers]
      norm_cast
    rw [h_clear]
    exact w.valuation_le_one _
  · -- Elsewhere `β` is a unit, and `relDifferentGen` divides `q₁`, which divides `(β conj β) ^ j`.
    obtain ⟨b, hb⟩ : P.relDifferentGen s ∣ P.betaKInE s ^ j * star (P.betaKInE s) ^ j := by
      rw [← mul_pow, star_betaKInE, betaKInE_mul_one_sub, ← Nat.cast_pow]
      exact relDifferentGen_dvd_q₁.trans (Nat.cast_dvd_cast q₁_dvd_pow_ceilLogQ₁)
    have h_clear : (P.betaKInE s : P.E s) ^ j * P.dualVector s i = (b * a : 𝓞 (P.E s)) := by
      rw [dualVector, ← mul_div_assoc, div_eq_iff (P.relDifferentGen_ne_zero s)]
      exact_mod_cast (by linear_combination a * hb :
        P.betaKInE s ^ j * (star (P.betaKInE s) ^ j * a) = b * a * P.relDifferentGen s)
    have h_unit : w.valuation (P.E s) (P.betaKInE s : P.E s) = 1 :=
      w.valuation_eq_one_iff_notMem.2 hw
    simpa [h_unit] using (congrArg (w.valuation (P.E s)) h_clear).trans_le
      (w.valuation_le_one (b * a))

/-- Let `P` be the parameters, with prime `d = P.d`, and `s` a natural number. Let
`β = (1 + √-d) / 2` (`quadGen P.d`) and `j ≠ 0`. An integer `t` that is equal to
`β ^ j + conj β ^ j` is prime to `q₁ = P.q₁ s`, the order of the root of unity `ζ` with `E = K(ζ)`
and `K = ℚ(√-d)`. -/
lemma isCoprime_of_pow_add_conj_pow_eq {t : ℤ} {j : ℕ} (hj : j ≠ 0)
    (ht : quadGen P.d ^ j + conj (quadGen P.d) ^ j = t) : IsCoprime t (P.q₁ s) := by
  refine Int.isCoprime_iff_gcd_eq_one.2 (Nat.coprime_of_dvd fun p hp hpt hpq₁ ↦ ?_)
  -- The same equation in `𝓞 K`, where `β` is `betaK` and `conj β = 1 - β`.
  have ht_int : QuadField.betaK P.d ^ j + (1 - QuadField.betaK P.d) ^ j = t := by
    rw [← QuadField.star_betaK]
    refine RingOfIntegers.ext (Subtype.ext ?_)
    push_cast
    rwa [QuadField.coe_star_eq_conj]
  -- As `p` divides `q₁`, it divides `β conj β`. So modulo a prime of `K` above `p`, one of `β`,
  -- `1 - β` is `0` and the other is `1`.
  obtain ⟨𝔭, h𝔭, hp𝔭⟩ : ∃ 𝔭 : Ideal (𝓞 P.K), 𝔭.IsMaximal ∧ algebraMap ℤ (𝓞 P.K) p ∈ 𝔭 := by
    refine exists_max_ideal_of_mem_nonunits ?_
    rw [mem_nonunits_iff, isUnit_map_iff, Int.isUnit_iff_natAbs_eq]
    exact hp.ne_one
  have h_prod : QuadField.betaK P.d * (1 - QuadField.betaK P.d) ∈ 𝔭 := by
    rw [QuadField.betaK_mul_one_sub]
    exact 𝔭.mem_of_dvd (Nat.cast_dvd_cast (P.dvd_d_add_one_div_four_of_dvd_q₁ hp hpq₁)) hp𝔭
  have h_one : Ideal.Quotient.mk 𝔭 t = 1 := by
    rw [← ht_int]
    rcases h𝔭.isPrime.mem_or_mem h_prod with h_mem | h_mem
    · simp [Ideal.Quotient.eq_zero_iff_mem.2 h_mem, hj]
    · simp [← Ideal.Quotient.eq.2 h_mem, hj]
  have h_dvd : (p : 𝓞 P.K) ∣ t := mod_cast Int.cast_dvd_cast _ _ (Int.natCast_dvd.2 hpt)
  simp [Ideal.Quotient.eq_zero_iff_mem.2 (𝔭.mem_of_dvd h_dvd hp𝔭)] at h_one

lemma exists_pow_add_conj_pow_eq_intCast (j : ℕ) :
    ∃ t : ℤ, quadGen P.d ^ j + conj (quadGen P.d) ^ j = t :=
  exists_eq_intCast_of_mem_quadInt_of_conj_eq (add_mem (pow_mem CMLattice.quadGen_mem_quadInt j)
    (pow_mem (conj_mem_quadInt CMLattice.quadGen_mem_quadInt) j)) (by simp [add_comm])

lemma one_lt_q₁ : 1 < P.q₁ s :=
  (Nat.one_lt_two_pow s.succ_ne_zero).trans_le (Nat.le_of_dvd (NeZero.pos _) two_pow_dvd_q₁)

/-- The complex number `q₁ (1 + ∑ (e i)† (e i)) + β ^ j + conj β ^ j`. Here `e i` is `dualVector`,
for `i` below `φ(q₁)`, `y† y = ∑ |τ(y)| ^ 2` is a sum over the CM type, `β = (1 + √-d) / 2` is
`quadGen` and `j` is `ceilLogQ₁`. It is a natural number, the length of the tight frame of
`exists_isTightFrame_coprime`. -/
noncomputable def dualResolutionFactor (P : Parameters) (s : ℕ) : ℂ :=
  P.q₁ s * (1 + ∑ i : Fin (P.q₁ s).totient, ∑ τ : P.Φ s, ‖Φ τ (P.dualVector s i)‖ ^ 2 : ℝ) +
    (quadGen P.d ^ P.ceilLogQ₁ s + conj (quadGen P.d) ^ P.ceilLogQ₁ s)

/-- Let the natural number `ν i` be the sum of `|τ(e i)| ^ 2` over the CM type, where `e i` is
`dualVector` and `i < φ(q₁)`. The powers of `ζ⁻¹` together with the orbits `ζ ^ k * τ(e i)` of the
`e i` are a tight frame in the lattice `𝔞₀` of length `q₁ (1 + ∑ ν i)`. -/
lemma isTightFrame_sumElim_inv_pow_orbit {ν : Fin (P.q₁ s).totient → ℕ}
    (hν : ∀ i : Fin (P.q₁ s).totient, (ν i : ℝ) = ∑ τ : P.Φ s, ‖Φ τ (P.dualVector s i)‖ ^ 2) :
    IsTightFrame
      (Sum.elim (fun i : Fin (P.q₁ s) ↦ (P.ζ s)⁻¹ ^ i.val)
        fun x : Fin (P.q₁ s).totient × Fin (P.q₁ s) × P.Φ s ↦ orbit (P.dualVector s x.1) x.2)
      1 (P.q₁ s * (1 + ∑ i : Fin (P.q₁ s).totient, ν i)) := by
  have h_orbit (i : Fin (P.q₁ s).totient) :
      IsTightFrame (orbit (P.dualVector s i)) 1 (P.q₁ s * ν i) :=
    isTightFrame_orbit (finiteImage_dualVector_mem i.val) (hν i)
  simpa only [Sum.elim_one_one, ← mul_sum, mul_one_add] using
    (isTightFrame_pow isPrimitiveRoot_zeta.inv).sumElim (.join_family h_orbit)

/-- Put `f = φ(q₁)` and `β = quadGen d = (1 + √-d) / 2`, and let `j = ceilLogQ₁` be the least
integer with `2 ^ j ≥ q₁`. The vectors `e i = dualVector i`, `i < f`, are `conj β ^ j` times the
basis of `E/K` dual to the powers of `ζ` under the trace. Let the natural number `ν i` be the sum of
`|τ(e i)| ^ 2` over the CM type and let the integer `t` be `β ^ j + conj β ^ j`. There is a tight
frame `v` of length `h = q₁ (1 + ∑ ν i) + t` that contains the vector `ζ e (f - 1)`: the `v i` lie
in the lattice `𝔞₀ = E ∩ α Ô`, with `α` the idele of the Weil data and `Ô` the integral finite
adeles, and `∑ i, σ(v i) conj (τ(v i)) = h δ(σ, τ)` for `σ`, `τ` in the CM type. -/
lemma exists_isTightFrame_factor_eq_add {ν : Fin (P.q₁ s).totient → ℕ}
    (hν : ∀ i : Fin (P.q₁ s).totient, (ν i : ℝ) = ∑ τ : P.Φ s, ‖Φ τ (P.dualVector s i)‖ ^ 2)
    {t : ℤ} (ht : quadGen P.d ^ P.ceilLogQ₁ s + conj (quadGen P.d) ^ P.ceilLogQ₁ s = t) :
    ∃ (h : ℕ) (I : Type) (_ : Fintype I) (v : I → P.E s),
      IsTightFrame v 1 h ∧
      (h : ℤ) = P.q₁ s * (1 + ∑ i : Fin (P.q₁ s).totient, ν i : ℕ) + t ∧
      ∃ i : I, v i = P.ζ s * P.dualVector s ((P.q₁ s).totient - 1) := by
  -- In the frame of `isTightFrame_sumElim_inv_pow_orbit` replace each pair `ζ ^ (-i)`, `e i` by its
  -- sum; the cross terms add `t` to the length.
  let I : Type := Fin (P.q₁ s) ⊕ Fin (P.q₁ s).totient × Fin (P.q₁ s) × P.Φ s
  let v : I → P.E s := Sum.elim (fun i : Fin (P.q₁ s) ↦ (P.ζ s)⁻¹ ^ i.val)
    fun (i, x) ↦ orbit (P.dualVector s i) x
  have hv : IsTightFrame v 1 (P.q₁ s * (1 + ∑ i, ν i)) := isTightFrame_sumElim_inv_pow_orbit hν
  let pair : Fin (P.q₁ s).totient ⊕ Fin (P.q₁ s).totient ↪ I :=
    (Fin.castLEEmb (P.q₁ s).totient_le).sumMap (Function.Embedding.sectL _ (0, 1))
  have h_left (i : Fin (P.q₁ s).totient) : v (pair (.inl i)) = (P.ζ s)⁻¹ ^ i.val := rfl
  have h_right (i : Fin (P.q₁ s).totient) : v (pair (.inr i)) = P.dualVector s i := by
    simp [v, pair, orbit, I]
  obtain ⟨h, h_length, h_frame⟩ : ∃ h : ℕ, (h : ℤ) = (P.q₁ s * (1 + ∑ i, ν i) : ℕ) + t ∧
      IsTightFrame (Sum.elim (fun i : ↥(univ.map pair)ᶜ ↦ v i)
        fun j : Fin (P.q₁ s).totient ↦ v (pair (.inl j)) + v (pair (.inr j))) 1 h :=
    hv.replace_pairs pair fun σ τ ↦ by
      simp only [h_left, h_right, sum_dualVector_mul_conj, sum_mul_conj_dualVector, ← ht]
      split_ifs <;> simp
  -- The member `ζ e (f - 1)` of the orbit of `e (f - 1)` belongs to no pair.
  have hf : (P.q₁ s).totient - 1 < (P.q₁ s).totient :=
    Nat.sub_one_lt (Nat.totient_pos.2 (NeZero.pos _)).ne'
  let i₀ : I := .inr (⟨(P.q₁ s).totient - 1, hf⟩, ⟨1, one_lt_q₁⟩, 1)
  have hi₀_mem : i₀ ∈ (univ.map pair)ᶜ := by simp [pair, i₀, I, Fin.ext_iff]
  have hi₀ : v i₀ = P.ζ s * P.dualVector s ((P.q₁ s).totient - 1) := by simp [v, i₀, orbit]
  exact ⟨h, ↥(univ.map pair)ᶜ ⊕ Fin (P.q₁ s).totient, inferInstance, _, h_frame,
    by rw [h_length, Nat.cast_mul (P.q₁ s)], .inl ⟨i₀, hi₀_mem⟩, hi₀⟩

/-- Let `E = P.E s = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity of order
`q₁ = P.q₁ s`. Put `β = (1 + √-d) / 2` and let `j` be the least integer with `2 ^ j ≥ q₁`. The
vectors `e i = dualVector i`, `i < φ(q₁)`, are `conj β ^ j` times the basis of `E/K` dual to the
powers of `ζ` under the trace. A tight frame of length `h` is a finite family `v` in the lattice
`𝔞₀ = E ∩ α Ô`, with `α` the idele of the Weil data, such that
`∑ i, σ(v i) conj (τ(v i)) = h δ(σ, τ)` on the CM type. There is such a frame whose length `h` is
`dualResolutionFactor = q₁ (1 + ∑ i, ∑ τ, |τ(e i)| ^ 2) + β ^ j + conj β ^ j`, is prime to `q₁`, and
which contains the vector `ζ e (φ(q₁) - 1)`. -/
lemma exists_isTightFrame_coprime (P : Parameters) (s : ℕ) :
    ∃ (h : ℕ) (I : Type) (_ : Fintype I) (v : I → P.E s),
      IsTightFrame v 1 h ∧
      (h : ℂ) = P.dualResolutionFactor s ∧
      h.Coprime (P.q₁ s) ∧
      ∃ i : I, v i = P.ζ s * P.dualVector s ((P.q₁ s).totient - 1) := by
  choose ν hν using show ∀ i : Fin (P.q₁ s).totient,
      ∃ ν : ℕ, (ν : ℝ) = ∑ τ : P.Φ s, ‖Φ τ (P.dualVector s i)‖ ^ 2 from
    fun i ↦ exists_natCast_eq_sum_norm_sq (finiteImage_dualVector_mem i.val)
  obtain ⟨t, ht⟩ : ∃ t : ℤ,
      quadGen P.d ^ P.ceilLogQ₁ s + conj (quadGen P.d) ^ P.ceilLogQ₁ s = t :=
    exists_pow_add_conj_pow_eq_intCast _
  obtain ⟨h, I, _, v, hv, h_length, h_mem⟩ := exists_isTightFrame_factor_eq_add hν ht
  refine ⟨h, I, inferInstance, v, hv, ?_, ?_, h_mem⟩
  · rw [dualResolutionFactor, ht, ← sum_congr rfl fun i _ ↦ hν i]
    exact_mod_cast h_length
  · -- Modulo `q₁` the length `h` is `t`.
    rw [← Nat.isCoprime_iff_coprime, h_length, IsCoprime.mul_add_left_left_iff]
    exact isCoprime_of_pow_add_conj_pow_eq (Nat.clog_pos one_lt_two one_lt_q₁).ne' ht

/-- Let `φ` be a `p`-adic embedding of `E` whose prime `placeOfEmb φ` contains `β = (1 + √-d) / 2`
(`betaKInE`). Then `φ(ζ e (f - 1))` has the absolute value of `1 / φ(P'(ζ))`. Here `f` is the
totient of `q₁`, and `P'(ζ) = relDifferentGen` is the value at `ζ` of the derivative of the `q₁`-th
cyclotomic polynomial. Finally, `e = dualVector` is the trace-dual basis to the powers of `ζ`, times
`conj β ^ ceilLogQ₁`. -/
lemma norm_map_zeta_mul_dualVector {p : ℕ} [Fact p.Prime] {φ : P.E s →+* ℂ_[p]}
    (hβ : P.betaKInE s ∈ (placeOfEmb φ).asIdeal) :
    ‖φ (P.ζ s * P.dualVector s ((P.q₁ s).totient - 1))‖ = 1 / ‖φ (P.relDifferentGen s)‖ := by
  -- The vector is `ζ conj β ^ j / P'(ζ)`, and `conj β = 1 - β` is a unit.
  have h_notMem : star (P.betaKInE s) ∉ (placeOfEmb φ).asIdeal := fun h_mem ↦
    (placeOfEmb φ).isPrime.one_notMem (by simpa [star_betaKInE] using add_mem h_mem hβ)
  have h_conj : ‖φ (star (P.betaKInE s : P.E s))‖ = 1 :=
    (norm_ringOfIntegers_le φ _).eq_of_not_lt (mt (mem_placeOfEmb φ _).2 h_notMem)
  have h_zeta : ‖φ (P.ζ s)‖ = 1 :=
    ((isPrimitiveRoot_zeta.map_of_injective φ.injective).isOfFinOrder (NeZero.ne _)).norm_eq_one
  rw [dualVector, ← natDegree_cyclotomicQuotient, monic_cyclotomicQuotient.coeff_natDegree]
  simp [h_conj, h_zeta]

/-- `periodFactor * conj (Φ τ y)` has absolute value 1 at the embedding `ιₚ : ℂ →+* ℂ_[p]` (the
instance `PadicPlace p`) for all `τ` in the CM type. These numbers are the coefficients of the
linear form `z ↦ periodFactor * ∑ τ, conj (Φ τ y) * Φ τ z`. -/
def HasUnitLinearForm (P : Parameters) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.E s) :
    Prop :=
  ∀ τ : InfinitePlace (P.E s), ‖(ιₚ (P.periodFactor s * conj (Φ τ y)) : ℂ_[p])‖ = 1

/-- Put `f = φ(q₁)` and `β = (1 + √-d) / 2`, and let `j` be the least integer with `2 ^ j ≥ q₁`. The
vector `e = dualVector (f - 1)` is `conj β ^ j / P'(ζ)`. For every prime `p` and embedding
`ιₚ : ℂ →+* ℂ_[p]`, one of the vectors `y = 1` and `y = ζ e` has the property that
`periodFactor * conj (τ(y))` has absolute value 1 at `ιₚ` for all `τ` in the CM type. -/
lemma exists_hasUnitLinearForm (P : Parameters) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    ∃ y : P.E s, (y = 1 ∨ y = P.ζ s * P.dualVector s ((P.q₁ s).totient - 1)) ∧
      P.HasUnitLinearForm s p y := by
  have h_emb (τ : P.Φ s) (y : P.E s) : weightEmbedding ιₚ τ y = ιₚ (conj (Φ τ y)) :=
    congrArg ιₚ (map_star_complex _ y)
  have h_place (τ : P.Φ s) : P.betaKInE s ∈ (placeOfEmb (weightEmbedding ιₚ τ)).asIdeal ↔
      ‖ιₚ (conj (quadGen P.d))‖ < 1 := by
    rw [mem_placeOfEmb, h_emb, phi_betaKInE]
  rcases le_or_gt 1 ‖ιₚ (conj (quadGen P.d))‖ with hβ | hβ
  · -- Here `conj β` is a unit, so `periodFactor` is a unit, and `y = 1`.
    refine ⟨1, .inl rfl, fun τ ↦ ?_⟩
    have h_factor : ‖ιₚ (P.periodFactor s)‖ = 1 := by
      rw [norm_iota_periodFactor τ, adeleExtension_alpha, ite_eq_right (mt (h_place τ).1 hβ.not_gt),
        norm_one, inv_one]
    rw [map_one, map_one, mul_one, h_factor]
  · -- Otherwise the prime of each `weightEmbedding ιₚ τ` contains `β`, and `y = ζ e (f - 1)`.
    refine ⟨P.ζ s * P.dualVector s ((P.q₁ s).totient - 1), .inr rfl, fun τ ↦ ?_⟩
    let φ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ τ
    have hβ_mem : P.betaKInE s ∈ (placeOfEmb φ).asIdeal := (h_place τ).2 hβ
    have h_factor : ‖ιₚ (P.periodFactor s)‖ = ‖φ (P.relDifferentGen s)‖ := by
      rw [norm_iota_periodFactor τ, adeleExtension_alpha, ite_eq_left hβ_mem, norm_inv, inv_inv]
    rw [map_mul, norm_mul, ← h_emb, h_factor, norm_map_zeta_mul_dualVector hβ_mem,
      mul_one_div_cancel (by simp)]

/-- Let `v` be a tight frame with multiplicities 1 of a length `h` prime to `q₁`. For every
`m ≥ q₁ h + R (q₁ + h)`, the powers `ζ ^ i`, `i < q₁`, and the members of `v` form a tight frame of
length `m` with suitable multiplicities, all at least `R`. -/
lemma exists_isTightFrame_of_coprime {h : ℕ} {I : Type} [Fintype I] {v : I → P.E s}
    (hv : IsTightFrame v 1 h) (h_coprime : h.Coprime (P.q₁ s)) {m R : ℕ}
    (h_large : P.q₁ s * h + R * (P.q₁ s + h) ≤ m) :
    ∃ c : Fin (P.q₁ s) ⊕ I → ℕ,
      IsTightFrame (Sum.elim (fun i : Fin (P.q₁ s) ↦ P.ζ s ^ i.val) v) c m ∧
      ∀ j : Fin (P.q₁ s) ⊕ I, R ≤ c j := by
  -- Every integer from `q₁ h` on is a sum of multiples of the coprime numbers `q₁` and `h`.
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, a * P.q₁ s + b * h = m - R * (P.q₁ s + h) :=
    Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le (P.q₁ s) h _
      (by simp [h_coprime.symm.gcd_eq_one])
      ((Nat.mul_le_mul (Nat.pred_le _) (Nat.pred_le _)).trans (Nat.le_sub_of_add_le h_large))
  have h_sum : (a + R) * P.q₁ s + (b + R) * h = m := by lia
  -- Take the powers of `ζ` `a + R` times and the frame `v` `b + R` times.
  have h_pow : IsTightFrame (fun i : Fin (P.q₁ s) ↦ P.ζ s ^ i.val) (fun _ ↦ a + R)
      ((a + R) * P.q₁ s) := by
    simpa using (isTightFrame_pow isPrimitiveRoot_zeta).mul_left (a + R)
  have hv_mul : IsTightFrame v (fun _ ↦ b + R) ((b + R) * h) := by simpa using hv.mul_left (b + R)
  exact ⟨_, by simpa only [h_sum] using h_pow.sumElim hv_mul, by simp⟩

/-- The coefficients of the cyclotomic polynomial of order `q₁ = q₀ * towerDeg s`, where `q₀` is
the fixed modulus of the parameters `P` and `towerDeg s = 3 ^ (log₃ s + 5) * 2 ^ s`, have absolute
value at most `2 ^ q₀`. -/
lemma norm_coeff_cyclotomic_le (j : ℕ) : ‖(cyclotomic (P.q₁ s) ℂ).coeff j‖ ≤ 2 ^ P.q₀ := by
  -- The cyclotomic polynomial of order `q₁` is that of order `q₀` evaluated at `X ^ (q₁ / q₀)`, so
  -- its nonzero coefficients are those of the latter, whose roots have norm 1.
  rw [← expand_towerDeg_cyclotomic, coeff_expand (NeZero.pos _)]
  split_ifs
  · have h_roots : ∀ z ∈ ((cyclotomic P.q₀ ℂ).map (.id ℂ)).roots, ‖z‖ ≤ 1 := fun z hz ↦ by
      rw [map_id, mem_roots (cyclotomic_ne_zero _ _), isRoot_cyclotomic_iff] at hz
      exact (hz.norm'_eq_one (NeZero.ne _)).le
    calc ‖(cyclotomic P.q₀ ℂ).coeff (j / towerDeg s)‖
        ≤ P.q₀.totient.choose (j / towerDeg s) := by
          simpa only [map_id, one_pow, one_mul, natDegree_cyclotomic] using
            coeff_le_of_roots_le (j / towerDeg s) (cyclotomic.monic P.q₀ ℂ)
              (IsAlgClosed.splits _) h_roots
      _ ≤ 2 ^ P.q₀.totient := mod_cast Nat.choose_le_two_pow _ _
      _ ≤ 2 ^ P.q₀ := pow_le_pow_right₀ one_le_two P.q₀.totient_le
  · simp

/-- The coefficients of `cyclotomicQuotient`, the quotient of the cyclotomic polynomial of order
`q₁` by `X - ζ`, have absolute value at most `q₁ 2 ^ q₀` under the embedding `Φ τ : E → ℂ` chosen at
any infinite place `τ`. -/
lemma norm_phi_coeff_cyclotomicQuotient_le (τ : P.Φ s) (i : ℕ) :
    ‖Φ τ ((P.cyclotomicQuotient s).coeff i : P.E s)‖ ≤ P.q₁ s * 2 ^ P.q₀ := by
  -- A coefficient of the quotient is a sum of at most `q₁` coefficients of the cyclotomic
  -- polynomial times roots of unity.
  let φ : 𝓞 (P.E s) →+* ℂ := (Φ τ).comp (algebraMap (𝓞 (P.E s)) (P.E s))
  have h_zeta : ‖φ (P.zetaInt s)‖ = 1 :=
    (isPrimitiveRoot_zeta.map_of_injective (Φ τ).injective).norm'_eq_one (NeZero.ne _)
  calc ‖φ ((P.cyclotomicQuotient s).coeff i)‖
      = ‖∑ j ∈ Icc (i + 1) (P.q₁ s).totient,
          φ (P.zetaInt s) ^ (j - (i + 1)) * (cyclotomic (P.q₁ s) ℂ).coeff j‖ := by
        simp only [cyclotomicQuotient, coeff_divByMonic_X_sub_C, natDegree_cyclotomic, map_sum,
          map_mul, map_pow, ← coeff_map, map_cyclotomic]
    _ ≤ ∑ j ∈ Icc (i + 1) (P.q₁ s).totient, (2 : ℝ) ^ P.q₀ :=
        norm_sum_le_of_le _ fun j _ ↦ by simpa [h_zeta] using norm_coeff_cyclotomic_le j
    _ ≤ P.q₁ s * 2 ^ P.q₀ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
        gcongr
        exact (Nat.sub_le_of_le_add (by lia)).trans (P.q₁ s).totient_le

/-- The number `β = quadGen d = (1 + √-d) / 2` has absolute value at most `d`. -/
lemma norm_quadGen_le : ‖quadGen P.d‖ ≤ P.d := by
  have h_one : (1 : ℝ) ≤ P.d := by exact_mod_cast Nat.one_le_of_lt P.sixty_four_lt_d
  have h_sqrt : √(P.d : ℝ) ≤ P.d := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  calc ‖quadGen P.d‖ ≤ |(quadGen P.d).re| + |(quadGen P.d).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ P.d := by
      suffices 2⁻¹ + √(P.d : ℝ) / 2 ≤ P.d by
        simpa [quadGen, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
      linarith

/-- The vector `e i = dualVector i` is `conj β ^ j b i / P'(ζ)`, with `β = (1 + √-d) / 2`, `b i` the
`i`-th coefficient of `cyclotomicQuotient` and `P'(ζ) = relDifferentGen` the generator of the
different of `E/K`. If `P'(ζ)` has absolute value at least 1 under the embedding `Φ τ`, then
`|τ(e i)| ≤ d ^ j q₁ 2 ^ q₀`. -/
lemma norm_phi_dualVector_le {τ : P.Φ s} (h_different : 1 ≤ ‖Φ τ (P.relDifferentGen s : P.E s)‖)
    (i : ℕ) : ‖Φ τ (P.dualVector s i)‖ ≤ P.d ^ P.ceilLogQ₁ s * (P.q₁ s * 2 ^ P.q₀) := by
  calc ‖Φ τ (P.dualVector s i)‖
      = ‖quadGen P.d‖ ^ P.ceilLogQ₁ s * ‖Φ τ ((P.cyclotomicQuotient s).coeff i : P.E s)‖ /
          ‖Φ τ (P.relDifferentGen s : P.E s)‖ := by
        simp only [dualVector, map_div₀, map_mul, map_pow, map_star_complex, phi_betaKInE, norm_div,
          norm_mul, norm_pow, norm_star]
    _ ≤ ‖quadGen P.d‖ ^ P.ceilLogQ₁ s * ‖Φ τ ((P.cyclotomicQuotient s).coeff i : P.E s)‖ :=
        div_le_self (by positivity) h_different
    _ ≤ P.d ^ P.ceilLogQ₁ s * (P.q₁ s * 2 ^ P.q₀) := by
        grw [norm_quadGen_le, norm_phi_coeff_cyclotomicQuotient_le]

/-- The least integer `j` with `2 ^ j ≥ q₁` is at most `q₀ + 3 s + 10`. Here `q₀` is the fixed
modulus of the parameters and `q₁ = q₀ * 3 ^ (log₃ s + 5) * 2 ^ s`. -/
lemma ceilLogQ₁_le : P.ceilLogQ₁ s ≤ P.q₀ + 3 * s + 10 := by
  refine (Nat.clog_le_iff_le_pow one_lt_two).2 ?_
  calc P.q₁ s = P.q₀ * (3 ^ (Nat.log 3 s + 5) * 2 ^ s) := rfl
    _ ≤ 2 ^ P.q₀ * (4 ^ (s + 5) * 2 ^ s) := by
        have h_log : 3 ^ (Nat.log 3 s + 5) ≤ 4 ^ (s + 5) :=
          (Nat.pow_le_pow_left (by lia) _).trans
            (Nat.pow_le_pow_right (by lia) (Nat.add_le_add_right (Nat.log_le_self 3 s) 5))
        exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul_right _ h_log)
    _ = 2 ^ (P.q₀ + 3 * s + 10) := by
        rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
        ring

end Parameters

namespace Data

open Parameters Real

variable {P : Parameters} (D : Data P)

/-! ### Linear arithmetic on the exponents

The default value of the exponent comparison `h_exp` of `New.Data.le_of_hasLogBound` and
`New.Data.nat_le_of_hasLogBound` is proved by a tactic of `New.Reduction.Data.Magnitudes` that is
local to that module, so it cannot be used here. The lemmas below are the facts that tactic needs,
and `lb_lin_sv` is that tactic. -/

private lemma sv_constantBound_pos : 0 < P.constantBound := by
  linarith [(le_constantBound (P := P)).1]

private lemma sv_scale_1 : (1000000000000 : ℝ) * P.constantBound ≤ Real.log D.logB := by
  have h := D.constantBound_le
  rwa [show (1e12 : ℝ) = 1000000000000 by norm_num] at h

private lemma sv_scale_3 : (1000000 : ℝ) * D.logX ≤ D.logX₁ := by
  have h := D.logX_le_logX₁
  rwa [show (1e6 : ℝ) = 1000000 by norm_num] at h

private lemma sv_scale_4 : (1000000 : ℝ) * D.logX₁ ≤ D.logB := by
  have h := D.logX₁_le_logB
  rwa [show (1e6 : ℝ) = 1000000 by norm_num] at h

private lemma sv_log_logB_pos : 0 < Real.log D.logB := by
  have h := D.sv_scale_1
  linarith [sv_constantBound_pos (P := P)]

private lemma sv_logX_pos : 0 < D.logX := by
  have h := D.mul_log_logB_le_logX
  linarith [D.sv_log_logB_pos]

private lemma sv_logX₁_pos : 0 < D.logX₁ := by
  have h := D.sv_scale_3
  linarith [D.sv_logX_pos]

private lemma sv_logB_pos : 0 < D.logB := by
  have h := D.sv_scale_4
  linarith [D.sv_logX₁_pos]

private lemma sv_log_logB_ge : (64000000000000 : ℝ) ≤ Real.log D.logB := by
  have hc : (64 : ℝ) ≤ P.constantBound := (le_constantBound (P := P)).1
  have h1 : (64000000000000 : ℝ) ≤ 1000000000000 * P.constantBound := by
    have := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 1000000000000 by norm_num)
    linarith
  exact h1.trans D.sv_scale_1

private lemma sv_log_logX₁_pos : 0 < Real.log D.logX₁ := by
  have h1 : (1 : ℝ) < D.logX₁ := by
    have h := D.sv_scale_3
    have h2 := D.mul_log_logB_le_logX
    linarith [D.sv_log_logB_ge]
  exact Real.log_pos h1

private lemma sv_constantBound_le_log_logB : P.constantBound ≤ Real.log D.logB := by
  have hc : (0 : ℝ) ≤ P.constantBound := (sv_constantBound_pos (P := P)).le
  have h1 : P.constantBound ≤ 1000000000000 * P.constantBound := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1000000000000 by norm_num) hc
    simpa using this
  exact h1.trans D.sv_scale_1

private lemma sv_log_logB_le_logB : Real.log D.logB ≤ D.logB := by
  have h := add_one_le_exp (Real.log D.logB)
  rw [Real.exp_log D.sv_logB_pos] at h
  linarith

local macro "lb_lin_sv" : tactic => `(tactic|
  (try simp only [max_def]) <;> (try simp) <;> (try split_ifs) <;>
  first
    | linarith only [D.sv_scale_1, D.mul_log_logB_le_logX, D.sv_scale_3, D.sv_scale_4,
        D.log_logX₁_le_log_logB, D.sv_constantBound_le_log_logB, D.sv_log_logB_le_logB,
        D.sv_log_logB_pos, D.sv_log_logB_ge, D.sv_logX_pos, D.sv_logX₁_pos, D.sv_logB_pos,
        D.sv_log_logX₁_pos,
        (le_constantBound (P := P)).1, (le_constantBound (P := P)).2.1,
        (le_constantBound (P := P)).2.2.1, (le_constantBound (P := P)).2.2.2]
    | linarith [D.sv_scale_1, D.mul_log_logB_le_logX, D.sv_scale_3, D.sv_scale_4,
        D.log_logX₁_le_log_logB, D.sv_constantBound_le_log_logB, D.sv_log_logB_le_logB,
        D.sv_log_logB_pos, D.sv_log_logB_ge, D.sv_logX_pos, D.sv_logX₁_pos, D.sv_logB_pos,
        D.sv_log_logX₁_pos,
        (le_constantBound (P := P)).1, (le_constantBound (P := P)).2.1,
        (le_constantBound (P := P)).2.2.1, (le_constantBound (P := P)).2.2.2])

/-- For admissible data `D` with exponent `s = D.towerExp`, so that `D.E = P.E s`, the generator
`relDifferentGen` of the relative different of `E/K` has absolute value at least 1 under the
embedding `Φ τ` of every infinite place `τ`. -/
lemma one_le_norm_phi_relDifferentGen (τ : D.Φ) :
    1 ≤ ‖Φ τ (P.relDifferentGen D.towerExp : D.E)‖ := by
  -- `|τ(deltaE)| = |τ(relDifferentGen)| √d`, and the lower bound for `|τ(deltaE)|` exceeds `√d`.
  have h_sqrt : √P.d ≤ τ (P.relDifferentGen D.towerExp : D.E) * √P.d :=
    (D.le_of_hasLogBound (h_exp := by lb_lin_sv) :
      √P.d ≤ τ (P.deltaE D.towerExp)).trans_eq (infinitePlace_apply_deltaE τ)
  rw [← InfinitePlace.apply, mk_Φ]
  exact (le_mul_iff_one_le_left (by simp [NeZero.pos])).1 h_sqrt

/-- Let `D` be admissible data with weight `b = exp D.logB`. Then
`d ^ j ≤ exp (logB / 100) = b ^ (1 / 100)` for the least integer `j = ceilLogQ₁` with `2 ^ j ≥ q₁`,
where the exponent `s` in `q₁ = P.q₁ s` is `D.towerExp`; `D.HasLogUpper F l` says `|F| ≤ exp l`. -/
lemma hasLogUpper_pow_ceilLogQ₁ :
    D.HasLogUpper ((P.d : ℝ) ^ P.ceilLogQ₁ D.towerExp) (D.logB / 100) := by
  -- The ranges of the data make `logB` large against `d`, `q₀` and `s`.
  have h_exponent : ((P.q₀ + 3 * D.towerExp + 10 : ℕ) * P.d : ℝ) ≤ D.logB / 100 :=
    D.le_of_hasLogBound (h_exp := by lb_lin_sv)
  have hd : (P.d : ℝ) ≤ exp P.d := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  rw [hasLogUpper_iff, abs_of_nonneg (by positivity)]
  calc (P.d : ℝ) ^ P.ceilLogQ₁ D.towerExp ≤ exp P.d ^ P.ceilLogQ₁ D.towerExp := by gcongr
    _ = exp (P.ceilLogQ₁ D.towerExp * P.d) := (exp_nat_mul _ _).symm
    _ ≤ exp ((P.q₀ + 3 * D.towerExp + 10 : ℕ) * P.d) := by grw [ceilLogQ₁_le]
    _ ≤ exp (D.logB / 100) := exp_le_exp.2 h_exponent

/-- Let `D` be data for the parameters `P` (a `Data P`), with weight `b = D.b` and field
`E = P.E s = K(ζ)` for `s = D.towerExp`. The vectors `e i = dualVector i`, `i < φ(q₁)`, are
`conj β ^ j` times the basis of `E/K` dual to the powers of `ζ` under the trace. A natural number
`h` equal to the complex number `dualResolutionFactor = q₁ (1 + ∑ i, ∑ τ, |τ(e i)| ^ 2) + β ^
j + conj β ^ j` is at most `b`. This number is the length of the tight frame of
`Parameters.exists_isTightFrame_coprime`. -/
lemma le_b_of_eq_dualResolutionFactor {h : ℕ}
    (h_length : (h : ℂ) = P.dualResolutionFactor D.towerExp) : (h : ℝ) ≤ D.b := by
  -- After `h_sum` the bound is a polynomial in `q₁`, `D.f`, `2 ^ q₀` and `d ^ j`. The last step
  -- compares logarithmic sizes with `logB`; it finds `h_pow` as an instance.
  have h_pow : D.HasLogUpper ((P.d : ℝ) ^ P.ceilLogQ₁ D.towerExp) (D.logB / 100) :=
    D.hasLogUpper_pow_ceilLogQ₁
  rw [dualResolutionFactor] at h_length
  set j : ℕ := P.ceilLogQ₁ D.towerExp
  have h_sum : ∑ i : Fin D.q₁.totient, ∑ τ : D.Φ, ‖Φ τ (P.dualVector D.towerExp i)‖ ^ 2 ≤
      D.q₁ * (D.f * (P.d ^ j * (D.q₁ * 2 ^ P.q₀)) ^ 2) := by
    grw [norm_phi_dualVector_le (D.one_le_norm_phi_relDifferentGen _)]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    grw [Nat.totient_le]
  calc (h : ℝ) = ‖(h : ℂ)‖ := (Complex.norm_natCast h).symm
    _ ≤ D.q₁ * (1 + ∑ i : Fin D.q₁.totient, ∑ τ : D.Φ, ‖Φ τ (P.dualVector D.towerExp i)‖ ^ 2) +
          (‖quadGen P.d‖ ^ j + ‖quadGen P.d‖ ^ j) := by
        grw [h_length, norm_add_le, norm_add_le, norm_mul, norm_pow, norm_pow, Complex.norm_conj,
          Complex.norm_natCast, Complex.norm_of_nonneg (by positivity)]
    _ ≤ D.q₁ * (1 + D.q₁ * (D.f * (P.d ^ j * (D.q₁ * 2 ^ P.q₀)) ^ 2)) + (P.d ^ j + P.d ^ j) := by
        grw [h_sum, norm_quadGen_le]
    _ ≤ D.b := D.le_of_hasLogBound (h_exp := by lb_lin_sv)

/-- Let `D` be data for the parameters `P` (a `Data P`), with weight `b = D.b` and field
`E = D.E = K(ζ)`. There are `h` prime to `q₁` with `1 ≤ h ≤ b` and a tight frame `v` of length `h`
with multiplicities 1. That is, the `v i` lie in the lattice `𝔞₀ = E ∩ α Ô`, and
`∑ i, σ(v i) conj (τ(v i)) = h δ(σ, τ)` on the CM type. Moreover, for every prime `p` and embedding
`ιₚ : ℂ →+* ℂ_[p]`, some `y` among the powers of `ζ` and the `v i` makes
`periodFactor * conj (τ(y))` a unit at `ιₚ` for all `τ` in the CM type. -/
theorem exists_short_isTightFrame_coprime :
    ∃ (h : ℕ) (I : Type) (_ : Fintype I) (v : I → D.E),
      h.Coprime D.q₁ ∧
      1 ≤ h ∧
      (h : ℝ) ≤ D.b ∧
      IsTightFrame v 1 h ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ y : D.E,
        ((∃ i : Fin D.q₁, P.ζ D.towerExp ^ i.val = y) ∨ ∃ i : I, v i = y) ∧
        P.HasUnitLinearForm D.towerExp p y := by
  obtain ⟨h, I, _, v, hv, h_length, h_coprime, i₀, hi₀⟩ := P.exists_isTightFrame_coprime D.towerExp
  have hq₁ : 1 < D.q₁ := one_lt_q₁
  have h_pos : 1 ≤ h := by
    refine Nat.pos_of_ne_zero fun h_zero ↦ hq₁.ne' ?_
    simpa [h_zero] using h_coprime
  have h_short : (h : ℝ) ≤ D.b := D.le_b_of_eq_dualResolutionFactor h_length
  refine ⟨h, I, inferInstance, v, h_coprime, h_pos, h_short, hv, fun p _ _ ↦ ?_⟩
  -- The vector with unit coefficients is `ζ ^ 0` or the member `v i₀ = ζ e (φ(q₁) - 1)`.
  obtain ⟨y, hy_eq, hy_unit⟩ : ∃ y : D.E,
      (y = 1 ∨ y = P.ζ D.towerExp * P.dualVector D.towerExp (D.q₁.totient - 1)) ∧
        P.HasUnitLinearForm D.towerExp p y :=
    P.exists_hasUnitLinearForm D.towerExp p
  refine ⟨y, ?_, hy_unit⟩
  rcases hy_eq with rfl | rfl
  · exact .inl ⟨⟨0, zero_lt_one.trans hq₁⟩, pow_zero _⟩
  · exact .inr ⟨i₀, hi₀⟩

/-- Let `D` be data for the parameters `P` (a `Data P`), with field `E = D.E = P.E s` for the
exponent `s = D.towerExp`, weight `b = D.b`, and `f = D.f` the number of infinite places of `E`. The
principal level `M = D.M` is the product of the two distinct primes `D.levelPrime 0` and
`D.levelPrime 1` of the data, which lie in `[b ^ 10, b ^ 11]`. There is a tight frame `v` of length
`M` with multiplicities `c i ≥ 6 f b`. Moreover, for every prime `p` and embedding
`ιₚ : ℂ →+* ℂ_[p]`, some `y = v i` makes `periodFactor * conj (τ(y))` a unit at `ιₚ` for all `τ` in
the CM type. -/
theorem exists_isTightFrame :
    ∃ (I : Type) (_ : Fintype I) (v : I → D.E) (c : I → ℕ),
      IsTightFrame v c D.M ∧
      (∀ i : I, 6 * D.f * D.b ≤ c i) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ i : I, P.HasUnitLinearForm D.towerExp p (v i) := by
  obtain ⟨h, I, _, v, h_coprime, -, h_short, hv, h_unit⟩ := D.exists_short_isTightFrame_coprime
  -- The threshold of `exists_isTightFrame_of_coprime` for `R = ⌈6 f b⌉` is at most `D.M`.
  have h_large : D.q₁ * h + ⌈6 * D.f * D.b⌉₊ * (D.q₁ + h) ≤ D.M := by
    -- The comparison of logarithmic sizes finds `h ≤ b = exp logB` as an instance.
    have h_log : D.HasLogUpper h D.logB := ⟨by rwa [ite_eq_left rfl, Nat.abs_cast]⟩
    exact D.nat_le_of_hasLogBound (h_exp := by lb_lin_sv)
  let u : Fin D.q₁ ⊕ I → D.E := Sum.elim (fun i : Fin D.q₁ ↦ P.ζ D.towerExp ^ i.val) v
  obtain ⟨c, hu, hc⟩ : ∃ c : Fin D.q₁ ⊕ I → ℕ,
      IsTightFrame u c D.M ∧ ∀ j : Fin D.q₁ ⊕ I, ⌈6 * D.f * D.b⌉₊ ≤ c j :=
    exists_isTightFrame_of_coprime hv h_coprime h_large
  refine ⟨Fin D.q₁ ⊕ I, inferInstance, u, c, hu, fun j ↦ Nat.ceil_le.1 (hc j), fun p _ _ ↦ ?_⟩
  obtain ⟨y, ⟨i, rfl⟩ | ⟨i, rfl⟩, hy⟩ := h_unit p
  · exact ⟨.inl i, hy⟩
  · exact ⟨.inr i, hy⟩

end Data

end New

end GrhPort6

-- New.UpperBound.Kernels.JetConjugatesAndBounds
section GrhPort7

/-!
# Galois conjugates of jets of theta functions and archimedean bounds for jets

An automorphism `σ` of `ℂ` over `K = ℚ(√-d)` acts on the jets of theta functions. This action is
realized as a `σ`-semilinear map `L` on `𝒮 V`, whose laws hold on `V.finitePart`. We then prove
archimedean bounds for the conjugates of the jets of admissible combinations of the operators
`New.Space.finHeisenbergOp` applied to the integral vacuum, moved by finite points of a pair of
groups.

## Main definitions and results

* `New.Parameters.exists_isJetConjugation`: existence of `L`;
  `New.Parameters.IsJetConjugation.exists_map_schrodingerOp`: its action on the vacuum `vacElem` and
  on the data `Ψ ⊗ vacElem` for Schwartz–Bruhat functions `Ψ`;
  `New.Parameters.IsJetConjugation.norm_map_intVacuum_le`: a bound, with constant `P.constantBound`,
  for the images of the translates of `ω g (intVacuum V)`; it rests on
  `New.Parameters.norm_omega_vac_le`.
* `New.Parameters.norm_jet_le_of_isVacuumCombination` and
  `New.Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination`: archimedean bounds for the
  conjugates by `σ ∈ Aut ℂ` of the jets, and for their Schur matrices;
  `New.Parameters.isVacuumCombination_of_isAdmissibleCombination` makes them apply to admissible
  combinations.

Notions from other files:
* `New.Parameters.E`: The field `P.E s = K(ζ)`, for a primitive root of unity `ζ` of order
  `P.q₁ s`; `P.Φ s` is the set of its infinite places, a group isomorphic to `Gal(E/K)`.
* `New.Parameters.jetScale`: A nonzero complex number, the period factor times the area scale over
  the period `Ω₀`, at which Taylor series of theta functions are scaled.
* `New.Parameters.bigOmega`: The real number Ω = exp(γ − Re L′/L(1, χ_K))·2π/rd_E, with γ Euler's
  constant and rd_E the root discriminant of E.
* `New.Parameters.intVacuum`: The vacuum of rank n multiplied by the n-th power of a fixed number
  that makes its values at finite vectors integral.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with xᴴJx
  equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.𝒮`: For a space V of rank n, a Banach space of integrable functions on 𝔸^n on which the
  Heisenberg and Weil representations act. Applied to an adelic vector, `f : 𝒮 V` gives the value
  of its theta function.

## Relation to the literature

Related work: Bannai–Kobayashi, Algebraic theta functions and the p-adic interpolation of
Eisenstein–Kronecker numbers, 2010; Kings–Sprang, Eisenstein–Kronecker classes and integrality of
critical values, 2019; Katz, p-adic L-functions for CM fields, 1978.

The Galois action on theta functions with complex multiplication and on the finite Weil
representation is known; see `Lib.Weil.DualPair.KernelLaws` for sources.
-/

/-!
## Galois conjugation of jets as a semilinear map

`New.Space.IsJetConjugate σ π t t' f f'` says that `σ` applied to the Taylor series of `f` at scale
`t` is that of `f'` at scale `t'`, with places renamed by `π⁻¹`. `New.Space.finitePart` is spanned
by the finite Heisenberg translates of the vacuum `vacElem`. `V.ϱ` and `V.ω` are the Heisenberg and
Weil representations, and `finVec x` is the adelic vector with finite part `α x` and zero
archimedean part, for the idele `α` of the Weil data.
-/

section ConjugatesOfJets

open Real Fintype MvPowerSeries New.Space New.stdLattice LinearMap Function Subtype NeZero
  New.WeilData

/-- `L` conjugates jets by `σ`, an automorphism of `ℂ` over `K`, at a scale `t` with `|t|² = 1/Ω`:
it is a `σ`-semilinear map on `𝒮 V` that on the finite part scales finite translations by the
finite adele `b`, `σ` acts on the character `selfDualAddChar` as multiplication by `b b̄` does, and
for `f` in the finite part the jets of `L f` at the scale `t` are the conjugates of the jets of `f`.
Here `V` is a space over `E P s = K(ζ)`, with `ζ` a root of unity of order `P.q₁ s`; `𝒮 V` is the
Banach space of functions on adelic vectors on which the Heisenberg and Weil representations act;
and `placePerm s σ` is the permutation of the infinite places of `E P s` induced by `σ`.
The law for the Weil operators is `New.Space.ScalesTranslations.map_omega`. -/
structure New.Parameters.IsJetConjugation {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} (V : Space (E P s) n ε) (σ : Gal(ℂ/K P))
    (t : ℂ) (b : 𝔸f (E P s)) (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V) : Prop where
  /-- The scale `t` has `|t|² = 1/Ω`. -/
  norm_scale_sq : ‖t‖ ^ 2 = (P.bigOmega s)⁻¹
  /-- `L` keeps `V.finitePart` and turns the translation by a finite `x` into that by `b x` there,
  and `σ (selfDualAddChar z) = selfDualAddChar (b b̄ z)`. -/
  scalesTranslations : V.ScalesTranslations σ b L
  /-- For `f ∈ V.finitePart`, the jets of `L f` at scale `t` are the conjugates by `σ` of the
  jets of `f` at scale `P.jetScale s`. -/
  isJetConjugate : ∀ f ∈ V.finitePart, IsJetConjugate σ (placePerm s σ) (P.jetScale s) t f (L f)

/-- The Galois law of the additive character `selfDualAddChar` of the finite adeles, from the
standard space `V = stdSpace E Unit` of rank one. The translate of `F` by a finite adele `x` is
`V.ϱ (finVec x) F`.

Let `F` and `F'` lie in `V.finitePart`, with `F ≠ 0` and `t ≠ 0`. Suppose that for all `x` the ring
homomorphism `σ` takes the jets at scale `t` of the translate of `F` by `x` to the jets at scale
`t'` of the translate of `F'` by `b • x`, up to the permutation `e` of the infinite places. Then `σ`
takes `selfDualAddChar z` to `selfDualAddChar (b * star b * z)`. -/
lemma New.Space.map_selfDualAddChar_of_isJetConjugate {E : Type} [Field E] [CMType E] [WeilData E]
    {σ : ℂ →+* ℂ} {e : Equiv.Perm (NumberField.InfinitePlace E)} {t t' : ℂ} {b : 𝔸f E}
    {F F' : 𝒮 (stdSpace E Unit)} (hF : F ∈ (stdSpace E Unit).finitePart)
    (hF' : F' ∈ (stdSpace E Unit).finitePart) (hF_ne : F ≠ 0) (ht : t ≠ 0)
    (h_conj : ∀ x : Unit → 𝔸f E, IsJetConjugate σ e t t'
      ((stdSpace E Unit).ϱ (finVec x) F) ((stdSpace E Unit).ϱ (finVec (b • x)) F'))
    (z : 𝔸f E) : σ (selfDualAddChar E z) = selfDualAddChar E (b * star b * z) := by
  -- Take `N ≠ 0` such that translation by `N` fixes `F` and translation by `N • b` fixes `F'`,
  -- write `z = N * x`, and compare the jets at `2x` and at `2x + N` by the Heisenberg relation.
  let V : Space E Unit 1 := stdSpace E Unit
  have h_lc : IsLocallyConstant fun x : Unit → 𝔸f E ↦ (V.ϱ (finVec x) F, V.ϱ (finVec x) F') :=
    (isLocallyConstant_rho_finVec hF).prodMk (isLocallyConstant_rho_finVec hF')
  obtain ⟨N, hN, h_fix⟩ := exists_natCast_smul_mem_of_isCompact E
    (Set.toFinite {1, b • 1}).isCompact (h_lc.eventually_eq 0)
  have h_fixF : V.ϱ (finVec ((N : 𝔸f E) • 1)) F = F := by
    simpa using congrArg Prod.fst (h_fix 1 (.inl rfl))
  have h_fixF' : V.ϱ (finVec ((N : 𝔸f E) • b • 1)) F' = F' := by
    simpa using congrArg Prod.snd (h_fix (b • 1) (.inr rfl))
  obtain ⟨x, rfl⟩ : (N : 𝔸f E) ∣ z := (isUnit_natCast_finAdele hN).dvd
  have h_jet : IsJetConjugate σ e t t' (V.ϱ (finVec (x • 2)) (V.ϱ (finVec ((N : 𝔸f E) • 1)) F))
      (V.ϱ (finVec (b • x • 2)) (V.ϱ (finVec ((N : 𝔸f E) • b • 1)) F')) := by
    simpa only [h_fixF, h_fixF'] using h_conj (x • 2)
  -- The jets of a translate of `F` do not vanish, so they cancel in the comparison.
  have h_jet_ne : V.jetSeries t (V.ϱ (finVec (x • 2 + (N : 𝔸f E) • 1)) F) ≠ 0 :=
    fun h_zero ↦ hF_ne <| by
      rw [← norm_eq_zero, ← V.heisenbergRep.norm_map,
        eq_zero_of_jetSeries_eq_zero (rho_finVec_mem_finitePart _ hF) ht h_zero, norm_zero]
  have h_cmp : σ (selfDualAddChar E (half * (x * ((N : 𝔸f E) * 2)))) =
      selfDualAddChar E (half * (b * (x * (star b * ((N : 𝔸f E) * 2))))) := by
    -- By the Heisenberg relation both sides are scalars times jets at `x • 2 + N`, which cancel.
    have h_sum := h_conj (x • 2 + (N : 𝔸f E) • 1)
    rw [rho_finVec_rho_finVec, rho_finVec_rho_finVec, smul_comm _ b, ← smul_add] at h_jet
    simpa [V, IsJetConjugate, smul_eq_C_mul, -smul_add, ← h_sum, h_jet_ne] using h_jet
  have h_left : half * (x * ((N : 𝔸f E) * 2)) = (N : 𝔸f E) * x := by
    linear_combination (N : 𝔸f E) * x * two_mul_half (E := E)
  have h_right : half * (b * (x * (star b * ((N : 𝔸f E) * 2)))) =
      b * star b * ((N : 𝔸f E) * x) := by
    linear_combination b * star b * ((N : 𝔸f E) * x) * two_mul_half (E := E)
  rwa [h_left, h_right] at h_cmp

/-- Galois conjugates of jets. Let `V` be a hermitian space over `E P s` that is standard: its signs
`ε` at the infinite places are `+1` and its point, an adelic basis that diagonalizes the form, is
the identity matrix.

Let `σ` be an automorphism of `ℂ` over `K`. Then there are a scale `t`, a finite adele `b` and a
`σ`-semilinear map `L` with the laws of `New.Parameters.IsJetConjugation`. First, `|t|² = 1/Ω` for
`Ω = P.bigOmega s = exp (γ - Re L'/L(1, χ_K)) * 2π / rd_E`, with `γ` Euler's constant, `χ_K` the
quadratic character of `K` and `rd_E` the root discriminant of `E`. Next, `L` keeps the span
`V.finitePart` of the finite translates of the vacuum; there it takes translation by `x` to
translation by `b x`, and the jets of `L f` at scale `t` are the `σ`-conjugates of those of `f` at
scale `P.jetScale s`. Finally `σ (selfDualAddChar z) = selfDualAddChar (b b̄ z)`. -/
theorem New.Parameters.exists_isJetConjugation {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (V : Space (E P s) n ε) [hV : V.IsStd]
    (σ : Gal(ℂ/K P)) :
    ∃ (t : ℂ) (b : 𝔸f (E P s)) (L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V), IsJetConjugation V σ t b L := by
  obtain rfl : ε = 1 := hV.signs_eq_one
  -- `exists_isJetConjugate_translates` gives `F`, whose translates span `V.finitePart`, an adele
  -- `B σ` and `F'` such that `ϱ x F` and `ϱ (B σ • x) F'` have conjugate jets. The map `L` sends
  -- `f ∈ V.finitePart` to the vector whose jets are the conjugates of those of `f`.
  obtain ⟨B, hB⟩ := P.exists_isJetConjugate_translates s
  obtain ⟨F, -, -, h_span, hσ⟩ := hB V
  obtain ⟨t, F', hF', ht, hJ⟩ : ∃ t : ℂ, ∃ F' ∈ V.finitePart, ‖t‖ ^ 2 = (P.bigOmega s)⁻¹ ∧
      ∀ x : n → 𝔸f (E P s), IsJetConjugate σ (placePerm s σ) (P.jetScale s) t
        (V.ϱ (finVec x) F) (V.ϱ (finVec (B σ • x)) F') := hσ σ
  let renamedJet : V.finitePart →ₗ[ℂ] MvPowerSeries (P.Φ s × n) ℂ := domRestrict
    ((rename ((placePerm s σ).symm.prodCongr (.refl n))).toLinearMap ∘ₗ V.jetSeries t) V.finitePart
  let conjJet : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] MvPowerSeries (P.Φ s × n) ℂ :=
    { toFun := fun f ↦ MvPowerSeries.map σ (V.jetSeries (P.jetScale s) f)
      map_add' := by simp
      map_smul' := by simp [smul_eq_C_mul] }
  let L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] V.finitePart := renamedJet.leftInverse ∘ₛₗ conjJet
  -- A vector of `V.finitePart` is determined by its jets, since `t ≠ 0`.
  have ht_ne : t ≠ 0 := fun h_zero ↦ by simpa [h_zero, bigOmega_pos.ne'] using ht.symm
  have h_inj : ker renamedJet = ⊥ := by
    refine ker_eq_bot'.2 fun f hf ↦ Subtype.ext ?_
    have h_series : V.jetSeries t f = 0 := (renameEquiv ..).map_eq_zero_iff.1 hf
    exact eq_zero_of_jetSeries_eq_zero f.2 ht_ne h_series
  have hL (x : n → 𝔸f (E P s)) : L (V.ϱ (finVec x) F) = V.ϱ (finVec (B σ • x)) F' := by
    have h_jet : conjJet (V.ϱ (finVec x) F) =
        renamedJet ⟨_, rho_finVec_mem_finitePart (B σ • x) hF'⟩ := by
      simpa [conjJet, renamedJet, IsJetConjugate] using hJ x
    simp [L, h_jet, leftInverse_apply_of_inj h_inj]
  -- The law for `selfDualAddChar` comes from the generator in rank one.
  have hχ (z : 𝔸f (E P s)) : σ (selfDualAddChar _ z) = selfDualAddChar _
    (B σ * star (B σ) * z) := by
    obtain ⟨F₁, hF₁, hθ, -, hσ₁⟩ := hB (stdSpace _ Unit)
    obtain ⟨t₁, F₁', hF₁', -, hJ₁⟩ := hσ₁ σ
    have hF₁_ne : F₁ ≠ 0 := fun h_zero ↦ by simp [h_zero] at hθ
    exact map_selfDualAddChar_of_isJetConjugate hF₁ hF₁' hF₁_ne jetScale_ne_zero hJ₁ z
  -- The next two laws hold on translates of `F`, hence on their span.
  have hϱ (f : 𝒮 V) (hf : f ∈ V.finitePart) :
      ∀ x, L (V.ϱ (finVec x) f) = V.ϱ (finVec (B σ • x)) (L f) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (h_span hf)
    · rintro _ ⟨w, rfl⟩ x
      simp [hL, hχ, rho_finVec_rho_finVec, mul_left_comm stdLattice.half, mul_assoc]
    · simp
    · simp +contextual
    · simp +contextual
  have hJC (f : 𝒮 V) (hf : f ∈ V.finitePart) :
      IsJetConjugate σ (placePerm s σ) (P.jetScale s) t f (L f) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (h_span hf)
    · rintro _ ⟨w, rfl⟩
      simpa [hL] using hJ w
    · simp [IsJetConjugate]
    · simp +contextual [IsJetConjugate]
    · simp +contextual [IsJetConjugate, smul_eq_C_mul]
  have h_scale : V.ScalesTranslations σ (B σ) (V.finitePart.subtype ∘ₛₗ L) :=
    { map_selfDualAddChar := hχ, map_mem {f} _ := (L f).property, map_rho {f} hf := hϱ f hf }
  exact ⟨t, B σ, V.finitePart.subtype ∘ₛₗ L, ht, h_scale, hJC⟩

/-- For an automorphism `σ` of `ℂ` over `K` and a finite unitary matrix `g`, the number
`multiplierRatio σ g = σ (Δ g) / Δ g` has modulus `1`. Here `Δ = New.finMultiplier` is the finite
part of the multiplier of the Weil representation. -/
lemma New.Parameters.norm_multiplierRatio {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] (σ : Gal(ℂ/K P)) (g : Gf (E P s) n) : ‖multiplierRatio σ g‖ = 1 := by
  -- Its square is a quotient of two numbers of modulus `1`.
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← norm_pow, multiplierRatio_sq]
  simp [upsilonU1_hasWeight.norm_map_eq_one, funext_iff, Circle.norm_coe]

namespace New.Parameters.IsJetConjugation

/-- On a standard space `V` (all signs `+1`, the point the identity matrix), a map `L` that
conjugates jets is injective on `V.finitePart`, the span of the finite translates of the vacuum. -/
lemma eq_zero_of_map_eq_zero {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ} {b : 𝔸f (E P s)}
    {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V} (hL : IsJetConjugation V σ t b L) [hV : V.IsStd] {f : 𝒮 V}
    (hf : f ∈ V.finitePart) (h_zero : L f = 0) : f = 0 := by
  -- The conjugates of the jets of `f` vanish, and the jets determine `f`.
  obtain rfl : ε = 1 := hV.signs_eq_one
  have h_series : V.jetSeries (P.jetScale s) f = 0 := MvPowerSeries.ext fun m ↦ by
    simpa [h_zero] using congrArg (coeff m) (hL.isJetConjugate f hf)
  exact eq_zero_of_jetSeries_eq_zero hf jetScale_ne_zero h_series

/-- Let `V` be a hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`, and let
`𝒮 V` be the Banach space of functions on adelic vectors on which the Heisenberg group acts. Let the
`σ`-semilinear map `L` on `𝒮 V` conjugate jets by the automorphism `σ` of `ℂ` over `K P` at the
scale `t`, scaling finite translations by the finite adele `b`. Let `f` lie in `V.finitePart`, the
span of the finite Heisenberg translates of the vacuum. Then `σ` takes the value of the theta
function of `f` at `finVec x` to that of `L f` at `finVec (b • x)`. Here `finVec x` is the adelic
vector with archimedean part zero and finite part `α x`, for the idele `α` of the Weil data. -/
lemma map_apply_finVec {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ} {b : 𝔸f (E P s)}
    {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V} (hL : IsJetConjugation V σ t b L) {f : 𝒮 V}
    (hf : f ∈ V.finitePart) (x : n → 𝔸f (E P s)) :
    σ (f (finVec x)) = L f (finVec (b • x)) := by
  -- These values are the constant terms of the jets of `ϱ(x) f` and of `L (ϱ(x) f) = ϱ(b x) (L f)`.
  have h_jet : IsJetConjugate σ (placePerm s σ) (P.jetScale s) t (V.ϱ (finVec x) f)
      (V.ϱ (finVec (b • x)) (L f)) := by
    rw [← hL.scalesTranslations.map_rho hf]
    exact hL.isJetConjugate _ (rho_finVec_mem_finitePart x hf)
  simpa [constantCoeff_jetSeries, rho_finVec_mem_finitePart, hf,
    hL.scalesTranslations.map_mem hf] using congrArg constantCoeff h_jet

/-- Let `V` be a standard hermitian space over `E P s`, a cyclotomic extension of `K P = ℚ(√-d)`.
Let the `σ`-semilinear map `L` conjugate jets on the space `𝒮 V` of the Weil representation `V.ω`,
and let `R` be a set of finite places (`FinPlace`) of `E P s` disjoint from its complex conjugate.
There are a number `c ≠ 0` and a finite adele `u` with `u ū = 1` such that
`L vacElem = c ω(u) vacElem` and `L (Ψ ⊗ vacElem) = c ω(u) ((σ ∘ Ψ) ⊗ vacElem)` for all `Ψ`
Schwartz–Bruhat above `R`. Here `ω(u)` is `V.ω` at the point with archimedean part `1` and finite
part the scalar matrix `scalarFin n u`, `vacElem` is the vacuum, and `Ψ ⊗` is `V.schrodingerOp R Ψ`,
the combination of finite translations attached to `Ψ`. -/
theorem exists_map_schrodingerOp {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ} {b : 𝔸f (E P s)}
    {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V} (hL : IsJetConjugation V σ t b L) [V.IsStd]
    {R : Set (FinPlace (E P s))} (hR : R.IsConjDisjoint) :
    ∃ c ≠ (0 : ℂ), ∃ u : unitary (𝔸f (E P s)),
      L V.vacElem = c • V.ω (1, scalarFin n u) V.vacElem ∧
      ∀ Ψ : (n → 𝔸f (E P s)) → ℂ, IsSchwartzBruhat R Ψ →
        L (V.schrodingerOp R Ψ V.vacElem) = c • V.ω (1, scalarFin n u)
          (V.schrodingerOp R (σ ∘ Ψ) V.vacElem) := by
  obtain ⟨c, u, h_vac, h_schrodinger⟩ := hL.scalesTranslations.exists_map_schrodingerOp hR
  refine ⟨c, fun hc ↦ ?_, u, h_vac, h_schrodinger⟩
  -- `L` is injective on the finite part, and the vacuum is a unit vector.
  have h_zero : V.vacElem = 0 :=
    hL.eq_zero_of_map_eq_zero vacElem_mem_finitePart (by rw [h_vac, hc, zero_smul])
  simpa [h_zero] using V.dataInner_vacElem_vacElem

end New.Parameters.IsJetConjugation

/-!
### Bounds for the values of the vacuum and of its conjugates

These bounds are uniform in the lattice. They enter Cauchy's estimate for the jets below.
-/

/-- At `W.vecAtPoint γ`, the coordinates of a rational vector `γ` at the point of a definite space,
the vacuum function `vacuumFn` (a Gaussian times a phase supported on a lattice) is bounded by
`exp (-π ‖γ‖² / √d)`. Here `‖γ‖ = ‖W.archCoords γ‖` is the length of the archimedean
coordinates. -/
lemma New.Parameters.norm_vacuumFn_vecAtPoint_le {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] (W : Space (E P s) n 1) (γ : n → P.E s) :
    ‖vacuumFn (W.vecAtPoint γ)‖ ≤ exp (-(π / √P.d * ‖W.archCoords γ‖ ^ 2)) := by
  have h_exponent : ∑ i : n, ∑ w : P.Φ s, π * (Φ w j).im * ‖(W.vecAtPoint γ i).1 w‖ ^ 2 =
      π / √P.d * ‖W.archCoords γ‖ ^ 2 := by
    have h_im (w : P.Φ s) : (Φ w j).im = 1 / √P.d := by simp [j, sqrt_div_self]
    rw [EuclideanSpace.norm_sq_eq, sum_prod_type_right, Finset.mul_sum]
    simp [h_im, Finset.mul_sum, archCoords, div_eq_mul_inv π]
  rw [vacuumFn, h_exponent, norm_mul, Complex.norm_real, norm_of_nonneg (exp_nonneg _)]
  exact mul_le_of_le_one_right (exp_nonneg _) (by split_ifs <;> simp [Circle.norm_coe])

/-- Let `W` be a definite hermitian space over `E` (all signs `+1`), given by a matrix `J` over `E`
and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. For `γ ∈ E^n`, `W.vecAtPoint γ = x⁻¹ γ`, and
`W.archCoords γ` is the vector of its components at all infinite places, in a Euclidean space.
Suppose that the finite parts of the coordinates of `x⁻¹ γ`, divided by the idele `α`, lie in the
ring `Ô` of finite adeles integral at every finite place. Then the squared length of
`W.archCoords γ` is an integer. Here `α = P.α s` is the inverse of a generator of the different of
`E / K` at the places dividing `(1 + √-d) / 2`, and `1` at the other finite places. -/
lemma New.Parameters.exists_intCast_eq_norm_archCoords_sq {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] (W : Space (E P s) n 1) {γ : n → P.E s}
    (hγ : ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô (P.E s)) :
    ∃ m : ℤ, (m : ℝ) = ‖W.archCoords γ‖ ^ 2 := by
  -- The squared length is the trace to `K` of the value `h` of the hermitian form. This value lies
  -- in the ideal of `α ᾱ`, which is the inverse different of `E / K` (`relDifferentGen` generates
  -- the different). So the trace is an integer of `K`, and it is real.
  let h : P.E s := star γ ⬝ᵥ W.J.mulVec γ
  have h_fin : (toAdele h).2 = ∑ i : n, star (W.vecAtPoint γ i).2 * (W.vecAtPoint γ i).2 := by
    rw [← W.stdForm_vecAtPoint]
    simp [dotProduct, stdForm, Matrix.mulVec_diagonal, Prod.snd_sum]
  have h_gen : (P.α s).val * star (P.α s).val * (P.relDifferentGen s).val ∈ Ô (P.E s) :=
    mem_Ô.2 fun w ↦ (v_alpha_mul_star_mul_relDifferentGen w).le
  have h_factor (x : 𝔸f (P.E s)) : star x * x * (P.relDifferentGen s).val =
      (P.α s).val * star (P.α s).val * (P.relDifferentGen s).val *
        (star ((P.α s)⁻¹.val * x) * ((P.α s)⁻¹.val * x)) := by
    have h_star : star (P.α s).val * star (P.α s)⁻¹.val = 1 := by simp [← star_mul']
    grind [star_mul', Units.mul_inv]
  have h_int : IsIntegral ℤ (h * (P.relDifferentGen s).val) := by
    rw [← algebraMap_mem_Ô, map_mul, ← toAdele_apply_snd h, h_fin, Finset.sum_mul]
    refine sum_mem fun i _ ↦ ?_
    rw [h_factor]
    exact mul_mem h_gen (mul_mem (star_mem_Ô (hγ i)) (hγ i))
  obtain ⟨c, hc⟩ : ∃ c : NumberField.RingOfIntegers P.K,
      (c : P.K) = Algebra.trace P.K (P.E s) h := exists_coe_eq_trace_of_isIntegral h_int
  have h_trace : ((c : P.K) : ℂ) = (‖W.archCoords γ‖ ^ 2 : ℝ) := by
    have h_place (w : P.Φ s) : Φ w h = ∑ i : n, (‖(W.vecAtPoint γ i).1 w‖ ^ 2 : ℝ) := by
      rw [← toAdele_apply_fst, ← W.stdForm_vecAtPoint]
      simp [dotProduct, stdForm, Matrix.mulVec_diagonal, Prod.fst_sum, Complex.conj_mul']
    rw [hc, coe_trace_eq_sum, EuclideanSpace.norm_sq_eq, sum_prod_type]
    simp [h_place, archCoords]
  obtain ⟨m, hm⟩ := exists_eq_intCast_of_mem_quadInt_of_conj_eq ⟨c, h_trace⟩ (Complex.conj_ofReal _)
  exact ⟨m, mod_cast hm.symm⟩

/-- Let `W` be a definite hermitian space (all signs `+1`) over `E = P.E s`, a cyclotomic extension
of `ℚ(√-d)`, given by a matrix `J` over `E` and a point `x ∈ GL_n(𝔸)` with `xᴴ J x = 1`. Let
`γ ≠ δ`, and let the finite parts of the coordinates of `x⁻¹ γ` and `x⁻¹ δ` become integral (lie in
`Ô`) after division by the idele `α` of the Weil data. Then `W.archCoords γ` and `W.archCoords δ`
have distance at least `1`. -/
lemma New.Parameters.one_le_norm_archCoords_sub {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] (W : Space (E P s) n 1) {γ δ : n → P.E s}
    (hγ : ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô (P.E s))
    (hδ : ∀ i : n, finCoord (W.vecAtPoint δ) i ∈ Ô (P.E s)) (h_ne : γ ≠ δ) :
    1 ≤ ‖W.archCoords γ - W.archCoords δ‖ := by
  -- The squared distance is a positive integer.
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) = ‖W.archCoords (γ - δ)‖ ^ 2 :=
    exists_intCast_eq_norm_archCoords_sq W fun i ↦ by
      simpa [finCoord, mul_sub] using sub_mem (hγ i) (hδ i)
  have h_pos : 0 < ‖W.archCoords (γ - δ)‖ := by
    obtain ⟨w⟩ : Nonempty (P.Φ s) := inferInstance
    exact norm_pos_iff.2 fun h_zero ↦ sub_ne_zero.2 h_ne <|
      W.eq_zero_of_vecAtPoint_fst_eq_zero (w := w)
      (funext fun i ↦ congrArg (fun z : EuclideanSpace ℂ _ ↦ z (w, i)) h_zero)
  rw [← map_sub, ← one_le_sq_iff₀ h_pos.le, ← hm]
  exact_mod_cast (pow_pos h_pos 2).trans_eq hm.symm

/-- Completing the square: `t D ≤ π t² / a + a D²` for `a > 0`, in exponential form. -/
lemma New.exp_neg_pi_div_mul_sq_le {a : ℝ} (ha : 0 < a) (t D : ℝ) :
    exp (-(π / a * t ^ 2)) ≤ exp (a * D ^ 2) * exp t ^ (-D) := by
  rw [← exp_mul, ← exp_add, exp_le_exp, ← sub_nonneg]
  have h_pi : 0 ≤ π - 1 / 4 := by linarith [two_le_pi]
  calc 0 ≤ ((π - 1 / 4) * t ^ 2 + (t / 2 - a * D) ^ 2) / a := by positivity
    _ = a * D ^ 2 + t * -D - -(π / a * t ^ 2) := by field

/-- If `δ ≤ 2 M`, then `√d (δ + 1)² + 3 δ ≤ 2 (2 d + 6) (M + 1)²`: the comparison of exponents in
`New.Parameters.norm_omega_vac_le`. -/
lemma New.sqrt_mul_sq_add_le_of_le {d M δ : ℕ} (hδ : δ ≤ 2 * M) :
    √d * (δ + 1) ^ 2 + (δ * 2 + δ) ≤ (2 : ℕ) * ((2 * d + 6) * (M + 1) ^ 2) := by
  have h_sqrt : √d ≤ (d : ℝ) :=
    sqrt_le_iff.2 ⟨d.cast_nonneg, mod_cast Nat.le_self_pow two_ne_zero d⟩
  -- The difference expands to nonnegative terms.
  grw [hδ, h_sqrt, ← sub_nonneg]
  push_cast
  ring_nf
  positivity

/-- In a definite space, given by a hermitian matrix and a point, the values of the vacuum moved
by the Weil operator `ω g` are bounded by `exp ((2 d + 6) (q₁ n + 1)²)`, uniformly in `g` and
in the argument. Here `n` is the rank, `g` is a point of the adelic unitary group for the signs
`+1`, `K = ℚ(√-d)`, and `q₁ = P.q₁ s` is the order of the root of unity that generates `P.E s`
over `K`. -/
lemma New.Parameters.norm_omega_vac_le {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] (V : Space (E P s) n 1) (g : G (P.E s) (1 : n → ℤˣ)) (y : n → 𝔸 (P.E s)) :
    ‖V.ω g V.vacElem y‖ ≤ exp ((2 * P.d + 6) * (P.q₁ s * card n + 1) ^ 2) := by
  -- The squared modulus of the value is a theta series of matrix coefficients of the vacuum. These
  -- are Gaussians supported on a lattice of rational vectors whose squared lengths are integers,
  -- so a packing bound estimates the series.
  let W : Space (E P s) n 1 := V.move g
  let supp : Set (n → P.E s) := {γ | ∀ i : n, finCoord (W.vecAtPoint γ) i ∈ Ô (P.E s)}
  let dim : ℕ := Module.finrank ℝ (EuclideanSpace ℂ (P.Φ s × n))
  let D : ℝ := dim + 1
  have h_sep : Pairwise fun γ δ : supp ↦ 1 ≤ ‖W.archCoords γ - W.archCoords δ‖ :=
    fun γ δ h_ne ↦ one_le_norm_archCoords_sub W γ.2 δ.2 (coe_injective.ne h_ne)
  -- The packing bound in real dimension `dim`, with exponent `dim + 1`.
  obtain ⟨h_summable, h_pack⟩ : Summable (fun γ : supp ↦ exp ‖W.archCoords γ‖ ^ (-D)) ∧
      ∑' γ : supp, exp ‖W.archCoords γ‖ ^ (-D) ≤ (1 + 2 * 1 / 1) ^ dim * exp dim :=
    tsum_le_of_separated one_pos zero_le_one h_sep (fun _ ↦ one_le_exp (norm_nonneg _))
      (fun γ ↦ by linarith [add_one_le_exp ‖W.archCoords γ‖]) (lt_add_one _)
      (by simpa [D, dim] using add_one_le_exp _)
  -- The value at `y` is `θ f`. The matrix coefficients of `f` have the moduli of values of the
  -- vacuum.
  let f : 𝒮 V := V.ϱ y (V.ω g V.vacElem)
  have h_coeff (γ : n → P.E s) : ‖V.dataInner f (V.ϱ (V.vecAtPoint γ) f)‖ ≤
      extend val (fun γ : supp ↦ exp (√P.d * D ^ 2) * exp ‖W.archCoords γ‖ ^ (-D)) 0 γ := by
    have h_move : ‖V.dataInner f (V.ϱ (V.vecAtPoint γ) f)‖ = ‖vacuumFn (W.vecAtPoint γ)‖ := by
      -- The right side is a coefficient of `ω g vacElem`; translation by `y` only gives a phase.
      rw [vecAtPoint_move, ← V.dataInner_omega_vacElem_rho]
      simp [f, rho_swap _ _ y, Heisenberg.norm_eq_one]
    by_cases hγ : γ ∈ supp
    · grw [h_move, extend_val_apply hγ, norm_vacuumFn_vecAtPoint_le,
        exp_neg_pi_div_mul_sq_le (sqrt_pos.2 (Nat.cast_pos.2 (pos P.d))) _ D]
    · rw [h_move, extend_val_apply' hγ, Pi.zero_apply, norm_le_zero_iff, vacuumFn]
      exact mul_eq_zero_of_right _ (ite_eq_right hγ)
  have h_series : HasSum (fun γ : n → P.E s ↦ V.dataInner f (V.ϱ (V.vecAtPoint γ) f))
      (V.θ f * starRingEnd ℂ (V.θ f)) := hasSum_dataInner ..
  have h_theta : ‖V.θ f‖ ^ 2 ≤ exp (√P.d * D ^ 2) * (exp 2 ^ dim * exp dim) :=
    calc ‖V.θ f‖ ^ 2 = ‖V.θ f * starRingEnd ℂ (V.θ f)‖ := by simp [sq]
      _ ≤ exp (√P.d * D ^ 2) * ∑' γ : supp, exp ‖W.archCoords γ‖ ^ (-D) :=
        h_series.norm_le_of_bounded
          ((hasSum_extend_zero val_injective).2 (h_summable.hasSum.mul_left _)) h_coeff
      _ ≤ _ := by grw [h_pack, div_one, mul_one, add_comm 1, add_one_le_exp]
  -- Compare exponents: `dim` is `2 n` times the number of infinite places, which is at most
  -- `P.q₁ s`.
  have h_dim : dim ≤ 2 * (P.q₁ s * card n) := by
    simp only [dim, finrank_real_of_complex, finrank_euclideanSpace, card_prod]
    grw [← Core.numInfPlaces, numInfPlaces_E, Nat.totient_le, mul_comm (towerDeg s)]
  rw [show V.ω g V.vacElem y = V.θ f from (theta_rho ..).symm]
  refine le_of_sq_le_sq (h_theta.trans ?_) (exp_nonneg _)
  rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_nat_mul, exp_le_exp]
  simpa [D] using sqrt_mul_sq_add_le_of_le (d := P.d) h_dim

namespace New.Parameters.IsJetConjugation

/-- Let `V` be a standard space of rank `n` (all signs `+1`, the point the identity matrix), and
let the `σ`-semilinear map `L` conjugate jets by `σ` at the scale `t`, scaling finite translations
by `b`. Then every value of `L ϱ(x) ω(g) (intVacuum V)`, for finite `x` and `g`, has norm at most
`exp (c (q₁ n + 1)²)`. Here `intVacuum V` is the integral multiple of the vacuum and `q₁ = P.q₁ s`
is the order of the root of unity that generates `E P s` over `K = ℚ(√-d)`. The real number
`c = P.constantBound` depends only on `P`: it is the sum of `P.vacuumBoundConst` (the constant in
the bound for the conjugates of the values of the integral vacuum), `2 d + 6` and a nonnegative
term. -/
theorem norm_map_intVacuum_le {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} {V : Space (E P s) n ε} {σ : Gal(ℂ/K P)} {t : ℂ}
    {b : 𝔸f (E P s)} {L : 𝒮 V →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 V}
    (hL : IsJetConjugation V σ t b L) [hV : V.IsStd]
    (x : n → 𝔸f (E P s)) (g : Gf (E P s) n) (y : n → 𝔸 (E P s)) :
    ‖L (V.ϱ (finVec x) (V.ω (1, g) (intVacuum V))) y‖ ≤
      exp (P.constantBound * (P.q₁ s * card n + 1) ^ 2) := by
  -- `L (intVacuum V)` is `a` times a unit vacuum. So `‖a‖²` is its squared norm, which its values
  -- at finite points bound, and the values of unit vacua are bounded by `norm_omega_vac_le`.
  obtain ⟨c, u, h_vac⟩ : ∃ (c : ℂ) (u : unitary (𝔸f (E P s))),
      L V.vacElem = c • V.ω (1, scalarFin n u) V.vacElem := by
    obtain ⟨c, -, u, h_vac, -⟩ := hL.exists_map_schrodingerOp (R := ∅) disjoint_bot_left
    exact ⟨c, u, h_vac⟩
  obtain rfl : ε = 1 := hV.signs_eq_one
  let a : ℂ := σ (P.vacuumScale s ^ card n) * c
  -- `C` is a summand of `P.constantBound`.
  let C : ℕ := P.vacuumBoundConst
  have h_mem : intVacuum V ∈ V.finitePart := V.finitePart.smul_mem _ V.vacElem_mem_finitePart
  have h_image : L (intVacuum V) = a • V.ω (1, scalarFin n u) V.vacElem := by
    simp [a, intVacuum, h_vac, smul_smul]
  have h_value (w : n → 𝔸f (E P s)) :
      ‖L (intVacuum V) (finVec w)‖ ≤ exp (C * P.q₁ s ^ 2) ^ card n := by
    obtain ⟨w', rfl⟩ := hL.scalesTranslations.isUnit.smul_bijective.surjective w
    simpa only [← hL.map_apply_finVec h_mem] using norm_gal_intVacuum_le σ
  have ha : ‖a‖ ≤ exp (C * P.q₁ s ^ 2) ^ card n := by
    have h_norm : ‖V.dataInner (L (intVacuum V)) (L (intVacuum V))‖ ≤
        (exp (C * P.q₁ s ^ 2) ^ card n) ^ 2 := norm_dataInner_self_le h_value
    exact (sq_le_sq₀ (norm_nonneg a) (by positivity)).1 (by simpa [h_image, sq] using h_norm)
  have h_rank : (card n * P.q₁ s ^ 2 : ℝ) ≤ (P.q₁ s * card n + 1) ^ 2 := by
    have h_sq : (card n : ℝ) ≤ card n ^ 2 := mod_cast Nat.le_self_pow two_ne_zero _
    calc (card n * P.q₁ s ^ 2 : ℝ) ≤ (P.q₁ s * card n) ^ 2 := by grw [mul_pow, ← h_sq, mul_comm]
      _ ≤ (P.q₁ s * card n + 1) ^ 2 := by grw [← le_add_of_nonneg_right zero_le_one]
  calc _ = ‖a‖ * ‖V.ω (1, g * scalarFin n u) V.vacElem (y + finVec (b • x))‖ := by
        rw [hL.scalesTranslations.map_rho (omega_mem_finitePart g h_mem),
          hL.scalesTranslations.map_omega g h_mem, h_image]
        simp [norm_multiplierRatio, rep_apply_apply, Heisenberg.norm_eq_one]
    _ ≤ exp (C * P.q₁ s ^ 2) ^ card n * exp ((2 * P.d + 6) * (P.q₁ s * card n + 1) ^ 2) := by
        grw [ha, norm_omega_vac_le]
    _ ≤ exp ((C + (2 * P.d + 6)) * (P.q₁ s * card n + 1) ^ 2) := by
        grw [← exp_nat_mul, ← exp_add, add_mul (C : ℝ), mul_left_comm, h_rank]
    _ ≤ exp (P.constantBound * (P.q₁ s * card n + 1) ^ 2) := by
        gcongr
        -- the remaining summand of `P.constantBound` is nonnegative
        exact le_add_of_nonneg_right (by positivity)

end New.Parameters.IsJetConjugation

end ConjugatesOfJets

/-!
## Archimedean bounds for jets

`New.Space.jetSeries V c f` is the Taylor series of the theta function of `f` at scale `c`.
`New.jet ℂ Q` applies the differential operator `Q(∂)` at `0`.
-/

namespace New

open Matrix Fintype Finset Real MvPolynomial MeasureTheory Space Fock NumberField InfinitePlace
  Seesaw

/-- Let `κ τ h` count the columns of height `h` at the place `τ`. If `κ` fits the ranks `card n` and
`card n'` (`New.FitsRanks`: no column has height strictly between them), then the row lengths
`diagramWeight` of the diagram formed by the columns of height below `card n'`, summed over all
places and the first `card n` rows, add up to the number of boxes of that diagram. -/
lemma FitsRanks.sum_diagramWeight_eq_boxes {n n' Φ : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] [Fintype Φ] {κ : Φ → ℕ → ℕ}
    (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ) :
    ∑ x : Φ × Fin (Fintype.card n), diagramWeight (rankAt fun _ : Φ ↦ n') κ (x.1, x.2) =
      boxes κ (Fintype.card n') := by
  simp only [sum_prod_type, diagramWeight_apply]
  refine sum_congr rfl fun τ _ ↦ ?_
  -- Exchange the sums: a column of height `k` meets the rows `i < k`, and there are `k` of them
  -- in `Fin (card n)` unless `κ τ k = 0`.
  calc ∑ i : Fin (card n), ∑ k ∈ Ioo (i : ℕ) (card n'), κ τ k
    _ = ∑ k ∈ range (card n'), ∑ _i ∈ {i : Fin (card n) | i < k}, κ τ k := sum_comm' (by grind)
    _ = ∑ k ∈ range (card n'), k * κ τ k := by
        refine sum_congr rfl fun k hk ↦ ?_
        have h_height : k ≤ card n ∨ κ τ k = 0 := by grind [FitsRanks]
        simpa [Fin.card_filter_val_lt] using h_height

variable (P : Parameters) {s : ℕ} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
  [DecidableEq n']

/-- `HasConjugateGrowth σ Q T L w A` says that the values of `Q`, conjugated by `σ`, grow at most
exponentially: `‖σ Q(z)‖ ≤ A * exp (w + L R)` whenever `∑ ‖σ z_i‖ ^ 2 ≤ T (2 L + 2) R`. For an
automorphism `σ`, `Q` homogeneous of degree `L`, `T > 0` and `A ≥ 0` it says that `A * exp w` bounds
`T ^ (L / 2) * ‖(σ Q)(y)‖ * exp (-L |y|² / (2 L + 2))` for all `y`: put `σ z = √T y`. -/
def HasConjugateGrowth {ι : Type*} [Fintype ι] (σ : ℂ → ℂ) (Q : MvPolynomial ι ℂ) (T : ℝ) (L : ℕ)
    (w A : ℝ) : Prop :=
  ∀ (z : ι → ℂ) (R : ℝ),
    ∑ i : ι, ‖σ (z i)‖ ^ 2 ≤ T * (2 * L + 2) * R → ‖σ (eval z Q)‖ ≤ A * exp (w + L * R)

/-- Against `normalizedVolume ι`, which is Lebesgue measure on `ι → ℂ` divided by `π ^ card ι`, the
Gaussian `exp (-|y|² / a)` has integral `a ^ card ι`. -/
lemma integral_exp_neg_inv_mul_normalizedVolume {ι : Type} [Fintype ι] [DecidableEq ι] {a : ℝ}
    (ha : 0 < a) :
    ∫ y : ι → ℂ, exp (-a⁻¹ * ∑ i : ι, ‖y i‖ ^ 2) ∂normalizedVolume ι = a ^ card ι := by
  rw [normalizedVolume, integral_smul_nnreal_measure,
    HasGaussianIntegral.integral_exp_eq (by positivity)]
  simp [NNReal.smul_def, mul_pow, pi_ne_zero]

/-- A function on `ι → ℂ` bounded by `C * exp (-|y|² / a)` has integral of norm at most
`C * a ^ card ι` against `normalizedVolume ι`, for `a > 0`. This measure is Lebesgue measure
divided by `π ^ card ι`, so that `exp (-|y|²)` has integral `1`. -/
lemma norm_integral_normalizedVolume_le {ι : Type} [Fintype ι] [DecidableEq ι] {a C : ℝ}
    (ha : 0 < a) {f : (ι → ℂ) → ℂ} (hf : ∀ y : ι → ℂ, ‖f y‖ ≤ C * exp (-a⁻¹ * ∑ i : ι, ‖y i‖ ^ 2)) :
    ‖∫ y : ι → ℂ, f y ∂normalizedVolume ι‖ ≤ C * a ^ card ι := by
  rw [← integral_exp_neg_inv_mul_normalizedVolume ha, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (.const_mul ?_ C) (.of_forall hf)
  -- The Gaussian is integrable because its integral is not zero.
  exact .of_integral_ne_zero ((integral_exp_neg_inv_mul_normalizedVolume ha).trans_ne
    (by positivity))

/-- The vacuum `realVac y` has modulus `exp (-|y|² / 2)`. -/
lemma norm_realVac {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → ℂ) :
    ‖realVac y‖ = exp (-(∑ i : ι, ‖y i‖ ^ 2) / 2) := by
  rw [realVac, star_dotProduct_self_eq_sum, Complex.norm_exp]
  norm_cast

/-- A factor `c` in the scale of the Taylor series can be moved into the differential operator: the
jet along `Q` at scale `c * a` is the jet along `Q (c z)` at scale `a`. Here the jet `jet ℂ Q G` of
a power series `G` along a polynomial `Q` is `Q(∂) G` at `0`, and `V.jetSeries a F` is the Taylor
series at scale `a` of the theta function of `F`, a vector of the space `𝒮 V` on which the Weil
representation acts. -/
lemma Parameters.jet_jetSeries_mul (V : Space (P.E s) (n' × n) (homSigns 1 1)) (c a : ℂ)
    (Q : MvPolynomial (P.Φ s × n' × n) ℂ) (F : 𝒮 V) :
    jet ℂ Q (V.jetSeries (c * a) F) = jet ℂ (aeval (c • X) Q) (V.jetSeries a F) := by
  have h_scale : bind₁ (fun i ↦ (c * a) • X i) Q = bind₁ (fun i ↦ a • X i) (aeval (c • X) Q) := by
    rw [Q.as_sum]
    simp [monomial_eq, ← C_mul', mul_assoc]
  rw [jet_jetSeries_eq_theta, jet_jetSeries_eq_theta, aeval_eq_bind₁, aeval_eq_bind₁, h_scale]

/-- Conjugates of jets as Gaussian integrals, on a space `V` whose signs `homSigns 1 1` are all
`+1`. Suppose that `σ` takes the Taylor series of `F` at scale `P.jetScale s` to that of `F'` at
scale `t`, up to the permutation `placePerm s σ` that `σ` induces on the infinite places `P.Φ s` of
`P.E s`. Then the conjugate of the jet of `F` along `Q` is the integral, for Lebesgue measure
divided by `π` in each complex coordinate, of the values of `F'` at `realVec y` against the vacuum
`realVac y = exp (-|y|² / 2)` and the polynomial `Q`, with conjugated coefficients and permuted
places, evaluated at `t ȳ`. -/
lemma Parameters.map_jet_eq_integral {V : Space (P.E s) (n' × n) (homSigns 1 1)} {σ : Gal(ℂ/P.K)}
    {t : ℂ} {F F' : 𝒮 V} (h_conj : IsJetConjugate σ (placePerm s σ) (P.jetScale s) t F F')
    (Q : MvPolynomial (P.Φ s × n' × n) ℂ) :
    σ (jet ℂ Q (V.jetSeries (P.jetScale s) F)) =
      ∫ y : P.Φ s × n' × n → ℂ,
        eval (t • star y) (rename (Prod.map (placePerm s σ) id) (Q.map (σ : ℂ →+* ℂ))) *
          realVac y * F' (realVec y) ∂normalizedVolume (P.Φ s × n' × n) := by
  set Q' := rename (Prod.map (placePerm s σ) id) (Q.map (σ : ℂ →+* ℂ))
  have h_rename : rename (Prod.map (placePerm s σ).symm id) Q' = Q.map (σ : ℂ →+* ℂ) := by
    simp [Q', Prod.map_comp_map]
  have h_jet : σ (jet ℂ Q (V.jetSeries (P.jetScale s) F)) = jet ℂ Q' (V.jetSeries t F') :=
    calc _ = jet ℂ (Q.map (σ : ℂ →+* ℂ))
            ((V.jetSeries t F').rename (Prod.map (placePerm s σ).symm id)) := by
          rw [← h_conj]
          exact map_jet (σ : ℂ →+* ℂ) _ _
      _ = jet ℂ Q' (V.jetSeries t F') :=
          jet_rename ((placePerm s σ).symm.prodCongr 1).toEmbedding h_rename _
  -- The jet is `θ` of an integrated operator, and the integrands agree monomial by monomial.
  rw [h_jet, jet_jetSeries_eq_theta, theta_integrated]
  congr! 2 with y
  rw [polyVector_apply, Q'.as_sum]
  simp [monomial_eq, ← C_mul', holomorphicCoord_eq, realSigns, pairSign]

/-- Cauchy's estimate for the jets of one finite translate `ϱ(x) ω(g) (intVacuum V)` of the integral
vacuum `intVacuum V` of a standard space `V` (all signs `+1`, the point the identity matrix), at
scale `c * P.jetScale s`. If `0 ≤ A`, `‖σ c‖ ^ 2 / P.bigOmega s ≤ T`, and
`‖σ Q(z)‖ ≤ A * exp (w + L R)` whenever `∑ ‖σ z_i‖ ^ 2 ≤ T (2 L + 2) R`, then the conjugate by `σ`
of the jet along `Q` has norm at most `exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 +
w) * (2 L + 2) ^ card (P.Φ s × n' × n)` times `A`. -/
lemma Parameters.norm_jet_translate_le (V : Space (P.E s) (n' × n) (homSigns 1 1)) [V.IsStd]
    (σ : Gal(ℂ/P.K)) {c : ℂ} {Q : MvPolynomial (P.Φ s × n' × n) ℂ} {L : ℕ} {w A T : ℝ}
    (_hA : 0 ≤ A) (hT : ‖σ c‖ ^ 2 / P.bigOmega s ≤ T) (hQ : HasConjugateGrowth σ Q T L w A)
    (x : n' × n → 𝔸f (P.E s)) (g : Gf (P.E s) (n' × n)) :
    ‖σ (jet ℂ Q (V.jetSeries (c * P.jetScale s) (V.ϱ (finVec x) (V.ω (1, g) (intVacuum V)))))‖ ≤
      exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 + w) *
        (2 * L + 2) ^ card (P.Φ s × n' × n) * A := by
  -- The conjugate jet is a Gaussian integral of a conjugate of `Q` against a bounded function.
  set F : 𝒮 V := V.ϱ (finVec x) (V.ω (1, g) (intVacuum V))
  set M : ℝ := P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2
  have hF : F ∈ V.finitePart := rho_finVec_mem_finitePart x
    (omega_mem_finitePart g (Submodule.smul_mem _ _ vacElem_mem_finitePart))
  -- The `σ`-semilinear map `Λ` conjugates jets, and `Λ F` is bounded by `exp M`.
  obtain ⟨t, b, Λ, hΛ⟩ := exists_isJetConjugation V σ
  let Q' : MvPolynomial (P.Φ s × n' × n) ℂ :=
    rename (Prod.map (placePerm s σ) id) (MvPolynomial.map (σ : ℂ →+* ℂ) (aeval (c • X) Q))
  -- The integrand is bounded by a Gaussian: with `R = |y|² / (2 L + 2)` the growth `exp (L R)` of
  -- the polynomial and the vacuum `exp (-|y|² / 2)` multiply to `exp (-R)`.
  have h_integrand (y : P.Φ s × n' × n → ℂ) :
      ‖eval (t • star y) Q' * realVac y * Λ F (realVec y)‖ ≤
        A * exp (M + w) * exp (-(2 * L + 2 : ℝ)⁻¹ * ∑ i, ‖y i‖ ^ 2) := by
    let e : P.Φ s × n' × n ≃ P.Φ s × n' × n := (placePerm s σ).prodCongr 1
    let z : P.Φ s × n' × n → ℂ := c • σ.symm ∘ (t • star y) ∘ e
    set N : ℝ := ∑ i, ‖y i‖ ^ 2
    have h_eval : eval (t • star y) Q' = σ (eval z Q) := by
      unfold Q'
      rw [Q.as_sum]
      simp [z, e, monomial_eq, ← C_mul']
    have hz : ∑ i, ‖σ (z i)‖ ^ 2 ≤ T * (2 * L + 2) * (N / (2 * L + 2)) :=
      calc ∑ i, ‖σ (z i)‖ ^ 2 = ‖σ c‖ ^ 2 / P.bigOmega s * ∑ i, ‖y (e i)‖ ^ 2 := by
            simp [z, mul_sum, mul_pow, hΛ.norm_scale_sq, div_eq_mul_inv, mul_assoc]
        _ ≤ T * N := by grw [e.sum_comp fun i ↦ ‖y i‖ ^ 2, hT]
        _ = T * (2 * L + 2) * (N / (2 * L + 2)) := by field
    calc ‖eval (t • star y) Q' * realVac y * Λ F (realVec y)‖
      _ ≤ A * exp (w + L * (N / (2 * L + 2))) * exp (-N / 2) * exp M := by
          grw [norm_mul₃_le, hΛ.norm_map_intVacuum_le x g, h_eval, hQ z _ hz, norm_realVac]
      _ = A * exp (M + w) * exp (-(2 * L + 2 : ℝ)⁻¹ * N) := by
          simp only [mul_assoc, ← exp_add]
          congr 2
          field
  calc ‖σ (jet ℂ Q (V.jetSeries (c * P.jetScale s) F))‖
    _ = ‖∫ y : P.Φ s × n' × n → ℂ, eval (t • star y) Q' * realVac y * Λ F (realVec y)
          ∂normalizedVolume (P.Φ s × n' × n)‖ := by
        rw [P.jet_jetSeries_mul, P.map_jet_eq_integral (hΛ.isJetConjugate F hF)]
    _ ≤ A * exp (M + w) * (2 * L + 2) ^ card (P.Φ s × n' × n) :=
        norm_integral_normalizedVolume_le (by positivity) h_integrand
    _ = exp (M + w) * (2 * L + 2) ^ card (P.Φ s × n' × n) * A := by ring

/-- `P.IsVacuumCombination V B f` says that `f = ∑ r x • V.finHeisenbergOp x (intVacuum V)` is a
finite combination of Heisenberg translates of the integral vacuum by finite adelic vectors `x`,
with `∑ ‖σ (r x)‖ ≤ B` for every field automorphism `σ` of `ℂ`. The operator
`V.finHeisenbergOp x` is `V.ϱ (finVec x)` times the root of unity `stdLattice.semichar x`. -/
def Parameters.IsVacuumCombination {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space (P.E s) n ε) (B : ℝ) (f : 𝒮 V) : Prop :=
  ∃ r : (n → 𝔸f (P.E s)) →₀ ℂ, (∀ σ : ℂ ≃+* ℂ, ∑ x ∈ r.support, ‖σ (r x)‖ ≤ B) ∧
    f = ∑ x ∈ r.support, r x • V.finHeisenbergOp x (intVacuum V)

/-- An admissible combination `f = ∑ r x • V.finHeisenbergOp x (intVacuum V)` of size `B` is a
vacuum combination of size `B`. Admissible means that `r` has support in `A`, that each `d * r x` is
integral at the primes not dividing `q`, and, since the argument `True` turns this condition on,
that `∑ ‖σ (r x)‖ ≤ B` for every automorphism `σ` of `ℂ`. Only the last condition is kept. -/
lemma Parameters.isVacuumCombination_of_isAdmissibleCombination {n : Type*} [Fintype n]
    [DecidableEq n] {ε : n → ℤˣ} {V : Space (P.E s) n ε} {A : Set (n → 𝔸f (P.E s))} {q d : ℕ}
    {B : ℝ} {f : 𝒮 V}
    (hf : IsAdmissibleCombination (fun x : n → 𝔸f (P.E s) ↦ V.finHeisenbergOp x (intVacuum V)) A q d
      True B f) :
    P.IsVacuumCombination V B f :=
  let ⟨r, hr, h_expand⟩ := hf
  ⟨r, hr.sum_norm_le trivial, h_expand⟩

/-- A single Heisenberg translate `V.finHeisenbergOp x (intVacuum V)` of the integral vacuum is a
vacuum combination with coefficient bound `1`. -/
lemma Parameters.isVacuumCombination_finHeisenbergOp {n : Type*} [Fintype n] [DecidableEq n]
    {ε : n → ℤˣ} (V : Space (P.E s) n ε) (x : n → 𝔸f (P.E s)) :
    P.IsVacuumCombination V 1 (V.finHeisenbergOp x (intVacuum V)) :=
  ⟨.single x 1, by simp, by simp⟩

/-- The factor in the size bounds for the jets of a combination of translates of the integral vacuum
whose coefficients have total size `B`, for a growth rate `L` and an extra exponent `w`. It equals
`B * exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2) * exp w` times
`(2 L + 2) ^ card (P.Φ s × n' × n)`. -/
noncomputable def Parameters.jetSizeBound (s : ℕ) (n n' : Type*) [Fintype n] [Fintype n'] (B : ℝ)
    (L : ℕ) (w : ℝ) : ℝ :=
  B * exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 +
    card (P.Φ s × n' × n) * log (2 * L + 2) + w)

omit [DecidableEq n] [DecidableEq n'] in
/-- The factor `P.jetSizeBound s n n' B L w` in closed form: it is `B * (exp (P.constantBound *
(P.q₁ s * card (n' × n) + 1) ^ 2 + w) * (2 * L + 2) ^ card (P.Φ s × n' × n))`. -/
lemma Parameters.jetSizeBound_eq (B : ℝ) (L : ℕ) (w : ℝ) :
    P.jetSizeBound s n n' B L w =
      B * (exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 + w) *
        (2 * L + 2) ^ card (P.Φ s × n' × n)) := by
  simp only [jetSizeBound, exp_add, exp_nat_mul, exp_log (show 0 < (2 * L + 2 : ℝ) by positivity)]
  ring

/-- Let `a` and `b` be automorphic characters of the norm-one adeles that have a weight: on points
`u` with integral finite part, `a u = ∏ u_v ^ ea v * ∏ ψ w (u mod w)`, over the infinite places `v`
and the finite places `w`, and the same for `b` with `eb` and `ψ'`. Then the conjugates over `P.K`
of the value `a(det h) b(det g)⁻¹` of `pairChar a b` at finite points `g` and `h` have norm one. -/
lemma Parameters.norm_map_pairChar {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [AutChar.HasWeight b eb ψ']
    (σ : Gal(ℂ/P.K)) (g : Gf (P.E s) n) (h : Gf (P.E s) n') :
    ‖σ (pairChar a b (((1, g), (1, h)) : G (P.E s) 1 × G (P.E s) 1))‖ = 1 := by
  simp [pairChar_apply, AutChar.HasWeight.norm_map_eq_one, funext_iff]

/-- Size of jets. Let `f = ∑ r x • (translate by x of the integral vacuum)` be a finite combination,
on the space of maps between the standard hermitian spaces of ranks `n` and `n'` over `P.E s`, with
`∑ ‖τ (r x)‖ ≤ B` for every automorphism `τ` of `ℂ`. Move it by the points `g` and `h` of the finite
adelic unitary groups under the Weil representation `pairWeil` of the dual pair, twisted by
automorphic characters `a` and `b`, and take the Taylor series of its theta function at scale
`c * P.jetScale s`. The jet along `Q` is `Q(∂)` of this series at `0`. If `0 ≤ A`,
`‖σ c‖ ^ 2 / P.bigOmega s ≤ T`, and `‖σ Q(z)‖ ≤ A * exp (w + L R)` whenever
`∑ ‖σ z_i‖ ^ 2 ≤ T (2 L + 2) R`, then the conjugate by `σ` of the jet has norm at most
`P.jetSizeBound s n n' B L w * A`. -/
lemma Parameters.norm_jet_le_of_isVacuumCombination
    {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ']
    {B : ℝ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    (hf : P.IsVacuumCombination ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) B f)
    {σ : ℂ ≃+* ℂ} {c : ℂ} (g : Gf (P.E s) n) (h : Gf (P.E s) n')
    {Q : MvPolynomial (P.Φ s × n' × n) ℂ} {L : ℕ} {w A T : ℝ}
    (hA : 0 ≤ A) (hT : ‖σ c‖ ^ 2 / P.bigOmega s ≤ T) (hQ : HasConjugateGrowth σ Q T L w A) :
    ‖σ (jet ℂ Q (jetSeries ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) (c * P.jetScale s)
        (pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b ((1, g), 1, h) f)))‖ ≤
      P.jetSizeBound s n n' B L w * A := by
  -- Expand `f` as a sum of translates of the integral vacuum and bound each one, replacing `σ` by
  -- an automorphism `σ'` over `P.K` that gives the same norms.
  obtain ⟨σ', hσ'⟩ := P.exists_algEquiv_norm_eq σ
  obtain ⟨r, h_size, rfl⟩ := hf
  set V : Space (P.E s) (n' × n) (homSigns 1 1) := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
  set p : G (P.E s) (1 : n → ℤˣ) × G (P.E s) (1 : n' → ℤˣ) := ((1, g), 1, h) with hp
  set W : 𝒮 V →L[ℂ] 𝒮 V := pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b p with hW
  let C : ℝ := exp (P.constantBound * (P.q₁ s * card (n' × n) + 1) ^ 2 + w) *
    (2 * L + 2) ^ card (P.Φ s × n' × n)
  have hT' : ‖σ' c‖ ^ 2 / P.bigOmega s ≤ T := by rwa [← hσ' c]
  have hQ' : HasConjugateGrowth σ' Q T L w A := by simpa only [HasConjugateGrowth, hσ'] using hQ
  have h_term (x : n' × n → 𝔸f (P.E s)) :
      ‖σ (jet ℂ Q (V.jetSeries (c * P.jetScale s) (W (V.finHeisenbergOp x (intVacuum V)))))‖ ≤
        C * A := by
    -- `W` is a scalar times `ω` at a finite point `k`, and `ω(k)` moves past the translation.
    -- The conjugates of the scalars have norm one.
    let k : Gf (P.E s) (n' × n) := (G.onHom p).2
    obtain ⟨ζ, hζ, h_fin⟩ := V.exists_isOfFinOrder_finHeisenbergOp_eq_smul_rho (k.val.val *ᵥ x)
    have h_move : W (V.finHeisenbergOp x (intVacuum V)) =
        (pairChar a b p * ζ) • V.ϱ (finVec (k.val.val *ᵥ x)) (V.ω (1, k) (intVacuum V)) := by
      rw [hW, pairWeil_apply, hp, G.onHom_fin, omega_finHeisenbergOp, h_fin, mul_smul]
      rfl
    have h_unit : ‖σ' (pairChar a b p * ζ)‖ = 1 := by
      rw [map_mul, norm_mul, P.norm_map_pairChar σ' g h, one_mul]
      exact (MonoidHom.isOfFinOrder (σ' : ℂ →* ℂ) hζ).norm_eq_one
    rw [hσ', h_move, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul, h_unit, one_mul]
    exact P.norm_jet_translate_le V σ' hA hT' hQ' _ k
  calc _ = ‖∑ x ∈ r.support, σ (r x) *
          σ (jet ℂ Q (V.jetSeries (c * P.jetScale s)
            (W (V.finHeisenbergOp x (intVacuum V)))))‖ := by
        simp only [map_sum, map_smul, smul_eq_mul, map_mul]
    _ ≤ ∑ x ∈ r.support, ‖σ (r x)‖ * (C * A) :=
        norm_sum_le_of_le _ fun x _ ↦ by grw [norm_mul, h_term]
    _ ≤ B * (C * A) := by grw [← sum_mul, h_size σ]
    _ = P.jetSizeBound s n n' B L w * A := by rw [jetSizeBound_eq, mul_assoc B]

/-- Let `L > 0`, `u` and `R` be real numbers, and let `(τ, i)` run over `Φ × I` for a finite type
`Φ` and a finite set `I` of natural numbers. If the nonnegative numbers `ρ τ i` have sum at most
`exp u * (2 L + 2) * R`, then for all exponents `l (τ, i) : ℕ` the square root of the monomial
`∏ ρ ^ l` is at most `exp (w + L R)`, where `2 w = ∑ (l / L + log l! + l * u)`. -/
lemma sqrt_prod_pow_le_exp {Φ : Type*} [Fintype Φ] (I : Finset ℕ) (ρ : Φ → ℕ → NNReal)
    (l : Φ × ℕ → ℕ) {L u R : ℝ} (hL : 0 < L)
    (h_sum : ∑ τ : Φ, ∑ i ∈ I, (ρ τ i : ℝ) ≤ exp u * (2 * L + 2) * R) :
    √(∏ τ : Φ, ∏ i ∈ I, (ρ τ i : ℝ) ^ l (τ, i)) ≤
      exp ((∑ τ : Φ, ∑ i ∈ I, (l (τ, i) / L + log (l (τ, i)).factorial + l (τ, i) * u)) / 2 +
        L * R) := by
  -- Bound `ρ ^ l` by `l! exp (l v + ρ exp (-v))` with `v = u + 1 / L`. The terms `ρ exp (-v)` add
  -- up to at most `(2 L + 2) R / (1 / L + 1) = 2 L R`, as `exp (1 / L) ≥ 1 / L + 1`.
  set S : ℝ := ∑ τ : Φ, ∑ i ∈ I, (ρ τ i : ℝ) with hS
  have h_tail : S / exp (u + L⁻¹) ≤ 2 * (L * R) :=
    calc _ ≤ exp u * (2 * L + 2) * R / (exp u * (L⁻¹ + 1)) := by
          grw [exp_add, ← add_one_le_exp L⁻¹, h_sum]
      _ = 2 * (L * R) := by field
  set w : ℝ := ∑ τ : Φ, ∑ i ∈ I, (l (τ, i) / L + log (l (τ, i)).factorial + l (τ, i) * u) with hw
  have h_prod : ∏ τ : Φ, ∏ i ∈ I, (ρ τ i : ℝ) ^ l (τ, i) ≤ exp (w + S / exp (u + L⁻¹)) :=
    calc _ ≤ ∏ τ : Φ, ∏ i ∈ I,
            exp (log (l (τ, i)).factorial + l (τ, i) * (u + L⁻¹) + ρ τ i / exp (u + L⁻¹)) := by
          gcongr with τ _ i _
          exact pow_le_exp_log_factorial_add _ _ _
      _ = exp (w + S / exp (u + L⁻¹)) := by
          simp only [hw, hS, ← exp_sum, sum_div, ← sum_add_distrib]
          congr! 3
          ring
  grw [h_prod, h_tail, ← exp_half, add_div, mul_div_cancel_left₀ _ two_ne_zero]

/-- The exponent `∑ (l / L + log l! + l * u) / 2` in the growth bound for Schur matrices. Here
`κ τ h` counts the columns of height `h` at the place `τ`, and `l` runs over the lengths of the
first `card n` rows, at all places, of the diagram formed by the columns of height below
`card n'`. The bound `rankAt (fun _ ↦ n')` is `card n'` at every place, so the length of row `i` at
`τ`, a value of `diagramWeight`, is the sum of `κ τ h` over `i < h < card n'`. -/
noncomputable def schurGrowthExponent (n n' : Type) [Fintype n] [Fintype n'] {Φ : Type} [Fintype Φ]
    (κ : Φ → ℕ → ℕ) (L : ℕ) (u : ℝ) : ℝ :=
  (∑ τ : Φ, ∑ i ∈ range (card n),
    (diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i) / L +
      log (diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i)).factorial +
      diagramWeight (rankAt fun _ : Φ ↦ n') κ (τ, i) * u)) / 2

/-- Growth of the matrix coefficients `z ↦ y ⬝ᵥ schur κ z *ᵥ ξ` of the Schur matrix of a lift weight
`κ`. If the conjugate by `σ` of the covector `y` has dual norm at most one for the Gram norm
`√(weylNormSq ·)`, the conjugated values are at most that norm of the conjugate of `ξ` times
`exp (w + L R)` whenever `∑ ‖σ z_i‖ ^ 2 ≤ exp u * (2 L + 2) * R`, where
`w = schurGrowthExponent n n' κ L u` is half the sum of `l / L + log l! + l * u` over the row
lengths `l`. Here `κ τ h` counts the columns of height `h` at the place `τ`, and
`IsLiftWeight n n' κ eb e` says that `card n < card n'`, that no column has height strictly between
these ranks, and that `e τ = eb τ + κ τ (card n)`. -/
lemma Parameters.hasConjugateGrowth_schurCoeffPoly {κ : P.Φ s → ℕ → ℕ} {eb e : P.Φ s → ℤ}
    (hκ : IsLiftWeight n n' κ eb e) {σ : ℂ ≃+* ℂ} {y : WeylIndex n' κ → ℂ}
    (hy : ∀ η : WeylIndex n' κ → ℂ, ‖σ (y ⬝ᵥ η)‖ ≤ √(weylNormSq (σ ∘ η)))
    (ξ : WeylIndex n κ → ℂ) (L : ℕ+) (u : ℝ) :
    HasConjugateGrowth σ (schurCoeffPoly y ξ) (exp u) L (schurGrowthExponent n n' κ L u)
      √(weylNormSq (σ ∘ ξ)) := by
  intro z R hz
  have h_fits : FitsRanks (fun _ : P.Φ s ↦ n) (fun _ : P.Φ s ↦ n') κ := hκ.1
  set l : P.Φ s × ℕ →₀ ℕ := diagramWeight (rankAt fun _ : P.Φ s ↦ n') κ
  let Z : P.Φ s → Matrix n' n ℂ := fun τ ↦ of fun j i ↦ z (τ, j, i)
  -- The Schur matrix of `σ z` has squared norm at most `∏ ρ ^ l` with `∑ ρ ≤ ∑ ‖σ (z i)‖ ^ 2`.
  obtain ⟨ρ, h_row, h_op⟩ : ∃ ρ : P.Φ s → ℕ → NNReal,
      (∀ τ : P.Φ s, ∑ i ∈ range (card n), (ρ τ i : ℝ) ≤ ∑ j : n', ∑ i : n, ‖σ (z (τ, j, i))‖ ^ 2) ∧
      ∀ η : WeylIndex n κ → ℂ, weylNormSq (schur κ (fun τ ↦ (Z τ).map σ) *ᵥ η) ≤
        (∏ τ : P.Φ s, ∏ i ∈ range (card n), (ρ τ i : ℝ) ^ l (τ, i)) * weylNormSq η := by
    simpa [Z] using weylNormSq_schur_le h_fits fun τ ↦ (Z τ).map σ
  have h_sum : ∑ τ : P.Φ s, ∑ i ∈ range (card n), (ρ τ i : ℝ) ≤ exp u * (2 * L + 2) * R :=
    (Finset.sum_le_sum fun τ _ ↦ h_row τ).trans (by simpa [sum_prod_type] using hz)
  have h_map : σ ∘ (schur κ Z *ᵥ ξ) = schur κ (fun τ ↦ (Z τ).map σ) *ᵥ (σ ∘ ξ) := by
    rw [schur_map h_fits]
    exact funext ((σ : ℂ →+* ℂ).map_mulVec _ ξ)
  calc ‖σ (eval z (schurCoeffPoly y ξ))‖
    _ ≤ √(weylNormSq (schur κ (fun τ ↦ (Z τ).map σ) *ᵥ (σ ∘ ξ))) := by
        grw [eval_schurCoeffPoly hκ, hy, h_map]
    _ ≤ √(weylNormSq (σ ∘ ξ)) * exp (schurGrowthExponent n n' κ L u + L * R) := by
        grw [h_op, sqrt_mul (by positivity),
          sqrt_prod_pow_le_exp _ ρ l (Nat.cast_pos.2 L.pos) h_sum, mul_comm, schurGrowthExponent]

/-- Size of Schur jets. Let `f = ∑ r x • (translate by x of the integral vacuum)` be a finite
combination with `∑ ‖τ (r x)‖ ≤ B` for every automorphism `τ` of `ℂ`. It lies in the space `𝒮` of
the Weil representation `pairWeil` of the dual pair of the standard hermitian spaces `stdSpace`
(form and point the identity matrix) of ranks `n` and `n'` over `E = P.E s`. This representation is
twisted by automorphic characters `a` and `b` of weights `ea`, `eb` (an exponent for each infinite
place) and tame parts `ψ`, `ψ'` (a character of each residue field). Move `f` by the points `g` and
`h` of the finite adelic unitary groups `Gf`, and let `F` be the Taylor series of its theta function
at scale `c * P.jetScale s`, where `P.jetScale s = P.periodFactor s * √(2π / √d) / Ω₀` is a nonzero
number and `Ω₀` is the period of `K = ℚ(√-d)`. Let `κ` be a lift weight and `t = ‖σ c‖ ^ 2 / Ω`,
where `Ω = P.bigOmega s = exp (γ - Re L'/L(1, χ_K)) * 2π / rd_E`, with `γ` Euler's constant, `χ_K`
the quadratic character of `K` and `rd_E` the root discriminant of `E`.

Let `schurJet κ F` be the matrix whose entries are `Q(∂) F` at `0`, for `Q` the polynomial entries
of the Schur matrix `schur κ z`. For every positive integer `L`, it multiplies the Gram norm
`√(weylNormSq ·)` of the conjugate of `ξ` by at most `P.jetSizeBound s n n' B L w`, where
`w = schurGrowthExponent n n' κ L (log t)` is half the sum of `l / L + log l! + l * log t` over the
row lengths `l`. This factor is `B * exp w` times `(2 L + 2) ^ card (P.Φ s × n' × n)` times a
constant that depends only on `P`, `s` and the ranks (`jetSizeBound_eq`). A lift weight
(`IsLiftWeight`) has `card n < card n'`, no column of height strictly between the ranks, and
determinant exponent `e τ = eb τ + κ τ (card n)`. -/
lemma Parameters.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
    {ea eb : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ']
    {B : ℝ} {f : 𝒮 ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n'))}
    (hf : P.IsVacuumCombination ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) B f)
    {σ : ℂ ≃+* ℂ} {c : ℂ} (g : Gf (P.E s) n) (h : Gf (P.E s) n') (L : ℕ+)
    {κ : P.Φ s → ℕ → ℕ} {e : P.Φ s → ℤ} (hκ : IsLiftWeight n n' κ eb e) (ξ : WeylIndex n κ → ℂ) :
    √(weylNormSq (σ ∘ (schurJet κ
        (jetSeries ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) (c * P.jetScale s)
          (pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b ((1, g), 1, h) f)) *ᵥ ξ))) ≤
      P.jetSizeBound s n n' B L (schurGrowthExponent n n' κ L (log (‖σ c‖ ^ 2 / P.bigOmega s))) *
        √(weylNormSq (σ ∘ ξ)) := by
  -- By duality, apply the bound for jets to the polynomials `schurCoeffPoly y ξ`, where the
  -- conjugate of the covector `y` has norm at most one.
  refine sqrt_weylNormSq_le_of_dual σ fun y hy ↦ ?_
  rw [dotProduct_schurJet_mulVec]
  exact P.norm_jet_le_of_isVacuumCombination hf g h (sqrt_nonneg _) (le_exp_log _)
    (P.hasConjugateGrowth_schurCoeffPoly hκ hy ξ L _)

end New

end GrhPort7

-- New.OneLift.HeckeValues.CharacterLift
section GrhPort8

/-!
# The lift of a character from U(1): kernel, descent and Galois conjugates

Let `χ` be a character of `U(1)` over the adeles. Its lift is the algebraic form `φ` on the standard
definite space `V` of rank `card n` that is the sum, over the classes of `U(1)` at the level of
the chosen places, of the theta kernel formed with `χ` and the block datum. It is a multiple of the
theta lift of the constant function `1`. This file defines `φ`, computes its inner products through
the descent from `V` to the line, and shows that a Galois conjugate of `φ` is, up to simple factors,
the lift of the conjugate character.

## Main definitions and results

* `New.LValueData`: the chosen places and the places of the twist, the row lengths `rowLength τ`
  and the character `u1Char` of `U(1)`. `New.LValueData.descentPair` is the descent datum
  (`New.DescentPair`) whose source `W` is the definite line and whose weight has one row of length
  `rowLength τ` at `τ`.
* `New.LValueData.kernelForm`: the theta kernel at a finite point `g` of `U(1)`, as a form on `V`;
  the lift `New.LValueData.trivialLift` is its class sum over `U(1)`.
* `New.LValueData.theta_pairThetaKernel_omega_fockDatum`: the pairings of the kernel with vectors of
  the weight are theta values of Fock vectors.
* `New.LValueData.normalizedDescent_eq_inner_kernelForm`, `New.LValueData.inner_trivialLift`: the
  descent `New.DescentPair.normalizedDescent` of a form is its inner product with the kernel, so the
  inner product with the lift is the class sum of the descent.
* `New.DescentPair.heckePolyOnForms_liftHeckeRoot_eq_zero`: the Hecke polynomial
  `New.DescentPair.heckePolyOnForms`, evaluated at the number `New.DescentPair.liftHeckeRoot`,
  annihilates every form with the Hecke polynomials of a lift
  (`New.DescentPair.HasLiftHeckePolynomial`).
* `New.LValueData.map_trivialLift`: the Galois conjugates of the lift.

Notions from other files:

* `New.DescentPair`: a descent datum, that is places, a hermitian space `W` of rank less than
  `card n`, two weights and a character; `New.DescentPair.FormV` is the space of algebraic forms on
  `V` of its weight and level, and `New.DescentPair.blockDatum` is the block datum on `Hom(W, V)`
  times the vacuum.
* `Gf E n`, `stdLevel E n`: the finite adelic points of the unitary group of `V` and their integral
  subgroup; `levelOf w H` is the level of elements of `stdLevel` that reduce into `H` at the places
  `w`.
* `classSum Γ K f`: the weighted sum of `f` over `Γ \ G / K`; `stdClassSum` takes `Γ` rational.
* `schurJet κ`: the jets of a power series along the Schur matrix of the weight `κ`.

## Relation to the literature

Known; see `Lib.SiegelWeil.RallisInner.SharpData` for sources.

The sections "The lift and the descent" and "The parameter of the line and a Hecke operator" set
up, for the data `New.LValueData`, steps of the known expression of critical Hecke L-values of CM
fields as squared norms of theta lifts from U(1).
-/

noncomputable section

namespace New

open NumberField (InfinitePlace)

/-!
## The lift and the descent

The lemmas `New.LevelPlaces.LevelForm.inner_eq_petersson` and
`New.LValueData.hookNumber_eq_prod_factorial` give constants in the norm of the lift.
-/

section CharacterLift

open «GL» MvPolynomial Matrix Fintype Space Exchange Rows DescentPair

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- On a standard space `V` with signs `s`, let `l` be twice the Harish-Chandra parameter of the
weight `(κ, e)`. Let the residue group `H` be a group of families of invertible matrices over the
residue fields at the places `placeAt i`, for `i` in the index set `ChosenIndex ⊕ TwistIndex` of
the chosen places and the places of the twist; the level `levelOf S.placeAt H` is the group of
elements of `stdLevel E n`, the stabilizer of the standard lattice in the finite adelic unitary
group, that reduce into `H`. Let `φ`, `φ'` be algebraic forms of weight `(κ, e)` on which the level
acts by `χ`. Their inner product is the weighted sum, over the double cosets of the rational points
and the level, of the Gram pairings of their values. It equals the index of the level in
`stdLevel E n`, times the dimension `card (WeylIndex n κ)` of the weight, times the Petersson
product of `ofAlgForm l s φ` and `ofAlgForm l s φ'`, the functions on the adelic unitary group that
belong to the forms. -/
lemma LevelPlaces.LevelForm.inner_eq_petersson {s : n → ℤˣ} (V : Space E n s)
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {l : NumberField.InfinitePlace E → n → ℤ} [V.IsStd] (h_param : IsHCParam κ e l)
    {S : LevelPlaces E}
    {H : Subgroup ((i : S.ChosenIndex ⊕ S.TwistIndex) → GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
    (φ φ' : S.LevelForm H χ κ e) :
    inner ℂ φ φ' =
      (levelOf S.placeAt H).relIndex (stdLevel E n) * card (WeylIndex n κ) *
        V.petersson (ofAlgForm l s φ.val) (ofAlgForm l s φ'.val) := by
  -- The inner product is the class sum of the Gram pairings at the level; the character factors
  -- through a finite group.
  rw [show inner ℂ φ φ' = classSum stdRatPoints (levelOf S.placeAt H)
      fun g : Gf E n ↦ gramForm (φ.val.val g) (φ'.val.val g) from
    innerAt_eq_stdClassSum (RingEquiv.refl ℂ) φ φ']
  exact V.classSum_gramForm_eq_mul_petersson h_param _ (χ.comp (levelOf.reduction S.placeAt H))
    (fun _ ↦ χ.isOfFinOrder (isMulTorsion_of_finite _)) φ.prop φ'.prop

variable [WeilData E]

/-- The one-point type `Unit` embeds in every non-empty type. -/
lemma nonempty_unit_embedding {α : Type} [h : Nonempty α] : Nonempty (Unit ↪ α) :=
  h.map Function.Embedding.punit

/-- For non-empty `n`, an arbitrary embedding of the one-point type `Unit` into `n`, that is, an
arbitrary index. -/
def arbitraryIndexEmbedding [h : Nonempty n] : Unit ↪ n := (nonempty_unit_embedding (h := h)).some

/-! ### The data and the theta kernel -/

variable (E n) in
/-- Data for a lift from `U(1)` to the definite unitary group of rank `card n > 1`: two finite
families of finite places (`New.LevelPlaces`), the chosen places, which give the level, and the
places of the twist; row lengths `rowLength τ`; and a character of weight
`-(rowLength τ + ⌊card n / 2⌋)` whose tame part is trivial off these places. -/
structure LValueData extends LevelPlaces E where
  /-- The length of the one row of the weight at `τ`; it is the order of the derivatives taken. -/
  rowLength : NumberField.InfinitePlace E → ℕ
  /-- The character of `U(1)` over the adeles that enters the lift. -/
  u1Char : AutChar E
  /-- The tame part of `u1Char`: a character of the residue field at each finite place. -/
  tamePart : (w : FinPlace E) → MulChar (ResField w) ℂ
  /-- `u1Char` has weight `-(rowLength τ + ⌊card n / 2⌋)` at `τ` and tame part `tamePart`. -/
  hasWeight : u1Char.HasWeight (fun τ : NumberField.InfinitePlace E ↦
    -(rowLength τ + card n / 2 : ℕ)) tamePart
  /-- The rank `card n` is at least `2`. -/
  one_lt_card : 1 < card n
  /-- The tame part is trivial off `toLevelPlaces.places`, the places of the two families. -/
  unramified : ∀ w ∉ toLevelPlaces.places, tamePart w = 1

namespace LValueData

section Definitions

variable (X : LValueData E n)

/-- The descent datum (`New.DescentPair`) attached to `X`: the source `W` is the standard definite
line, and the weight has one row of length `rowLength τ` at each `τ`. -/
abbrev descentPair : DescentPair E Unit n :=
  DescentPair.mk X.toLevelPlaces (signs := 1) (W := stdSpace E Unit)
    (incl := arbitraryIndexEmbedding (h := card_pos_iff.1 X.one_lt_card.le)) (numbering := 0)
    (colsPlus := fun τ ↦ Pi.single 1 (X.rowLength τ)) (colsMinus := 0) (u1Char := X.u1Char)
    (weight := fun τ ↦ -(X.rowLength τ + card n / 2 : ℕ)) (tamePart := X.tamePart)
      (hasWeight := X.hasWeight)
    (tame_eq_one := X.unramified) (rank_lt := X.one_lt_card)

section

omit [WeilData E]

omit [DecidableEq n] in
/-- At the place `τ` the weight `colsPlus` of `X.descentPair` has `rowLength τ` columns of height
one and no column of any other height. -/
lemma descentPair_colsPlus_apply (τ : NumberField.InfinitePlace E) (k : ℕ) :
    X.descentPair.colsPlus τ k = if k = 1 then X.rowLength τ else 0 :=
      Pi.single_apply 1 (X.rowLength τ) k

/-- The vector of derivatives, for the one-row weight of `X` and with variables scaled by `c`, of
the theta function of the datum `ω(g, h) f`, for a finite point `(g, h)` of `U(1) × U(n)`. -/
def kernelValue (c : ℂ) (f : 𝒮 (X.descentPair.W.hom (stdSpace E n))) (g : Gf E Unit) (h : Gf E n) :
    WeylIndexFamily (fun _ : NumberField.InfinitePlace E ↦ n) X.descentPair.columnCount → ℂ :=
  schurJet X.descentPair.columnCount (jetSeries (X.descentPair.W.hom (stdSpace E n)) c
    (X.descentPair.pairThetaKernel.ω ((1, g), 1, h) f)) *ᵥ 1

omit [DecidableEq n] in
/-- The weight `X.descentPair.columnCount` with exponent `0` in rank `1` goes up to rank `card n`
along the exponent `-rowLength τ` (`New.IsLiftWeight`): it has no column of height strictly between
`1` and `card n`, `1 < card n`, and its `rowLength τ` columns of height `1` make up the difference
of the two exponents. -/
lemma isLiftWeight : IsLiftWeight Unit n X.descentPair.columnCount (-X.rowLength ·) 0 := by
  have h_one_lt : 1 < card n := X.one_lt_card
  refine ⟨?_, by simpa using h_one_lt, ?_⟩
  · simp_all [FitsRanks, le_of_lt, ne_of_gt]
  · simp [funext_iff, DescentPair.columnCount, mixedWeight]

/-- The character `X.descentPair.charW`, the power of the splitting character of the Weil
representation whose exponent is the number of negative signs of the source, has trivial tame part
and weight `X.descentPair.detExp`, the exponent of the determinant in the weight on `V`. The source
is definite and the weight has no `colsMinus`, so both exponents are `0`. -/
instance charW_hasWeight : X.descentPair.charW.HasWeight X.descentPair.detExp 1 :=
  (WeilData.hasWeight_upsilonU1_pow _).of_weight_eq (by simp [funext_iff])

/-- The character `X.descentPair.charV`, which is `X.u1Char` times the power `⌊card n / 2⌋` of
`WeilData.upsilonU1`, has weight `-rowLength τ` at each infinite place `τ` and tame part
`X.tamePart`. -/
instance charV_hasWeight : X.descentPair.charV.HasWeight (-X.rowLength ·) X.tamePart :=
  X.hasWeight.hasWeight_rankTwist.of_weight_eq (by simp)

/-- The theta kernel `New.thetaKernel` between the standard spaces of ranks `1` and `card n`, for
the weight and the characters of `X`, with derivatives scaled by `1`. As a `New.Kernel` it is an
action of the finite points of both groups on Schwartz functions, with a jet map to vectors of the
weight, of exponent `0` in rank `1` and `detExp` in rank `card n`. The subgroup `⊤` is the level
at which its lifts would integrate. -/
abbrev liftKernel :
    Kernel Unit n X.descentPair.columnCount 0 X.descentPair.detExp ⊤
      ↥((stdSpace E Unit).hom (stdSpace E n)).finitePart :=
  thetaKernel X.isLiftWeight 1 X.charW_hasWeight X.charV_hasWeight ⊤

omit [DecidableEq n] in
/-- Every point `x` of the archimedean unitary group `GInf E X.descentPair.signs` of the definite
line acts trivially: `conjWeylRep` of the weight `X.descentPair.columnCount` with exponent `0` sends
`x` to `1`. -/
@[simp]
lemma conjWeylRep_eq_one (x : GInf E X.descentPair.signs) :
    conjWeylRep X.descentPair.columnCount 0 x = 1 := by
  simp_all [conjWeylRep, schur_eq_one, weylRep]

end

/-! ### The kernel as a form on `V`, and the lift -/

/-- For a finite point `g` of `U(1)`, the function `h ↦ X.kernelValue 1 f g h` as an algebraic
form on the standard space `V` of rank `card n`. Here `f = X.descentPair.blockDatum` is the block
datum at the places of `X` times the vacuum. -/
def kernelForm (g : Gf E Unit) : X.descentPair.FormV :=
  -- The level acts through its character, by the law `DescentPair.omega_blockDatum_eq_smul`; so the
  -- function is smooth.
  have h_level (k : X.descentPair.levelGroup) :
      rightRegular ℂ (Gf E n) _ k.1 (X.kernelValue 1 X.descentPair.blockDatum g) =
        X.descentPair.residueLevelChar.comp (levelOf.reduction ..) k •
          X.kernelValue 1 X.descentPair.blockDatum g := by
    ext h' i
    have h_omega : X.descentPair.pairThetaKernel.ω ((1, 1), 1, k.val) X.descentPair.blockDatum.val =
        X.descentPair.residueLevelChar.comp (levelOf.reduction ..) k •
          X.descentPair.blockDatum.val := by
      simpa using X.descentPair.omega_blockDatum_eq_smul 1 ⟨k, levelOf_le_stdLevel k.2⟩
        (levelOf.reduction _ _ k) (by simp [levelOf.reduction]; rfl)
    -- The jets are linear in the datum, and `ω` is multiplicative.
    simpa [kernelValue, rep_apply_apply, smul_mulVec] using
      congr_fun (congr_fun (congr_arg (X.kernelValue 1 · g) h_omega) h') i
  -- Equivariance under the rational points of `V` is that of the theta kernel.
  ⟨⟨X.kernelValue 1 X.descentPair.blockDatum g,
    mem_smoothFunctions_of_eigen _ isOpen_levelOf h_level,
      fun γ h ↦ by simpa [Kernel.omega_omega] using!
        X.liftKernel.equivariant 1 γ (X.liftKernel.ω (g, h) X.descentPair.blockDatum) 1⟩,
    fun k ↦ Subtype.ext (h_level k)⟩

/-- The principal level of the finite adelic U(1) at the places `chosenPlace`: integral elements
that reduce to 1 at each of these places. -/
abbrev chosenLevel : Subgroup (Gf E Unit) := levelOf (n := Unit) X.chosenPlace ⊥

/-- The lift of the character of `X`: the class sum of the kernel `New.LValueData.kernelForm` over
`U(1)` at the principal level at the chosen places. It is a multiple of the theta lift of the
constant function `1`. -/
def trivialLift : X.descentPair.FormV := stdClassSum X.chosenLevel X.kernelForm

end Definitions

/-- Let `X` be data for a lift from `U(1)`. The theta kernel `X.kernelForm` is a function from the
finite adelic points `g` of `U(1)` to algebraic forms on the definite space of rank `card n`. It is
invariant under rational points on the left and, on the right, under `X.chosenLevel`, the integral
points that reduce to `1` at the places `X.chosenPlace`, one of the two finite families of places
in `X`. -/
lemma kernelForm_invariant (X : LValueData E n) :
    stdRatPoints.FixesLeft X.kernelForm ∧ X.chosenLevel ≤ rightStabilizer X.kernelForm := by
  constructor
  · -- Left invariance is the equivariance of the theta kernel; `U(1)` acts trivially on the weight.
    rintro _ ⟨γ, hγ⟩ g
    refine Subtype.ext (Subtype.ext (funext fun h ↦ ?_))
    simpa [kernelForm, hγ, weightRep, Kernel.omega_omega] using!
      X.liftKernel.equivariant γ 1 (X.liftKernel.ω (g, h) X.descentPair.blockDatum) 1
  · -- By `omega_blockDatum_eq_smul` at `(k, 1)`, `k` multiplies `blockDatum` by a character of its
    -- reduction at the places `chosenPlace`, and that is `1`.
    rintro _ ⟨k, hk : stdLevel.reduceFamily _ k = 1, rfl⟩ g
    refine Subtype.ext (Subtype.ext (funext fun h ↦ ?_))
    have h_omega : X.descentPair.pairThetaKernel.ω ((1, k.val), 1, 1) X.descentPair.blockDatum.val =
        X.descentPair.blockDatum.val := by
      simpa [hk] using X.descentPair.omega_blockDatum_eq_smul k 1 1 (by simp [hk])
    simpa [kernelForm, kernelValue, rep_apply_apply] using
      congr_fun (congr_arg (X.kernelValue 1 · g) h_omega) h

/-- Let `X` be data for a lift from `U(1)`, and let `z` be a finite adelic point of `U(1)`. The lift
`X.trivialLift` is the weighted sum (`stdClassSum`) of the theta kernel `g ↦ X.kernelForm g` over
the double cosets of the rational points and `X.chosenLevel`, the group of integral points that
reduce to `1` at the chosen places. It is also the weighted sum of the translated kernel
`g ↦ X.kernelForm (g * z)` over the same double cosets. -/
lemma trivialLift_eq_stdClassSum_translate (X : LValueData E n) (z : Gf E Unit) :
    X.trivialLift = stdClassSum X.chosenLevel fun g : Gf E Unit ↦ X.kernelForm (g * z) := by
  -- The group is commutative, so conjugation by `z` fixes the level, and translation by `z` only
  -- permutes the classes.
  obtain ⟨h_left : stdRatPoints.FixesLeft X.kernelForm,
    h_right : X.chosenLevel ≤ rightStabilizer X.kernelForm⟩ := X.kernelForm_invariant
  have h_out (g : Gf E Unit) :
      X.kernelForm (DoubleCoset.mk stdRatPoints X.chosenLevel (g * z)).out =
        X.kernelForm (g * z) :=
    apply_doubleCoset_out h_left h_right (g * z)
  have h_conj : X.chosenLevel.comap (MulAut.conj z : Gf E Unit →* Gf E Unit) = X.chosenLevel := by
    simp [SetLike.ext_iff, mul_comm' z]
  have h_translate :
      classSum stdRatPoints X.chosenLevel (fun g : Gf E Unit ↦ X.kernelForm (g * z)) =
        (X.chosenLevel.relIndex X.chosenLevel : ℚ) •
          classSum stdRatPoints X.chosenLevel X.kernelForm :=
    classSum_eq_relIndex_smul le_rfl z h_conj h_out
  -- The index of the level in itself is `1`.
  rw [Subgroup.relIndex_self, Nat.cast_one, one_smul] at h_translate
  exact h_translate.symm

/-! ### Adjointness of the lift and the descent -/

omit [WeilData E] in
/-- Let `X` be data for a lift from `U(1)`, and let `η` be a coordinate vector of the Weyl module
whose weight, that of the descent datum `X.descentPair`, has one row of length `X.rowLength τ` at
each infinite place `τ`. The polynomial `toPoly (fun _ ↦ n) _ η`, with rows indexed by `n` at every
place, is `∑ i, (G η) i • b i`, for the Gram matrix `G` and the basis `b` of products of minors. It
is obtained from the Fock polynomial `X.descentPair.fockPoly η` by renaming the variable at the
place `τ`, row `a` and the one column `u` to the variable with row index `⟨τ, a⟩` and column `0`. -/
lemma toPoly_eq_rename_fockPoly (X : LValueData E n)
    (η : WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℂ) :
    toPoly (fun _ : NumberField.InfinitePlace E ↦ n)
        (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) η =
      rename (fun ((τ, a, _) : NumberField.InfinitePlace E × n × Unit) ↦ (⟨τ, a⟩, 0))
        (X.descentPair.fockPoly η) := by
  -- Both sides are linear in `η`, so it suffices to compare them on the translates of the
  -- evaluation vector (`ext_schur_weylEval`), where the laws `top` and `intertwines` of the matrix
  -- `mixedCartan` compute `fockPoly`.
  refine LinearMap.congr_fun (g := (rename _).toLinearMap ∘ₗ X.descentPair.fockPoly)
    (ext_schur_weylEval (rowEquivFin _) fun g : InfinitePlace E → GL n ℂ ↦ ?_) η
  have h_intertwines := (mixedCartan n X.descentPair.colsPlus 0).intertwines g
  -- `↓rowSubst_highestPoly` has to rewrite before `rowSubst` and `highestPoly` are unfolded.
  simp_all [DescentPair.fockPoly, -mulVec_mulVec, MixedCartanEmbedding.top, letterPoly, weylKernel,
    ↓rowSubst_highestPoly, rowSubst, fockLetters, X.one_lt_card, weylRep, mixedWeight,
    Pi.single_apply, kronecker_mulVec_vec, mul_vecMulVec, vecMul_transpose, vecMulVec_mul]

omit [WeilData E] in
/-- The Fock polynomial of a coordinate vector `η` for the weight `κ` of `X.descentPair` is the
matrix coefficient `z ↦ (ηᵀ G) S_κ(z) 1` (`New.schurCoeffPoly`) of the Schur matrix `S_κ`, where
`G = weylGramOver` is the Gram matrix of the weight. -/
lemma fockPoly_eq_schurCoeffPoly (X : LValueData E n)
    (η : WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℂ) :
    X.descentPair.fockPoly η = schurCoeffPoly (η ᵥ* weylGramOver) 1 := by
  -- Compare values at `z`. By `toPoly_eq_rename_fockPoly` the left side is the value of
  -- `toPoly η` at an array `y` whose evaluation vector is the translate by `z` of the evaluation
  -- vector of rank one (`schur_mulVec_weylEval`), which is `1`.
  refine funext fun z : InfinitePlace E × n × Unit → ℂ ↦ ?_
  let y : (Σ _ : InfinitePlace E, n) × ℕ → ℂ := fun x ↦ ∑ a : Unit, z (x.1.fst, x.1.snd, a) * 1
  have h_eval_fock : eval z (X.descentPair.fockPoly η) =
      eval y (toPoly _ (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) η) := by
    simp [y, toPoly_eq_rename_fockPoly, eval_rename, Function.comp_def]
  have h_minor (I : Fin 1 → Σ _ : InfinitePlace E, Unit) : minor ℂ I = MvPolynomial.X (I 0, 0) :=
    det_unique _
  have h_one :
      weylEval (fun _ ↦ Unit) X.descentPair.columnCount (1 : (Σ _ : InfinitePlace E, Unit) × ℕ → ℂ)
        = 1 := by
    ext
    simp +contextual [weylEval, nablaBasis_eq_one, columnCount, mixedWeight]
  -- The left side is the pairing of the translated evaluation vector with `G η`.
  rw [h_eval_fock, eval_toPoly, eval_schurCoeffPoly X.isLiftWeight]
  erw [← schur_mulVec_weylEval X.isLiftWeight.1 (fun τ a b ↦ z (τ, a, b)) 1]
  have h_gram : η ᵥ* weylGramOver = weylGramOver *ᵥ η :=
    funext fun _ ↦ by simp [mulVec, vecMul, dotProduct, weylGram_isSymm.apply, mul_comm]
  rw [h_one, dotProduct_comm, h_gram]
  simp [detPow, h_minor]
  rfl

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `X` be data for a lift from `U(1)`. The space `X.descentPair.W.hom (stdSpace E n)` is
`Hom(W, V)`, for the standard definite spaces `W` of rank `1` and `V` of rank `card n`; `Space.θ` is
its theta functional and `ω` the Weil action of `U(W) × U(V)` on its Schwartz space. The vector
`X.descentPair.fockDatum η` is the Fock vector of the polynomial `fockPoly η` at the infinite
places, tensored with the finite datum `blockDatum`: the function `residueBlockDatum` of the
residues at the places of `X`, and the vacuum at the other finite places. The theta value of its
image under `ω((x, g), (y, h))` is the bilinear pairing, by the Gram matrix, of `η` with the vector
`X.kernelForm g h` moved by `y⁻¹`. The value does not depend on the real point `x` of `U(1)`. -/
lemma theta_pairThetaKernel_omega_fockDatum (X : LValueData E n) (x : GInf E X.descentPair.signs)
    (η : WeylIndex n (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus) → ℂ)
    (y : GInf E (1 : n → ℤˣ)) (g : Gf E Unit) (h : Gf E n) :
    Space.θ (X.descentPair.W.hom (stdSpace E n))
        (X.descentPair.pairThetaKernel.ω ((x, g), y, h) (X.descentPair.fockDatum η)) =
      gramForm (star η)
        (conjWeylRep (mixedWeight n X.descentPair.colsPlus X.descentPair.colsMinus)
          X.descentPair.detExp y⁻¹
          (X.kernelForm g h)) := by
  -- Both sides are `θ` of a Fock vector tensored with `ω((1, g), (1, h)) blockDatum`: on the left
  -- the real points act on the Fock vector alone (`pairWeil_integrated_all`); on the right the
  -- pairing is the jet along a polynomial `schurCoeffPoly` (`dotProduct_schurJet_mulVec`).
  -- `erw`, since `fockDatum`, `kernelForm` and `gramForm` have to be unfolded for these rewrites.
  erw [pairWeil_integrated_all, gramForm_apply, mulVec_mulVec, dotProduct_mulVec,
    dotProduct_schurJet_mulVec]
  -- The simp lemma `jet_jetSeries_eq_theta` turns the jet into a theta value. Then compare the
  -- vectors: `y⁻¹` moves the covector, and `x` acts trivially.
  simp [fockPoly_eq_schurCoeffPoly, realPairWeil_schurCoeffPoly X.isLiftWeight]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `X` be data for a lift from `U(1)` with all row lengths `0`, so that the weight is trivial
and no derivative is taken. Then every coordinate of the vector valued theta kernel
`X.kernelForm g h` is the value of the scalar theta kernel `modKernel W V a b 𝔪 Ψ P`, the function
`(g, h) ↦ θ (ω(g, h) f)` for the datum `f` made of a function `Ψ` on matrices modulo `𝔪` and the
Fock vector of a polynomial `P`, at the adelic points `(1, g)` and `(1, h)` with trivial real parts.
The characters that twist `ω` are `a = 1` and `b = X.descentPair.charV`, which is `X.u1Char` times
the power `⌊card n / 2⌋` of the character `WeilData.upsilonU1`, and `P = 1`. The modulus
`𝔪 = X.levelModulus 2` is the square of the product of the chosen places times the product of the
places of the twist. The function `Ψ` reduces a matrix at each of these places (`levelResidueAt`)
and applies `residueBlockDatum`: this is `0` unless the reductions at the chosen places are the
basis vector `incl ()`, and then the product, over the places of the twist, of the tame characters
at the entry in the row `incl ()`. -/
lemma kernelForm_of_rowLength_eq_zero (X : LValueData E n) (g : Gf E Unit) (h : Gf E n)
    (h_rowLength : X.rowLength = 0) (i : WeylIndex n X.descentPair.columnCount) :
    X.kernelForm g h i = modKernel (stdSpace E Unit) (stdSpace E n) 1
      X.descentPair.charV (X.levelModulus 2) (fun Y : Matrix n Unit (X.levelModulus 2).ResidueRing ↦
        X.descentPair.residueBlockDatum fun j :
          X.descentPair.ChosenIndex ⊕ X.descentPair.TwistIndex ↦
          Y.map (levelResidueAt j)) 1 (1, g) (1, h) := by
  -- The coordinate `i` is the jet along the sum of row `i` of the Schur matrix, so it is the theta
  -- value of the datum with that polynomial (`jet_jetSeries_eq_theta`).
  have h_charW : X.descentPair.charW = 1 := by simp [charW]
  simp only [kernelForm, kernelValue, columnCount, mulVec_apply_eq_sum, Pi.one_apply, mul_one]
  -- `erw`, since `schurJet` has to be unfolded to a linear map in each entry.
  erw [← LinearMap.sum_apply, ← map_sum, jet_jetSeries_eq_theta, ← pairWeil_integrated_fin, h_charW]
  congr
  -- In degree zero all basis polynomials are `1`, so `sum_schur_smul_nablaBasis` says that the
  -- row sums to `1`.
  apply C_injective ((Σ _ : InfinitePlace E, Unit) × ℕ)
  simpa [nablaBasis_eq_one, schurDetExp, h_rowLength, smul_eq_C_mul, columnCount, mixedWeight,
    detPow] using sum_schur_smul_nablaBasis X.isLiftWeight.1 _ i

/-- The form `X.kernelForm g` is the kernel `New.DescentPair.vectorKernelForm` of the pair
`X.descentPair` at the point `(x, g)` of `U(1)`, for every real component `x`. -/
lemma kernelForm_eq_vectorKernelForm (X : LValueData E n) (x : GInf E X.descentPair.signs)
    (g : Gf E Unit) :
    X.kernelForm g = X.descentPair.vectorKernelForm (x, g) := by
  refine Subtype.ext (Subtype.ext (funext fun h ↦ ext_gramForm_left fun ζ ↦ ?_))
  change gramForm ζ (X.kernelForm g h) = gramForm ζ (X.descentPair.vectorKernel (x, g) h)
  rw [gramForm_vectorKernel, pairTheta]
  simpa using (X.theta_pairThetaKernel_omega_fockDatum x (star ζ) 1 g h).symm

/-- The descent `New.DescentPair.normalizedDescent` of a form `y` on `V`, at the point `(x, g)` of
`U(1)`, is the inner product of the kernel `X.kernelForm g` with `y`. -/
lemma normalizedDescent_eq_inner_kernelForm (X : LValueData E n) (x : GInf E X.descentPair.signs)
    (y : X.descentPair.FormV) (g : Gf E Unit) :
    X.descentPair.normalizedDescent y (x, g) = inner ℂ (X.kernelForm g) y := by
  rw [X.kernelForm_eq_vectorKernelForm x, normalizedDescent_eq_inner_vectorKernelForm]

/-- For a form `y` on `V` and a finite point `z` of `U(1)`, the inner product of the lift
`X.trivialLift` with `y` is the class sum over `U(1)`, at the principal level at the chosen places,
of `g ↦ θ y (g z)`, where `θ` is the descent `New.DescentPair.normalizedDescent`. -/
lemma inner_trivialLift (X : LValueData E n) (z : Gf E Unit) (y : X.descentPair.FormV) :
    inner ℂ X.trivialLift y =
      stdClassSum X.chosenLevel fun g : Gf E Unit ↦
        X.descentPair.normalizedDescent y (1, g * z) := by
  simp_rw [X.trivialLift_eq_stdClassSum_translate z, X.normalizedDescent_eq_inner_kernelForm]
  -- The inner product with `y` is additive in its first argument, so commutes with class sums.
  simpa using map_classSum (innerSLFlip ℂ y) fun g : Gf E Unit ↦ X.kernelForm (g * z)

/-! ### The hook number of the weight -/

omit [DecidableEq n] [WeilData E] in
/-- The hook number (the Fock pairing of the highest weight polynomial with itself) of the weight
`κ` of `X.descentPair`, in rank `card n` at every place, is the product of the `(rowLength τ)!`. -/
lemma hookNumber_eq_prod_factorial (X : LValueData E n) :
    hookNumber X.descentPair.columnCount (rankAt fun _ ↦ n) =
      ∏ τ : NumberField.InfinitePlace E, (X.rowLength τ).factorial := by
  -- The weight has one row at each place, of length `rowLength`.
  have h_weight (τ : InfinitePlace E) (j : ℕ) :
      X.descentPair.columnCount τ j = if j = 1 then X.rowLength τ else 0 := by
        simp [columnCount, mixedWeight, Pi.single_apply]
  rw [hookNumber_one_row (fun _ ↦ X.one_lt_card) fun τ j hj _ ↦ by simp [h_weight, hj.ne']]
  simp [h_weight]

/-- Let `X` be data for a lift from `U(1)`, with row lengths `X.rowLength τ`. Let `pairWeil` be the
Weil action `ω` of `U(1) × U(n)`, twisted by `charW` and `charV`, and let `blockDatum` be the
finite datum that is given by residues at the places of `X` and is the vacuum elsewhere. The jet
series `jetSeries _ c f` is the Taylor series `F` of the theta function of `f` in the variable
multiplied by `c`, and `schurJet κ F` is the matrix of the `P(∂) F` at `0`, for `P` the entries of
the Schur matrix of the weight `κ`. For `f = ω(g, h) blockDatum` its row sums are
`c ^ ∑ τ, X.rowLength τ` times the coordinates of `X.kernelForm g h`, the row sums at `c = 1`. -/
lemma schurJet_jetSeries_eq_kernelForm (X : LValueData E n) (c : ℂ) (g : Gf E Unit) (h : Gf E n)
    (i : WeylIndex n X.descentPair.columnCount) :
    (schurJet X.descentPair.columnCount (jetSeries ((stdSpace E Unit).hom (stdSpace E n)) c
        (pairWeil (stdSpace E Unit) (stdSpace E n) X.descentPair.charW X.descentPair.charV
          ((1, g), 1, h)
          X.descentPair.blockDatum)) *ᵥ 1) i =
      c ^ (∑ τ : NumberField.InfinitePlace E, X.rowLength τ) * X.kernelForm g h i := by
  have h_boxes : boxes X.descentPair.columnCount (card n) = ∑ τ : InfinitePlace E,
    X.rowLength τ := by
    simp [boxes, DescentPair.columnCount, mixedWeight, Pi.single_apply, X.one_lt_card]
  rw [schurJet_jetSeries_eq_smul X.isLiftWeight c, h_boxes, smul_mulVec]
  rfl

end LValueData

end CharacterLift

/-! ## The parameter of the line and a Hecke operator -/

section DescentPairHecke

variable {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r] [DecidableEq r] [Fintype n]

omit [WeilData E] in
/-- On a line, the weight of `X.descentPair` with determinant exponent `0` has the Harish-Chandra
parameter `0`. -/
lemma LValueData.isHCParam_zero (X : LValueData E n) :
    IsHCParam X.descentPair.columnCount 0 (0 : NumberField.InfinitePlace E → Unit → ℤ) := by
  have h_empty : Finset.Ioo 0 1 = (∅ : Finset ℕ) := rfl
  exact fun w ↦ ⟨Function.injective_of_subsingleton _, fun _ ↦
    ⟨0, by simp, by simp [hcParameter, diagramWeight_apply, h_empty]⟩⟩

omit [WeilData E] in
/-- Let `X` be data for a lift from `U(1)`. Its descent datum `X.descentPair` goes from the standard
positive definite space `W` of rank `1` to the standard space `V` of rank `card n`, with a weight
that has one row at each infinite place. The parameter `0` on `W` fits this datum. It corresponds
under the block rule to `paramV`, twice the Harish-Chandra parameter of the weight of the forms on
`V`. The index `numbering` of the one basis vector of `W` is `0`, its position in the order by the
parameter. The partitions `colsPlus` and `colsMinus` have no column higher than the number of basis
vectors of `W` with sign `1` and `-1`. -/
lemma LValueData.fitsParams_descentPair (X : LValueData E n) : X.descentPair.FitsParams 0 := by
  classical
  -- Both spaces are definite, and the weight `0` on the line goes up to the weight on `V`.
  have h_correspond :
      ParamsCorrespond X.descentPair.detExp (-X.rowLength ·) 0 X.descentPair.paramV 1 1 :=
    (X.isHCParam_zero.paramsCorrespond_iff X.isLiftWeight).2 X.descentPair.isHCParam_paramV
  have h_detExp : (fun _ : InfinitePlace E ↦ (Exchange.negCount X.descentPair.signs : ℤ)) =
      X.descentPair.detExp := by simp [funext_iff, DescentPair.detExp, Exchange.negCount]
  -- The other conditions are clear on a line (only columns of height `1` occur).
  exact
    { paramsCorrespond := by simpa [← h_detExp] using h_correspond
      numbering_eq := by simp
      colsPlus_eq_zero τ i h_gt := by
        have h_ne : i ≠ 1 := by simpa using h_gt.ne'
        rw [X.descentPair_colsPlus_apply, ite_eq_right h_ne]
      colsMinus_eq_zero := by simp }

/-- Let `O` be a descent datum from a space `W` of rank `card r` to the standard space `V` of rank
`card n`, and let `w` be a split place of norm `q` with `w` and `star w` off the places of `O`. Let
`y` be an algebraic form on `V` of the weight and level of `O` (`O.FormV`) with the Hecke
polynomials of a lift of the eigensystem `z`: at such places `y` is spherical, and its Hecke
polynomial is `∏_{l < t} (1 - q ^ l ν T)` times a rescaled Hecke polynomial of rank `card r` with
eigenvalues `z w`, where `t = card n - card r` and `ν = O.charW.frobValue r w`. Then the operator
`O.heckePolyOnForms hw hw_level T = ∑_i (-T) ^ i q ^ (i (i - 1) / 2) T_{w,i}` annihilates `y` at
`T = O.liftHeckeRoot w = (ν q ^ (t - 1))⁻¹`, the zero of the factor with `l = t - 1`. -/
lemma DescentPair.heckePolyOnForms_liftHeckeRoot_eq_zero {O : DescentPair E r n} {w : FinPlace E}
    (hw : star w ≠ w) (hw_level : w ∉ O.places.conjClosure) [DecidableEq n] {y : O.FormV}
    {z : FinPlace E → ℕ → ℂ} (h_lifts : O.HasLiftHeckePolynomial y z) :
    O.heckePolyOnForms hw hw_level (O.liftHeckeRoot w) y = 0 := by
  -- `O.heckePolyOnForms` acts on `y` by the value of its Hecke polynomial, and `O.liftHeckeRoot w`
  -- is the zero of the last factor `1 - q ^ k * ν * X` of `SiegelWeil.qPochhammer`, where
  -- `O.rankDiff = k + 1`.
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt O.rank_lt
  have h_zero : SiegelWeil.qPochhammer w.q O.rankDiff (O.charW.frobValue r w * O.liftHeckeRoot w) =
    0 := by
    -- `field` cannot prove by itself that the denominators `q ^ k` and `√q ^ card r` of the last
    -- factor are nonzero, so the two facts are supplied to its discharger.
    have h_q : (w.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr w.q_ne_zero
    have h_sqrt : ((Real.sqrt (w.q : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.mpr w.q_pos)).ne'
    simp [liftHeckeRoot, rankDiff, hk, Finset.prod_range_succ, add_assoc, AutChar.frobValue,
      HeckeChar.atUniformizer, field]
  rw [O.heckePolyOnForms_eq_smul _ _ (h_lifts w hw hw_level), h_zero, zero_mul, zero_smul]

end DescentPairHecke

/-!
## Galois conjugates of the lift

With no places of the twist and even rank, a conjugate of the lift is, up to simple factors, the
lift of the conjugate character. The semilinear map that conjugates Taylor series of theta
functions is moved past the Weil operators; on the block datum it acts by a central element, which
only permutes the classes of `U(1)`.
-/

section CharacterLiftGalois

open Matrix Finset Fintype Space Prod G Rows Parameters

/-- Let `κ τ j` be the number of columns of height `j` of a partition at the index `τ : Φ`, and let
this weight `κ` fit the ranks `1` and `card n`. For a power series `F` in the entries of columns
`z τ` of size `n`, the matrix `schurJet κ F` has the entries `P(∂) F` at `0`, for `P` the entries of
the Schur matrix `schur κ z`. Let `e` be a permutation of `Φ`. If the variables of `F` are renamed
along `e.symm`, this matrix for `κ` is that of `F` for the weight `κ ∘ e.symm`, with rows and
columns permuted by `e`. -/
lemma schurJet_rename_perm {Φ n : Type} [Fintype Φ] [DecidableEq Φ] [Fintype n] [DecidableEq n]
    {κ : Φ → ℕ → ℕ} (hκ : FitsRanks (fun _ : Φ ↦ Unit) (fun _ : Φ ↦ n) κ) (e : Equiv.Perm Φ)
    (F : MvPowerSeries (Φ × n × Unit) ℂ) :
    schurJet κ (F.rename (Prod.map e.symm id)) =
      (schurJet (fun τ : Φ ↦ κ (e.symm τ)) F).submatrix (e.piCongrLeft' _) (e.piCongrLeft' _) := by
  have hκ_perm : FitsRanks (fun _ : Φ ↦ Unit) _ (fun τ : Φ ↦ κ (e.symm τ)) := (hκ <| e.symm ·)
  ext i j
  -- It suffices that the polynomials at `(i, j)` correspond under the renaming of the variables.
  apply jet_rename (Equiv.prodCongr e.symm 1).toEmbedding
  rw [map_schur hκ_perm, schur_apply_eq_prod hκ, ← e.symm.prod_comp, schur_apply_eq_prod hκ_perm]
  simp
  rfl

/-- In `U(1) × U(n)` acting on matrices `n × 1` (`G.onHom`), right translation of `g` by the scalar
`z⁻¹` of `U(1)` is right translation of the image of `(g, h)` by the scalar `z`. -/
lemma onHom_mul_scalarFin_inv {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (g : Gf E Unit) (h : Gf E n) (z : unitary (𝔸f E)) :
    G.onHom (s := 1) (s' := 1) ((1, g * scalarFin Unit z⁻¹), 1, h) =
      G.onHom ((1, g), 1, h) * (1, scalarFin (n × Unit) z) := by
  have h_scalar : G.onHom (s := 1) (s' := 1) ((1, scalarFin Unit z⁻¹), 1, scalarFin n 1) =
      (1, scalarFin (n × Unit) z) := by rw [onHom_scalarFin, one_div, inv_inv]
  simp [← h_scalar, ← map_mul]

/-- The space `Hom(W, V)` from the standard line `W` to the standard space `V` of rank `card n`;
its signs `homSigns 1 1`, the products of those of `W` and `V`, are all `1`. -/
abbrev stdLineHom (E n : Type) [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] :
    Space E (n × Unit) (homSigns 1 1) := (stdSpace E Unit).hom (stdSpace E n)

/-- Let `L` be a `σ`-semilinear map on the Schwartz space of `stdLineHom`, the space `Hom(W, V)` of
columns for the standard spaces `W`, `V` of ranks `1` and `card n = 2 * m`. Let `L` scale finite
translations by `b`. Let `X` be data for a lift from `U(1)` with no places of the twist; `X.u1Char`
is its character of adelic `U(1)`. For a Schwartz–Bruhat function `Ψ` at the places of `X`, let
`schrodingerOp X.places Ψ` be the combination of Heisenberg operators that realizes `Ψ` in the
Schrödinger model, and let `vacElem` be the vacuum. For every such `Ψ` let `L` send
`schrodingerOp X.places Ψ vacElem` to `l ω(z)` applied to the same vector for `σ ∘ Ψ`. Let `Y` be
data with the places of `X` whose character agrees with `σ ∘ X.u1Char` on finite points. Let `g` and
`h` be finite points of `U(1)` and `U(n)`. Let `f = X.descentPair.blockDatum` be the block datum: at
the chosen places the indicator of the columns that reduce to a fixed basis vector, and the vacuum
elsewhere. Then `L` carries `ω(g, h) f`, for the Weil action `ω` of the pair, to a multiple of the
same vector for `Y` at `(g z⁻¹, h)`. The factor is the product of `l`, the value at `z⁻¹` of
`Y.descentPair.charV`, and `multiplierRatio σ = σ Δ / Δ`, for the multiplier `Δ` of the Weil
representation, at the finite component of `x ↦ h x`, the image of `(1, 1, h)` under `G.onHom`. -/
lemma LValueData.map_pairWeilFinite_blockDatum {P : Parameters} {s : ℕ} {n : Type} [Fintype n]
    [DecidableEq n] {σ : Gal(ℂ/K P)} {b : 𝔸f (P.E s)} {l : ℂ} {z : unitary (𝔸f (P.E s))}
    {L : 𝒮 (stdLineHom (P.E s) n) →ₛₗ[(σ : ℂ →+* ℂ)] 𝒮 (stdLineHom (P.E s) n)}
    (hL_scale : (stdLineHom (P.E s) n).ScalesTranslations σ b L)
    (X : LValueData (P.E s) n) (h_no_twist : IsEmpty X.TwistIndex)
    (hL_schrodinger : ∀ Ψ : (n × Unit → 𝔸f (P.E s)) → ℂ, IsSchwartzBruhat X.places Ψ →
      L ((stdLineHom (P.E s) n).schrodingerOp X.places Ψ (stdLineHom (P.E s) n).vacElem) =
        l • (stdLineHom (P.E s) n).ω (1, scalarFin (n × Unit) z)
          ((stdLineHom (P.E s) n).schrodingerOp X.places (σ ∘ Ψ) (stdLineHom (P.E s) n).vacElem))
    {m : ℕ} (hm : Fintype.card n = 2 * m)
    (Y : LValueData (P.E s) n) (hY_places : Y.toLevelPlaces = X.toLevelPlaces)
    (hY_char : ∀ u : unitary (𝔸 (P.E s)), (u : 𝔸 (P.E s)).fst = 1 →
      Y.u1Char.val u = σ (X.u1Char.val u))
    (g : Gf (P.E s) Unit) (h : Gf (P.E s) n) :
    L (pairWeilFinite X.descentPair.W (stdSpace (P.E s) n) X.descentPair.charW X.descentPair.charV
        (g, h) X.descentPair.blockDatum) =
      (l * Y.descentPair.charV.val (detFin 1 (scalarFin Unit z⁻¹)) *
          multiplierRatio σ (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).snd) •
        pairWeil (stdSpace (P.E s) Unit) (stdSpace (P.E s) n) Y.descentPair.charW
          Y.descentPair.charV ((1, g * scalarFin Unit z⁻¹), 1, h) Y.descentPair.blockDatum := by
  -- The action of a pair is a character times `ω ∘ G.onHom`. Compute `L` on the block datum
  -- (`h_datum`), move it past `ω` (`h_omega`), and compare the scalars (`h_char`).
  classical
  let V : Space (P.E s) (n × Unit) (homSigns 1 1) := stdLineHom (P.E s) n
  -- The block data realize the functions `ΨX`, `ΨY` of residues. With `TwistIndex` empty both
  -- are the same function with values `0` and `1`, which `σ` fixes.
  let ΨX : (n × Unit → 𝔸f (P.E s)) → ℂ := residueDatum X.placeAt X.descentPair.residueBlockDatum
  let ΨY : (n × Unit → 𝔸f (P.E s)) → ℂ := residueDatum Y.placeAt Y.descentPair.residueBlockDatum
  have hX_block : X.descentPair.blockDatum.val = V.schrodingerOp X.places ΨX V.vacElem := by
    simp only [DescentPair.blockDatum, places_levelModulus, liftFn_eq_residueDatum, V, ΨX]
  have hY_block : Y.descentPair.blockDatum.val = V.schrodingerOp X.places ΨY V.vacElem := by
    rw [← hY_places]
    simp only [DescentPair.blockDatum, places_levelModulus, liftFn_eq_residueDatum, V, ΨY]
  have hΨ_conj : σ ∘ ΨX = ΨY := by
    obtain ⟨S, d, μ, ψ, hμ_weight, h_card, hψ_unramified⟩ := Y
    obtain rfl : S = X.toLevelPlaces := hY_places
    ext x
    simp [ΨX, ΨY, univ_eq_empty, residueDatum, DescentPair.residueBlockDatum, apply_ite σ]
  have h_datum : L X.descentPair.blockDatum.val =
      l • V.ω (1, scalarFin (n × Unit) z) Y.descentPair.blockDatum.val := by
    rw [hX_block, hY_block, ← hΨ_conj]
    exact hL_schrodinger ΨX (isSchwartzBruhat_residueDatum _ X.apart.star_ne)
  -- The images `g'`, `h'` of `g` and `h` act on `V`, and `L` moves past each of them.
  let g' : Gf (P.E s) (n × Unit) := (G.onHom (s := 1) (s' := 1) ((1, g), 1)).snd
  let h' : Gf (P.E s) (n × Unit) := (G.onHom (s := 1) (s' := 1) (1, 1, h)).snd
  have hg' : G.onHom (s := 1) (s' := 1) ((1, g), 1) = (1, g') := onHom_fin g 1
  have hh' : G.onHom (s := 1) (s' := 1) (1, 1, h) = (1, h') := onHom_fin 1 h
  have h_onHom : G.onHom (s := 1) (s' := 1) ((1, g), 1, h) = (1, g') * (1, h') := by
    rw [← hg', ← hh', ← map_mul, mk_mul_mk, mul_one, one_mul]
  let fY : 𝒮 V := V.ω (G.onHom ((1, g * scalarFin Unit z⁻¹), 1, h)) Y.descentPair.blockDatum.val
  have h_omega : L (V.ω (G.onHom ((1, g), 1, h)) X.descentPair.blockDatum.val) =
      (multiplierRatio σ g' * multiplierRatio σ h' * l) • fY := by
    have h_mem : X.descentPair.blockDatum.val ∈ V.finitePart := X.descentPair.blockDatum.prop
    have hfY : fY = V.ω (1, g') (V.ω (1, h')
        (V.ω (1, scalarFin (n × Unit) z) Y.descentPair.blockDatum.val)) := by
      simp only [fY, onHom_mul_scalarFin_inv, h_onHom, map_mul, mul_apply_eq_comp]
    rw [hfY, h_onHom, map_mul, mul_apply_eq_comp,
      hL_scale.map_omega g' (omega_mem_finitePart h' h_mem), hL_scale.map_omega h' h_mem, h_datum]
    simp only [V, map_smul, smul_smul, mul_assoc]
  -- The ratio `σ Δ / Δ` at `g'` is that at `g⁻¹` to the power `2 * m`, and the ratio at `g⁻¹` has
  -- square `σ υ / υ` at `u = det g`.
  let u : unitary (𝔸 (P.E s)) := detFin 1 g
  let v : unitary (𝔸 (P.E s)) := detFin 1 (scalarFin Unit z⁻¹)
  have h_ratio : multiplierRatio σ g' =
      (σ (WeilData.upsilonU1.val u) / WeilData.upsilonU1.val u) ^ m := by
    have h_pow : multiplierRatio σ g' = (multiplierRatio σ g⁻¹ ^ 2) ^ m := by
      rw [← pow_mul, ← hm, multiplierRatio, multiplierRatio, finMultiplier_onHom_left, map_pow,
        div_pow]
    have h_det : detFin 1 g⁻¹ = u⁻¹ := map_inv G.det (1, g)
    rw [h_pow, multiplierRatio_sq, h_det]
    simp [div_eq_mul_inv, mul_comm]
  -- The characters `charV` are `X.u1Char υ ^ m` and `Y.u1Char υ ^ m`, and `hY_char` turns
  -- `σ X.u1Char` into `Y.u1Char`.
  have h_charV_conj :
      σ (X.descentPair.charV.val u) = Y.descentPair.charV.val u * multiplierRatio σ g' := by
    have h_char_u : Y.u1Char.val u = σ (X.u1Char.val u) := hY_char u (by simp [u, funext_iff])
    simp [h_ratio, rankTwist, hm, h_char_u, div_pow, field]
  -- The characters `charW` are trivial, so the characters of the two pairs are inverse values of
  -- `charV`.
  let χX : ℂ := pairChar (s := 1) (s' := 1) X.descentPair.charW X.descentPair.charV ((1, g), 1, h)
  let χY : ℂ :=
    pairChar (s := 1) (s' := 1) Y.descentPair.charW Y.descentPair.charV
      ((1, g * scalarFin Unit z⁻¹), 1, h)
  have hχX : χX = (X.descentPair.charV.val u : ℂ)⁻¹ := by simp [χX, DescentPair.charW, u]
  have hχY : χY = (Y.descentPair.charV.val u * Y.descentPair.charV.val v : ℂ)⁻¹ := by
    simp only [χY, pairChar_apply, ← one_mk_mul_one_mk g, map_mul]
    simp [DescentPair.charW, u, v]
  have h_char : σ χX * multiplierRatio σ g' = Y.descentPair.charV.val v * χY := by
    have h_ratio_ne : multiplierRatio σ g' ≠ 0 := by simp [h_ratio]
    rw [hχX, hχY, map_inv₀, h_charV_conj]
    field_simp
  calc L (χX • V.ω (G.onHom ((1, g), 1, h)) X.descentPair.blockDatum.val)
    _ = (σ χX * multiplierRatio σ g' * (multiplierRatio σ h' * l)) • fY := by
      rw [map_smulₛₗ, h_omega, smul_smul, mul_assoc, mul_assoc]
      rfl
    _ = (l * Y.descentPair.charV.val v * multiplierRatio σ h') • χY • fY := by
      rw [h_char, smul_smul]
      ring_nf

/-- Conjugates of the lift. The parameters `P` and the natural number `s` give the CM field `P.E s`
over the imaginary quadratic field `K P`, the positive number `P.bigOmega s` and the scale
`P.jetScale s` at which Taylor series of theta functions are taken. Fix places `S` of `P.E s` with
no places of the twist (`S.TwistIndex` is empty), and `σ ∈ Gal(ℂ/K P)`. Data `X : LValueData` on
`S` add row lengths `X.rowLength τ` at the infinite places and a character `X.u1Char` of adelic
`U(1)`. The lift `X.trivialLift` is the class sum over `U(1)` of the theta kernel of `X`; its value
at a finite point `h` of `U(n)` is a vector of the Weyl module of the one-row weight, with
coordinates `i` indexed by a basis tableau `i τ` at each `τ`.

There are constants `t`, `l` and `u` with `‖t‖ = (√(P.bigOmega s))⁻¹` and `l ≠ 0` such that the
following holds for all data `X` on `S` with `card n = 2 * m`. Let `e = placePerm s σ`, the
permutation of the infinite places by `σ`. Let `μ` be a character of weight
`-(X.rowLength (e⁻¹ τ) + card n / 2)` at each infinite place `τ`, with tame part `ψ` trivial off the
places, and `μ v = σ (X.u1Char v)` at finite points `v`. Let `Y` be the data on `S` with character
`μ` and row lengths `X.rowLength (e⁻¹ τ)`. Put `D = ∑ τ, X.rowLength τ`. The conjugate under `σ` of
the `i`-th coordinate of `P.jetScale s ^ D • X.trivialLift` at `h` is the product of `t ^ D`, `l`
and three more factors. The first is the value at `u` of `Y.descentPair.charV`, which is `μ` times
the `m`-th power of the character `WeilData.upsilonU1`. The second is
`multiplierRatio σ = σ Δ / Δ`, for the multiplier `Δ` of the Weil representation, at the finite
component of the map `x ↦ h x` on columns, the image of `(1, 1, h)` under `G.onHom`. The third is
the coordinate of the lift of `Y` at `h` with index `τ ↦ i (e⁻¹ τ)`. -/
lemma LValueData.map_trivialLift {P : Parameters} {s : ℕ} (n : Type) [Fintype n] [DecidableEq n]
    (S : LevelPlaces (P.E s)) (h_no_twist : IsEmpty S.TwistIndex) (σ : Gal(ℂ/K P)) :
    ∃ (t l : ℂ) (u : unitary (𝔸 (P.E s))),
      ‖t‖ = (√(P.bigOmega s))⁻¹ ∧
      l ≠ 0 ∧
      ∀ {X : LValueData (P.E s) n} {e : Equiv.Perm (NumberField.InfinitePlace (P.E s))}
        {μ : AutChar (P.E s)} {ψ : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ} {m : ℕ}
        (hμ_weight : μ.HasWeight
          (fun τ : NumberField.InfinitePlace (P.E s) ↦
            -(X.rowLength (e.symm τ) + Fintype.card n / 2 : ℕ)) ψ)
        (hψ_unramified : ∀ w : FinPlace (P.E s), w ∉ X.places → ψ w = 1)
        (_hX_places : X.toLevelPlaces = S),
        let Y : LValueData (P.E s) n :=
          { toLevelPlaces := X.toLevelPlaces
            rowLength := fun τ : NumberField.InfinitePlace (P.E s) ↦ X.rowLength (e.symm τ)
            u1Char := μ
            tamePart := ψ
            hasWeight := hμ_weight
            one_lt_card := X.one_lt_card
            unramified := hψ_unramified }
        ∀ (_hm : Fintype.card n = 2 * m) (_he : placePerm s σ = e)
          (_hμ : ∀ v : unitary (𝔸 (P.E s)), (v : 𝔸 (P.E s)).fst = 1 →
            μ.val v = σ (X.u1Char.val v))
          (h : Gf (P.E s) n) (i : WeylIndex n X.descentPair.columnCount),
          σ ((P.jetScale s ^ (∑ τ : NumberField.InfinitePlace (P.E s), X.rowLength τ) •
              X.trivialLift) h i) =
            (t ^ ∑ τ : NumberField.InfinitePlace (P.E s), X.rowLength τ) *
              (l * Y.descentPair.charV.val u) *
              multiplierRatio σ (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).snd *
              Y.trivialLift h fun τ : NumberField.InfinitePlace (P.E s) ↦ i (e.symm τ) := by
  -- Both sides are class sums over `U(1)`, the right one after translation by `z⁻¹`; compare them
  -- term by term. The kernels are jets of data, and the semilinear map `L` of
  -- `exists_isJetConjugation` carries one datum to a multiple of the other.
  obtain ⟨t, b, L, hL⟩ := exists_isJetConjugation (stdLineHom (P.E s) n) σ
  have hS_disjoint : S.places.IsConjDisjoint := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact S.apart.star_ne i j hj.symm
  obtain ⟨l, hl : l ≠ 0, z, -, hL_schrodinger⟩ := hL.exists_map_schrodingerOp hS_disjoint
  obtain ⟨ht_sq : ‖t‖ ^ 2 = (P.bigOmega s)⁻¹, hL_scale, hL_jet⟩ := hL
  refine ⟨t, l, detFin 1 (scalarFin Unit z⁻¹), ?_, hl, ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg t), ht_sq, Real.sqrt_inv]
  rintro X e μ ψ m hμ_weight hψ_unramified rfl Y hm he hμ h i
  rw [he] at hL_jet
  set D : ℕ := ∑ τ : InfinitePlace (P.E s), X.rowLength τ
  set c : ℂ := t ^ D * (l * Y.descentPair.charV.val (detFin 1 (scalarFin Unit z⁻¹))) *
    multiplierRatio σ (G.onHom (s := X.descentPair.signs) (s' := 1) (1, 1, h)).snd
  set i' : WeylIndex n Y.descentPair.columnCount := fun τ : InfinitePlace (P.E s) ↦ i (e.symm τ)
  suffices h_term : ∀ g : Gf (P.E s) Unit, σ (P.jetScale s) ^ D * σ (X.kernelForm g h i) =
      c * Y.kernelForm (g * scalarFin Unit z⁻¹) h i' by
    have hX_sum : (P.jetScale s ^ D • X.trivialLift) h i =
        P.jetScale s ^ D * stdClassSum X.chosenLevel fun g ↦ X.kernelForm g h i :=
      congrArg (P.jetScale s ^ D * ·) (map_classSum (LinearMap.proj i ∘ₗ evalForm h) X.kernelForm)
    have hY_sum : Y.trivialLift h i' =
        stdClassSum X.chosenLevel fun g ↦ Y.kernelForm (g * scalarFin Unit z⁻¹) h i' := by
      rw [Y.trivialLift_eq_stdClassSum_translate (scalarFin Unit z⁻¹)]
      exact map_classSum (LinearMap.proj i' ∘ₗ evalForm h) _
    rw [hX_sum, hY_sum, map_mul, map_pow, map_classSum, mul_classSum, mul_classSum]
    exact congrArg (stdClassSum X.chosenLevel) (funext h_term)
  intro g
  -- The jets of `f = ω(g, h) blockDatum` are the kernel of `X`; its image under `L` is a multiple
  -- of the datum of `Y` at `(g z⁻¹, h)`.
  let V : Space (P.E s) (n × Unit) (homSigns 1 1) := stdLineHom (P.E s) n
  let f : V.finitePart := pairWeilFinite (stdSpace (P.E s) Unit) (stdSpace (P.E s) n)
    X.descentPair.charW X.descentPair.charV (g, h) X.descentPair.blockDatum
  calc σ (P.jetScale s) ^ D * σ (X.kernelForm g h i)
    _ = σ ((schurJet X.descentPair.columnCount (jetSeries V (P.jetScale s) f) *ᵥ 1) i) := by
      rw [← map_pow, ← map_mul, ← X.schurJet_jetSeries_eq_kernelForm]
      rfl
    _ = (schurJet X.descentPair.columnCount
          ((jetSeries V (P.jetScale s) f).map (σ : ℂ →+* ℂ)) *ᵥ 1) i := by
      simp [mulVec, dotProduct, ← map_schurJet X.isLiftWeight]
    _ = (schurJet Y.descentPair.columnCount (jetSeries V t (L f)) *ᵥ 1) i' := by
      rw [hL_jet f f.prop, schurJet_rename_perm X.isLiftWeight.1 e, submatrix_mulVec_equiv]
      rfl
    _ = c * Y.kernelForm (g * scalarFin Unit z⁻¹) h i' := by
      rw [X.map_pairWeilFinite_blockDatum hL_scale h_no_twist hL_schrodinger hm Y rfl hμ g h]
      simp only [map_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul]
      rw [Y.schurJet_jetSeries_eq_kernelForm, Equiv.sum_comp e.symm X.rowLength]
      ring

end CharacterLiftGalois

end New

end

end GrhPort8

-- Lib.Adelic.TraceFormula.LevelAlgebra
section GrhPort9

/-!
# The elements of a group algebra that keep a level

For a representation `ρ` of a group `G` and a subgroup `K`, the elements of the group algebra
`ℂ[G]` that map `K`-fixed vectors to `K`-fixed vectors form an algebra, and it acts on the
`K`-fixed vectors.

Notions from other files:

* `levelSpace ρ K`: the subspace of the vectors that `ρ k` fixes for every `k ∈ K`.

## Relation to the literature

Known result: the elements of a group algebra that keep the vectors fixed by a subgroup, and their
action on these vectors. The related class sums are in `Lib.Adelic.Hecke.ClassSums`.
-/

noncomputable section

namespace New

open MonoidAlgebra

variable {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ M]
  (ρ : Representation ℂ G M) (K : Subgroup G)

/-- Pushing an element of `H`'s group algebra forward along `f : H →* G` and letting it act by `ρ`
is letting it act by the restricted representation `ρ ∘ f`. -/
lemma asAlgebraHom_mapDomain {H : Type*} [Group H] (f : H →* G) (a : ℂ[H]) :
    ρ.asAlgebraHom (mapDomain f a) = Representation.asAlgebraHom (ρ.comp f) a := by
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => simp [mapDomain_add, ha, hb]
  | single h c => simp

variable {ρ} in
/-- An operator that commutes with the group commutes with the group algebra. -/
lemma commute_asAlgebraHom {T : Module.End ℂ M} (hT : ∀ g : G, Commute T (ρ g)) (a : ℂ[G]) :
    Commute T (ρ.asAlgebraHom a) := by
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => simpa using ha.add_right hb
  | single g c => simpa using (hT g).smul_right c

/-- The elements of the group algebra that map `K`-fixed vectors of `ρ` to `K`-fixed vectors. -/
def levelAlgebra : Subalgebra ℂ ℂ[G] where
  carrier := {a : ℂ[G] | ∀ y ∈ levelSpace ρ K, ρ.asAlgebraHom a y ∈ levelSpace ρ K}
  mul_mem' {a b} ha hb y hy := by
    simpa using ha _ (hb y hy)
  add_mem' {a b} ha hb y hy := by
    simpa using add_mem (ha y hy) (hb y hy)
  algebraMap_mem' c y hy := by
    simpa using Submodule.smul_mem (levelSpace ρ K) c hy

variable {ρ K} in
lemma mem_levelAlgebra {a : ℂ[G]} :
    a ∈ levelAlgebra ρ K ↔ ∀ y ∈ levelSpace ρ K, ρ.asAlgebraHom a y ∈ levelSpace ρ K :=
  Iff.rfl

/-- The action of `levelAlgebra ρ K` on the `K`-fixed vectors. -/
def levelAction : levelAlgebra ρ K →ₐ[ℂ] Module.End ℂ (levelSpace ρ K) where
  toFun a := (ρ.asAlgebraHom a).restrict a.2
  map_one' := by simp [LinearMap.ext_iff, Subtype.ext_iff]
  map_mul' a b := by
    ext y
    exact LinearMap.congr_fun (map_mul ρ.asAlgebraHom a.1 b.1) y
  map_zero' := by simp [LinearMap.ext_iff, Subtype.ext_iff]
  map_add' a b := by
    ext y
    exact LinearMap.congr_fun (map_add ρ.asAlgebraHom a.1 b.1) y
  commutes' c := by
    ext y
    simp

variable {ρ K} in
/-- The operator `levelAction ρ K a` sends a `K`-fixed vector `y` to `ρ.asAlgebraHom a y`. -/
@[simp] lemma coe_levelAction_apply (a : levelAlgebra ρ K) (y : levelSpace ρ K) :
    (levelAction ρ K a y : M) = ρ.asAlgebraHom a y :=
  rfl

/-- The elements of the group algebra that keep the `K`-fixed vectors in every representation of
`G` on a complex vector space in `Type`. -/
def universalLevelAlgebra : Subalgebra ℂ ℂ[G] :=
  ⨅ (M : Type) (_ : AddCommGroup M) (_ : Module ℂ M) (ρ : Representation ℂ G M), levelAlgebra ρ K

variable {K} in
/-- An element of `ℂ[G]` lies in `universalLevelAlgebra K` iff, for every representation `ρ` of `G`
on a complex vector space in `Type`, it lies in `levelAlgebra ρ K`, i.e. keeps the `K`-fixed
vectors. -/
lemma mem_universalLevelAlgebra {a : ℂ[G]} :
    a ∈ universalLevelAlgebra K ↔ ∀ (M : Type) [AddCommGroup M] [Module ℂ M]
      (ρ : Representation ℂ G M), a ∈ levelAlgebra ρ K := by
  simp only [universalLevelAlgebra, Algebra.mem_iInf]

/-- For every representation `ρ` of `G` on a complex vector space in `Type`, the algebra
`universalLevelAlgebra K` is contained in `levelAlgebra ρ K`. -/
lemma universalLevelAlgebra_le {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ G M) :
    universalLevelAlgebra K ≤ levelAlgebra ρ K :=
  fun _ ha ↦ mem_universalLevelAlgebra.mp ha M ρ

end New

end

end GrhPort9

-- New.Spanning.Multiplicities.HeckeEigensystems
section GrhPort10

/-!
# Spherical Hecke operators away from the level, and eigensystems

The level `M` is the product of the primes `D.levelPrime 0`, `D.levelPrime 1`, and `D.chosenPlace`
runs through the chosen places above it. The spherical Hecke operators away from `M` form an algebra
that acts at once on the forms `D.principalForms V` of principal level for all hermitian spaces `V`.
It commutes with the finite group `D.chosenGL`, so it acts on the good forms `D.goodForms V`, the
image of the idempotent `D.e₀`.

## Main definitions and results

* `New.Data.sphericalAlgebra`, `New.Data.heckeAlgebra`: the spherical elements of the group algebra
  and the operators that they give; `New.Data.heckeOnGood` is the action on good forms.
* `New.Data.heckeOperator`: the operators `T_{w,i}` at the places `New.Data.IsSplitOffLevel`, as
  members of the Hecke algebra; `New.Data.principalHeckeSplit` is the operator on one space.
* `New.Data.eigenPart`: the part with a given eigensystem. The parts are independent
  (`New.Data.iSupIndep_eigenPart`), and in finite dimension they span the forms
  (`New.Data.iSup_eigenPart_eq_top`).
* `New.Data.exists_hecke_proj_eigenPart`: a Hecke operator that is `1` on one part and `0` on
  finitely many others.

Notions from other files:
* `New.Data.principalForms`: the forms on `V` of archimedean type `typeKernel D.paramW s` that are
  fixed by the principal level `J_M = D.chosenLevel` at the chosen places; `V.formRep` is the
  action of the finite adelic unitary group `G_f = Gf E n` on forms, and `K₀ = stdLevel E n` is its
  standard maximal compact subgroup.
* `New.heckeSplit`: the Hecke operator `T_{w,i}` at a split place `w`, of the double coset of
  `diag (ϖ 1_i, 1)`.
* `New.universalLevelAlgebra`: the elements of a group algebra that keep the vectors of a given
  level in every representation.
-/

noncomputable section

namespace New

open Submodule MonoidAlgebra Representation Gf Module ComplexOrder

section General

variable {E n : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype n]
  [DecidableEq n] {S : Set (FinPlace E)}

/-- A vector has level `K` (with trivial character) if and only if every element of `K` fixes it. -/
lemma mem_levelSpace_iff_forall_apply_eq {G M : Type*} [Group G] [AddCommGroup M] [Module ℂ M]
    {ρ : Representation ℂ G M} {K : Subgroup G} {y : M} :
    y ∈ levelSpace ρ K ↔ ∀ k ∈ K, ρ k y = y := by simp

/-- Let `G_f = Gf E n` be the finite adelic unitary group over the CM field `E` in the variables
indexed by `n`, let `S` be a set of finite places of `E`, and let `H = trivialOn n S` be the
subgroup of the elements with component `1` at the places of `S`. In every representation `ρ` of
`G_f`, an element `a` of the group algebra of `H` commutes with the action of each `k` that is
supported at the places of `S` and their conjugates. -/
lemma commute_asAlgebraHom_mapDomain_trivialOn {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (Gf E n) W) {k : Gf E n} (hk : k ∈ supportedOn n S)
    (a : ℂ[trivialOn n S]) :
    Commute (ρ k) (ρ.asAlgebraHom (mapDomain (trivialOn n S).subtype a)) := by
  rw [asAlgebraHom_mapDomain]
  exact commute_asAlgebraHom
    (fun g : trivialOn n S ↦ (commute_supportedOn_trivialOn hk g.prop).map ρ) a

/-- Let `G_f = Gf E n` be the finite adelic unitary group over the CM field `E` in the variables
indexed by `n`, `S` a set of finite places of `E`, and `H = trivialOn n S` the subgroup of the
elements with component `1` at the places of `S`. Let `J` be a subgroup of the maximal compact group
`K₀ = stdLevel E n` that contains `K₀ ∩ H`. If an element `a` of `ℂ[H]` keeps the vectors fixed by
`K₀ ∩ H` in every representation of `H`, then its image in `ℂ[G_f]` keeps the vectors fixed by `J`
in every representation of `G_f`. -/
lemma mapDomain_mem_universalLevelAlgebra {J : Subgroup (Gf E n)} (hJ_le : J ≤ stdLevel E n)
    (hJ_ge : stdLevel E n ⊓ trivialOn n S ≤ J) {a : ℂ[trivialOn n S]}
    (ha : a ∈ universalLevelAlgebra ((stdLevel E n).subgroupOf (trivialOn n S))) :
    mapDomain (trivialOn n S).subtype a ∈ universalLevelAlgebra J := by
  refine mem_universalLevelAlgebra.2 fun W _ _ ρ ↦ mem_levelAlgebra.2 fun y hy ↦
    mem_levelSpace_iff_forall_apply_eq.2 fun k hk ↦ ?_
  rw [mem_levelSpace_iff_forall_apply_eq] at hy
  set T : End ℂ W := ρ.asAlgebraHom (mapDomain (trivialOn n S).subtype a) with hT
  -- Split `k ∈ J` as `u v` with `u` at `S` and `v ∈ K₀ ∩ H`; then `v` and `u` lie in `J`.
  obtain ⟨u, hu, v, hv, rfl, h_int⟩ := exists_supportedOn_mul_trivialOn S k
  have hv_int : v ∈ stdLevel E n := (h_int (hJ_le hk)).right
  have hu_mem : u ∈ J := (J.mul_mem_cancel_right (hJ_ge ⟨hv_int, hv⟩)).1 hk
  -- The vector `y` is fixed by `K₀ ∩ H`, hence so is `T y`.
  have hTy_off : T y ∈ levelSpace (ρ.comp (trivialOn n S).subtype)
      ((stdLevel E n).subgroupOf (trivialOn n S)) := by
    rw [hT, asAlgebraHom_mapDomain]
    exact mem_levelAlgebra.1 (universalLevelAlgebra_le _ _ ha) y
      (mem_levelSpace_iff_forall_apply_eq.2 fun z hz ↦ hy z (hJ_ge ⟨hz, z.prop⟩))
  have h_comm : Commute (ρ u) T := commute_asAlgebraHom_mapDomain_trivialOn ρ hu a
  have hv_fix : ρ v (T y) = T y := mem_levelSpace_iff_forall_apply_eq.1 hTy_off ⟨v, hv⟩ hv_int
  calc ρ (u * v) (T y) = ρ u (T y) := by rw [map_mul, End.mul_apply, hv_fix]
    _ = T y := by rw [← End.mul_apply, h_comm, End.mul_apply, hy u hu_mem]

end General

namespace Data

variable {P : Parameters} (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)

/-- The level `M` is the product of the two primes `D.levelPrime 0` and `D.levelPrime 1`, and the
places `D.chosenPlace x` are the chosen places of `D.E` above them. The Hecke operators are read at
the finite places `w` that are split (`star w ≠ w`, where `star w` is the complex conjugate) and are
neither a chosen place nor the conjugate of one. In this file, "not above `M`" and "away from `M`"
refer to the places that are neither chosen nor conjugate to a chosen one. -/
structure IsSplitOffLevel (w : FinPlace D.E) : Prop where
  /-- The place `w` differs from its conjugate. -/
  isSplit : w.IsSplit
  /-- The place `w` is neither a chosen place nor the conjugate of one. -/
  notMem_conjClosure : w ∉ (Set.range D.chosenPlace).conjClosure

/-- If the place `w` is split and neither it nor its conjugate is a chosen place above the level
`M`, then the same holds of the conjugate `star w`. -/
protected lemma IsSplitOffLevel.star {D : Data P} {w : FinPlace D.E}
    (hw : D.IsSplitOffLevel w) : D.IsSplitOffLevel (star w) where
  isSplit h_eq := hw.isSplit (star_injective h_eq)
  notMem_conjClosure h_mem := hw.notMem_conjClosure <| by
    simpa only [Set.mem_union, Set.mem_preimage, star_star, or_comm] using h_mem

/-- The group `G^M` of the elements of the finite adelic unitary group `G_f` that have component
`1` at the chosen places above `M`. -/
abbrev offLevelGroup : Subgroup (Gf D.E D.RowIndex) :=
  trivialOn D.RowIndex (Set.range D.chosenPlace)

/-- If `w` is split and neither it nor its conjugate is a chosen place above the level `M`, the
embedding `ofSplitPlace` of `GL(E_w)` in the finite adelic unitary group `G_f`, at the places `w`
and `star w`, has its image in the group `G^M = D.offLevelGroup` of the elements that are `1` at
every chosen place. -/
lemma IsSplitOffLevel.ofSplitPlace_mem {D : Data P} {w : FinPlace D.E} (hw : D.IsSplitOffLevel w)
    (g : GL D.RowIndex (LocField w)) : ofSplitPlace hw.isSplit g ∈ D.offLevelGroup := by
  obtain ⟨hw_off, hw_star_off⟩ : w ∉ Set.range D.chosenPlace ∧ star w ∉ Set.range
    D.chosenPlace := by
    simpa only [Set.mem_union, Set.mem_preimage, not_or] using hw.notMem_conjClosure
  exact mem_trivialOn.2 fun u hu ↦ atPlace_ofSplitPlace_of_ne hw.isSplit g
    (ne_of_mem_of_not_mem hu hw_off) fun h_eq ↦ hw_star_off (by simpa [← h_eq] using hu)

/-- If `w` is split and not above `M`, the forms of principal level are spherical at `w`, that is,
fixed by the part of `K₀` supported at `w` and its conjugate. -/
lemma principalForms_le_sphericalAt {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) :
    D.principalForms V ≤ sphericalAt (V.formRep (typeKernel D.paramW s)) w :=
  levelSpace_anti (maxCompactAt_le_levelOf hw.notMem_conjClosure)

/-- Let `w` be a split place such that neither it nor its conjugate is a chosen place above the
level `M`. The Hecke operator `T_{w,i}` keeps the forms of principal level on `V`. -/
lemma heckeSplit_mem_principalForms {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ)
    {y : V.Form (typeKernel D.paramW s)} (hy : y ∈ D.principalForms V) :
    heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i y ∈ D.principalForms V :=
  heckeSplit_mem_levelSpace hw.isSplit i (D.principalForms_le_sphericalAt V hw hy)
    levelOf_le_stdLevel hy

/-- The restriction of the Hecke operator `T_{w,i}` to the forms of principal level on `V`, at a
split place `w` such that neither it nor its conjugate is a chosen place above the level `M`. -/
def principalHeckeSplit {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ) :
    End ℂ (D.principalForms V) :=
  (heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i).restrict
    fun _ hy ↦ D.heckeSplit_mem_principalForms V hw i hy

lemma coe_principalHeckeSplit_apply {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ)
    (y : D.principalForms V) :
    (D.principalHeckeSplit V hw i y).val =
      heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i y := rfl

/-- The spherical elements away from `M`: the elements of the group algebra of
`G^M = D.offLevelGroup` that keep the vectors fixed by the principal level `J_M = D.chosenLevel` in
every representation of `G_f`. -/
def sphericalAlgebra : Subalgebra ℂ ℂ[D.offLevelGroup] :=
  (universalLevelAlgebra D.chosenLevel).comap (mapDomainAlgHom ℂ ℂ D.offLevelGroup.subtype)

lemma mem_sphericalAlgebra {a : ℂ[D.offLevelGroup]} :
    a ∈ D.sphericalAlgebra ↔
      mapDomain D.offLevelGroup.subtype a ∈ universalLevelAlgebra D.chosenLevel := Iff.rfl

/-- An element `a` of the group algebra of `G^M = D.offLevelGroup`, the elements of the finite
adelic unitary group `G_f` that are `1` at the chosen places above the level `M`, is spherical away
from `M` as soon as it keeps the vectors fixed by `K₀ ∩ G^M` in every representation of `G^M`. -/
lemma mem_sphericalAlgebra_of_mem_universalLevelAlgebra {a : ℂ[D.offLevelGroup]}
    (ha : a ∈ universalLevelAlgebra ((stdLevel D.E D.RowIndex).subgroupOf D.offLevelGroup)) :
    a ∈ D.sphericalAlgebra :=
  D.mem_sphericalAlgebra.2
    (mapDomain_mem_universalLevelAlgebra levelOf_le_stdLevel inf_trivialOn_le_levelOf ha)

/-- The spherical Hecke operators away from `M`: the families `T` of operators `T V` on the forms of
principal level of all hermitian spaces `V` that are given by one spherical element `a` of the group
algebra of `G^M = D.offLevelGroup`. -/
def heckeAlgebra : Subalgebra ℂ
    (∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s), End ℂ (D.principalForms V)) where
  carrier := {T | ∃ a ∈ D.sphericalAlgebra,
    ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) (y : D.principalForms V),
      (T V y).val = (V.formRep (typeKernel D.paramW s)).asAlgebraHom
        (mapDomain D.offLevelGroup.subtype a) y}
  mul_mem' := by
    rintro S T ⟨a, ha, hS⟩ ⟨b, hb, hT⟩
    exact ⟨a * b, mul_mem ha hb,
      fun V y ↦ by simp only [mapDomain_mul, map_mul, End.mul_apply, Pi.mul_apply, hS, hT]⟩
  add_mem' := by
    rintro S T ⟨a, ha, hS⟩ ⟨b, hb, hT⟩
    exact ⟨a + b, add_mem ha hb, fun V y ↦ by simp [mapDomain_add, hS, hT]⟩
  algebraMap_mem' c := ⟨c • 1, D.sphericalAlgebra.smul_mem (one_mem _) c,
    fun V y ↦ by simp [one_def, Algebra.algebraMap_eq_smul_one]⟩

/-- Let `G^M = D.offLevelGroup` be the group of the finite adelic elements that are `1` at the
chosen places above the level `M`. A family `T` of operators on the forms of principal level of all
hermitian spaces `V` lies in the Hecke algebra if and only if one spherical element acts as `T V`
for every `V`. -/
lemma mem_heckeAlgebra
    {T : ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s), End ℂ (D.principalForms V)} :
    (fun {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) ↦ T V) ∈ D.heckeAlgebra ↔
      ∃ a ∈ D.sphericalAlgebra,
        ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) (y : D.principalForms V),
          (T V y).val = (V.formRep (typeKernel D.paramW s)).asAlgebraHom
            (mapDomain D.offLevelGroup.subtype a) y := Iff.rfl

/-- Let `G^M = D.offLevelGroup` be the group of the elements of `G_f` that are `1` at the chosen
places, the prime divisors of `D.piM`. Let `a` be a spherical element of its group algebra. Then `a`
gives a member `T` of the Hecke algebra `D.heckeAlgebra`. On each hermitian space `V` with signs `s`
at the infinite places, `T` acts on `D.principalForms V` as `a` does through `V.formRep`. -/
lemma exists_heckeAlgebra_eq_asAlgebraHom {a : ℂ[D.offLevelGroup]} (ha : a ∈ D.sphericalAlgebra) :
    ∃ T : D.heckeAlgebra,
      ∀ {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) (y : D.principalForms V),
        (T.val V y).val = (V.formRep (typeKernel D.paramW s)).asAlgebraHom
          (mapDomain D.offLevelGroup.subtype a) y := by
  have h_level {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) :
      mapDomain D.offLevelGroup.subtype a ∈
        levelAlgebra (V.formRep (typeKernel D.paramW s)) D.chosenLevel :=
    universalLevelAlgebra_le _ _ (D.mem_sphericalAlgebra.1 ha)
  let T {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) : End ℂ (D.principalForms V) :=
    ((V.formRep (typeKernel D.paramW s)).asAlgebraHom
      (mapDomain D.offLevelGroup.subtype a)).restrict (mem_levelAlgebra.1 (h_level V))
  -- By the definition of the restriction, each operator of this family acts as the element.
  exact ⟨⟨T, D.mem_heckeAlgebra.2 ⟨a, ha, fun _ _ ↦ rfl⟩⟩, fun _ _ ↦ rfl⟩

/-- Let `w` be a split place of `D.E` such that neither `w` nor its conjugate is a chosen place
above the level `M`, and let `G^M = D.offLevelGroup` be the elements of the finite adelic unitary
group `G_f` that are `1` at the chosen places. One element `a ∈ ℂ[G^M]` acts as the Hecke operator
`T_{w,i}` in every representation `ρ` of `G_f`, on any complex vector space `W`. -/
lemma exists_asAlgebraHom_eq_heckeSplit {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ) :
    ∃ a : ℂ[D.offLevelGroup], ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (Gf D.E D.RowIndex) W),
      ρ.asAlgebraHom (mapDomain D.offLevelGroup.subtype a) = heckeSplit ρ hw.isSplit i := by
  -- Apply the operator of the regular representation of `G^M` to `1`.
  let ι : GL D.RowIndex (LocField w) →* D.offLevelGroup :=
    (ofSplitPlace hw.isSplit).codRestrict D.offLevelGroup hw.ofSplitPlace_mem
  refine ⟨heckeGL ((leftRegular ℂ D.offLevelGroup).comp ι) i 1,
    fun M _ _ ρ ↦ LinearMap.ext fun y ↦ ?_⟩
  rw [asAlgebraHom_mapDomain]
  -- Both sides are the sum of `ρ (ofSplitPlace g) y` over the cosets `g K_w` in the double coset.
  simp [ι, heckeSplit, heckeGL, heckeFun_eq_sum_toFinset, one_def]

/-- Let `w` be a split place of `D.E` such that neither `w` nor its conjugate is a chosen place
above the level `M`, and let `T_{w,i}` be the Hecke operator of the double coset of
`diag (ϖ 1_i, 1)` at `w`. The family of its restrictions `D.principalHeckeSplit V hw i` to the forms
of principal level, as `V` runs over the hermitian spaces, lies in `D.heckeAlgebra`: one spherical
element of the group algebra of `D.offLevelGroup` gives all of them. -/
lemma principalHeckeSplit_mem_heckeAlgebra {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ) :
    (fun {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s) ↦ D.principalHeckeSplit V hw i) ∈
      D.heckeAlgebra := by
  -- One element `a` of the group algebra of `G^M` acts as `T_{w,i}` in every representation.
  obtain ⟨a, ha⟩ : ∃ a : ℂ[D.offLevelGroup], ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (Gf D.E D.RowIndex) W),
      ρ.asAlgebraHom (mapDomain D.offLevelGroup.subtype a) = heckeSplit ρ hw.isSplit i :=
    D.exists_asAlgebraHom_eq_heckeSplit hw i
  have h_sph : a ∈ D.sphericalAlgebra := by
    refine D.mem_sphericalAlgebra.2 (mem_universalLevelAlgebra.2 fun W _ _ ρ ↦
      mem_levelAlgebra.2 fun y hy ↦ ?_)
    have hy_sph : y ∈ sphericalAt ρ w :=
      levelSpace_anti (maxCompactAt_le_levelOf hw.notMem_conjClosure) hy
    rw [ha]
    exact heckeSplit_mem_levelSpace hw.isSplit i hy_sph levelOf_le_stdLevel hy
  exact D.mem_heckeAlgebra.2 ⟨a, h_sph, fun V y ↦ by rw [ha, coe_principalHeckeSplit_apply]⟩

open scoped Classical in
/-- The Hecke operator `T_{w,i}`, as a member of the Hecke algebra, for `x = (w, i)` with `w` split
and not above `M`; it is `0` at the other places. -/
def heckeOperator (x : FinPlace D.E × ℕ) : D.heckeAlgebra :=
  if hx : D.IsSplitOffLevel x.1 then
    ⟨fun V ↦ D.principalHeckeSplit V hx x.2, D.principalHeckeSplit_mem_heckeAlgebra hx x.2⟩
  else 0

/-- At a split place `w` not above `M`, `D.heckeOperator (w, i)` acts on forms as `T_{w,i}`. -/
lemma coe_heckeOperator_apply {w : FinPlace D.E} (hw : D.IsSplitOffLevel w) (i : ℕ)
    (y : D.principalForms V) :
    ((D.heckeOperator (w, i)).val V y).val =
      heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i y := by
  rw [heckeOperator, dite_eq_left hw, coe_principalHeckeSplit_apply]

/-- The part of the forms of principal level on `V` for the eigensystem `p`: the forms on which
each `D.heckeOperator (w, i)` acts by the scalar `p (w, i)`. -/
def eigenPart (p : FinPlace D.E × ℕ → ℂ) : Submodule ℂ (D.principalForms V) :=
  ⨅ x : FinPlace D.E × ℕ, ((D.heckeOperator x).val V).eigenspace (p x)

lemma mem_eigenPart {p : FinPlace D.E × ℕ → ℂ} {y : D.principalForms V} :
    y ∈ D.eigenPart V p ↔ ∀ x : FinPlace D.E × ℕ, (D.heckeOperator x).val V y = p x • y := by
  simp only [eigenPart, mem_iInf, End.mem_eigenspace_iff]

/-- Let `w` be a split place such that neither it nor its conjugate is a chosen place above the
level `M`, let `q` be the norm of `w` and `r` the number of elements of `D.RowIndex`, the rank of
`V`. A form `y` of principal level with Hecke eigensystem `p` is spherical at `w`, and for each
complex `X` the operator `∑_{i ≤ r} (-X)^i q^{i(i-1)/2} T_{w,i}`, the Hecke polynomial at `X`,
multiplies it by `∑_{i ≤ r} (-X)^i q^{i(i-1)/2} p (w, i)`. -/
lemma hasHeckePolynomial_of_mem_eigenPart {p : FinPlace D.E × ℕ → ℂ} {y : D.principalForms V}
    {w : FinPlace D.E} (hy : y ∈ D.eigenPart V p) (hw : D.IsSplitOffLevel w) :
    HasHeckePolynomial (V.formRep (typeKernel D.paramW s)) hw.isSplit
      (heckePolyEval D.RowIndex w fun i : ℕ ↦ p (w, i)) y.val :=
  hasHeckePolynomial_of_heckeSplit (D.principalForms_le_sphericalAt V hw y.prop) fun i ↦ by
    rw [← D.coe_heckeOperator_apply V hw, (D.mem_eigenPart V).1 hy, coe_smul]

/-- Let `T` be in the Hecke algebra, `T_x = D.heckeOperator x` for a pair `x = (w, i)`, and `a, b`
complex numbers. On a form `y` of principal level with eigensystem `d`, the operator
`a (T T_x - b T)` acts as `a (d x - b) T`. -/
lemma smul_mul_heckeOperator_sub_smul_apply {d : FinPlace D.E × ℕ → ℂ} {y : D.principalForms V}
    (hy : y ∈ D.eigenPart V d) (T : D.heckeAlgebra) (x : FinPlace D.E × ℕ) (a b : ℂ) :
    (a • (T * D.heckeOperator x - b • T)).val V y = (a * (d x - b)) • T.val V y := by
  simp [(D.mem_eigenPart V).1 hy x, ← sub_smul, ← mul_smul]

open scoped Classical in
/-- For an eigensystem `q` and a finite set `F` of eigensystems, one member `T` of the Hecke algebra
is, on all `V`, the identity on the forms with eigensystem `q` and zero on those with an eigensystem
`d ∈ F` other than `q`. -/
lemma exists_hecke_proj_eigenPart (q : FinPlace D.E × ℕ → ℂ) (F : Finset (FinPlace D.E × ℕ → ℂ)) :
    ∃ T : D.heckeAlgebra, ∀ d ∈ insert q F,
      ∀ {s : D.RowIndex → ℤˣ} {V : Space D.E D.RowIndex s}, ∀ y ∈ D.eigenPart V d,
        T.val V y = if d = q then y else 0 := by
  induction F using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert e F _ ih =>
    obtain ⟨T, hT⟩ := ih
    by_cases he_eq_q : e = q
    · exact ⟨T, by rwa [he_eq_q, Finset.insert_idem]⟩
    -- Choose `x` with `e x ≠ q x` and multiply by `(T_x - e x) / (q x - e x)`, which is `1` on the
    -- `q`-part and `0` on the `e`-part.
    obtain ⟨x, hx⟩ : ∃ x : FinPlace D.E × ℕ, q x ≠ e x := Function.ne_iff.1 (Ne.symm he_eq_q)
    refine ⟨(q x - e x)⁻¹ • (T * D.heckeOperator x - e x • T), fun d hd s V y hy ↦ ?_⟩
    rw [D.smul_mul_heckeOperator_sub_smul_apply V hy]
    obtain rfl | hd_ne_e := eq_or_ne d e
    · simp [he_eq_q]
    rw [hT d (by simpa [hd_ne_e] using hd) y hy]
    by_cases hd_eq_q : d = q <;> simp [hd_eq_q, sub_ne_zero.2 hx]

/-- An element `g` of `D.chosenGL` acts on forms of principal level through its integral lift
`liftResidue g` to `G_f`. -/
lemma coe_principalRep_apply (g : D.chosenGL) (y : D.principalForms V) :
    (D.principalRep V g y).val = V.formRep (typeKernel D.paramW s) (liftResidue g).val y := rfl

/-- The lift to the group algebra of `G_f` of an element of the group algebra of the finite group
`D.chosenGL`: each group element is replaced by an integral lift that is `1` off `M`. -/
def liftGroupAlgebra (x : ℂ[D.chosenGL]) : ℂ[Gf D.E D.RowIndex] :=
  mapDomain (fun g ↦ (liftResidue g).val) x

lemma liftGroupAlgebra_add (x x' : ℂ[D.chosenGL]) :
    D.liftGroupAlgebra (x + x') = D.liftGroupAlgebra x + D.liftGroupAlgebra x' := mapDomain_add ..

/-- An element `x` of the group algebra of `D.chosenGL` acts on forms of principal level through its
lift to the group algebra of `G_f`. -/
lemma coe_principalRep_asAlgebraHom_apply (x : ℂ[D.chosenGL]) (y : D.principalForms V) :
    ((D.principalRep V).asAlgebraHom x y).val =
      (V.formRep (typeKernel D.paramW s)).asAlgebraHom (D.liftGroupAlgebra x) y := by
  induction x using induction_linear with
  | zero => simp [liftGroupAlgebra]
  | add x x' hx hx' => simp [liftGroupAlgebra_add, hx, hx']
  | single g c => simp [liftGroupAlgebra, coe_principalRep_apply]

/-- The integral lift `liftResidue g` of `g : D.chosenGL` normalises the principal level
`D.chosenLevel`. So in every representation `ρ` of `G_f` it maps `levelSpace ρ D.chosenLevel`, the
vectors fixed by that level, into itself. -/
lemma liftResidue_apply_mem_levelSpace {M : Type} [AddCommGroup M] [Module ℂ M]
    {ρ : Representation ℂ (Gf D.E D.RowIndex) M} (g : D.chosenGL) {y : M}
    (hy : y ∈ levelSpace ρ D.chosenLevel) :
    ρ (liftResidue g).val y ∈ levelSpace ρ D.chosenLevel := by
  -- The representation `levelRep` of `D.chosenGL` on these vectors lets `g` act by
  -- `ρ (liftResidue g)`.
  let π : Representation ℂ D.chosenGL (levelSpace ρ D.chosenLevel) :=
    levelRep ρ (1 : (⊥ : Subgroup D.chosenGL) →* ℂ) (.id D.chosenGL) (by simp)
  exact (π g ⟨y, hy⟩).prop

/-- The lift to `G_f` of an element of the group algebra of `D.chosenGL` keeps the vectors fixed by
the principal level `D.chosenLevel` in every representation. -/
lemma liftGroupAlgebra_mem_universalLevelAlgebra (x : ℂ[D.chosenGL]) :
    D.liftGroupAlgebra x ∈ universalLevelAlgebra D.chosenLevel := by
  induction x using induction_linear with
  | zero => simp [liftGroupAlgebra]
  | add x x' hx hx' => simpa only [liftGroupAlgebra_add] using add_mem hx hx'
  | single g c =>
    refine mem_universalLevelAlgebra.2 fun M _ _ ρ ↦ mem_levelAlgebra.2 fun y hy ↦ ?_
    simpa [liftGroupAlgebra] using smul_mem _ c (D.liftResidue_apply_mem_levelSpace g hy)

/-- Let `D.chosenGL` be the finite group `∏ GL(𝔽_w)` over the chosen places `w` above the two primes
of the level `M`, with `𝔽_w` the residue field and rows indexed by `D.RowIndex`. The action of every
`x` of its group algebra commutes with every member `T` of `D.heckeAlgebra`, the spherical Hecke
operators away from `M`, which are given by elements of `G_f` that are `1` at the chosen places. -/
lemma commute_heckeAlgebra_principalRep (T : D.heckeAlgebra) (x : ℂ[D.chosenGL]) :
    Commute (T.val V) ((D.principalRep V).asAlgebraHom x) := by
  obtain ⟨a, -, ha⟩ := D.mem_heckeAlgebra.1 T.prop
  refine commute_asAlgebraHom (fun g : D.chosenGL ↦ ?_) x
  -- `T` acts as `A`, from `G^M`, and `g` as `ρ (liftResidue g).val`, whose lift `liftResidue g` is
  -- `1` off `M`; these commute.
  set ρ := V.formRep (typeKernel D.paramW s)
  let A : End ℂ (V.Form (typeKernel D.paramW s)) :=
    ρ.asAlgebraHom (mapDomain D.offLevelGroup.subtype a)
  have h_comm : Commute (ρ (liftResidue g).val) A :=
    commute_asAlgebraHom_mapDomain_trivialOn ρ (liftResidue_mem_supportedOn g) a
  ext y : 2
  calc ((T.val V * D.principalRep V g) y).val = A (ρ (liftResidue g).val y) := by
        rw [End.mul_apply, ha, D.coe_principalRep_apply]
    _ = ρ (liftResidue g).val (A y) := by rw [← End.mul_apply, ← h_comm.eq, End.mul_apply]
    _ = ((D.principalRep V g * T.val V) y).val := by
        rw [End.mul_apply, D.coe_principalRep_apply, ha]

/-- A spherical Hecke operator away from `M` preserves the good forms of `V`, the image of the
idempotent `D.e₀` in the forms of principal level. This is the resulting action of the Hecke
algebra on the good forms. -/
def heckeOnGood : D.heckeAlgebra →* End ℂ (D.goodForms V) where
  toFun T := (T.val V).restrict <| by
    -- The good forms are the range of `e₀`, which commutes with `T`.
    rintro _ ⟨y, rfl⟩
    exact ⟨T.val V y, LinearMap.congr_fun (D.commute_heckeAlgebra_principalRep V T D.e₀).eq.symm y⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- On good forms a member of the Hecke algebra acts as it does on the forms of principal level. -/
lemma coe_heckeOnGood_apply (T : D.heckeAlgebra) (y : D.goodForms V) :
    (D.heckeOnGood V T y).val = T.val V y := rfl

/-- The forms of principal level with eigensystem `p` are stable under the group algebra of
`D.chosenGL`. -/
lemma principalRep_mem_eigenPart {p : FinPlace D.E × ℕ → ℂ} {y : D.principalForms V}
    (hy : y ∈ D.eigenPart V p) (x : ℂ[D.chosenGL]) :
    (D.principalRep V).asAlgebraHom x y ∈ D.eigenPart V p := by
  refine (D.mem_eigenPart V).2 fun z ↦ ?_
  rw [← End.mul_apply, (D.commute_heckeAlgebra_principalRep V _ x).eq, End.mul_apply,
    (D.mem_eigenPart V).1 hy z, map_smul]

/-- The parts of the forms of principal level for the Hecke eigensystems are independent, so their
sum is direct. -/
lemma iSupIndep_eigenPart : iSupIndep (D.eigenPart V) :=
  iSupIndep.iInf _ fun x ↦ End.eigenspaces_iSupIndep ((D.heckeOperator x).val V)

/-- If the forms of principal level on `V` are finite-dimensional, only finitely many Hecke
eigensystems occur in a subspace `N`. -/
lemma finite_setOf_inf_eigenPart_ne_bot [Module.Finite ℂ (D.principalForms V)]
    (N : Submodule ℂ (D.principalForms V)) :
    {p : FinPlace D.E × ℕ → ℂ | N ⊓ D.eigenPart V p ≠ ⊥}.Finite :=
  finite_ne_bot_of_iSupIndep ((D.iSupIndep_eigenPart V).mono fun _ ↦ inf_le_right)

/-- Let `y` be a form of principal level on `V` that is an eigenvector of the Hecke operator
`T_{w,i}` for every `i` and every split place `w` away from the level `M`. Then `y` lies in
`D.eigenPart V p` for some eigensystem `p`. -/
lemma exists_mem_eigenPart_of_heckeSplit_eq_smul {y : D.principalForms V}
    (hy : ∀ (w : FinPlace D.E) (hw : D.IsSplitOffLevel w) (i : ℕ), ∃ c : ℂ,
      heckeSplit (V.formRep (typeKernel D.paramW s)) hw.isSplit i y = c • y.val) :
    ∃ p : FinPlace D.E × ℕ → ℂ, y ∈ D.eigenPart V p := by
  have h_eigen (x : FinPlace D.E × ℕ) : ∃ c : ℂ, (D.heckeOperator x).val V y = c • y := by
    obtain ⟨w, i⟩ := x
    by_cases hw : D.IsSplitOffLevel w
    · obtain ⟨c, hc⟩ := hy w hw i
      exact ⟨c, Subtype.ext (by rw [D.coe_heckeOperator_apply V hw, hc, coe_smul])⟩
    · exact ⟨0, by simp [heckeOperator, hw]⟩
  choose p hp using h_eigen
  exact ⟨p, (D.mem_eigenPart V).2 hp⟩

/-- Let `D` be admissible data with CM field `E = D.E`, and `V` a hermitian space over `E` with
signs `s` at the infinite places. An eigensystem `p` assigns a complex number `p (w, i)` to each
finite place `w` of `E` and natural number `i`, and `D.eigenPart V p` consists of the forms of
principal level on `V` on which each `D.heckeOperator (w, i)` acts by `p (w, i)`. If the forms of
principal level on `V` are finite-dimensional, they are the sum of these parts over all `p`. -/
lemma iSup_eigenPart_eq_top (D : Data P) {s : D.RowIndex → ℤˣ} (V : Space D.E D.RowIndex s)
    [Module.Finite ℂ (D.principalForms V)] :
    ⨆ p : FinPlace D.E × ℕ → ℂ, D.eigenPart V p = ⊤ := by
  -- By the spectral theorem for the commuting normal operators `T_{w,i}`, the forms of principal
  -- level lie in the span of their joint eigenvectors.
  let ρ := V.formRep (typeKernel D.paramW s)
  let I : Type := {w : FinPlace D.E // D.IsSplitOffLevel w} × ℕ
  have h_unitary : IsUnitary ρ (innerₛₗ ℂ) := ⟨fun z hz ↦ by simp [hz], V.inner_formRep⟩
  have h_span : D.principalForms V ≤ span ℂ {z | z ∈ D.principalForms V ∧
      ∃ c : I → ℂ, ∀ x : I, heckeSplit ρ x.1.prop.isSplit x.2 z = c x • z} :=
    h_unitary.le_span_hecke_eigenvectors (fun w hw ↦ ⟨hw.isSplit, hw.star⟩)
      (fun w hw ↦ D.principalForms_le_sphericalAt V hw)
      fun w hw i z hz ↦ D.heckeSplit_mem_principalForms V hw i hz
  rw [eq_top_iff, ← map_le_map_iff_of_injective (D.principalForms V).injective_subtype,
    map_subtype_top]
  refine h_span.trans (span_le.2 ?_)
  -- Each joint eigenvector `z` lies in the part of some eigensystem.
  rintro z ⟨hz, c, hc⟩
  obtain ⟨p, hp⟩ := D.exists_mem_eigenPart_of_heckeSplit_eq_smul V (y := ⟨z, hz⟩)
    fun w hw i ↦ ⟨c (⟨w, hw⟩, i), hc (⟨w, hw⟩, i)⟩
  exact mem_map_of_mem (mem_iSup_of_mem p hp)

end Data

end New

end

end GrhPort10
