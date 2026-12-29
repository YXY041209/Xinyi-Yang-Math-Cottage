module

public import GrhPort.G418_11
public import GrhPort.G351_7
public import GrhPort.G364_8
public import GrhPort.G430_11
public import GrhPort.G477_5

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- Lib.SiegelWeil.Tower.ConstantTerm
section GrhPort0

/-!
# The constant term of a theta integral, unfolded along isotropic lines

The constant term, along an isotropic line of the source space `W'`, of the theta kernel and of the
theta integral over the unitary group of the target space.

* `New.Exchange.constTermAt`: the term of a rational vector of the target; it is 0 unless the vector
  is isotropic.
* `New.Exchange.hasSum_constTermAt`, `New.Exchange.integral_thetaIntegral_lineRadical`: the constant
  term of the theta kernel is the sum of these, and, if the kernel is bounded on the target group
  (`IsTargetBounded`), that of the theta integral is the integral of this sum over the target group.
* `New.Exchange.radicalSubgroup`, `New.Exchange.radicalHaar`: the radical of the stabiliser of a
  line of the target space and its Haar measure; `New.Exchange.lintegral_radicalHaar_conj_lineLevi`
  gives the module of conjugation by the Levi factor.
* `New.Exchange.exists_unfold_constant_term`: if the term of the zero vector vanishes and the
  integrand is integrable, the sum unfolds along the isotropic lines (one orbit, by Witt's theorem)
  to an integral in Iwasawa coordinates.

Throughout, `A : W'.Splitting W Unit` writes the source space `W'` as a hyperbolic plane plus `W`.
Where the target space is `V'`, it is split in the same way by `X : V'.Splitting V Unit`, and
`splittingLine X` is the isotropic line spanned by the vector `X.k`. The bracket `[U(V)]` denotes
the quotient of the adelic unitary group `G E t` of `V` by its rational points.

Notions from other files:
* `New.Space.Splitting`: A decomposition V = (lE^p ⊕ kE^p) ⊥ iV₀ over E: isotropic frames l, k with
  l*Jk = 1, an isometry i from V₀ orthogonal to both, and rk V = rk V₀ + 2p.
* `New.Space.Splitting.radicalElement`, `New.Exchange.lineRadical`, `New.Exchange.lineLevi`:
  elements of the unipotent radical and of the Levi factor of the stabiliser of the isotropic line.
* `New.Space.Splitting.homSlice`: The term f[x], a datum on Hom(W, V), of a datum f on Hom(W', V)
  at the value x on k; θ(f) is the sum of the θ(f[x]) over rational x, and
  `New.Space.Splitting.thetaTerm` is θ((ω(g, h) f)[x]), with ω the Weil representation
  `New.pairWeil` of the pair.
* `New.pairTheta`, `New.Exchange.thetaIntegral`: the theta kernel θ(ω(g, h) f) and its integral
  over h in [U(V)].
* `New.Exchange.lineTerm`: for an adele ξ, the map `lineTerm A X true ξ` from data on Hom(W', V') to
  data on Hom(W, V) sends f to the zero term (the mean along the line of `X`) of the term
  f[ξ • X.k]; the model `false` does the same with the roles of the two lines exchanged.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` for sources.
-/

noncomputable section

namespace New.Exchange

open Matrix MeasureTheory Measure Units MulAction Space Splitting Submodule Pointwise Function Equiv
  WeilData

variable {E : Type} [Field E] [CMType E] [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
  (a b : AutChar E)

/-- The probability measure on the parameters of `lineRadical`: the product of the measures of
adelic matrices modulo rational matrices. Integration against it is the mean over the radical of
the stabiliser of the line modulo its rational points, that is, the constant term. -/
abbrev radicalMeasure : Measure (Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E)) :=
  (ratMatrices E n Unit).quotMeasure.prod (ratMatrices E Unit Unit).quotMeasure

open scoped Classical in
/-- The term of the rational vector `x` of `V` in the constant term along the line of `A`: zero
unless `x` is isotropic, and then the mean of the term of `x` in the theta kernel of `f` over the
radical modulo its centre and its rational points. -/
def constTermAt (x : Matrix r Unit E) (f : 𝒮 (W'.hom V)) : ℂ :=
  if xᴴ * V.J * x = 0 then
    ⨍ y : Matrix n Unit (𝔸 E), A.thetaTerm V 1 1 f (lineRadical A (y, 0)) x 1
      ∂(ratMatrices E n Unit).quotMeasure
  else 0

/-- The term of the rational vector `x` in the theta kernel at the point `lineRadical A q` of the
radical: the central coordinate `q.2` acts by the character `ψ (tr (xᴴ J x q.2))`, where `ψ` is the
standard additive character and `J` the Gram matrix of `V`, and `q.1` gives the point at which the
term `f[x] = A.homSlice V (V.x⁻¹ x) f` is evaluated. The matrices `V.x⁻¹` and `W.x⁻¹` pass to the
adelic coordinates in which the forms are the standard ones, `stdForm`; `matrixToVec` flattens a
matrix to a vector. The right side does not involve the characters `a`, `b`. -/
lemma thetaTerm_lineRadical (x : Matrix r Unit E) (f : 𝒮 (W'.hom V))
    (q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E)) :
    A.thetaTerm V a b f (lineRadical A q) x 1 =
      (stdAddChar E (q.2 * (xᴴ * V.J * x).map toAdele).trace : ℂ) *
        A.homSlice V (V.x⁻¹.val * x.map toAdele) f
          (matrixToVec (V.x⁻¹.val * x.map toAdele * (W.x⁻¹.val * q.1)ᴴ * stdForm E s)) := by
  -- `θ` is evaluation at `0`, and the Heisenberg operator `ϱ` translates the argument.
  rw [Splitting.thetaTerm, homSlice_radicalElement, gram_at_point_eq_map]
  simp [← mul_assoc, ← map_mul, theta_apply, rho_apply, Heisenberg.beta_zero_left]

/-- The term `constTermAt A x f` is the integral of the term of `x` in the theta kernel of `f` over
the whole radical modulo its rational points, for any automorphic characters `a` and `b`. -/
lemma constTermAt_eq_integral (x : Matrix r Unit E) (f : 𝒮 (W'.hom V)) :
    constTermAt A x f = ∫ q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E),
      A.thetaTerm V a b f (lineRadical A q) x 1 ∂radicalMeasure := by
  classical
  -- The indicator of `xᴴ * V.J * x = 0` is the mean of the character `ψ (tr (xᴴ * V.J * x * z))`
  -- of `z`, so the left side is an integral over the product.
  have h_indicator : (if xᴴ * V.J * x = 0 then 1 else 0 : ℂ) =
      ∫ z : Matrix Unit Unit (𝔸 E), (stdAddChar E ((xᴴ * V.J * x).map toAdele * z).trace : ℂ)
        ∂(ratMatrices E Unit Unit).quotMeasure := by
    rw [← isDualFamily_ratMatrices.quotMean_eq_ite, ← average_quotMeasure_eq_quotMean _ volume
      (isDualFamily_ratMatrices.periodic _), average_eq_integral]
  rw [constTermAt, ← mul_boole, h_indicator, average_eq_integral, ← integral_prod_mul]
  congr with q
  simp [thetaTerm_lineRadical, trace_mul_comm q.2, mul_comm (stdAddChar E _ : ℂ)]

/-- The terms `constTermAt` of all rational vectors of `V` sum to the constant term of the theta
kernel of `f`, that is, to its integral over the radical of the stabiliser of the line of `A`
modulo rational points. -/
lemma hasSum_constTermAt {f : 𝒮 (W'.hom V)} :
    HasSum (fun x : r → E ↦ constTermAt A (replicateCol Unit x) f)
      (∫ q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E),
        pairTheta W' V a b f (lineRadical A q, 1) ∂radicalMeasure) := by
  -- Integrate the expansion `hasSum_theta_homSlice` of the theta kernel term by term.
  let bound (x : Matrix r Unit E) : ℝ :=
    ‖(W.hom V).θ‖ * ‖(A.homSource V).slice (toAdele ∘ uncurry x) f‖
  have h_summable : Summable bound :=
    (((A.homSource V).summable_norm_slice f).mul_left _).comp_injective uncurry_injective
  -- Up to a scalar of norm one, each term is a value of the function `slice x f`.
  have h_le (x : Matrix r Unit E) (q) : ‖A.thetaTerm V a b f (lineRadical A q) x 1‖ ≤ bound x := by
    rw [thetaTerm_lineRadical, norm_mul, Circle.norm_coe, one_mul, homSlice_eq_slice]
    exact norm_apply_le (W.hom V) _ _
  have h_expand (q) : HasSum (fun x : Matrix r Unit E ↦ A.thetaTerm V a b f (lineRadical A q) x 1)
      (pairTheta W' V a b f (lineRadical A q, 1)) :=
    A.hasSum_theta_homSlice V (pairWeil W' V a b (lineRadical A q, 1) f)
  let column : (r → E) ≃ Matrix r Unit E := piCongrRight fun _ ↦ (funUnique Unit E).symm
  change HasSum ((fun x : Matrix r Unit E ↦ constTermAt A x f) ∘ column) _
  simp_rw [column.hasSum_iff, constTermAt_eq_integral A a b]
  exact hasSum_integral_of_dominated_convergence (fun x _ ↦ bound x)
    (fun x ↦ by fun_prop [Splitting.thetaTerm]) (fun x ↦ .of_forall (h_le x))
    (.of_forall fun _ ↦ h_summable) (by simp) (.of_forall h_expand)

/-- The term of the zero vector is the theta functional of `Hom(W, V)` at the term of `f` at `0`. -/
lemma constTermAt_zero (f : 𝒮 (W'.hom V)) :
    constTermAt A 0 f = θ (W.hom V) (A.homSlice V 0 f) := by
  simp [constTermAt, Splitting.thetaTerm, homSlice_radicalElement, matrixToVec_zero,
    Heisenberg.Rep.rho_zero_apply, theta_apply]

/-- For `ξ ≠ 0`, the term of the rational vector `ξ • X.k` on the isotropic line of `X` in the
constant term along the line of `A` (`constTermAt A`, defined as the mean of its theta term over the
radical) equals the theta functional of `Hom(W, V)` at `lineTerm A X true ξ f`. That is the
translate of `f` by `ξ • X.kAdelic * A.kCoord` (`X.kAdelic` is the adelic vector spanning the line
of `X`, `A.kCoord` the coordinate along the `k`-frame of `A`), followed by the zero terms along the
line of `A` and then of `X`. -/
lemma constTermAt_smul_k {ξ : E} (hξ : ξ ≠ 0) {f : 𝒮 (W'.hom V')} :
    constTermAt A (ξ • X.k) f = θ (W.hom V) (lineTerm A X true (toAdele ξ) f) := by
  -- The right side is the mean of a periodic function `F` over `𝔸 ^ n` modulo `E ^ n`.
  let F (y : Unit × n → 𝔸 E) : ℂ := A.homSlice V' (toAdele ξ • X.kAdelic) f
    ((X.homTarget W).iAdelic *ᵥ 0 + (X.homTarget W).kAdelic *ᵥ y)
  have hF : IsContPeriodic (ratVectors E (Unit × n)) F :=
    (X.homTarget W).isContPeriodic_along_k _ 0
  have h_mean : θ (W.hom V) (lineTerm A X true (toAdele ξ) f) =
      quotMean (ratVectors E (Unit × n)) F := Splitting.zeroTerm_apply _ 0
  -- Substitute `y ↦ ξ • yᴴ`, which is onto as `ξ ≠ 0` and keeps rational points.
  let φ : Matrix n Unit (𝔸 E) →+ (Unit × n → 𝔸 E) :=
    .mk' (fun y ↦ toAdele ξ • matrixToVec yᴴ) (by simp [matrixToVec_add])
  have h_cont : Continuous φ := show Continuous fun y : Matrix n Unit (𝔸 E) ↦
    toAdele ξ • matrixToVec yᴴ by fun_prop [matrixToVec]
  have h_rat : ∀ y ∈ ratMatrices E n Unit, φ y ∈ ratVectors E (Unit × n) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨ξ • matrixToVec xᴴ, by aesop (add simp conjTranspose_map_toAdele)⟩
  have h_surj : Surjective φ := fun y ↦ ⟨(toAdele ξ⁻¹ • vecToMatrix y)ᴴ, by
    simp [φ, smul_smul, ← map_mul, hξ, star_toAdele, matrixToVec_smul, matrixToVec_vecToMatrix]⟩
  have hFφ : IsContPeriodic (ratMatrices E n Unit) fun y ↦ F (φ y) :=
    ⟨hF.1.comp h_cont, fun γ hγ y ↦ by simp only [map_add, hF.2 _ (h_rat γ hγ)]⟩
  have h_iso : (ξ • X.k)ᴴ * V'.J * (ξ • X.k) = 0 := by simp
  have h_integrand (y : Matrix n Unit (𝔸 E)) :
      A.thetaTerm V' 1 1 f (lineRadical A (y, 0)) (ξ • X.k) 1 = F (φ y) := by
    simp only [thetaTerm_lineRadical, F, homTarget_kAdelic]
    simp [X.k.map_smulₛₗ _ toAdele, φ, kAdelic, kronecker_mulVec_eq_matrixToVec, dualFrame,
      Matrix.mul_assoc, matrixToVec_smul, mulVec_smul, vecToMatrix_matrixToVec, -transpose_mul]
  rw [h_mean, ← quotMean_comp _ φ hF h_rat h_surj h_cont,
    ← average_quotMeasure_eq_quotMean _ volume hFφ]
  simp only [constTermAt, ite_eq_left h_iso, h_integrand]

/-- Suppose the theta kernel of `f` grows at most like a power of the height on the group of `W'`,
uniformly on the group of `V` (`IsTargetBounded`). Then the constant term at `g` along the line of
`A` of the theta integral of `f` (characters `a`, `b` of [U(1)]) equals the integral over `h` in
`[U(V)]` of the sum of `constTermAt` over the rational vectors `x` of `V` for
`pairWeil W' V a b (g, h) f`. That constant term is the mean over the radical `lineRadical` modulo
its rational points. A term `constTermAt` is zero unless `x` is isotropic, and otherwise the mean of
the term of `x` in the theta kernel over the radical modulo its centre and rational points. Here
`[U(V)]` is the adelic unitary group `G E t` of `V` modulo its rational points. -/
lemma integral_thetaIntegral_lineRadical {f : 𝒮 (W'.hom V)} (hf : IsTargetBounded W' V f)
    (g : G E s') :
    ∫ q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E),
        thetaIntegral W' V a b f (lineRadical A q * g) ∂radicalMeasure =
      ∫ h : G E t, ∑' x : r → E, constTermAt A (replicateCol Unit x) (pairWeil W' V a b (g, h) f)
        ∂V.quotMeasure := by
  obtain ⟨B, C, h_growth⟩ := hf
  obtain ⟨K, hK, h_cover⟩ := exists_isCompact_rat_mul_radicalElement_mem A
  -- The radical is compact modulo rational points, so the height, which is invariant under
  -- them, is bounded on its translate by `g`.
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ x : G E s', ∀ γ ∈ W'.Γ,
      γ * x ∈ (fun y ↦ y * g) '' K → C * W'.height x ^ B ≤ D :=
    exists_mul_height_pow_le (hK.image_of_continuous _) C
  have h_bound (q) (h : G E t) : ‖pairTheta W' V a b f (lineRadical A q * g, h)‖ ≤ D := by
    obtain ⟨y, z, h_rat, h_mem⟩ := h_cover (W.x⁻¹.val * q.1) (toAdele (2 : E) • q.2)
    exact (h_growth a b _ h).trans (hD _ (A.radicalElement y z) h_rat ⟨_, h_mem, mul_assoc _ _ g⟩)
  -- Sum the terms by `hasSum_constTermAt`; what remains is Fubini for a bounded continuous kernel.
  simp only [(hasSum_constTermAt A a b).tsum_eq, ← pairTheta_mul, Prod.mk_mul_mk, one_mul,
    thetaIntegral]
  exact integral_integral_swap (.of_bound (by fun_prop) D (.of_forall fun p ↦ h_bound p.1 p.2))

/-- Coordinates on the radical of the stabiliser of a line: a column and a hermitian scalar. -/
abbrev RadicalCoord (E r : Type) [Field E] [CMType E] : Type :=
  Matrix r Unit (𝔸 E) × selfAdjoint (Matrix Unit Unit (𝔸 E))

/-- The hermitian part `(b + b*) / 2`. -/
def hermitianPart (b : Matrix Unit Unit (𝔸 E)) : selfAdjoint (Matrix Unit Unit (𝔸 E)) :=
  ⟨_, .add_star_self (toAdele (2⁻¹ : E) • b)⟩

/-- The point of the radical of the stabiliser of the line of `X` with given coordinates. -/
def radicalPoint (p : RadicalCoord E r) : G E t' := X.radicalElement p.1 p.2.val

omit [WeilData E] in
lemma coe_hermitianPart (b : Matrix Unit Unit (𝔸 E)) :
    (hermitianPart b).val = toAdele (2⁻¹ : E) • (b + bᴴ) := by
  simp [hermitianPart, star_eq_conjTranspose, star_toAdele, smul_add]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- The point `X.radicalElement c b` depends only on the hermitian part of `b`. -/
lemma radicalPoint_hermitianPart (c : Matrix r Unit (𝔸 E)) (b : Matrix Unit Unit (𝔸 E)) :
    radicalPoint X (c, hermitianPart b) = X.radicalElement c b := by
  -- `b` enters the matrix only through `b + bᴴ`.
  have h_sum : (hermitianPart b).val + (hermitianPart b).valᴴ = b + bᴴ := by
    simp [coe_hermitianPart, star_toAdele]
    match_scalars <;> grind
  exact G.ext_adeleMatrix (by simp only [radicalPoint, radicalElement, G.adeleMatrix_ofMatrix,
    h_sum])

/-- The coordinates `radicalPoint X` embed a column and a hermitian scalar as a closed subset of
the adelic unitary group of `V'`. -/
lemma isClosedEmbedding_radicalPoint : Topology.IsClosedEmbedding (radicalPoint X) := by
  -- The coordinates are read off from the blocks of the matrix, by a continuous left inverse.
  let blocks (g : G E t') : RadicalCoord E r := (-X.iCoord * g.adeleMatrix * X.lAdelic,
    hermitianPart (-toAdele (j : E) • X.kCoord * g.adeleMatrix * X.lAdelic))
  refine LeftInverse.isClosedEmbedding (f := blocks) ?_
    (by fun_prop [hermitianPart]) (by fun_prop [radicalPoint])
  rintro ⟨c, b, hb⟩
  have hb_eq : bᴴ = b := IsHermitian.eq hb
  have h_iBlock : -X.iCoord * (X.radicalElement c b).adeleMatrix * X.lAdelic = c := by
    simp [radicalElement, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      G.adeleMatrix_ofMatrix]
  have h_kBlock : -toAdele (j : E) • X.kCoord * (X.radicalElement c b).adeleMatrix * X.lAdelic =
      b + toAdele (2⁻¹ * j : E) • (cᴴ * stdForm E t * c) := by
    simp [radicalElement, hb_eq, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, G.adeleMatrix_ofMatrix]
    match_scalars <;> grind
  -- The second summand is skew-hermitian, as `star j = -j`.
  refine Prod.ext h_iBlock (Subtype.ext ?_)
  simp only [blocks, radicalPoint, h_kBlock, coe_hermitianPart]
  simp [hb_eq, Matrix.mul_assoc, star_toAdele, star_j, conjTranspose_stdForm]
  match_scalars <;> grind

/-- The group law of the radical in coordinates: the columns add, and the hermitian scalars add
with a correction, the hermitian part of the product of `j` (the chosen element of `E` with
`star j = -j`) and the pairing of the two columns for the standard form. -/
lemma radicalPoint_mul (x q : RadicalCoord E r) :
    radicalPoint X x * radicalPoint X q = radicalPoint X
      (x.1 + q.1, x.2 + hermitianPart (toAdele (j : E) • x.1ᴴ * stdForm E t * q.1) + q.2) := by
  let z : Matrix Unit Unit (𝔸 E) := toAdele (j : E) • x.1ᴴ * stdForm E t * q.1
  have h_part : x.2 + hermitianPart z + q.2 = hermitianPart (x.2.val + z + q.2.val) := by
    ext : 1
    simp [coe_hermitianPart, IsHermitian.eq x.2.prop, IsHermitian.eq q.2.prop]
    match_scalars <;> grind
  rw [h_part, radicalPoint_hermitianPart, radicalPoint, radicalPoint, radicalElement_mul]

/-- The radical of the stabiliser of the line of `X`, as a subgroup of the adelic unitary group of
`V'`: the range of the coordinates `radicalPoint X`. -/
def radicalSubgroup : Subgroup (G E t') :=
  Subgroup.ofDiv (Set.range (radicalPoint X)) (Set.range_nonempty (radicalPoint X)) <| by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    rw [radicalPoint, radicalPoint, radicalElement_inv, radicalElement_mul]
    exact ⟨_, radicalPoint_hermitianPart X _ _⟩

/-- The radical consists of the elements `X.radicalElement c b`, with `b` not necessarily
hermitian. -/
lemma mem_radicalSubgroup_iff (g : G E t') :
    g ∈ radicalSubgroup X ↔
      ∃ (c : Matrix r Unit (𝔸 E)) (b : Matrix Unit Unit (𝔸 E)), X.radicalElement c b = g :=
  ⟨fun ⟨⟨c, b⟩, hg⟩ ↦ ⟨c, b, hg⟩,
    fun ⟨c, b, hg⟩ ↦ ⟨(c, hermitianPart b), (radicalPoint_hermitianPart X c b).trans hg⟩⟩

lemma radicalElement_mem_radicalSubgroup (c : Matrix r Unit (𝔸 E)) (b : Matrix Unit Unit (𝔸 E)) :
    X.radicalElement c b ∈ radicalSubgroup X :=
  (mem_radicalSubgroup_iff X _).2 ⟨c, b, rfl⟩

lemma isClosed_radicalSubgroup : IsClosed (radicalSubgroup X : Set (G E t')) :=
  (isClosedEmbedding_radicalPoint X).isClosed_range

/-- The coordinates `radicalPoint X` as a homeomorphism onto the radical. -/
def radicalHomeomorph : RadicalCoord E r ≃ₜ radicalSubgroup X :=
  (isClosedEmbedding_radicalPoint X).toHomeomorph

/-- The measure on the radical that corresponds to the additive Haar measure on its coordinates. -/
def radicalHaar : Measure (radicalSubgroup X) :=
  (volume.prod addHaar).map (radicalHomeomorph X)

/-- The measure `radicalHaar X` is a left Haar measure on the radical. -/
instance isHaarMeasure_radicalHaar : IsHaarMeasure (radicalHaar X) := by
  let e := radicalHomeomorph X
  -- In coordinates a left translation is a skew product of translations.
  have h_inv : IsMulLeftInvariant (radicalHaar X) := by
    refine ⟨fun ⟨_, x, rfl⟩ ↦ ?_⟩
    let T (q : RadicalCoord E r) : RadicalCoord E r :=
      (x.1 + q.1, x.2 + hermitianPart (toAdele (j : E) • x.1ᴴ * stdForm E t * q.1) + q.2)
    have hT : MeasurePreserving T (volume.prod addHaar) (volume.prod addHaar) :=
      (measurePreserving_add_left _ x.1).skew_product (g := fun c b ↦ (T (c, b)).2)
        (Continuous.measurable (by fun_prop [hermitianPart]))
        (by simp [T, map_add_left_eq_self, Matrix.mul_assoc])
    refine ((e.measurable.measurePreserving _).of_semiconj hT (fun q ↦ ?_) (by fun_prop)).map_eq
    exact Subtype.ext (radicalPoint_mul X x q).symm
  exact { IsFiniteMeasureOnCompacts.map _ e, h_inv,
    e.continuous.isOpenPosMeasure_map e.surjective with }

/-- An integral over the radical, written in the coordinates `radicalPoint X`. -/
lemma lintegral_radicalHaar (f : G E t' → ENNReal) :
    ∫⁻ n : radicalSubgroup X, f n ∂radicalHaar X =
      ∫⁻ q : RadicalCoord E r, f (radicalPoint X q) ∂volume.prod addHaar :=
  (radicalHomeomorph X).measurableEmbedding.lintegral_map _

/-- Conjugation by the Levi element `lineLevi X (u, h)`, for an idele `u` and a point `h` of the
adelic unitary group of `V`, multiplies integrals over the radical by `|u| ^ (rk V + 1)`, where
`|u| = ideleAbs u` is the module of `u`. -/
lemma lintegral_radicalHaar_conj_lineLevi (p : (𝔸 E)ˣ × G E t) (f : G E t' → ENNReal)
    (hf : Measurable f) :
    ∫⁻ n : radicalSubgroup X, f (lineLevi X p * n * (lineLevi X p)⁻¹) ∂radicalHaar X =
      ENNReal.ofReal (ideleAbs p.1 ^ (Fintype.card r + 1)) *
        ∫⁻ n : radicalSubgroup X, f n ∂radicalHaar X := by
  -- With `p = (u, h)` and `a = u⁻¹`, conjugation acts by `c ↦ h * c * aᴴ` and `b ↦ a * b * aᴴ`;
  -- these maps scale the measures by `|u| ^ rk V` (as `|det h| = 1`) and by `|u|`.
  let a : GL Unit (𝔸 E) := .scalar Unit p.1⁻¹
  let h : GL r (𝔸 E) := p.2.toUnitary
  let C₁ (c : Matrix r Unit (𝔸 E)) : Matrix r Unit (𝔸 E) := h.val * c * (star a).val
  let C₂ (b : selfAdjoint (Matrix Unit Unit (𝔸 E))) : selfAdjoint (Matrix Unit Unit (𝔸 E)) :=
    ⟨a.val * b.val * star a.val, .conjugate b.prop a.val⟩
  have h_conj (q : RadicalCoord E r) :
      lineLevi X p * radicalPoint X q * (lineLevi X p)⁻¹ = radicalPoint X (Prod.map C₁ C₂ q) :=
    mul_inv_eq_of_eq_mul (X.levi_conj_radicalElement q.1 q.2 a p.2)
  have hC₁ : MeasurePreserving C₁ volume
      (ENNReal.ofReal (ideleAbs ((star a).det ^ Fintype.card r * h.det))⁻¹ • volume) :=
    ⟨Continuous.measurable (by fun_prop), volume_map_mul_mul_adele h (star a)⟩
  have hC₂ : MeasurePreserving C₂ addHaar (ENNReal.ofReal (ideleAbs a.det)⁻¹ • addHaar) :=
    ⟨by fun_prop, map_conjugate_selfAdjoint (a := a) addHaar⟩
  have h_det : ideleAbs h.det = 1 := ideleAbs_eq_one_of_mem_unitary p.2.det.prop
  have hC : MeasurePreserving (Prod.map C₁ C₂) (volume.prod addHaar)
      (ENNReal.ofReal (ideleAbs p.1 ^ (Fintype.card r + 1)) • volume.prod addHaar) := by
    convert hC₁.prod hC₂
    simp [a, h_det, pow_succ', prod_smul_left, prod_smul_right, smul_smul,
      ideleAbs_nonneg_and_ne_zero, det_star, ideleAbs_star]
  rw [lintegral_radicalHaar X fun g ↦ f (lineLevi X p * g * (lineLevi X p)⁻¹),
    lintegral_radicalHaar X f]
  simp only [h_conj]
  exact (hC.lintegral_comp (hf.comp (isClosedEmbedding_radicalPoint X).measurable)).trans
    (lintegral_smul_measure _ _)

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- The Levi factor meets the radical only in the identity: if the Levi element `lineLevi X p` lies
in the radical, then `p = 1`. -/
lemma eq_one_of_levi_mem_radical {p : (𝔸 E)ˣ × G E t}
    (hp : lineLevi X p ∈ radicalSubgroup X) : p = 1 := by
  obtain ⟨a, g⟩ := p
  obtain ⟨c, b, h_eq⟩ := (mem_radicalSubgroup_iff X _).1 hp
  -- Compare the two diagonal blocks that determine `a` and `g`.
  have h_mat : (lineLevi X (a, g)).adeleMatrix = (X.radicalElement c b).adeleMatrix := by rw [h_eq]
  have ha : a = 1 := by
    simpa [lineLevi, Splitting.levi, radicalElement, ← ext_iff, Matrix.one_apply, Matrix.mul_assoc,
      G.adeleMatrix_ofMatrix, Matrix.mul_add, coord_mul_frame_mul, coord_mul_frame, Matrix.add_mul,
      Matrix.mul_sub, Matrix.sub_mul] using congrArg (X.kCoord * · * X.kAdelic) h_mat
  have hg : g.adeleMatrix = 1 := by
    simpa [lineLevi, Splitting.levi, radicalElement, Matrix.mul_assoc, G.adeleMatrix_ofMatrix,
      Matrix.mul_add,
      coord_mul_frame_mul, coord_mul_frame, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
      using congrArg (X.iCoord * · * X.iAdelic) h_mat
  exact Prod.ext ha (G.ext_adeleMatrix (hg.trans G.adeleMatrix_one.symm))

section

omit [WeilData E]

/-- Unfolding on the product of the ideles and the adelic unitary group of `V`: the Haar integral
of a measurable `f` is the integral, against the product of the quotient measures, of the sum of
`f (d * m)` over the pairs `d` of a principal idele and a rational point of the group. -/
lemma lintegral_levi_unfold (f : (𝔸 E)ˣ × G E t → ENNReal) (hf : Measurable f) :
    ∫⁻ m : (𝔸 E)ˣ × G E t, f m ∂(haar.prod volume) =
      ∫⁻ m : (𝔸 E)ˣ × G E t, ∑' d : principalAdeleUnits E × V.Γ,
        f (Prod.map (principalAdeleUnits E).subtype V.Γ.subtype d * m)
        ∂((principalAdeleUnits E).quotMeasure haar).prod V.quotMeasure := by
  have h_unitary (u : (𝔸 E)ˣ) :
      ∫⁻ h : G E t, f (u, h) = ∑' γ : V.Γ, ∫⁻ h : G E t, f (u, γ * h) ∂V.quotMeasure := by
    rw [← lintegral_orbitMeasure_lintegral (ν := count (α := V.Γ)) (by fun_prop),
      ← lintegral_tsum (by fun_prop)]
    simp only [lintegral_count, Subgroup.smul_def, _root_.smul_eq_mul]
  -- Unfold in the idele variable, then in the unitary one.
  rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop),
    ← lintegral_orbitMeasure_lintegral (ν := count (α := principalAdeleUnits E)) (by fun_prop)]
  refine lintegral_congr fun u ↦ ?_
  rw [lintegral_count, lintegral_tsum (by fun_prop), ENNReal.tsum_prod']
  simp [h_unitary, Subgroup.smul_def]

/-- The rational isotropic line of the splitting `X`: the span of the vector `X.k`. -/
def splittingLine : Submodule E (r' → E) := E ∙ X.k.col ()

/-- The rational points of the stabiliser of the isotropic line `splittingLine X`, as a subgroup of
the adelic unitary group of `V'`. -/
def lineStabilizer : Subgroup (G E t') :=
  (stabilizer (U V'.J) (splittingLine X)).map V'.ratEmbed

/-- The rational stabiliser of the isotropic line of `X` consists of the rational points (`V'.Γ`)
that multiply the vector `X.kAdelic` spanning the line by a unit of `E`. -/
lemma mem_lineStabilizer_iff (g : G E t') :
    g ∈ lineStabilizer X ↔
      g ∈ V'.Γ ∧ ∃ ξ : Eˣ, X.ActsOnFrame g (scalar Unit (toAdele ξ.val)) := by
  -- A rational point `γ` fixes the span of `X.k` iff it multiplies `X.k` by a unit `ξ`; pass to
  -- the adeles by the injective map `vecAtPoint`.
  have h_rat (γ : U V'.J) : γ ∈ stabilizer (U V'.J) (splittingLine X) ↔
      ∃ ξ : Eˣ, X.ActsOnFrame (V'.ratEmbed γ) (scalar Unit (toAdele ξ.val)) := by
    have h_frame (ξ : Eˣ) : X.ActsOnFrame (V'.ratEmbed γ) (scalar Unit (toAdele ξ.val)) ↔
        ∀ i : r', ((V'.ratEmbed γ).adeleMatrix *ᵥ V'.vecAtPoint (X.k.col ())) i =
          V'.vecAtPoint (X.k.col ()) i * toAdele ξ.val := by
      simp only [ActsOnFrame, ← ext_iff, Unique.forall_iff, scalar_apply, mul_diagonal]
      rfl
    have h_span : γ ∈ stabilizer (U V'.J) (splittingLine X) ↔
        ∃ ξ : Eˣ, ξ • X.k.col () = γ.val.val *ᵥ X.k.col () := by
      rw [← span_singleton_eq_span_singleton, eq_comm]
      simp [splittingLine, Subgroup.smul_def, Units.smul_def, smul_span]
    simp only [h_span, h_frame, ← V'.vecAtPoint_injective.eq_iff, ← ratEmbed_mulVec_vecAtPoint]
    simp [Units.smul_def, funext_iff, mul_comm (toAdele _), eq_comm]
  simp only [lineStabilizer, Space.Γ, Subgroup.mem_map, MonoidHom.mem_range, h_rat]
  grind

/-- The rational stabiliser of the line is discrete, as a subset of the rational points. -/
instance : DiscreteTopology (lineStabilizer X) :=
  DiscreteTopology.of_subset (inferInstance : DiscreteTopology V'.Γ)
    fun g hg ↦ ((mem_lineStabilizer_iff X g).1 hg).1

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- The embedding `lineLevi X` of the Levi factor is continuous. -/
lemma continuous_lineLevi : Continuous (lineLevi X) := by
  have h_mat (p : (𝔸 E)ˣ × G E t) : (lineLevi X p).adeleMatrix =
      X.kAdelic * diagonal (fun _ : Unit ↦ p.1⁻¹.val) * X.kCoord +
        X.iAdelic * p.2.adeleMatrix * X.iCoord +
        X.lAdelic * (diagonal fun _ : Unit ↦ p.1.val)ᴴ * X.lCoord := by
    simp [lineLevi, Splitting.levi, G.adeleMatrix_ofMatrix]
  simp only [G.continuous_iff, h_mat]
  fun_prop

end

/-- The Iwasawa decomposition for the isotropic line of `X`: every `g` is the product of an element
of the radical, a Levi element and an element of the maximal compact subgroup. -/
lemma exists_eq_radicalElement_mul_lineLevi_mul (g : G E t') :
    ∃ (c : Matrix r Unit (𝔸 E)) (z : Matrix Unit Unit (𝔸 E)) (m : (𝔸 E)ˣ × G E t)
      (κ : maxCompact E t'), g = X.radicalElement c z * lineLevi X m * κ := by
  obtain ⟨κ, hκ, a, -, -, c, z, g₀, hg⟩ := X.iwasawa g (wt := 0)
  -- The block `a` is a scalar `u⁻¹`, so `X.levi (a, g₀)` is by definition `lineLevi X (u, g₀)`.
  obtain ⟨u, rfl⟩ : ∃ u : (𝔸 E)ˣ, GeneralLinearGroup.scalar Unit u⁻¹ = a :=
    ⟨a.det⁻¹, by ext <;> simp⟩
  exact ⟨c, z, (u, g₀), ⟨κ, hκ⟩⁻¹, eq_mul_inv_of_mul_eq hg⟩

omit [WeilData E] in
/-- The Levi element of a principal idele `u` and a rational point `g₀` lies in the rational
stabiliser of the isotropic line of `X`. -/
lemma lineLevi_mem_lineStabilizer {u : (𝔸 E)ˣ} (hu : u ∈ principalAdeleUnits E) {g₀ : G E t}
    (hg₀ : g₀ ∈ V.Γ) : lineLevi X (u, g₀) ∈ lineStabilizer X := by
  obtain ⟨ξ, rfl⟩ := hu
  have h_levi : lineLevi X (Units.map (toAdele (E := E)).toMonoidHom ξ, g₀) =
      X.levi (GeneralLinearGroup.map toAdele (.scalar Unit ξ⁻¹), g₀) :=
    congrArg (fun a ↦ X.levi (a, g₀)) (by ext <;> simp)
  -- The element is rational by `h_levi`, and it acts on the line by `ξ⁻¹`.
  exact (mem_lineStabilizer_iff X _).2
    ⟨by simpa only [h_levi] using X.levi_mem_Gamma _ hg₀, ξ⁻¹, X.actsOnFrame_levi _ g₀⟩

/-- An element of the rational stabiliser of the isotropic line of `X` is moved into the radical by
the Levi element of a principal idele and a rational point. -/
lemma exists_radicalElement_eq_mul_lineLevi {g : G E t'} (hg : g ∈ lineStabilizer X) :
    ∃ u ∈ principalAdeleUnits E, ∃ g₀ ∈ V.Γ,
      ∃ (c : Matrix r Unit (𝔸 E)) (b : Matrix Unit Unit (𝔸 E)),
        X.radicalElement c b = g * lineLevi X (u, g₀) := by
  obtain ⟨⟨γ, hγ⟩, ξ, hξ⟩ := (mem_lineStabilizer_iff X g).1 hg
  -- Levi decomposition `g = radicalElement c b * levi (ξ, g₀)`; the block `g₀` is rational.
  obtain ⟨c, b, a, g₀, h_eq, ha, hg₀⟩ := X.exists_eq_radicalElement_mul_levi hξ
  have hg₀_rat : g₀ ∈ V.Γ := by
    -- The block of the rational point `γ` at `V`, in the rational coordinates of `V`.
    let M : Matrix r r E := V.J⁻¹ * X.iᴴ * V'.J * γ.val.val * X.i
    have hM : M.map toAdele = V.x.val * g₀.adeleMatrix * V.x⁻¹.val := by
      simp [M, ← hγ, iCoord, hg₀, iAdelic, adeleMatrix_ratEmbed, V'.map_J, map_J_inv, Space.ratMap,
        Matrix.mul_assoc, conjTranspose_map_toAdele]
    exact V.mem_Gamma_iff_range.2 (mem_ratMatrices.1 ⟨M, hM⟩)
  obtain rfl : a = .scalar Unit (ξ.map toAdele.toMonoidHom) := Units.ext ha
  refine ⟨_, ⟨ξ, rfl⟩, g₀⁻¹, inv_mem hg₀_rat, c, b, ?_⟩
  simp [lineLevi, ← Prod.inv_mk, h_eq]

/-- The radical is compact modulo its intersection with the rational stabiliser of the isotropic
line of `X`. -/
lemma isCocompact_lineStabilizer_subgroupOf :
    ((lineStabilizer X).subgroupOf (radicalSubgroup X)).IsCocompact := by
  obtain ⟨K, hK, h_cover⟩ := exists_isCompact_rat_mul_radicalElement_mem X
  refine ⟨_, hK.preimage_val (isClosed_radicalSubgroup X), fun ⟨g, hg⟩ ↦ ?_⟩
  obtain ⟨c, b, rfl⟩ := (mem_radicalSubgroup_iff X g).1 hg
  obtain ⟨y, z, hγ, hγK⟩ := h_cover c b
  have h_stab : X.radicalElement y z ∈ lineStabilizer X :=
    (mem_lineStabilizer_iff X _).2 ⟨hγ, 1, by simp [actsOnFrame_radicalElement, ActsOnFrame]⟩
  exact ⟨⟨_, radicalElement_mem_radicalSubgroup X y z⟩, h_stab, hγK⟩

/-- Iwasawa coordinates modulo the rational stabiliser `P` of the isotropic line of `X`. Let `F` be
measurable and left invariant under the radical (the `X.radicalElement x y`) and under `P`. Put
`Θ ((u, h), κ) = |u| ^ (rk V + 1) F (lineLevi X (u, h) κ)`, and let `ν` be the product of the
quotient measures for ideles `u` modulo `Eˣ` and for `h` modulo the rational points, and of the
Haar measure for `κ` in the maximal compact subgroup. If `Θ` is integrable, then `F` is integrable
modulo `P`, and its integral is `c` times that of `Θ`, where `c ≠ 0` does not depend on `F`. -/
lemma exists_integral_lineStabilizer :
    ∃ c ≠ (0 : ℝ), ∀ F : G E t' → ℂ, Measurable F →
      (∀ (x : Matrix r Unit (𝔸 E)) (y : Matrix Unit Unit (𝔸 E)) (h : G E t'),
        F (X.radicalElement x y * h) = F h) →
      (lineStabilizer X).FixesLeft F →
      let Θ : ((𝔸 E)ˣ × G E t) × maxCompact E t' → ℂ := fun ((u, h), κ) ↦
        (ideleAbs u ^ (Fintype.card r + 1) : ℝ) * F (lineLevi X (u, h) * κ)
      let ν : Measure (((𝔸 E)ˣ × G E t) × maxCompact E t') :=
        (((principalAdeleUnits E).quotMeasure haar).prod V.quotMeasure).prod haar
      Integrable Θ ν →
        Integrable F ((lineStabilizer X).quotMeasure volume) ∧
        ∫ h : G E t', F h ∂(lineStabilizer X).quotMeasure volume = c * integral ν Θ := by
  -- Check the hypotheses of `integral_quotMeasure_iwasawa` for the radical, the Levi factor and
  -- its rational points `δ d`.
  let δ : principalAdeleUnits E × V.Γ → (𝔸 E)ˣ × G E t :=
    Prod.map (principalAdeleUnits E).subtype V.Γ.subtype
  have h_iwasawa (g : G E t') :
      ∃ (n : radicalSubgroup X) (m : (𝔸 E)ˣ × G E t) (κ : maxCompact E t'),
        g = n * lineLevi X m * κ := by
    obtain ⟨c, z, h_eq⟩ := exists_eq_radicalElement_mul_lineLevi_mul X g
    exact ⟨⟨_, radicalElement_mem_radicalSubgroup X c z⟩, h_eq⟩
  have h_decomp (g : G E t') (hg : g ∈ lineStabilizer X) :
      ∃ d : principalAdeleUnits E × V.Γ, g * lineLevi X (δ d) ∈ radicalSubgroup X := by
    obtain ⟨u, hu, g₀, hg₀, h_rad⟩ := exists_radicalElement_eq_mul_lineLevi X hg
    exact ⟨(⟨u, hu⟩, ⟨g₀, hg₀⟩), (mem_radicalSubgroup_iff X _).2 h_rad⟩
  obtain ⟨c, hc, h_unfold⟩ := integral_quotMeasure_iwasawa
    (fun m : (𝔸 E)ˣ × G E t ↦ ideleAbs m.1 ^ (Fintype.card r + 1)) (μ := volume)
    (ν := haar.prod volume) (κ := haar) (i := lineLevi X) (α := _) (hi := continuous_lineLevi X)
    (hN := isClosed_radicalSubgroup X) (hw := by fun_prop) (hw_pos := by simp [ideleAbs_pos])
    (h_dec := h_iwasawa) (h_conj := lintegral_radicalHaar_conj_lineLevi X)
    (h_triv := fun _ ↦ eq_one_of_levi_mem_radical X)
    (hδ := .prodMap Subtype.val_injective Subtype.val_injective) (hα := lintegral_levi_unfold)
    (hδ_mem := fun d ↦ lineLevi_mem_lineStabilizer X d.1.prop d.2.prop) (hΓ := h_decomp)
    (h_cocpt := isCocompact_lineStabilizer_subgroupOf X)
  refine ⟨c, hc, fun F hF h_rad h_stab ↦ h_unfold F hF (fun n hn h ↦ ?_) h_stab⟩
  obtain ⟨x, y, rfl⟩ := (mem_radicalSubgroup_iff X n).1 hn
  exact h_rad x y h

section Lines

variable (f : 𝒮 (W'.hom V')) (g : G E s')

/-- The sum of the terms `constTermAt` of the datum `f` moved by `(g, h)`, over the rational
vectors that span `y`. -/
def lineSum (y : Submodule E (r' → E)) (h : G E t') : ℂ :=
  ∑' x : (fun x : r' → E ↦ E ∙ x) ⁻¹' {y},
    constTermAt A (replicateCol Unit x.val) (pairWeil W' V' a b (g, h) f)

/-- The vectors that span the isotropic line of `X` are the `ξ • X.k` with `ξ` in `Eˣ`, so `lineSum`
over this line is the sum of their terms `constTermAt A` for `pairWeil W' V' a b (g, h) f`. This sum
equals the sum over `ξ ∈ Eˣ` of the theta values `θ (W.hom V)` of `lineTerm A X true ξ` applied to
that datum. Here `lineTerm A X true ξ` is translation by `ξ • X.kAdelic * A.kCoord` (`X.kAdelic` is
the adelic vector spanning the line of `X`, `A.kCoord` the coordinate along the `k`-frame of `A`),
followed by the zero term along the line of `A` and then the one along the line of `X`. -/
lemma lineSum_splittingLine (h : G E t') :
    lineSum A a b f g (splittingLine X) h =
      ∑' ξ : Eˣ, θ (W.hom V) (lineTerm A X true (toAdele ξ.val) (pairWeil W' V' a b (g, h) f)) := by
  have h_ne : X.k.col () ≠ 0 := fun h_zero ↦ by
    simpa [show X.k = 0 from ext fun i _ ↦ congrFun h_zero i] using X.gram_lk
  have h_span (x : r' → E) : (∃ ξ : Eˣ, ξ • X.k.col () = x) ↔ (E ∙ x) = splittingLine X := by
    rw [splittingLine, eq_comm, span_singleton_eq_span_singleton]
  let spanning : Eˣ ≃ (fun x : r' → E ↦ E ∙ x) ⁻¹' {splittingLine X} :=
    (ofInjective _ ((smul_left_injective E h_ne).comp val_injective)).trans
      (subtypeEquivRight h_span)
  rw [lineSum, ← spanning.tsum_eq]
  exact tsum_congr fun ξ ↦ constTermAt_smul_k A X ξ.ne_zero

/-- `lineSum A a b f g y h` is the sum, over the rational vectors spanning the subspace `y`, of
their terms `constTermAt A` in the constant term of the datum `pairWeil W' V' a b (g, h) f`. This
sum is unchanged when a rational point `γ` of the unitary group of `V'` moves `y` to `γ • y` and `h`
to `V'.ratEmbed γ * h`, where `V'.ratEmbed γ` is the image of `γ` in the adelic group. -/
lemma lineSum_smul (γ : U V'.J) (y : Submodule E (r' → E)) (h : G E t') :
    lineSum A a b f g (γ • y) (V'.ratEmbed γ * h) = lineSum A a b f g y h := by
  -- `γ` carries the vectors that span `y` to those that span `γ • y`.
  have h_span (x : r' → E) : (E ∙ x) = y ↔ (E ∙ γ • x) = γ • y := by
    rw [← smul_left_cancel_iff γ]
    simp [Subgroup.smul_def, Units.smul_def, smul_span]
  let σ : (fun x : r' → E ↦ E ∙ x) ⁻¹' {y} ≃ (fun x : r' → E ↦ E ∙ x) ⁻¹' {γ • y} :=
    (toPerm γ).subtypeEquiv h_span
  rw [lineSum, lineSum, ← σ.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have h_col : replicateCol Unit (σ x).val = γ.val.val * replicateCol Unit x.val := rfl
  simp only [h_col, constTermAt_eq_integral A a b]
  congr with q
  simpa [Splitting.thetaTerm, rep_apply_apply] using
    A.thetaTerm_ratEmbed_mul V' a b f (lineRadical A q * g) γ (replicateCol Unit x.val) h

/-- The sum of the terms along a line is a measurable function of the point `h`. -/
lemma measurable_lineSum (y : Submodule E (r' → E)) : Measurable (lineSum A a b f g y) := by
  refine .tsum fun x ↦ ?_
  simp only [constTermAt_eq_integral A a b]
  refine StronglyMeasurable.measurable (.integral_prod_left (Continuous.stronglyMeasurable ?_))
  fun_prop [Splitting.thetaTerm]

/-- Moving a datum `f` by an element of the radical of the stabiliser of the isotropic line of `X`
in the Weil representation `pairWeil` does not change `lineTerm A X true ξ f`, the zero term along
that line of the term of `f` at `ξ • X.kAdelic`. -/
lemma lineTerm_pairWeil_radicalElement (ξ : 𝔸 E) (x : Matrix r Unit (𝔸 E))
    (y : Matrix Unit Unit (𝔸 E)) :
    lineTerm A X true ξ (pairWeil W' V' a b (1, X.radicalElement x y) f) =
      lineTerm A X true ξ f := by
  -- Move `X.radicalElement x y` through `A.homSlice`, where it fixes `X.kAdelic`, and through the
  -- zero term along `X`, where its Levi part is `(1, 1)`.
  have h_char (c : AutChar E) : c / upsilonU1 * upsilonU1 ^ Fintype.card Unit = c := by simp
  have h_source (z : Matrix r' Unit (𝔸 E)) :
      A.homSlice V' z (pairWeil W' V' a b (1, X.radicalElement x y) f) =
        pairWeil W V' (a / upsilonU1) b (1, X.radicalElement x y)
          (A.homSlice V' ((X.radicalElement x y)⁻¹.adeleMatrix * z) f) := by
    have h_levi := A.homSlice_levi V' (a / upsilonU1) b 1 1 (X.radicalElement x y) z f
    rw [h_char, Prod.mk_one_one, map_one] at h_levi
    simp [h_levi]
  obtain ⟨h_frame, h_block⟩ : X.ActsOnFrame (X.radicalElement x y) 1 ∧
      X.iCoord * ((X.radicalElement x y).adeleMatrix * X.iAdelic) = 1 :=
    X.exists_eq_radicalElement_iff.1 ⟨x, y, rfl⟩
  have h_zero (a' : AutChar E) (f' : 𝒮 (W.hom V')) :
      (X.homTarget W).zeroTerm (pairWeil W V' a' b (1, X.radicalElement x y) f') =
        (X.homTarget W).zeroTerm f' := by
    have h_law := X.homTarget_zeroTerm_pairWeil W a' (b / upsilonU1) (X.radicalElement x y) 1 1
      h_frame (h_block.trans G.adeleMatrix_one.symm) 1 f'
    rw [h_char] at h_law
    simp [h_law, Prod.mk_one_one]
  simp [lineTerm, h_source, h_zero, radicalElement_inv, actsOnFrame_radicalElement]

/-- Suppose the term `constTermAt A 0` of the zero vector in the constant term of
`pairWeil W' V' a b (g, h) f` vanishes. Suppose also that the subspace `y` has nonzero `lineSum`,
the sum of the terms `constTermAt A` of this datum over the rational vectors spanning `y`. Then `y`
is spanned by a nonzero isotropic vector, so by Witt's theorem a rational point of the unitary group
`U V'.J` moves it to the isotropic line `splittingLine X` spanned by `X.k`. -/
lemma splittingLine_mem_orbit {h : G E t'}
    (h_zero : constTermAt A 0 (pairWeil W' V' a b (g, h) f) = 0) {y : Submodule E (r' → E)}
    (hy : lineSum A a b f g y h ≠ 0) : splittingLine X ∈ orbit (U V'.J) y := by
  obtain ⟨⟨x, rfl⟩, hx⟩ : ∃ x : (fun x : r' → E ↦ E ∙ x) ⁻¹' {y},
      constTermAt A (replicateCol Unit x.val) (pairWeil W' V' a b (g, h) f) ≠ 0 :=
    not_forall.1 fun h_all ↦ hy (by simp only [lineSum, h_all, tsum_zero])
  have hx_ne : x ≠ 0 := fun hx_zero ↦ hx (by simpa [hx_zero] using h_zero)
  have hx_iso : (replicateCol Unit x)ᴴ * V'.J * replicateCol Unit x = 0 :=
    by_contra fun h_ne ↦ hx (ite_eq_right h_ne)
  obtain ⟨γ, hγ⟩ : ∃ γ : U V'.J, γ.val.val * replicateCol Unit x = X.k :=
    V'.witt (.of_ne_zero hx_ne) ⟨_, X.gram_lk⟩ (by rw [hx_iso, X.gram_kk])
  have h_col : γ • x = X.k.col () := congrArg (fun M ↦ M.col ()) hγ
  exact ⟨γ, by simp [splittingLine, ← h_col, Subgroup.smul_def, Units.smul_def, smul_span]⟩

end Lines

/-- Unfolding along the isotropic lines. Let `F h` be the datum `f` moved by `(g, h)`. In Iwasawa
coordinates `((u, h), κ)` with measure `ν` (ideles `u` modulo `Eˣ`, `h` modulo the rational points,
`κ` in the maximal compact subgroup), let `Θ` be `|u| ^ (rk V + 1)` times the sum over `ξ` in `Eˣ`
of the theta values of `lineTerm A X true ξ` at `F (lineLevi X (u, h) κ)`, which belong to the
vectors `ξ • X.k` that span the isotropic line of `X`. If the term `constTermAt A` of the zero
vector vanishes and `Θ` is integrable, then the integral of the sum of the terms of all rational
vectors, over the group of `V'` modulo its rational points, is `c` times the integral of `Θ`, where
`c ≠ 0` depends only on the splittings `A` and `X`. -/
lemma exists_unfold_constant_term :
    ∃ c ≠ (0 : ℝ), ∀ (a b : AutChar E) (f : 𝒮 (W'.hom V')) (g : G E s'),
      let F (h : G E t') : 𝒮 (W'.hom V') := pairWeil W' V' a b (g, h) f
      let Θ : ((𝔸 E)ˣ × G E t) × maxCompact E t' → ℂ := fun ((u, h), κ) ↦
        (ideleAbs u ^ (Fintype.card r + 1) : ℝ) * ∑' ξ : Eˣ,
          θ (W.hom V) (lineTerm A X true (toAdele ξ.val) (F (lineLevi X (u, h) * κ)))
      let ν : Measure (((𝔸 E)ˣ × G E t) × maxCompact E t') :=
        (((principalAdeleUnits E).quotMeasure haar).prod V.quotMeasure).prod haar
      (∀ h : G E t', constTermAt A 0 (F h) = 0) → Integrable Θ ν →
        ∫ h : G E t', ∑' x : r' → E, constTermAt A (replicateCol Unit x) (F h) ∂V'.quotMeasure =
          c * integral ν Θ := by
  -- Group the terms by the line they span. Only the lines in the orbit of `splittingLine X`
  -- contribute, so the integral unfolds to its stabiliser; then pass to Iwasawa coordinates.
  obtain ⟨c, hc, h_iwasawa⟩ := exists_integral_lineStabilizer X
  refine ⟨c, hc, fun a b f g ↦ ?_⟩
  intro F Θ ν h_zero h_int
  have h_countable : Countable (Submodule E (r' → E)) :=
    Surjective.countable (f := fun S : Finset (r' → E) ↦ span E (S : Set (r' → E)))
      IsNoetherian.noetherian
  let lines : Set (Submodule E (r' → E)) := {y | splittingLine X ∈ orbit (U V'.J) y}
  let Φ : G E t' → ℂ := lineSum A a b f g (splittingLine X)
  have h_radical (x : Matrix r Unit (𝔸 E)) (y : Matrix Unit Unit (𝔸 E)) (h : G E t') :
      Φ (X.radicalElement x y * h) = Φ h := by
    have h_mul : (g, X.radicalElement x y * h) = (1, X.radicalElement x y) * (g, h) := by simp
    simp only [Φ, lineSum_splittingLine, h_mul, ← rep_apply_apply, lineTerm_pairWeil_radicalElement]
  have h_supp (h : G E t') : support (fun y ↦ lineSum A a b f g y h) ⊆ lines :=
    fun y ↦ splittingLine_mem_orbit A X a b f g (h_zero h)
  have hΘ : Θ = fun ((u, h), κ) ↦
      (ideleAbs u ^ (Fintype.card r + 1) : ℝ) * Φ (lineLevi X (u, h) * κ) := by
    simp only [Φ, Θ, F, lineSum_splittingLine]
  obtain ⟨hΦ_int, hΦ_eq⟩ : Integrable Φ ((lineStabilizer X).quotMeasure volume) ∧
      ∫ h, Φ h ∂(lineStabilizer X).quotMeasure volume = c * integral ν Θ := by
    rw [hΘ] at h_int ⊢
    exact h_iwasawa Φ (measurable_lineSum A a b f g _) h_radical
      (fixesLeft_map_stabilizer (lineSum_smul A a b f g) rfl) h_int
  obtain ⟨-, h_unfold, -⟩ := integral_tsum_orbit_of_lt_top_or_integrable (Γ := V'.Γ) (μ := volume)
    (D := lines)
    (S := lineStabilizer X) V'.ratEmbed_injective rfl (measurable_lineSum A a b f g)
    (lineSum_smul A a b f g) rfl (fun _ ↦ .rfl) (.inr hΦ_int)
  calc ∫ h, ∑' x : r' → E, constTermAt A (replicateCol Unit x) (F h) ∂V'.quotMeasure
      = ∫ h, ∑' y : lines, lineSum A a b f g y h ∂V'.quotMeasure := by
        congr with h
        rw [tsum_subtype_eq_of_support_subset (h_supp h)]
        exact ((hasSum_constTermAt A a b).summable.hasSum.tsum_fiberwise _).tsum_eq.symm
    _ = ∫ h, Φ h ∂(lineStabilizer X).quotMeasure volume := h_unfold
    _ = c * integral ν Θ := hΦ_eq

end New.Exchange

end

end GrhPort0

-- Lib.SiegelWeil.Tower.LineGaussSums
section GrhPort1

/-!
# Standard partners, shear invariance, Gauss sums along lines and coefficients of lifts

Let `s` be an integral `b × n` matrix over a semilocal field (`New.SemilocalField`) with compact
open subring `O`, and let `χ` be a character; where `χ` is tame (`TameLocalChar`), `invOnUnits χ` is
locally constant and `χ` has absolute value one on units of `O`. The file constructs the standard
pair of partners attached to `s`. Finally it describes the Fourier coefficients `H.centreCoeff T`
along a splitting `H` of a hermitian space `X` of an equivariant lift `𝒟`
(`New.Exchange.IsEquivariantLift`) on a space `M` of local data.

## Main definitions and results

* `New.stdColDatum`: `y ↦ χ⁻¹ (det (s y))` for integral `y` with `det (s y)` a unit of `O`, else
  zero.
* `New.stdRowDatum`: `x ↦ χ⁻¹ (det (s; x))` if `s` stacked on `x` lies in `GL_n(O)`, else zero.
* `New.areMatched_stdRowDatum_stdColDatum`: these two are partners (`New.AreMatched`): they are
  carried by the blocks of rows of `k⁻¹` and of columns of `k`, for `k ∈ GL_n(O)`, and their values
  there differ by the factor `χ (det k)`.
* `New.Exchange.map_shear_stdColDatum_eq`: if a linear form is invariant, on a space `M` of
  Schwartz–Bruhat functions, under the shears `y ↦ y + u z s y`, then it takes the same value on the
  standard datum `New.stdColDatum χ s` and on its composite with `y ↦ y + u r y`, when both lie in
  `M`, `s` is integral, `s u = 0` and `r u = 0`.
* `New.Exchange.exists_lineTerm_localDatum`: the operator `New.Exchange.lineTerm`, the term along a
  line split off each of two hermitian spaces, sends a standard datum for the large pair of spaces
  to a scalar times a standard datum for the small pair. The scalar at the adele `x` depends on
  `a = x κ⁻¹`, where κ is a fixed idele. It is zero unless `a` is integral outside `S ∪ S̄` and both
  `a` and `ϖ ā` are units of `O` at the set `S` of places where `χ` is read. Then it is
  `l β * γ * χ⁻¹(a) * χ(ϖ ā)`, where `l β` is a nonzero constant for each of the two terms `β` and
  `|γ|²` is the inverse of the order of the residue ring.
* `New.Exchange.IsEquivariantLift.exists_linear_centreCoeff`: the coefficient at a point is a linear
  functional of the datum. A shear of the datum by `z` along the centre of the radical multiplies it
  by the additive character at `S` of `tr (T_S z)`, where `T_S` is the component at `S` of the
  product of `T` with the inverse of the idele `invDifferentIdele E`.

Notions from other files:
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent invertible ϖ in O, and `New.IsValuationPair O`.
* `New.schwartzBruhat`: The space of locally constant, compactly supported complex functions that
  vanish outside a given set.
* `New.invOnUnits`: `χ⁻¹` on the units of `O`, zero elsewhere.
* `New.Space.Splitting.centreCoeff`: `H.centreCoeff T D g` is the mean of
  `ψ (tr (T M)) * D (H.radicalCentre M * g)` over adelic matrices `M` modulo rational ones;
  `H.radicalCentre M` has matrix `1 + H.kAdelic * (M - Mᴴ) * H.lCoord`.
* `New.Exchange.SplitTameChar`: A character ν of the idele classes of norm one with positive weight
  at every infinite place, whose tame part is non-trivial exactly on a non-empty finite set S of
  places disjoint from its conjugate.

## Relation to the literature

Known; see `Lib.SiegelWeil.Tower.LargeSideConstantTerm` and
`Lib.SiegelWeil.SingularForms.UnimodularCoefficients` for sources.
-/

noncomputable section

/-! ## The standard pair of partners attached to an integral matrix -/

namespace New

open Matrix SemilocalField schwartzBruhat

variable {F : Type _} [SemilocalField F] {a b n : Type} [Fintype b] [DecidableEq b]
  [Fintype n] [DecidableEq n] (e : b ⊕ a ≃ n) (χ : MulChar F ℂ) (s : Matrix b n F)

/-! ### The standard functions -/

open scoped Classical in
/-- For a matrix `s` with rows indexed by `b`, the function sending an integral `y` with `det (s y)`
a unit of `O` to `χ⁻¹ (det (s y))`, and every other `y` to zero. -/
def stdColDatum (y : Matrix n b F) : ℂ := if IsIntMatrix O y then invOnUnits χ (s * y).det else 0

/-- The function sending `x` to `χ⁻¹` of the determinant of the square matrix with rows those of
`s` and `x`, ordered by `e`, if that matrix lies in `GL_n(O)`, and to zero otherwise. -/
def stdRowDatum (x : Matrix a n F) : ℂ := stdColDatum χ 1 ((s.fromRows x).submatrix e.symm id)

/-- A square matrix over `F` is primitive over the compact open subring `O = SemilocalField.O` of
`F` (integral, with an integral left inverse) if and only if it is integral and its determinant is a
unit of `O`. -/
lemma isPrimitiveMatrix_iff_int_and_unit_det {A : Matrix n n F} :
    IsPrimitiveMatrix O A ↔ IsIntMatrix O A ∧ IsIntegralUnit A.det :=
  -- The determinant of an integral left inverse inverts `A.det`; conversely, if `c * A.det = 1`,
  -- then `c` times the adjugate is an integral left inverse.
  ⟨fun ⟨hA, L, hL, h⟩ ↦ ⟨hA, hA.det_mem, L.det, hL.det_mem, by simp [← det_mul, h]⟩,
    fun ⟨hA, _, c, hc, h⟩ ↦
      ⟨hA, c • A.adjugate, hA.adjugate.smul hc, by simp [adjugate_mul, smul_smul, h]⟩⟩

variable {χ : MulChar F ℂ} {s : Matrix b n F} {Ψ : Matrix n b F → ℂ}

omit [Fintype b] [DecidableEq n] in
/-- If `Ψ` is locally constant with compact support in the matrices with a left inverse, then
`y ↦ Ψ yᵀ` is locally constant with compact support in the matrices with a right inverse. -/
lemma _root_.Membership.mem.transpose_mem_schwartzBruhat
    (h : Ψ ∈ schwartzBruhat {y : Matrix n b F | HasLeftInv y}) :
    (fun y : Matrix b n F ↦ Ψ yᵀ) ∈ schwartzBruhat {x : Matrix b n F | HasLeftInv xᵀ} :=
  schwartzBruhat.comp h transpose transpose_transpose fun _ hx ↦ hx

omit [DecidableEq n] in
/-- A locally constant function that vanishes off the primitive matrices has compact support and
vanishes off the matrices with a left inverse. -/
lemma schwartzBruhat.mem_of_support_isPrimitiveMatrix (h : IsLocallyConstant Ψ)
    (hs : ∀ y : Matrix n b F, Ψ y ≠ 0 → IsPrimitiveMatrix O y) :
    Ψ ∈ schwartzBruhat {y : Matrix n b F | HasLeftInv y} := by
  refine ⟨h, isCompact_O.matrix.closure_of_subset fun y hy ↦ (hs y hy).1, fun y hy ↦ ?_⟩
  obtain ⟨-, L, -, hL⟩ := hs y hy
  exact ⟨L, hL⟩

/-! ### Supports, and the identity of partners -/

/-- If `t` is a unit of `O`, then `invOnUnits χ x = χ t * invOnUnits χ (x * t)`: the element `x` is
a unit of `O` if and only if `x * t` is one. -/
lemma invOnUnits_eq_mul_of_unit {t x : F} (h : IsIntegralUnit t) :
    invOnUnits χ x = χ t * invOnUnits χ (x * t) := by
  obtain ⟨ht, c, hc, hct⟩ := h
  have h_iff : IsIntegralUnit (x * t) ↔ IsIntegralUnit x := by
    -- If `w` inverts `x * t`, then `w * t` inverts `x`; if `w` inverts `x`, then `w * c` inverts
    -- `x * t`.
    refine ⟨fun ⟨hxt, w, hw, hwx⟩ ↦ ⟨?_, w * t, mul_mem hw ht, by grind⟩,
      fun ⟨hx, w, hw, hwx⟩ ↦ ⟨mul_mem hx ht, w * c, mul_mem hw hc, by grind⟩⟩
    have hx_eq : x * t * c = x := by grind
    simpa [hx_eq] using mul_mem hxt hc
  have hχt : χ t ≠ 0 := ((IsUnit.of_mul_eq_one_right c hct).map χ).ne_zero
  by_cases hx : IsIntegralUnit x <;> simp [invOnUnits, h_iff, hx, hχt]

omit [DecidableEq n] in
/-- If the standard datum of an integral `s` does not vanish at `y`, then `y` is integral and
`s * y` is primitive: integral, with an integral inverse. -/
lemma isIntMatrix_of_stdColDatum_ne_zero (hs : IsIntMatrix O s) {y : Matrix n b F}
    (hy : stdColDatum χ s y ≠ 0) :
    IsIntMatrix O y ∧ IsPrimitiveMatrix O (s * y) := by
  obtain ⟨y_int, det_unit⟩ : IsIntMatrix O y ∧ IsIntegralUnit (s * y).det := by
    grind [stdColDatum, invOnUnits]
  exact ⟨y_int, isPrimitiveMatrix_iff_int_and_unit_det.2 ⟨hs.mul y_int, det_unit⟩⟩

omit [DecidableEq n] in
/-- The standard datum of an integral `s` vanishes off the primitive matrices. -/
lemma isPrimitiveMatrix_of_stdColDatum_ne_zero (hs : IsIntMatrix O s) (y : Matrix n b F)
    (hy : stdColDatum χ s y ≠ 0) :
    IsPrimitiveMatrix O y := by
  obtain ⟨y_int, -, L, L_int, hL⟩ := isIntMatrix_of_stdColDatum_ne_zero hs hy
  -- `L` is an integral left inverse of `s * y`, so `L * s` is one of `y`.
  exact ⟨y_int, L * s, L_int.mul hs, by rwa [L.mul_assoc]⟩

/-- For integral `s`, the row datum `stdRowDatum e χ s` and the column datum `stdColDatum χ s` are
partners for `χ` over `O`. The row datum sends `x` to `χ⁻¹ (det (s; x))` (rows ordered by `e`) if
`(s; x)` lies in `GL_n(O)`, and to `0` otherwise. The column datum sends an integral `y` with
`det (s y)` a unit to `χ⁻¹ (det (s y))`, and every other `y` to `0`. Being partners means: they
vanish off the last rows `a` of `k⁻¹`, resp. the first columns `b` of `k`, for `k ∈ GL_n(O)`, and
the first at `invLastRows e k` is `χ (det k)` times the second at `firstCols e k`. -/
lemma areMatched_stdRowDatum_stdColDatum [Fintype a] (hs : IsIntMatrix O s) :
    AreMatched O e χ (stdRowDatum e χ s) (stdColDatum χ s) := by
  classical
  refine ⟨fun x (hx : stdColDatum χ 1 ((s.fromRows x).submatrix e.symm id) ≠ 0) ↦ ?_,
    fun y hy ↦ ?_, fun k hk ↦ ?_⟩
  · -- The matrix with rows `s` and `x` is some `g` in `intGL n O`; take `k = g⁻¹`.
    obtain ⟨g, hg, g_eq : g.val = 1 * (s.fromRows x).submatrix e.symm id⟩ :=
      isPrimitiveMatrix_iff.1 (isIntMatrix_of_stdColDatum_ne_zero .one hx).2
    exact ⟨g⁻¹, inv_mem hg, by ext; simp [g_eq]⟩
  · -- A primitive matrix is a block of columns of an element of `GL_n(O)`.
    exact (isValuationPair.exists_firstCols_iff e).2
      (isPrimitiveMatrix_of_stdColDatum_ne_zero hs y hy)
  · -- Let `A` have rows `s` and `invLastRows e k`. It is integral, and
    -- `A.det * k.det = (s * firstCols e k).det` with `k.det` a unit of `O`.
    let A : Matrix n n F := (s.fromRows (invLastRows e k)).submatrix e.symm id
    obtain ⟨k_int, -⟩ := mem_intGL.1 hk
    have A_int : IsIntMatrix O A := by simp_all [A, IsIntMatrix, reindex_equiv e, mem_intGL]
    have y_int : IsIntMatrix O (firstCols e k) := fun i j ↦ k_int i _
    have k_det : IsIntegralUnit k.val.det :=
      (isPrimitiveMatrix_iff_int_and_unit_det.1 ((isPrimitiveMatrix_iff_mem_intGL k).2 hk)).2
    calc stdRowDatum e χ s (invLastRows e k)
      _ = invOnUnits χ A.det := by simp [stdRowDatum, stdColDatum, A, A_int]
      _ = χ k.val.det * invOnUnits χ (A.det * k.val.det) := invOnUnits_eq_mul_of_unit k_det
      _ = χ k.val.det * stdColDatum χ s (firstCols e k) := by
        rw [det_fromRows_invLastRows, stdColDatum, ite_eq_left y_int]

variable (χ) [hχ : TameLocalChar χ]

/-! ### The tame case: local constancy and compact support -/

omit [DecidableEq n] in
/-- For tame `χ` and integral `s`, the standard datum `y ↦ χ⁻¹ (det (s y))` is locally constant with
compact support in the matrices that have a left inverse: it is a locally constant function cut off
by the clopen set of integral matrices, and it vanishes off the primitive ones. -/
lemma stdColDatum_mem_schwartzBruhat (hs : IsIntMatrix O s) :
    stdColDatum χ s ∈ schwartzBruhat {y : Matrix n b F | HasLeftInv y} := by
  have h_loc : IsLocallyConstant fun y : Matrix n b F ↦ invOnUnits χ (s * y).det :=
    hχ.isLocallyConstant_invOnUnits.comp_continuous (by fun_prop)
  have h_clopen : IsClopen {y : Matrix n b F | IsIntMatrix O y} :=
    ⟨isCompact_O.matrix.isClosed, isOpen_O.matrix⟩
  exact mem_of_support_isPrimitiveMatrix (LocallyConstant.indicator ⟨_, h_loc⟩
    h_clopen).isLocallyConstant
    (isPrimitiveMatrix_of_stdColDatum_ne_zero hs)

omit [Fintype b] [DecidableEq b] in
/-- For tame χ, the datum `stdRowDatum e χ s`, that is `x ↦ χ⁻¹ (det (s; x))`, is locally constant
with compact support in the matrices that have a right inverse. -/
lemma stdRowDatum_mem [DecidableEq a] :
    stdRowDatum e χ s ∈ schwartzBruhat {x : Matrix a n F | HasLeftInv xᵀ} := by
  -- `stdRowDatum e χ s` is `stdColDatum χ 1` composed with the map that stacks `x` under `s`;
  -- this map is continuous, and taking the rows `a` is a left inverse of it.
  let rows (M : Matrix n n F) : Matrix a n F := M.submatrix (e ∘ .inr) id
  -- Rows of an invertible matrix have a right inverse.
  have rows_full : Set.MapsTo rows {M : Matrix n n F | HasLeftInv M}
      {x : Matrix a n F | HasLeftInv xᵀ} := fun M ⟨L, hL⟩ ↦
    hasLeftInv_invLastRows_transpose e (.mkOfMulEqOne L M hL)
  have stack_cont : Continuous fun x : Matrix a n F ↦ (s.fromRows x).submatrix e.symm id := by
    refine (continuous_matrix fun i j ↦ ?_).matrix_submatrix _ _
    cases i <;> simp only [fromRows_apply_inl, fromRows_apply_inr] <;> fun_prop
  exact comp (stdColDatum_mem_schwartzBruhat χ .one) rows
    (fun x ↦ by ext; simp [rows]) rows_full stack_cont

end New

/-! ## Shear invariance of linear forms on the standard datum -/

section ShearInvariance

open MeasureTheory New SemilocalField

/-- Let `F` be a semilocal field with integer ring `O`, and `χ` a multiplicative character of `F`.
Let `s` be a `b × n` matrix over `O`, and `u` a column and `r` a row with `s u = 0` and `r u = 0`.
`stdColDatum χ s` sends an integral `y` with `det (s y)` a unit of `O` to `χ⁻¹ (det (s y))`, and
every other `y` to `0`. Suppose the linear form `Λ` is invariant under all shears `y ↦ y + u z s y`
on a space `M` of locally constant, compactly supported functions vanishing outside `U`. Then `Λ`
takes the same value on `stdColDatum χ s` and on its composite with `y ↦ y + u r y`, when both lie
in `M`. -/
lemma New.Exchange.map_shear_stdColDatum_eq {F b n : Type} [V : SemilocalField F] [Fintype b]
    [DecidableEq b]
    [Fintype n] {χ : MulChar F ℂ} {M : Submodule ℂ (Matrix n b F → ℂ)} {U : Set (Matrix n b F)}
    {s : Matrix b n F} (hs : IsIntMatrix O s) {u : Matrix n Unit F} {r : Matrix Unit n F}
    (hsu : s * u = 0) (hru : r * u = 0) {Λ : (Matrix n b F → ℂ) →ₗ[ℂ] ℂ} (hM : M ≤ schwartzBruhat U)
    (hΛ : ∀ Ψ ∈ M, ∀ z : Matrix Unit b F,
      Λ (fun y : Matrix n b F ↦ Ψ (y + u * (z * (s * y)))) = Λ Ψ)
    (h_std : stdColDatum χ s ∈ M)
    (h_shear : (fun y : Matrix n b F ↦ stdColDatum χ s (y + u * (r * y))) ∈ M) :
    Λ (fun y : Matrix n b F ↦ stdColDatum χ s (y + u * (r * y))) = Λ (stdColDatum χ s) := by
  classical
  -- Average over the shears `τ t`, for `t` an integral matrix. This does not change `Λ`, and the
  -- two functions have the same average.
  let Ψ (y : Matrix n b F) : ℂ := stdColDatum χ s (y + u * (r * y))
  let S : AddSubgroup (Matrix n b F) := V.O.toAddSubgroup.matrix
  have : CompactSpace S := isCompact_iff_compactSpace.1 isCompact_O.matrix
  let τ (t : S) (y : Matrix n b F) : Matrix n b F := y + u * (r * t.1 * (s * y))
  let mean (Φ : Matrix n b F → ℂ) (y : Matrix n b F) : ℂ := ⨍ t, Φ (τ t y) ∂.addHaar
  have h_mean {Φ : Matrix n b F → ℂ} (hΦ : Φ ∈ M) : Λ (mean Φ) = Λ Φ := by
    have h_loc : IsLocallyConstant fun (t : S) (y : Matrix n b F) ↦ Φ (τ t y) :=
      schwartzBruhat.isLocallyConstant_curry (hM hΦ) τ (fun t ↦ τ (-t))
        fun t y ↦ by simp [τ, s.mul_add, ← s.mul_assoc, hsu]
    have h_int (y : Matrix n b F) : Integrable (fun t ↦ Φ (τ t y)) (.addHaar : Measure S) :=
      (h_loc.comp (· y)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have h_diff : mean Φ - Φ = fun y ↦ ⨍ t, (Φ (τ t y) - Φ y) ∂.addHaar := by
      simp [funext_iff, mean, average, integral_sub (h_int _).to_average (integrable_const _)]
    -- The mean of a locally constant family in the kernel of `Λ` lies in this kernel.
    have h_ker (t : S) : (fun y ↦ Φ (τ t y)) - Φ ∈ LinearMap.ker Λ := by simp [τ, hΛ Φ hΦ]
    rw [← sub_eq_zero, ← map_sub, h_diff]
    exact integral_mem_of_isLocallyConstant _ (h_loc.comp (· - Φ)) h_ker
  suffices h_eq : mean Ψ = mean (stdColDatum χ s) by
    calc Λ Ψ = Λ (mean Ψ) := (h_mean h_shear).symm
      _ = Λ (mean (stdColDatum χ s)) := by rw [h_eq]
      _ = Λ (stdColDatum χ s) := h_mean h_std
  funext y
  by_cases hy : ∃ ρ : Matrix Unit b F, stdColDatum χ s (y + u * ρ) ≠ 0
  · -- Here `s * y` has an integral left inverse `g`, and the shear of `τ t y` is `τ (t + t₀) y` for
    -- the integral matrix `t₀ = (y + u * ρ) * g`.
    obtain ⟨ρ, hρ⟩ := hy
    obtain ⟨h_int, -, g, hg, hgy : g * (s * (y + u * ρ)) = 1⟩ :=
      isIntMatrix_of_stdColDatum_ne_zero hs hρ
    let t₀ : S := ⟨(y + u * ρ) * g, h_int.mul hg⟩
    have hsy : g * (s * y) = 1 := by simpa [s.mul_add, ← s.mul_assoc, hsu] using hgy
    have h_shift (t : S) : Ψ (τ t y) = stdColDatum χ s (τ (t + t₀) y) := by
      simp [Ψ, τ, t₀, Matrix.mul_assoc _ g, ← Matrix.mul_assoc _ u, hsy, hru, add_assoc,
        Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
    simp [mean, h_shift, average, integral_add_right_eq_self fun t ↦ stdColDatum χ s (τ t y)]
  · -- Otherwise both integrands vanish.
    have h_zero (ρ : Matrix Unit b F) : stdColDatum χ s (y + u * ρ) = 0 :=
      not_not.1 (not_exists.1 hy ρ)
    simp [mean, Ψ, τ, h_zero, add_assoc, ← Matrix.mul_add]

end ShearInvariance

/-! ## Terms along a line as Gauss sums -/

namespace New.Exchange

open Matrix WeilData MeasureTheory SemilocalField Space Splitting Fintype

variable {E n n' r r' b : Type} {s : n → ℤˣ} {s' : n' → ℤˣ} {t : r → ℤˣ} {t' : r' → ℤˣ} [Field E]
  [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype r]
  [DecidableEq r] [Fintype r'] [DecidableEq r'] {W : Space E n s} {W' : Space E n' s'}
  {V : Space E r t} {V' : Space E r' t'} [Fintype b] [DecidableEq b] (A : W'.Splitting W Unit)
  (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n)

section Local

variable {F : Type} [SemilocalField F] {χ : MulChar F ℂ}

/-- The matrix with rows indexed by `n' ≃ b ⊕ r'` and columns by `Unit ⊕ (b ⊕ r) ⊕ Unit`, where
`n ≃ b ⊕ r`: on the rows `b` it is `(0, (1 0), 0)` and on the rows `r'` it is `(K, (0 I), L)`. -/
noncomputable def frameMatrix (K L : Matrix r' Unit F) (I : Matrix r' r F) :
    Matrix n' (Unit ⊕ n ⊕ Unit) F :=
  ((fromRows 0 K).fromCols
    (((fromBlocks 1 0 0 I).submatrix id σ.symm).fromCols (fromRows 0 L))).submatrix σ'.symm id

omit [Fintype n] [DecidableEq n'] in
/-- For an integral frame `Q` (blocks `K`, `I`, `L` of columns with dual blocks of rows, integral
and inverse to each other), the matrix `frameMatrix σ' σ Q.K Q.L Q.I` is primitive: integral, with
an integral left inverse, which is built from the dual blocks. -/
lemma isPrimitiveMatrix_frameMatrix (Q : IntegralFrame F r' r Unit) :
    IsPrimitiveMatrix O (frameMatrix σ' σ Q.K Q.L Q.I) := by
  obtain ⟨basis_int, dual_int, -, h_dual⟩ := Q.isIntMatrix_and_mul_eq_one
  have basis_blocks : (∀ i j, Q.K i j ∈ O) ∧ (∀ i j, Q.I i j ∈ O) ∧ ∀ i j, Q.L i j ∈ O := by
    simpa [IsIntMatrix, forall_and] using basis_int
  have dual_blocks : (∀ i j, Q.dualK i j ∈ O) ∧ (∀ i j, Q.dualI i j ∈ O) ∧ ∀ i j,
    Q.dualL i j ∈ O := by
    simpa [IsIntMatrix, forall_and] using dual_int
  refine ⟨?_, (frameMatrix σ' σ Q.dualKᵀ Q.dualLᵀ Q.dualIᵀ)ᵀ, ?_, ?_⟩
  · simp [frameMatrix, ite_mem, IsIntMatrix, reindex_equiv σ, reindex_equiv σ', forall_and,
      basis_blocks, Matrix.one_apply]
  · simp [frameMatrix, ite_mem, IsIntMatrix, reindex_equiv σ, reindex_equiv σ', forall_and,
      dual_blocks, Matrix.one_apply]
  · -- Entry by entry, this follows from the nine block equations in `h_dual`.
    simp [← ext_iff, forall_and, Matrix.mul_apply, Matrix.one_apply] at h_dual
    simp [← ext_iff, frameMatrix, eq_comm, reindex_equiv σ, forall_and, h_dual,
      Matrix.mul_apply, Matrix.one_apply]

/-- If `G` is primitive (integral with an integral left inverse) and `P`, `R` are integral matrices
inverse to each other, then the standard datum `χ⁻¹ (det ·)` at `G * T * R` is the constant
`χ⁻¹ (det (R * G))` times its value at `T`. -/
lemma stdColDatum_one_mul_mul {m : Type} [Fintype m] [DecidableEq m] {G P : Matrix n' m F}
    {R : Matrix m n' F}
    (hG : IsPrimitiveMatrix O G) (hP : IsIntMatrix O P) (hR : IsIntMatrix O R) (hPR : P * R = 1)
    (hRP : R * P = 1) (T : Matrix m m F) :
    stdColDatum χ 1 (G * T * R) = invOnUnits χ (R * G).det * stdColDatum χ 1 T := by
  classical
  obtain ⟨G_int, G', G'_int, hG' : G' * G = 1⟩ := hG
  have h_det : (G * T * R).det = (R * G).det * T.det := by
    rw [← det_comm' hRP hPR, ← Matrix.mul_assoc, det_mul]
  have h_int : IsIntMatrix O (G * T * R) ↔ IsIntMatrix O T := by
    refine ⟨fun hT ↦ ?_, fun hT ↦ (G_int.mul hT).mul hR⟩
    simpa [← G'.mul_assoc, hG', hRP, mul_assoc, Matrix.mul_assoc] using G'_int.mul (hT.mul hP)
  -- `invOnUnits χ` is multiplicative on `O`.
  simp only [stdColDatum, h_int, Matrix.one_mul, h_det]
  grind [invOnUnits_mul, IsIntMatrix.det_mem, IsIntMatrix.mul]

/-- The matrix under the determinant of the datum, in the frames of the two isotropic lines. It is
block upper triangular; its diagonal blocks are `c`, the matrix with rows `p` and `y`, and the last
coordinate `z (.inr 0)` of `z`, in this order (`LineIndex n r` indexes coordinates by `n` and one
more coordinate, then by `r`, then one last coordinate) if `β = true` and in the opposite order if
`β = false`. -/
noncomputable def triangularForm (β : Bool) (c : F) (p : Matrix b n F) (y : Matrix r n F)
    (z : LineIndex n r → F) : Matrix (Unit ⊕ n ⊕ Unit) (Unit ⊕ n ⊕ Unit) F :=
  fromBlocks (cond β c (z (.inr 0)) • 1) (vecToMatrix (z ∘ .inl ∘ .inl)) 0
    (((p.fromRows y).submatrix σ.symm id).fromBlocks
      ((fromRows 0 (vecToMatrix (z ∘ .inl ∘ .inr))).submatrix σ.symm id) 0
      (cond β (z (.inr 0)) c • 1))

open scoped Classical in
omit [DecidableEq r] [Fintype b] [DecidableEq b] in
/-- The standard datum at `triangularForm σ β c p y z`, times `ε`, is a product over the coordinates
of `z` times the standard datum `stdRowDatum σ χ p y`. Each coordinate contributes the indicator
function of `O`; the last one has the further factor `ε * χ⁻¹(c) * χ⁻¹(z i)` on units. -/
lemma mul_stdColDatum_triangularForm (ε : ℂ) (β : Bool) (c : F) (p : Matrix b n F)
    (y : Matrix r n F) (z : LineIndex n r → F) :
    let f : LineIndex n r → F → ℂ :=
      1 ⊕ᵥ fun (_ : Unit × Unit) (x : F) ↦ ε * invOnUnits χ c * invOnUnits χ x
    ε * stdColDatum χ 1 (triangularForm σ β c p y z) =
      (∏ i : LineIndex n r, if z i ∈ O then f i (z i) else 0) * stdRowDatum σ χ p y := by
  intro f
  let M : Matrix n n F := (p.fromRows y).submatrix σ.symm id
  have h_int : IsIntMatrix O (triangularForm σ β c p y z) ↔
      IsIntMatrix O M ∧ c ∈ O ∧ ∀ i, z i ∈ O := by
    cases β <;> simp [triangularForm, M, IsIntMatrix, reindex_equiv σ, Unique.forall_iff,
      vecToMatrix] <;> grind
  have h_det : (triangularForm σ β c p y z).det = c * z (.inr 0) * M.det := by
    cases β <;> simp [triangularForm, M, det_fromBlocks_zero₂₁] <;> ring
  have h_prod : (∏ i, if z i ∈ O then f i (z i) else 0) =
      if ∀ i, z i ∈ O then ε * invOnUnits χ c * invOnUnits χ (z (.inr 0)) else 0 := by
    simp [f, prod_ite_zero, prod_prod_type]
  -- It remains that `invOnUnits χ` is multiplicative on `O` and vanishes off `O`.
  simp only [h_prod, stdRowDatum, stdColDatum, Matrix.one_mul, h_int, h_det]
  grind [invOnUnits_mul, mul_mem, invOnUnits, IsIntMatrix.det_mem]

/-- The quotient `invOnUnits χ x / invOnUnits χ y` is `χ⁻¹(x) χ(y)` if `x` and `y` are units of
`O`. Otherwise it is `0`, as its numerator or its denominator is `0`. The lemma states this under
a further condition `q`. -/
lemma ite_isIntegralUnit_eq_ite_invOnUnits_div (q : Prop) (x y : F) [Decidable q]
    [Decidable (q ∧ IsIntegralUnit x ∧ IsIntegralUnit y)] :
    (if q ∧ IsIntegralUnit x ∧ IsIntegralUnit y then (χ x)⁻¹ * χ y else 0) =
      if q then invOnUnits χ x / invOnUnits χ y else 0 := by
  simp only [invOnUnits]
  split_ifs <;> simp_all

end Local

/-- In the frame of `lineTermSplitting A X β` (the matrix `frameAt` of its basis, with coordinates
indexed by `LineIndex n r` and by `r × n`), at the point with line coordinate `a` and other
coordinates `z` and `y`, the standard datum of `p * I'` equals `stdColDatum χ 1` (`χ⁻¹ det` if
integral with unit determinant, else `0`) at the product of `G` (built by `σ'`, `σ` from the frame
of `X`), the block triangular matrix `triangularForm` and the inverse frame `R` of `A`. -/
lemma stdRowDatum_frameAt_lineTermSplitting (X : V'.Splitting V Unit) [IsBaseAdapted A]
    [IsBaseAdapted X] {F : Type} [SemilocalField F] {S : Set (FinPlace E)} {π : 𝔸f E →+* F}
    {χ : MulChar F ℂ} (rd : ReadsAt S π) (a : 𝔸 E) (p : Matrix b n F) (β : Bool)
    (y : Matrix r n F) (z : LineIndex n r → F) :
    let w (i : LineIndex n r) : 𝔸 E := a * i.isRight.toNat
    let R : Matrix (Unit ⊕ n ⊕ Unit) n' F :=
      fromRows (adaptedFrame rd A).dualK (fromRows (adaptedFrame rd A).dualI
        (adaptedFrame rd A).dualL)
    let G : Matrix n' (Unit ⊕ n ⊕ Unit) F :=
      frameMatrix σ' σ (adaptedFrame rd X).K (adaptedFrame rd X).L (adaptedFrame rd X).I
    let πf (c : 𝔸 E) : F := π c.2
    stdRowDatum σ' χ (p * (adaptedFrame rd A).dualI)
        (vecToMatrix (((lineTermSplitting A X β).frameAt 1 (lineTermBasis W V)).map πf *ᵥ
          (πf ∘ w ⊕ᵥ z ⊕ᵥ matrixToVec y))) =
      stdColDatum χ 1 (G * triangularForm σ β (π a.2) p y z * R) := by
  intro w R G πf
  -- It suffices to compare the two matrices. Insert the Kronecker form of the frame of the line
  -- term (`↓`: before its factors are rewritten) and multiply out the blocks.
  refine congrArg (stdColDatum χ 1) ?_
  simp +zetaDelta [↓frameAt_lineTermSplitting, frameMatrix, triangularForm, stdForm,
    adaptedFrame, mulVec, dotProduct, iCoord, sum_prod_type, vecToMatrix, matrixToVec, mul_assoc,
    Matrix.mul_apply, Matrix.mul_assoc, Finset.sum_add_distrib, submatrix_id_mul,
    fromCols_mul_fromBlocks, fromBlocks_mul_fromRows, fromCols_mul_fromRows, Matrix.add_mul]
  -- It remains to rearrange the products and sums in each entry.
  cases β <;> congr with ⟨⟩ <;>
    simp [Finset.mul_sum, diagonal, mul_add, mul_assoc, Matrix.mul_apply, Finset.sum_add_distrib]
  all_goals grind

open scoped Classical in
/-- Let `A` and `X` be adapted splittings of a hyperbolic plane off `W'` and `V'`, leaving `W` and
`V`. `lineTerm A X β x` maps data on `Hom(W', V')` to data on `Hom(W, V)`, and `β` picks one of two
models. A datum `localDatum W' V' v Φ rd` has real part `v` (in the Fock space `PairFock`). At a set
`S` of places it is `Φ`, read through `π` into the semilocal field `F` (subring `O`, element `ϖ`),
and elsewhere it is the vacuum. `stdRowDatum σ χ p y` is `χ⁻¹ det` of the rows of `p` and `y`
ordered by `σ` if that matrix is in `GL(O)`, else `0`. There are nonzero constants `l β` such that
for every tame `χ` there is a number `γ` with (a) `|γ|²` the inverse of the order of the residue
ring and (b) the following. The term at `x = scaleIdele E * a` (a fixed idele times `a`) maps the
datum with real part `v` and, at `S`, `stdRowDatum σ' χ (p * I')` (`I'` reads the coordinates of `W`
in the frame of `A`) to a scalar times the datum with real part `lineTermReal A X β a.1 v` and, at
`S`, `stdRowDatum σ χ p`. Here `a.1` and `a.2` are the infinite and finite parts of `a`. The scalar
is `l β * γ * χ⁻¹(a) * χ(ϖ ā)`, read at `S`, if `a.2` is integral at every finite place outside `S`
and its conjugate and both `a` and `ϖ ā` are units of `O` at `S`; otherwise it is `0`. -/
lemma exists_lineTerm_localDatum (X : V'.Splitting V Unit) [IsBaseAdapted A] [IsBaseAdapted X] :
    ∃ l : Bool → ℂˣ, ∀ {F : Type} [SemilocalField F] {S : Set (FinPlace E)} {π : 𝔸f E →+* F}
      {χ : MulChar F ℂ} (rd : ReadsAt S π) (hχ : TameLocalChar χ), ∃ γ : ℂ,
      -- (a)
      ‖γ‖ ^ 2 = (Nat.card hχ.ResidueRing : ℝ)⁻¹ ∧
      -- (b)
      ∀ (p : Matrix b n F) (β : Bool) (v : PairFock E s' t') (x : 𝔸 E),
        let a : 𝔸 E := x * (scaleIdele E)⁻¹.val
        lineTerm A X β x (localDatum W' V' v (stdRowDatum σ' χ (p * (adaptedFrame rd A).dualI)) rd)
          =
          (l β * γ * if idem S.conjClosureᶜ * a.2 ∈ Ô E ∧ IsIntegralUnit (π a.2) ∧
              IsIntegralUnit (π (star a.2) * ϖ.val) then
            (χ (π a.2))⁻¹ * χ (π (star a.2) * ϖ.val) else 0) •
            localDatum W V (lineTermReal A X β a.1 v) (stdRowDatum σ χ p) rd := by
  -- `lineTerm A X β` is the mixed term of a splitting with an explicit adapted frame, so
  -- `slice_localDatum` computes it once the datum is factored along that frame. One factor
  -- integrates to a Gauss sum, the others to `1`.
  refine ⟨fun β ↦ vacuumFactor (isAdapted_lineTermSplitting A X β), fun {F} _ {S π χ} rd hχ ↦ ?_⟩
  obtain ⟨γ, hγ, h_gauss⟩ : ∃ γ : ℂ, ‖γ‖ ^ 2 = (Nat.card hχ.ResidueRing : ℝ)⁻¹ ∧ ∀ c : F,
      ∫ x in (O : Subring F), invOnUnits χ x * rd.ψ (c * x) = γ / invOnUnits χ (ϖ.val * c) := by
    simpa only [div_invOnUnits] using exists_local_gauss_sum hχ rd.hasIntegralConductor_psi
  -- `P` and `R` are the integral frame of `A` and its inverse, `G` is built from the frame of `X`.
  let Q : IntegralFrame F n' n Unit := adaptedFrame rd A
  let P : Matrix n' (Unit ⊕ n ⊕ Unit) F := fromCols Q.K (fromCols Q.I Q.L)
  let R : Matrix (Unit ⊕ n ⊕ Unit) n' F := fromRows Q.dualK (fromRows Q.dualI Q.dualL)
  obtain ⟨P_int, R_int, hPR : P * R = 1, hRP : R * P = 1⟩ := Q.isIntMatrix_and_mul_eq_one
  let G : Matrix n' (Unit ⊕ n ⊕ Unit) F :=
    frameMatrix σ' σ (adaptedFrame rd X).K (adaptedFrame rd X).L (adaptedFrame rd X).I
  have G_prim : IsPrimitiveMatrix O G := isPrimitiveMatrix_frameMatrix σ' σ _
  -- `R * G` is primitive, so `ε = χ⁻¹ (det (R * G))` has absolute value one.
  obtain ⟨-, det_unit : IsIntegralUnit (R * G).det⟩ := isPrimitiveMatrix_iff_int_and_unit_det.1
    ((IsPrimitiveMatrix.mul_iff ⟨R_int, P, P_int, hPR⟩).2 G_prim)
  let ε : ℂ := invOnUnits χ (R * G).det
  refine ⟨ε * γ, by simp [ε, invOnUnits, det_unit, hχ.norm_eq_one, hγ], ?_⟩
  intro p β v x a
  -- The point of translation is `scaleIdele E • w`, with `w` zero except in the last coordinate.
  let w (i : LineIndex n r) : 𝔸 E := a * i.isRight.toNat
  have h_point : (0 ⊕ᵥ matrixToVec (scalar Unit x) : LineIndex n r → 𝔸 E) = scaleIdele E • w := by
    simp [funext_iff, w, a, Units.smul_def, mul_comm x, matrixToVec, mul_assoc]
  let πf (c : 𝔸 E) : F := π c.2
  -- The factors of the datum: `1` in all coordinates but the last.
  let f : LineIndex n r → F → ℂ :=
    1 ⊕ᵥ fun (_ : Unit × Unit) (c : F) ↦ ε * invOnUnits χ (π a.2) * invOnUnits χ c
  have h_factor (y : Matrix r n F) (z : LineIndex n r → F) :
      stdRowDatum σ' χ (p * Q.dualI) (vecToMatrix (((lineTermSplitting A X β).frameAt 1
          (lineTermBasis W V)).map πf *ᵥ (πf ∘ w ⊕ᵥ z ⊕ᵥ matrixToVec y))) =
        (∏ i, if z i ∈ O then f i (z i) else 0) * stdRowDatum σ χ p y := by
    rw [stdRowDatum_frameAt_lineTermSplitting,
      stdColDatum_one_mul_mul G_prim P_int R_int hPR hRP, mul_stdColDatum_triangularForm]
  -- `slice_localDatum` leaves one integral for each `f i`; the last one is given by `h_gauss`.
  have h_integrals : ∏ i, ∫ t in (O : Subring F), rd.ψ (π (star (w i).2) * t) * f i t =
      ε * γ * (invOnUnits χ (π a.2) / invOnUnits χ (π (star a.2) * ϖ.val)) := by
    simp [w, f, integral_const_mul, Set.univ_inter, volume_O, Measure.real, h_gauss,
      mul_comm (rd.ψ _), mul_assoc, mul_comm ϖ.val, mul_div_left_comm]
  rw [ite_isIntegralUnit_eq_ite_invOnUnits_div, lineTermReal, lineTerm_eq_slice, h_point,
    slice_localDatum rd (isAdapted_lineTermSplitting A X β) (stdRowDatum_mem _ _) w v f h_factor,
    h_integrals]
  simp [w, mul_assoc]

end New.Exchange

/-!
## Fourier coefficients of an equivariant lift as functionals of the datum

Here `S = 𝔠.ramifiedPlaces`, and `componentsAt 𝔠` takes the components of an adele at `S`.

* `New.Exchange.IsEquivariantLift.apply_shear`: translation by an element supported on `S ∪ S̄` that
  is a shear at `S` corresponds to a shear of the datum.
-/

namespace New.Exchange.IsEquivariantLift

open Matrix G Space.Splitting

variable {E n₀ a b m p : Type} [Field E] [CMType E] [WeilData E] [Fintype a] [Fintype b]
  [DecidableEq b] [Fintype m] [DecidableEq m] {μ : NumberField.InfinitePlace E → ℤ}
  {𝔠 : SplitTameChar E μ} {r : m → ℤˣ} {X : Space E m r}
  {M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ)}
  {𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ}

omit [WeilData E] in
/-- An element of the adelic unitary group with matrix `1 + (e C - ē C')`, where `e` is the
idempotent of `S`, is trivial at infinity, is supported on `S ∪ S̄` and has component `1 + C`
at `S`. -/
lemma components_of_mat_eq_one_add (g : G E r) (C C' : Matrix m m (𝔸 E))
    (hg : g.adeleMatrix = 1 + ((idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • C - star
      (idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • C')) :
    ((1, g.2) : G E r) = g ∧ g.2 ∈ New.Gf.supportedOn m 𝔠.ramifiedPlaces ∧
      (atPlaces 𝔠.ramifiedPlaces g.2).1 = (1 + C).map (componentsAt 𝔠) := by
  refine ⟨?_, ?_, ?_⟩
  · -- both idempotents vanish at infinity
    aesop (add simp [Prod.ext_iff, funext_iff, Matrix.one_apply, ext_iff.symm])
  · -- both idempotents vanish at the places outside `S ∪ S̄`
    aesop (add simp [Gf.supportedOn, Gf.atPlace, star_idem, Matrix.one_apply, ext_iff.symm, Prod.ext_iff,
      funext_iff])
  · -- at the places of `S` the first idempotent is `1` and the second is `0`
    aesop (add simp [atPlaces, 𝔠.star_notMem, funext_iff, star_idem, Matrix.one_apply, ext_iff.symm,
      Prod.ext_iff])

/-- Let `𝒟` be an equivariant lift on `M` and let `ν` in the unitary group have matrix
`1 + e c k - ē B` (`e` the idempotent of `S`), so that it is `1 + c k` at `S`, with `k c = 0`.
Shearing a datum in `M` by the components at `S` (`componentsAt`) of `x⁻¹ ν x` keeps it in `M`, and
the lift of the sheared datum at `y x` is the lift of the datum at `y ν⁻¹ x`. -/
lemma apply_shear (h𝒟 : IsEquivariantLift 𝔠 X M 𝒟) {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : Ψ ∈ M) {ν : G E r} {c : Matrix m a (𝔸 E)} {k : Matrix a m (𝔸 E)} {B : Matrix m m (𝔸 E)}
    (hν : adeleMatrix ν = 1 + ((idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • (c * k) - star
      (idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • B))
    (hkc : k * c = 0) (x : G E r) :
    let Ψ' (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ := Ψ (y +
      (adeleMatrix x⁻¹ * c).map (componentsAt 𝔠) * ((k * adeleMatrix x).map (componentsAt 𝔠) * y))
    Ψ' ∈ M ∧ ∀ y : G E r, 𝒟 Ψ' (y * x) = 𝒟 Ψ (y * (ν⁻¹ * x)) := by
  classical
  -- The conjugate `g = x⁻¹ ν x` is supported on S ∪ S̄, and its component at S is the shear
  -- `1 + (x⁻¹ c) (k x)`, of determinant 1 since `k * c = 0`. The law `h𝒟.map_translate` for g at
  -- the points `y * (ν⁻¹ * x)` is the claim, because `y * (ν⁻¹ * x) * g = y * x`.
  intro Ψ'
  let g : G E r := x⁻¹ * (ν * x)
  let e : 𝔸 E := idemAdele 𝔠.ramifiedPlaces
  have h_mat : g.adeleMatrix = 1 + (e • (x⁻¹.adeleMatrix * c * (k * x.adeleMatrix)) -
      star e • (x⁻¹.adeleMatrix * (B * x.adeleMatrix))) := by
    simp [g, e, adeleMatrix_mul, hν, mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_assoc,
      ← adeleMatrix_mul x⁻¹]
  obtain ⟨h_fin, h_supp, h_at⟩ := components_of_mat_eq_one_add g _ _ h_mat
  have h_det : (atPlaces 𝔠.ramifiedPlaces g.2).val.det = 1 := by
    rw [h_at, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_one_add_mul_comm]
    simp [← Matrix.mul_assoc, k.mul_assoc, ← adeleMatrix_mul, hkc]
  have h_shear : (fun y ↦ Ψ ((atPlaces 𝔠.ramifiedPlaces g.2).1 * y)) = Ψ' := by
    simp [Ψ', h_at, Matrix.map_add, Matrix.add_mul, Matrix.mul_assoc]
  obtain ⟨h_mem, h_law⟩ := h𝒟.map_translate hΨ g.2 h_supp
  simp only [h_shear, h_det, h_fin] at h_mem h_law
  exact ⟨h_mem, fun y ↦ by simpa [g, mul_assoc] using h_law (y * (ν⁻¹ * x))⟩

/-- Let `𝒟` be an equivariant lift on `M` and let `ν` in the unitary group have matrix
`1 + e c k - ē B` (`e` the idempotent of `S`), so that it is `1 + c k` at `S`, with `k c = 0`.
Shearing a datum in `M` by the components at `S` (`componentsAt`) of `x⁻¹ ν x` keeps it in `M` and
moves the point at which the Fourier coefficient `H.centreCoeff T` of its lift is taken from
`ν⁻¹ x` to `x`. -/
lemma centreCoeff_shear (h𝒟 : IsEquivariantLift 𝔠 X M 𝒟) [Fintype p] [DecidableEq p] [Fintype n₀]
    [DecidableEq n₀] {s₀ : n₀ → ℤˣ} {X₀ : Space E n₀ s₀} (H : X.Splitting X₀ p) (T : Matrix p p E)
    {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ} (hΨ : Ψ ∈ M) {ν : G E r} {c : Matrix m a (𝔸 E)}
    {k : Matrix a m (𝔸 E)} {B : Matrix m m (𝔸 E)}
    (hν : adeleMatrix ν = 1 + ((idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • (c * k) - star
      (idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • B))
    (hkc : k * c = 0) (x : G E r) :
    let Ψ' (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ := Ψ (y +
      (adeleMatrix x⁻¹ * c).map (componentsAt 𝔠) * ((k * adeleMatrix x).map (componentsAt 𝔠) * y))
    Ψ' ∈ M ∧ H.centreCoeff T (𝒟 Ψ') x = H.centreCoeff T (𝒟 Ψ) (ν⁻¹ * x) :=
  (h𝒟.apply_shear hΨ hν hkc x).imp_right fun h_shift ↦ by simp only [centreCoeff, h_shift]

/-- Let `𝒟` be an equivariant lift on `M` (functions of `m × b` matrices over the completions at the
ramified places `S` of `𝔠`) to functions on the unitary group of `X`, and let `H` split `X` over
`X₀`. Fix `T` a `p × p` matrix over `E`. (a) At each point `x`, the `T`-th Fourier coefficient
`Ψ ↦ H.centreCoeff T (𝒟 Ψ) x` along the centre of the radical of `H` is, on `M`, the restriction of
a linear functional `L`. Here `H.kAdelic` is the adelic frame of the isotropic subspace of `H` and
`H.lCoord` its conjugate transpose times the form, a matrix of coordinates. (b) The shear of `Ψ` by
`z` along this frame at `x` stays in `M` and multiplies `L Ψ` by `ψ_S (tr (T_S z))`, with `ψ_S` the
additive character at `S` and `T_S` the matrix of components at `S` of `δ⁻¹ T`, where `δ` is the
idele `invDifferentIdele E`. -/
lemma exists_linear_centreCoeff (h𝒟 : IsEquivariantLift 𝔠 X M 𝒟) [Fintype p] [DecidableEq p]
    [Fintype n₀] [DecidableEq n₀] {s₀ : n₀ → ℤˣ} {X₀ : Space E n₀ s₀} (H : X.Splitting X₀ p)
    (T : Matrix p p E) (x : G E r) :
    ∃ L : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] ℂ, ∀ Ψ ∈ M,
      -- (a)
      L Ψ = H.centreCoeff T (𝒟 Ψ) x ∧
      -- (b)
      ∀ z : Matrix p p (LocProd 𝔠.ramifiedPlaces),
        let Ψ' (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ :=
          Ψ (y + (x⁻¹.adeleMatrix * H.kAdelic).map (componentsAt 𝔠) * z *
            ((H.lCoord * x.adeleMatrix).map (componentsAt 𝔠) * y))
        Ψ' ∈ M ∧ L Ψ' = 𝔠.readsAt.ψ
          (((invDifferentIdele E)⁻¹.val • T.map toAdele).map (componentsAt 𝔠) * z).trace • L Ψ := by
  -- The coefficient is linear on M; extend it to a functional on all functions.
  let L₀ : M →ₗ[ℂ] ℂ :=
    { toFun Ψ := H.centreCoeff T (𝒟 Ψ) x
      map_add' Ψ Φ := by
        simpa using H.centreCoeff_add (h𝒟.isAutFunction Ψ.2) (h𝒟.isAutFunction Φ.2) T x
      map_smul' := by simp [centreCoeff, ← quotMean_const_mul, mul_left_comm] }
  obtain ⟨L, hL₀ : L ∘ₗ M.subtype = L₀⟩ := L₀.exists_extend
  have hL Φ (hΦ : Φ ∈ M) : L Φ = H.centreCoeff T (𝒟 Φ) x := LinearMap.congr_fun hL₀ ⟨Φ, hΦ⟩
  refine ⟨L, fun Ψ hΨ ↦ ⟨hL Ψ hΨ, fun z ↦ ?_⟩⟩
  -- Lift z to an adelic matrix N. The shear by z is the one of `centreCoeff_shear` for the central
  -- element `ν = H.radicalCentre (idemAdele S • N)`.
  obtain ⟨N, rfl⟩ : ∃ N : Matrix p p (𝔸 E), N.map (componentsAt 𝔠) = z :=
    ⟨z.map (0, adeleOfLocal _ ·), ext fun i j ↦ evalPlaces_adeleOfLocal _ (z i j)⟩
  let e : 𝔸 E := idemAdele 𝔠.ramifiedPlaces
  have h_mat : (H.radicalCentre (e • N)).adeleMatrix = 1 +
      (e • (H.kAdelic * N * H.lCoord) - star e • (H.kAdelic * Nᴴ * H.lCoord)) := by
    rw [H.adeleMatrix_radicalCentre]
    simp [Matrix.mul_sub, Matrix.sub_mul]
  obtain ⟨h_mem, h_cf⟩ := h𝒟.centreCoeff_shear H T hΨ h_mat (by simp [← Matrix.mul_assoc]) x
  -- The coefficient at `ν⁻¹ * x` is `ψ (tr (T * idemAdele S • N))` times the coefficient at `x`.
  rw [← H.centreCoeff_radicalCentre_mul (h𝒟.isAutFunction hΨ) (e • N) (_ * x),
    mul_inv_cancel_left] at h_cf
  -- The character at S is `ψf` twisted by the finite part of `invDifferentIdele E`, which cancels
  -- `(invDifferentIdele E)⁻¹`.
  have h_char : 𝔠.readsAt.ψ (((invDifferentIdele E)⁻¹.1 • T.map toAdele * N).map
      (componentsAt 𝔠)).trace = stdAddChar E (T.map toAdele * e • N).trace := by
    have h_δ : algebraMap E (𝔸f E) WeilData.j * WeilData.α.val * star WeilData.α.val =
        (invDifferentIdele E).1.2 := rfl
    rw [← AddMonoidHom.map_trace, componentsAt, RingHom.comp_apply, ReadsAt.psi_apply,
      stdLattice.selfDualAddChar_apply, h_δ, mul_left_comm, RingHom.coe_snd, ← Prod.snd_mul]
    simp [stdAddChar, e]
  simp only [← Matrix.map_mul, Matrix.mul_assoc x⁻¹.adeleMatrix]
  exact ⟨h_mem, by rw [hL _ h_mem, hL _ hΨ, h_cf, h_char, smul_eq_mul]⟩

/-- If `𝒟` is an equivariant lift on `M` (automorphic values, equivariant for translations at `S`),
the data in `M` that `𝒟` kills are stable under translation by invertible matrices over the
completions at `S`. -/
lemma comp_mul_mem_ker (h𝒟 : IsEquivariantLift 𝔠 X M 𝒟) (g : GL m (LocProd 𝔠.ramifiedPlaces))
    (Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) (hΨ : Ψ ∈ M ⊓ 𝒟.ker) :
    (fun y : Matrix m b (LocProd 𝔠.ramifiedPlaces) ↦ Ψ (g.val * y)) ∈ M ⊓ 𝒟.ker := by
  -- g is the component at S of some k supported on S ∪ S̄; by `map_translate` the image of the
  -- translate of Ψ, translated by k, is a multiple of `𝒟 Ψ = 0`.
  obtain ⟨h_mem, h_zero : 𝒟 Ψ = 0⟩ := hΨ
  obtain ⟨k, hk, rfl⟩ := 𝔠.exists_atPlaces_eq g
  obtain ⟨h_mem', h_law⟩ := h𝒟.map_translate h_mem k hk
  refine ⟨h_mem', funext fun z : G E r ↦ ?_⟩
  obtain ⟨x, rfl⟩ := mul_right_surjective (1, k) z
  simp [h_law x, h_zero]

end New.Exchange.IsEquivariantLift

end

end GrhPort1

-- Lib.SiegelWeil.Tower.LargeSideConstantTerm
section GrhPort2

/-!
# Removing a plane: the constant term on the side of the large space

Let `W' = W ⊕ H` and `V' = V ⊕ H` be hermitian spaces over the CM field `E`, with `H` a hyperbolic
plane and `W` of even rank. On standard data, the constant term of the theta integral of `(W', V')`
along the new isotropic line of `W'` unfolds to Tate's integral `𝒵(e + 1)`, `e = rk V - rk W / 2`,
for the base change of the character.

Neither side of Poisson's formula on the line has a term at `0`, so `𝒵` is analytic on the real
line. For `x ≥ 1` its value is, up to an explicit factor, `L(x)` times the theta integral of
`(W, V)` at a cone integral (`New.Exchange.exists_zetaIntegral`). This gives the constant term for
`e ≥ 0` (`New.Exchange.exists_planeConstantTerm_eq_thetaLarge_cone`) and, through the other side of
Poisson's formula, for `e < 0` (`New.Exchange.exists_planeConstantTerm_eq_thetaLarge_dualCone`).

## Main definitions and results

* `New.Exchange.exists_planeConstantTerm_eq_thetaLarge_cone`: for `z = rk V - rk W / 2 ≥ 0`, with
  `rk W = card n` even, a Schwartz vector `v'` and integral `y`, the constant term along `A` of the
  theta integral of `(W', V')` is `γ` times the theta integral of `(W, V)` on
  `cone A X μ (z + 1) v'` and `stdRowDatum σ 𝔠.semilocalChar y`.
* `New.Exchange.exists_planeConstantTerm_eq_thetaLarge_dualCone`: the same for
  `rk V - rk W / 2 = -z - 1 < 0`, at `u = 1`, with `dualCone A X μ (z + 1) v'` in place of the cone.

Notions from other files:
* `𝔠 : SplitTameChar E μ` is a character `𝔠.character` of `[U(1)]` of positive weight `μ`, tamely
  ramified exactly on a finite set `𝔠.ramifiedPlaces` of places disjoint from its conjugate;
  `𝔠.semilocalChar` is `t ↦ ν(t / t̄)`, for `ν = 𝔠.character`, on the product
  `LocProd 𝔠.ramifiedPlaces` of the completions at `𝔠.ramifiedPlaces`.
* `A : W'.Splitting W Unit` is a decomposition `W' = W ⊕ H`; it is `IsBaseAdapted` if its frames are
  orthonormal at the infinite places and integral at the finite places.
* `localDatum W V v Φ 𝔠.readsAt` is the datum on `Hom(W, V)` with real part `v`, the function `Φ` at
  the places of `𝔠.ramifiedPlaces` and the vacuum elsewhere; `thetaLarge W V 𝔠 v Φ` is its theta
  integral over `[U(V)]`.
* `stdRowDatum σ χ y` sends `x` to `χ⁻¹` of the determinant of the matrix with the rows of `y` and
  `x` if that matrix is integral with integral inverse, and to `0` otherwise.
* `New.Exchange.lSharp` (from `Lib.SiegelWeil.Tower.FiniteTateIntegral`) is
  `L♯(z) = |L^S(z, ν)| ∏_{w ∈ S} q_w ^ (z - 1/2)` for `ν = 𝔠.character`, `S = 𝔠.ramifiedPlaces`.

## Relation to the literature

Known result: the tower property for the constant term of a theta lift along an isotropic line. In
the literature the lifted form is cuspidal, whereas here it is a character, the data are ramified,
and the isotropic orbit survives as a Tate integral. The constant term is therefore the smaller lift
times a factor whose size is given by a Hecke L-value. Source: S. Rallis, On the Howe duality
conjecture, Compositio Math. 51 (1984), Thm I.1.1; for the unitary case, C. Wu, Irreducibility of
theta lifting for unitary groups, J. Number Theory 133 (2013), Prop. 3.1.
-/

noncomputable section

namespace New.Exchange

open MeasureTheory Measure WeilData SemilocalField Space Fintype Real Complex Set

open NumberField (InfinitePlace)

/-! ### The standard data of a pair with one more plane -/

section

variable {E : Type} [Field E] [CMType E] {μ : InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ}
  [WeilData E] {n n' r r' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  [Fintype r] [DecidableEq r] [Fintype r'] [DecidableEq r'] {s : n → ℤˣ} {s' : n' → ℤˣ}
variable {t : r → ℤˣ} {t' : r' → ℤˣ} {W : Space E n s} {W' : Space E n' s'} {V : Space E r t}
  {V' : Space E r' t'} {b : Type} {ν : AutChar E}
  (A : W'.Splitting W Unit) (X : V'.Splitting V Unit) [IsBaseAdapted A]

/-- Adding `card b` hyperbolic planes to `W` multiplies the twisted character
`rankTwist ν n = ν * upsilonU1 ^ (card n / 2)` by `upsilonU1 ^ card b`. -/
theorem rankTwist_eq_mul_of_splitting [Fintype b] [DecidableEq b] (A : W'.Splitting W b) :
    rankTwist ν n' = rankTwist ν n * upsilonU1 ^ card b := by
  rw [rankTwist, rankTwist, A.card_eq, Nat.add_mul_div_left _ _ two_pos, pow_add, mul_assoc]

/-- The datum on `Hom(W, V)` with real part the Fock vector `v` and with the function `Φ` at the
ramified places of the split tame character `𝔠` is homogeneous in `Φ`. -/
theorem smul_localDatum (c : ℂ) (v : PairFock E s t)
    (Φ : Matrix r n (LocProd 𝔠.ramifiedPlaces) → ℂ) :
    c • localDatum W V v Φ 𝔠.readsAt = localDatum W V v (c • Φ) 𝔠.readsAt := by
  rw [← map_smul, smul_schrodingerOp]
  rfl

/-- Let `f` be the datum of the pair `(W, V)` with real part `v` and, at the ramified places of the
split tame character `𝔠`, the standard function `stdRowDatum σ 𝔠.semilocalChar z` of a matrix `z`
with entries in the ring `O` of local integers. Then `f` is fixed by the integral finite points `k`
of `U(V)` in the Weil representation twisted by `rankTwist 𝔠.character⁻¹ n` and any character
`c`. -/
theorem pairWeil_stdRowDatum_eq_self [Fintype b] [DecidableEq b]
    {c : AutChar E} {v : PairFock E s t}
    {z : Matrix b n (LocProd 𝔠.ramifiedPlaces)} {k : Gf E r} {f : 𝒮 (W.hom V)} (σ : b ⊕ r ≃ n)
    (hz : IsIntMatrix O z) (hk : k ∈ stdLevel E r)
    (hf : localDatum W V v (stdRowDatum σ 𝔠.semilocalChar z) 𝔠.readsAt = f) :
    pairWeil W V (rankTwist 𝔠.character⁻¹ n) c (1, (k : G E t)) f = f := by
  -- The point `k` translates the standard function by `atPlaces _ k⁻¹` and multiplies it by a
  -- character value. The translation multiplies the function by the inverse of that value.
  subst hf
  obtain ⟨hk_int, hk_inv⟩ := mem_intGL.1 hk
  have h_translate (x : Matrix r n (LocProd 𝔠.ramifiedPlaces)) :
      𝔠.semilocalChar (atPlaces 𝔠.ramifiedPlaces k⁻¹).val.det * stdRowDatum σ 𝔠.semilocalChar z
        ((atPlaces 𝔠.ramifiedPlaces k⁻¹).val * x) =
        stdRowDatum σ 𝔠.semilocalChar z x :=
    (areMatched_stdRowDatum_stdColDatum σ hz).left_mul <| mem_intGL.2
      ⟨fun i j ↦ evalPlaces_mem_O _ (hk_inv i j), fun i j ↦ evalPlaces_mem_O _ (hk_int i j)⟩
  have h_char : ((rankTwist 𝔠.character⁻¹ n).val (detFin t k) * (c.val (detFin s 1))⁻¹).val =
      𝔠.semilocalChar (atPlaces 𝔠.ramifiedPlaces k⁻¹).val.det := by
    rw [← 𝔠.character_detFin_eq_of_mem_stdLevel (s := t) (inv_mem hk)]
    simp [detFin, ← map_inv, rankTwist, circleChar_inv_apply,
      upsilonU1_detFin_eq_one_of_mem_stdLevel hk, Prod.mk_one_one]
  refine (𝔠.readsAt.pairWeil_localDatum_of_mem_stdLevel (stdRowDatum_mem σ 𝔠.semilocalChar)
    (one_mem _)
    hk).trans ?_
  rw [h_char, smul_localDatum]
  congr with x
  simpa [atPlaces, Gf.subtype_eq_val, Gf.coe_inv, ← map_inv] using h_translate x

variable (𝔠) in
/-- The datum of the pair `(W', V')` with `v` at the real places and, at the places
`𝔠.ramifiedPlaces`, the standard datum of `y` composed with the projection to `W`. -/
abbrev planeDatum (σ' : b ⊕ r' ≃ n') (v : PairFock E s' t')
    (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) :
    𝒮 (W'.hom V') :=
  localDatum W' V' v (stdRowDatum σ' 𝔠.semilocalChar (y * (adaptedFrame 𝔠.readsAt A).dualI))
    𝔠.readsAt

variable (𝔠 V') in
/-- The constant term along `A`, at the point `(u, g)` of the Levi subgroup, of the theta integral
of `(W', V')` on `planeDatum 𝔠 A σ' v y`. -/
abbrev planeConstantTerm (σ' : b ⊕ r' ≃ n') (v : PairFock E s' t')
    (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (u : (𝔸 E)ˣ) (g : G E s) : ℂ :=
  ∫ q : Matrix n Unit (𝔸 E) × Matrix Unit Unit (𝔸 E),
    thetaLarge W' V' 𝔠 v (stdRowDatum σ' 𝔠.semilocalChar (y * (adaptedFrame 𝔠.readsAt A).dualI))
    (lineRadical A q * A.levi (Matrix.GeneralLinearGroup.scalar Unit u, g)) ∂radicalMeasure

/-- For every matrix `y` the datum `planeDatum 𝔠 A σ' v y` (`v` at the real places, the standard
datum of `y` composed with the projection to `W` at the places `𝔠.ramifiedPlaces`) has zero source
term at `0` along the splitting `A` of the plane of `W'`. -/
theorem homSlice_zero_planeDatum (σ' : b ⊕ r' ≃ n') (v : PairFock E s' t')
    (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) : A.homSlice V' 0 (planeDatum 𝔠 A σ' v y) = 0 := by
  set N : IntegralFrame (LocProd 𝔠.ramifiedPlaces) n' n Unit := adaptedFrame 𝔠.readsAt A
  -- The function is 0 at every `w` with `w * N.K = 0`: on its support the rows of `y * N.dualI` and
  -- `w` form a left invertible matrix, which cannot kill `N.K`.
  have h_zero (w : Matrix r' n' (LocProd 𝔠.ramifiedPlaces)) (hw : w * N.K = 0) :
      stdRowDatum σ' 𝔠.semilocalChar (y * N.dualI) w = 0 := by
    by_contra h_ne
    obtain ⟨-, L, -, hL⟩ : IsPrimitiveMatrix O (((y * N.dualI).fromRows w).submatrix σ'.symm id) :=
      isPrimitiveMatrix_of_stdColDatum_ne_zero .one _ h_ne
    have hK : N.K = 0 := by
      rw [← Matrix.one_mul N.K, ← hL, Matrix.mul_assoc]
      simp [submatrix_id_mul, Matrix.mul_assoc, hw, N.blockRelations.dualI_mul_K]
    simpa [hK] using N.blockRelations.dualK_mul_K
  -- So the function agrees there with the one attached to the zero function on `Hom(W, V')`.
  have h_std (w : Matrix r' n' (LocProd 𝔠.ramifiedPlaces)) (hw : w * N.K = 0) :
      stdRowDatum σ' 𝔠.semilocalChar (y * N.dualI) w = N.stdDatum 0 w := by
    simp [h_zero w hw, IntegralFrame.stdDatum]
  simpa [localDatum, ← Pi.zero_def] using 𝔠.readsAt.homSlice_localDatum A V' (G := 0)
    (stdRowDatum_mem σ' 𝔠.semilocalChar) 0 v fun w hw ↦ h_std w (by simpa using hw)

/-- A shortcut for instance search, for the Haar measures on `maxCompact E t` below. -/
local instance : LocallyCompactSpace (maxCompact E t) := inferInstance

/-- Let `A` and `X` be base-adapted splittings of a plane off `W'` and `V'`, let `v` be a Schwartz
vector (all Fock moments finite), let `y` be a matrix over the completions at the places
`𝔠.ramifiedPlaces`, and let `g ∈ U(W)` and `σ : b ⊕ r ≃ n`. Then for every character `ψ`, every side
`β` and every `x > 0`, the map that sends `(h, k, a)` to the theta kernel `pairTheta W V ψ ψ` at
`(g, h)` of the datum with real part `coneIntegrand A X μ β x v (k, a)` (the real line term of side
`β` at `a` of `k v`, times `|a| ^ x` and `∏_w (a_w / |a_w|) ^ (2 μ w)`), part
`stdRowDatum σ 𝔠.semilocalChar y` at `𝔠.ramifiedPlaces` and the vacuum elsewhere is integrable. The
measure is the quotient measure on `[U(V)]` times Haar measure on the cone (the maximal compact
subgroup of `U(V')` times the real ideles). -/
theorem integrable_theta_cone [IsBaseAdapted X]
    (σ : b ⊕ r ≃ n) (ψ : AutChar E) (β : Bool) {x : ℝ} (hx : 0 < x)
    {v : PairFock E s' t'} (hv : IsSchwartzVector v) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
      (g : G E s) :
    Integrable (fun p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ ↦ pairTheta W V ψ ψ
        (localDatum W V (coneIntegrand A X μ β x v p.2) (stdRowDatum σ 𝔠.semilocalChar y) 𝔠.readsAt)
          (g, p.1))
      (V.quotMeasure.prod (haar.prod haar)) := by
  -- The kernel is bounded on `[U(V)]` by a moment of the real datum.
  let kernel (h : G E t) (w : PairFock E s t) : ℂ :=
    pairTheta W V ψ ψ (localDatum W V w (stdRowDatum σ 𝔠.semilocalChar y) 𝔠.readsAt) (g, h)
  obtain ⟨Q, D, hD, h_decay⟩ : ∃ (Q : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ (h : G E t) (w : PairFock E s t),
      Fock.fockMoment Q w ≠ ⊤ → ‖kernel h w‖ ≤ D * (Fock.fockMoment Q w).toReal := by
    have h_std : stdRowDatum σ 𝔠.semilocalChar y ∈
        schwartzBruhat {x : Matrix r n (LocProd 𝔠.ramifiedPlaces) | HasLeftInv x.transpose} :=
      stdRowDatum_mem σ 𝔠.semilocalChar (s := y)
    have ⟨_, _, h_support⟩ := h_std
    obtain ⟨B, Q, C, h_decay⟩ := pairTheta_decay_of_onto W V ψ ψ _ 𝔠.readsAt.disjoint_star
      (𝔠.readsAt.isSchwartzBruhat h_std) (fun _ h ↦ h_support h) 0
    refine ⟨Q, |C * W.height g ^ B|, abs_nonneg _, fun h w hw ↦ ?_⟩
    calc _ ≤ C * (Fock.fockMoment Q w).toReal * W.height g ^ B := by simpa using h_decay w g h hw
      _ ≤ _ := by grw [mul_right_comm, le_abs_self (C * _)]
  obtain ⟨φ, hφ_int, hφ⟩ : ∃ φ : maxCompact E t' × (InfinitePlace E → ℂ)ˣ → ℝ,
      Integrable φ (haar.prod haar) ∧
      ∀ q, Fock.fockMoment Q (coneIntegrand A X μ β x v q) ≤ ‖φ q‖ₑ :=
    exists_integrable_fockMoment_coneIntegrand_le A X μ β hx hv Q
  have h_bound (h : G E t) (q : maxCompact E t' × (InfinitePlace E → ℂ)ˣ) :
      ‖kernel h (coneIntegrand A X μ β x v q)‖ ≤ D * ‖φ q‖ :=
    calc _ ≤ D * (Fock.fockMoment Q (coneIntegrand A X μ β x v q)).toReal :=
        h_decay _ _ ((hφ q).trans_lt enorm_lt_top).ne
      _ ≤ _ := by grw [ENNReal.toReal_mono enorm_ne_top (hφ q), toReal_enorm]
  have h_cont : Continuous (Function.uncurry kernel) := by
    simp only [kernel, pairTheta]
    fun_prop
  -- The bound is integrable; the integrand is measurable as the kernel is continuous.
  refine ((hφ_int.comp_snd _).norm.const_mul D).mono' ?_ (.of_forall fun p ↦ h_bound p.1 p.2)
  exact h_cont.comp_aestronglyMeasurable₂ aestronglyMeasurable_id.comp_fst
    (integrable_coneIntegrand A X μ β hx hv).1.aestronglyMeasurable.comp_snd

/-! ### Tate's integral on the line -/

variable (ν) in
/-- The function on the line in Tate's integral: for an adele `α` and a point `k` of the maximal
compact subgroup of `U(V')`, the theta kernel of `(W, V)` at `(g, h)` on `lineTerm A X β α (k f)`,
the datum of `(W, V)` read off `k f` at the point `α` of the line, all characters being `ν⁻¹`
twisted as in `rankTwist`. For `β = false` it is the function on the other side of Poisson's
formula. -/
def lineValue (f : 𝒮 (W'.hom V')) (g : G E s) (β : Bool) (α : 𝔸 E) (h : G E t)
    (k : maxCompact E t') : ℂ :=
  pairTheta W V (rankTwist ν⁻¹ n) (rankTwist ν⁻¹ n)
    (lineTerm A X β α (pairWeil W' V' (rankTwist ν⁻¹ n') (rankTwist ν⁻¹ n') (1, k) f)) (g, h)

omit [IsBaseAdapted A] in
/-- Let `rk W = card n` be even, and `u = 1` or `rk V = card n`. The Levi points `(u, g)` of `U(W')`
and `(a, h)` of `U(V')` move the line by `a u`. Move `f` by these points and `k`, take its line term
at `ξ` (`lineTerm A X β ξ`, a datum of `(W, V)`) and multiply the theta value of this term by the
module `|a| ^ (rk V + 1)` of the parabolic subgroup. The result is `ν̃(a u) |a u| ^ (e + 1)` times
`lineValue` at `ξ * poissonVariable β (a u)`, where `lineValue` is the theta kernel at `(g, h)` of
the line term of `k f`. Here `e = rk V - card n / 2` and `ν̃` is the base change of `ν`. The Poisson
variable is `a u`, or its conjugate inverse on the other side of Poisson's formula (`β = false`),
where the exponent is `e`. -/
theorem theta_lineTerm_levi (hn : 2 ∣ card n) {u : (𝔸 E)ˣ} (hu : u = 1 ∨ card r = card n)
    (f : 𝒮 (W'.hom V')) (g : G E s) (β : Bool) (ξ : 𝔸 E) (a : (𝔸 E)ˣ) (h : G E t)
    (k : maxCompact E t') :
    (ideleAbs a ^ (card r + 1) : ℝ) * θ (W.hom V) (lineTerm A X β ξ
        (pairWeil W' V' (rankTwist ν⁻¹ n') (rankTwist ν⁻¹ n')
          (A.levi (Matrix.GeneralLinearGroup.scalar Unit u, g), lineLevi X (a, h) * k) f)) =
      ν.baseChange.val (a * u) * lineValue ν A X f g β (ξ * poissonVariable E β (a * u)) h k *
        (ideleAbs (a * u) ^ ((card r - card n / 2 : ℤ) + cond β 1 0 : ℝ) : ℝ) := by
  obtain ⟨d, hd⟩ := hn
  have h_point : (if β then ↑(a * u) else star ↑(a * u)⁻¹ : 𝔸 E) = poissonVariable E β (a * u) := by
    cases β <;> simp [poissonVariable_true, poissonVariable_false]
  -- The Levi points move the line term to `a u` and multiply its theta value by a factor `c`.
  let c : ℂ := √(ideleAbs u) ^ (2 * card r + 2) /
    ((ν⁻¹).baseChange.val (a * u) * √(ideleAbs (a * u)) ^ (card n + if β then 0 else 2))
  have h_move : θ (W.hom V) (lineTerm A X β ξ (pairWeil W' V' (rankTwist ν⁻¹ n') (rankTwist ν⁻¹ n')
        (A.levi (.scalar Unit u, g), lineLevi X (a, h) * k) f)) =
      c * lineValue ν A X f g β (ξ * poissonVariable E β (a * u)) h k := by
    have h_split : ((A.levi (.scalar Unit u, g), lineLevi X (a, h) * k) : G E s' × G E t') =
        (A.levi (.scalar Unit u, g), lineLevi X (a, h)) * (1, k.val) := by simp
    rw [h_split, ← rep_apply_apply, lineValue, rankTwist_eq_mul_of_splitting A, card_unit, pow_one,
      lineTerm_pairWeil_levi A X hu, spaceChar_rankTwist ⟨d, hd⟩, map_smul, smul_eq_mul, h_point,
      pairTheta]
  -- It remains to compare the factors.
  set e : ℝ := (card r - card n / 2 : ℤ) + cond β 1 0
  have h_module : ideleAbs a ^ (card r + 1) * √(ideleAbs u) ^ (2 * card r + 2) =
      ideleAbs (a * u) ^ e * √(ideleAbs (a * u)) ^ (card n + if β then 0 else 2) := by
    have h_exp : e + 1 / 2 * (card n + if β then 0 else 2 : ℕ) = (card r + 1 : ℕ) := by
      cases β <;> simp [e, hd] <;> ring
    calc _ = ideleAbs (a * u) ^ (card r + 1) := by
          rw [← mul_add_one 2 (card r), pow_mul, sq_sqrt ideleAbs_pos.le, map_mul, mul_pow]
      _ = _ := by
        rw [← rpow_natCast, ← h_exp, rpow_add ideleAbs_pos, sqrt_eq_rpow,
          rpow_mul_natCast ideleAbs_pos.le]
  have h_factor : (ideleAbs a ^ (card r + 1) : ℝ) * c =
      ν.baseChange.val (a * u) * (ideleAbs (a * u) ^ e : ℝ) := by
    have h_ne : (√(ideleAbs (a * u)) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sqrt_pos.2 ideleAbs_pos).ne'
    rw [← mul_div_assoc, ← ofReal_pow, ← ofReal_mul, h_module]
    simp [circleChar_inv_apply, field]
  rw [h_move, ← mul_assoc, h_factor, mul_right_comm]

omit [IsBaseAdapted A] in
/-- Poisson's formula on the line. Let `E` be a CM field with Weil data, let `A` and `X` split a
hyperbolic plane off `W'` and `V'`, and let `rk W = card n` be even. Let
`lineValue ν A X f g β α h k` be the theta kernel of `(W, V)` at `(g, h)` on the line term at `α` of
`k f`, with characters `ν⁻¹` twisted as in `rankTwist`, in the model `β`. If `lineValue` vanishes at
`0` for both `β`, then for every idele `a` the sum over `ξ ∈ Eˣ` of the `β = true` value at `ξ a`,
times `|a|`, equals the sum over `ξ ∈ Eˣ` of the `β = false` value at `ξ ā⁻¹`. -/
theorem tsum_lineValue_poisson (hn : 2 ∣ card n) {f : 𝒮 (W'.hom V')} {g : G E s} {h : G E t}
    {k : maxCompact E t'} (h_zero : ∀ β : Bool, lineValue ν A X f g β 0 h k = 0) (a : (𝔸 E)ˣ) :
    (∑' ξ : Eˣ, lineValue ν A X f g true (toAdele ξ.val * a) h k) * ideleAbs a =
      ∑' ξ : Eˣ, lineValue ν A X f g false (toAdele ξ.val * poissonVariable E false a) h k := by
  let e : ℤ := card r - card n / 2
  -- The sums over `Eˣ` are sums over `E`.
  have h_units (β : Bool) :
      ∑' ξ : Eˣ, lineValue ν A X f g β (toAdele ξ.val * poissonVariable E β a) h k =
        ∑' ξ : E, lineValue ν A X f g β (toAdele ξ * poissonVariable E β a) h k :=
    Units.val_injective.tsum_eq
      (f := fun ξ : E ↦ lineValue ν A X f g β (toAdele ξ * poissonVariable E β a) h k)
      fun ξ hξ ↦ Ne.isUnit fun hξ_zero ↦ hξ (by simp [hξ_zero, h_zero])
  -- Apply `tsum_lineTerm` to the translate of `f` by the Levi point of `a`.
  have h_poisson :
      ν.baseChange.val a * (∑' ξ : E, lineValue ν A X f g true
          (toAdele ξ * poissonVariable E true a) h k) * (ideleAbs a ^ (e + 1 : ℝ) : ℝ) =
        ν.baseChange.val a * (∑' ξ : E, lineValue ν A X f g false
          (toAdele ξ * poissonVariable E false a) h k) * (ideleAbs a ^ (e + 0 : ℝ) : ℝ) := by
    let F : 𝒮 (W'.hom V') := pairWeil W' V' (rankTwist ν⁻¹ n') (rankTwist ν⁻¹ n')
      (A.levi (Matrix.GeneralLinearGroup.scalar Unit 1, g), lineLevi X (a, h) * k) f
    have h_levi (β : Bool) :
        (ideleAbs a ^ (card r + 1) : ℝ) * ∑' ξ : E, θ (W.hom V) (lineTerm A X β (toAdele ξ) F) =
          ν.baseChange.val a * (∑' ξ : E, lineValue ν A X f g β
            (toAdele ξ * poissonVariable E β a) h k) * (ideleAbs a ^ (e + cond β 1 0 : ℝ) : ℝ) := by
      simp only [← tsum_mul_left, ← tsum_mul_right]
      refine tsum_congr fun ξ ↦ ?_
      simpa only [mul_one] using theta_lineTerm_levi A X hn (.inl rfl) f g β (toAdele ξ) a h k
    -- `tsum_lineTerm` is Poisson's formula for the line terms of `F`.
    calc _ = (ideleAbs a ^ (card r + 1) : ℝ) *
          ∑' ξ : E, θ (W.hom V) (lineTerm A X true (toAdele ξ) F) := (h_levi true).symm
      _ = _ := by rw [tsum_lineTerm A X false]; exact h_levi false
  have h_ne : (ν.baseChange.val a : ℂ) * (ideleAbs a ^ (e : ℝ) : ℝ) ≠ 0 :=
    mul_ne_zero (Circle.coe_ne_zero _) (ofReal_ne_zero.2 (rpow_pos_of_pos ideleAbs_pos _).ne')
  rw [← h_units, ← h_units, rpow_add_one ideleAbs_pos.ne', add_zero, ofReal_mul,
    poissonVariable_true] at h_poisson
  -- Cancel the common factor `ν̃(a) |a| ^ e`.
  exact mul_left_cancel₀ h_ne (by linear_combination h_poisson)

variable (ν) in
/-- The integrand of Tate's integral `𝒵(x)` at `p = ((a, h), k)`, for an idele `a`, a point `h` of
`U(V)` and a point `k` of the maximal compact subgroup of `U(V')`: it is `ν̃(a u) |a u| ^ x` times
the sum of `lineValue` at `(h, k)` over `Eˣ a u`. -/
def zetaIntegrand (f : 𝒮 (W'.hom V')) (g : G E s) (u : (𝔸 E)ˣ) (x : ℝ)
    (p : ((𝔸 E)ˣ × G E t) × maxCompact E t') : ℂ :=
  ν.baseChange.val (p.1.1 * u) *
    (∑' ξ : Eˣ, lineValue ν A X f g true (toAdele ξ.val * (p.1.1 * u : (𝔸 E)ˣ)) p.1.2 p.2) *
    (ideleAbs (p.1.1 * u) ^ x : ℝ)

omit [IsBaseAdapted A] in
/-- Let `rk W` be even and suppose that `lineValue` vanishes at `0` on both sides. Then Tate's
integrand at `x` (for `β = true`) or `1 - x` (for `β = false`) is the sum over `ξ : Eˣ` of
`ν̃(z) |z| ^ x` times `lineValue` on the side `β` at `z`, where `z` is `ξ` times the value at
`a u` of `poissonVariable E β`. -/
theorem zetaIntegrand_eq_tsum (hn : 2 ∣ card n) {f : 𝒮 (W'.hom V')} {g : G E s} {h : G E t}
    {k : maxCompact E t'} (h_zero : ∀ β : Bool, lineValue ν A X f g β 0 h k = 0) (u a : (𝔸 E)ˣ)
    (β : Bool) (x : ℝ) :
    zetaIntegrand ν A X f g u (cond β x (1 - x)) ((a, h), k) = ∑' ξ : Eˣ,
      ν.baseChange.val (principalAdeleUnit ξ * poissonVariable E β (a * u)) *
        lineValue ν A X f g β (principalAdeleUnit ξ * poissonVariable E β (a * u) : (𝔸 E)ˣ) h k *
        (ideleAbs (principalAdeleUnit ξ * poissonVariable E β (a * u)) ^ x : ℝ) := by
  -- The character and the module are trivial on principal ideles. For `β = false` the sum is then
  -- turned to the other side by Poisson's formula.
  have h_char (ξ : Eˣ) : ν.baseChange.val (principalAdeleUnit ξ) = 1 := ν.baseChange.prop _ ⟨ξ, rfl⟩
  have h_abs (ξ : Eˣ) : ideleAbs (principalAdeleUnit ξ) = 1 := ideleAbs_toAdele ξ
  simp only [zetaIntegrand, map_mul ν.baseChange.val (principalAdeleUnit _),
    map_mul ideleAbs (principalAdeleUnit _), h_char, h_abs, one_mul, tsum_mul_left, tsum_mul_right,
    baseChange_poissonVariable]
  cases β
  · have h_poisson :
        (∑' ξ : Eˣ, lineValue ν A X f g true (toAdele ξ.val * (a * u : (𝔸 E)ˣ)) h k) *
            ideleAbs (a * u) =
          ∑' ξ : Eˣ, lineValue ν A X f g false
            (principalAdeleUnit ξ * poissonVariable E false (a * u) : (𝔸 E)ˣ) h k :=
      tsum_lineValue_poisson A X hn h_zero (a * u)
    rw [← h_poisson, ideleAbs_poissonVariable_false, Bool.cond_false, rpow_sub ideleAbs_pos,
      rpow_one, inv_rpow ideleAbs_pos.le]
    push_cast
    ring
  · simp [poissonVariable_true]

variable [IsBaseAdapted X]

variable (W V 𝔠) in
/-- The theta kernel of `(W, V)` at `(g, h)` on the standard datum of `y`, as a linear form in the
real vector. -/
def stdKernelForm (σ : b ⊕ r ≃ n) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s)
    (h : G E t) :
    PairFock E s t →L[ℂ] ℂ :=
  θ (W.hom V) ∘L pairWeil W V (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n) (g, h) ∘L
    (W.hom V).integrated.flip (namedVector W V (stdRowDatum σ 𝔠.semilocalChar y) 𝔠.readsAt)

lemma stdKernelForm_apply (σ : b ⊕ r ≃ n) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s)
    (h : G E t) (v : PairFock E s t) :
    stdKernelForm 𝔠 W V σ y g h v = pairTheta W V (rankTwist 𝔠.character⁻¹ n)
      (rankTwist 𝔠.character⁻¹ n)
      (localDatum W V v (stdRowDatum σ 𝔠.semilocalChar y) 𝔠.readsAt) (g, h) :=
  rfl

/-- The integral over `[U(V)]` of the kernel `stdKernelForm` on a real vector `v` is the theta
integral of `(W, V)` on `v` and the standard datum of `y`. -/
lemma integral_stdKernelForm (σ : b ⊕ r ≃ n) (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)) (g : G E s)
    (v : PairFock E s t) :
    ∫ h : G E t, stdKernelForm 𝔠 W V σ y g h v ∂V.quotMeasure =
      thetaLarge W V 𝔠 v (stdRowDatum σ 𝔠.semilocalChar y) g :=
  rfl

/-- The datum factors. For integral `y`, the function of Tate's integral of `planeDatum 𝔠 A σ' v y`
at `α α₀`, where `α₀ = scaleIdele E`, is `l β * γ` times the finite factor `lineFinFactor` shifted
by the uniformiser `ϖ` times the kernel of `(W, V)` on the real line term at `α∞` of `k v`. Here `l`
does not depend on the character, and `|γ| ^ 2 = (∏ q_w)⁻¹`. -/
theorem exists_lineValue_eq [Fintype b] [DecidableEq b]
    (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n) (μ : InfinitePlace E → ℤ) :
    ∃ l : Bool → ℂˣ, ∀ 𝔠 : SplitTameChar E μ, ∃ γ : ℂ,
      ‖γ‖ ^ 2 = (∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ))⁻¹ ∧
      ∀ (v : PairFock E s' t') (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)), IsIntMatrix O y →
        ∀ (g : G E s) (β : Bool) (α : 𝔸 E) (h : G E t) (k : maxCompact E t'),
          lineValue 𝔠.character A X (planeDatum 𝔠 A σ' v y) g β (α * scaleIdele E) h k =
            l β * γ * lineFinFactor 𝔠 ϖ.val α.2 *
              stdKernelForm 𝔠 W V σ y g h (lineTermReal A X β α.1
                (realPairWeil (targetWeight n' μ) 0 (1, k.val.1) v)) := by
  classical
  obtain ⟨l, h_terms⟩ := exists_lineTerm_localDatum A σ' σ X
  refine ⟨l, fun 𝔠 ↦ ?_⟩
  obtain ⟨γ, hγ, h_term⟩ := h_terms 𝔠.readsAt 𝔠.tameLocalChar
  refine ⟨γ, ?_, fun v y hy g β α h k ↦ ?_⟩
  · simp [hγ, TameLocalChar.ResidueRing, Nat.card_pi, card_ResField]
  -- The finite part of `k` fixes the datum, and its real part moves `v`; then the line term of the
  -- moved datum is read off from `exists_lineTerm_localDatum`.
  have h_int : IsIntMatrix O (y * (adaptedFrame 𝔠.readsAt A).dualI) :=
    hy.mul (adaptedFrame 𝔠.readsAt A).blockRelations.isIntMatrix_dualI
  have h_move : pairWeil W' V' (rankTwist 𝔠.character⁻¹ n') (rankTwist 𝔠.character⁻¹ n') (1, k.val)
      (planeDatum 𝔠 A σ' v y) =
      planeDatum 𝔠 A σ' (realPairWeil (targetWeight n' μ) 0 (1, k.val.1) v) y := by
    rw [show ((1, k.val) : G E s' × G E t') = (1, k.val.1, 1) * (1, 1, k.val.2) by simp,
      ← rep_apply_apply, pairWeil_stdRowDatum_eq_self σ' h_int k.prop.2 rfl]
    exact pairWeil_integrated_right _ _ k.val.1 v
  have h_line (v' : PairFock E s' t') :
      lineTerm A X β (α * scaleIdele E) (planeDatum 𝔠 A σ' v' y) =
        (l β * γ * lineFinFactor 𝔠 ϖ.val α.2) •
          localDatum W V (lineTermReal A X β α.1 v') (stdRowDatum σ 𝔠.semilocalChar y)
            𝔠.readsAt := by
    -- At `α α₀` the adele in the formula for the line term is `α α₀ α₀⁻¹ = α`.
    simpa only [Units.mul_inv_cancel_right, lineFinFactor, ite_isIntegralUnit_eq_ite_invOnUnits_div]
      using h_term y β v' (α * scaleIdele E)
  rw [lineValue, h_move, h_line, stdKernelForm_apply]
  simp only [pairTheta, map_smul, smul_eq_mul]

variable (𝔠) in
/-- The theta kernel of `(W, V)` at `(g, h)` on the cone integrand with exponent `x` at `(k, a)`,
for `p = (h, k, a)`. -/
def coneKernel (σ : b ⊕ r ≃ n) (v : PairFock E s' t') (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
    (g : G E s) (β : Bool) (x : ℝ) (p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ) : ℂ :=
  stdKernelForm 𝔠 W V σ y g p.1 (coneIntegrand A X μ β x v p.2)

/-- The measure of the unfolded integral: idele classes, `[U(V)]` and the maximal compact subgroup
of `U(V')`. -/
abbrev zetaMeasure (V : Space E r t) (t' : r' → ℤˣ) :
    Measure (((𝔸 E)ˣ × G E t) × maxCompact E t') :=
  (((principalAdeleUnits E).quotMeasure haar).prod V.quotMeasure).prod haar

variable (𝔠) in
/-- For every side `β` of Poisson's formula on the line, the function of Tate's integral for `f` at
`α α₀`, where `α₀ = scaleIdele E`, is a constant `κ β` times the finite factor of `𝔠` shifted by
the uniformiser `ϖ` times the theta kernel of `(W, V)` on the standard datum of `y` and the real
line term `lineTermReal` at `α∞` of `k v` (the Weil action of the real component of `k` on `v`). -/
def LineValueFactors (σ : b ⊕ r ≃ n) (v : PairFock E s' t')
    (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
    (g : G E s) (f : 𝒮 (W'.hom V')) (κ : Bool → ℂ) : Prop :=
  ∀ (β : Bool) (α : 𝔸 E) (h : G E t) (k : maxCompact E t'),
    lineValue 𝔠.character A X f g β (α * scaleIdele E) h k =
      κ β * lineFinFactor 𝔠 ϖ.val α.2 * stdKernelForm 𝔠 W V σ y g h (lineTermReal A X β α.1
        (realPairWeil (targetWeight n' μ) 0 (1, k.val.1) v))

/-- The idele `c⁻¹ α₀`, `α₀ = scaleIdele E`, by which Tate's integral is translated; in use `c` is a
finite idele with `lineFinFactor 𝔠 ϖ a = lineFinFactor 𝔠 1 (a * c)`
(`exists_lineFinFactor_uniformizer_eq`). -/
abbrev shiftIdele (c : (𝔸f E)ˣ) : (𝔸 E)ˣ := finIdeleIncl c⁻¹ * scaleIdele E

/-! ### The cone kernel and the unfolded integral -/

section
variable {σ : b ⊕ r ≃ n} {v : PairFock E s' t'} (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
  (g : G E s) (β : Bool)

/-- The cone kernel at a triple `p = (h, k, a)` (so `h = p.1`, `k = p.2.1`, `a = p.2.2`) is
`ν̃(a) |a| ^ x` times the kernel on the real line term at `a` of `k v`, where `ν̃` is the base
change of `ν = 𝔠.character`. Only the real component `k.val.1` of `k` acts on `v`. -/
theorem coneKernel_eq (x : ℝ) (p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ) :
    coneKernel 𝔠 A X σ v y g β x p =
      stdKernelForm 𝔠 W V σ y g p.1 (lineTermReal A X β p.2.2
          (realPairWeil (targetWeight n' μ) 0 (1, p.2.1.val.1) v)) *
        𝔠.character.baseChange.val (realIdele p.2.2) * (ideleAbs (realIdele p.2.2) ^ x : ℝ) := by
  have h_char : (𝔠.character.baseChange.val (realIdele p.2.2) : ℂ) =
      ∏ w : InfinitePlace E, (p.2.2.val w / ‖p.2.2.val w‖) ^ (2 * μ w) :=
    𝔠.hasWeight.baseChange_apply_inf p.2.2
  rw [coneKernel, coneIntegrand, map_smul, h_char, smul_eq_mul]
  ring

/-- For a Schwartz vector `v` and an exponent `x > 0` the cone kernel is integrable over `[U(V)]`
and the cone. -/
theorem integrable_coneKernel (hv : IsSchwartzVector v) {x : ℝ} (hx : 0 < x) :
    Integrable (coneKernel 𝔠 A X σ v y g β x) (V.quotMeasure.prod (haar.prod haar)) := by
  unfold coneKernel
  simp only [stdKernelForm_apply]
  exact integrable_theta_cone A X σ (rankTwist 𝔠.character⁻¹ n) β hx hv y g

/-- For a Schwartz vector and `x > 0` the integral of the cone kernel is the theta integral of
`(W, V)` at the cone integral, the integral of the cone integrand. -/
theorem integral_coneKernel (hv : IsSchwartzVector v) {x : ℝ} (hx : 0 < x) :
    ∫ p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
      coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar) =
      thetaLarge W V 𝔠 (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        coneIntegrand A X μ β x v p ∂haar.prod haar)
        (stdRowDatum σ 𝔠.semilocalChar y) g := by
  rw [integral_prod _ (integrable_coneKernel A X y g β hv hx), ← integral_stdKernelForm]
  exact integral_congr_ae (.of_forall fun h ↦ (stdKernelForm 𝔠 W V σ y g h).integral_comp_comm
    (integrable_coneIntegrand A X μ β hx hv).1)

/-- For a Schwartz vector the integral of the cone kernel is continuous in the exponent `x` on every
interval `[1, x₁]`. -/
theorem continuousOn_integral_coneKernel (hv : IsSchwartzVector v) {x₁ : ℝ} (hx₁ : 1 ≤ x₁) :
    ContinuousOn
      (fun x : ℝ ↦ ∫ p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar))
      (Icc 1 x₁) := by
  -- In `x` the integral is a Mellin transform that converges at both ends of the interval.
  have h_int {x : ℝ} (hx : 0 < x) :
      Integrable (coneKernel 𝔠 A X σ v y g β x) (V.quotMeasure.prod (haar.prod haar)) :=
    integrable_coneKernel A X y g β hv hx
  simp only [funext (coneKernel_eq A X y g β _)] at h_int ⊢
  obtain ⟨-, h_cont, -⟩ := analyticOnNhd_integral_mul_rpow (fun _ ↦ ideleAbs_pos)
    (continuous_ideleAbs_realIdele.measurable.comp measurable_snd.snd)
    (h_int one_pos).hasFiniteIntegral (h_int (one_pos.trans_le hx₁))
  exact h_cont

end
section
variable {σ : b ⊕ r ≃ n} {v : PairFock E s' t'} {y : Matrix b n (LocProd 𝔠.ramifiedPlaces)}
  {g : G E s} {f : 𝒮 (W'.hom V')} {κ : Bool → ℂ} {c : (𝔸f E)ˣ}

/-- If the datum `f` factors along the line (`LineValueFactors`) for the split tame character `𝔠`,
neither side of Poisson's formula on the line has a term at `0`. -/
theorem lineValue_zero_of_factor (h_factor : LineValueFactors 𝔠 A X σ v y g f κ) (β : Bool)
    (h : G E t) (k : maxCompact E t') : lineValue 𝔠.character A X f g β 0 h k = 0 := by
  simpa [lineFinFactor_zero] using h_factor β 0 h k

/-- Let the datum `f` factor along the line (`LineValueFactors`) for the split tame character `𝔠`,
and let the translation by `c` remove the uniformiser from the finite factor. Then one term of
Tate's integrand at the idele `α K`, with `K = c⁻¹ α₀` and `α₀ = scaleIdele E`, is the cone kernel
at the real part of `α` times a function of its finite part. -/
theorem baseChange_mul_lineValue_eq_coneKernel_mul (h_factor : LineValueFactors 𝔠 A X σ v y g f κ)
    (hc : ∀ a : 𝔸f E, lineFinFactor 𝔠 ϖ.val a = lineFinFactor 𝔠 1 (a * c))
    (β : Bool) (x : ℝ) (α : (𝔸 E)ˣ) (h : G E t) (k : maxCompact E t') :
    let K : (𝔸 E)ˣ := shiftIdele c
    𝔠.character.baseChange.val (α * K) * lineValue 𝔠.character A X f g β (α * K : (𝔸 E)ˣ) h k *
        (ideleAbs (α * K) ^ x : ℝ) =
      coneKernel 𝔠 A X σ v y g β x (h, k, (ideleParts E α).1) *
        (κ β * 𝔠.character.baseChange.val K * (ideleAbs K ^ x : ℝ) *
          finTateIntegrand 𝔠 x (ideleParts E α).2) := by
  intro K
  obtain ⟨⟨α₁, α₂⟩, rfl⟩ := (ideleParts E).symm.surjective α
  have h_parts : (ideleParts E).symm (α₁, α₂) = realIdele α₁ * finIdeleIncl α₂ := by
    simpa using (realIdele_mul_finIdeleIncl_ideleParts ((ideleParts E).symm (α₁, α₂))).symm
  have h_value :
      lineValue 𝔠.character A X f g β (realIdele α₁ * finIdeleIncl α₂ * K : (𝔸 E)ˣ) h k =
        κ β * lineFinFactor 𝔠 1 α₂ * stdKernelForm 𝔠 W V σ y g h (lineTermReal A X β α₁
          (realPairWeil (targetWeight n' μ) 0 (1, k.val.1) v)) := by
    simpa [K, hc, ← mul_assoc] using h_factor β (α₁, α₂ * c⁻¹) h k
  have h_char : (𝔠.character.baseChange.val (realIdele α₁ * finIdeleIncl α₂ * K) : ℂ) =
      𝔠.character.baseChange.val (realIdele α₁) * 𝔠.character.baseChange.finPart α₂ *
        𝔠.character.baseChange.val K := by
    simp [HeckeChar.finPart]
  have h_abs : ideleAbs (realIdele α₁ * finIdeleIncl α₂ * K) ^ x =
      ideleAbs (realIdele α₁) ^ x * finIdeleAbs α₂ ^ x * ideleAbs K ^ x := by
    rw [map_mul, mul_rpow ideleAbs_pos.le ideleAbs_pos.le, map_mul,
      mul_rpow ideleAbs_pos.le ideleAbs_pos.le]
    rfl
  rw [ContinuousMulEquiv.apply_symm_apply, h_parts, h_value, h_char, h_abs, coneKernel_eq,
    finTateIntegrand]
  push_cast
  ring

/-- Let `𝔠 : SplitTameChar E μ` be a split tame character and `v` a real datum. Let the datum `f`
factor along the line with constants `κ` (`LineValueFactors`), let the translation by `c` remove the
uniformiser from the finite factor, let `rk W` be even, let all Fock moments of `v` be finite and
let `ρ` be a Haar measure on the finite ideles such that Haar measure on the ideles, read in
`poissonVariable E β` (`a` or `ā⁻¹`) and split by `ideleParts`, is `haar.prod ρ`. Then for `x > 1`
Tate's integral at `x` (for `β = true`) or at `1 - x` (for `β = false`) converges, and it is the
integral of the cone kernel times `L^S(x, ν)` and explicit factors, for `ν = 𝔠.character` and
`S = 𝔠.ramifiedPlaces`. -/
theorem integral_zetaIntegrand_of_one_lt [Fintype b] [DecidableEq b]
    (h_factor : LineValueFactors 𝔠 A X σ v y g f κ)
    (hc : ∀ a : 𝔸f E, lineFinFactor 𝔠 ϖ.val a = lineFinFactor 𝔠 1 (a * c))
    (hn : 2 ∣ card n) (hv : IsSchwartzVector v) (u : (𝔸 E)ˣ)
    {β : Bool} {ρ : Measure (𝔸f E)ˣ} [IsHaarMeasure ρ]
    (hρ : MeasurePreserving ((poissonVariable E β).trans (ideleParts E)) haar (haar.prod ρ))
    {x : ℝ} (hx : 1 < x) :
    let K : (𝔸 E)ˣ := shiftIdele c
    Integrable (zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x))) (zetaMeasure V t') ∧
      ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t',
        zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x)) p ∂zetaMeasure V t' =
        (∫ p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
          coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar)) *
          (κ β * 𝔠.character.baseChange.val K * (ideleAbs K ^ x : ℝ) *
            (𝔠.character.L 𝔠.ramifiedPlaces x * ρ.real (idelesUnitOff (K := E) ∅))) := by
  intro K
  obtain ⟨h_tate_int, h_tate⟩ : Integrable (finTateIntegrand 𝔠 x) ρ ∧
      ∫ a, finTateIntegrand 𝔠 x a ∂ρ = 𝔠.character.L 𝔠.ramifiedPlaces x * ρ.real
        (idelesUnitOff (K := E) ∅) :=
    integral_finTateIntegrand 𝔠 ρ hx
  rw [← h_tate, ← integral_const_mul]
  -- It remains to see that each term of the sum over `Eˣ` is a function of the archimedean part
  -- times a function of the finite part.
  refine integral_ideleClass_tsum hρ
    (integrable_coneKernel A X y g β hv (one_pos.trans hx)) (h_tate_int.const_mul _)
    (poissonVariable E β u * K⁻¹) fun a h k ↦ ?_
  rw [zetaIntegrand_eq_tsum A X hn fun β ↦ lineValue_zero_of_factor A X h_factor β h k]
  refine tsum_congr fun ξ ↦ ?_
  have h_idele : principalAdeleUnit ξ * poissonVariable E β (a * u) =
      principalAdeleUnit ξ * poissonVariable E β a * (poissonVariable E β u * K⁻¹) * K := by
    simp [mul_assoc]
  simpa only [h_idele] using baseChange_mul_lineValue_eq_coneKernel_mul A X h_factor hc β x _ h k

/-- The formula of `integral_zetaIntegrand_of_one_lt` for Tate's integral of the split tame
character `𝔠 : SplitTameChar E μ` in terms of the cone kernel holds for all `x ≥ 1`, under the same
hypotheses, if Tate's integral is continuous in its exponent: both sides are then continuous up to
`1`. -/
theorem integral_zetaIntegrand_of_one_le [Fintype b] [DecidableEq b]
    (h_factor : LineValueFactors 𝔠 A X σ v y g f κ)
    (hc : ∀ a : 𝔸f E, lineFinFactor 𝔠 ϖ.val a = lineFinFactor 𝔠 1 (a * c))
    (hn : 2 ∣ card n) (hv : IsSchwartzVector v) (u : (𝔸 E)ˣ)
    {β : Bool} {ρ : Measure (𝔸f E)ˣ} [IsHaarMeasure ρ]
    (hρ : MeasurePreserving ((poissonVariable E β).trans (ideleParts E)) haar (haar.prod ρ))
    (h_cont : Continuous fun x : ℝ ↦
      ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t',
        zetaIntegrand 𝔠.character A X f g u x p ∂zetaMeasure V t')
    {x : ℝ} (hx : 1 ≤ x) :
    let K : (𝔸 E)ˣ := shiftIdele c
    ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t',
      zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x)) p ∂zetaMeasure V t' =
      (∫ p : G E t × maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
        coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar)) *
        (κ β * 𝔠.character.baseChange.val K * (ideleAbs K ^ x : ℝ) *
          (𝔠.character.L 𝔠.ramifiedPlaces x * ρ.real (idelesUnitOff (K := E) ∅))) := by
  intro K
  -- Both sides, `tate` and `rhs`, are continuous on `[1, x + 1]` and agree on `(1, x + 1]`.
  let tate : ℝ → ℂ := fun x ↦
    ∫ p, zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x)) p ∂zetaMeasure V t'
  let rhs (x : ℝ) : ℂ :=
    (∫ p, coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar)) *
      (κ β * 𝔠.character.baseChange.val K * (ideleAbs K ^ x : ℝ) *
        (𝔠.character.L 𝔠.ramifiedPlaces x * ρ.real (idelesUnitOff (K := E) ∅)))
  have h_pow : Continuous fun x : ℝ ↦ ((ideleAbs K ^ x : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_const_rpow ideleAbs_pos.ne')
  have h_L : ContinuousOn (𝔠.character.L 𝔠.ramifiedPlaces) (Icc 1 (x + 1)) :=
    (continuousOn_L 𝔠).mono Icc_subset_Ici_self
  have h_right : ContinuousOn rhs (Icc 1 (x + 1)) :=
    (continuousOn_integral_coneKernel A X y g β hv (by linarith)).mul
      ((continuous_const.mul h_pow).continuousOn.mul (h_L.mul_const _))
  have h_left : Continuous tate :=
    h_cont.comp (by cases β <;> simp only [Bool.cond_false, Bool.cond_true] <;> fun_prop)
  have h_eq : EqOn tate rhs (Ioc 1 (x + 1)) := fun x' hx' ↦
    (integral_zetaIntegrand_of_one_lt A X h_factor hc hn hv u hρ hx'.1).2
  exact h_eq.of_subset_closure h_left.continuousOn h_right Ioc_subset_Icc_self
    (closure_Ioc (by linarith)).ge ⟨hx, by linarith⟩

end

/-! ### Analytic continuation and the constant term -/

/-- Let `A` and `X` split a hyperbolic plane off `W'` and `V'`, let `f` be a datum on `Hom(W', V')`,
`g` a point of `U(W)`, `u` an idele and `ν` a character of `[U(1)]`. Tate's integral `𝒵(x)` is the
integral of `zetaIntegrand ν A X f g u x` over the idele classes, `[U(V)]` and the maximal compact
subgroup of `U(V')` (the measure `zetaMeasure V t'`). If it converges absolutely at `x` and at
`1 - x` for every `x > 1`, then it converges absolutely at every real `x`, and `𝒵` is analytic on
the real line. -/
theorem analyticOnNhd_integral_zetaIntegrand (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
    {ν : AutChar E} {f : 𝒮 (W'.hom V')} {g : G E s} {u : (𝔸 E)ˣ}
    (h_right : ∀ x : ℝ, 1 < x → Integrable (zetaIntegrand ν A X f g u x) (zetaMeasure V t'))
    (h_left : ∀ x : ℝ, 1 < x → Integrable (zetaIntegrand ν A X f g u (1 - x)) (zetaMeasure V t')) :
    (∀ x : ℝ, Integrable (zetaIntegrand ν A X f g u x) (zetaMeasure V t')) ∧
      AnalyticOnNhd ℝ (fun x : ℝ ↦ ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t',
        zetaIntegrand ν A X f g u x p ∂zetaMeasure V t') univ := by
  -- In `x` the integral is a Mellin transform: the integrand at `p = ((a, h), k)` is its value
  -- `T p` at `x = 0` times `N p ^ x`, where `N p = |a u|`.
  let T : ((𝔸 E)ˣ × G E t) × maxCompact E t' → ℂ := zetaIntegrand ν A X f g u 0
  let N (p : ((𝔸 E)ˣ × G E t) × maxCompact E t') : ℝ := ideleAbs (p.1.1 * u)
  have h_mellin (x : ℝ) : zetaIntegrand ν A X f g u x = fun p ↦ T p * (N p ^ x : ℝ) := by
    funext p
    simp [T, N, zetaIntegrand]
  simp only [h_mellin] at h_right h_left ⊢
  -- A Mellin transform that converges at both ends `1 - R` and `R` of a strip converges and is
  -- analytic inside it, and `x` lies inside the strip for `R = |x| + 2`.
  have h_strip (x : ℝ) : Integrable (fun p ↦ T p * (N p ^ x : ℝ)) (zetaMeasure V t') ∧
      AnalyticAt ℝ (fun z : ℝ ↦ ∫ p, T p * (N p ^ z : ℝ) ∂zetaMeasure V t') x := by
    obtain ⟨hR, h_mem⟩ : 1 < |x| + 2 ∧ x ∈ Ioo (1 - (|x| + 2)) (|x| + 2) := by grind
    obtain ⟨h_integrable, -, h_analytic⟩ := analyticOnNhd_integral_mul_rpow (fun _ ↦ ideleAbs_pos)
      (by fun_prop : Measurable N) (h_left _ hR).hasFiniteIntegral (h_right _ hR)
    exact ⟨h_integrable x (Ioo_subset_Icc_self h_mem), h_analytic x h_mem⟩
  exact ⟨fun x ↦ (h_strip x).1, fun x _ ↦ (h_strip x).2⟩

/-- Unfolding. Let the adapted splittings `A` and `X` split a hyperbolic plane off `W'` and `V'`,
let `rk W = card n` be even and `e = rk V - rk W / 2`. There is a constant `c ≠ 0`, independent of
the character, with the following property. Let `𝔠` be a split tame character, `v` a real vector
with finite Fock moments, `y` a matrix at the places `𝔠.ramifiedPlaces` and `(u, g)` a Levi point
with `u = 1` or `rk V = rk W`. If Tate's integral `𝒵(e + 1)` of `planeDatum 𝔠 A σ' v y`, the
integral of `Θ`, converges absolutely, then the constant term along `A` at `(u, g)` of the theta
integral of `(W', V')` on this datum is `c 𝒵(e + 1)`. -/
theorem exists_planeConstantTerm_eq_integral (A : W'.Splitting W Unit) (X : V'.Splitting V Unit)
    [IsBaseAdapted A] [IsBaseAdapted X] (σ' : b ⊕ r' ≃ n') (hn : 2 ∣ card n) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ {μ : InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ)
      {v : PairFock E s' t'}, IsSchwartzVector v → ∀ (y : Matrix b n (LocProd 𝔠.ramifiedPlaces))
        (g : G E s)
      {u : (𝔸 E)ˣ}, u = 1 ∨ card r = card n →
      let Θ : ((𝔸 E)ˣ × G E t) × maxCompact E t' → ℂ :=
        zetaIntegrand 𝔠.character A X (planeDatum 𝔠 A σ' v y) g u ((card r - card n / 2 : ℤ) + 1)
      Integrable Θ (zetaMeasure V t') →
        planeConstantTerm 𝔠 V' A σ' v y u g =
          c * ∫ p : ((𝔸 E)ˣ × G E t) × maxCompact E t', Θ p ∂zetaMeasure V t' := by
  classical
  obtain ⟨c, hc, h_unfold⟩ := exists_unfold_constant_term A X
  refine ⟨c, hc, ?_⟩
  intro μ 𝔠 v hv y g u hu Θ h_int
  let F (h : G E t') : 𝒮 (W'.hom V') := pairWeil W' V' (rankTwist 𝔠.character⁻¹ n')
    (rankTwist 𝔠.character⁻¹ n')
    (A.levi (.scalar Unit u, g), h) (planeDatum 𝔠 A σ' v y)
  let Θ₀ (p : ((𝔸 E)ˣ × G E t) × maxCompact E t') : ℂ := (ideleAbs p.1.1 ^ (card r + 1) : ℝ) *
    ∑' ξ : Eˣ, θ (W.hom V) (lineTerm A X true (toAdele ξ.val) (F (lineLevi X p.1 * p.2)))
  -- The Levi points turn the unfolded integrand into that of Tate's integral.
  have h_integrand : Θ₀ = Θ := by
    funext ⟨⟨a, h⟩, k⟩
    simp only [Θ₀, Θ, zetaIntegrand, ← tsum_mul_left, ← tsum_mul_right]
    exact tsum_congr fun ξ ↦
      theta_lineTerm_levi A X hn hu (planeDatum 𝔠 A σ' v y) g true (toAdele ξ.val) a h k
  -- The term `x = 0` of the constant term vanishes.
  have h_zero (h : G E t') : constTermAt A 0 (F h) = 0 := by
    simp only [constTermAt_zero, F, rankTwist_eq_mul_of_splitting A, A.homSlice_levi,
      Matrix.mul_zero, Matrix.zero_mul, homSlice_zero_planeDatum A σ' v y, map_zero, smul_zero]
  rw [← h_integrand] at h_int ⊢
  calc planeConstantTerm 𝔠 V' A σ' v y u g
      = ∫ h, ∑' x : r' → E, constTermAt A (Matrix.replicateCol Unit x) (F h) ∂V'.quotMeasure :=
        integral_thetaIntegral_lineRadical A _ _
          (𝔠.readsAt.isTargetBounded hv (stdRowDatum_mem σ' 𝔠.semilocalChar)) _
    _ = c * ∫ p, Θ₀ p ∂zetaMeasure V t' :=
        h_unfold (rankTwist 𝔠.character⁻¹ n') (rankTwist 𝔠.character⁻¹ n') (planeDatum 𝔠 A σ' v y)
          (A.levi (.scalar Unit u, g)) h_zero h_int

variable [Fintype b] [DecidableEq b]

/-- Let `E` be a CM field, let `W`, `V`, `W'`, `V'` be hermitian spaces with frames indexed by `n`,
`r`, `n'`, `r'` and signs `s`, `t`, `s'`, `t'`, let `A` and `X` split a plane off `W'` and `V'`, and
let `σ : b ⊕ r ≃ n` and `σ' : b ⊕ r' ≃ n'` list the rows of the standard data. For a split tame
character `𝔠 : SplitTameChar E μ` write `ν = 𝔠.character` and `S = 𝔠.ramifiedPlaces`. Let
`rk W = card n` be even and `e = rk V - rk W / 2`. For a Schwartz vector `v` (all Fock moments are
finite), an integral `b × n` matrix `y` over the completions at `S`, and a Levi point `(u, g)` with
`u = 1` or `rk V = rk W`, there is a function `𝒵`, analytic on the real line (in the proof a
multiple of Tate's integral), such that the constant term along `A` at `(u, g)` of the theta
integral of `(W', V')` on the plane datum of `v`, `y` is `𝒵(e + 1)`. Moreover, for `x ≥ 1`,
`𝒵(x) = ε |α₀| ^ x ∏_{w ∈ S} q_w ^ (x - 1/2) L^S(x, ν) I`, where `I` is the theta integral of
`(W, V)` at `g` of the datum with real part the cone integral of `v` (the integral of
`coneIntegrand` with exponent `x`) and with `stdRowDatum σ 𝔠.semilocalChar y` at `S`. The value
`𝒵(1 - x)` has the same form, with the cone integral on the other side of Poisson's formula
(`β = false`). Here `O` is the ring of integers of the product of the completions at `S`,
`α₀ = scaleIdele E`, and the modulus `C β` of the constant `ε β` of the side `β` does not depend on
the character. -/
theorem exists_zetaIntegral (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n) (hn : 2 ∣ card n)
    (μ : InfinitePlace E → ℤ) :
    ∃ C : Bool → ℝ, (∀ β : Bool, 0 < C β) ∧ ∀ 𝔠 : SplitTameChar E μ, ∃ ε : Bool → ℂ,
      (∀ β : Bool, ‖ε β‖ = C β) ∧
      ∀ v : PairFock E s' t', IsSchwartzVector v → ∀ y : Matrix b n (LocProd 𝔠.ramifiedPlaces),
        IsIntMatrix O y →
        ∀ (u : (𝔸 E)ˣ) (g : G E s), u = 1 ∨ card r = card n →
          ∃ 𝒵 : ℝ → ℂ, AnalyticOnNhd ℝ 𝒵 univ ∧
            planeConstantTerm 𝔠 V' A σ' v y u g = 𝒵 ((card r - card n / 2 : ℤ) + 1) ∧
            ∀ (β : Bool) (x : ℝ), 1 ≤ x → 𝒵 (cond β x (1 - x)) =
              ε β * (ideleAbs (scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces,
                (w.val.q : ℝ) ^ (x - 1 / 2) : ℝ) *
                𝔠.character.L 𝔠.ramifiedPlaces x *
                thetaLarge W V 𝔠 (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
                  coneIntegrand A X μ β x v p ∂haar.prod haar)
                  (stdRowDatum σ 𝔠.semilocalChar y) g := by
  -- Unfold the constant term to `𝒵(e + 1)`. The datum factors along the line, so for `x > 1` the
  -- sum over `Eˣ` unfolds to a product; by continuity the value is the same at `x = 1`.
  obtain ⟨cUnfold, h_cUnfold, h_unfold⟩ := exists_planeConstantTerm_eq_integral A X σ' hn
  obtain ⟨lineConst, h_lineConst⟩ := exists_lineValue_eq A X σ' σ μ
  choose ρ hρ_haar hρ using exists_haar_ideleParts E
  let vol (β : Bool) : ℝ := (ρ β).real (idelesUnitOff (K := E) ∅)
  have h_vol (β : Bool) : 0 < vol β := measureReal_idelesUnitOff_empty_pos (ρ β)
  refine ⟨fun β ↦ |cUnfold| * ‖(lineConst β).val‖ * vol β, fun β ↦ ?_, fun 𝔠 ↦ ?_⟩
  · exact mul_pos (mul_pos (abs_pos.2 h_cUnfold) (norm_pos_iff.2 (lineConst β).ne_zero)) (h_vol β)
  obtain ⟨γ, hγ, hγ_factor⟩ : ∃ γ : ℂ, ‖γ‖ ^ 2 = (∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ))⁻¹ ∧
      ∀ (v : PairFock E s' t') (y : Matrix b n (LocProd 𝔠.ramifiedPlaces)), IsIntMatrix O y → ∀ g :
        G E s,
        LineValueFactors 𝔠 A X σ v y g (planeDatum 𝔠 A σ' v y) fun β ↦ lineConst β * γ :=
    h_lineConst 𝔠
  obtain ⟨c, hc_abs, hc⟩ : ∃ c : (𝔸f E)ˣ, finIdeleAbs c⁻¹ = ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ∧
      ∀ a : 𝔸f E, lineFinFactor 𝔠 ϖ.val a = lineFinFactor 𝔠 1 (a * c) :=
    exists_lineFinFactor_uniformizer_eq 𝔠
  let K : (𝔸 E)ˣ := shiftIdele c
  let Q : ℝ := ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ)
  have hQ : 0 < Q := Finset.prod_pos fun w _ ↦ by simp [FinPlace.q_bounds]
  -- The Gauss sum `γ` has modulus `Q ^ (-1/2)`, and `|K| = Q |α₀|`.
  refine ⟨fun β ↦ cUnfold * lineConst β * vol β * (γ * √Q) * 𝔠.character.baseChange.val K, fun β ↦
    ?_,
    fun v hv y hy u g hu ↦ ?_⟩
  · have h_norm : ‖γ‖ * √Q = 1 := by
      rw [← sqrt_sq (norm_nonneg γ), hγ, ← sqrt_mul (by positivity), inv_mul_cancel₀ hQ.ne',
        Real.sqrt_one]
    simp [abs_of_pos (h_vol β), abs_of_nonneg (sqrt_nonneg Q), h_norm, Circle.norm_coe]
  have h_factor : LineValueFactors 𝔠 A X σ v y g (planeDatum 𝔠 A σ' v y)
      fun β ↦ lineConst β * γ := hγ_factor v y hy g
  let f : 𝒮 (W'.hom V') := planeDatum 𝔠 A σ' v y
  have h_conv (β : Bool) (x : ℝ) (hx : 1 < x) :
      Integrable (zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x))) (zetaMeasure V t') :=
    (integral_zetaIntegrand_of_one_lt A X h_factor hc hn hv u (hρ β) hx).1
  obtain ⟨h_int, h_analytic⟩ :=
    analyticOnNhd_integral_zetaIntegrand A X (h_conv true) (h_conv false)
  refine ⟨fun x ↦ cUnfold * ∫ p, zetaIntegrand 𝔠.character A X f g u x p ∂zetaMeasure V t',
    analyticOnNhd_const.mul h_analytic, h_unfold 𝔠 hv y g hu (h_int _), fun β x hx ↦ ?_⟩
  have h_value : ∫ p, zetaIntegrand 𝔠.character A X f g u (cond β x (1 - x)) p ∂zetaMeasure V t' =
      (∫ p, coneKernel 𝔠 A X σ v y g β x p ∂V.quotMeasure.prod (haar.prod haar)) *
        (lineConst β * γ * 𝔠.character.baseChange.val K * (ideleAbs K ^ x : ℝ) *
          (𝔠.character.L 𝔠.ramifiedPlaces x * vol β)) :=
    integral_zetaIntegrand_of_one_le A X h_factor hc hn hv u (hρ β)
      (continuousOn_univ.1 h_analytic.continuousOn) hx
  have h_abs : ideleAbs K ^ x =
      √Q * (ideleAbs (scaleIdele E) ^ x * ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ^ (x - 1 / 2)) := by
    have hK : ideleAbs K = Q * ideleAbs (scaleIdele E) := by
      rw [map_mul, show ideleAbs (finIdeleIncl c⁻¹) = Q from hc_abs]
    rw [hK, mul_rpow hQ.le ideleAbs_pos.le, finsetProd_rpow _ _ fun w _ ↦ by simp, sqrt_eq_rpow,
      rpow_sub hQ]
    field
  beta_reduce
  rw [h_value, integral_coneKernel A X y g β hv (one_pos.trans_le hx), h_abs]
  push_cast
  ring

/-- Let `rk W = card n` be even, `e = rk V - rk W / 2`, and let `e + 1` be `z + 1` (for `β = true`)
or `1 - (z + 1)` (for `β = false`). There are `C > 0`, independent of `𝔠`, and `γ` with
`|γ| = C L♯(z + 1)`, where `L♯(z) = |L^S(z, ν)| ∏_{w ∈ S} q_w ^ (z - 1/2)` (`lSharp`) for
`ν = 𝔠.character` and `S = 𝔠.ramifiedPlaces`. Then for a Schwartz vector `v'`, integral `y`, and
`u = 1` or `rk V = rk W`, the constant term along `A` at `(u, g)` of the theta integral of
`(W', V')` on `planeDatum` is `γ` times the theta integral of `(W, V)` on the datum with
`stdRowDatum σ 𝔠.semilocalChar y` at `S` and real part the cone integral of side `β` of `v'`, which
integrates `coneIntegrand` with exponent `z + 1` over `k` in the maximal compact subgroup of `U(V')`
and the archimedean ideles. -/
theorem exists_planeConstantTerm_eq_thetaLarge (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n) (hn : 2 ∣ card n)
    (μ : InfinitePlace E → ℤ) (β : Bool) {z : ℕ}
    (hz : ((card r - card n / 2 : ℤ) + 1 : ℝ) = cond β (z + 1 : ℝ) (1 - (z + 1))) :
    ∃ C > (0 : ℝ), ∀ 𝔠 : SplitTameChar E μ, ∃ γ : ℂ,
      ‖γ‖ = C * lSharp 𝔠 (z + 1) ∧
      ∀ v' : PairFock E s' t', IsSchwartzVector v' → ∀ y : Matrix b n (LocProd 𝔠.ramifiedPlaces),
        IsIntMatrix O y →
        ∀ (u : (𝔸 E)ˣ) (g : G E s), u = 1 ∨ card r = card n →
          planeConstantTerm 𝔠 V' A σ' v' y u g =
          γ * thetaLarge W V 𝔠 (∫ p : maxCompact E t' × (InfinitePlace E → ℂ)ˣ,
            coneIntegrand A X μ β (z + 1) v' p ∂haar.prod haar)
            (stdRowDatum σ 𝔠.semilocalChar y) g := by
  -- Take `x = z + 1` in the formula for Tate's integral.
  obtain ⟨modulus, h_modulus, h_zeta⟩ := exists_zetaIntegral A X σ' σ hn μ
  have h_scale : 0 < ideleAbs (scaleIdele E) ^ (z + 1 : ℝ) := rpow_pos_of_pos ideleAbs_pos _
  refine ⟨modulus β * ideleAbs (scaleIdele E) ^ (z + 1 : ℝ), mul_pos (h_modulus β) h_scale,
    fun 𝔠 ↦ ?_⟩
  obtain ⟨coeff, h_coeff, h_coeff_zeta⟩ := h_zeta 𝔠
  let Q : ℝ := ∏ w : 𝔠.ramifiedPlaces, (w.val.q : ℝ) ^ ((z : ℝ) + 1 - 1 / 2)
  refine ⟨coeff β * (ideleAbs (scaleIdele E) ^ (z + 1 : ℝ) * Q : ℝ) * 𝔠.character.L 𝔠.ramifiedPlaces
    (z + 1), ?_,
    fun v hv y hy u g hu ↦ ?_⟩
  · rw [norm_mul, norm_mul, h_coeff, norm_real, norm_of_nonneg (by positivity), lSharp]
    ring
  · obtain ⟨𝒵, -, h_term, h_zeta_eq⟩ := h_coeff_zeta v hv y hy u g hu
    rw [h_term, hz, h_zeta_eq β (z + 1) (by simp)]

/-- One plane: let `z = rk V - rk W / 2 ≥ 0`, with `rk W = card n` even. For a Schwartz vector `v'`
and integral `y`, the constant term along `A` of the theta integral of `(W', V')` is `γ` times the
theta integral of `(W, V)` on `cone A X μ (z + 1) v'` and `stdRowDatum σ 𝔠.semilocalChar y`. The
cone is the real Tate integral of `v'` with exponent `z + 1` over the vectors `k⁻¹ x a`, with `x`
spanning the isotropic line `X.k`. Here `|γ| = C L♯(z + 1)` with
`L♯(z) = |L^S(z, ν)| ∏_{w ∈ S} q_w ^ (z - 1/2)` (`lSharp`) for `ν = 𝔠.character` and
`S = 𝔠.ramifiedPlaces`, and `C > 0` does not depend on the character. This holds at the points
`(1, g)` of the Levi subgroup, and at all its points `(u, g)` if `rk V = rk W`. -/
theorem exists_planeConstantTerm_eq_thetaLarge_cone (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n)
    (hn : 2 ∣ card n) (μ : InfinitePlace E → ℤ) {z : ℕ} (hz : (card r - card n / 2 : ℤ) = z) :
    ∃ C > (0 : ℝ), ∀ 𝔠 : SplitTameChar E μ, ∃ γ : ℂ,
      ‖γ‖ = C * lSharp 𝔠 (z + 1) ∧
      ∀ v' : PairFock E s' t', IsSchwartzVector v' → ∀ y : Matrix b n (LocProd 𝔠.ramifiedPlaces),
        IsIntMatrix O y →
        ∀ (u : (𝔸 E)ˣ) (g : G E s), u = 1 ∨ card r = card n →
          planeConstantTerm 𝔠 V' A σ' v' y u g =
          γ * thetaLarge W V 𝔠 (cone A X μ (z + 1) v') (stdRowDatum σ 𝔠.semilocalChar y) g := by
  simpa only [cone] using
    exists_planeConstantTerm_eq_thetaLarge A X σ' σ hn μ true (z := z) (by simp [hz])

/-- One plane for `rk V - rk W / 2 = -z - 1 < 0`, with `rk W = card n` even: for a Schwartz vector
`v'` and integral `y`, at `u = 1` (the case `rk V = rk W` cannot occur here), the constant term
along `A` of the theta integral of `(W', V')` is `γ` times the theta integral of `(W, V)` on
`dualCone A X μ (z + 1) v'` and `stdRowDatum σ 𝔠.semilocalChar y`. The cone integral is a real Tate
integral over the isotropic cone of `V'`, and `dualCone` is this integral on the other side of
Poisson's formula. Here `|γ| = C L♯(z + 1)` with `L♯(z) = |L^S(z, ν)| ∏_{w ∈ S} q_w ^ (z - 1/2)`
(`lSharp`) for `ν = 𝔠.character` and `S = 𝔠.ramifiedPlaces`, and `C > 0` does not depend on `𝔠`. As
Poisson's formula is applied before the integral is evaluated, only values of `L` at points `≥ 1`
occur, and the functional equation of `L` is not needed. -/
theorem exists_planeConstantTerm_eq_thetaLarge_dualCone (σ' : b ⊕ r' ≃ n') (σ : b ⊕ r ≃ n)
    (hn : 2 ∣ card n)
    (μ : InfinitePlace E → ℤ) {z : ℕ} (hz : (card r - card n / 2 : ℤ) = -(z + 1)) :
    ∃ C > (0 : ℝ), ∀ 𝔠 : SplitTameChar E μ, ∃ γ : ℂ,
      ‖γ‖ = C * lSharp 𝔠 (z + 1) ∧
      ∀ v' : PairFock E s' t', IsSchwartzVector v' → ∀ y : Matrix b n (LocProd 𝔠.ramifiedPlaces),
        IsIntMatrix O y →
        ∀ (u : (𝔸 E)ˣ) (g : G E s), u = 1 ∨ card r = card n →
          planeConstantTerm 𝔠 V' A σ' v' y u g =
          γ * thetaLarge W V 𝔠 (dualCone A X μ (z + 1) v') (stdRowDatum σ 𝔠.semilocalChar y) g := by
  simpa only [dualCone] using
    exists_planeConstantTerm_eq_thetaLarge A X σ' σ hn μ false (z := z) (by simp [hz])

end

end New.Exchange

end

end GrhPort2

-- New.Determinant.Exchange.MatchingPartners
section GrhPort3

/-!
# Matched functions, sections over GL cosets and same-section pairs of matrix functions

This file studies functions on matrices over a finite product F of non-archimedean local fields with
integers O (`New.SemilocalField`). For k in GL_n(F) and n = b ⊔ a, write y_k = `New.firstCols e k`
for the block of columns b of k and x_k = `New.invLastRows e k` for the block of rows a of k⁻¹. A
matrix is primitive (`New.IsPrimitiveMatrix O`) if it is integral with an integral left inverse.

## Main definitions and results

* `New.Rows.areMatched_block`: the block determinant functions `New.Rows.blockRowDatum` and
  `New.Rows.blockColDatum` are matched functions.
* `New.localSection χ y`: a linear functional that is the sum of χ(det g) Ψ(y g) over
  representatives g of GL_b(F)/GL_b(O) (`New.IsCommonCosetRep`,
  `New.exists_linearMap_eq_sum_and_isCommonCosetRep`) when that sum is finite;
  `New.exists_isPrimitiveMatrix_localSection_eq` computes it for Ψ with primitive support.
* `New.sameSectionPairs`: the pairs (Φ, Ψ) of Schwartz–Bruhat functions, Φ(x) zero unless xᵀ has a
  left inverse and Ψ(y) zero unless y has one, such that the section of y ↦ Φ(yᵀ) at x_kᵀ is χ(det
  k) times that of Ψ at y_k; GL_n(F) acts on them (`New.sameSectionPairs.translate_mem`).
* `New.sameSectionPairs.exists_linear_factor`: a linear map of Φ that is invariant under Φ ↦ χ(det
  g) Φ(g ·) depends, on same-section pairs, only on Ψ.
* `New.AreMatched.mem_sameSectionPairs`: for tame `χ` (`New.TameLocalChar`) and locally constant
  `Ψ`, matched functions over O form a same-section pair (`New.sameSectionPairs`).

Notions from other files:
* `New.AreMatched`: Φ vanishes off the matrices x_k = `New.invLastRows` (last rows of k⁻¹), Ψ off
  the y_k = `New.firstCols` (first columns of k), k in GL_n(O), and Φ(x_k) = χ(det k) Ψ(y_k).
* `New.TameLocalChar`: A finite ring R, a surjection π: O → R with kernel ϖO, and a primitive
  character η (`New.Exchange.IsPrimitiveMulChar`) with η∘π equal to χ⁻¹ on units, 0 on non-units.
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent ϖ in O that is invertible in F, and `New.IsValuationPair O`.

## Relation to the literature

See `New.Determinant.Exchange.ExplicitMatching` and `New.Determinant.Exchange.TheoremForPartners`
for related work. See `Lib.Adelic.Hecke.ClassSums` for sources.
-/

noncomputable section

/-!
## Matched functions from block determinant functions

On the open cell of matrices with invertible square block, Jacobi's identity for complementary
minors makes the block determinant functions matched functions.
-/

section BlockPartners

open Matrix MulChar Function

/-- Cut the `a × n` matrix `x = (x₁ x₂)` by columns along `e`, with `x₂` square. The value of this
function at `x` is `χ⁻¹(det x₂) f(x₂⁻¹ x₁)`; it is zero unless `x₂` is invertible. -/
def New.Rows.blockRowDatum {n a b R : Type} [Fintype a] [DecidableEq a] [CommRing R]
    (e : b ⊕ a ≃ n) (χ : MulChar R ℂ) (f : Matrix a b R → ℂ) (x : Matrix a n R) : ℂ :=
  χ⁻¹ (x.submatrix id e).toCols₂.det *
    f ((x.submatrix id e).toCols₂⁻¹ * (x.submatrix id e).toCols₁)

/-- Cut the `n × b` matrix `y = (y₁; y₂)` by rows along `e`, with `y₁` square. The value of this
function at `y` is `χ⁻¹(det y₁) f(-(y₂ y₁⁻¹))`; it is zero unless `y₁` is invertible. -/
def New.Rows.blockColDatum {n a b R : Type} [Fintype b] [DecidableEq b] [CommRing R]
    (e : b ⊕ a ≃ n) (χ : MulChar R ℂ) (f : Matrix a b R → ℂ) (y : Matrix n b R) : ℂ :=
  χ⁻¹ (y.submatrix e id).toRows₁.det *
    f (-((y.submatrix e id).toRows₂ * (y.submatrix e id).toRows₁⁻¹))

/-- The block determinant functions `Φ (x₁ x₂) = χ⁻¹(det x₂) f(x₂⁻¹ x₁)` (`blockRowDatum`) and
`Ψ (y₁; y₂) = χ⁻¹(det y₁) f(-(y₂ y₁⁻¹))` (`blockColDatum`) are matched functions for `χ` over the
whole ring `R` (`AreMatched ⊤`): `Φ` vanishes off the matrices `x_k` formed by the rows `a` of
`k⁻¹`, `Ψ` off the matrices `y_k` formed by the columns `b` of `k`, for `k` in `GL_n(R)`, and
`Φ(x_k) = χ(det k) Ψ(y_k)`. -/
lemma New.Rows.areMatched_block {n a b R : Type} [Fintype n] [DecidableEq n] [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] [CommRing R] (e : b ⊕ a ≃ n) (χ : MulChar R ℂ)
    (f : Matrix a b R → ℂ) :
    AreMatched ⊤ e χ (blockRowDatum e χ f) (blockColDatum e χ f) := by
  -- The support conditions hold because a datum with invertible square block completes to an
  -- invertible block triangular matrix. For the equation of matched functions at `k`, split
  -- `invLastRows e k = (x₁ x₂)` into columns and `firstCols e k = (y₁; y₂)` into rows: then
  -- `det y₁ = det x₂ * det k` and `x₁ y₁ + x₂ y₂ = 0`.
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, (reindexGL e).surjective.forall.2 fun k _ ↦ ?_⟩
  · -- `x = (x₁ x₂)` forms the last rows of `k⁻¹` for `k = (1 0; x₁ x₂)⁻¹`
    have h_unit :
        IsUnit (fromBlocks 1 0 (x.submatrix id e).toCols₁ (x.submatrix id e).toCols₂).det := by
      simpa [apply_eq_zero_iff] using left_ne_zero_of_mul hx
    exact ⟨reindexGL e (.mk'' _ h_unit)⁻¹, by simp [mem_intGL, ← ext_iff, e.surjective.forall]⟩
  · -- `y = (y₁; y₂)` forms the first columns of `k = (y₁ 0; y₂ 1)`
    have h_unit :
        IsUnit (fromBlocks (y.submatrix e id).toRows₁ 0 (y.submatrix e id).toRows₂ 1).det := by
      simpa [apply_eq_zero_iff] using left_ne_zero_of_mul hy
    exact ⟨reindexGL e (.mk'' _ h_unit), by simp [mem_intGL, ← ext_iff, e.surjective.forall]⟩
  · -- relabel the basis, so that `e` becomes the identity
    set x : Matrix a (b ⊕ a) R := invLastRows (.refl _) k with hx
    set y : Matrix (b ⊕ a) b R := firstCols (.refl _) k with hy
    suffices h_blocks : χ⁻¹ x.toCols₂.det * f (x.toCols₂⁻¹ * x.toCols₁) =
        χ k.val.det * (χ⁻¹ y.toRows₁.det * f (-(y.toRows₂ * y.toRows₁⁻¹))) by
      simpa [blockRowDatum, blockColDatum, hx, hy, invLastRows, firstCols, ← Function.comp_assoc]
        using h_blocks
    -- Jacobi's identity: `det (s; x) * det k = det (s y)`, here for the rows `s = (1 0)`
    have h_det : y.toRows₁.det = x.toCols₂.det * k.val.det := by
      set s : Matrix b (b ⊕ a) R := fromCols 1 0 with hs
      have jacobi : (fromRows s x).det * k.val.det = (s * y).det :=
        det_fromRows_invLastRows (.refl _) k s
      rwa [hs, ← x.fromCols_toCols, fromRows_fromCols_eq_fromBlocks, det_fromBlocks_zero₁₂, det_one,
        one_mul, ← y.fromRows_toRows, fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul,
        add_zero, eq_comm] at jacobi
    -- the relation `x y = 0` in blocks
    have h_ker : x.toCols₁ * y.toRows₁ + x.toCols₂ * y.toRows₂ = 0 := by
      simpa [← fromCols_mul_fromRows] using invLastRows_mul_firstCols (.refl _) k
    by_cases hx₂ : IsUnit x.toCols₂.det
    · -- then `y₁` is invertible and `y₂ = -x₂⁻¹ x₁ y₁`
      have hy₁ : IsUnit y.toRows₁.det := by simp [h_det, hx₂]
      have hy₂ : y.toRows₂ = -(x.toCols₂⁻¹ * x.toCols₁ * y.toRows₁) := by
        simp [add_eq_zero_iff_eq_neg.1 h_ker, Matrix.mul_assoc, hx₂]
      have h_arg : x.toCols₂⁻¹ * x.toCols₁ = -(y.toRows₂ * y.toRows₁⁻¹) := by simp [hy₂, hy₁]
      have h_cancel : χ k.val.det * χ⁻¹ k.val.det = 1 := by
        simp [inv_apply_eq_inv', apply_eq_zero_iff]
      rw [h_arg, h_det, map_mul, ← mul_assoc, mul_left_comm (χ k.val.det), h_cancel, mul_one]
    · -- both sides vanish
      simp [h_det, χ⁻¹.map_nonunit hx₂]

end BlockPartners

/-! ## Sections over GL cosets and the space of same-section pairs -/

namespace New

open Matrix schwartzBruhat SemilocalField Finsupp

variable {F : Type} [SemilocalField F]
  {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]

/-- On the complex functions on a type `ι` there is a linear functional equal to `f ↦ ∑ i, f i` on
the functions with finitely many nonzero values. -/
lemma exists_linearMap_eq_sum (ι : Type*) :
    ∃ ℓ : (ι → ℂ) →ₗ[ℂ] ℂ,
      ∀ (t : Finset ι) (f : ι → ℂ), (∀ i : ι, f i ≠ 0 → i ∈ t) → ℓ f = ∑ i ∈ t, f i := by
  -- Extend the sum of all values from finitely supported functions to all functions.
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (ι → ℂ) →ₗ[ℂ] ℂ, ℓ ∘ₗ lcoeFun = linearCombination ℂ 1 :=
    lcoeFun.dualMap_surjective_of_injective DFunLike.coe_injective (linearCombination ℂ 1)
  refine ⟨ℓ, fun t f hf ↦ ?_⟩
  simpa [linearCombination_onFinset] using LinearMap.congr_fun hℓ (onFinset t f hf)

variable (n) in
/-- Let `O` be the ring of integers of the semilocal field `F` (`SemilocalField.O`), and `intGL b O`
the subgroup `GL_b(O)` of `GL_b(F)`. The matrices `r q` represent the cosets `q` in
`GL_b(F)/GL_b(O)`, and each `n × b` matrix `y` with a left inverse has `y * r q` primitive (entries
in `O`, with a left inverse over `O`) for exactly one `q`, and likewise `y * (r q)⁻¹`. -/
structure IsCommonCosetRep (r : GL b F ⧸ intGL b (O : Subring F) → GL b F) : Prop where
  /-- `r q` lies in the coset `q`. -/
  coe_eq (q : GL b F ⧸ intGL b O) : (r q : GL b F ⧸ intGL b O) = q
  /-- If `y` has a left inverse, exactly one representative makes `y * r q` primitive. -/
  existsUnique_mul (y : Matrix n b F) (hy : HasLeftInv y) :
    ∃! q : GL b F ⧸ intGL b O, IsPrimitiveMatrix O (y * (r q).val)
  /-- If `y` has a left inverse, exactly one representative makes `y * (r q)⁻¹` primitive. -/
  existsUnique_mul_inv (y : Matrix n b F) (hy : HasLeftInv y) :
    ∃! q : GL b F ⧸ intGL b O, IsPrimitiveMatrix O (y * (r q).val⁻¹)

variable (F b n) in
/-- For a semilocal field `F` with ring of integers `O` there are representatives `r q` of the
cosets `q` in `GL_b(F)/GL_b(O)` such that, for every `n × b` matrix `y` with a left inverse, exactly
one `q` makes `y * r q` primitive and exactly one makes `y * (r q)⁻¹` primitive
(`IsCommonCosetRep n r`). -/
lemma exists_isCommonCosetRep : ∃ r : GL b F ⧸ intGL b O → GL b F, IsCommonCosetRep n r := by
  -- Each left coset has a symmetric representative `r q` (`exists_invTransposeGL_inv_eq`). On
  -- these, inversion agrees with the inverse transpose `invTransposeGL`, which permutes the left
  -- cosets.
  have exists_symm (q : GL b F ⧸ intGL b O) :
      ∃ g : GL b F, (g : GL b F ⧸ intGL b O) = q ∧ (invTransposeGL g)⁻¹ = g := by
    obtain ⟨k, hk, h_symm⟩ :
        ∃ k ∈ intGL b O, invTransposeGL q.out⁻¹ = invTransposeGL k * q.out * k :=
      exists_invTransposeGL_inv_eq isValuationPair q.out
    refine ⟨q.out * k, by simp [hk], ?_⟩
    rw [map_mul, _root_.mul_inv_rev, ← map_inv _ q.out, h_symm, mul_assoc, inv_mul_cancel_left]
  choose r r_mk r_symm using exists_symm
  -- Some `y * u` is primitive, and then `y * g` is primitive exactly for `g` in the coset of `u`.
  have exists_coset (y : Matrix n b F) (hy : HasLeftInv y) : ∃ u : GL b F, ∀ g : GL b F,
      IsPrimitiveMatrix O (y * g.val) ↔ u⁻¹ * g ∈ intGL b O := by
    obtain ⟨u, -, hu⟩ := isValuationPair.exists_isPrimitiveMatrix_mul hy
    refine ⟨u, fun g ↦ ?_⟩
    simpa [y.mul_assoc] using hu.mul_iff.trans (isPrimitiveMatrix_iff_mem_intGL (u⁻¹ * g))
  refine ⟨r, r_mk, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨u, prim_iff⟩ := exists_coset y hy
    have mul_iff (q : GL b F ⧸ intGL b O) : IsPrimitiveMatrix O (y * (r q).val) ↔ q = ↑u := by
      rw [prim_iff, ← QuotientGroup.eq, r_mk, eq_comm]
    simp only [mul_iff, existsUnique_eq]
  · -- Apply `invTransposeGL` to `u⁻¹ * (r q)⁻¹`: the condition says that `r q` lies in the coset
    -- of `invTransposeGL u`.
    obtain ⟨u, prim_iff⟩ := exists_coset y hy
    have mul_inv_iff (q : GL b F ⧸ intGL b O) :
        IsPrimitiveMatrix O (y * (r q).val⁻¹) ↔ q = ↑(invTransposeGL u) := by
      rw [← coe_units_inv, prim_iff, ← invTransposeGL_mem_intGL, map_mul, map_inv, map_inv, r_symm,
        ← QuotientGroup.eq, r_mk, eq_comm]
    simp only [mul_inv_iff, existsUnique_eq]

/-- There are representatives `r q` of the cosets `q` in `GL_b(F)/GL_b(O)` and a linear functional
`ℓ` on the complex functions on `GL_b(F)` such that `ℓ f = ∑ q, f (r q)` when only finitely many of
the values `f (r q)` are nonzero, and, for every `n × b` matrix `y` with a left inverse, exactly one
`q` makes `y * r q` primitive and exactly one makes `y * (r q)⁻¹` primitive. -/
lemma exists_linearMap_eq_sum_and_isCommonCosetRep :
    ∃ (ℓ : (GL b F → ℂ) →ₗ[ℂ] ℂ) (r : GL b F ⧸ intGL b O → GL b F),
      (∀ (t : Finset (GL b F ⧸ intGL b O)) (f : GL b F → ℂ),
        (∀ q : GL b F ⧸ intGL b O, f (r q) ≠ 0 → q ∈ t) → ℓ f = ∑ q ∈ t, f (r q)) ∧
      IsCommonCosetRep n r := by
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_eq_sum (GL b F ⧸ intGL b O)
  obtain ⟨r, hr⟩ := exists_isCommonCosetRep (F := F) (b := b) (n := n)
  exact ⟨ℓ ∘ₗ LinearMap.funLeft ℂ ℂ r, r, fun t f hf ↦ hℓ t (fun q ↦ f (r q)) hf, hr⟩

variable (F b n) in
/-- A linear functional on all functions on `GL b F`, chosen from
`exists_linearMap_eq_sum_and_isCommonCosetRep`. It extends the finite sum of the values at the
representatives `commonCosetRep` (`commonCosetSum_eq_sum`). -/
def commonCosetSum : (GL b F → ℂ) →ₗ[ℂ] ℂ :=
  (exists_linearMap_eq_sum_and_isCommonCosetRep (F := F) (b := b) (n := n)).choose

variable (F b n) in
/-- The representatives of the cosets of `GL b O` in `GL b F` that are chosen from
`exists_linearMap_eq_sum_and_isCommonCosetRep` together with `commonCosetSum`
(`isCommonCosetRep_commonCosetRep`). -/
def commonCosetRep : GL b F ⧸ intGL b O → GL b F :=
  (exists_linearMap_eq_sum_and_isCommonCosetRep (F := F) (b := b) (n := n)).choose_spec.choose

/-- `commonCosetSum f` is the sum of the values of `f` at the representatives, when the nonzero
values are indexed by a finite set `t` of cosets. -/
lemma commonCosetSum_eq_sum (f : GL b F → ℂ) (t : Finset (GL b F ⧸ intGL b O))
    (ht : ∀ q : GL b F ⧸ intGL b O, f (commonCosetRep F b n q) ≠ 0 → q ∈ t) :
    commonCosetSum F b n f = ∑ q ∈ t, f (commonCosetRep F b n q) :=
  (exists_linearMap_eq_sum_and_isCommonCosetRep (n := n)).choose_spec.choose_spec.left t f ht

/-- The chosen matrices `commonCosetRep` represent the cosets of `GL_b(O)` in `GL_b(F)`. For each
`n × b` matrix `y` with a left inverse, exactly one of them, `r`, makes `y * r` primitive, and
exactly one makes `y * r⁻¹` primitive (`IsCommonCosetRep`). -/
lemma isCommonCosetRep_commonCosetRep : IsCommonCosetRep n (commonCosetRep F b n) :=
  exists_linearMap_eq_sum_and_isCommonCosetRep.choose_spec.choose_spec.right

/-- For `y` with a left inverse, exactly one of the chosen coset representatives `r` makes `y * r`
primitive (integral with an integral left inverse). -/
lemma existsUnique_isPrimitiveMatrix_mul_commonCosetRep {y : Matrix n b F} (hy : HasLeftInv y) :
    ∃! q : GL b F ⧸ intGL b O, IsPrimitiveMatrix O (y * (commonCosetRep F b n q).val) :=
  isCommonCosetRep_commonCosetRep.existsUnique_mul y hy

/-- For `y` with a left inverse (`HasLeftInv y`), exactly one coset `q` of `GL b O` in `GL b F`
makes `y * (commonCosetRep F b n q)⁻¹` primitive (entries in `O`, with a left inverse that has
entries in `O`). -/
lemma existsUnique_isPrimitiveMatrix_mul_inv_commonCosetRep {y : Matrix n b F} (hy : HasLeftInv y) :
    ∃! q : GL b F ⧸ intGL b O, IsPrimitiveMatrix O (y * (commonCosetRep F b n q).val⁻¹) :=
  isCommonCosetRep_commonCosetRep.existsUnique_mul_inv y hy

/-- For a character `χ` of `F` and an `n × b` matrix `y`, the section at `y` is the functional
sending `Ψ` to `commonCosetSum` of `g ↦ χ (det g) * Ψ (y * g)` on `GL b F`, that is, to the sum of
this function over representatives of `GL_b(F)/GL_b(O)` when the sum is finite
(`localSection_eq_sum`). -/
def localSection (χ : MulChar F ℂ) (y : Matrix n b F) : (Matrix n b F → ℂ) →ₗ[ℂ] ℂ :=
  commonCosetSum F b n ∘ₗ LinearMap.mulLeft ℂ (fun g : GL b F ↦ χ g.val.det) ∘ₗ
    LinearMap.funLeft ℂ ℂ fun g : GL b F ↦ y * g.val

/-- The section of `Ψ` at `y` is the sum of `χ (det r) * Ψ (y * r)` over the chosen matrices `r`
indexed by `GL_b(F)/GL_b(O)` (`commonCosetRep`), when the indices with `Ψ (y * r) ≠ 0` lie in a
finite set `t`. -/
lemma localSection_eq_sum (χ : MulChar F ℂ) (y : Matrix n b F) (Ψ : Matrix n b F → ℂ)
    (t : Finset (GL b F ⧸ intGL b O))
    (ht : ∀ q : GL b F ⧸ intGL b O, Ψ (y * (commonCosetRep F b n q).val) ≠ 0 → q ∈ t) :
    localSection χ y Ψ =
      ∑ q ∈ t, χ (commonCosetRep F b n q).val.det * Ψ (y * (commonCosetRep F b n q).val) :=
  commonCosetSum_eq_sum (fun g : GL b F ↦ χ g.val.det * Ψ (y * g.val)) t fun q hq ↦
    ht q (right_ne_zero_of_mul hq)

/-- Same-section pairs (compare matched functions, `AreMatched`): pairs `(Φ, Ψ)` of
Schwartz–Bruhat functions, on the matrices `x` such that `xᵀ` has a left inverse and on the matrices
with a left inverse, such that for every `k` the section of `y ↦ Φ yᵀ` at `(invLastRows e k)ᵀ` is
`χ (det k)` times the section of `Ψ` at `firstCols e k` (`mem_sameSectionPairs_iff`). -/
def sameSectionPairs (χ : MulChar F ℂ) (e : b ⊕ a ≃ n) :
    Submodule ℂ ((Matrix a n F → ℂ) × (Matrix n b F → ℂ)) :=
  Submodule.prod (schwartzBruhat {x : Matrix a n F | HasLeftInv xᵀ})
      (schwartzBruhat {y : Matrix n b F | HasLeftInv y}) ⊓
    (LinearMap.pi fun k : GL n F ↦
      (localSection χ (invLastRows e k)ᵀ ∘ₗ LinearMap.funLeft ℂ ℂ transpose).coprod
        (-(χ k.val.det • localSection χ (firstCols e k)))).ker

/-- `(Φ, Ψ)` is a same-section pair if and only if both functions are locally constant with compact
support, `Φ` in the `x` such that `xᵀ` has a left inverse and `Ψ` in the `y` with a left inverse,
and for each `k` the coset sum `localSection` of `y ↦ Φ yᵀ` at the transposed last rows of `k⁻¹` is
`χ (det k)` times that of `Ψ` at the first columns of `k`. -/
lemma mem_sameSectionPairs_iff {χ : MulChar F ℂ} {e : b ⊕ a ≃ n} {Φ : Matrix a n F → ℂ}
    {Ψ : Matrix n b F → ℂ} :
    (Φ, Ψ) ∈ sameSectionPairs χ e ↔
      Φ ∈ schwartzBruhat {x : Matrix a n F | HasLeftInv xᵀ} ∧
      Ψ ∈ schwartzBruhat {y : Matrix n b F | HasLeftInv y} ∧
      ∀ k : GL n F, localSection χ (invLastRows e k)ᵀ (fun y : Matrix n a F ↦ Φ yᵀ) =
        χ k.val.det * localSection χ (firstCols e k) Ψ := by
  simp [sameSectionPairs, LinearMap.ker_pi, add_neg_eq_zero, LinearMap.funLeft, Function.comp_def,
    and_assoc]

omit [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] in
/-- Multiplying the columns `b` of `k` on the left by `g` gives the columns `b` of `g * k`. -/
lemma mul_firstCols (e : b ⊕ a ≃ n) (g k : GL n F) :
    g.val * firstCols e k = firstCols e (g * k) := rfl

/-- Translation by `g` in `GL n F` preserves the same-section pairs of a character `χ` of `F` and a
splitting `e` of the indices: if `(Φ, Ψ)` is one, then so is
`(x ↦ χ (det g) * Φ (x * g), y ↦ Ψ (g⁻¹ * y))`. -/
lemma sameSectionPairs.translate_mem (χ : MulChar F ℂ) (e : b ⊕ a ≃ n)
    {Φ : Matrix a n F → ℂ} {Ψ : Matrix n b F → ℂ}
    (h_pair : (Φ, Ψ) ∈ sameSectionPairs χ e) (g : GL n F) :
    (χ g.val.det • fun x : Matrix a n F ↦ Φ (x * g.val),
      fun y : Matrix n b F ↦ Ψ (g⁻¹.val * y)) ∈ sameSectionPairs χ e := by
  obtain ⟨hΦ, hΨ, h_match⟩ := mem_sameSectionPairs_iff.1 h_pair
  refine mem_sameSectionPairs_iff.2 ⟨Submodule.smul_mem _ _ ?_, ?_, fun k ↦ ?_⟩
  · -- If `L` is a left inverse of `xᵀ`, then `L gᵀ` is one of `(x g⁻¹)ᵀ`.
    exact schwartzBruhat.comp hΦ (fun x ↦ x * g⁻¹.val) (fun x ↦ by simp) fun x ⟨L, hL⟩ ↦
      ⟨L * g.valᵀ, by simpa [← transpose_mul, Matrix.mul_assoc] using hL⟩
  · -- If `L` is a left inverse of `y`, then `L g⁻¹` is one of `g y`.
    exact schwartzBruhat.comp hΨ (fun y ↦ g.val * y) (fun y ↦ by simp) fun y ⟨L, hL⟩ ↦
      ⟨L * g⁻¹.val, by simpa [Matrix.mul_assoc] using hL⟩
  · -- The matching identity at `k` is `χ (det g)` times that of `(Φ, Ψ)` at `g⁻¹ k`.
    have h_det : χ g.val.det * χ (g⁻¹ * k).val.det = χ k.val.det := by
      simp [← map_mul, ← det_mul]
    calc localSection χ (invLastRows e k)ᵀ (χ g.val.det • fun y ↦ Φ (yᵀ * g.val))
      _ = χ g.val.det * localSection χ (invLastRows e (g⁻¹ * k))ᵀ (fun y ↦ Φ yᵀ) := by
        simp [invLastRows, localSection, Pi.mul_def, Matrix.mul_assoc]
      _ = χ k.val.det * localSection χ (firstCols e (g⁻¹ * k)) Ψ := by
        rw [h_match, ← mul_assoc, h_det]
      _ = χ k.val.det * localSection χ (firstCols e k) fun y ↦ Ψ (g⁻¹.val * y) := by
        simp [← mul_firstCols, localSection, Pi.mul_def, Matrix.mul_assoc]

/-- Let `y` have a left inverse. There is `g` in `GL b F` such that `y * g` is primitive and, for
every `Ψ` that vanishes off the primitive matrices, the section of `Ψ` at `y` is the one term
`χ (det g) * Ψ (y * g)`. -/
lemma exists_isPrimitiveMatrix_localSection_eq (χ : MulChar F ℂ) (y : Matrix n b F)
    (hy : HasLeftInv y) :
    ∃ g : GL b F, IsPrimitiveMatrix O (y * g.val) ∧
      ∀ Ψ : Matrix n b F → ℂ, (∀ x : Matrix n b F, Ψ x ≠ 0 → IsPrimitiveMatrix O x) →
        localSection χ y Ψ = χ g.val.det * Ψ (y * g.val) := by
  -- Exactly one representative `r` makes `y * r` primitive, and only it counts in the sum.
  obtain ⟨q, hq, hq_unique⟩ := existsUnique_isPrimitiveMatrix_mul_commonCosetRep (n := n) hy
  refine ⟨commonCosetRep F b n q, hq, fun Ψ hΨ ↦ ?_⟩
  simpa using localSection_eq_sum χ y Ψ {q} fun p hp ↦ by simp [hq_unique p (hΨ _ hp)]

/-- In a semilocal field with ring of integers `O` and uniformiser `ϖ`, the element `1 - ϖ t` is a
unit of `O` for every `t` in `O`. -/
lemma isIntegralUnit_one_sub_uniformizer_mul {t : F} (ht : t ∈ O) :
    IsIntegralUnit (1 - (ϖ : Fˣ) * t) := by
  -- With `x = ϖ t`, the multiples of `1 - x` by `O` form a compact set. It contains the
  -- `1 - x ^ k`, and so their limit `1`.
  set x : F := (ϖ : Fˣ) * t with hx
  have hx_mem : x ∈ O := mul_mem ϖ_mem ht
  have h_closed : IsClosed ((fun s : F ↦ s * (1 - x)) '' (O : Subring F)) :=
    (isCompact_O.image (continuous_mul_const (1 - x))).isClosed
  have h_geom (k : ℕ) : 1 - x ^ k ∈ (fun s : F ↦ s * (1 - x)) '' (O : Subring F) :=
    ⟨∑ i ∈ Finset.range k, x ^ i, sum_mem fun i _ ↦ pow_mem hx_mem i, geom_sum_mul_neg x k⟩
  -- The powers `x ^ k = ϖ ^ k * t ^ k` tend to zero, because `t ^ k` stays in the compact `O`.
  have h_pow : Filter.Tendsto (fun k : ℕ ↦ x ^ k) Filter.atTop (nhds 0) := by
    refine Filter.tendsto_def.2 fun U hU ↦ ?_
    have h_tube : ∀ᶠ c : F in nhds 0, ∀ u ∈ (O : Subring F), c * u ∈ U :=
      isCompact_O.eventually_forall_of_forall_eventually fun u _ ↦
        (continuous_mul.tendsto' (0, u) 0 (zero_mul u)).eventually_mem hU
    filter_upwards [isTopologicallyNilpotent_ϖ.eventually h_tube] with k hk
    simpa [hx, mul_pow] using hk (t ^ k) (pow_mem ht k)
  have h_lim : Filter.Tendsto (fun k : ℕ ↦ 1 - x ^ k) Filter.atTop (nhds 1) := by
    simpa using h_pow.const_sub 1
  exact ⟨sub_mem (one_mem O) hx_mem, h_closed.mem_of_tendsto h_lim (.of_forall h_geom)⟩

/-- The units of the ring of integers `O` of a semilocal field `F` form an open subset of `F`. -/
lemma isOpen_setOf_isIntegralUnit : IsOpen {x : F | IsIntegralUnit x} := by
  -- If `s * x = 1`, then `s * z` lies in `1 - ϖ O` for integral `z` near `x`.
  refine isOpen_iff_mem_nhds.2 fun x ⟨x_int, s, s_int, hs⟩ ↦ ?_
  let τ (z : F) : F := (ϖ⁻¹ : Fˣ) * (1 - s * z)
  have hτ : τ ⁻¹' (O : Subring F) ∈ nhds x :=
    (isOpen_O.preimage (by fun_prop)).mem_nhds (by simp [τ, hs])
  filter_upwards [isOpen_O.mem_nhds x_int, hτ] with z z_int hz
  obtain ⟨-, w, w_int, hw⟩ : IsIntegralUnit (s * z) := by
    simpa [τ] using isIntegralUnit_one_sub_uniformizer_mul hz
  exact ⟨z_int, w * s, mul_mem w_int s_int, by rwa [mul_assoc]⟩

omit [DecidableEq n] in
/-- The primitive `n × a` matrices over a semilocal field (entries in the ring of integers `O`, with
a left inverse over `O`) form a closed and open set. -/
lemma isClopen_setOf_isPrimitiveMatrix : IsClopen {y : Matrix n a F | IsPrimitiveMatrix O y} := by
  constructor
  · -- The set is the projection of the compact set of integral pairs `(y, L)` with `L * y = 1`.
    let K : Set (Matrix n a F × Matrix a n F) :=
      {y | IsIntMatrix O y} ×ˢ {L | IsIntMatrix O L} ∩ {p | p.2 * p.1 = 1}
    have hK : IsCompact K := (isCompact_O.matrix.prod isCompact_O.matrix).inter_right
      (isClosed_eq (by fun_prop) (by fun_prop))
    have h_image : {y : Matrix n a F | IsPrimitiveMatrix O y} = Prod.fst '' K :=
      Set.ext fun y ↦ by simp [K, IsPrimitiveMatrix, and_assoc]
    simpa only [h_image] using (hK.image continuous_fst).isClosed
  · -- If `L * y = 1`, then for integral `z` near `y` the determinant of `L * z` is a unit of `O`.
    refine isOpen_iff_mem_nhds.2 fun y ⟨y_int, L, L_int, hL⟩ ↦ ?_
    have h_int : IsOpen {z : Matrix n a F | IsIntMatrix O z} := isOpen_O.matrix
    have h_det : IsOpen {z : Matrix n a F | IsIntegralUnit (L * z).det} :=
      isOpen_setOf_isIntegralUnit.preimage (by fun_prop)
    filter_upwards [h_int.mem_nhds y_int, h_det.mem_nhds (by simp [hL])] with z z_int hz
    obtain ⟨-, L', L'_int, hL'⟩ : IsPrimitiveMatrix O (L * z) :=
      isPrimitiveMatrix_iff_int_and_unit_det.2 ⟨L_int.mul z_int, hz⟩
    exact ⟨z_int, L' * L, L'_int.mul L_int, by rwa [L'.mul_assoc]⟩

/-- A matrix `x` consists of the rows `a` of `k⁻¹` (`invLastRows`) for some `k` in `GL n O` exactly
when `xᵀ` is primitive (integral, with an integral left inverse). -/
lemma exists_eq_invLastRows_iff_isPrimitiveMatrix (e : b ⊕ a ≃ n) (x : Matrix a n F) :
    (∃ k ∈ intGL n O, x = invLastRows e k) ↔ IsPrimitiveMatrix O xᵀ :=
  (exists_invLastRows_iff_transpose e).trans (isValuationPair.exists_firstCols_iff _)

/-- Let `Φ` be locally constant with compact support in the `x` such that `xᵀ` has a left inverse.
There is a finite set `t` of cosets `q` in `GL_a(F)/GL_a(O)` such that each `x` in the support has
`xᵀ * r⁻¹` primitive for the chosen representative `r = commonCosetRep F a n q` of some `q` in
`t`. -/
lemma exists_finset_isPrimitiveMatrix_mul_inv_commonCosetRep {Φ : Matrix a n F → ℂ}
    (hΦ : Φ ∈ schwartzBruhat {x : Matrix a n F | HasLeftInv xᵀ}) :
    ∃ t : Finset (GL a F ⧸ intGL a O), ∀ x : Matrix a n F, Φ x ≠ 0 →
      ∃ q ∈ t, IsPrimitiveMatrix O (xᵀ * (commonCosetRep F a n q).val⁻¹) := by
  obtain ⟨hΦ_const, hΦ_compact, hΦ_supp⟩ := hΦ
  let U (q : GL a F ⧸ intGL a O) : Set (Matrix a n F) :=
    {x | IsPrimitiveMatrix O (xᵀ * (commonCosetRep F a n q).val⁻¹)}
  have h_compact : IsCompact Φ.support :=
    hΦ_compact.of_isClosed_subset (hΦ_const {0}).isClosed_compl (subset_tsupport Φ)
  obtain ⟨t, ht⟩ := h_compact.elim_finite_subcover U
    (fun q ↦ isClopen_setOf_isPrimitiveMatrix.isOpen.preimage (by fun_prop))
    fun x hx ↦ Set.mem_iUnion.2
      (existsUnique_isPrimitiveMatrix_mul_inv_commonCosetRep (hΦ_supp hx)).exists
  exact ⟨t, fun x hx ↦ by simpa [U] using ht hx⟩

/-- Let `χ` be a character of `F`, and let `Λ` be a linear map on functions of `a × n` matrices with
`χ (det g) • Λ (x ↦ Φ (g * x)) = Λ Φ` for all `g` in `GL a F` and all locally constant `Φ` with
compact support in the `x` such that `xᵀ` has a left inverse. Then on same-section pairs `(Φ, Ψ)`
the value `Λ Φ` is a linear function `T` of `Ψ`. -/
lemma sameSectionPairs.exists_linear_factor (χ : MulChar F ℂ) (e : b ⊕ a ≃ n) {X : Type*}
    (Λ : (Matrix a n F → ℂ) →ₗ[ℂ] X → ℂ)
    (hΛ : ∀ g : GL a F, ∀ Φ ∈ schwartzBruhat {x : Matrix a n F | HasLeftInv xᵀ},
      χ g.val.det • Λ (fun x : Matrix a n F ↦ Φ (g.val * x)) = Λ Φ) :
    ∃ T : (Matrix n b F → ℂ) →ₗ[ℂ] X → ℂ, ∀ (Φ : Matrix a n F → ℂ) (Ψ : Matrix n b F → ℂ),
      (Φ, Ψ) ∈ sameSectionPairs χ e → T Ψ = Λ Φ := by
  classical
  -- For primitive `xᵀ` write `x = invLastRows e (k x)`; let `T Ψ` be `Λ` of the function on such
  -- `x` read from the sections of `Ψ`. For a same-section pair, cut `Φ` into finitely many pieces,
  -- by the coset `q` that makes `xᵀ (r q)⁻¹` primitive, and move each piece to primitive `xᵀ` by
  -- `hΛ`.
  have exists_rows (x : Matrix a n F) (hx : IsPrimitiveMatrix O xᵀ) :
      ∃ k ∈ intGL n O, x = invLastRows e k :=
    (exists_eq_invLastRows_iff_isPrimitiveMatrix e x).2 hx
  choose! k _ hk using exists_rows
  let recover : (Matrix n b F → ℂ) →ₗ[ℂ] Matrix a n F → ℂ := LinearMap.pi fun x ↦
    if IsPrimitiveMatrix O xᵀ then χ (k x).det • localSection χ (firstCols e (k x)) else 0
  refine ⟨Λ ∘ₗ recover, fun Φ Ψ h_pair ↦ ?_⟩
  obtain ⟨hΦ, -, h_match⟩ := mem_sameSectionPairs_iff.1 h_pair
  have ⟨hΦ_const, hΦ_compact, hΦ_supp⟩ := hΦ
  let r : GL a F ⧸ intGL a O → GL a F := commonCosetRep F a n
  let piece (q : GL a F ⧸ intGL a O) (x : Matrix a n F) : ℂ :=
    if IsPrimitiveMatrix O (xᵀ * (r q).val⁻¹) then Φ x else 0
  have piece_mem (q : GL a F ⧸ intGL a O) :
      piece q ∈ schwartzBruhat {x : Matrix a n F | HasLeftInv xᵀ} := by
    have h_const : IsLocallyConstant (piece q) :=
      (LocallyConstant.indicator ⟨Φ, hΦ_const⟩ <| isClopen_setOf_isPrimitiveMatrix.preimage
        (f := fun x : Matrix a n F ↦ xᵀ * (r q).val⁻¹) (by fun_prop)).isLocallyConstant
    have h_support : (piece q).support ⊆ Φ.support := by simp [piece]
    exact ⟨h_const, hΦ_compact.mono h_support, h_support.trans hΦ_supp⟩
  have h_coset (x : Matrix a n F) (hx : Φ x ≠ 0) :
      ∃! q : GL a F ⧸ intGL a O, IsPrimitiveMatrix O (xᵀ * (r q).val⁻¹) :=
    existsUnique_isPrimitiveMatrix_mul_inv_commonCosetRep (hΦ_supp hx)
  obtain ⟨t, ht⟩ := exists_finset_isPrimitiveMatrix_mul_inv_commonCosetRep hΦ
  have h_pieces : Φ = ∑ q ∈ t, piece q := by
    ext x
    by_cases hx : Φ x = 0
    · simp [piece, hx]
    obtain ⟨q, hq, h_prim⟩ := ht x hx
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem q hq
      fun q' _ hq' ↦ ite_eq_right fun h ↦ hq' ((h_coset x hx).unique h h_prim)]
    simp [r, h_prim]
  -- The section of `Φ` at a primitive `xᵀ` is a sum over the same cosets.
  have h_section (x : Matrix a n F) (hx : IsPrimitiveMatrix O xᵀ) :
      localSection χ xᵀ (fun y ↦ Φ yᵀ) = ∑ q ∈ t, χ (r q).val.det * Φ ((r q).valᵀ * x) := by
    rw [localSection_eq_sum χ xᵀ (fun y ↦ Φ yᵀ) t fun q h_ne ↦ ?_]
    · simp only [r, transpose_mul, transpose_transpose]
    · obtain ⟨q', hq', h_prim⟩ := ht _ h_ne
      rwa [(h_coset _ h_ne).unique (y₁ := q) (by simpa [r] using hx) h_prim]
  -- The recovered function is the sum of the pieces, each moved to primitive `xᵀ` and weighted by
  -- `χ (det (r q))`: `moved q x` is `Φ ((r q)ᵀ * x)` if `xᵀ` is primitive, and `0` otherwise.
  let moved (q : GL a F ⧸ intGL a O) (x : Matrix a n F) : ℂ := piece q ((r q).valᵀ * x)
  have h_recover : recover Ψ = ∑ q ∈ t, χ (transposeGL (r q)).val.det • moved q := by
    ext x
    by_cases hx : IsPrimitiveMatrix O xᵀ
    · calc recover Ψ x
        _ = χ (k x).val.det * localSection χ (firstCols e (k x)) Ψ := by simp [recover, hx]
        _ = localSection χ xᵀ (fun y ↦ Φ yᵀ) := by rw [← h_match, ← hk x hx]
        _ = (∑ q ∈ t, χ (transposeGL (r q)).val.det • moved q) x := by
          simp [h_section x hx, moved, piece, hx]
    · simp [recover, moved, piece, hx]
  calc Λ (recover Ψ)
    _ = ∑ q ∈ t, χ (transposeGL (r q)).val.det • Λ (moved q) := by simp [h_recover]
    _ = ∑ q ∈ t, Λ (piece q) := Finset.sum_congr rfl fun q _ ↦ hΛ _ _ (piece_mem q)
    _ = Λ Φ := by rw [← map_sum, ← h_pieces]

end New

/-! ## Matched functions as same-section pairs -/

namespace New.AreMatched

open Matrix SemilocalField schwartzBruhat

/-- Let `Φ` and `Ψ` be matched for `χ` over the subring `O` (`AreMatched`): they vanish off the
matrices `invLastRows e k` and `firstCols e k` respectively, and `Φ (invLastRows e k) = χ (det k) *
Ψ (firstCols e k)` for `k` in `intGL n O`. Let `i` be in `intGL n O` and `j` in `GL n R`. Suppose
`invLastRows e j = invLastRows e i`. Suppose also that `firstCols e j`, the columns of `j` in the
block `b`, is primitive. Then `Φ (invLastRows e j) = χ (det j) * Ψ (firstCols e j)`. -/
lemma apply_invLastRows_eq_of_isPrimitiveMatrix {R a b n : Type} [CommRing R] [Fintype a]
    [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n] {O : Subring R} {e : b ⊕ a ≃ n}
    {χ : MulChar R ℂ} {Φ : Matrix a n R → ℂ} {Ψ : Matrix n b R → ℂ} (hΦΨ : AreMatched O e χ Φ Ψ)
    {i j : GL n R} (hi : i ∈ intGL n O) (h_rows : invLastRows e j = invLastRows e i)
    (hj_prim : IsPrimitiveMatrix O (firstCols e j)) :
    Φ (invLastRows e j) = χ j.val.det * Ψ (firstCols e j) := by
  classical
  -- Both blocks of columns span the kernel of the common rows, so they differ by some `g`.
  have h_span {k l : GL n R} (hkl : invLastRows e l = invLastRows e k) :
      firstCols e l * (invFirstRows e l * firstCols e k) = firstCols e k :=
    firstCols_mul_invFirstRows_mul e l (by rw [hkl, invLastRows_mul_firstCols])
  have h_inv {k l : GL n R} (hkl : invLastRows e l = invLastRows e k) :
      invFirstRows e k * firstCols e l * (invFirstRows e l * firstCols e k) = 1 := by
    rw [Matrix.mul_assoc, h_span hkl, invFirstRows_mul_firstCols]
  let g : GL b R := ⟨invFirstRows e j * firstCols e i, invFirstRows e i * firstCols e j,
    h_inv h_rows.symm, h_inv h_rows⟩
  have h_cols : firstCols e j * g.val = firstCols e i := h_span h_rows
  -- `g` is integral, since it carries primitive columns to primitive columns.
  have hg : g ∈ intGL b O := by
    rw [← isPrimitiveMatrix_iff_mem_intGL, ← hj_prim.mul_iff, h_cols]
    exact isPrimitiveMatrix_firstCols e hi
  -- By `det_fromRows_invLastRows`, the determinant of the rows `invFirstRows e j` stacked on the
  -- common rows times `det j` is `1`, and times `det i` is `det g`.
  have h_det : i.val.det = j.val.det * g.val.det := by
    let s : Matrix n n R := ((invFirstRows e j).fromRows (invLastRows e i)).submatrix e.symm id
    have h_j : s.det * j.val.det = 1 := by
      simp only [s, ← h_rows, det_fromRows_invLastRows, invFirstRows_mul_firstCols, det_one]
    have h_i : s.det * i.val.det = g.val.det := det_fromRows_invLastRows e i (invFirstRows e j)
    rw [← h_i, ← mul_assoc, mul_comm j.val.det, h_j, one_mul]
  calc Φ (invLastRows e j)
    _ = χ j.val.det * (Ψ (firstCols e j * g.val) * χ g.val.det) := by
      rw [h_rows, hΦΨ.apply_eq i hi, h_cols, h_det, map_mul, mul_right_comm, mul_assoc]
    _ = χ j.val.det * Ψ (firstCols e j) := by rw [hΦΨ.right_mul g hg]

variable {a b n : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n]
  [DecidableEq n] {F : Type} [SemilocalField F] {χ : MulChar F ℂ} {e : b ⊕ a ≃ n}
  {Φ : Matrix a n F → ℂ} {Ψ : Matrix n b F → ℂ}

/-- If `Φ` and `Ψ` are matched functions over the ring of integers `O` of `F` (`AreMatched`), then
`y ↦ Φ yᵀ` vanishes off the primitive matrices (integral, with an integral left inverse). -/
lemma isPrimitiveMatrix_of_apply_transpose_ne_zero (hΦΨ : AreMatched O e χ Φ Ψ) (y : Matrix n a F)
    (hy : Φ yᵀ ≠ 0) : IsPrimitiveMatrix O y :=
  (exists_eq_invLastRows_iff_isPrimitiveMatrix e yᵀ).1 (hΦΨ.supp_left yᵀ hy)

/-- Let `F` be a semilocal field with ring of integers `O` (`SemilocalField.O`), and `χ` a tame
character of `F`. Let `e : b ⊕ a ≃ n` mark `b` as the first and `a` as the last indices. Let `Φ` and
`Ψ` be matched functions over `O` (`AreMatched`): they vanish off the rows `a` of `k⁻¹`
(`invLastRows e k`) and off the columns `b` of `k` (`firstCols e k`), for `k` in `GL n O`, and `Φ
(invLastRows e k) = χ (det k) * Ψ (firstCols e k)`. If `Ψ` is locally constant, so is `y ↦ Φ yᵀ`. -/
lemma isLocallyConstant_comp_transpose (hχ : TameLocalChar χ) (hΦΨ : AreMatched O e χ Φ Ψ)
    (hΨ : IsLocallyConstant Ψ) : IsLocallyConstant fun y : Matrix n a F ↦ Φ yᵀ := by
  -- The function vanishes off the primitive matrices. These form an open set, the image of the
  -- compact `intGL n O` under `k ↦ (invLastRows e k)ᵀ`, and the pullback of the function to
  -- `intGL n O` is the locally constant `G`.
  intro s
  let G : GL n F → ℂ := fun k ↦ Ψ (firstCols e k) / invOnUnits χ k.val.det
  have hG : IsLocallyConstant G := (hΨ.comp_continuous (by fun_prop)).div
    (hχ.isLocallyConstant_invOnUnits.comp_continuous Units.continuous_val.matrix_det)
  have hΦG (k : GL n F) (hk : k ∈ intGL n O) : Φ (invLastRows e k) = G k := by
    obtain ⟨-, h_unit⟩ :=
      isPrimitiveMatrix_iff_int_and_unit_det.1 ((isPrimitiveMatrix_iff_mem_intGL k).2 hk)
    have h_inv : invOnUnits χ k.val.det = (χ k.val.det)⁻¹ := by rw [invOnUnits, ite_eq_left h_unit]
    simp only [G, h_inv, hΦΨ.apply_eq k hk, div_inv_eq_mul, mul_comm]
  -- The preimage of `s` is the open set `U` less the closed set `C` of primitive matrices at which
  -- the value lies outside `s`.
  let U : Set (Matrix n a F) := {y | IsPrimitiveMatrix O y} ∪ (fun _ ↦ (0 : ℂ)) ⁻¹' s
  let C : Set (Matrix n a F) := (fun k ↦ (invLastRows e k)ᵀ) '' ({k | k ∈ intGL n O} \ G ⁻¹' s)
  have hU : IsOpen U := isClopen_setOf_isPrimitiveMatrix.isOpen.union (IsLocallyConstant.zero s)
  have h_compact : IsCompact ({k : GL n F | k ∈ intGL n O} \ G ⁻¹' s) :=
    (isCompact_intGL isCompact_O).diff (hG s)
  have hC : IsClosed C := (h_compact.image_of_continuous fun k ↦ (invLastRows e k)ᵀ).isClosed
  have mem_C (y : Matrix n a F) : y ∈ C ↔ IsPrimitiveMatrix O y ∧ Φ yᵀ ∉ s := by
    constructor
    · rintro ⟨k, ⟨hk, hks⟩, rfl⟩
      refine ⟨(exists_eq_invLastRows_iff_isPrimitiveMatrix e _).1 ⟨k, hk, rfl⟩, ?_⟩
      rwa [transpose_transpose, hΦG k hk]
    · rintro ⟨hy, hys⟩
      obtain ⟨k, hk, hyk⟩ : ∃ k ∈ intGL n O, yᵀ = invLastRows e k :=
        (exists_eq_invLastRows_iff_isPrimitiveMatrix e yᵀ).2 hy
      refine ⟨k, ⟨hk, ?_⟩, by simp only [← hyk, transpose_transpose]⟩
      rwa [hyk, hΦG k hk] at hys
  have h_preimage : (fun y : Matrix n a F ↦ Φ yᵀ) ⁻¹' s = U \ C := by
    ext y
    by_cases hy : IsPrimitiveMatrix O y
    · simp [U, mem_C, hy]
    · have h_zero : Φ yᵀ = 0 :=
        not_not.1 (mt (hΦΨ.isPrimitiveMatrix_of_apply_transpose_ne_zero y) hy)
      simp [U, mem_C, hy, h_zero]
  simpa only [h_preimage] using hU.sdiff hC

/-- Let `F` be a semilocal field with ring of integers `O` (`SemilocalField.O`) and `χ` a tame
character of `F`. Let `Φ`, on `a × n` matrices, and a locally constant `Ψ`, on `n × b` matrices, be
matched functions over `O`. Then `(Φ, Ψ)` is a same-section pair (`sameSectionPairs`): both
functions are Schwartz–Bruhat, and for every `k` in `GL n F` the coset sum `localSection` of
`y ↦ Φ yᵀ` at `(invLastRows e k)ᵀ` is `χ (det k)` times that of `Ψ` at `firstCols e k`. -/
lemma mem_sameSectionPairs (hχ : TameLocalChar χ) (hΦΨ : AreMatched (O : Subring F) e χ Φ Ψ)
    (hΨ : IsLocallyConstant Ψ) : (Φ, Ψ) ∈ sameSectionPairs χ e := by
  -- Both functions are locally constant and vanish off the primitive matrices.
  have hΦ_prim : ∀ y : Matrix n a F, Φ yᵀ ≠ 0 → IsPrimitiveMatrix O y :=
    hΦΨ.isPrimitiveMatrix_of_apply_transpose_ne_zero
  have hΨ_prim (y : Matrix n b F) (hy : Ψ y ≠ 0) : IsPrimitiveMatrix O y :=
    (isValuationPair.exists_firstCols_iff e).1 (hΦΨ.supp_right y hy)
  refine mem_sameSectionPairs_iff.2 ⟨(mem_of_support_isPrimitiveMatrix
    (hΦΨ.isLocallyConstant_comp_transpose hχ hΨ) hΦ_prim).transpose_mem_schwartzBruhat,
    mem_of_support_isPrimitiveMatrix hΨ hΨ_prim, fun k ↦ ?_⟩
  -- Each section is one value (`exists_isPrimitiveMatrix_localSection_eq`), at the primitive
  -- matrices `(invLastRows e k)ᵀ * g` and `firstCols e k * u`. These are the blocks (the first
  -- transposed) of one `j ∈ GL_n(F)` with `det j * det g = det k * det u`, and the rows
  -- `invLastRows e j` are also those of an integral `i`.
  obtain ⟨g, hg, section_left⟩ := exists_isPrimitiveMatrix_localSection_eq χ (invLastRows e k)ᵀ
    (hasLeftInv_invLastRows_transpose e k)
  obtain ⟨u, hu, section_right⟩ := exists_isPrimitiveMatrix_localSection_eq χ (firstCols e k)
    ⟨invFirstRows e k, invFirstRows_mul_firstCols e k⟩
  -- Over the subring `⊤` every invertible matrix is integral.
  obtain ⟨j, -, hj_cols, hj_rows, hj_det⟩ : ∃ j ∈ intGL n (⊤ : Subring F),
      firstCols e j = firstCols e k * u.val ∧
      invLastRows e j = (transposeGL g).val * invLastRows e k ∧
      j.val.det * (transposeGL g).val.det = k.val.det * u.val.det :=
    exists_firstCols_eq_mul e k ⊤ u (by simp [mem_intGL]) (transposeGL g) (by simp [mem_intGL])
      (by simp [mem_intGL])
  have hj_rowsT : (invLastRows e j)ᵀ = (invLastRows e k)ᵀ * g.val := by simp [hj_rows]
  obtain ⟨i, hi, hji⟩ :=
    (exists_eq_invLastRows_iff_isPrimitiveMatrix e (invLastRows e j)).2 (by rwa [hj_rowsT])
  calc localSection χ (invLastRows e k)ᵀ (fun y ↦ Φ yᵀ)
    _ = χ g.val.det * Φ (invLastRows e j) := by
      rw [section_left _ hΦ_prim, ← hj_rowsT, transpose_transpose]
    _ = χ (j.val.det * (transposeGL g).val.det) * Ψ (firstCols e j) := by
      simp [hΦΨ.apply_invLastRows_eq_of_isPrimitiveMatrix hi hji (by rwa [hj_cols]), mul_assoc,
        mul_left_comm]
    _ = χ k.val.det * localSection χ (firstCols e k) Ψ := by
      rw [section_right Ψ hΨ_prim, hj_det, hj_cols, map_mul, mul_assoc]

end New.AreMatched

end

end GrhPort3

-- New.Determinant.Exchange.EquivariantDifference
section GrhPort4

/-!
# The difference in the exchange identity as an equivariant lift

This file is a step towards the identity between theta integrals over `U(V)` and `U(V')`, where
`rk W = rk V + rk V'`. The identity is taken for matched functions `Φ`, `Ψ` at the ramified places
of the tame character `𝔠`. This file defines the small side `New.Exchange.thetaSmall`. It proves
how `thetaLarge` and `thetaSmall` change under translation at the ramified places, and that both
are invariant under the integral points of `U(W)` that are trivial there. From this it shows that
the difference of the two sides is an equivariant lift.

## Main definitions and results

* `New.Exchange.thetaSmall`: the theta integral for `V'` of the datum `Ψ`.
* `New.Exchange.exists_isEquivariantLift_eq_thetaLarge_sub_smul`: the difference
  `thetaLarge Φ - c • thetaSmall Ψ` is a linear map of `Ψ` alone, on a `GL_n`-stable space, and is
  equivariant (`New.Exchange.IsEquivariantLift`).

Notions from other files:
* `thetaIntegral S T α β f`: the integral over `[U(T)]` of the theta kernel of the datum `f`.
* `thetaLarge W V 𝔠 v Φ`: the theta integral over `[U(V)]` of the datum `v ⊗ Φ`.
* `localChar P ξ k`: the character `t ↦ ξ t * |t| ^ (k / 2)` of the completions at `P`.
* `sameSectionPairs χ σ`: pairs `(Φ, Ψ)` of Schwartz–Bruhat functions on `a × n` and `n × b`
  matrices, `σ : b ⊕ a ≃ n`, whose values of `localSection χ` at the blocks of `k` differ by
  `χ (det k)`.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work.
-/

namespace New.Exchange

open RingHom Matrix Pi WeilData SemilocalField Fintype SplitTameChar GeneralLinearGroup

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n a b : Type} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {s : n → ℤˣ} {t : a → ℤˣ} {t' : b → ℤˣ} {μ : NumberField.InfinitePlace E → ℤ} (W : Space E n s)
  (V : Space E a t) (V' : Space E b t') (𝔠 : SplitTameChar E μ)

/-- The small side: the theta integral over `U(V)`, as a function on `U(W)`, of the datum with real
part `v` and component `y ↦ Ψ yᵀ`, read in the model at the conjugates of the ramified places of
`𝔠`. The two characters of `U(1)` are `ν υ ^ ⌊rk W / 2⌋` (`rankTwist`) and `υ ^ rk V`, where
`ν = 𝔠.character`. Here `υ` is the splitting character of the Weil data, restricted to the norm-one
ideles (`upsilonU1`). In the exchange identity it is applied to the space `V'`. -/
noncomputable abbrev thetaSmall
    (v : (Fock.isVacuum_realVac (ε := realSigns E (homSigns s t))).Model)
    (Ψ : Matrix n a (LocProd 𝔠.ramifiedPlaces) → ℂ) : G E s → ℂ :=
  thetaIntegral W V (rankTwist 𝔠.character n) (upsilonU1 ^ card a)
    (localDatum W V v (fun y : Matrix a n (LocProd 𝔠.ramifiedPlaces) ↦ Ψ yᵀ) 𝔠.readsAt.star)

/-- Polynomial growth of the theta kernel on `U(W)`, uniform on `U(V)` (`IsTargetBounded`), is kept
when the datum is moved by an element `k` of `U(V)`. -/
lemma IsTargetBounded.pairWeil_one_left {W : Space E n s} {V : Space E a t} {f : 𝒮 (W.hom V)}
    (hf : IsTargetBounded W V f) (α β : AutChar E) (k : G E t) :
    IsTargetBounded W V (pairWeil W V α β (1, k) f) := by
  obtain ⟨B, C, h_bound⟩ := hf
  refine ⟨B, C, fun α' β' g h ↦ ?_⟩
  -- the kernel at `(g, h)` becomes the kernel at `(g, h * k)`, times a scalar of modulus `1`
  have h_norm : ‖pairTheta W V α' β' (pairWeil W V α β (1, k) f) (g, h)‖ =
      ‖pairTheta W V α' β' f (g, h * k)‖ := by
    simp [pairTheta, pairWeil, rep_apply_apply, ← map_mul, Circle.norm_coe]
  exact h_norm.trans_le (h_bound α' β' g (h * k))

/-- The theta integral is homogeneous in the datum. -/
lemma thetaIntegral_smul (α β : AutChar E) (c : ℂ) (f : 𝒮 (W.hom V)) (x : G E s) :
    thetaIntegral W V α β (c • f) x = c * thetaIntegral W V α β f x := by
  simp [thetaIntegral, pairTheta, MeasureTheory.integral_const_mul]

/-- Let `π` be a ring map from the finite adeles of the CM field `E` to `F` that reads the
components at a set `A` of places (`ReadsAt`): `A` is disjoint from its conjugate, `π` has a
continuous additive section onto the `A`-part, and `π x` is integral exactly if `x` is so at `A`.
Let `φ` be Schwartz–Bruhat, vanishing outside some set `U`, and let `g ∈ U(W)`, `h ∈ U(V)` be finite
points supported on `A` and its conjugate. In the Weil representation (`pairWeil`), `(g, h)` moves
the datum of `φ` to that of `x ↦ φ (π h⁻¹ * x * π g)`. Here the datum (`localDatum`) is the vector
`v` of the Fock space `PairFock` at the infinite places, `φ` at `A` and the vacuum elsewhere. The
new datum is multiplied by `χ_W (det h) / χ_V (det g) * |det g| ^ (rk V / 2) / |det h| ^ (rk
W / 2)`. The determinants are taken on `A` (`detOn`) and `|·|` is `ideleAbs`.
`χ_W = α.spaceChar (rk W)` and `χ_V = β.spaceChar (rk V)`. -/
lemma ReadsAt.pairWeil_localDatum_of_mem_supportedOn {F : Type} [SemilocalField F]
    {A : Set (FinPlace E)} {π : 𝔸f E →+* F} (hπ : ReadsAt A π) (α β : AutChar E)
    (v : PairFock E s t) {U : Set (Matrix a n F)} {φ : Matrix a n F → ℂ}
    (hφ : φ ∈ schwartzBruhat U) {g : Gf E n} {h : Gf E a} (hg : g ∈ Gf.supportedOn n A)
    (hh : h ∈ Gf.supportedOn a A) :
    pairWeil W V α β ((1, g), 1, h) (localDatum W V v φ hπ) =
      ((α.spaceChar (card n)).val (detOn A h.val) / (β.spaceChar (card a)).val (detOn A g.val) *
          √(ideleAbs (detOn A g.val)) ^ card a / √(ideleAbs (detOn A h.val)) ^ card n : ℂ) •
        localDatum W V v
        (fun x : Matrix a n F ↦ φ (h⁻¹.val.val.map π * x * g.val.val.map π)) hπ := by
  rw [pairWeil_integrated_fin, pairWeil_schrodingerOp_of_mem_supportedOn hπ.disjoint_star
    (hΨ := hπ.isSchwartzBruhat hφ) hg hh]
  simp

/-- Let `𝔠` be a split tame character: a character `ν = 𝔠.character` of the norm-one ideles, tamely
ramified exactly at a finite set `S = 𝔠.ramifiedPlaces` of places disjoint from its conjugate. Let
`rk W` be even and let `k ∈ U(V)` be finite (`Gf`), supported at `S` and its conjugate, with
component `k_S` at `S`. Consider the datum `localDatum W V v Φ 𝔠.readsAt`: `v` at the infinite
places, the function `Φ` at `S` and the vacuum elsewhere. It lies in the Weil representation
`pairWeil` of `(W, V)` with both characters `ν⁻¹ υ ^ ⌊rk W / 2⌋` (`rankTwist`), `υ` being the
splitting character of the Weil data. Then `k⁻¹` moves it to the same datum with `x ↦ Φ (k_S * x)`
in place of `Φ`, times the value at `det k_S` of `t ↦ ν (t / t̄) |t| ^ (rk W / 2)` (`localChar`).
Here `Φ` is Schwartz–Bruhat on the matrices `x` of full row rank. -/
lemma pairWeil_inv_localDatum (hn : 2 ∣ card n) (v : PairFock E s t)
    {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΦ : Φ ∈ schwartzBruhat {x : Matrix a n (LocProd 𝔠.ramifiedPlaces) | HasLeftInv xᵀ})
    {k : Gf E a} (hk : k ∈ Gf.supportedOn a 𝔠.ramifiedPlaces) :
    pairWeil W V (rankTwist 𝔠.character⁻¹ n) (rankTwist 𝔠.character⁻¹ n) ((1, 1), 1, k⁻¹)
        (localDatum W V v Φ 𝔠.readsAt) =
      localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)
        (atPlaces 𝔠.ramifiedPlaces k).val.det •
        localDatum W V v (fun x ↦ Φ ((atPlaces 𝔠.ramifiedPlaces k).val * x)) 𝔠.readsAt := by
  rw [𝔠.readsAt.pairWeil_localDatum_of_mem_supportedOn W V _ _ v hΦ (one_mem _) (inv_mem hk)]
  simp [spaceChar_rankTwist hn, atPlaces_star]

/-- Let `𝔠` be a split tame character, with character `ν` of the norm-one ideles and finite set `S`
of ramified places. Let `rk W = card b + rk V` (`σ`) be even, and let `χ` be the character
`t ↦ ν (t / t̄) |t| ^ (rk W / 2)` at `S` (`localChar`). Let `(Φ, Ψ)` be a same-section pair for `χ`
and `σ`: both are Schwartz–Bruhat on matrices of full rank, and for each invertible `k` the coset
sum `localSection χ` of `y ↦ Φ yᵀ` at the transposed rows `a` of `k⁻¹` is `χ (det k)` times that of
`Ψ` at the columns `b` of `k`. By `thetaLarge W V 𝔠 v Φ` is meant the function on `U(W)` that
integrates over `[U(V)]` the theta kernel of the datum `v` at the infinite places, `Φ` at `S`, the
vacuum elsewhere, both characters being `ν⁻¹ υ ^ ⌊rk W / 2⌋` for the splitting character `υ` of the
Weil data. Let `g ∈ U(W)` be finite, supported at `S` and its conjugate, with component `g_S` at
`S`. Then `thetaLarge` of `y ↦ χ (det g_S⁻¹) Φ (y g_S⁻¹)` at `x g` is that of `Φ` at `x` divided by
`(υ |·| ^ (1 / 2)) (det g_S) ^ card b`. -/
lemma thetaLarge_translate_mul (σ : b ⊕ a ≃ n) (hn : 2 ∣ card n) (v : PairFock E s t)
    {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ} {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hp : (Φ, Ψ) ∈ sameSectionPairs (localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)) σ)
    {g : Gf E n} (hg : g ∈ Gf.supportedOn n 𝔠.ramifiedPlaces) (x : G E s) :
    thetaLarge W V 𝔠 v
        (localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)
          (atPlaces 𝔠.ramifiedPlaces g⁻¹).val.det •
          fun y : Matrix a n (LocProd 𝔠.ramifiedPlaces) ↦
            Φ (y * (atPlaces 𝔠.ramifiedPlaces g⁻¹).val)) (x * (1, g)) =
      thetaLarge W V 𝔠 v Φ x / localChar 𝔠.ramifiedPlaces υ 1 (atPlaces 𝔠.ramifiedPlaces g).val.det
        ^ card b := by
  obtain ⟨⟨h_sb, -⟩, -⟩ := sameSectionPairs.translate_mem _ σ hp (atPlaces 𝔠.ramifiedPlaces g⁻¹)
  have h_char : (rankTwist 𝔠.character⁻¹ n).spaceChar (card a) = 𝔠.character⁻¹.baseChange * υ ^ card
    b := by
    rw [← spaceChar_rankTwist (n := n) hn]
    simp [AutChar.spaceChar, ← card_congr σ, pow_add, mul_assoc, mul_comm (υ ^ card a)⁻¹]
  -- `pairWeil` undoes the translation; its scalar combines with the factor `χ (det g_S⁻¹)`
  let d : (𝔸 E)ˣ := detOn 𝔠.ramifiedPlaces g.val
  have h_scalar : (((𝔠.character⁻¹.baseChange * υ ^ card b).val d : ℂ)⁻¹ * √(ideleAbs d) ^ card a) *
      localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)
        (atPlaces 𝔠.ramifiedPlaces g⁻¹).val.det =
        (localChar 𝔠.ramifiedPlaces υ 1 (atPlaces 𝔠.ramifiedPlaces g).val.det ^ card b)⁻¹ := by
    rw [localChar_det, localChar_det, ← card_congr σ]
    simp [d, mul_pow, zpow_add₀, field]
  rw [thetaLarge, ← thetaIntegral_pairWeil ((1, g), 1, 1),
    𝔠.readsAt.pairWeil_localDatum_of_mem_supportedOn W V _ _ v h_sb hg (one_mem _), h_char,
    div_eq_inv_mul (thetaLarge W V 𝔠 v Φ x), ← h_scalar, ← thetaIntegral_smul, mul_smul]
  simp [d, localDatum, atPlaces_star, ← Pi.smul_def, -smul_eq_mul, -localChar_det]

/-- By `thetaSmall W V' 𝔠 v' Ψ` is meant the function on `U(W)` that integrates over `[U(V')]` the
theta kernel of the datum `v'` at the infinite places and `y ↦ Ψ yᵀ` at the conjugates of the
ramified places `S` of `𝔠`; the space `V'` has rank `card b`. Let `g ∈ U(W)` be finite, supported at
`S` and its conjugate, with component `g_S` at `S`. If `y ↦ Ψ (g_S y)` is Schwartz–Bruhat, its
`thetaSmall` at `x g` is `thetaSmall Ψ` at `x` divided by `(υ |·| ^ (1 / 2)) (det g_S) ^ card b`,
where `υ` is the splitting Hecke character of the Weil data. -/
lemma thetaSmall_translate_mul (v' : PairFock E s t')
    {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    {g : Gf E n} (hg : g ∈ Gf.supportedOn n 𝔠.ramifiedPlaces)
    (hΨ : (fun y : Matrix n b (LocProd 𝔠.ramifiedPlaces) ↦
      Ψ ((atPlaces 𝔠.ramifiedPlaces g).val * y)) ∈
      schwartzBruhat {y : Matrix n b (LocProd 𝔠.ramifiedPlaces) | HasLeftInv y}) (x : G E s) :
    thetaSmall W V' 𝔠 v' (fun y ↦ Ψ ((atPlaces 𝔠.ramifiedPlaces g).val * y)) (x * (1, g)) =
      thetaSmall W V' 𝔠 v' Ψ x / localChar 𝔠.ramifiedPlaces υ 1
        (atPlaces 𝔠.ramifiedPlaces g).val.det ^ card b := by
  have hg_star : g ∈ Gf.supportedOn n (star ⁻¹' (𝔠.ramifiedPlaces : Set (FinPlace E))) := by
    simp +contextual [Gf.mem_supportedOn.1 hg]
  -- `pairWeil` undoes the translation, up to a scalar in the determinant `d̄⁻¹` on the conjugates
  let d : (𝔸 E)ˣ := detOn 𝔠.ramifiedPlaces g.val
  have h_scalar : (((upsilonU1 ^ card b : AutChar E).spaceChar (card b)).val (star d⁻¹) : ℂ)⁻¹ *
      √(ideleAbs (star d⁻¹)) ^ card b =
        (localChar 𝔠.ramifiedPlaces υ 1 (atPlaces 𝔠.ramifiedPlaces g).val.det ^ card b)⁻¹ := by
    simp [d, AutChar.spaceChar, υ_star, sq, mul_pow, field]
  rw [thetaSmall, ← thetaIntegral_pairWeil ((1, g), 1, 1),
    𝔠.readsAt.star.pairWeil_localDatum_of_mem_supportedOn W V' _ _ v'
      hΨ.transpose_mem_schwartzBruhat hg_star (one_mem _),
    thetaIntegral_smul, detOn_preimage_star g, div_eq_inv_mul (thetaSmall W V' 𝔠 v' Ψ x),
      ← h_scalar]
  simp [d, thetaSmall, atPlaces_star, -coe_comp]

/-- For Schwartz–Bruhat `Φ`, `thetaLarge Φ` is right invariant under the integral points `k` of
`U(W)` that are trivial at the ramified places of `𝔠`. -/
lemma thetaLarge_mul_of_mem_stdLevel (v : PairFock E s t)
    {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΦ : Φ ∈
      schwartzBruhat {x : Matrix a n (LocProd 𝔠.ramifiedPlaces) | HasLeftInv xᵀ})
    {k : Gf E n}
    (hk_int : k ∈ stdLevel E n) (hk_triv : k ∈ Gf.trivialOn n 𝔠.ramifiedPlaces) (x : G E s) :
    thetaLarge W V 𝔠 v Φ (x * (1, k)) = thetaLarge W V 𝔠 v Φ x := by
  have h_one : k.val.val.map (evalPlaces 𝔠.ramifiedPlaces) = 1 :=
    congrArg Units.val (atPlaces_eq_one_of_mem_trivialOn hk_triv)
  rw [thetaLarge, ← thetaIntegral_pairWeil ((1, k), 1, 1),
    𝔠.readsAt.pairWeil_localDatum_of_mem_stdLevel hΦ hk_int (one_mem _)]
  simp [rankTwist, character_detFin_eq_of_mem_stdLevel, atPlaces_eq_one_of_mem_trivialOn, h_one,
    hk_int, hk_triv]

/-- For Schwartz–Bruhat `Ψ`, `thetaSmall Ψ` is right invariant under the integral points `k` of
`U(W)` that are trivial at the ramified places of `𝔠`. -/
lemma thetaSmall_mul_of_mem_stdLevel (v' : PairFock E s t')
    {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : Ψ ∈ schwartzBruhat {y : Matrix n b (LocProd 𝔠.ramifiedPlaces) | HasLeftInv y})
    {k : Gf E n}
    (hk_int : k ∈ stdLevel E n) (hk_triv : k ∈ Gf.trivialOn n 𝔠.ramifiedPlaces) (x : G E s) :
    thetaSmall W V' 𝔠 v' Ψ (x * (1, k)) = thetaSmall W V' 𝔠 v' Ψ x := by
  rw [thetaSmall, ← thetaIntegral_pairWeil ((1, k), 1, 1),
    𝔠.readsAt.star.pairWeil_localDatum_of_mem_stdLevel hΨ.transpose_mem_schwartzBruhat hk_int
      (one_mem _)]
  simp [-coe_comp, rankTwist, character_detFin_eq_of_mem_stdLevel,
    atPlaces_eq_one_of_mem_trivialOn,
    atPlaces_star, hk_int, hk_triv]

/-- For `v'` with all moments finite, `thetaSmall` is linear on Schwartz–Bruhat functions. -/
lemma exists_linear_thetaSmall {v' : PairFock E s t'} (hv' : IsSchwartzVector v') :
    ∃ T : (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E s → ℂ,
      ∀ Ψ ∈ schwartzBruhat {y : Matrix n b (LocProd 𝔠.ramifiedPlaces) | HasLeftInv y},
        T Ψ = thetaSmall W V' 𝔠 v' Ψ := by
  -- `Λ` is linear and is the theta integral on data of polynomial growth
  obtain ⟨Λ, hΛ⟩ := exists_linear_thetaIntegral W V' (rankTwist 𝔠.character n) (upsilonU1 ^ card b)
  let D : (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] 𝒮 (W.hom V') :=
    IsLinearMap.mk' (fun Ψ ↦ localDatum W V' v' (fun y ↦ Ψ yᵀ) 𝔠.readsAt.star)
      ⟨by simp [localDatum, ← add_def], by simp [localDatum, ← Pi.smul_def, -smul_eq_mul]⟩
  refine ⟨Λ ∘ₗ D, fun Ψ hΨ ↦ ?_⟩
  have h_bdd : IsTargetBounded W V' (localDatum W V' v' (fun y ↦ Ψ yᵀ) 𝔠.readsAt.star) :=
    𝔠.readsAt.star.isTargetBounded hv' hΨ.transpose_mem_schwartzBruhat
  rw [thetaSmall, ← hΛ h_bdd, LinearMap.comp_apply, IsLinearMap.mk'_apply]

/-- Let `rk W = rk V' + rk V` be even and `v` have all moments finite. Let `ν` be the character of
`𝔠`, `S` its ramified places, and let `thetaLarge W V 𝔠 v Φ` be the theta integral over `[U(V)]` of
the datum `v` at the infinite places and `Φ` at `S`, as a function on `U(W)`. A same-section pair
`(Φ, Ψ)` for `χ t = ν (t / t̄) |t| ^ (rk W / 2)` consists of Schwartz–Bruhat functions on `a × n`
and `n × b` matrices at `S` whose coset sums `localSection χ` at complementary blocks of each
invertible `k` differ by the factor `χ (det k)`. On these pairs `thetaLarge Φ` is a linear function
of `Ψ`. -/
lemma exists_linear_thetaLarge (σ : b ⊕ a ≃ n) (hn : 2 ∣ card n) {v : PairFock E s t}
    (hv : IsSchwartzVector v) :
    ∃ T : (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E s → ℂ,
      ∀ (Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ)
        (Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ),
        (Φ, Ψ) ∈ sameSectionPairs (localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)) σ →
          T Ψ = thetaLarge W V 𝔠 v Φ := by
  let ρ : AutChar E := rankTwist 𝔠.character⁻¹ n
  -- `Λ` is linear and is the theta integral on data of polynomial growth
  obtain ⟨Λ, hΛ⟩ := exists_linear_thetaIntegral W V ρ ρ
  let D : (Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] 𝒮 (W.hom V) :=
    IsLinearMap.mk' (localDatum W V v · 𝔠.readsAt)
      ⟨by simp [localDatum, ← add_def], by simp [localDatum, ← Pi.smul_def, -smul_eq_mul]⟩
  -- the theta integral does not see the action of `U(V)` on the datum
  have h_invariant (g : GL a (LocProd 𝔠.ramifiedPlaces))
      (Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ)
      (hΦ : Φ ∈
        schwartzBruhat {x : Matrix a n (LocProd 𝔠.ramifiedPlaces) | HasLeftInv xᵀ}) :
      localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n) g.val.det • Λ
        (D fun x ↦ Φ (g.val * x)) = Λ (D Φ) := by
    obtain ⟨k, hk, rfl⟩ := 𝔠.exists_atPlaces_eq g
    have h_bdd : IsTargetBounded W V (D Φ) := 𝔠.readsAt.isTargetBounded hv hΦ
    have h_move : pairWeil W V ρ ρ ((1, 1), 1, k⁻¹) (D Φ) =
        localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)
          (atPlaces 𝔠.ramifiedPlaces k).val.det •
          D fun x ↦ Φ ((atPlaces 𝔠.ramifiedPlaces k).val * x) :=
            pairWeil_inv_localDatum W V 𝔠 hn v hΦ hk
    ext x
    rw [← map_smul, ← h_move, hΛ h_bdd, Prod.mk_one_one,
      hΛ (h_bdd.pairWeil_one_left ρ ρ (1, k⁻¹)), thetaIntegral_pairWeil, mul_one]
  -- so `Λ (D Φ) = T Ψ` on same-section pairs, for a linear `T`
  obtain ⟨T, hT⟩ := sameSectionPairs.exists_linear_factor _ σ (Λ ∘ₗ D) h_invariant
  refine ⟨T, fun Φ Ψ hp ↦ (hT Φ Ψ hp).trans (hΛ ?_)⟩
  obtain ⟨⟨h_sb, -⟩, -⟩ := hp
  exact 𝔠.readsAt.isTargetBounded hv h_sb

/-- Let `𝔠` be a split tame character, with character `ν` of the norm-one ideles and finite set `S`
of ramified places, and let `υ` be the splitting Hecke character of the Weil data. Let
`rk W = rk V' + rk V` be even, `v`, `v'` real data with all moments finite, `c ∈ ℂ`. There are a
space `M` of functions on matrices at `S` and a linear map `𝒟` with (a) and (b). (a) `M` consists of
Schwartz–Bruhat functions and is stable under translation. `𝒟` maps `M` to automorphic functions on
`U(W)`. It is equivariant at `S` for the inverse of `υ ^ card b |·| ^ (card b / 2)` of the
determinant. It is invariant under the integral points elsewhere (`IsEquivariantLift`). (b) Let `Ψ`
be locally constant with a matched function `Φ`: both are supported on blocks of integral invertible
`k`, where their values differ by `𝔠.semilocalChar (det k)`, for the character
`𝔠.semilocalChar : t ↦ ν (t / t̄)` at `S`. Then `Ψ` lies in `M`, and
`𝒟 Ψ = thetaLarge Φ - c • thetaSmall Ψ`. -/
lemma exists_isEquivariantLift_eq_thetaLarge_sub_smul (σ : b ⊕ a ≃ n) (hn : 2 ∣ card n)
    {v : PairFock E s t}
    {v' : PairFock E s t'} (hv : IsSchwartzVector v) (hv' : IsSchwartzVector v') (c : ℂ) :
    ∃ (M : Submodule ℂ (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ))
      (𝒟 : (Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E s → ℂ),
      -- (a) `𝒟` is an equivariant map from `M` to automorphic functions
      IsEquivariantLift 𝔠 W M 𝒟 ∧
      -- (b) on the second member of a pair of matched functions it is the difference of the two
      -- sides
      ∀ {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ}
        {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ},
        IsLocallyConstant Ψ → AreMatched O σ 𝔠.semilocalChar Φ Ψ →
          Ψ ∈ M ∧ 𝒟 Ψ = thetaLarge W V 𝔠 v Φ - c • thetaSmall W V' 𝔠 v' Ψ := by
  -- Let `M` be the space of second members of same-section pairs `(Φ, Ψ)`. The theta integral of
  -- `Φ` for `V` depends only on `Ψ`, linearly; subtract `c` times the theta integral of `Ψ` for
  -- `V'`. The laws of `IsEquivariantLift` hold for each of the two integrals.
  let χ : MulChar (LocProd 𝔠.ramifiedPlaces) ℂ :=
    localChar 𝔠.ramifiedPlaces 𝔠.character.baseChange (card n)
  obtain ⟨T, hT⟩ := exists_linear_thetaLarge W V 𝔠 σ hn hv
  obtain ⟨T', hT'⟩ := exists_linear_thetaSmall W V' 𝔠 hv'
  have h_sb {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ}
    {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
      (hp : (Φ, Ψ) ∈ sameSectionPairs χ σ) :
      (Φ ∈ schwartzBruhat {x : Matrix a n (LocProd 𝔠.ramifiedPlaces) | HasLeftInv xᵀ}) ∧
        Ψ ∈ schwartzBruhat {y : Matrix n b (LocProd 𝔠.ramifiedPlaces) | HasLeftInv y} :=
      (Submodule.mem_inf.1 hp).1
  have h_diff {Φ : Matrix a n (LocProd 𝔠.ramifiedPlaces) → ℂ}
    {Ψ : Matrix n b (LocProd 𝔠.ramifiedPlaces) → ℂ}
      (hp : (Φ, Ψ) ∈ sameSectionPairs χ σ) :
      (T - c • T') Ψ = thetaLarge W V 𝔠 v Φ - c • thetaSmall W V' 𝔠 v' Ψ := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, hT Φ Ψ hp, hT' Ψ (h_sb hp).right]
  refine ⟨(sameSectionPairs χ σ).map (.snd ℂ _ _), T - c • T', ⟨?_, ?_, ?_, ?_⟩,
    fun {Φ Ψ} hΨ ⟨h_left, h_right, h_eq⟩ ↦ ?_⟩
  · rintro _ ⟨⟨Φ, Ψ⟩, hp, rfl⟩
    exact (h_sb hp).right
  · -- both theta integrals are automorphic
    rintro _ ⟨⟨Φ, Ψ⟩, hp, rfl⟩
    obtain ⟨h_cont, h_inv⟩ : IsAutFunction W (thetaLarge W V 𝔠 v Φ) :=
      (𝔠.readsAt.isTargetBounded hv (h_sb hp).left).isAutFunction_thetaIntegral
    obtain ⟨h_cont', h_inv'⟩ : IsAutFunction W (thetaSmall W V' 𝔠 v' Ψ) :=
      (𝔠.readsAt.star.isTargetBounded hv'
        (h_sb hp).right.transpose_mem_schwartzBruhat).isAutFunction_thetaIntegral
    rw [LinearMap.snd_apply, h_diff hp]
    exact ⟨by fun_prop, fun γ hγ x ↦ by simp [h_inv γ hγ x, h_inv' γ hγ x]⟩
  · -- the translate of a same-section pair by the inverse of the component of `g` at
    -- `𝔠.ramifiedPlaces` is again a same-section pair
    rintro _ ⟨⟨Φ, Ψ⟩, hp, rfl⟩ g hg
    have hq : (χ (atPlaces 𝔠.ramifiedPlaces g⁻¹).val.det • fun x ↦
      Φ (x * (atPlaces 𝔠.ramifiedPlaces g⁻¹).val),
        fun y ↦ Ψ ((atPlaces 𝔠.ramifiedPlaces g).val * y)) ∈ sameSectionPairs χ σ := by
      simpa only [map_inv (atPlaces 𝔠.ramifiedPlaces), inv_inv] using
        sameSectionPairs.translate_mem χ σ hp (atPlaces 𝔠.ramifiedPlaces g⁻¹)
    refine ⟨⟨_, hq, rfl⟩, fun x ↦ ?_⟩
    simp only [LinearMap.snd_apply, h_diff hp, h_diff hq, Pi.sub_apply, Pi.smul_apply]
    rw [thetaSmall_translate_mul W V' 𝔠 v' hg (h_sb hq).right,
      thetaLarge_translate_mul W V 𝔠 σ hn v hp hg, sub_div, smul_eq_mul, smul_eq_mul, mul_div_assoc]
  · rintro _ ⟨⟨Φ, Ψ⟩, hp, rfl⟩ k ⟨hk_int, hk_triv⟩ x
    simp only [LinearMap.snd_apply, h_diff hp, Pi.sub_apply, Pi.smul_apply]
    rw [thetaLarge_mul_of_mem_stdLevel W V 𝔠 v (h_sb hp).left hk_int hk_triv,
      thetaSmall_mul_of_mem_stdLevel W V' 𝔠 v' (h_sb hp).right hk_int hk_triv]
  · -- matched functions form a same-section pair: on integral units the factor `|·| ^ (n / 2)` of
    -- `χ` is `1`
    have h_char (k : GL n (LocProd 𝔠.ramifiedPlaces)) (hk : k ∈ intGL n O) :
      χ k.val.det = 𝔠.semilocalChar k.val.det := by
      obtain ⟨k, rfl⟩ := hk
      simp only [χ, ← val_det_apply, GeneralLinearGroup.map_det]
      simp [localChar_apply_of_isUnit]
    have h_match : (Φ, Ψ) ∈ sameSectionPairs χ σ :=
      AreMatched.mem_sameSectionPairs (𝔠.tameLocalChar _)
      ⟨h_left, h_right, fun k hk ↦ by rw [h_eq k hk, h_char k hk]⟩ hΨ
    exact ⟨⟨_, h_match, rfl⟩, h_diff h_match⟩

end New.Exchange

end GrhPort4

-- New.Determinant.Exchange.NegativeIndices
section GrhPort5

/-!
# Theta coefficients vanish off negative forms

This file finds a unit vector, supported on the negative signs, that kills the columns of a
frame. The rotations of its line lie in the maximal compact subgroup of `U (signMatrix s)`. It
shows that a polynomial whose Fock vector is fixed by the compact stabiliser of the frame is zero.
It proves that right translation by an element of a compact subgroup preserves the left Haar
measure. Here `New.Exchange.negCount s` is the number of signs `-1`.

## Main definitions and results

* `New.Exchange.centreCoeff_eq_zero_of_not_representedBy`: a Fourier coefficient of the theta
  integral `New.Exchange.thetaIntegral` vanishes, under conditions on weights, signs and
  integrability, at an invertible form that fails to be negative definite at some real place. After
  unfolding, the coefficient is an integral modulo the stabiliser of a frame, and the mean of the
  integrand over a compact subgroup is an invariant functional on Fock space, which is zero.
* `New.Exchange.apply_eq_zero_of_forall_fixed_eq_zero`: let a compact group act by bounded operators
  `ρ g` on a Banach space, and let `W` be a stable subspace of finite dimension in which only `0` is
  fixed. Then an invariant bounded functional `l` vanishes at every vector of `W` with continuous
  orbit: the mean of the orbit is a fixed vector of `W`.

Notions from other files:
* `thetaIntegral S T α β f`: the integral over `[U(T)]` of the theta kernel of the datum `f`.
* `PairFock E s t`, `realPairWeil`: the Fock space of the pair and its real Weil representation.

## Relation to the literature

See `New.Determinant.Exchange.TheoremForPartners` for related work.
-/

section NonnegativeVanishing

open New Matrix MeasureTheory Measure Space Pointwise Pi Fintype MulAction ComplexConjugate
  ComplexOrder MatrixOrder Fock Heisenberg.IsVacuum Finset CStarAlgebra Exchange DiscreteSeries

section Rotation

open MvPolynomial hiding funext_iff

variable {E : Type} [Field E] [NumberField E] {a b n : Type} [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n] {s : n → ℤˣ} {t : a → ℤˣ}
  {μ : NumberField.InfinitePlace E → ℤ}

/-- Let `s` be a vector of signs and `U (signMatrix s)` the unitary group of the diagonal Hermitian
form with entries `s` (`u.val.val` is the matrix of `u`). If the Gram matrix of the columns of `x`
for this form is not of the form `-cᴴ * c` for any `c`, then some element of the group carries a
vector in the span of the columns to the positive basis vector `i`. -/
lemma New.Exchange.exists_unitary_mulVec_eq_single {i : n} (hs_pos : s i = 1) {x : Matrix n b ℂ}
    (hx : ¬∃ c : Matrix b b ℂ, cᴴ * signMatrix (-1 : b → ℤˣ) * c = xᴴ * signMatrix s * x) :
    ∃ (u : U (signMatrix s)) (v : b → ℂ), (u.val.val * x) *ᵥ v = Pi.single i 1 := by
  have hs_herm : (signMatrix s)ᴴ = signMatrix s := Fock.conjTranspose_signMatrix
  have h_herm : (xᴴ * signMatrix s * x).IsHermitian := isHermitian_conjTranspose_mul_mul x hs_herm
  -- the Gram form is not negative semidefinite, so it represents `1`
  have h_not_nsd : ¬(-(xᴴ * signMatrix s * x)).PosSemidef := fun h_psd ↦ by
    obtain ⟨c, hc⟩ := nonneg_iff_eq_star_mul_self.mp h_psd.nonneg
    exact hx ⟨c, by simpa [neg_eq_iff_eq_neg, star_eq_conjTranspose] using hc.symm⟩
  obtain ⟨v, -, hv⟩ := exists_mem_dotProduct_mulVec_eq_one h_herm ⊤ fun h_nonpos ↦ h_not_nsd <|
    .of_dotProduct_mulVec_nonneg h_herm.neg fun v ↦ by simpa [neg_mulVec] using h_nonpos v trivial
  -- `x v` and the basis vector `i` both have length `1`, so Witt's theorem maps one to the other
  have x_length : star (x *ᵥ v) ⬝ᵥ signMatrix s *ᵥ x *ᵥ v = 1 := by
    rw [← hv, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  have i_length : star (basisFun ℂ n i) ⬝ᵥ signMatrix s *ᵥ basisFun ℂ n i = 1 := by
    simp [signMatrix, hs_pos]
  obtain ⟨u, hu⟩ : ∃ u : U (signMatrix s),
      u.val.val * replicateCol Unit (x *ᵥ v) = replicateCol Unit (basisFun ℂ n i) := by
    refine witt ⟨.I, by simp⟩ hs_herm IsHermitianInvolution.isUnit
      (.of_ne_zero fun h ↦ by simp [h] at x_length) (.of_ne_zero ((basisFun ℂ n).ne_zero i)) ?_
    ext
    simp only [conjTranspose_replicateCol, ← replicateRow_vecMul,
      replicateRow_mul_replicateCol_apply, ← dotProduct_mulVec, x_length, i_length]
  exact ⟨u, v, by simpa [← replicateCol_mulVec] using hu⟩

/-- Let `s` have `card b` more negative signs than `t`, and let the positive basis vector `i` be in
the span of the columns of `x`. There is a unit vector `r`, supported on the negative signs of `s`,
that kills the columns of `x` and the columns `j` of `y` with `t j = -1`. -/
lemma New.Exchange.exists_unit_dotProduct_col_eq_zero {a b n : Type} [Fintype a] [Fintype b]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {t : a → ℤˣ} {i : n} (hs_pos : s i = 1)
    (h_negCount : Fintype.card b + negCount t = negCount s) {x : Matrix n b ℂ} {v : b → ℂ}
    (hv : x *ᵥ v = Pi.single i 1) (y : n → a → ℂ) :
    ∃ r : n → ℂ, (∀ j : b, (r ⬝ᵥ fun k : n ↦ x k j) = 0) ∧
      (∀ j : a, t j = -1 → (r ⬝ᵥ fun k : n ↦ y k j) = 0) ∧
      (∀ k : n, s k ≠ -1 → r k = 0) ∧ r ⬝ᵥ star r = 1 := by
  -- the kernel of `f` is cut out by the three linear conditions
  let f : (n → ℂ) →ₗ[ℂ] ((b → ℂ) × ({j // t j = -1} → ℂ)) × ({k // s k ≠ -1} → ℂ) :=
    (x.vecMulLinear.prod (of fun k (j : {j // t j = -1}) ↦ y k j).vecMulLinear).prod
      (.funLeft ℂ ℂ Subtype.val)
  suffices h_ker : ∃ r ∈ f.ker, star r ⬝ᵥ (1 : Matrix n n ℂ) *ᵥ r = 1 by
    simpa [f, funext_iff, dotProduct_comm (star _), and_assoc, vecMul] using h_ker
  -- otherwise `f` is injective, so onto by `h_negCount`; but `hv` ties two of its coordinates
  refine exists_mem_dotProduct_mulVec_eq_one isHermitian_one f.ker fun h_nonpos ↦ ?_
  have f_inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun r hr ↦ by
    simpa [(dotProduct_star_self_nonneg r).ge_iff_eq'] using h_nonpos r hr
  have h_rank : Module.finrank ℂ (n → ℂ) =
      Module.finrank ℂ (((b → ℂ) × ({j // t j = -1} → ℂ)) × ({k // s k ≠ -1} → ℂ)) := by
    have h_count : card b + card {j // t j = -1} = card {k // s k = -1} := h_negCount
    simp [h_count, Nat.add_sub_cancel' (card_subtype_le _)]
  obtain ⟨r, hr⟩ : ∃ r : n → ℂ, f r = (0, 1) := (f.linearEquivOfInjective f_inj h_rank).surjective _
  obtain ⟨⟨r_x, -⟩, r_eq_one⟩ : (r ᵥ* x = 0 ∧ ∀ j : a, t j = -1 → (r ⬝ᵥ fun k ↦ y k j) = 0) ∧
      ∀ k : n, s k ≠ -1 → r k = 1 := by
    simpa [f, funext_iff, vecMul] using hr
  have h_coord : r i = r ᵥ* x ⬝ᵥ v := by simp [← dotProduct_mulVec, hv]
  simp [r_x, r_eq_one i (by simp [hs_pos])] at h_coord

/-- Let `s` be a vector of signs and `U (signMatrix s)` the unitary group of the diagonal Hermitian
form with entries `s`; its maximal compact subgroup `maxCompactU s` consists of its elements that
are also unitary for the standard form. Let `r` be a unit vector supported on the negative signs,
and `|η| = 1`. The rotation by `conj η` of the line of `star r` lies in `maxCompactU s`. -/
lemma New.Exchange.exists_mem_maxCompactU_eq_rotation {r : n → ℂ}
    (r_supp : ∀ k : n, s k ≠ -1 → r k = 0) (r_unit : r ⬝ᵥ star r = 1) {η : ℂ}
    (hη : η * conj η = 1) :
    ∃ c ∈ maxCompactU s, c.val.val = 1 + (conj η - 1) • vecMulVec (star r) r := by
  set P : Matrix n n ℂ := vecMulVec (star r) r with hP
  have P_herm : Pᴴ = P := by simp [hP]
  have P_sq : P * P = P := by simp [hP, vecMulVec_mul_vecMulVec, r_unit]
  have sign_P : signMatrix s * P = -P := by
    ext j k
    by_cases hj : s j = -1 <;> simp [hP, signMatrix, vecMulVec_apply, hj, r_supp j]
  have P_sign : P * signMatrix s = -P := by simpa [P_herm] using congrArg conjTranspose sign_P
  have h_adjoint : (1 + (conj η - 1) • P)ᴴ = 1 + (η - 1) • P := by simp [P_herm]
  -- the rotation preserves every form `J` with `J * P = P * J = ε • P`, as `η * conj η = 1`
  have h_form {J : Matrix n n ℂ} (ε : ℂ) (h_left : J * P = ε • P) (h_right : P * J = ε • P) :
      (1 + (conj η - 1) • P)ᴴ * J * (1 + (conj η - 1) • P) = J := by
    simp only [h_adjoint, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      h_left, h_right, P_sq]
    linear_combination (norm := module) hη • ε • P
  exact ⟨U.of IsHermitianInvolution.isUnit _ (h_form (-1) (by simp [sign_P]) (by simp [P_sign])),
    h_form 1 (by simp) (by simp), rfl⟩

open NumberField (InfinitePlace)

omit [NumberField E] in
/-- An element of the maximal compact subgroup, placed at `τ`, is block diagonal at every place. -/
lemma New.Exchange.mulSingle_mem_blockDiagAlg (τ : InfinitePlace E) {c : U (signMatrix s)}
    (c_mem : c ∈ maxCompactU s) (w : InfinitePlace E) :
    ((mulSingle τ c : GInf E s) w).val.val ∈ blockDiagAlg s := by
  obtain rfl | hw := eq_or_ne w τ <;> simp [mem_maxCompactU.mp c_mem, *]

/-- Let `c` be the rotation by `conj η`, `|η| = 1`, of the line of `star r`, for a unit vector `r`
supported on the negative signs of `s`. Placed at `τ`, it acts on the vector of `P` by a
substitution times `η ^ N`, where `N` is the number of positive signs of `t` minus `μ τ`. For each
`j` the substitution multiplies `∑ i, conj (r i) • X (τ, i, j)` by `conj η` if `t j = -1`, and
`∑ i, r i • X (τ, i, j)` by `η` if `t j = 1`. It fixes the combinations of the `X (τ, i, j)`
orthogonal to these, and all variables at other places. -/
lemma New.Exchange.realPairWeil_rotation_polyVector {τ : InfinitePlace E} {N : ℕ}
    (hN : μ τ + N = negCount (-t)) {r : n → ℂ} (r_supp : ∀ k : n, s k ≠ -1 → r k = 0)
    (r_unit : r ⬝ᵥ star r = 1) {η : ℂ} (hη : η * conj η = 1) {c : U (signMatrix s)}
    (c_mem : c ∈ maxCompactU s) (hc : c.val.val = 1 + (conj η - 1) • vecMulVec (star r) r)
    (P : MvPolynomial (InfinitePlace E × n × a) ℂ) :
    realPairWeil μ 0 (1, mulSingle τ c) (polyVector (realSigns E (homSigns t s)) P) =
      η ^ N • polyVector (realSigns E (homSigns t s)) (aeval (fun (w, k, j) ↦ X (w, k, j) +
        if w ≠ τ then 0
        else if t j = -1 then ((conj η - 1) * r k) • ∑ i : n, conj (r i) • X (τ, i, j)
        else ((η - 1) * conj (r k)) • ∑ i : n, r i • X (τ, i, j)) P) := by
  have c_inv : c⁻¹.val.val = 1 + (η - 1) • vecMulVec (star r) r :=
    ((coe_units_inv c.val).trans (maxCompactU.coe_inv ⟨c, c_mem⟩)).trans (by simp [hc])
  -- the positive block of `c` is `1`, and the negative block has determinant `η⁻¹`
  have pos_det : principalMinor c.val.val (s · = 1) = 1 := by
    have proj_r : posProj s *ᵥ star r = 0 := by
      simp +contextual [funext_iff, posProj, r_supp, mulVec]
    simp [hc, principalMinor_eq_det, ← posProj.eq_1, mul_vecMulVec, proj_r]
  have neg_det : principalMinor c.val.val (s · = -1) = η⁻¹ := by
    have neg_r : (diagonal fun k : n ↦ if s k = -1 then (1 : ℂ) else 0) *ᵥ star r = star r :=
      funext fun k ↦ by simpa [mulVec_diagonal, eq_comm (a := (0 : ℂ))] using r_supp k
    -- a rank one update of the identity
    have c_det : (1 + (conj η - 1) • vecMulVec (star r) r).det = η⁻¹ := by
      rw [← smul_vecMulVec, vecMulVec_eq Unit, det_one_add_mul_comm]
      simp [r_unit, eq_inv_of_mul_eq_one_right hη]
    simp [hc, principalMinor_eq_det, mul_vecMulVec, neg_r, c_det]
  rw [realPairWeil_polyVector (hx := by simp) (hy := mulSingle_mem_blockDiagAlg τ c_mem),
    Fintype.prod_eq_single τ fun w hw ↦ by simp [hw]]
  congr 1
  · simp [pos_det, neg_det, eq_sub_of_add_eq hN, negCount]
  -- a variable is moved by a column of `c` if `s k = t j`, and by a row of `c⁻¹` otherwise
  refine congrArg (fun σ ↦ polyVector _ (aeval σ P)) (funext fun ⟨w, k, j⟩ ↦ ?_)
  obtain rfl | hw := eq_or_ne w τ
  · simp only [mulSingle_eq_same, c_inv, hc]
    by_cases hk : s k = -1
    · by_cases hj : t j = -1 <;>
        simp [hk, hj, eq_comm (a := (-1 : ℤˣ)), Matrix.one_apply, vecMulVec_apply, add_smul,
          sum_add_distrib, smul_sum, smul_smul, mul_assoc, mul_comm (r k)]
    · simp [r_supp k hk, Matrix.one_apply, vecMulVec_apply]
  · simp [hw, Matrix.one_apply]

/-- Let `μ τ` be less than the number `negCount (-t)` of positive signs of `t`, and let `r` be a
unit vector supported on the negative signs of `s`. If the elements `1 + δ • star r rᵀ` of the
maximal compact subgroup `maxCompactU s`, placed at `τ` (`mulSingle`) and `1` elsewhere, fix the
vector of `P`, then `P` vanishes at every point `z` at which the variables
`∑ k, conj (r k) • X (τ, k, j)` with `t j = -1` vanish. -/
lemma New.Exchange.eval_eq_zero_of_rotation_fixed {τ : InfinitePlace E}
    (hμ : μ τ < negCount (-t)) {r : n → ℂ} (r_supp : ∀ k : n, s k ≠ -1 → r k = 0)
    (r_unit : r ⬝ᵥ star r = 1) {P : MvPolynomial (InfinitePlace E × n × a) ℂ}
    (h_fixed : ∀ c ∈ maxCompactU s, ∀ δ : ℂ, c.val.val = 1 + δ • vecMulVec (star r) r →
      realPairWeil μ 0 (1, mulSingle τ c) (polyVector (realSigns E (homSigns t s)) P) =
        polyVector (realSigns E (homSigns t s)) P)
    {z : InfinitePlace E × n × a → ℂ}
    (hz : ∀ j : a, t j = -1 → ∑ k : n, conj (r k) * z (τ, k, j) = 0) : eval z P = 0 := by
  -- At `z` the rotation by `conj η` brings in only nonnegative powers of `η`, and the vacuum a
  -- positive power. So `eval z P` is the value on the unit circle of a polynomial `g` with
  -- `g 0 = 0`, which is zero by the mean value property.
  obtain ⟨M, hM⟩ : ∃ M : ℕ, μ τ + M.succ = negCount (-t) := hμ.dest
  -- the substitution moves `z` to `z + (η - 1) • z'`
  let z' : InfinitePlace E × n × a → ℂ := fun (w, k, j) ↦
    if w ≠ τ ∨ t j = -1 then 0 else conj (r k) * ∑ i : n, r i * z (τ, i, j)
  let g (η : ℂ) : ℂ := η ^ M.succ * eval (z + (η - 1) • z') P
  have h_circle (η : ℂ) (hη : η * conj η = 1) : g η = eval z P := by
    obtain ⟨c, c_mem, hc⟩ := exists_mem_maxCompactU_eq_rotation r_supp r_unit hη
    let σ : InfinitePlace E × n × a → MvPolynomial (InfinitePlace E × n × a) ℂ :=
      fun (w, k, j) ↦ X (w, k, j) + if w ≠ τ then 0
        else if t j = -1 then ((conj η - 1) * r k) • ∑ i : n, conj (r i) • X (τ, i, j)
        else ((η - 1) * conj (r k)) • ∑ i : n, r i • X (τ, i, j)
    have h_poly : η ^ M.succ • aeval σ P = P :=
      polyVector_injective (ε := realSigns E (homSigns t s)) <| by
        rw [map_smul, ← realPairWeil_rotation_polyVector hM r_supp r_unit hη c_mem hc,
          h_fixed c c_mem _ hc]
    have h_point : (fun p ↦ aeval z (σ p)) = z + (η - 1) • z' := by
      funext ⟨w, k, j⟩
      by_cases hw : w = τ <;> by_cases hj : t j = -1 <;> simp [σ, z', hw, hj, hz j, mul_assoc]
    calc g η = η ^ M.succ * aeval z (aeval σ P) := by rw [comp_aeval_apply, h_point, aeval_eq_eval]
      _ = eval z P := by rw [aeval_eq_eval, ← smul_eval, h_poly]
  have g_diff : Differentiable ℂ g := by simpa only [g, eval_eq'] using by fun_prop
  calc eval z P = ∫ θ : UnitAddCircle, g θ.toCircle := by
        simp [h_circle, Circle.norm_coe, RCLike.mul_conj, Measure.real]
    _ = 0 := by simp [integral_comp_toCircle_eq_apply_zero g_diff.differentiableOn, g]

/-- Let a compact group act by bounded operators `ρ g` on a Banach space, and let `W` be a stable
subspace of finite dimension in which only `0` is fixed. Then an invariant bounded functional `l`
vanishes at every vector of `W` with continuous orbit: the mean of the orbit is a fixed vector of
`W`. -/
lemma New.Exchange.apply_eq_zero_of_forall_fixed_eq_zero {G V : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (ρ : G →* V →L[ℂ] V) {W : Submodule ℂ V}
    [FiniteDimensional ℂ W] (h_stable : ∀ g : G, ∀ w ∈ W, ρ g w ∈ W)
    (h_fixed : ∀ w ∈ W, (∀ g : G, ρ g w = w) → w = 0) {l : V →L[ℂ] ℂ}
    (l_inv : ∀ (g : G) (v : V), l (ρ g v) = l v) {v : V} (hv : v ∈ W)
    (h_cont : Continuous fun g : G ↦ ρ g v) : l v = 0 := by
  borelize G
  let κ : Measure G := haarMeasure ⊤
  have : IsProbabilityMeasure κ := ⟨haarMeasure_self⟩
  have h_int : Integrable (fun g : G ↦ ρ g v) κ := integrable_of_compactSpace h_cont
  have mean_mem : ∫ g : G, ρ g v ∂κ ∈ W :=
    (W.restrictScalars ℝ).convex.integral_mem W.closed_of_finiteDimensional
      (.of_forall fun g ↦ h_stable g v hv) h_int
  have mean_fixed (k : G) : ρ k (∫ g : G, ρ g v ∂κ) = ∫ g : G, ρ g v ∂κ := by
    simpa [← (ρ k).integral_comp_comm h_int] using integral_mul_left_eq_self (ρ · v) k
  calc l v = l (∫ g : G, ρ g v ∂κ) := by simp [← l.integral_comp_comm h_int, l_inv]
    _ = 0 := by rw [h_fixed _ mean_mem mean_fixed, map_zero]

omit [DecidableEq b] in
/-- Let the weight `μ τ` be less than the number `negCount (-t)` of positive signs of `t`. Let `s`
have `card b` more negative signs than `t`, and let the positive basis vector `i` be in the span of
the columns of `x`. Suppose every `c` in `maxCompactU s` with `c * x = x`, placed at `τ` and acting
by `realPairWeil μ 0`, fixes the Fock vector `polyVector` of a polynomial `P`. Then `P = 0`. -/
lemma New.Exchange.eq_zero_of_stabilizer_fixes_polyVector {τ : InfinitePlace E}
    (hμ : μ τ < negCount (-t)) {i : n} (hs_pos : s i = 1)
    (h_negCount : Fintype.card b + negCount t = negCount s) {x : Matrix n b ℂ} {v : b → ℂ}
    (hv : x *ᵥ v = Pi.single i 1) {P : MvPolynomial (InfinitePlace E × n × a) ℂ}
    (h_fixed : ∀ c ∈ maxCompactU s, c.val.val * x = x →
      realPairWeil μ 0 (1, mulSingle τ c) (polyVector (realSigns E (homSigns t s)) P) =
        polyVector (realSigns E (homSigns t s)) P) : P = 0 := by
  -- For each point `z`, counting dimensions gives a line in the span of the negative basis vectors,
  -- spanned by `star r`, that is orthogonal to `x` and whose variables with `t j = -1` vanish at
  -- `z`. The rotations of this line fix `x`.
  refine MvPolynomial.funext fun z ↦ ?_
  obtain ⟨r, r_x, r_z, r_supp, r_unit⟩ :=
    exists_unit_dotProduct_col_eq_zero hs_pos h_negCount hv fun k j ↦ conj (z (τ, k, j))
  have rotation_fixes (δ : ℂ) : (1 + δ • vecMulVec (star r) r) * x = x := by
    simp [← Matrix.ext_iff, r_x, Matrix.add_mul, vecMulVec_mul, vecMulVec_apply, vecMul]
  have hz (j : a) (hj : t j = -1) : ∑ k : n, conj (r k) * z (τ, k, j) = 0 := by
    simpa [dotProduct] using congrArg conj (r_z j hj)
  refine eval_eq_zero_of_rotation_fixed hμ r_supp r_unit (fun c c_mem δ hc ↦ ?_) hz
  exact h_fixed c c_mem (by rw [hc, rotation_fixes])

/-- An element `c` of the maximal compact subgroup, placed at `τ`, maps the Fock vector of a
homogeneous polynomial of degree `d` to the Fock vector of another such polynomial. -/
lemma New.Exchange.realPairWeil_mulSingle_mem_map_homogeneousSubmodule (τ : InfinitePlace E)
    {c : U (signMatrix s)} (c_mem : c ∈ maxCompactU s) {d : ℕ}
    {P : MvPolynomial (InfinitePlace E × n × a) ℂ} (hP : P.IsHomogeneous d) :
    realPairWeil μ 0 (1, mulSingle τ c) (polyVector (realSigns E (homSigns t s)) P) ∈
      (homogeneousSubmodule (InfinitePlace E × n × a) ℂ d).map
        (polyVector (realSigns E (homSigns t s))) := by
  -- `c` acts by a scalar times a linear substitution, which keeps the degree
  rw [realPairWeil_polyVector (hx := by simp) (hy := mulSingle_mem_blockDiagAlg τ c_mem)]
  refine Submodule.smul_mem _ _ (Submodule.mem_map_of_mem ?_)
  rw [mem_homogeneousSubmodule, ← one_mul d]
  refine hP.aeval _ fun p ↦ ?_
  -- each variable goes to a linear form
  exact IsHomogeneous.sum _ _ 1 fun i _ ↦ IsHomogeneous.sum _ _ 1 fun j _ ↦
    (homogeneousSubmodule _ ℂ 1).smul_mem _ (isHomogeneous_X ℂ _)

/-- Let the weight `μ τ` be less than the number `negCount (-t)` of positive signs of `t`. Let `s`
have a positive sign, and `card b` more negative signs than `t`. Let the Gram matrix of the columns
of `x` not be of the form `-cᴴ * c`. For some isometry `u` at the place `τ`, a functional on Fock
space that is invariant under the compact stabiliser of `u * x`, acting by the real Weil
representation of weight `μ` (`realPairWeil`), is zero. -/
lemma New.Exchange.exists_isometry_fock_functional_eq_zero (τ : InfinitePlace E)
    (hμ : μ τ < negCount (-t)) {i : n} (hs_pos : s i = 1)
    (h_negCount : Fintype.card b + negCount t = negCount s) {x : Matrix n b ℂ}
    (hx : ¬∃ c : Matrix b b ℂ, cᴴ * signMatrix (-1 : b → ℤˣ) * c = xᴴ * signMatrix s * x) :
    ∃ u : U (signMatrix s), ∀ l : PairFock E t s →L[ℂ] ℂ,
      (∀ c ∈ maxCompactU s, c.val.val * (u.val.val * x) = u.val.val * x →
        ∀ v : PairFock E t s, l (realPairWeil μ 0 (1, mulSingle τ c) v) = l v) → l = 0 := by
  -- By Witt's theorem choose `u` with the positive basis vector `i` in the span of `u x`. The
  -- compact stabiliser `C` of `u x` acts on the polynomial vectors of each degree, and these span
  -- a dense subspace, so it suffices that `C` fixes no nonzero polynomial vector.
  obtain ⟨u, v, hu⟩ := exists_unitary_mulVec_eq_single hs_pos hx
  refine ⟨u, fun l l_inv ↦ ?_⟩
  let C : Subgroup (maxCompactU s) := stabilizer (maxCompactU s) (u.val.val * x)
  have hC : IsClosed (C : Set (maxCompactU s)) := isClosed_singleton.preimage
    (f := fun c : maxCompactU s ↦ c.val.val.val * (u.val.val * x)) (by fun_prop)
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  let ρ : C →* PairFock E t s →L[ℂ] PairFock E t s := (realPairWeil μ 0).comp <|
    (MonoidHom.inr _ _).comp <| (MonoidHom.mulSingle _ τ).comp <|
      (maxCompactU s).subtype.comp C.subtype
  let ε : InfinitePlace E × n × a → ℤˣ := realSigns E (homSigns t s)
  have homogeneous_zero (d : ℕ) (P : MvPolynomial (InfinitePlace E × n × a) ℂ)
      (hP : P.IsHomogeneous d) : l (polyVector ε P) = 0 := by
    let W : Submodule ℂ (PairFock E t s) := (homogeneousSubmodule _ ℂ d).map (polyVector ε)
    have : FiniteDimensional ℂ W := Module.Finite.of_fg ((homogeneousSubmodule_fg _ ℂ d).map _)
    have h_stable (c : C) : ∀ w ∈ W, ρ c w ∈ W := by
      rintro _ ⟨Q, hQ, rfl⟩
      exact realPairWeil_mulSingle_mem_map_homogeneousSubmodule τ c.val.prop hQ
    have h_fixed : ∀ w ∈ W, (∀ c : C, ρ c w = w) → w = 0 := by
      rintro _ ⟨Q, -, rfl⟩ hQ
      rw [eq_zero_of_stabilizer_fixes_polyVector (P := Q) hμ hs_pos h_negCount hu
        fun c c_mem c_fix ↦ hQ ⟨⟨c, c_mem⟩, c_fix⟩, map_zero]
    have h_cont : Continuous fun c : C ↦
        realPairWeil μ 0 (1, mulSingle τ c.val.val) (polyVector ε P) := by
      have := continuous_mulSingle (A := fun _ : InfinitePlace E ↦ U (signMatrix s)) τ
      fun_prop
    exact apply_eq_zero_of_forall_fixed_eq_zero ρ h_stable h_fixed
      (fun ⟨⟨c, c_mem⟩, c_fix⟩ ↦ l_inv c c_mem c_fix) (Submodule.mem_map_of_mem hP) h_cont
  -- a polynomial is the sum of its homogeneous components, and polynomial vectors are dense
  refine ContinuousLinearMap.ext (isClosed_property denseRange_polyVector l.isClosed_ker fun P ↦ ?_)
  rw [← P.sum_homogeneousComponent, _root_.map_sum]
  exact l.ker.sum_mem fun d _ ↦ homogeneous_zero d _ (homogeneousComponent_isHomogeneous d P)

end Rotation

open NumberField (InfinitePlace)

/-- Right translation by an element of a compact subgroup preserves the left Haar measure of a
locally compact group: the modular function is `1` on compact subgroups. -/
lemma New.Exchange.haar_map_mul_right_of_isCompact {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] {C : Subgroup H} (hC : IsCompact (C : Set H)) (k : C) :
    (haar : Measure H).map (· * (k : H)) = haar := by
  -- both sides are Haar measures, and they agree on the compact neighbourhood `A * C`, which is
  -- stable under right translation by `k`
  obtain ⟨A, hA, hCA⟩ := exists_compact_superset hC
  let K : TopologicalSpace.PositiveCompacts H := ⟨⟨A * C, hA.mul hC⟩,
    (k : H) * k, subset_interior_mul_left (Set.mul_mem_mul (hCA k.prop) k.prop)⟩
  have h_eq : (haar : Measure H).map (· * (k : H)) K = haar (K : Set H) := by
    simp [K, Set.preimage, (measurableEmbedding_mulRight _).map_apply,
      ← QuotientGroup.preimage_image_mk_eq_mul]
  rw [haarMeasure_unique (map _ _) K, h_eq, ← haarMeasure_unique]

variable {E : Type} [Field E] [CMType E] [H : WeilData E] {a b m n : Type} [Fintype a]
  [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

omit [DecidableEq b] in
/-- Let `C` be the elements of the stabiliser of an adelic frame `x'` that lie in the conjugate of
`maxCompact E s` by `u⁻¹` at the real place `τ`, with an invariant probability measure `κ`. Suppose
that only the zero functional on Fock space is invariant, for the weight `μ` of `ν`, under the
compact stabiliser of `u x'` at `τ`. Then the theta functional `θ` of the Weil representation with
characters `ν`, `δ` has mean zero over `k C u⁻¹`. -/
lemma New.Exchange.integral_theta_pairWeil_stabilizer_eq_zero {s : n → ℤˣ} {t : a → ℤˣ}
    {Y : Space E n s} {Z : Space E a t} {μ : InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (ν δ : AutChar E) [AutChar.HasWeight ν μ ψ]
    {x' : Matrix n b (𝔸 E)} {τ : InfinitePlace E} {u : U (signMatrix s)}
    (h_no_invariant_functional : ∀ l : PairFock E t s →L[ℂ] ℂ, (∀ c ∈ maxCompactU s,
      c.val.val * (u.val.val * atRealPlace x' τ) = u.val.val * atRealPlace x' τ →
        ∀ v : PairFock E t s, l (realPairWeil μ 0 (1, mulSingle τ c) v) = l v) → l = 0)
    (κ : Measure ((ConjAct.toConjAct ((mulSingle τ u⁻¹, 1) : G E s) • maxCompact E s).subgroupOf
      (stabilizer (G E s) x')))
    [IsProbabilityMeasure κ] [κ.IsMulRightInvariant] (k : stabilizer (G E s) x') (φ : 𝒮 (Z.hom Y)) :
    ∫ c, θ (Z.hom Y) (pairWeil Z Y ν δ (1, (k : G E s) *
      (((c : stabilizer (G E s) x') : G E s) * ((mulSingle τ u⁻¹, 1) : G E s))) φ) ∂κ = 0 := by
  -- The mean is a bounded functional. On data with a fixed finite part it is invariant under the
  -- compact stabiliser at `τ`, so it is zero by `h_no_invariant_functional`; such data determine
  -- it.
  let S : Subgroup (G E s) := stabilizer (G E s) x'
  let w : G E s := (mulSingle τ u⁻¹, 1)
  let C : Subgroup S := (ConjAct.toConjAct w • maxCompact E s).subgroupOf S
  have hS : IsClosed (S : Set (G E s)) :=
    isClosed_singleton.preimage (f := fun h : G E s ↦ G.adeleMatrix h * x') (by fun_prop)
  have hC : IsCompact (C : Set S) := (isCompact_maxCompact.smul _).preimage_val
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  let A (c : C) : 𝒮 (Z.hom Y) →L[ℂ] ℂ := θ (Z.hom Y) ∘L pairWeil Z Y ν δ (1, k * (c * w))
  have hA (f : 𝒮 (Z.hom Y)) : Continuous fun c : C ↦ A c f := by
    simp only [A, ContinuousLinearMap.comp_apply]
    fun_prop
  have h_apply (f : 𝒮 (Z.hom Y)) : strongIntegral κ A f = ∫ c : C, A c f ∂κ :=
    strongIntegral_apply κ A (fun f' ↦ integrable_of_compactSpace (hA f')) f
  -- the functional `v ↦ mean (v ⊗ f)` on Fock space is zero
  have h_fock_zero (f : 𝒮 (Z.hom Y)) : strongIntegral κ A ∘L (Z.hom Y).integrated.flip f = 0 := by
    refine h_no_invariant_functional _ fun c hc hcx v ↦ ?_
    let p : G E s := w * (mulSingle τ c, 1) * w⁻¹
    have hpS : p ∈ S := by
      refine matrix_ext_𝔸 (fun τ' ↦ Matrix.map_mul.trans ?_) (Matrix.map_mul.trans ?_)
      · change (p.1 τ' : Matrix n n ℂ) * atRealPlace x' τ' = atRealPlace x' τ'
        obtain rfl | h_ne := eq_or_ne τ' τ
        · simp [p, w, hcx, Matrix.mul_assoc]
        · simp [p, w, h_ne]
      · have hp_fin : (G.adeleMatrix p).map Prod.snd = 1 := by ext; simp [p, w, mul_assoc]
        exact (congrArg (· * x'.map Prod.snd) hp_fin).trans (Matrix.one_mul _)
    have hpC : (⟨p, hpS⟩ : S) ∈ C := ⟨(mulSingle τ c, 1), ⟨by simpa, by simp⟩, rfl⟩
    -- the integral is unchanged when `c'` is replaced by `c' * p`
    have h_translate (f' : 𝒮 (Z.hom Y)) :
        ∫ c' : C, A (c' * ⟨⟨p, hpS⟩, hpC⟩) f' ∂κ = ∫ c' : C, A c' f' ∂κ :=
      integral_mul_right_eq_self (A · f') _
    simpa [← pairWeil_integrated_right ν δ, h_apply, A, p, rep_apply_apply, mul_assoc] using
      h_translate _
  have h_zero : strongIntegral κ A φ = 0 :=
    Space.map_eq_zero_of_map_integrated_eq_zero (Z.hom Y) (Space.projOn_empty _ φ) fun P y _ ↦
      DFunLike.congr_fun (h_fock_zero ((Z.hom Y).finHeisenbergOp y (Z.hom Y).vacElem))
        (polyVector _ P)
  simpa [h_apply, A] using h_zero

/-- Let the splitting `D` write `X` as the sum of two dual isotropic subspaces of rank `#b` and of
`Z`, orthogonal to both. The slice at `x'` (`D.homSlice`) is the map from data on `Hom(X, Y)` to
data on `Hom(Z, Y)` that takes the value `x'` on one of the two subspaces. An element `k` of the
stabiliser of `x'` in `U(Y)` commutes with it: on the slice it acts by the Weil representation of
the smaller pair `(Z, Y)`, with the character `ν` if `δ = ν υ ^ #b`, for `υ` the character
`upsilonU1` of the Weil data. -/
lemma New.Exchange.homSlice_pairWeil_stabilizer_mul {r : m → ℤˣ} {s : n → ℤˣ} {t : a → ℤˣ}
    {X : Space E m r} {Y : Space E n s} {Z : Space E a t} (D : X.Splitting Z b) {ν δ : AutChar E}
    (hδ : δ = ν * H.upsilonU1 ^ Fintype.card b) {x' : Matrix n b (𝔸 E)}
    (k : stabilizer (G E s) x') (g : G E r) (h : G E s) (f : 𝒮 (X.hom Y)) :
    D.homSlice Y x' (pairWeil X Y δ δ (g, k * h) f) =
      pairWeil Z Y ν δ (1, k) (D.homSlice Y x' (pairWeil X Y δ δ (g, h) f)) := by
  have hk : k.1⁻¹.adeleMatrix * x' = x' := k⁻¹.2
  simpa [← hδ, -coe_units_inv, hk, Prod.mk_one_one, rep_apply_apply] using
    D.homSlice_levi Y ν δ 1 1 k x' (pairWeil X Y δ δ (g, h) f)

/-- The spaces `X`, `Y`, `Z` are Hermitian over `E` with Weil data `H`: a splitting Hecke character
`υ`, whose restriction to the norm-one ideles is `H.upsilonU1`, and a scalar `H.j` of `E` with
`conj j = -j`. Let the splitting `D` write `X` as the sum of two dual isotropic subspaces of rank
`#b` and of `Z`, orthogonal to both. (a) The weights `μ τ` are less than the number of positive
signs of `Z`; `Y` has a positive sign, and `#b` more negative signs than `Z`. (b) `ν` has weight
`μ`, with any tame part `ψ`, and `δ = ν H.upsilonU1 ^ #b`. (c) `T` is invertible and, at some real
place, not of the form `-cᴴ c` (`RepresentedBy` fails). (d) The sum over the rational frames of the
absolute values of the terms of the unfolded theta integral is integrable (`HasIntegrableTerms`).
The theta integral `thetaIntegral X Y δ δ f` integrates the kernel of `f` over `[U(Y)]`, in the Weil
representation of `(X, Y)` in which `δ` is the character of `U(1)` for both spaces: the first fixes
the action of `U(Y)`, the second that of `U(X)`. Then `centreCoeff` at `H.j • T` of this function on
`U(X)`, its Fourier coefficient along the centre of the unipotent radical of `D`, vanishes at `g`.
-/
lemma New.Exchange.centreCoeff_eq_zero_of_not_representedBy {r : m → ℤˣ} {ν : AutChar E}
    {X : Space E m r} {s : n → ℤˣ} {Y : Space E n s} {t : a → ℤˣ} {Z : Space E a t}
    {D : X.Splitting Z b} {μ : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {δ : AutChar E} {f : 𝒮 (X.hom Y)} {g : G E r} {T : Matrix b b E} [AutChar.HasWeight ν μ ψ]
    (i : n) (hμ : ∀ τ : InfinitePlace E, μ τ < negCount (-t)) (hs_pos : s i = 1)
    (h_negCount : Fintype.card b + negCount t = negCount s)
    (hδ : δ = ν * H.upsilonU1 ^ Fintype.card b) (hT_unit : IsUnit T)
    (hT_not_neg : ¬RepresentedBy (-1) (T.map toAdele)) (h_int : D.HasIntegrableTerms Y δ δ f g) :
    D.centreCoeff (H.j • T) (thetaIntegral X Y δ δ f) g = 0 := by
  -- If no rational frame has Gram matrix `T` the coefficient is an empty sum. Otherwise it is the
  -- integral of the term of one frame `x` modulo the rational stabiliser of `x`. The mean of the
  -- term over a compact subgroup `C` of the adelic stabiliser `S` gives an invariant functional
  -- on Fock space at a place `τ`, which is zero; so the integral vanishes.
  have h_integral : thetaIntegral X Y δ δ f =
      fun k ↦ ∫ h, pairTheta X Y δ δ f (k, h) * 1 ∂Y.quotMeasure := funext (by simp [thetaIntegral])
  rw [h_integral]
  obtain h_empty | ⟨x, rfl⟩ := isEmpty_or_nonempty {x : Matrix n b E | xᴴ * Y.J * x = T}
  · rw [D.centreCoeff_integral_eq_tsum h_int continuous_const T, tsum_empty]
  let x' : Matrix n b (𝔸 E) := Y.x⁻¹.val * x.map toAdele
  let S : Subgroup (G E s) := stabilizer (G E s) x'
  have hS : IsClosed (S : Set (G E s)) :=
    isClosed_singleton.preimage (f := fun h : G E s ↦ G.adeleMatrix h * x') (by fun_prop)
  have hΓS : Y.ratStabilizer x ≤ S := by
    rintro _ ⟨γ, hγ : (γ : Matrix n n E) * x = x, rfl⟩
    exact (Y.ratMap_mul_toAdele Y γ x).trans (by simp [x', hγ])
  have h_fixesLeft_one : Y.Γ.FixesLeft fun _ ↦ (1 : ℂ) := by simp
  -- a real place `τ` at which the Gram matrix is not negative, and the isometry `u` there
  obtain ⟨τ, hτ⟩ : ∃ τ : InfinitePlace E, ¬∃ c : Matrix b b ℂ,
      cᴴ * signMatrix (-1 : b → ℤˣ) * c = atRealPlace ((xᴴ * Y.J * x).map toAdele) τ :=
    not_forall.1 hT_not_neg
  rw [← gram_at_point_eq_map, ← gram_atRealPlace] at hτ
  obtain ⟨u, hu⟩ := exists_isometry_fock_functional_eq_zero τ (hμ τ) hs_pos h_negCount hτ
  -- `C` is the intersection of `S` with a conjugate of the maximal compact subgroup
  let w : G E s := (mulSingle τ u⁻¹, 1)
  let C : Subgroup S := (ConjAct.toConjAct w • maxCompact E s).subgroupOf S
  have hC : IsCompact (C : Set S) := (isCompact_maxCompact.smul _).preimage_val
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have : IsClosed (C : Set S) := hC.isClosed
  let κ : Measure C := (haar (Set.univ : Set C))⁻¹ • haar
  have : κ.IsMulRightInvariant := isMulRightInvariant_smul _
  -- as right translation by `C` keeps the Haar measure of `S`, it suffices that the term has mean
  -- zero over `C`
  have h_mean (k : S) (h : G E s) : ∫ c : C, D.thetaTerm Y δ δ f g x (↑(k * c) * h) ∂κ = 0 := by
    change ∫ c : C, θ _ (D.homSlice Y x' (pairWeil X Y δ δ (g, ↑(k * c) * h) f)) ∂κ = 0
    simp only [homSlice_pairWeil_stabilizer_mul D hδ]
    -- apply the vanishing of the mean over `k C w` to the datum transformed by `w⁻¹` and `h`
    simpa [w, rep_apply_apply, mul_assoc, Prod.mk_one_one] using
      integral_theta_pairWeil_stabilizer_eq_zero ν δ hu κ k
        (pairWeil Z Y ν δ (1, w⁻¹) (D.homSlice Y x' (pairWeil X Y δ δ (g, h) f)))
  have h_scale (k : C) : (haar : Measure S).map (· * (k : S)) = (1 : NNReal) • haar := by
    simp [haar_map_mul_right_of_isCompact hC]
  -- unfolding: the coefficient is the integral of the term modulo the rational stabiliser
  have h_unfold : D.centreCoeff (H.j • (xᴴ * Y.J * x))
        (fun k ↦ ∫ h, pairTheta X Y δ δ f (k, h) * 1 ∂Y.quotMeasure) g =
      ∫ h, D.thetaTerm Y δ δ f g x h * 1 ∂(Y.ratStabilizer x).quotMeasure :=
    (D.centreCoeff_eq_integral_ratStabilizer h_int continuous_const h_fixesLeft_one hT_unit).right
  rw [h_unfold]
  -- translation by `C` scales the measure by `d = 1`, while the mean is `a = 0` times the term
  exact integral_quotMeasure_eq_zero_of_mean volume
    (D.fixesLeft_thetaTerm_mul h_fixesLeft_one x) (by fun_prop [Splitting.thetaTerm]) hΓS κ
    (translator := fun _ c ↦ (c : S)) (fun _ ↦ measurable_subtype_coe) (d := 1) (a := 0)
    (h_scale := fun _ ↦ h_scale) zero_ne_one (h_mean := by simpa using h_mean)

end NonnegativeVanishing

end GrhPort5

-- New.Determinant.Exchange.StableSpacesStandardData
section GrhPort6

/-!
# Criteria for a function with a matched function to lie in a stable space; vanishing of lifts

Let χ be tame (`New.TameLocalChar`), and let P be a GL_n(F)-stable space of Schwartz–Bruhat
functions on n × b matrices. Let Ψ be a locally constant function that has a matched function
(`New.AreMatched`). The file gives two criteria for Ψ ∈ P in terms of the standard data
`New.stdColDatum χ s`, the function y ↦ χ⁻¹(det s y) for integral y with det s y a unit of O, and 0
otherwise.

## Main definitions and results

* `New.Exchange.match_mem_of_stdColDatum`: if P contains a standard datum multiplied by an ℕ-valued
  function that is non-zero at a suitable point, then Ψ ∈ P; the proof averages over GL_n(O).
* `New.Exchange.IntegralFrame.match_mem_of_isPrimitiveMatrix_vanishing`: if a space M contains the
  shears of a standard datum and P contains what certain functionals kill in M, then Ψ ∈ P; a Gauss
  sum of the shears lies in P, and `New.Exchange.match_mem_of_stdColDatum` applies to it.
* `New.Exchange.IsEquivariantLift.shearInvariant_stdColDatum`: the partial means
  (`New.Space.Splitting.partialMean`) of the coefficients of the image of the standard datum of the
  frame are invariant under the local shears along one more isotropic line.
* `New.Exchange.IsSelfDualTestPair`, `New.Space.Splitting.VanishesAtSelfDual`: the pairs of an index
  and a Levi component at which vanishing at self-dual lattices is tested, and that vanishing.
* `New.Exchange.IsEquivariantLift.apply_eq_zero_of_areMatched`: `𝒟` vanishes on every locally
  constant datum with a matched function, once the image of the standard datum of the frame vanishes
  at self-dual lattices.

Notions from other files:
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent invertible ϖ in O, and `New.IsValuationPair O`.
* `New.schwartzBruhat`: The space of locally constant, compactly supported complex functions that
  vanish outside a given set.
* `New.HasIntegralConductor`: The additive character ψ is continuous and has conductor O: ψ is
  trivial on tO exactly when t lies in O.
* `New.Exchange.IntegralFrame.stdDatum`: For a function G, the function equal to G(x·(K I)) at
  integral x and 0 elsewhere, with K and I two of the column blocks K, I, L of the frame.
* `New.Space.Splitting.partialMean`: the mean of a Fourier coefficient over the shifts of one more
  isotropic vector; `New.Space.Splitting.ShearInvariant` is its invariance under local shears.
-/

/-! ## Stable spaces containing a standard datum -/

namespace New.Exchange

open Matrix MeasureTheory SemilocalField schwartzBruhat IsIntMatrix Finset Function

variable {F a b m n : Type} [V : SemilocalField F] [Fintype a] [Fintype b] [DecidableEq b]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {χ : MulChar F ℂ}
  {P : Submodule ℂ (Matrix n b F → ℂ)} {Φ : Matrix a n F → ℂ} {Ψ : Matrix n b F → ℂ}
  [hχ : TameLocalChar χ] {e : b ⊕ a ≃ n} {U : Set (Matrix n b F)}

/-- Let χ be tame, let A be an integral frame (an integral basis of Fⁿ with column blocks L, K, I,
whose integral inverse has row blocks L', K', I'), and let σ order the n rows as L', K', I'. The row
datum `stdRowDatum σ χ A.dualL` sends x to χ⁻¹ of the determinant of the square matrix with rows L'
and x, ordered by σ, if that matrix is in GL_n(O), and to 0 otherwise. It equals c · χ⁻¹(det x (K
I)) at integral x with det x (K I) a unit of O, and 0 elsewhere, for a constant c of modulus 1. -/
lemma IntegralFrame.exists_stdRowDatum_eq_stdDatum (A : IntegralFrame F n m b) (σ : b ⊕ b ⊕ m ≃ n) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ stdRowDatum σ χ A.dualL =
      A.stdDatum fun x : Matrix (b ⊕ m) (b ⊕ m) F ↦ c * invOnUnits χ x.det := by
  classical
  -- Multiply `(dualL; x)` by the integral basis `P = (L K I)`, of unit determinant: the product is
  -- block triangular with diagonal blocks `1` and `x * (K I)`. The constant is `χ (det P)`.
  obtain ⟨hL', hI', hK, hL, hK', hI, hK'K, hI'K, hL'K, hK'I, hI'I, hL'I, hK'L, hI'L, hL'L⟩ :=
    A.blockRelations
  let P : Matrix n n F := (A.L.fromCols (A.K.fromCols A.I)).submatrix id σ.symm
  let Q : Matrix n n F := (A.dualL.fromRows (A.dualK.fromRows A.dualI)).submatrix σ.symm id
  have hP : IsIntMatrix O P := fun i ↦ σ.surjective.forall.2 (by simp [P, hL i, hK i, hI i])
  have hQ : IsIntMatrix O Q := σ.surjective.forall.2 (by simpa [Q] using ⟨hL', hK', hI'⟩)
  have hQP : Q * P = 1 := by simp [P, Q, ↓fromRows_mul_fromCols, ← submatrix_mul, *]
  have h_unit : IsIntegralUnit P.det :=
    (isPrimitiveMatrix_iff_int_and_unit_det.1 ⟨hP, Q, hQ, hQP⟩).2
  refine ⟨χ P.det, hχ.norm_eq_one h_unit, funext fun x ↦ if_congr ?_ ?_ rfl⟩
  · -- the square matrix with rows `dualL` and `x` is integral exactly when `x` is
    exact σ.surjective.forall.trans (by simp [IsIntMatrix, hL' _])
  · -- its determinant times `det P` is `det (x * (K I))`
    rw [invOnUnits_eq_mul_of_unit h_unit]
    simp [P, hL'K, hL'I, hL'L, ↓fromRows_mul_fromCols, ← det_mul, ← submatrix_mul]

/-- Let χ be tame (χ⁻¹ on the units of O is a primitive character of the finite ring O/ϖO) and let Ψ
be locally constant with a matched function Φ for χ over O (`AreMatched`: for k in GL_n(O), Φ at the
rows a of k⁻¹ is χ(det k) times Ψ at the columns b of k, in the order e, and both vanish
elsewhere). Then for some c, the function Ψ is invariant under translation by ϖ ^ c times integral
matrices. -/
lemma exists_pow_smul_add_eq (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched V.O e χ Φ Ψ) :
    ∃ c : ℕ, ∀ t : Matrix n b F, IsIntMatrix O t →
      ∀ y : Matrix n b F, Ψ (V.ϖ ^ c • t + y) = Ψ y := by
  classical
  -- `Ψ` is locally constant with compact support, so the `t` that fix it form an open set. It
  -- contains `0`; the integral matrices are compact and `ϖ ^ c` tends to `0`.
  obtain ⟨-, hΨ_mem, -⟩ := mem_sameSectionPairs_iff.1 (hΦΨ.mem_sameSectionPairs hχ hΨ)
  have h_translate : IsLocallyConstant fun t y : Matrix n b F ↦ Ψ (t + y) :=
    isLocallyConstant_curry hΨ_mem (· + ·) (-· + ·) neg_add_cancel_left
  have h_maps : ∀ᶠ c : ℕ in .atTop, Set.MapsTo (V.ϖ.1 ^ c • ContinuousMap.id (Matrix n b F))
      (SetLike.coe V.O).matrix {t | (fun y ↦ Ψ (t + y)) = Ψ} :=
    (V.isTopologicallyNilpotent_ϖ.smul_const (.id _)).eventually <| ContinuousMap.eventually_mapsTo
      isCompact_O.matrix (h_translate.isOpen_fiber Ψ) (by simp_intro _ _)
  exact h_maps.exists.imp fun c hc t ht ↦ congrFun (hc ht)

/-- Let χ be tame (χ⁻¹ on the units of O is a primitive character of the finite ring O/ϖO), let Φ be
a matched function of Ψ for χ over O (`AreMatched`: Φ at the rows a of k⁻¹ is χ(det k) times Ψ at
the columns b of k, for k in GL_n(O), the n indices being split as b ⊕ a by e, and both vanish
elsewhere), and let p = r · `stdColDatum χ s` with r an ℕ-valued function and s an integral matrix;
the standard datum `stdColDatum χ s` is χ⁻¹(det s y) at integral y with det s y a unit of O, and 0
elsewhere. Let x be integral with s x = 1, let Ψ be invariant under translation by ϖ ^ c times
integral matrices, and let d = ϖ ^ (-c) (1 - x (s - ϖ ^ c s)). Then Ψ(k⁻¹ x) p(d k y) =
|p(d k y)| Ψ(y) for k in GL_n(O). -/
lemma match_mul_stdColDatum_translate (hΦΨ : AreMatched V.O e χ Φ Ψ) {p : Matrix n b F → ℂ}
    {x : Matrix n b F} {s : Matrix b n F} (hx : IsIntMatrix O x) (hs : IsIntMatrix O s)
    (hsx : s * x = 1) {r : Matrix n b F → ℕ}
    (hp_eq : ∀ y : Matrix n b F, p y = r y • stdColDatum χ s y) {c : ℕ}
    (hc : ∀ t : Matrix n b F, IsIntMatrix O t → ∀ y : Matrix n b F, Ψ (V.ϖ ^ c • t + y) = Ψ y)
    {d : GL n F} (hd : d.val = (V.ϖ ^ c)⁻¹ • (1 - x * (s - V.ϖ ^ c • s)))
    (k : intGL n V.O) (y : Matrix n b F) :
    Ψ ((↑k⁻¹ : GL n F).val * x) * p ((d * k : GL n F).val * y) =
      ‖p ((d * k : GL n F).val * y)‖ * Ψ y := by
  classical
  set z : Matrix n b F := (d * k : GL n F).val * y with hz
  set k' : Matrix n n F := (↑k⁻¹ : GL n F).val with hk'
  by_cases h_zero : stdColDatum χ s z = 0
  · simp [hp_eq, h_zero]
  obtain ⟨hz_int : IsIntMatrix O z, h_prim : IsPrimitiveMatrix O (s * z)⟩ :=
    isIntMatrix_of_stdColDatum_ne_zero hs h_zero
  obtain ⟨g, hg : g ∈ intGL b O, hg_eq : g.val = s * z⟩ := isPrimitiveMatrix_iff.1 h_prim
  have h_unit : IsIntegralUnit g.val.det :=
    (isPrimitiveMatrix_iff_int_and_unit_det.1 ((isPrimitiveMatrix_iff_mem_intGL g).2 hg)).2
  -- `y` is congruent to `k⁻¹ * x * g` mod `ϖ ^ c`, where `g = s * z`, so `Ψ` agrees on the two.
  have h_congr : V.ϖ ^ c • (k' * (z - x * g.val)) + k' * x * g.val = y := by
    simp [hd, hz, hk', hg_eq, hsx, smul_sub, ← Matrix.mul_assoc, sub_sub, Matrix.mul_sub,
      Matrix.sub_mul]
  have h_int : IsIntMatrix O (k' * (z - x * g.val)) :=
    k⁻¹.prop.isIntMatrix.mul (hz_int.sub (hx.mul hg.isIntMatrix))
  have hΨy : Ψ (k' * x) = Ψ y * χ g.val.det := by
    rw [← h_congr, hc _ h_int, hΦΨ.right_mul _ hg]
  have h_value : p z = r z * (χ g.val.det)⁻¹ := by
    rw [hp_eq, stdColDatum, ite_eq_left hz_int, ← hg_eq, invOnUnits, ite_eq_left h_unit,
      nsmul_eq_mul]
  have h_norm : ‖χ g.val.det‖ = 1 := hχ.norm_eq_one h_unit
  have h_ne : χ g.val.det ≠ 0 := by simp [← norm_ne_zero_iff, h_norm]
  rw [hΨy, h_value]
  simp [h_norm, field]

/-- Let χ be tame and let P be a GL_n(F)-stable space of functions on n × b matrices that are
locally constant, compactly supported and zero outside a set U. Suppose that P contains
p = r · `stdColDatum χ s`, where `stdColDatum χ s` is the standard datum of the integral matrix s
(χ⁻¹(det s y) at integral y with det s y a unit of O, 0 elsewhere), and r is an ℕ-valued function
with r(x) ≠ 0 at an integral x with s x = 1. Then P contains every locally constant Ψ that has a
matched function Φ for χ over O (with the n indices split as b ⊕ a by e, Φ at the rows a of k⁻¹ is
χ(det k) times Ψ at the columns b of k, for k in GL_n(O), and both vanish elsewhere). -/
lemma match_mem_of_stdColDatum
    (hP_stable : ∀ g : GL n F, ∀ f ∈ P, (fun y : Matrix n b F ↦ f (g.val * y)) ∈ P)
    (hP_le : P ≤ schwartzBruhat U) (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched V.O e χ Φ Ψ)
    {p : Matrix n b F → ℂ} {x : Matrix n b F} {s : Matrix b n F} (hp : p ∈ P)
    (hx : IsIntMatrix O x) (hs : IsIntMatrix O s) (hsx : s * x = 1) (r : Matrix n b F → ℕ)
    (hp_eq : ∀ y : Matrix n b F, p y = r y • stdColDatum χ s y) (hr : r x ≠ 0) : Ψ ∈ P := by
  classical
  -- Average the translates `p (d * k * ·)` over `k` in `intGL n O` with weights `Ψ (k⁻¹ * x)`. Here
  -- `d` fixes `x` and expands the kernel of `s` by `ϖ ^ (-c)`, where `Ψ` is invariant mod `ϖ ^ c`.
  -- The average lies in `P` and is a positive multiple of `Ψ`.
  obtain ⟨c, hc⟩ := exists_pow_smul_add_eq hΨ hΦΨ
  obtain ⟨d, hd⟩ : ∃ d : GL n F, d.val = (V.ϖ ^ c)⁻¹ • (1 - x * (s - V.ϖ ^ c • s)) :=
    ⟨(V.ϖ ^ c)⁻¹ • GeneralLinearGroup.mk'' (1 - x * (s - V.ϖ ^ c • s))
      (by simp [↓det_one_sub_mul_comm x, hsx, Matrix.sub_mul]), rfl⟩
  have : CompactSpace (intGL n V.O) := isCompact_iff_compactSpace.1 (isCompact_intGL isCompact_O)
  have h_translates :
      IsLocallyConstant fun (k : intGL n V.O) (y : Matrix n b F) ↦ p ((d * k : GL n F).val * y) :=
    isLocallyConstant_curry (hP_le hp) (fun (k : intGL n V.O) y ↦ d.val * (k : GL n F).val * y)
      (fun k y ↦ (k : GL n F).inv * d.inv * y) (fun k y ↦ by simp [Matrix.mul_assoc])
      (hg := by
        have h_inv : Continuous (fun k : intGL n V.O ↦ (k : GL n F).inv) :=
          Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val)
        have h_mul : Continuous
            (fun p : intGL n V.O × Matrix n b F ↦ (p.1 : GL n F).inv * d.inv) :=
          (h_inv.comp continuous_fst).mul continuous_const
        have h_matrixMul :
            Continuous (fun q : Matrix n n F × Matrix n b F ↦ q.1 * q.2) := by fun_prop
        exact h_matrixMul.comp (h_mul.prodMk continuous_snd))
  -- The integral `I y` of `‖p (d * k * y)‖` over `k` is constant where `Ψ y ≠ 0`: these `y` are in
  -- the orbit of `x`.
  let I (y : Matrix n b F) : ℝ := ∫ k : intGL n V.O, ‖p ((d * k : GL n F).val * y)‖ ∂.haar
  have h_orbit (y : Matrix n b F) (hy : Ψ y ≠ 0) : I y = I x := by
    obtain ⟨l, hl, rfl⟩ := hΦΨ.supp_right y hy
    -- `x` is integral with an integral left inverse, so it is a column block of some `j` too.
    obtain ⟨j, hj, rfl⟩ := (isValuationPair.exists_firstCols_iff e).2 ⟨hx, s, hs, hsx⟩
    -- Substitute `k * (j / l)` for `k`: the Haar measure is right invariant.
    let q : intGL n V.O := ⟨j / l, div_mem hj hl⟩
    calc I (firstCols e l)
        = ∫ k : intGL n V.O, ‖p ((d * ↑(k * q) : GL n F).val * firstCols e l)‖ ∂.haar :=
          (integral_mul_right_eq_self _ _).symm
      _ = I (firstCols e j) := by simp [I, q, mul_firstCols, Matrix.mul_assoc]
  have h_one : p ((d * (1 : intGL n V.O) : GL n F).val * x) ≠ 0 := by
    -- the value is `r x`, as `d * x = x` and `s * x = 1`
    simp [hd, hp_eq, hsx, hx, hr, invOnUnits, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      stdColDatum]
  have h_pos : 0 < I x :=
    (h_translates.comp fun f ↦ ‖f x‖).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (.of_compactSpace _) (fun _ ↦ norm_nonneg _) (norm_ne_zero_iff.2 h_one)
  -- The weighted translate is a nonnegative multiple of `Ψ`, point by point.
  have key_eq (k : intGL n V.O) (y : Matrix n b F) :
      Ψ ((↑k⁻¹ : GL n F).val * x) * p ((d * k : GL n F).val * y) =
        ‖p ((d * k : GL n F).val * y)‖ * Ψ y :=
    match_mul_stdColDatum_translate hΦΨ hx hs hsx hp_eq hc hd k y
  have h_mem (k : intGL n V.O) : (fun y ↦ ‖p ((d * k : GL n F).val * y)‖ * Ψ y) ∈ P := by
    simpa only [← key_eq, Pi.smul_def, smul_eq_mul] using P.smul_mem _ (hP_stable (d * k) p hp)
  -- The average over `k` equals `I x • Ψ` and lies in `P`.
  have h_eq : (fun y ↦ ∫ k : intGL n V.O, (‖p ((d * k : GL n F).val * y)‖ * Ψ y : ℂ) ∂.haar) =
      I x • Ψ := by
    funext y
    rw [integral_mul_const, integral_complex_ofReal]
    obtain hy | hy := eq_or_ne (Ψ y) 0
    · simp [hy]
    · rw [Pi.smul_apply, ← h_orbit y hy, Complex.real_smul]
  rw [← P.smul_mem_iff h_pos.ne', ← h_eq]
  exact integral_mem_of_isLocallyConstant .haar
    (h_translates.comp fun f y ↦ (‖f y‖ * Ψ y : ℂ)) h_mem

omit [TameLocalChar χ] in
/-- An integral frame A is an integral n × n basis cut into column blocks K, I, L (K and L are
n × b), with integral inverse cut into row blocks K', I', L'; thus K' K = L' L = 1 and
K' L = L' K = 0. The shear y ↦ y + L z K' y by an integral z fixes the standard datum of K', which
is χ⁻¹(det K' y) at integral y with det K' y a unit of O, and 0 elsewhere. -/
lemma IntegralFrame.stdColDatum_shear_of_isIntMatrix (A : IntegralFrame F n m b)
    {z : Matrix b b F} (hz : IsIntMatrix O z) :
    (fun y : Matrix n b F ↦ stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))) =
      stdColDatum χ A.dualK := by
  classical
  have h_blocks := A.blockRelations
  funext y
  -- `dualK` does not see the shear, as `dualK * L = 0`, and the added term is integral when
  -- `dualK * y` is.
  have hK'y : A.dualK * (y + A.L * z * (A.dualK * y)) = A.dualK * y := by
    simp [Matrix.mul_add, ← Matrix.mul_assoc, h_blocks.dualK_mul_L]
  have h_add (v : Matrix n b F) (hv : IsIntMatrix O v) : IsIntMatrix O (A.L * z * (A.dualK * v)) :=
    (h_blocks.isIntMatrix_L.mul hz).mul (h_blocks.isIntMatrix_dualK.mul hv)
  have h_int : IsIntMatrix O (y + A.L * z * (A.dualK * y)) ↔ IsIntMatrix O y :=
    ⟨fun hy ↦ by simpa [hK'y] using hy.sub (h_add _ hy), fun hy ↦ hy.add (h_add y hy)⟩
  simp only [stdColDatum, hK'y]
  exact if_congr h_int rfl rfl

/-- Let π : O → R be a homomorphism to a finite ring, η a primitive character of R, φ a primitive
additive character of R with φ(π x) = ψ(ϖ⁻¹ x), and l a section of the reduction of matrices by π.
If η vanishes at the determinant of the reduction of T, then the sum over b × b matrices r over R of
η(det r) ψ(ϖ⁻¹ trace(T l(r))) is zero. -/
lemma sum_mul_addChar_lift_eq_zero {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    {π : V.O →+* R} {η : MulChar R ℂ} (h_prim : IsPrimitiveMulChar η)
    {φ : AddChar R ℂ} (hφ : φ.IsPrimitive) {ψ : AddChar F ℂ}
    (hφπ : ∀ x : V.O, φ (π x) = ψ (V.ϖ⁻¹.1 * x)) {l : Matrix b b R → Matrix b b V.O}
    (hl : ∀ r : Matrix b b R, (l r).map π = r) {T : Matrix b b V.O}
    (h_det : η (T.map π).det = 0) :
    ∑ r : Matrix b b R, η r.det * ψ (↑V.ϖ⁻¹ * (T.map Subtype.val * (l r).map Subtype.val).trace) =
      0 := by
  obtain ⟨γ, -, h_fourier⟩ := exists_matrixFourier_eq_mul_inv_det (a := b) hφ h_prim
  calc
    _ = matrixFourier φ (fun r ↦ η r.det) (T.map π) := by
      refine sum_congr rfl fun r _ ↦ congrArg _ ?_
      -- the pairing of `T` with the lift of `r` reduces to that of `T.map π` with `r`
      simpa [trace, Matrix.mul_apply, ← congrFun₂ (hl r)] using (hφπ (T * l r).trace).symm
    -- The transform at `T.map π` is a constant times `η⁻¹ (det (T.map π))`.
    _ = 0 := by simp [h_fourier _, MulChar.inv_apply_eq_inv', h_det]

/-- For tame χ with reduction π and residue character η, and a matrix N over O, the value of χ⁻¹,
cut off to the units of O, at det N is η(det π(N)). -/
lemma invOnUnits_det_eq_resChar_det (N : Matrix b b V.O) :
    invOnUnits χ (N.map Subtype.val).det = hχ.resChar (N.map hχ.reduction).det := by
  simpa [RingHom.map_det, ← V.O.subtype_apply, -Subring.subtype_apply] using
    hχ.isPrimitive_resChar_and_invOnUnits_eq.right N.det

/-- Let χ be tame: there are a reduction π of O onto a finite ring with kernel ϖO and a primitive
character η of that ring with η ∘ π equal to χ⁻¹ on units and 0 on the rest of O. Let A be an
integral frame (an integral basis with column blocks K, I, L, whose integral inverse has row blocks
K', I', L'), so that L' L = 1 and K' L = 0. The standard datum `stdColDatum χ s` of a matrix s is
χ⁻¹(det s y) at integral y with det s y a unit of O, and 0 elsewhere. For r over O and x integral,
the standard datum of L' at L r K' x - ϖ x is η(det π(r)) times the standard datum of K' at x. -/
lemma IntegralFrame.stdColDatum_mul_sub_smul (A : IntegralFrame F n m b) (r : Matrix b b V.O)
    {x : Matrix n b F} (hx : IsIntMatrix O x) :
    stdColDatum χ A.dualL (A.L * (r.map Subtype.val * (A.dualK * x)) - V.ϖ.1 • x) =
      hχ.resChar (r.map hχ.reduction).det * stdColDatum χ A.dualK x := by
  have h_blocks := A.blockRelations
  set y : Matrix n b F := A.L * (r.map Subtype.val * (A.dualK * x)) - V.ϖ.1 • x with hy
  have hy_int : IsIntMatrix O y :=
    (h_blocks.isIntMatrix_L.mul
      (.mul (fun i j ↦ (r i j).2) (h_blocks.isIntMatrix_dualK.mul hx))).sub (hx.smul ϖ_mem)
  -- With `k`, `u` the lifts of `A.dualK * x`, `A.dualL * x` to `O`, `A.dualL * y` is
  -- `r * k - ϖ • u`.
  obtain ⟨k, hk⟩ : ∃ k : Matrix b b V.O, k.map Subtype.val = A.dualK * x :=
    ⟨of fun i j ↦ ⟨(A.dualK * x) i j, h_blocks.isIntMatrix_dualK.mul hx i j⟩, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Matrix b b V.O, u.map Subtype.val = A.dualL * x :=
    ⟨of fun i j ↦ ⟨(A.dualL * x) i j, h_blocks.isIntMatrix_dualL.mul hx i j⟩, rfl⟩
  let N : Matrix b b V.O := r * k - (⟨V.ϖ.1, ϖ_mem⟩ : V.O) • u
  have hN : A.dualL * y = N.map Subtype.val := by
    simp [N, hy, ← Matrix.mul_assoc, h_blocks.dualL_mul_L, ← hk, ← hu, ← Matrix.ext_iff, Matrix.mul_apply,
      Matrix.mul_sub]
  have hϖ : hχ.reduction ⟨V.ϖ.1, ϖ_mem⟩ = 0 :=
    (hχ.reduction_surjective_and_eq_zero_iff.right _).2 (by simp)
  have hN_red : N.map hχ.reduction = r.map hχ.reduction * k.map hχ.reduction := by
    simp [N, Matrix.map_sub, Matrix.map_smul', hϖ]
  calc stdColDatum χ A.dualL y = hχ.resChar (N.map hχ.reduction).det := by
        simp [hy_int, hN, invOnUnits_det_eq_resChar_det, stdColDatum]
    _ = hχ.resChar (r.map hχ.reduction).det * stdColDatum χ A.dualK x := by
        simp [hx, ← hk, invOnUnits_det_eq_resChar_det, hN_red, stdColDatum]

/-- Let χ be tame, let ψ have conductor O, and let P be a GL_n(F)-stable space of locally constant,
compactly supported functions on n × b matrices that vanish outside a set U. The standard datum of
K' is the function S₀(y) = χ⁻¹(det K' y) at integral y with det K' y a unit of O, 0 elsewhere, and S
z is its shear y ↦ S₀(y + L z K' y), with L a block of the integral frame A and K' a block of its
inverse. Let M be a space of functions that contains all S z (`h_shear_mem`). Suppose that P
contains every f ∈ M with Λ f = 0 for all matrices T and functionals Λ such that Λ(S z) = ψ(tr T z)
Λ(S₀) for all z, and Λ(S₀) = 0 in case T is primitive, that is, integral with an integral left
inverse; for the square matrix T this means T ∈ GL_b(O) (`h_kill`). Then P contains every locally
constant Ψ that has a matched function Φ for χ over O. -/
lemma IntegralFrame.match_mem_of_isPrimitiveMatrix_vanishing
    (hP_stable : ∀ g : GL n F, ∀ f ∈ P, (fun y : Matrix n b F ↦ f (g.val * y)) ∈ P)
    (hP_le : P ≤ schwartzBruhat U) (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched V.O e χ Φ Ψ)
    (A : IntegralFrame F n m b) {ψ : AddChar F ℂ} {M : Submodule ℂ (Matrix n b F → ℂ)}
    (hψ : HasIntegralConductor ψ)
    (h_shear_mem : ∀ z : Matrix b b F,
      (fun y : Matrix n b F ↦ stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))) ∈ M)
    (h_kill : ∀ f ∈ M, (∀ (T : Matrix b b F) (Λ : (Matrix n b F → ℂ) →ₗ[ℂ] ℂ),
      (∀ z : Matrix b b F, Λ (fun y : Matrix n b F ↦
        stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))) =
        ψ (T * z).trace • Λ (stdColDatum χ A.dualK)) →
      (IsPrimitiveMatrix O T → Λ (stdColDatum χ A.dualK) = 0) → Λ f = 0) → f ∈ P) :
    Ψ ∈ P := by
  classical
  -- Sum the `S z` over `z = ϖ⁻¹ r`, `r` a matrix over the residue ring (lifted to `O`), against
  -- `η (det r)`. The functionals `Λ` kill this sum (a Gauss sum that vanishes off the units), so
  -- it lies in `P`. Its value at `-ϖ⁻¹ • y` is `stdColDatum χ A.dualL y` times the number of terms
  -- that do not vanish there; that number is not zero for `y = A.L - ϖ • A.K`, so
  -- `match_mem_of_stdColDatum` applies.
  let S (z : Matrix b b F) (y : Matrix n b F) : ℂ :=
    stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))
  -- `π : O → R` is the residue map, and `η ∘ π` is `χ⁻¹` on units and zero elsewhere.
  let R : Type := hχ.ResidueRing
  let π : V.O →+* R := hχ.reduction
  let η : MulChar R ℂ := hχ.resChar
  have h_surj : Surjective π := hχ.reduction_surjective_and_eq_zero_iff.left
  have : Fintype R := Fintype.ofFinite R
  obtain ⟨hL', -, hK, hL, -, -, hK'K, -, hL'K, -, -, -, hK'L, -, hL'L⟩ := A.blockRelations
  -- `x ↦ ψ (ϖ⁻¹ x)` descends to a primitive character `φ` of the residue ring.
  obtain ⟨φ, hφ, hφπ⟩ : ∃ φ : AddChar R ℂ, φ.IsPrimitive ∧ ∀ x : V.O, φ (π x) = ψ (V.ϖ⁻¹.1 * x) :=
    exists_primitive_residue_addChar hχ.reduction_surjective_and_eq_zero_iff hψ.right
  -- `l r` is a lift of `r` to `O`, with `l 1 = 1`.
  let l (r : Matrix b b R) : Matrix b b V.O := if r = 1 then 1 else r.map (surjInv h_surj)
  have hl (r : Matrix b b R) : (l r).map π = r := by
    ext i j
    by_cases hr : r = 1 <;> simp [l, hr, Matrix.one_apply, apply_ite π, surjInv_eq h_surj]
  let f (r : Matrix b b R) : Matrix n b F → ℂ := η r.det • S (V.ϖ.inv • (l r).map Subtype.val)
  have h_avg : ∑ r, f r ∈ P := by
    refine h_kill _ (sum_mem fun r _ ↦ M.smul_mem _ (h_shear_mem _)) ?_
    intro T Λ (hΛ : ∀ z : Matrix b b F, Λ (S z) = ψ (T * z).trace • Λ (stdColDatum χ A.dualK))
      h_unit
    by_contra h_ne
    obtain ⟨h_sum, h_std⟩ : ∑ r, η r.det * ψ (↑V.ϖ⁻¹ * (T * (l r).map Subtype.val).trace) ≠ 0 ∧
        Λ (stdColDatum χ A.dualK) ≠ 0 := by
      simpa [f, hΛ, ← mul_assoc, ← sum_mul] using h_ne
    -- `T` is integral, because `S z` is the standard datum itself for integral `z`.
    have hT : IsIntMatrix O T := by
      refine fun i j ↦ (hψ.2 (T i j)).1 fun a ha ↦ ?_
      have h_single : IsIntMatrix O (single j i a) := fun _ _ ↦ by simp [single_apply, ite_mem, ha]
      simpa [S, A.stdColDatum_shear_of_isIntMatrix h_single, h_std, trace_mul_single] using
        hΛ (single j i a)
    obtain ⟨T₀, rfl⟩ : ∃ T₀ : Matrix b b V.O, T₀.map Subtype.val = T :=
      ⟨of fun i j ↦ ⟨T i j, hT i j⟩, rfl⟩
    -- `T` is not unimodular, so the Gauss sum of index `T` is zero.
    have h_det : η (T₀.map π).det = 0 := by
      rw [← invOnUnits_det_eq_resChar_det, invOnUnits,
        ite_eq_right fun h ↦ h_std (h_unit (isPrimitiveMatrix_iff_int_and_unit_det.2 ⟨hT, h⟩))]
    exact h_sum (sum_mul_addChar_lift_eq_zero hχ.isPrimitive_resChar_and_invOnUnits_eq.left hφ hφπ
      hl h_det)
  let g : GL n F := -V.ϖ⁻¹ • 1
  -- Every nonzero term of the sum at `g * y` equals `stdColDatum χ A.dualL y`.
  have h_term (y : Matrix n b F) (r : Matrix b b R) (hr : f r (g.1 * y) ≠ 0) :
      f r (g.1 * y) = stdColDatum χ A.dualL y := by
    let x : Matrix n b F := g.1 * y + A.L * (V.ϖ.inv • (l r).map Subtype.val) *
      (A.dualK * (g.1 * y))
    have hx_int : IsIntMatrix O x := (ite_ne_right_iff.1 (right_ne_zero_of_mul hr)).1
    -- `A.dualK * x = A.dualK * (g * y)` as `A.dualK * A.L = 0`; solve the definition of `x` for
    -- `y`.
    have hy : y = A.L * ((l r).map Subtype.val * (A.dualK * x)) - V.ϖ.1 • x := by
      simp [x, g, ← Matrix.mul_assoc, hK'L, Units.smul_def, smul_smul, Matrix.mul_add]
    calc f r (g.1 * y) = η r.det * stdColDatum χ A.dualK x := rfl
      _ = stdColDatum χ A.dualL y := by rw [hy, A.stdColDatum_mul_sub_smul (l r) hx_int, hl]
  -- The sum translated by `g` is a multiple of `stdColDatum χ A.dualL`, non-zero at
  -- `A.L - ϖ • A.K`.
  have h_ne_one : f 1 (g.1 * (A.L - V.ϖ.1 • A.K)) ≠ 0 := by
    -- the term `r = 1` is `stdColDatum χ A.dualK A.K = 1` there
    simp [f, g, l, ← Units.smul_def, S, invOnUnits, hK, hK'K, hK'L, stdColDatum,
      Matrix.mul_add, Matrix.mul_sub]
  refine match_mem_of_stdColDatum hP_stable hP_le hΨ hΦΨ (hP_stable g _ h_avg)
    (hL.sub (hK.smul ϖ_mem)) hL'
    (by simp [hL'K, hL'L, Matrix.mul_sub]) (fun y ↦ #{r | f r (g.1 * y) ≠ 0}) (fun y ↦ ?_)
    (card_ne_zero.2 ⟨1, by simpa using h_ne_one⟩)
  rw [Finset.sum_apply, ← sum_filter_ne_zero]
  exact sum_eq_card_nsmul (by simpa using h_term y)

end New.Exchange

/-!
## Vanishing of an equivariant lift on the data with a matched function

`New.Exchange.IsEquivariantLift` says that `𝒟` maps local data at the places `𝔠.ramifiedPlaces`
equivariantly to automorphic functions. `New.Space.Splitting.centreCoeff` is the Fourier coefficient
along the centre of the unipotent radical of the parabolic subgroup attached to a splitting
`New.Space.Splitting`. The standard datum of the frame of a splitting `D` is `New.stdColDatum` of
the dual block `dualL` of `adaptedFrame 𝔠.readsAt D`.
-/

section StandardCoefficients

open Matrix Prod New Exchange SemilocalField G Space Splitting Gf RingHom WeilData

/-- Let `𝒟` be an equivariant lift on `M`: a linear map from functions of `m × b` matrices over the
completions at the ramified places `S = 𝔠.ramifiedPlaces` of the character `𝔠` to functions on
`U(X)` which, on the space `M` of locally constant compactly supported such functions, has
automorphic values, turns translation by the group at `S` into right translation up to a character
of the determinant, and has values right invariant under the standard level away from `S`. Let `D`
split `X` as `W₁` plus hyperbolic planes along `b` lines and be adapted (its adelic frame is
orthonormal at infinity and integral at the finite places; `adaptedFrame 𝔠.readsAt D` is this frame
read in the completions at `S`). Let `O` be the product of the rings of integers at `S`, and let
`Ψ₀ ∈ M` be the standard datum of the dual block `dualL` of that frame, the function
`y ↦ χ⁻¹(det (dualL y))` at integral `y` where this determinant is a unit, 0 elsewhere, with
`χ = 𝔠.semilocalChar`. Suppose that the Fourier coefficient `D.centreCoeff T` of `𝒟 Ψ₀` along the
centre of the unipotent radical of the parabolic of `D`, at a skew-hermitian index `T`, vanishes at
every point `(1, g)`, with `g` trivial at `S`, whenever `(invDifferentIdele E)⁻¹ • T` lies in
`GL_b(O)` at `S`. Then `𝒟` kills every locally constant datum `Ψ` that has a matched function
`Φ`. -/
lemma New.Exchange.IsEquivariantLift.apply_eq_zero_of_centreCoeff_eq_zero
    {E : Type} [Field E] [CMType E] [H : WeilData E] {n b m : Type}
    [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {r : m → ℤˣ} {μ : NumberField.InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ}
    {X : Space E m r} {W₁ : Space E n s}
    {M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ)}
    {𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ}
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) (D : X.Splitting W₁ b) [IsBaseAdapted D]
    (h_frame : stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL ∈ M)
    {p : Type} [Fintype p] {σ : b ⊕ p ≃ m} {Φ : Matrix p m (LocProd 𝔠.ramifiedPlaces) → ℂ}
    {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched O σ 𝔠.semilocalChar Φ Ψ)
    (h_coeff : ∀ T : Matrix b b E, Tᴴ = -T →
      IsPrimitiveMatrix O (((invDifferentIdele E)⁻¹.val • T.map toAdele).map (componentsAt 𝔠)) →
      ∀ g ∈ Gf.trivialOn m 𝔠.ramifiedPlaces,
        D.centreCoeff T (𝒟 (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL)) (1, g) =
          0) :
    𝒟 Ψ = 0 := by
  -- Apply `IntegralFrame.match_mem_of_isPrimitiveMatrix_vanishing` to `M ⊓ ker 𝒟`. Its functionals
  -- are the coefficients: `Λ T x` agrees on `M` with the `T`-th coefficient of `𝒟` at `x`, and a
  -- shear along the frame at `x` multiplies it by a value of the additive character.
  choose Λ hΛ using h_lift.exists_linear_centreCoeff D
  let Ψ₀ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ :=
    stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL
  let τ (T : Matrix b b E) : Matrix b b (LocProd 𝔠.ramifiedPlaces) :=
    ((invDifferentIdele E)⁻¹.val • T.map toAdele).map (componentsAt 𝔠)
  have hΛ_eq (T : Matrix b b E) (x : G E r) {f : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hf : f ∈ M) :
      Λ T x f = D.centreCoeff T (𝒟 f) x := (hΛ T x f hf).1
  have hΛ_shear (T : Matrix b b E) (x : G E r) (w : Matrix b b (LocProd 𝔠.ramifiedPlaces)) :
      let Ψ' (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ :=
        Ψ₀ (y + (x⁻¹.adeleMatrix * D.kAdelic).map
        (componentsAt 𝔠) * w * ((D.lCoord * x.adeleMatrix).map (componentsAt 𝔠) * y))
      Ψ' ∈ M ∧ Λ T x Ψ' = 𝔠.readsAt.ψ (τ T * w).trace • Λ T x Ψ₀ := (hΛ T x _ h_frame).2 w
  refine ((adaptedFrame 𝔠.readsAt D.symm).match_mem_of_isPrimitiveMatrix_vanishing
    h_lift.comp_mul_mem_ker (fun _ hf ↦ h_lift.le_schwartzBruhat hf.1) hΨ hΦΨ
    𝔠.readsAt.hasIntegralConductor_psi (M := M) (fun w ↦ ?_) (fun f hf h_kill ↦ ⟨hf, ?_⟩)).2
  · -- The shears of the standard datum lie in `M`. The frame of `D.symm` is that of `D` with its
    -- two isotropic parts exchanged.
    simpa [Ψ₀] using! (hΛ_shear 0 1 w).1
  -- By weak approximation it suffices that `𝒟 f` vanishes at `(1, g)`, `g` trivial at
  -- `𝔠.ramifiedPlaces`, and for that, that its coefficients vanish there.
  obtain ⟨h_cont, h_left⟩ := h_lift.isAutFunction hf
  refine funext ((X.weak_approximation 𝔠.ramifiedPlaces.finite_toSet).eq (fun ⟨γ, g, hg⟩ ↦ ?_)
    h_cont)
  suffices h_centre : 𝒟 f (D.radicalCentre 0 * (1, g)) = 0 by simpa [h_left] using h_centre
  refine IsDualFamily.eq_zero_of_quotMean_mul_eq_zero
    (D.isContPeriodic_radicalCentre ⟨h_cont, h_left⟩ (1, g))
    (fun T h_per ↦ ?_) 0
  -- Hermitian matrices are periods of `D.radicalCentre`, so only skew-hermitian `T` are to be
  -- tested.
  have hT : Tᴴ + T = 0 := by
    refine isDualFamily_ratMatrices.eq_zero_of_forall_eq_one _ fun Z ↦ ?_
    have h_period (x : Matrix b b (𝔸 E)) : D.radicalCentre (x + (Zᴴ + Z)) = D.radicalCentre x :=
      ext_adeleMatrix (by simp [add_sub_add_comm])
    have h_one : (stdAddChar E (T.map toAdele * (Zᴴ + Z)).trace : ℂ) = 1 :=
      h_per (Zᴴ + Z) 1 (by simp [h_period])
    simpa [↓isDualFamily_ratMatrices.add_left, ↓isDualFamily_ratMatrices.add_right,
      ← stdAddChar_inv_two_mul_add_star (trace _), ← trace_conjTranspose, add_comm,
        Z.trace_mul_comm,
      Zᴴ.trace_mul_comm] using h_one
  refine (hΛ_eq T _ hf).symm.trans (h_kill (τ T) _ (fun w ↦ ?_) fun hP ↦ ?_)
  · -- `(1, g)` is `1` at `𝔠.ramifiedPlaces`, so the frame there is that of `D`.
    have h_components (x : G E r) :
        (adeleMatrix x).map (componentsAt 𝔠) = (atPlaces 𝔠.ramifiedPlaces x.2).val := rfl
    simpa [Ψ₀, atPlaces_eq_one_of_mem_trivialOn hg, h_components] using! (hΛ_shear T (1, g) w).2
  · exact (hΛ_eq T _ h_frame).trans (h_coeff T (eq_neg_of_add_eq_zero_left hT) hP g hg)

/-- Let `S` be the set of finite places outside `𝔠.ramifiedPlaces` and its conjugate and let `e` be
the idempotent adele `idemAdele S.conjClosure`, which is `1` on `S` and `0` elsewhere. If `P` is
integral at the places of `S` and their conjugates and the hermitian `Q` is integral at
`𝔠.ramifiedPlaces`, then `e • P + (1 - e) • Q` has integral finite part. -/
lemma New.Exchange.SplitTameChar.isIntMatrix_glue_hermitian {E : Type} [Field E] [CMType E]
    {μ : NumberField.InfinitePlace E → ℤ} (𝔠 : SplitTameChar E μ) {ι : Type*} [Fintype ι]
    {S : Set (FinPlace E)} (hS : S = (𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ)
    {P Q : Matrix ι ι (𝔸 E)} (hQ : Qᴴ = Q) (P_int : IsIntMatrix (closureIntegers S) P)
    (Q_int : IsIntMatrix O (Q.map (componentsAt 𝔠))) :
    let e : 𝔸 E := idemAdele S.conjClosure
    IsIntMatrix (Ô E) ((e • P + (1 - e) • Q).map Prod.snd) := by
  subst hS
  intro e i j
  -- at a place conjugate to one of `𝔠.ramifiedPlaces`, the entry `Q i j` is the conjugate of
  -- `Q j i`
  have entry_int (v : FinPlace E)
      (hv : v ∉ ((𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ).conjClosure) :
      Valued.v ((Q i j).snd v) ≤ 1 := by
    obtain hv | hv : v ∈ 𝔠.ramifiedPlaces ∨ star v ∈ 𝔠.ramifiedPlaces :=
      Set.notMem_compl_iff.1 fun h ↦ hv (Or.inl h)
    · exact Q_int i j ⟨v, hv⟩ trivial
    · rw [← hQ]
      exact (v_star_apply ..).trans_le (Q_int j i ⟨star v, hv⟩ trivial)
  have entry_int' (v : FinPlace E)
      (hv : v ∈ (((𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ).conjClosure)ᶜ) :
      Valued.v ((Q i j).snd v) ≤ 1 := entry_int v (Set.mem_compl_iff _ _ |>.mp hv)
  exact add_mem (P_int i j) (by simpa [e, ← idem_compl, idem_mul_mem_Ô] using entry_int')

/-- The pairs `(T, q)` of an index `T` and a point `q` of `GL_b(𝔸)` at which vanishing at self-dual
lattices is tested, for a hermitian space `V'` over the CM field `E` with form `V'.J`, signs `t'`
and adelic frame `V'.x`. Either (a) `T = V'.J` and `q = scaleIdele E • V'.x * Y` (`scaleIdele E` is
the idele of `WeilData E` that makes `Ô` self-dual), where the finite part of `Y` times some
`k ∈ GL_b(Ô)` is unitary for the form `1` (`U 1`), so that the columns of `V'.x * Y` span a lattice
that is self-dual for `T`; or (b) `T` is invertible and not of the form `aᴴ diag(t') a` at some
infinite place, and `q` is arbitrary. -/
def New.Exchange.IsSelfDualTestPair {E : Type} [Field E] [CMType E] [H : WeilData E]
    {b : Type} [Fintype b] [DecidableEq b] {t' : b → ℤˣ} (V' : Space E b t') (T : Matrix b b E)
    (q : GL b (𝔸 E)) : Prop :=
  (∃ Y : GL b (𝔸 E), ∃ k ∈ intGL b (Ô E),
    scaleIdele E • V'.x * Y = q ∧
      Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) * k ∈ U 1 ∧ V'.J = T) ∨
  IsUnit T ∧ ¬RepresentedBy t' (T.map toAdele)

/-- Let `D` be a splitting of the space `X` (indices `m`, signs `r`) as `W₁` (indices `n`, signs
`s`) plus hyperbolic planes along `b` lines. A function `f` on `U(X)` vanishes at self-dual lattices
if its Fourier coefficient along the centre of the unipotent radical of the parabolic of `D`, at the
index `j • T` (`j` is the fixed skew element of `WeilData E`), vanishes at each point
`D.radicalElement c z * D.levi (q, g)` of that parabolic (a radical element times the Levi element
of `q ∈ GL_b(𝔸)` and `g ∈ U(W₁)`) for which `(T, q)` is a test pair for `V'`
(`IsSelfDualTestPair`). -/
def New.Space.Splitting.VanishesAtSelfDual
    {E : Type} [Field E] [CMType E] [H : WeilData E] {n b m : Type}
    [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s}
    (D : X.Splitting W₁ b) {t' : b → ℤˣ} (V' : Space E b t') (f : G E r → ℂ) : Prop :=
  ∀ (T : Matrix b b E) (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E))
      (g : G E s),
    IsSelfDualTestPair V' T q → D.centreCoeff (H.j • T) f (D.radicalElement c z * D.levi (q, g)) = 0

/-- Let `D` be a splitting of `X` over `W₁` along `b` lines, let `j` be the fixed skew element of
`WeilData E` and `scaleIdele E` its idele that makes `Ô` self-dual. Let `f` be an automorphic
function that vanishes at self-dual lattices, tested on the pairs of a hermitian space `V'` with
Gram matrix `V'.J`, adelic frame `V'.x` and signs `t'`: its Fourier coefficient `D.centreCoeff`
along the centre of the unipotent radical, at the index `j • T`, vanishes at the points
`D.radicalElement c z * D.levi (q, g)` if (a) `T = V'.J` and `q = scaleIdele E • V'.x * Y`, where
the finite part of `Y` times some `k ∈ GL_b(Ô)` is unitary, or (b) `T` is invertible and at some
infinite place not of the form `aᴴ diag(t') a`. Let `det β ≠ 0`, and let the columns of `q * k`,
with `k ∈ GL_b(Ô)`, be orthonormal for `β` at the finite places. Then the coefficient at `j • β`
vanishes at `D.radicalElement l z * D.levi (scaleIdele E • q, g)`. -/
lemma New.Space.Splitting.centreCoeff_eq_zero_of_orthonormal
    {E : Type} [Field E] [CMType E] [H : WeilData E] {n b m : Type}
    [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {r : m → ℤˣ} {X : Space E m r} {W₁ : Space E n s} (D : X.Splitting W₁ b)
    {t' : b → ℤˣ} (V' : Space E b t') {f : G E r → ℂ} (h_aut : IsAutFunction X f)
    (h_van : D.VanishesAtSelfDual V' f) {β : Matrix b b E} (hdet : β.det ≠ 0) {q : GL b (𝔸 E)}
    {k : GL b (𝔸f E)} (k_int : k ∈ intGL b (Ô E))
    (h_orth : k.valᴴ * ((q.valᴴ * (β.map toAdele * q.val)).map Prod.snd * k.val) = 1)
    (l : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (g : G E s) :
    D.centreCoeff (H.j • β) f (D.radicalElement l z * D.levi (scaleIdele E • q, g)) = 0 := by
  have hβ : IsUnit β := by simpa [isUnit_iff_isUnit_det] using hdet
  obtain h_real | h_real := em' (RepresentedBy t' (β.map toAdele))
  · -- case (b) of a test pair
    exact h_van _ _ _ _ _ (.inr ⟨hβ, h_real⟩)
  -- Now `β` has frames of signs `t'` at infinity and the orthonormal frame `q * k` at the finite
  -- places. By Landherr's theorem `β = cᴴ * V'.J * c` for a rational `c`, and the adelic frame of
  -- `β` is `c⁻¹ * V'.x * w` with `w` unitary (`hw`).
  choose a ha using h_real
  have a_unit (v : NumberField.InfinitePlace E) : IsUnit (a v) :=
    isUnit_of_mul_isUnit_right ((ha v).substr (hβ.map (mapMatrix _)))
  have h_infinite (v : NumberField.InfinitePlace E) :
      ((a_unit v).unit⁻¹).valᴴ * atRealPlace (β.map toAdele) v * ((a_unit v).unit⁻¹).val =
        signMatrix t' := gram_inv_of_gram_eq (ha v)
  have h_finite : (q.map (.snd ..) * k).valᴴ * β.map (↑) * (q.map (.snd ..) * k).val = 1 := by
    simpa [← coe_snd, mul_assoc] using! h_orth
  obtain ⟨c, w, rfl : _ = β, hw, -⟩ :=
    V'.exists_x_eq_and_ratEmbed_conj_eq ⟨β, _, gram_mkAdelicGL h_infinite h_finite⟩
  -- Move `c` from the index to the point (`centreCoeff_rat_mul` for the rational point
  -- `D.levi (c, 1)`), then commute that point past the radical: the new Levi part is
  -- `scaleIdele E • (c * q)`.
  rw [← smul_mul, ← mul_smul_comm,
    ← centreCoeff_rat_mul _ h_aut _ (levi_mem_Gamma _ _ (one_mem _)) _ (actsOnFrame_levi ..),
    ← mul_assoc, levi_conj_radicalElement, mul_assoc, ← map_mul]
  refine h_van _ _ _ _ _
    (.inl ⟨V'.x⁻¹ * (c.map toAdele * q), k, k_int, Units.ext (by simp), ?_, rfl⟩)
  -- The finite part of `V'.x⁻¹ * c * q * k` is that of the unitary point `w`, which is in `U 1`.
  have h_snd := congrArg (GeneralLinearGroup.map (.snd _ (𝔸f E))) (inv_mul_eq_of_eq_mul hw)
  convert w.2.2
  simpa [mul_assoc] using! h_snd

section PartialMeans

variable {E : Type} [Field E] [CMType E] [H : WeilData E] {n a b m : Type} [Fintype n]
  [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m]
  [DecidableEq m]
variable {s : n → ℤˣ} {t : a → ℤˣ} {r : m → ℤˣ} {μ : NumberField.InfinitePlace E → ℤ}
  {𝔠 : SplitTameChar E μ} {X : Space E m r} {W₁ : Space E n s} {W : Space E a t}

/-- Let `𝒟` be an equivariant lift on `M` and let `ν ∈ U(X)` have matrix `1 + e u c - ē N`, with
`c u = 0`, `e` the idempotent of `𝔠.ramifiedPlaces` and `N` any matrix, so that `ν` is `1 + u c` at
`𝔠.ramifiedPlaces`. Let `A` split one isotropic line off `X`, leaving `W₀`, let `B` split `b` planes
off `W₀`, leaving `W`, and let `D` split `X` over `W₁`. For `Ψ ∈ M`, let `Ψ' y = Ψ (g y)`, with `g`
the component of `x⁻¹ ν x` at `𝔠.ramifiedPlaces`. Then `Ψ' ∈ M`, and the partial mean of `𝒟 Ψ'` at
`x` equals that of `𝒟 Ψ` at `ν⁻¹ x`. -/
lemma New.Exchange.IsEquivariantLift.partialMean_shear
    {M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ)}
    {𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ}
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) {W₀ : Space E ((b ⊕ b) ⊕ a) (hyperbolicSigns b ⊕ᵥ t)}
    (A : X.Splitting W₀ Unit) (B : W₀.Splitting W b) (D : X.Splitting W₁ b) (T : Matrix b b E)
    {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ} (hΨ : Ψ ∈ M) {ν : G E r}
    {u : Matrix m Unit (𝔸 E)} {c : Matrix Unit m (𝔸 E)} {N : Matrix m m (𝔸 E)}
    (hν : ν.adeleMatrix = 1 + ((idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • (u * c) -
      star (idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • N))
    (hc : c * u = 0) (x : G E r) :
    let Ψ' (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ :=
      Ψ (y + (x⁻¹.adeleMatrix * u).map (componentsAt 𝔠) *
        ((c * x.adeleMatrix).map (componentsAt 𝔠) * y))
    Ψ' ∈ M ∧ A.partialMean B D T (𝒟 Ψ') x = A.partialMean B D T (𝒟 Ψ) (ν⁻¹ * x) := by
  intro Ψ'
  obtain ⟨h_mem, h_shift⟩ : Ψ' ∈ M ∧ ∀ y : G E r, 𝒟 Ψ' (y * x) = 𝒟 Ψ (y * (ν⁻¹ * x)) :=
    h_lift.apply_shear hΨ hν hc x
  have h_assoc (y y' : G E r) : 𝒟 Ψ' (y * (y' * x)) = 𝒟 Ψ (y * (y' * (ν⁻¹ * x))) := by
    simpa only [mul_assoc] using h_shift (y * y')
  exact ⟨h_mem, by simp only [partialMean, centreCoeff, h_assoc]⟩

/-- Let `𝒟` be an equivariant lift on `M`. Let `A` split one isotropic line off `X`, `B` split `b`
planes off what remains and `D` split `X` over `W₁`, and let the adelic isotropic frame `kAdelic` of
`D` be the image under the embedding `A.iAdelic` of that of `B`. At each point `x`, the map
`Ψ ↦ A.partialMean B D T (𝒟 Ψ) x` on `M` is the restriction of a linear form `L`, and `L` is
invariant on `M` under composition with `y ↦ y + u w l y` for all rows `w`. Here `u` and `l` are the
components at the ramified places of `x⁻¹ A.kAdelic` (the isotropic vector of `A`) and of
`D.lCoord x`. -/
lemma New.Exchange.IsEquivariantLift.exists_linear_partialMean
    {M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ)}
    {𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ}
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) {W₀ : Space E ((b ⊕ b) ⊕ a) (hyperbolicSigns b ⊕ᵥ t)}
    {A : X.Splitting W₀ Unit} {B : W₀.Splitting W b} {D : X.Splitting W₁ b}
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (T : Matrix b b E) (x : G E r) :
    ∃ L : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] ℂ, ∀ Ψ ∈ M,
      L Ψ = A.partialMean B D T (𝒟 Ψ) x ∧
      ∀ w : Matrix Unit b (LocProd 𝔠.ramifiedPlaces),
        L (fun y : Matrix m b (LocProd 𝔠.ramifiedPlaces) ↦
          Ψ (y + (x⁻¹.adeleMatrix * A.kAdelic).map (componentsAt 𝔠) *
            (w * ((D.lCoord * x.adeleMatrix).map (componentsAt 𝔠) * y)))) = L Ψ := by
  let L₀ : M →ₗ[ℂ] ℂ :=
    { toFun Ψ := A.partialMean B D T (𝒟 Ψ) x
      map_add' Ψ Φ := by
        simpa using partialMean_add hD (h_lift.isAutFunction Ψ.2) (h_lift.isAutFunction Φ.2) x
      map_smul' := by simp [partialMean, centreCoeff, ← quotMean_const_mul, mul_left_comm] }
  obtain ⟨L, hL₀ : L ∘ₗ M.subtype = L₀⟩ := L₀.exists_extend
  have hL (Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) (hΨ : Ψ ∈ M) :
      L Ψ = A.partialMean B D T (𝒟 Ψ) x := LinearMap.congr_fun hL₀ ⟨Ψ, hΨ⟩
  refine ⟨L, fun Ψ hΨ ↦ ⟨hL Ψ hΨ, fun w ↦ ?_⟩⟩
  -- Lift `w` to an adelic row `N`. The shift `ν` by the part of `N` on `𝔠.ramifiedPlaces` acts on
  -- the datum by the given map, and it fixes the partial mean.
  obtain ⟨N, rfl⟩ : ∃ N : Matrix Unit b (𝔸 E), N.map (componentsAt 𝔠) = w :=
    ⟨w.map (0, adeleOfLocal _ ·), ext fun i j ↦ evalPlaces_adeleOfLocal _ (w i j)⟩
  let e : 𝔸 E := idemAdele 𝔠.ramifiedPlaces
  let ν : G E r := A.symm.lineShift B (e • N)
  have h_coord : D.lCoord = B.lCoord * A.iCoord := lCoord_eq_lCoord_mul_iCoord hD
  have h_mat : ν.adeleMatrix =
      1 + (e • (A.kAdelic * (N * D.lCoord)) - star e • (D.kAdelic * (Nᴴ * A.lCoord))) := by
    simp [ν, lineShift, hD, h_coord, comp_kAdelic, fromBlocks_conjTranspose, sub_eq_add_neg,
      Matrix.mul_add, Matrix.add_mul, fromCols_mul_fromBlocks, fromCols_mul_fromRows,
      Matrix.mul_assoc]
  obtain ⟨h_mem, h_mean⟩ := h_lift.partialMean_shear A B D T hΨ h_mat
    (by simp [h_coord, Matrix.mul_assoc]) x
  simp only [Matrix.mul_assoc N, Matrix.map_mul, Matrix.mul_assoc (N.map _)] at h_mem h_mean ⊢
  -- the shift `ν` fixes the partial mean
  rw [hL _ h_mem, hL _ hΨ, h_mean,
    ← partialMean_lineShift_symm_mul hD (h_lift.isAutFunction hΨ) (e • N) (ν⁻¹ * x),
    mul_inv_cancel_left]

/-- Invariance under shears. Let `𝒟` be an equivariant lift on `M` and `f = 𝒟 Ψ₀`, where `Ψ₀ ∈ M` is
the standard datum of the adapted splitting `D` (frame orthonormal at infinity and integral at the
finite places): `y ↦ χ⁻¹(det (dualL y))` on integral `y` with unit determinant, 0 elsewhere, for the
dual block `dualL` of the frame of `D` read at the ramified places and `χ = 𝔠.semilocalChar`. Let
`A` split one isotropic line off `X`, leaving the sum `hyperbolicSum b W` of `b` hyperbolic planes
and `W`, so that the frame of `D` is the image under `A` of the frame of the tautological splitting
`removePlanes b W` of those planes (`hA`). Let `S` be the set of finite places outside
`𝔠.ramifiedPlaces` and its conjugate (`hS`), and let `g` fix the frame of `D` at all places outside
`S`. Then, for every `T`, the partial mean of `f` takes the same value at `g` and `ν * g`, for each
`ν` that is `1 + u c` at `𝔠.ramifiedPlaces` and `1` away from `𝔠.ramifiedPlaces` and its conjugate,
where `u` is the isotropic vector of `A` and `c u = 0`. -/
lemma New.Exchange.IsEquivariantLift.shearInvariant_stdColDatum
    {M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ)}
    {𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ}
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) (D : X.Splitting W₁ b) [IsBaseAdapted D]
    (h_frame : stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL ∈ M) (T : Matrix b b E)
    (A : X.Splitting (hyperbolicSum b W) Unit)
    (hA : D.kAdelic = A.iAdelic * (removePlanes b W).kAdelic)
    {S : Set (FinPlace E)} (hS : S = (𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ) (g : G E r)
    (hg : g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure)) :
    A.ShearInvariant (removePlanes b W) D T
      (𝒟 (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL))
      (idemAdele (star ⁻¹' (𝔠.ramifiedPlaces : Set (FinPlace E)))) g := by
  -- The partial mean at `ν * g` is a linear form `Λ` in the datum, and `ν` acts on the datum by a
  -- shear. The maps `y ↦ y + k w dualL y` along the line `k` of `A` fix `Λ`, so the shear fixes its
  -- value at `Ψ` (`map_shear_stdColDatum_eq`).
  intro ν c N hc hν
  -- At `𝔠.ramifiedPlaces`, neither `g` nor `ν` changes the coordinates that the datum reads.
  let e : 𝔸 E := idemAdele S.conjClosure
  have lCoord_g : (1 - e) • D.lCoord = (1 - e) • (D.lCoord * g.adeleMatrix) := by
    -- conjugate-transpose `g * (1 - e) • k = (1 - e) • k` and use that `g` is unitary
    have h_conj : (g.adeleMatrix * (1 - e) • D.kAdelic)ᴴ * (stdForm E r * g.adeleMatrix) =
        ((1 - e) • D.kAdelic)ᴴ * (stdForm E r * g.adeleMatrix) := by
      rw [mem_frameStabilizer.1 hg]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.adeleMatrixᴴ,
      conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix] at h_conj
    simpa only [e, conjTranspose_smul, star_sub, star_one, star_idemAdele_conjClosure,
      Matrix.smul_mul,
      ← Matrix.mul_assoc, lCoord] using h_conj
  have h_coord : D.lCoord = (removePlanes b W).lCoord * A.iCoord := lCoord_eq_lCoord_mul_iCoord hA
  have L'_eq :
      (adaptedFrame 𝔠.readsAt D).dualL = (D.lCoord * (ν * g).adeleMatrix).map (componentsAt 𝔠) := by
    rw [h_coord]
    funext i j ⟨u, hu⟩
    have h_entry : (D.lCoord i j).2 u = ((D.lCoord * g.adeleMatrix) i j).2 u := by
      simpa [e, hS, 𝔠.star_notMem, hu] using congrArg (fun Y ↦ (Y i j).2 u) lCoord_g
    -- at `u` the matrix of `ν` is `1 + A.kAdelic * c`, and `A.iCoord * A.kAdelic = 0`
    simpa [lCoord.eq_1 D, componentsAt, adaptedFrame, 𝔠.star_notMem, hu, hν, hA,
      Matrix.mul_assoc, add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub] using h_entry
  let Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ :=
    stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL
  let k : Matrix m Unit (LocProd 𝔠.ramifiedPlaces) :=
    ((ν * g)⁻¹.adeleMatrix * A.kAdelic).map (componentsAt 𝔠)
  let Ψ' (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ :=
    Ψ (y + k * ((c * (ν * g).adeleMatrix).map (componentsAt 𝔠) * y))
  obtain ⟨Λ, hΛ⟩ := h_lift.exists_linear_partialMean hA T (ν * g)
  -- `star` of the idempotent adele of a set of places is the idempotent adele of the conjugate set
  have h_star_idemAdele (S' : Set (FinPlace E)) :
      star (idemAdele S' : 𝔸 E) = idemAdele (star ⁻¹' S') := by
    simp [idemAdele, Prod.star_def, star_idem]
  have h_starInv (S' : Set (FinPlace E)) : star ⁻¹' (star ⁻¹' S') = S' := by
    ext x; simp
  have hν' : ν.adeleMatrix = 1 + ((idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • (A.kAdelic * c) -
      star (idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • N) := by
    rw [hν]
    simp only [h_star_idemAdele, h_starInv]
  obtain ⟨Ψ'_mem : Ψ' ∈ M, mean_shear⟩ :=
    h_lift.partialMean_shear A (removePlanes b W) D T h_frame hν' hc (ν * g)
  have Λ_translate (Φ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) (hΦ : Φ ∈ M)
      (w : Matrix Unit b (LocProd 𝔠.ramifiedPlaces)) :
      Λ (fun y ↦ Φ (y + k * (w * ((adaptedFrame 𝔠.readsAt D).dualL * y)))) = Λ Φ := by
    simpa only [L'_eq] using (hΛ Φ hΦ).2 w
  obtain ⟨L'_mul_k, c_mul_k⟩ : (adaptedFrame 𝔠.readsAt D).dualL * k = 0 ∧
      (c * (ν * g).adeleMatrix).map (componentsAt 𝔠) * k = 0 := by
    simp [k, L'_eq, h_coord, hc, ← Matrix.map_mul, ← adeleMatrix_mul, ← (adeleMatrix _).mul_assoc,
      Matrix.mul_assoc]
  have Λ_shear : Λ Ψ' = Λ Ψ :=
    map_shear_stdColDatum_eq (adaptedFrame 𝔠.readsAt D).blockRelations.isIntMatrix_dualL L'_mul_k
      c_mul_k
      h_lift.le_schwartzBruhat Λ_translate h_frame Ψ'_mem
  calc A.partialMean (removePlanes b W) D T (𝒟 Ψ) (ν * g)
      = Λ Ψ' := by rw [Λ_shear, (hΛ Ψ h_frame).1]
    _ = A.partialMean (removePlanes b W) D T (𝒟 Ψ') (ν * g) := (hΛ Ψ' Ψ'_mem).1
    _ = A.partialMean (removePlanes b W) D T (𝒟 Ψ) (ν⁻¹ * (ν * g)) := mean_shear
    _ = _ := by rw [inv_mul_cancel_left]

end PartialMeans

/-- Self-dual lattices suffice. Let `𝒟` be an equivariant lift on `M` (a linear map from data at the
ramified places `S = 𝔠.ramifiedPlaces` to functions on `U(X)`, automorphic and `S`-equivariant on
`M`). Let `D` and `D₁` be adapted splittings of `X` over `W₁` along `b` lines and of `W₁` over `W`
along one line; the extra line `D₁` gives the shears under which the partial means are invariant.
Let `f = 𝒟 Ψ₀` for the standard datum `Ψ₀ ∈ M`: `y ↦ χ⁻¹(det (dualL y))` at integral `y` with unit
determinant, 0 elsewhere, for the dual block `dualL` of the frame of `D` read at `S` and
`χ = 𝔠.semilocalChar`. Suppose that `f` vanishes at self-dual lattices along `D`, tested on the
pairs of the hermitian space `V'` with form `V'.J`. Then `𝒟` maps to zero every locally constant
datum `Ψ` that has a matched function `Φ`. -/
theorem New.Exchange.IsEquivariantLift.apply_eq_zero_of_areMatched
    {E : Type} [Field E] [CMType E] [H : WeilData E] {n a b m : Type}
    [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype m] [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {r : m → ℤˣ}
    {μ : NumberField.InfinitePlace E → ℤ} {𝔠 : SplitTameChar E μ}
    {X : Space E m r} {W₁ : Space E n s} {W : Space E a t}
    {M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ)}
    {𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ}
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) (D : X.Splitting W₁ b) (D₁ : W₁.Splitting W Unit)
    [IsBaseAdapted D] [IsBaseAdapted D₁] {t' : b → ℤˣ} (V' : Space E b t')
    (h_van : D.VanishesAtSelfDual V'
      (𝒟 (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL)))
    (h_frame : stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL ∈ M)
    {p : Type} [Fintype p] {σ : b ⊕ p ≃ m} {Φ : Matrix p m (LocProd 𝔠.ramifiedPlaces) → ℂ}
    {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched O σ 𝔠.semilocalChar Φ Ψ) :
    𝒟 Ψ = 0 := by
  -- It is enough that the coefficients along `D` of the image under `𝒟` of the standard datum of
  -- the frame vanish at the indices `T` for which `invDifferentIdele⁻¹ T` is unimodular at
  -- `𝔠.ramifiedPlaces`.
  refine h_lift.apply_eq_zero_of_centreCoeff_eq_zero D h_frame hΨ hΦΨ fun T hT hP g₀ hg₀ ↦ ?_
  let f : G E r → ℂ := 𝒟 (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL)
  have h_aut : IsAutFunction X f := h_lift.isAutFunction h_frame
  -- The index is skew-hermitian and invertible. By the invariance under shears it suffices to
  -- show vanishing at the points of the parabolic where the Gram matrix is unimodular; there
  -- `centreCoeff_eq_zero_of_orthonormal` applies.
  obtain ⟨-, hdet_unit⟩ := isPrimitiveMatrix_iff_int_and_unit_det.1 hP
  have hdet : T.det ≠ 0 := fun h_zero ↦ by
    simp [← mapMatrix_apply, ← map_det, h_zero] at hdet_unit
  -- Remove the extra line first: `A` splits `X` over `W` plus `b` planes, and the
  -- frame of `D` is that of these planes.
  obtain ⟨A : X.Splitting (hyperbolicSum b W) Unit, hA, hA_comp, -⟩ :=
    exists_isBaseAdapted_comp_removePlanes (D.comp D₁) (.sumComm ..)
  have hD_frame : D.kAdelic = A.iAdelic * (removePlanes b W).kAdelic := by
    have h_cols : (A.comp (removePlanes b W)).kAdelic =
        (D.comp D₁).kAdelic.submatrix _root_.id (Equiv.sumComm Unit b) := by
      rw [kAdelic, hA_comp]; rfl
    simp only [comp_kAdelic] at h_cols
    exact (congrArg toCols₂ h_cols).symm
  -- Take for `S` the places outside `𝔠.ramifiedPlaces` and its conjugate, and the shears for
  -- `star 𝔠.ramifiedPlaces`.
  set S : Set (FinPlace E) := (𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ
  have h_level : HasLevel f (stdLevel E m ⊓ supportedOn m S) :=
    supportedOn_compl.substr (h_lift.invariant_off _ h_frame)
  have hg₀_supp : g₀ ∈ supportedOn m S := supportedOn_compl.ge hg₀
  refine centreCoeff_eq_zero_of_unimodular h_level h_aut A _ hD_frame hdet (.star 𝔠.nonempty)
    (h_lift.shearInvariant_stdColDatum D h_frame T A hD_frame rfl)
    (h_lift.shearInvariant_stdColDatum D h_frame T A.symm hD_frame rfl)
    (fun x γ hx hγ ↦ ?_) (mem_frameStabilizer_of_mem_supportedOn hg₀_supp)
  obtain ⟨C_int, C', C'_int, hC'⟩ := hγ
  -- Let `τ` be the normalised index `invDifferentIdele⁻¹ T`, and write `x` as a point
  -- `D.radicalElement l z * D.levi (q₀, g)` of the parabolic.
  let τ : GL b (𝔸 E) :=
    (invDifferentIdele E)⁻¹ • (GeneralLinearGroup.mkOfDetNeZero T hdet).map toAdele
  have hτ : τ.1ᴴ = τ := by simp [τ, hT, Units.smul_def, star_invDifferentIdele_inv, Matrix.map_neg]
  obtain ⟨l, z, q₀, g, rfl, hq₀, -⟩ := D.exists_eq_radicalElement_mul_levi hx
  -- The Gram matrix `siegelBracket T q₀` is `siegelBracket T γ` on `S` and `τ` off `S`, so it is
  -- unimodular at all finite places.
  let e : 𝔸 E := idemAdele S.conjClosure
  let Q : Matrix b b (𝔸 E) := e • siegelBracket T γ + (1 - e) • τ.1
  have Q_prim : IsPrimitiveMatrix (Ô E) (Q.map snd) := by
    have τ_inv_int := ((isPrimitiveMatrix_iff_mem_intGL (τ.map _)).1 hP).isIntMatrix_inv
    refine ⟨𝔠.isIntMatrix_glue_hermitian (S := S) rfl hτ C_int hP.1, _,
        𝔠.isIntMatrix_glue_hermitian (S := S) rfl ?_ C'_int τ_inv_int, ?_⟩
    -- the inverse glues `C'` and `τ⁻¹`: show that `τ⁻¹` is hermitian and compute the product
    · simp [hτ, conjTranspose_nonsing_inv]
    · simp [Q, e, ← coe_snd, ← Matrix.map_mul, sub_mul, hC', mul_add, add_mul, smul_smul, mul_sub]
  have Q_eq : Q = siegelBracket T q₀.1 := by
    simp [Q, e, S, hq₀, siegelBracket, τ, mul_comm, smul_smul, Units.smul_def, mul_sub, add_mul,
      mul_add]
  have Q_herm : (Q.map snd)ᴴ = Q.map snd := by
    simp [Q, e, ← conjTranspose_map _ snd_star, siegelBracket, hτ, hT, mul_assoc,
      star_invDifferentIdele_inv, Matrix.map_neg]
  -- a unimodular hermitian matrix over `Ô E` has an integral orthonormal basis `k`
  obtain ⟨k, k_int, h_orth⟩ := exists_orthonormal_Ô ⟨Q_herm, isPrimitiveMatrix_iff.1 Q_prim⟩
  -- With `T = j • β` and `q₀ = scaleIdele • q`, the columns of `q * k` are orthonormal for `β`.
  obtain ⟨β, rfl⟩ : ∃ β : Matrix b b E, H.j • β = T := MulAction.surjective₀ H.j_ne_zero T
  obtain ⟨q, rfl⟩ : ∃ q : GL b (𝔸 E), scaleIdele E • q = q₀ := MulAction.surjective _ q₀
  have δ_eq : (scaleIdele E).1 * (toAdele H.j * star (scaleIdele E).1) = invDifferentIdele E := by
    simp [invDifferentIdele, mul_left_comm, mul_assoc]
  have hβ_det : β.det ≠ 0 := by simpa [j_ne_zero] using hdet
  have h_orth_β : k.valᴴ * ((q.valᴴ * (β.map toAdele * q.val)).map Prod.snd * k.val) = 1 := by
    simpa [Q_eq, siegelBracket, δ_eq, Units.smul_def, map_smul', smul_smul, mul_assoc] using h_orth
  exact D.centreCoeff_eq_zero_of_orthonormal V' h_aut h_van hβ_det k_int h_orth_β l z g

end StandardCoefficients

end GrhPort6
