module

public import Lib.PadicComparison.Crystalline.DividedPowerEnvelope
public import Lib.PadicComparison.Primitive.PeriodCoefficients
public import Lib.GaloisRep.Main.LocalConditions
public import Lib.PadicComparison.HodgeTate.GaloisWeight
public import Lib.PadicComparison.Primitive.ComparisonTheorem
public import Lib.PadicComparison.Primitive.Periods
public import Lib.Cohomology.SmoothBaseChange
public import Lib.Base
public import Lib.Shimura.HeckeTower.Model
public import Lib.Shimura.Transfer.MarkedPairs
public import GrhPort.G246_9
public import Lib.ClassField.Global.CMSplittingCharacters
public import Lib.ClassField.Global.Chebotarev
public import Lib.ClassField.Global.ExistenceTheorem
public import Lib.GaloisRep.BaseChange.CommutingHeckeFamilies
public import Lib.General.NumberTheory.CMFields
public import Lib.General.NumberTheory.FrobeniusOrbits

@[expose] public section

set_option backward.privateInPublic true

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
-- Lib.PadicComparison.Crystalline.ComparisonMap
section GrhPort0

/-!
# Crystalline comparison: bijectivity on étale charts and spanning of period cohomology

Write A_inf = `New.Period.Ainf`, A_max = `New.Period.Amax`, B_max = `New.Period.Bmax`, and 𝔡(B) =
`New.Variety.pdIdeal` B for the ideal of the x with n! ∣ x^n for all n. Here ξ = `New.Period.xi`
generates the kernel of θ : A_inf → O_C. Fix an action of A_inf on A_max satisfying
`New.Variety.CrysPeriodAlgebra`. For a functor P on O_C-algebras, the crystalline comparison
compares two cohomologies. The first is that of D ↦ P(D/𝔡(D)) on p-torsion-free p-complete
A_max-algebras D, with coefficients B_max ⊗ D. The second is that of P on p-adic tests. Finally, let
S be a complete discrete valuation ring with uniformiser p, let O_C be an algebra over a ring R with
a map R → S/𝔡(S), let A_max be an S-algebra, and assume a given natural map from D ↦ D/𝔡(D) (as
R-algebras via O_C → A_max/𝔡(A_max)) to D ↦ D/𝔡(D) (via R → S/𝔡(S)) on p-torsion-free p-complete
A_max-algebras is an isomorphism; let V be a subfunctor of a functor X on R-algebras with
`New.Variety.IsCharting` V (V covers X and is built from charts étale over tori). Then the classes
pulled back from D ↦ V(D/𝔡) on p-torsion-free p-complete S-algebras span the period cohomology of V
over B_max when it is finite.

## Main definitions and results

* `New.Variety.CrysPeriodAlgebra`: the properties of an A_inf-algebra structure on A_max that the
  comparison needs.
* `New.Variety.exists_crysPeriodAlgebra`: for each y in O_C with p ∣ y^N, there is an algebra
  structure as in `New.Variety.CrysPeriodAlgebra` that is equivariant for Frobenius and Galois and
  whose map O_C → A_max/𝔡(A_max) kills y.
* `New.Variety.HasCrysComparison`: the comparison along `New.Variety.crysThickening` and
  `New.Variety.testToPdReduction` is bijective in every degree.
* `New.Variety.hasCrysComparison_of_witt`, `New.Variety.hasCrysComparison_of_etale`:
  `New.Variety.HasCrysComparison` holds for P = Hom_{A_inf}(T, −), with scalars restricted from O_C
  to A_inf, when the A_inf-algebra T maps to W(b), for a perfect π-torsion-free O^♭-algebra b, by a
  map bijective on p-adic completions. It also holds for P = Hom(B, −) with B étale over O_C[G],
  where G is a ℚ≥0-module.
* `New.Variety.hasCrysComparison_chart`: the comparison holds for Hom_R(B, −) on O_C-algebras when B
  is étale over R[X_1, …, X_d], each X_i going to a unit t_i. Adjoining all roots of the t_i reduces
  it to `New.Variety.hasCrysComparison_of_etale`.
* `New.Variety.span_range_crysComparison_pull_eq_top`: for S a complete discrete valuation ring with
  uniformiser p, the classes pulled back from the cohomology of D ↦ V(D/𝔡) span the period
  cohomology of V over B_max when it is finite.

Notions from other files:
* `New.OC`: The ring of integers O_C of the field C_p of p-adic complex numbers.
* `New.Period.OFlat`: The ring O^♭, the inverse limit of O_C/p along x ↦ x^p;
  π = p♭ = `New.Variety.pFlat` is ξ mod p, the zeroth Witt coefficient of ξ.
* `New.Variety.PadicTest`: A p-adic test: a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product S (`ProdRing`); S^♭ is the tilt of S and θ : W(S^♭) → S is
  Fontaine's map.
* `New.Period.Amax`: Colmez's period ring A_max, the p-adic completion of A_inf[X]/(pX − ξ).
* `New.Variety.compatibleRoots`: The functor of characters ℚ≥0 → A on O_C-algebras A, with the twist
  by s ↦ (ε^s)^♯ as an endomorphism (a functor on O_C-algebras × Bℕ, `New.Variety.TimesBNat`).
* `New.Variety.IsLine`: A map Y → U from a functor with an endomorphism is a line if the cohomology
  of U maps bijectively to that of Y on the product with Bℕ.

## Relation to the literature

Known result: Crystalline comparison for p-adic étale cohomology with good reduction. Only
crystallinity is proved here. It is for cohomology on p-adic test rings, which is not identified
with étale cohomology. There is no filtration and no identification with crystalline cohomology.
Invariants come from p-complete torsion-free rings modulo elements with divided powers, and they are
compared on toric towers one coordinate at a time. Source: Bhatt, Morrow, Scholze, Integral p-adic
Hodge theory, 2018, Publ. IHÉS 128, Thm 1.1(i) (first proved in Faltings, Crystalline cohomology and
p-adic Galois representations, 1989); for the site, Bhatt, Prismatic F-gauges, 2022, Rem. 2.5.12;
for the line lemma, Andreatta–Brinon, Acyclicité géométrique de B_cris relatif, 2013, Comment. Math.
Helv. 88.
-/

noncomputable section

namespace New.Variety

/-!
## Frobenius-twisted actions of A_inf on A_max and their existence

The crystalline comparison uses A_max = `New.Period.Amax` as an algebra over A_inf =
`New.Period.Ainf` through a structure as in `New.Variety.CrysPeriodAlgebra`;
`New.Variety.exists_crysPeriodAlgebra` builds one from the usual map composed with a power of
Frobenius.

* `New.Variety.integersToPdQuotient`: the ring map O_C → A_max/𝔡(A_max) induced by such an algebra
  structure.
-/

section CrystallinePeriod

open CategoryTheory Ideal Quotient Period Amax WittVector Algebra Lift

variable {p : ℕ} [ThePrime p]

/-- B_max is flat over A_max. -/
instance : Module.Flat Amax Bmax := by apply_rules +allowSynthFailures [Localization.flat]

/-- The coefficient functor on p-torsion-free p-complete A_max-algebras sending D to B_max
⊗_{A_max} D. -/
abbrev crysPeriodCoeff : AbFunctor (CrysTest Amax) :=
  moduleCoeff (asModules (ObjectProperty.ι _) ⋙ tensorWith Bmax Bmax)

/-- Conditions on an A_inf-algebra structure on A_max: A_max is p-torsion-free and p-complete, p
divides the image of ξ, the image of τ becomes a unit in B_max (`New.Variety.IsPeriodRingPair`), p³
divides the image of μ, and the image of μ becomes a unit in B_max. Here μ = [ε] − 1
(`New.Period.mu`) and τ = [ε^{1/p}] − 1 (`New.Period.tau`), so that ξτ = μ. -/
class CrysPeriodAlgebra extends Algebra Ainf Amax, IsPeriodRingPair p Amax Bmax where
  /-- The image of μ in A_max is divisible by p³. -/
  p_cube_dvd_mu : (p : Amax) ^ 3 ∣ algebraMap mu
  /-- The image of μ in B_max is a unit. -/
  isUnit_mu : IsUnit (ofId Amax Bmax (algebraMap mu))

/-- The ring map O_C → A_max/𝔡(A_max) obtained by factoring A_inf → A_max/𝔡(A_max) through
Fontaine's surjection θ: A_inf → O_C. -/
def integersToPdQuotient [h : CrysPeriodAlgebra] : OC →+* Amax ⧸ pdIdeal Amax :=
  -- The kernel of `theta` is generated by `xi`, whose image is a multiple of `p ∈ pdIdeal Amax`.
  RingHom.liftOfSurjective theta theta_surjective
    ⟨algebraMap Ainf (Amax ⧸ pdIdeal Amax), fun _ ha ↦
      eq_zero_iff_mem.mpr
        (mem_of_dvd (pdIdeal Amax) (by grw [h.dvd_xi, theta_eq_zero_iff_xi_dvd.mp ha])
          h.p_mem_pdIdeal)⟩

/-- For t in O^♭, the map `New.Variety.integersToPdQuotient` sends the untilt t^♯ of t to the class
of the image of the Teichmüller lift [t] under the algebra structure h. -/
lemma integersToPdQuotient_untilt [h : CrysPeriodAlgebra] (t : OFlat) :
    integersToPdQuotient t.untilt = h.algebraMap (teichmuller p t) := by
  rw [← theta_teichmuller t]
  exact theta.liftOfSurjective_comp_apply ..

/-- For every N and every y in O_C with p dividing y^N, there is an A_inf-algebra structure on
A_max, satisfying `New.Variety.CrysPeriodAlgebra`, such that (a) ℤ_p acts on A_max through A_inf as
it does directly, (b) the structure map commutes with the action of the monoid
`New.Period.FrobGal` generated by Frobenius and G_p, and (c) the map O_C → A_max/𝔡(A_max) of
`New.Variety.integersToPdQuotient` kills y. -/
lemma exists_crysPeriodAlgebra {N : ℕ} {y : OC} (hy : ↑p ∣ y ^ N) :
    ∃ h : CrysPeriodAlgebra,
      -- (a)
      IsScalarTower ℤ_[p] Ainf Amax ∧
      -- (b)
      (∀ (m : FrobGal) (a : Ainf), m • h.algebraMap a = h.algebraMap (m • a)) ∧
      -- (c)
      integersToPdQuotient y = 0 := by
  -- Let `Ainf` act through `σ = φ ^ max N 3` followed by the usual map to `Amax`.
  -- The usual map sends the ideal `(p, ξ)` into `(p)`, and its powers into the powers of `(p)`.
  have p_dvd_algebraMap_of_mem {a : Ainf} (ha : a ∈ span {↑p, xi}) :
      (p : Amax) ∣ algebraMap Ainf Amax a := by
    simpa using p_pow_dvd_of_mem_pow (n := 1) (by rwa [pow_one])
  let σ : FrobGal := (.ofAdd (N ⊔ 3), 1)
  -- `σ μ = [ε] ^ p ^ max N 3 - 1` lies in `(p, ξ) ^ max N 3`, as `[ε] ≡ 1` modulo `ξ`.
  have h_xi_dvd : xi ∣ teichmuller p epsTilt - 1 := Dvd.intro tau xi_mul_tau
  have hmu : σ • mu ∈ span {↑p, xi} ^ (N ⊔ 3) := by
    simpa [σ, mu, FrobGal.smul_def] using pow_p_pow_sub_mem_of_xi_dvd h_xi_dvd (N ⊔ 3)
  let twisted : Algebra Ainf Amax := compHom Amax (MulSemiringAction.toRingHom FrobGal Ainf σ)
  -- Both `τ` and `μ` divide `μ`, so their images under `σ` become units of B_max.
  let h : CrysPeriodAlgebra :=
    { toAlgebra := twisted
      isCompleteTorsionFree := { regular := .of_ne_zero NeZero.out, complete := {} }
      dvd_xi := p_dvd_algebraMap_of_mem (smul_xi_mem_span σ)
      isUnit_tau := isUnit_smul_of_dvd_mu σ (Dvd.intro_left xi xi_mul_tau)
      p_cube_dvd_mu := p_pow_dvd_of_mem_pow (pow_le_pow_right le_sup_right hmu)
      isUnit_mu := isUnit_smul_of_dvd_mu σ dvd_rfl }
  refine ⟨h, .of_algebraMap_eq fun x ↦ ?_, ?_, ?_⟩
  · -- `σ` fixes `ℤ_[p]`
    rw [compHom_algebraMap_eq]
    aesop
  · -- `σ` is central in `FrobGal`
    simp [σ, compHom_algebraMap_eq, smul_smul, mul_comm]
  · -- Write `y = t♯`; its image is the class of `σ [t]`, which is in `(p, ξ)` since the constant
    -- coefficient `σ t` has untilt `y ^ p ^ max N 3`, a multiple of `y ^ N`, hence of `p`.
    obtain ⟨t, rfl⟩ := untilt_surjective_of_isAbsIntegrallyClosed (p := p) y
    have hσt : σ • (teichmuller p t : Ainf) ∈ span {↑p, xi} := by
      -- Compare constant coefficients, then their untilts; that of `ξ` divides `p`.
      grw [Witt.mem_span_pair_iff, ← untilt_dvd_iff, untilt_constantCoeff_xi_dvd_p, hy]
      simp [σ, untilt_frobGal_smul, smul_teichmuller, pow_dvd_pow,
        (Nat.lt_pow_self Fact.out).le.trans']
    rw [integersToPdQuotient_untilt t]
    exact eq_zero_iff_mem.mpr (mem_of_dvd _ (p_dvd_algebraMap_of_mem hσt) h.p_mem_pdIdeal)

end CrystallinePeriod

/-!
## The comparison map and its bijectivity for étale algebras over O_C[G]

* `New.Variety.crysThickening`: a test S goes to D_S, the p-adic completion of A_max ⊗ W(S^♭).
* `New.Variety.testToPdReduction`: the O_C-algebra map S → D_S/𝔡(D_S) with θ(x) ↦ 1 ⊗ x.
-/

section CrystallineEtale

open CategoryTheory ConcreteCategory Ideal Function Period ObjectProperty CommAlgCat ULift RingHom
  PadicTest
open WittVector hiding map_surjective

variable {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra]

/-- The functor sending a p-adic test S to the p-adic completion of A_max ⊗_{A_inf} W(S^♭), a
p-torsion-free p-complete A_max-algebra. -/
def crysThickening : PadicTest ⥤ CrysTest Amax :=
  ObjectProperty.lift _ (tilt ⋙ periodAlg Amax) fun c : PadicTest ↦
    isCompleteTorsionFree_completion
      (isSMulRegular_tensor_witt h.regular c.isPerfectTorsionFree_tilt)

/-- The quotient map E → E/𝔡(E), natural in the p-torsion-free p-complete A_max-algebra E, as a map
of A_inf-algebras; A_inf acts on E through the algebra structure h and on E/𝔡(E) through θ and
`New.Variety.integersToPdQuotient`. -/
def toPdReduction :
    ObjectProperty.ι _ ⋙ restrictAlg Ainf Amax ⟶
      pdReduction integersToPdQuotient ⋙ restrictAlg Ainf OC where
  app E :=
    CommAlg.homOfRingHom (pdQuotientMk _) fun a ↦ by
      -- An element `a` of `Ainf` acts on `E ⧸ pdIdeal E` through `integersToPdQuotient (θ a)`, the
      -- image of `a` by the lift along `θ`. `erw`: the algebra structure needs unfolding.
      erw [eq_comm, RingHom.comp_apply, RingHom.comp_apply, liftOfSurjective_comp_apply]
      rfl

/-- For a p-adic test with ring S, the O_C-algebra map S → D/𝔡(D), where D is the p-adic completion
of A_max ⊗ W(S^♭): the inverse of the isomorphism O_C ⊗ W(S^♭) ≅ S
(`New.Variety.PadicTest.thetaIso`) followed by the map O_C ⊗ W(S^♭) → D/𝔡(D) induced by W(S^♭) → D
and `New.Variety.toPdReduction`. It sends θ(x) to the class of 1 ⊗ x
(`New.Variety.testToPdReduction_theta`). -/
@[irreducible]
def testToPdReduction : algFunctor ⟶ crysThickening ⋙ pdReduction integersToPdQuotient :=
  -- The `Ainf`-algebra map `W A → Amax ⊗ W A → periodAlg A`, to be applied to the tilt `A` of the
  -- test's ring `S`.
  let toAm :=
    baseChangeTranspose wittFunctor (periodAlg Amax)
      (wittFunctor.whiskerLeft ((algBaseChange Amax).whiskerLeft (algCompletion.of Amax p)))
  -- It is followed by reduction modulo `𝔡` and extended `OC`-linearly to `OC ⊗ W A ≅ S`.
  thetaIso.inv ≫
    (baseChangeTranspose ..).invFun
      (tilt.whiskerLeft toAm ≫ by exact crysThickening.whiskerLeft toPdReduction)

/-- For a p-adic test `c` with ring S and x in W(S^♭), `New.Variety.testToPdReduction` sends θ(x), θ
Fontaine's map, to the class of 1 ⊗ x in D/𝔡(D), D the p-adic completion of A_max ⊗ W(S^♭) over
A_inf. Here `.of _ _` is the map `AdicCompletion.of` into D and `Quot.mk _` the class modulo
𝔡(D). -/
lemma testToPdReduction_theta (c : PadicTest) (x : WittVector p (PreTilt c.ProdRing p)) :
    testToPdReduction c (fontaineTheta c.ProdRing p x) = Quot.mk _ (.of _ _ (1 ⊗ₜ x)) := by
  -- `θ x` is the image of `1 ⊗ₜ x` under `thetaIso`, which cancels against its inverse in
  -- `testToPdReduction`; the remaining map sends `s ⊗ₜ x` to `s` times the class of `1 ⊗ₜ x`.
  refine .trans ?_ (one_smul OC _)
  -- `erw`: the rewrites need the irreducible `testToPdReduction` and the coercions of `thetaIso`
  -- unfolded.
  erw [← thetaIso_hom_one_tmul, testToPdReduction, ← NatTrans.comp_app_apply, Iso.hom_inv_id_assoc]
  rfl

/-- For a functor P from O_C-algebras to types, `HasCrysComparison P` says that restriction along
`New.Variety.crysThickening` and `New.Variety.testToPdReduction` is bijective in every degree. It
goes from the cohomology of D ↦ P(D/𝔡(D)) on p-torsion-free p-complete A_max-algebras D, with
coefficients B_max ⊗ D, to that of S ↦ P(S) on p-adic tests, with coefficients B_max ⊗ D_S,
D_S = `crysThickening` S. -/
def HasCrysComparison : CommAlg OC ⥤ Type 1 → Prop :=
  (Comparison.restrict crysThickening crysPeriodCoeff).IsBijectiveOn testToPdReduction

/-- Let E be a p-torsion-free p-complete A_max-algebra, 𝔡(E) the ideal `New.Variety.pdIdeal`, and b
a perfect O^♭-algebra, with A_inf acting on A_max through the standing structure
`h : CrysPeriodAlgebra`. Then every A_inf-algebra map from the Witt vectors W(b) to E/𝔡(E) lifts
uniquely to an A_inf-algebra map W(b) → E. Here A_inf acts on E/𝔡(E) through θ and
`integersToPdQuotient`, and the lift means that composing with the quotient map
`New.Variety.toPdReduction` : E → E/𝔡(E) is a bijection. -/
lemma bijective_comp_toPdReduction_app (E : CrysTest Amax) (b : CommAlg OFlat) [PerfectRing b p] :
    Bijective fun g : wittFunctor.obj b ⟶ (restrictAlg Ainf Amax).obj E.obj ↦
      g ≫ toPdReduction.app E := by
  rw [bijective_iff_existsUnique]
  rintro ⟨f, f_comm⟩
  -- `p = 0` in `E / 𝔡`, so `f` kills `p W b` and factors as `F ∘ constantCoeff`.
  obtain ⟨-, -, h_ker, -⟩ := isReductionMod_constantCoeff_and_isCompleteTorsionFree OFlat b
  have ker_le : RingHom.ker constantCoeff ≤ RingHom.ker f := by
    rw [h_ker]
    exact (span_singleton_le_iff_mem _).mpr ((map_natCast f p).trans E.p_eq_zero_mod_pdIdeal)
  obtain ⟨F, rfl⟩ : ∃ F : b →+* E.obj ⧸ pdIdeal E.obj, F.comp constantCoeff = f :=
    ⟨_, constantCoeff.liftOfSurjective_comp (constantCoeff_surjective p) ⟨f, ker_le⟩⟩
  obtain ⟨w, hw, w_unique⟩ :
      ∃! w : WittVector p b →+* E.obj, ∀ x : WittVector p b,
        pdQuotientMk E.obj (w x) = F (x.coeff 0) :=
    E.property.existsUnique_witt_lift natCast_eq_zero_of_algebra_oFlat F
  -- `w` is `Ainf`-linear: on `Ainf = W OFlat` both sides lift the same map to `E / 𝔡`.
  have w_comm : w.comp (WittVector.map (algebraMap OFlat b)) =
      algebraMap Ainf ((restrictAlg Ainf Amax).obj E.obj) :=
    (E.property.existsUnique_witt_lift natCast_eq_zero_of_algebra_oFlat
        (F.comp (algebraMap OFlat b))).unique (fun x ↦ hw (.map _ x))
      fun x ↦ ((toPdReduction.app E).hom.commutes x).trans (f_comm x).symm
  refine ⟨CommAlg.homOfRingHom w (RingHom.congr_fun w_comm), ext_apply hw, ?_⟩
  -- Any other lift `g` lifts `F ∘ constantCoeff` as `w` does, so it is `w`.
  intro g hg
  have hg_eq_w : g.hom.toRingHom = w := w_unique _ (ConcreteCategory.congr_hom hg)
  exact ext_apply (RingHom.congr_fun hg_eq_w)

open scoped TensorProduct in
/-- Let b be a perfect π-torsion-free O^♭-algebra (π = ξ mod p, `New.Variety.pFlat`), and let
k : T → W(b) be an A_inf-algebra map that induces a bijection of p-adic completions. Then the
crystalline comparison `New.Variety.HasCrysComparison` is bijective for S ↦ Hom_{A_inf}(T, S) on
O_C-algebras, with scalars restricted to A_inf. -/
lemma hasCrysComparison_of_witt (b : FullSubcategory IsPerfectTorsionFree)
    {T : CommAlg (WittVector p OFlat)} (k : T ⟶ wittFunctor.obj b.obj)
    (hk : IsCompletionBijective p k.hom.toLinearMap) :
    HasCrysComparison (restrictAlg Ainf OC ⋙ reprBy T) := by
  -- Both `Hom(T, E / 𝔡)` on `CrysTest Amax` and `Hom(T, S)` on tests are represented through `b`:
  -- the first by `A = periodAlg b`, the second is `Hom(b, S^♭)`. So the claim is the comparison for
  -- these functors (`Comparison.isBijective_congr`), where both cohomologies are read off at `b`.
  obtain ⟨h_perf, h_reg⟩ : PerfectRing b.obj p ∧ IsSMulRegular b.obj pFlat := b.property
  let A : CrysTest Amax := ⟨(periodAlg Amax).obj b.obj,
    isCompleteTorsionFree_completion (isSMulRegular_tensor_witt h.regular ⟨h_perf, h_reg⟩)⟩
  let toAm : tilt ⋙ reprBy b.obj ⟶ crysThickening ⋙ reprBy A :=
    tilt.whiskerLeft (pointMap (Y := periodAlg .. ⋙ reprBy _) ⟨𝟙 _⟩) ≫
      .mk fun _ ↦ by exact ↾fun f ↦ ⟨⟨f.down⟩⟩
  refine Iff.mpr (Comparison.isBijective_congr (v := toAm)
    (p := pointMap ⟨k ≫ algBaseChangeAdj.homEquiv _ _ ((algCompletion.of ..).app _) ≫
      toPdReduction.app A⟩)
    (p' := homTiltIso.hom ≫ algFunctor.whiskerLeft (pointMap ⟨k ≫ algBaseChangeAdj.unit.app _⟩)) ?_
    (.of_bijective fun E ↦ ?_) (.of_bijective fun c ↦ ?_)) ?_
  · -- The square commutes: both ways send `x` in `W b` to the class of `1 ⊗ₜ x`
    -- (`testToPdReduction_theta`).
    ext
    refine up_inj.mpr (ext_apply fun _ ↦ (congrArg _ (thetaIso_hom_one_tmul ..)).trans ?_)
    exact (testToPdReduction_theta ..).trans (congrArg _ (.symm (adicMap_algebraMap ..)))
  · -- `Hom(A, E) = Hom(Amax ⊗ W b, E) = Hom(W b, E) = Hom(W b, E / 𝔡) = Hom(T, E / 𝔡)`; the ring
    -- `E / 𝔡` is complete because `p = 0` there.
    let X : CommAlg Amax := (algBaseChange Amax).obj (wittFunctor.obj b.obj)
    have bij_cpl : Bijective fun g : (algCompletion Amax p).obj X ⟶ E.obj ↦
        (algCompletion.of Amax p).app X ≫ g :=
      (isCompletionBijective_completion (S := Amax) (B := X)).comp_bijective
        ((algCompletion.of Amax p).app X) E.property.complete
    refine map_bijective.mpr ((hk.comp_bijective _ ?_).comp
      ((bijective_comp_toPdReduction_app E b.obj).comp
      ((algBaseChangeAdj.homEquiv _ _).bijective.comp
        (bij_cpl.comp InducedCategory.homEquiv.bijective))))
    -- `p = 0` in `E / 𝔡`, so the `p`-adic topology there is discrete.
    show IsAdicComplete (span {(p : E.obj ⧸ pdIdeal E.obj)}) (E.obj ⧸ pdIdeal E.obj)
    rw [E.p_eq_zero_mod_pdIdeal, span_singleton_zero]
    infer_instance
  · -- `Hom(b, S^♭) = Hom(OC ⊗ W b, S) = Hom(W b, S) = Hom(T, S)`.
    exact ((map_bijective.mpr (hk.comp_bijective _ c.isAdicComplete_prodRing)).comp
      (pointMap_algBaseChange_unit_bijective ..)).comp
      (homTiltIso.app _).toEquiv.bijective
  · -- Almost descent (`isAcyclicOnPerfect_almostCoeff`) gives the comparison for the coefficients
    -- `b ⊗ (OFlat ⊗ Amax) ⊗ 𝔪`; `CoeffCompBijective.periodAlg_of_almostCoeff` lifts it to the
    -- coefficients `Bmax ⊗ periodAlg b`. In both uses of `transfer` the maps of coefficients are
    -- identities and the points correspond by definition.
    let tiltTorsionFree : PadicTest ⥤ FullSubcategory IsPerfectTorsionFree :=
      lift _ tilt isPerfectTorsionFree_tilt
    let u : tilt ⋙ reprBy b.obj ⟶ tiltTorsionFree ⋙ reprBy b := .mk fun _ ↦ ↾fun f ↦ ⟨⟨f.down⟩⟩
    have h_almost : CoeffCompBijective (𝟙 (tiltTorsionFree ⋙ ι _)) (freeAbMap u)
        (almostCoeff (OFlat ⊗[Ainf] Amax)) := by
      refine (isAcyclicOnPerfect_almostCoeff h.pFlat_smul_eq_zero b.obj).transfer bijective_id
        fun c f x ↦ ?_
      rw [Functor.whiskerRight_id']
      rfl
    have h_period : CoeffCompBijective (𝟙 (tiltTorsionFree ⋙ ι _)) (freeAbMap u)
        (asModules (periodAlg Amax) ⋙ tensorWith Bmax Bmax) :=
      h_almost.periodAlg_of_almostCoeff (hasFlatBaseChange_freeAb_reprBy _) h.toIsPeriodRingPair
        (fun _ _ ↦ hasFlatBaseChange_of_iso_reprBy homTiltIso.symm ..) (fun b ↦ b.property)
        isPerfectTorsionFree_tilt
    refine .transfer h_period bijective_id fun c f x ↦ ?_
    rw [Functor.whiskerRight_id']
    rfl

omit h in
open AddMonoidAlgebra Algebra TensorProduct AlgebraMonoidAlgebra in
/-- Let G be a commutative monoid that is a module over ℚ≥0, T an étale algebra over the monoid
algebra A_inf[G] (and an A_inf-algebra through it), and b = O^♭[G] ⊗_{A_inf[G]} T, assumed perfect.
Then there is an A_inf-algebra map k : T → W(b) that induces a bijection of p-adic completions. -/
private lemma exists_isCompletionBijective_witt_tensor (G : Type) [AddCommMonoid.{0} G]
    [Module ℚ≥0 G] (T : CommAlg Ainf[G]) [Etale Ainf[G] T] [Algebra Ainf T]
    [IsScalarTower Ainf Ainf[G] T]
    (h_perf : PerfectRing (CommAlgCat.of OFlat (OFlat[G] ⊗[Ainf[G]] T)) p) :
    ∃ k : CommAlgCat.of Ainf T ⟶ wittFunctor.obj (CommAlgCat.of OFlat (OFlat[G] ⊗[Ainf[G]] T)),
      IsCompletionBijective p k.hom.toLinearMap := by
  -- `T` is formally smooth over `W = Ainf[G]` and `W(b)` is `p`-complete, so `t ↦ 1 ⊗ t` lifts to
  -- `κ : T → W(b)`; as `T → b` is reduction modulo `p` and `W(b)` is `p`-torsion-free, `κ` is
  -- bijective modulo every power of `p`.
  let W : Type := Ainf[G]
  let b : CommAlg OFlat := CommAlgCat.of OFlat (OFlat[G] ⊗[W] T)
  -- `W(b)` is `p`-torsion-free and `p`-complete (`h_ct`), and `W(b) → b` is onto with kernel `(p)`.
  obtain ⟨h_mod, h_ct, h_ker, -⟩ :
      IsReductionMod p (constantCoeff : WittVector p b →+* b) ∧
        IsCompleteTorsionFree (WittVector p b) ∧
        RingHom.ker (constantCoeff : WittVector p b →+* b) = span {(p : WittVector p b)} ∧ _ :=
    isReductionMod_constantCoeff_and_isCompleteTorsionFree OFlat b
  -- `W(b)` is a `W`-algebra, the elements of `G` going to Teichmüller representatives.
  let wittAlgebra : Algebra (WittVector p OFlat)[G] (WittVector p b) :=
    (liftNCRingHom (map (algebraMap OFlat b)) ((teichmuller p).comp
      (includeLeftRingHom.toMonoidHom.comp (of OFlat G))) fun _ _ ↦ .all ..).toAlgebra
  have h_constantCoeff_comp :
      constantCoeff.comp (algebraMap W (WittVector p b)) = algebraMap W b := by
    -- on `Ainf`, and on the elements of `G`, sent to Teichmüller representatives
    ext <;> simp [b, W, algebraMap_toAlgebra, ← AddMonoidAlgebra.one_def,
      ← Algebra.TensorProduct.one_def]
  let coeff₀ : WittVector p b →ₐ[W] b :=
    ⟨constantCoeff, fun a ↦ RingHom.congr_fun h_constantCoeff_comp a⟩
  obtain ⟨h_constantCoeff_surj, -⟩ := h_mod
  let e : (WittVector p b ⧸ ker coeff₀) ≃ₐ[W] b :=
    quotientKerAlgEquivOfSurjective h_constantCoeff_surj
  have h_complete : IsAdicComplete (ker coeff₀) (WittVector p b) := by
    rw [show ker coeff₀ = span {(p : WittVector p b)} from h_ker]
    exact h_ct.complete
  obtain ⟨κ, hκ⟩ : ∃ κ : T →ₐ[W] WittVector p b,
      (Ideal.Quotient.mkₐ W (ker coeff₀)).comp κ = e.symm.toAlgHom.comp includeRight :=
    FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (e.symm.toAlgHom.comp includeRight)
  have hκ_coeff (t : T) : constantCoeff (κ t) = (1 ⊗ₜ t : b) :=
    e.eq_symm_apply.mp (AlgHom.congr_fun hκ t)
  -- `κ` is `Ainf`-linear, as `Ainf` acts on `T` through `W`.
  have hκ_algebraMap (a : Ainf) :
      κ (algebraMap Ainf T a) = WittVector.map (algebraMap OFlat b) a := by
    rw [IsScalarTower.algebraMap_apply Ainf W T, κ.commutes]
    -- `erw`: the `W`-algebra structure on `W(b)` is `wittAlgebra`, which `rw` does not unfold.
    erw [liftNC_single, map_one, mul_one, Algebra.algebraMap_self_apply]
  let k : .of Ainf T ⟶ wittFunctor.obj b := CommAlg.homOfRingHom κ.toRingHom hκ_algebraMap
  refine ⟨k, ?_⟩
  -- `T → b` is onto with kernel `p T`, being a base change of `Ainf → OFlat`. Hence `κ` is
  -- bijective modulo `p`.
  have h_surj (y : WittVector p b) : ∃ t : T, ↑p ∣ y - κ t := by
    obtain ⟨t, ht⟩ : ∃ t : T, (1 ⊗ₜ[W] t : b) = y.coeff 0 :=
      mk_surjective W T OFlat[G] (map_surjective _ (constantCoeff_surjective p)) (y.coeff 0)
    refine ⟨t, mem_span_singleton.mp (h_ker.le ?_)⟩
    exact (sub_mem_ker_iff _).2 ((hκ_coeff t).trans ht).symm
  have h_dvd (t : T) (ht : ↑p ∣ κ t) : ↑p ∣ t := by
    have h_κ_mem : constantCoeff (κ t) = 0 := h_ker.ge (mem_span_singleton.mpr ht)
    have h_one_tmul : (1 ⊗ₜ[W] t : b) = 0 := (hκ_coeff t).symm.trans h_κ_mem
    -- Cancel `W`: `b = O^♭ ⊗_{Ainf} T`, and `T → O^♭ ⊗_{Ainf} T` is reduction modulo `p`.
    have h_zero : algebraMap Ainf OFlat 1 ⊗ₜ[Ainf] t = 0 := by
      let cancelBaseChange : OFlat[G] ⊗[W] T ≃ₐ[OFlat] OFlat ⊗[Ainf] T :=
        IsPushout.cancelBaseChangeAlg Ainf OFlat W OFlat[G] T
      apply cancelBaseChange.symm.injective
      simpa [cancelBaseChange, ← AddMonoidAlgebra.one_def] using h_one_tmul
    -- The first clause of `isReductionMod_constantCoeff_and_isCompleteTorsionFree`, with `S` left
    -- to unification: naming `S` and the clause makes the unification of the two linear maps time
    -- out.
    obtain ⟨-, h_exact⟩ : IsReductionMod p ((Algebra.linearMap Ainf OFlat).lTensor T) :=
      (isReductionMod_constantCoeff_and_isCompleteTorsionFree OFlat _).1.lTensor _
    obtain ⟨y, hy⟩ : ∃ y : T ⊗[Ainf] Ainf, p • y = t ⊗ₜ 1 :=
      (h_exact (t ⊗ₜ 1)).mp ((TensorProduct.comm ..).injective h_zero)
    exact ⟨TensorProduct.rid Ainf T y,
      by simpa [← nsmul_eq_mul] using congrArg (TensorProduct.rid Ainf T) hy.symm⟩
  -- As `W(b)` is `p`-torsion-free, injectivity modulo `p` passes to all powers of `p`.
  have h_map_mul (t : T) : k.hom ((p : T) * t) = (p : wittFunctor.obj b) * k.hom t := by simp
  have h_p_mem : (p : WittVector p b) ∈ nonZeroDivisors (WittVector p b) :=
    mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
      h_ct.regular.right_eq_zero_of_smul (by rwa [nsmul_eq_mul])
  exact .of_dvd_sub_of_pow_dvd _ h_surj fun n t ↦ pow_dvd_of_map h_map_mul h_p_mem h_dvd

open AddMonoidAlgebra Algebra TensorProduct AlgebraMonoidAlgebra in
/-- Let G be a commutative (additive) monoid that is a module over ℚ≥0, and B an O_C-algebra étale
over the monoid algebra O_C[G] compatibly with O_C, with A_max carrying the standing structure
`CrysPeriodAlgebra`. Then for P = Hom(B, −), restriction along `crysThickening` and
`testToPdReduction` is bijective in every degree (`New.Variety.HasCrysComparison`). The map goes
from the cohomology of D ↦ Hom(B, D/𝔡(D)) on p-torsion-free p-complete A_max-algebras D, with
coefficients B_max ⊗ D and 𝔡 the ideal `New.Variety.pdIdeal`, to the cohomology of S ↦ Hom(B, S) on
p-adic tests. -/
lemma hasCrysComparison_of_etale (G : Type) [AddCommMonoid.{0} G] [Module ℚ≥0 G] (B : CommAlg OC)
    [Algebra OC[G] B] [IsScalarTower OC OC[G] B] [Etale OC[G] B] :
    HasCrysComparison (reprBy B) := by
  -- Lift `B` to an étale `T` over `W = Ainf[G]` and let `b` be its base change to `OFlat[G]`, a
  -- perfect ring. A map `T → W(b)` that is bijective on `p`-adic completions feeds
  -- `hasCrysComparison_of_witt`.
  let W : Type := Ainf[G]
  obtain ⟨T, h_etale, ⟨liftIso⟩⟩ :
      ∃ T : CommAlg W, Etale W T ∧ Nonempty (OC[G] ⊗[W] T ≃ₐ[OC[G]] B) :=
    exists_etale_lift W OC[G] B (map_surjective _ theta_surjective)
  algebraize [(algebraMap W T).comp (algebraMap Ainf W)]
  let bc S [CommRing S] [Algebra Ainf S] : S[G] ⊗[W] T ≃ₐ[S] S ⊗[Ainf] T :=
    IsPushout.cancelBaseChangeAlg Ainf S W S[G] T
  let b : CommAlg OFlat := CommAlgCat.of OFlat (OFlat[G] ⊗[W] T)
  have h_perf : PerfectRing b p :=
    perfectRing_of_etale _ b (k := perfectRing_monoidAlgebra G) natCast_eq_zero_of_algebra_oFlat
  -- `b` is flat over `OFlat`.
  have h_reg : IsSMulRegular b pFlat :=
    (Module.Flat.trans _ OFlat[G] _).isTorsionFree.isSMulRegular (.of_ne_zero pFlat_ne_zero)
  obtain ⟨k, hk⟩ : ∃ k : CommAlgCat.of Ainf T ⟶ wittFunctor.obj b,
      IsCompletionBijective p k.hom.toLinearMap :=
    exists_isCompletionBijective_witt_tensor G T h_perf
  -- `B ≅ OC ⊗ T`, so `Hom(B, -)` on `OC`-algebras is `Hom(T, -)` over `Ainf`.
  let iso : reprBy B ≅ restrictAlg Ainf OC ⋙ reprBy (.of Ainf T) :=
    reprFunctor.mapIso (isoMk ((bc _).symm.trans (liftIso.restrictScalars _))).op ≪≫
      isoOfAppBijective _ (pointMap_algBaseChange_unit_bijective (.of Ainf T))
  have h_witt : HasCrysComparison (restrictAlg Ainf OC ⋙ reprBy (.of Ainf T)) :=
    hasCrysComparison_of_witt ⟨b, h_perf, h_reg⟩ k hk
  -- `(… :)` elaborates the term before unifying it with the goal
  exact (((Comparison.isClosedClass (.restrict crysThickening crysPeriodCoeff)
    testToPdReduction).iff_of_isIso (freeAb.map iso.hom)).mpr h_witt :)

end CrystallineEtale

/-!
## Root systems of a unit form a line on p-torsion-free p-complete A_max-algebras

Here 𝔡(D) is the ideal `New.Variety.pdIdeal` of the x with n! ∣ x^n for all n, and a unit is taken
in D/𝔡(D).
-/

section CrystallineLines

open Nat AddMonoidAlgebra CategoryTheory Function Period SModEq WittVector NNRat Envelope

variable {p : ℕ} [ThePrime p]
/-- Let a ∈ ℚ≥0 have denominator greater than 1, so that a is not an integer. Then
p · ([ε^a] − 1) divides μ = [ε] − 1 in A_max, where [ε^a] is the Teichmüller lift of ε^a
(`New.Variety.epsPowNNRat`) mapped from A_inf to A_max by the algebra structure that
`CrysPeriodAlgebra` fixes. -/
lemma CrysPeriodAlgebra.p_mul_teichmuller_sub_one_dvd {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra]
    {a : ℚ≥0} (ha : 1 < a.den) :
    ↑p * (algebraMap Ainf Amax (teichmuller p (epsPowNNRat (Multiplicative.ofAdd a))) - 1) ∣
      algebraMap Ainf Amax mu := by
  -- Let `a = m / l` in lowest terms and `x = [ε ^ (1 / l)]`. Then `[ε ^ a] - 1` and `μ` are
  -- `x - 1` times `∑ i < m, x ^ i` and `∑ i < l, x ^ i`; `θ x` is a primitive `l`-th root of unity.
  let x : Ainf := teichmuller p (epsPowNNRat (.ofAdd (a.den : ℚ≥0)⁻¹))
  let ι : Ainf →+* Amax := algebraMap Ainf Amax
  have h_prim : IsPrimitiveRoot (epsPow (Multiplicative.ofAdd (a.den : ℚ)⁻¹)).untilt a.den := by
    simpa using isPrimitiveRoot_untilt_epsPow (.ofAdd (a.den : ℚ)⁻¹)
  -- `θ` kills the sum of `l` terms, so `ξ` divides it, and `p` divides the image of `ξ`
  have h_theta : theta (∑ i ∈ Finset.range a.den, x ^ i) = 0 := by
    simpa [x, theta_teichmuller] using h_prim.geom_sum_eq_zero ha
  have h_den : ↑p ∣ ι (∑ i ∈ Finset.range a.den, x ^ i) :=
    h.dvd_xi.trans (map_dvd ι (theta_eq_zero_iff_xi_dvd.mp h_theta))
  -- the sum of `m` terms is a cyclotomic unit modulo the divided power ideal, hence a unit
  have h_num_mod : IsUnit (pdQuotientMk Amax (∑ i ∈ Finset.range a.num, ι x ^ i)) := by
    simpa [x, ι, integersToPdQuotient_untilt] using!
      (h_prim.geom_sum_isUnit ha a.coprime_num_den).map integersToPdQuotient
  have h_num : IsUnit (∑ i ∈ Finset.range a.num, ι x ^ i) :=
    h.isLocalHom_pdQuotientMk.map_nonunit _ h_num_mod
  have h_dvd_pow : p * (ι x ^ a.num - 1) ∣ ι x ^ a.den - 1 := by
    simpa [geom_sum_mul] using mul_dvd_mul h_den (h_num.mul_left_dvd.mpr (refl (ι x - 1)))
  -- `x ^ m = [ε ^ a]` and `x ^ l = [ε]`
  have h_pow_num : ι x ^ a.num = ι (teichmuller p (epsPowNNRat (.ofAdd a))) := by
    simp [x, ι, ← map_pow, ← ofAdd_nsmul, ← cast_def, ← division_def]
  have h_pow_den : ι x ^ a.den - 1 = ι mu := by
    simp [x, ι, ← epsPow_one, ← map_pow, ← ofAdd_nsmul, mu]
  rwa [h_pow_num, h_pow_den] at h_dvd_pow

/-- The split of c ∈ ℚ≥0 into its fractional part c − ⌊c⌋, in [0, 1), and its integral part ⌊c⌋. -/
private def _root_.NNRat.equivIcoProdNat : ℚ≥0 ≃ Set.Ico (0 : ℚ≥0) 1 × ℕ where
  toFun c := (⟨c - ⌊c⌋₊, by simp [tsub_lt_iff_left, floor_le, lt_floor_add_one]⟩, ⌊c⌋₊)
  invFun := fun (a, n) ↦ a + n
  left_inv := by aesop_cat (add simp floor_le)
  right_inv := by aesop_cat (add simp [floor_add_natCast, floor_le])

/-- For t in a p-torsion-free p-complete A_max-algebra A, the element t − v of A[ℚ≥0], where
`single a 1` stands for v^a. -/
private abbrev lineGen {A : CrysTest Amax} (t : A.obj) : A.obj[ℚ≥0] := single 0 t - single 1 1

/-- The divided power envelope of A[ℚ≥0] along t − v (`lineGen`). -/
private abbrev lineEnvelope {A : CrysTest Amax} (t : A.obj) : CrysTest Amax :=
  Envelope _ {lineGen t}

/-- The map from A to the envelope `lineEnvelope t`. -/
private abbrev lineEnvelope.incl {A : CrysTest Amax} (t : A.obj) : A ⟶ lineEnvelope t :=
  ⟨CommAlgCat.ofHom (Algebra.algHom ..)⟩

/-- The character a ↦ v^a of ℚ≥0 in the envelope `lineEnvelope t`. -/
private abbrev lineEnvelope.var {A : CrysTest Amax} (t : A.obj) :
    Multiplicative ℚ≥0 →* (lineEnvelope t).obj :=
  (algebraMap A.obj[ℚ≥0] (lineEnvelope t).obj).toMonoidHom.comp (of A.obj ℚ≥0)

/-- In the envelope `lineEnvelope t`, the variable v and t agree modulo 𝔡, because t − v has
divided powers there. -/
private lemma pdQuotientMk_lineEnvelope_var_ofAdd_one {A : CrysTest Amax} (t : A.obj) :
    pdQuotientMk (lineEnvelope t).obj (lineEnvelope.var t (.ofAdd 1)) =
      pdQuotientMk (lineEnvelope t).obj (algebraMap A.obj (lineEnvelope t).obj t) := by
  have h_sub_mem : algebraMap A.obj (lineEnvelope t).obj t - lineEnvelope.var t (.ofAdd 1) ∈
      pdIdeal (lineEnvelope t).obj := by
    have h_mem : lineGen t ∈ ({lineGen t} : Set (A.obj[ℚ≥0])) := Set.mem_singleton _
    have h_pd := Envelope.algebraMap_mem_pdIdeal (S := Amax) {lineGen t} h_mem
    rw [show algebraMap A.obj (lineEnvelope t).obj t =
      algebraMap (A.obj[ℚ≥0]) (lineEnvelope t).obj (single 0 t) from
        (IsScalarTower.algebraMap_apply A.obj (A.obj[ℚ≥0]) (lineEnvelope t).obj t)]
    change algebraMap (A.obj[ℚ≥0]) (lineEnvelope t).obj (single 0 t) -
      algebraMap (A.obj[ℚ≥0]) (lineEnvelope t).obj (single 1 1) ∈
        pdIdeal (lineEnvelope t).obj
    simpa only [lineGen, map_sub] using h_pd
  exact (Ideal.Quotient.eq.mpr h_sub_mem).symm

/-- The point of the root systems of t modulo 𝔡 at the envelope `lineEnvelope t`: the variable v
modulo 𝔡, and the map from A. -/
private abbrev lineEnvelope.point [CrysPeriodAlgebra] {A : CrysTest Amax} (t : A.obj) :
    (TimesBNat.incl _ ⋙ compatibleRootsAt (pdReduction integersToPdQuotient) ⟨⟦t⟧⟩)
      (lineEnvelope t) :=
  ⟨(⟨(pdQuotientMk _).toMonoidHom.comp (lineEnvelope.var t)⟩, ⟨lineEnvelope.incl t⟩),
    congrArg ULift.up (pdQuotientMk_lineEnvelope_var_ofAdd_one t)⟩

/-- The envelope `lineEnvelope t` with its point `lineEnvelope.point t` represents the root systems
of t modulo 𝔡: for every p-torsion-free p-complete A_max-algebra B, a map f : A → B with a
character of ℚ≥0 in B/𝔡(B) whose value at 1 is f(t) modulo 𝔡 comes from exactly one map from the
envelope to B. -/
private lemma bijective_pointMap_lineEnvelope_point [CrysPeriodAlgebra]
    {A : CrysTest Amax} (t : A.obj) (B : CrysTest Amax) :
    Bijective (pointMap (lineEnvelope.point t) B) := by
  let z : A[ℚ≥0] := lineGen t
  let E : CrysTest Amax := lineEnvelope t
  let i : A ⟶ E := lineEnvelope.incl t
  let v : Multiplicative ℚ≥0 →* E := lineEnvelope.var t
  refine (bijective_iff_existsUnique _).2 ?_
  rintro ⟨⟨⟨w⟩, ⟨f⟩⟩, hw⟩
  -- a root system in `B / 𝔡` lifts uniquely to `χ` in `B`; `(f, χ)` factors uniquely through `E`
  obtain ⟨χ, rfl⟩ := B.property.monoidHom_lift_bijective.surjective w
  have h_diff_mem : f.hom.hom t - χ (.ofAdd 1) ∈ pdIdeal B :=
    SModEq.sub_mem.mp (ULift.ext_iff.mp hw).symm
  have h_lift_mem : ∀ y ∈ ({z} : Set A[ℚ≥0]),
      liftNCAlgHom f.hom.hom χ (fun _ _ ↦ Commute.all _ _) y ∈ pdIdeal B := by
    simpa [z, lineGen] using h_diff_mem
  obtain ⟨g, hg, g_unique⟩ :=
    existsUnique_lift _ {z} (liftNCAlgHom f.hom.hom χ fun _ _ ↦ Commute.all _ _) h_lift_mem
  have hg_v : MonoidHom.comp g.hom.hom v = χ := by
    ext a
    exact (DFunLike.congr_fun hg _).trans (by simp)
  have hg_i : i ≫ g = f := by
    ext c
    exact (DFunLike.congr_fun hg _).trans (by simp)
  subst hg_v hg_i
  refine ⟨⟨g⟩, rfl, ?_⟩
  rintro ⟨g'⟩ hg'
  -- `g'` agrees with `g` on `v`, because lifts of root systems are unique, and on `A`
  obtain ⟨h_roots, h_maps⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp hg')
  have h_roots_mod : (pdQuotientMk B).toMonoidHom.comp (MonoidHom.comp g'.hom.hom v) =
      (pdQuotientMk B).toMonoidHom.comp (MonoidHom.comp g.hom.hom v) :=
    congrArg ULift.down h_roots
  have hv : MonoidHom.comp g'.hom.hom v = MonoidHom.comp g.hom.hom v :=
    B.property.monoidHom_lift_bijective.injective h_roots_mod
  have hi : i ≫ g' = i ≫ g := congrArg ULift.down h_maps
  refine congrArg ULift.up (g_unique g' ?_)
  rw [← hg]
  exact algHom_ext' hv (congrArg (·.hom.hom) hi)

/-- Let t ∈ A be a unit modulo 𝔡(A), E = `lineEnvelope t` with the map i from A and the variable
v, and γ an endomorphism of E that fixes A (`hγ_fix`) and multiplies v^a by [ε^a] for every
a ∈ ℚ≥0 (`hγ_v`). Then B_max ⊗ − (`crysPeriodCoeff`) turns i and γ into a Koszul-exact pair. -/
private lemma koszulExact_lineEnvelope {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra]
    {A : CrysTest Amax} {t : A.obj} (ht : IsUnit (pdQuotientMk A.obj t))
    (γ : lineEnvelope t ⟶ lineEnvelope t)
    (hγ_fix : (lineEnvelope.incl t ≫ γ).hom.hom = (lineEnvelope.incl t).hom.hom)
    (hγ_v : MonoidHom.comp γ.hom.hom (lineEnvelope.var t) =
      (algebraMap Amax (lineEnvelope t).obj).toMonoidHom.comp
        ((algebraMap Ainf Amax).toMonoidHom.comp ((teichmuller p).comp epsPowNNRat)) *
        lineEnvelope.var t) :
    KoszulExact (crysPeriodCoeff.map (lineEnvelope.incl t)) (crysPeriodCoeff.map γ) := by
  let z : A[ℚ≥0] := lineGen t
  let E : CrysTest Amax := lineEnvelope t
  -- the algebra structures on `E` are fixed once, so that later steps do not search for them
  let algebra_A_E : Algebra A E := inferInstance
  let algebra_preEnvelope_E : Algebra (preEnvelope {z}) E := inferInstance
  let v : Multiplicative ℚ≥0 →* E := lineEnvelope.var t
  let e : Multiplicative ℚ≥0 →* Amax :=
    (algebraMap Ainf Amax).toMonoidHom.comp ((teichmuller p).comp epsPowNNRat)
  let γ' : E →ₐ[A] E := ⟨γ.hom.hom, fun c ↦ DFunLike.congr_fun hγ_fix c⟩
  -- the basis `v ^ a * y n` of the uncompleted envelope, with `z ^ n = n ! * y n`
  obtain ⟨y, b, hb, hz⟩ : ∃ (y : ℕ → preEnvelope {z})
      (b : Module.Basis (Set.Ico (0 : ℚ≥0) 1 × ℕ) A (preEnvelope {z})),
      (∀ a n, b (a, n) = algebraMap A[ℚ≥0] _ (single (a : ℚ≥0) 1) * y n) ∧
        ∀ n, algebraMap A[ℚ≥0] _ z ^ n = n ! * y n :=
    exists_preEnvelope_basis A z ((basis ..).reindex NNRat.equivIcoProdNat) (single · 1)
      (by simp [NNRat.equivIcoProdNat]) rfl
  have v_unit_mod : IsUnit (pdQuotientMk E (v (.ofAdd 1))) := by
    rw [pdQuotientMk_lineEnvelope_var_ofAdd_one t]
    exact ht.map (pdQuotientMap _)
  have v_unit : IsUnit (v (.ofAdd 1)) := E.property.isLocalHom_pdQuotientMk.map_nonunit _ v_unit_mod
  -- apply `koszulExact_pd_line` with `q = μ` and `η = [ε ^ a] - 1`; for `0 < a < 1`, `p * η`
  -- divides `μ`
  refine koszulExact_pd_line A E isCompletionBijective_completion (b := b)
    (u := fun a ↦ v (.ofAdd (a : ℚ≥0))) (y := fun n ↦ algebraMap _ E (y n)) (t := t)
    (fun a n ↦ ?_) (fun n ↦ ?_) v_unit rfl
    h.p_cube_dvd_mu h.isUnit_mu γ' ?_ fun a ha ↦ ⟨e (.ofAdd (a : ℚ≥0)) - 1, ?_, ?_⟩
  · -- `hb`: the basis is `v ^ a` times the divided powers `y n`
    exact (congrArg (algebraMap (preEnvelope {z}) E) (hb a n)).trans (map_mul ..)
  · -- `hy`: `(t - v) ^ n = n ! * y n`
    have hz_E : algebraMap A[ℚ≥0] E z = algebraMap A E t - v (.ofAdd 1) := map_sub ..
    simpa [← hz_E] using! congrArg (algebraMap (preEnvelope {z}) E) (hz n)
  · -- `hγv`: `γ v = (μ + 1) • v`, as `[ε] = μ + 1`
    have h_one : γ' (v (.ofAdd 1)) = algebraMap Amax E (e (.ofAdd 1)) * v (.ofAdd 1) :=
      DFunLike.congr_fun hγ_v _
    simpa [e, ← epsPow_one, mu, Algebra.smul_def] using h_one
  · -- `hγu`: `γ (v ^ a) = (η + 1) • v ^ a` with `η = [ε ^ a] - 1`
    have h_a : γ' (v (.ofAdd (a : ℚ≥0))) =
        algebraMap Amax E (e (.ofAdd (a : ℚ≥0))) * v (.ofAdd (a : ℚ≥0)) :=
      DFunLike.congr_fun hγ_v _
    simpa [Algebra.smul_def] using h_a
  · -- `hγu`: `p * η` divides `μ`, as `a` lies strictly between `0` and `1` and is not an
    -- integer
    obtain ⟨-, h_lt_one⟩ : 0 ≤ (a : ℚ≥0) ∧ (a : ℚ≥0) < 1 := a.property
    have h_den : 1 < (a : ℚ≥0).den := by
      refine Nat.lt_of_le_of_ne (a : ℚ≥0).den_pos fun h_den_eq ↦ ha ?_
      simpa [← h_den_eq, lt_def, num] using h_lt_one
    exact h.p_mul_teichmuller_sub_one_dvd h_den

/-- Let A be a p-torsion-free p-complete A_max-algebra (with the standing structure
`CrysPeriodAlgebra`) and y a unit of A/𝔡(A), where 𝔡 is the ideal `New.Variety.pdIdeal` and
`pdReduction` sends D to D/𝔡(D), an O_C-algebra through `integersToPdQuotient`. On such algebras D,
let Y(D) be the pairs of a map f : A → D and a character s : ℚ≥0 → D/𝔡(D) with s(1) = f(y), with the
twist multiplying s by the image of a ↦ (ε^a)^♯. Then forgetting s induces a bijection, in every
degree, from the cohomology of Hom(A, −) to that of Y on the product with Bℕ (the homotopy quotient
by the twist), with coefficients D ↦ B_max ⊗_{A_max} D (`crysPeriodCoeff`). -/
lemma compatibleRootsAreLines_crysTest {p : ℕ} [ThePrime p] [h : CrysPeriodAlgebra] :
    CompatibleRootsAreLines crysPeriodCoeff (pdReduction integersToPdQuotient) := by
  -- Write `𝔡` for the divided power ideal `pdIdeal`. The root systems of `t` modulo `𝔡` are
  -- represented by the divided power envelope `E` of `A[v ^ ℚ≥0]` along `z = t - v`. It has the
  -- topological basis `v ^ a * z ^ n / n !`, `0 ≤ a < 1`, and the twist `γ` multiplies `v ^ a` by
  -- `[ε ^ a]`; `koszulExact_lineEnvelope` gives the exactness that `IsLine.of_acyclic` asks for.
  rintro A ⟨⟨t⟩⟩ ht
  let E : CrysTest Amax := lineEnvelope t
  let i : A ⟶ E := lineEnvelope.incl t
  let v : Multiplicative ℚ≥0 →* E := lineEnvelope.var t
  let x : (TimesBNat.incl _ ⋙ compatibleRootsAt (pdReduction integersToPdQuotient) ⟨⟦t⟧⟩) E :=
    lineEnvelope.point t
  have x_univ : ∀ B : CrysTest Amax, Bijective (pointMap x B) :=
    bijective_pointMap_lineEnvelope_point t
  -- the twist of the universal point is induced by an endomorphism `γ` of `E`
  obtain ⟨⟨γ⟩, hγ⟩ := (x_univ E).surjective ((TimesBNat.shiftEnd _ 1).asHom.app E x)
  obtain ⟨hγ_roots, hγ_maps⟩ := Prod.ext_iff.mp (Subtype.ext_iff.mp hγ)
  refine .of_acyclic (ψ := 𝟭 _) (F' := crysPeriodCoeff) (isoOfAppBijective _ x_univ)
    (IsCohomEquiv.of_isIso _).bij i γ (fun D f ↦ rfl) ⟨uliftCoyonedaEquiv.injective hγ⟩ ?_
  -- `γ (v ^ a) = [ε ^ a] * v ^ a`: this holds modulo `𝔡`, and lifts of root systems are unique
  let e : Multiplicative ℚ≥0 →* Amax :=
    (algebraMap Ainf Amax).toMonoidHom.comp ((teichmuller p).comp epsPowNNRat)
  have hγ_v : MonoidHom.comp γ.hom.hom v = (algebraMap Amax E).toMonoidHom.comp e * v := by
    refine E.property.monoidHom_lift_bijective.injective (MonoidHom.ext fun a ↦ ?_)
    refine (DFunLike.congr_fun (congrArg ULift.down hγ_roots) a).trans ?_
    exact congrArg (pdQuotientMap _ · * _) (integersToPdQuotient_untilt _)
  -- `γ` fixes the image of `A`
  have hγ_i : i ≫ γ = i := congrArg ULift.down hγ_maps
  exact koszulExact_lineEnvelope ht γ (by rw [hγ_i]) hγ_v

end CrystallineLines

/-!
## The comparison on a chart étale over a torus

A root system of t is a character of ℚ≥0 with value t at 1.
-/

section CrystallineChart

open CategoryTheory AddMonoidAlgebra CommRingCat RingHom TensorProduct Function
  Algebra.TensorProduct MvPolynomial Fin Comparison TimesBNat Functor ULift

variable {p : ℕ} [ThePrime p]

/-- Let P be a closed class of functors from C × Bℕ to abelian groups (`IsClosedClass`: P holds
for zero objects, and along a short exact sequence whose first term is in P, the middle term is in
P exactly when the last one is). If P holds for the free abelian group functor of Y × ℕ (Y
restricted to C, times ℕ with its shift), then it holds for that of Y: the short exact sequence
`TimesBNat.shortExact_induced` resolves ℤ[Y] by two copies of ℤ[Y × ℕ]. -/
lemma IsClosedClass.of_prod_nat {C : Type 1} [Category C] {P : (TimesBNat C ⥤ Ab) → Prop}
    (hP : IsClosedClass P) {Y : TimesBNat C ⥤ Type 1}
    (h : P (freeAb (MonoidalCategory.tensorObj (TimesBNat.fst C ⋙ incl C ⋙ Y) natWithShift))) :
    P (freeAb Y) := by
  obtain ⟨-, h_two_of_three⟩ := hP
  obtain ⟨w, h_exact⟩ := shortExact_induced Y
  exact (h_two_of_three _ h_exact h).mp h

variable {C C' : Type 1} [Category C] [Category C']
  {F : AbFunctor C} {F' : AbFunctor C'} {c : Comparison (C := C) (C' := C') F F'}
  {ψ : C ⥤ CommAlg OC} {ψ' : C' ⥤ CommAlg OC} {η : ψ' ⟶ c.functor ⋙ ψ} in
/-- Let c be a comparison from F on C to F' on C' (a functor φ : C' ⥤ C with a map of coefficients),
ψ and ψ' functors to O_C-algebras with η : ψ' ⟶ φ ⋙ ψ, and U a functor on O_C-algebras. Let t₁, …,
t_n be unit-valued functions on U (`h_unit`), x a point of U(T), and r_i root systems of the t_i(x),
that is, characters of ℚ≥0 with r_i(1) = t_i(x) (`h_root`). Suppose that T, with x and the r_i,
represents the points y of U together with root systems s_i of the t_i(y) (`h_rep`). Suppose root
systems form lines (`CompatibleRootsAreLines`) for ψ with F and for ψ' with F': for each unit of
ψ(A), projecting its root systems to Hom(A, −) is bijective on cohomology. Then bijectivity of c on
the functor represented by T (`hT`) implies bijectivity on U. Here c is bijective on P when the maps
Hⁿ(ψ ⋙ P, F) → Hⁿ(ψ' ⋙ P, F') induced along η are bijective for all n. -/
lemma Comparison.IsBijective.isBijectiveOn_of_compatibleRoots {n : ℕ} {U : CommAlg OC ⥤ Type 1}
    {T : CommAlg OC} (h_lines : CompatibleRootsAreLines F ψ)
    (h_lines' : CompatibleRootsAreLines F' ψ')
    (hT : c.IsBijectiveOn η (reprBy T)) (t : Fin n → (U ⟶ underlyingSet))
    (x : (fun X : Type 1 ↦ X) (U.obj T))
    (r : Fin n → Multiplicative ℚ≥0 →* T)
    (h_unit : ∀ (i : Fin n) (A : CommAlg OC) (y : (fun X : Type 1 ↦ X) (U.obj A)),
      IsUnit (t i A y).down)
    (h_root : ∀ i : Fin n, ⟨r i (Multiplicative.ofAdd 1)⟩ = t i T x)
    (h_rep : ∀ (A : CommAlg OC) (y : (fun X : Type 1 ↦ X) (U.obj A))
      (s : Fin n → Multiplicative ℚ≥0 →* A),
      (∀ i : Fin n, ⟨s i (Multiplicative.ofAdd 1)⟩ = t i A y) →
      ∃! f : (reprBy T).obj A,
        pointMap x A f = y ∧ ∀ i : Fin n, MonoidHom.comp f.down.hom (r i) = s i) :
    c.IsBijectiveOn η U := by
  -- Induction on the number of units, adjoining the roots of `t 0` first.
  induction n generalizing U with
  | zero =>
    -- With no unit, `h_rep` says that `x` represents `U`.
    have h_bij : AllBijective fun A : CommAlg OC ↦ (pointMap x).app A := by
      simp_all [AllBijective, bijective_iff_existsUnique]
    exact (c.isClosedClass η).freeAb_of_bijective (pointMap x) h_bij hT
  | succ n ih =>
    -- `Y` is the functor of points of `U` with a root system of `t 0`, with its action of `ℕ`. It
    -- is a line over `U` on both sides, because its fibres over points are.
    let Y : TimesBNat (CommAlg OC) ⥤ Type 1 := fibreProd compatibleRoots.atOne (whiskerLeft _ (t 0))
    let a : Y ⟶ TimesBNat.fst _ ⋙ U := fibreProd.snd ..
    have h_line {D : Type 1} [Category D] {G : AbFunctor D} {χ : D ⥤ CommAlg OC}
        (h : CompatibleRootsAreLines G χ) : IsLine G ((χ.prod _).whiskerLeft a) :=
      isBijective_of_fibres (χ.whiskerLeft (t 0))
        (isPullback_fibreProd.map (Variety.restrictAlong _)) fun B y ↦ h _ _ (h_unit 0 _ _)
    -- With the action forgotten, `Y` carries the `n` other units and is covered by `ih`.
    have hY : c.IsBijectiveOn η (incl _ ⋙ Y) := by
      refine ih ((incl _).whiskerLeft a ≫ t ·.succ) ⟨(_, _), h_root 0⟩ _
        (fun i B y ↦ h_unit i.succ B _) (tail h_root) ?_
      rintro A ⟨⟨⟨s₀⟩, y⟩, hs₀⟩ s hs
      -- A root system `s₀` of `t 0` and root systems `s` of the others are one tuple `cons s₀ s`.
      refine (existsUnique_congr fun f ↦ ?_).1 (h_rep A y (cons s₀ s) (cases hs₀ hs))
      -- a point of `Y` is a subtype only after unfolding `fibreProd`, which `rw` does not do
      erw [Subtype.ext_iff, Prod.mk_inj, up_inj, forall_fin_succ]
      tauto
    let c' : Comparison (TimesBNat.fst C ⋙ F) (TimesBNat.fst C' ⋙ F') :=
      ⟨c.functor.prod (𝟭 _), (TimesBNat.fst C').whiskerLeft c.coeffHom⟩
    -- The comparison `c'` over `C × Bℕ` is bijective on `Y × ℕ`, which on both sides has the
    -- cohomology of `Y` with the action forgotten (`isLine_fst`); hence it is bijective on
    -- `Y`.
    have hY' : c'.IsBijectiveOn (ψ := ψ.prod (𝟭 _)) (η.prod (𝟙 _)) Y := by
      -- `(… :)` elaborates the term before unifying it with the goal
      refine ((c'.isClosedClass (ψ := ψ.prod (𝟭 _)) (η.prod (𝟙 _))).of_prod_nat (Y := Y)
        fun m ↦ ?_ :)
      refine ((isLine_fst (X := ψ ⋙ incl _ ⋙ Y) m).of_comp_iff _).1 ?_
      refine (funext pull_trans).symm.subst (hY.trans isLine_fst ?_ m)
      exact freeAb.hom_ext fun _ _ ↦ rfl
    -- Both lines carry the bijection from `Y` down to `U`.
    refine ((h_line h_lines').trans_iff ?_).1 ((h_line h_lines).trans hY' rfl)
    exact freeAb.hom_ext fun _ _ ↦ rfl

/-- Assume the conditions `CrysPeriodAlgebra` on A_max. On p-adic tests (`PadicTest.algFunctor`
sends a test to its O_C-algebra), the root systems of every unit form a line
(`CompatibleRootsAreLines`) for the coefficients of the crystalline comparison, B_max ⊗ D read on
the thickening `crysThickening` of the test. That is, for every test A and unit y of its
O_C-algebra, the projection from the root systems of y to Hom(A, −) is bijective on cohomology with
these coefficients. -/
lemma compatibleRootsAreLines_padicTest [h : CrysPeriodAlgebra] :
    CompatibleRootsAreLines (crysThickening ⋙ crysPeriodCoeff) PadicTest.algFunctor := by
  intro c v hv
  -- The fibre `Y` is a line for the coefficients `S^♭ ⊗ (O^♭ ⊗ A_max) ⊗ 𝔪` (`h_line`), and it has
  -- flat base change once the action of `ℕ` is forgotten (`h_fp`).
  obtain ⟨h_fp, h_line⟩ := c.isLine_compatibleRoots
    (isAcyclicOnPerfect_almostCoeff h.pFlat_smul_eq_zero) v
    hv
  let Y : PadicTest × SingleObj (Multiplicative ℕ) ⥤ Type 1 :=
    compatibleRootsAt PadicTest.algFunctor v
  -- Base change to `Period.Bmax` holds for `Y × ℕ` by `isLine_fst`, hence for `Y`.
  have h_flat (G : CommAlg Period.OFlat ⥤ ModuleCat Period.Amax) :
      AllBijective
        (baseChangeMap Period.Bmax Period.Bmax (freeAb Y)
          ((TimesBNat.fst PadicTest ⋙ PadicTest.tilt) ⋙ G) ·) := by
    have h_nat :=
      (isLine_fst.baseChangeMap_bijective_iff (T := Period.Bmax) (M := Period.Bmax)
          (Φ := PadicTest.tilt ⋙ G) (β := 𝟙 _) h_fp).mpr
        ((coeffCompBijective_id_iff_restrict (.refl _)).mpr isLine_fst)
    -- `(… :)` elaborates the term first; unifying it with the goal directly times out
    exact (HasBaseChange.devissage.isClosedClass.of_prod_nat h_nat :)
  -- Lift from these coefficients to `B_max ⊗ (A_max ⊗ W(S^♭))^`.
  -- `(… :)` elaborates the term first; unifying it with the goal directly times out
  exact ((coeffCompBijective_id_iff_restrict (.refl _)).mp
    (.periodAlg_of_almostCoeff (hasFlatBaseChange_freeAb_reprBy _) h.toIsPeriodRingPair h_flat
      PadicTest.isPerfectTorsionFree_tilt (fun X ↦ X.fst.isPerfectTorsionFree_tilt)
      ((coeffCompBijective_id_iff_restrict (.refl _)).mpr h_line)) :)

/-- Crystalline comparison on a chart. Assume `New.Variety.CrysPeriodAlgebra`, let O_C be an
R-algebra, and let t_1, …, t_d be units of the R-algebra B such that the map R[X_1, …, X_d] → B,
X_i ↦ t_i (`polyEval t`), is étale. Then the functor of R-algebra maps from B to O_C-algebras
satisfies `New.Variety.HasCrysComparison`: restriction from p-complete p-torsion-free A_max-algebras
to p-adic tests is bijective on cohomology. -/
lemma hasCrysComparison_chart [h : CrysPeriodAlgebra] {R : Type} [CommRing R] [Algebra R OC] {d : ℕ}
    {B : CommAlg R} (t : Fin d → B) (ht : Etale (polyEval t)) (hu : ∀ i : Fin d, IsUnit (t i)) :
    HasCrysComparison (restrictAlg R OC ⋙ reprBy B) := by
  -- Adjoin all roots of the `t i`: `B' = OC[G] ⊗ B` over `R[X]`, `G = ℚ≥0 ^ d`, is étale over the
  -- monoid algebra, and it represents points of `B` together with root systems of the `t i`.
  let G : Type := Fin d → ℚ≥0
  let g : MvPolynomial (Fin d) R →ₐ[R] OC[G] := aeval fun i ↦ of OC G (Pi.single i 1)
  algebraize [g.toRingHom, polyEval t]
  let B' : CommAlg OC := .of _ (OC[G] ⊗[MvPolynomial (Fin d) R] B)
  have tmul_eq (x : MvPolynomial (Fin d) R) : g x ⊗ₜ 1 = 1 ⊗ₜ polyEval t x := tmul_one_eq_one_tmul x
  -- Algebra maps from `OC[G]` are `d`-tuples of characters of `ℚ≥0`.
  let e (A : CommAlg OC) : (OC[G] →ₐ[OC] A) ≃ (Fin d → Multiplicative ℚ≥0 →* A) :=
    (lift OC A G).symm.trans (Pi.monoidHomMulEquiv (fun _ ↦ Multiplicative _) A).1
  -- The universal point is `b ↦ 1 ⊗ b`; the universal root systems are `e _ includeLeft`.
  let x : (restrictAlg R _ ⋙ reprBy B).obj B' :=
    ⟨CommAlg.homOfRingHom includeRight.1 fun c ↦ by simpa using! (tmul_eq (C c)).symm⟩
  refine .isBijectiveOn_of_compatibleRoots compatibleRootsAreLines_crysTest
    compatibleRootsAreLines_padicTest
    (hasCrysComparison_of_etale G B') (fun i ↦ {app _ := ↾fun y ↦ ⟨y.down.hom (t i)⟩}) x
    (e _ includeLeft) (fun i _ _ ↦ (hu i).map _)
    (fun i ↦ up_inj.2 (by simpa [g] using! tmul_eq (X i))) fun A ⟨y⟩ ↦ ?_
  -- A point `y` of `B` and a map `F` from `OC[G]` that agree on `R[X]` glue uniquely through `B'`.
  refine (e A).forall_congr_right.1 fun F hF ↦ ?_
  have pushout := isPushout_tensorProduct (MvPolynomial (Fin d) R) OC[G] B
  -- `F` and `y` agree on `R[X]`; after `simp` both goals are the commuting facts
  obtain ⟨f, hf_left, hf_right⟩ := pushout.exists_desc (ofHom F.1) (ofHom y.1.1) <| by
    ext c <;> simp [g, algebraMap_toAlgebra]
    · -- On constants both are maps of `R`-algebras.
      exact (F.commutes _).trans (y.hom.commutes _).symm
    · exact up_inj.1 (hF _)
  refine ⟨⟨CommAlg.homOfRingHom f.hom fun c ↦
    (ConcreteCategory.congr_hom hf_left _).trans (F.commutes c)⟩, ⟨?_, fun i ↦ ?_⟩, ?_⟩
  · exact congr(⟨CommAlg.homOfRingHom $hf_right.1 _⟩)
  · ext
    exact ConcreteCategory.congr_hom hf_left _
  · -- Uniqueness: `y` and `F` are the restrictions of `f'` to the two factors.
    rintro ⟨f'⟩ ⟨⟨⟩, hf'⟩
    cases (e A).injective (a₁ := f'.1.comp includeLeft) (funext hf')
    cases pushout.hom_ext hf_left hf_right
    rfl

end CrystallineChart

/-!
## Spanning of period cohomology by crystalline classes

Here S is a ring with a map r : R → S/𝔡(S), O_C is an R-algebra, A_max an S-algebra, and V a
subfunctor of a functor X on R-algebras.

* `New.Variety.crysComparison`, `New.Variety.toCrysPoints`: the comparison from p-torsion-free
  p-complete S-algebras to p-adic tests, and the map from V on p-adic tests to D ↦ V(D/𝔡).
-/

section CrystallineClasses

open CategoryTheory ObjectProperty TensorProduct Ideal Function Functor Period Submodule LinearEquiv
  IsDiscreteValuationRing MvPolynomial Comparison H Module Abelian Flat LinearMap Quotient Envelope

variable {p : ℕ} [ThePrime p]
  {S R : Type} [CommRing S] [CommRing R]
  {r : R →+* S ⧸ pdIdeal S} {X : CommAlg R ⥤ Type 1} (V : Subfunctor X)

/-- Flat base change for the maps from an S/𝔡(S)-algebra to reductions modulo divided powers. Here
𝔡 is the ideal `New.Variety.pdIdeal` of the x with n! ∣ x^n for all n, and G is a commutative
S/𝔡(S)-algebra. The free abelian group on the functor B ↦ Hom(G, B/𝔡(B)), on p-torsion-free
p-complete S-algebras B, has flat base change (`New.Variety.HasFlatBaseChange`): its cohomology
commutes with tensoring by flat modules. -/
lemma HasFlatBaseChange.pdReduction_reprBy (G : CommAlg (S ⧸ pdIdeal S)) :
    HasFlatBaseChange (freeAb.obj (pdReduction (RingHom.id (S ⧸ pdIdeal S)) ⋙ reprBy G)) := by
  -- Čech descent along the cover `q : L ⟶ Hom (G, – / 𝔡)`, where a point of `L B` is a map
  -- `G ⟶ B / 𝔡` together with a lift to `B` of the image of each element of `G`.
  let ρ : CrysTest S ⥤ CommAlg (S ⧸ pdIdeal S) := pdReduction (.id (S ⧸ pdIdeal S))
  let L : CrysTest S ⥤ Type 1 := .mk
    (fun B ↦ {x : ULift (G ⟶ ρ.obj B) × (G → B) // ∀ g, (x.2 g : B ⧸ pdIdeal B) = x.1.1 g})
    fun f ↦ ↾fun x ↦ ⟨(⟨x.1.1.1 ≫ ρ.map f⟩, f.1 ∘ x.1.2), fun g ↦ congr(ρ.map f $(x.2 g))⟩
  let q : L ⟶ ρ ⋙ reprBy G := .mk fun B ↦ ↾fun x ↦ x.1.1
  -- Lifts can always be chosen, so the image of `q` is everything.
  have h_onto (B : CrysTest S) : Bijective ((Subfunctor.range q).ι.app B) := by
    refine (Equiv.subtypeUnivEquiv fun y ↦ ?_).bijective
    let lifts : G → B := fun g ↦ Quot.out (y.down.hom g)
    exact ⟨⟨(y, lifts), fun g ↦ Quot.out_eq (y.down.hom g)⟩, rfl⟩
  refine isClosedClass.freeAb_of_bijective _ h_onto fun S' T M ↦
    fun Φ ↦ HasBaseChange.devissage.allBijective_freeAb_range_of_cech q fun m ↦ ?_
  -- The `(m + 1)`-fold fibre power of `q` is represented by the envelope `E` of the polynomial
  -- ring on `m + 1` copies of `G` along the kernel of `π : X (i, g) ↦ g`.
  let π : MvPolynomial (Fin (m + 1) × G) S →+* G :=
    eval₂Hom ((algebraMap (S ⧸ pdIdeal S) G).comp (pdQuotientMk S)) Prod.snd
  have hπ : Surjective π := fun g ↦ ⟨X (0, g), by simp [π]⟩
  let E : CrysTest S := Envelope S {f | π f = 0}
  -- The kernel of `π` lands in `𝔡 E`, so `π` induces `y : G → E / 𝔡`.
  have h_ker_le : RingHom.ker π ≤
      RingHom.ker ((pdQuotientMk E).comp (algebraMap (MvPolynomial (Fin (m + 1) × G) S) E)) :=
    fun f hf ↦ eq_zero_iff_mem.2 (algebraMap_mem_pdIdeal S _ hf)
  obtain ⟨y, hy⟩ : ∃ y : G →+* E ⧸ pdIdeal E, ∀ x : MvPolynomial (Fin (m + 1) × G) S,
      y (π x) = Ideal.Quotient.mk (pdIdeal E) (algebraMap (MvPolynomial (Fin (m + 1) × G) S) E x) :=
    ⟨π.liftOfSurjective hπ ⟨_, h_ker_le⟩, π.liftOfSurjective_comp_apply hπ ⟨_, h_ker_le⟩⟩
  -- `y` is a map of `S / 𝔡`-algebras: on the class of `s : S` both sides are the class of `s`.
  have hy_algebraMap (c : S ⧸ pdIdeal S) :
      y (algebraMap (S ⧸ pdIdeal S) G c) = algebraMap (S ⧸ pdIdeal S) (ρ.obj E) c := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [show algebraMap (S ⧸ pdIdeal S) G (Ideal.Quotient.mk _ s) = π (C s) by simp [π], hy]
    exact congrArg (Ideal.Quotient.mk (pdIdeal E))
      (IsScalarTower.algebraMap_apply S (MvPolynomial (Fin (m + 1) × G) S) E s).symm
  let y' : G ⟶ ρ.obj E := CommAlg.homOfRingHom y hy_algebraMap
  -- The variable `X (i, g)` of the envelope lifts `y g`.
  have hy_X (i : Fin (m + 1)) (g : G) :
      Ideal.Quotient.mk (pdIdeal E) (algebraMap (MvPolynomial (Fin (m + 1) × G) S) E (X (i, g))) =
        y g := by
    simp [← hy, π]
  -- The universal point: `y` with the lifts `g ↦ X (i, g)`.
  let z : (cech q m).obj E :=
    ⟨fun i ↦ ⟨(⟨y'⟩, fun g ↦ algebraMap (MvPolynomial _ S) E (X (i, g))), hy_X i⟩, fun _ _ ↦ rfl⟩
  -- Representable functors have base change, so it remains to see that `z` is universal.
  refine HasBaseChange.devissage.isClosedClass.freeAb_of_bijective (pointMap z)
    (fun B ↦ (bijective_iff_existsUnique _).2 fun e ↦ ?_)
        (HasBaseChange.baseChangeMap_bijective_freeAb_reprBy E)
  -- A point `e` over `B` gives `k : X (i, g) ↦` (the `i`-th lift of `g`). It sends the kernel
  -- of `π` into `𝔡 B`, because modulo `𝔡 B` it is the common map `G ⟶ B / 𝔡` composed with `π`.
  let k : MvPolynomial (Fin (m + 1) × G) S →ₐ[S] B := aeval fun (i, g) ↦ (e.val i).val.2 g
  -- All points of `e` have the same map `φ : G → B / 𝔡`, and each lift reduces to it.
  let φ : G →+* B ⧸ pdIdeal B := (e.val 0).val.1.down.hom.toRingHom
  have h_lift (i : Fin (m + 1)) (g : G) :
      Ideal.Quotient.mk (pdIdeal B) ((e.val i).val.2 g) = φ g := by
    rw [(e.val i).property g, show (e.val i).val.1 = (e.val 0).val.1 from e.property i 0]
    rfl
  have h_k_mod (f) : Ideal.Quotient.mk (pdIdeal B) (k f) = φ (π f) := by
    induction f using MvPolynomial.induction_on with
    | C s =>
      have h_commutes : φ (algebraMap (S ⧸ pdIdeal S) G (pdQuotientMk S s)) =
          algebraMap S (B ⧸ pdIdeal B) s :=
        (e.val 0).val.1.down.hom.commutes _
      simp [k, π, h_commutes]
    | add a b ha hb => simp [ha, hb]
    | mul_X a v ha => simp [k, π, ha, h_lift]
  have hk (f : MvPolynomial (Fin (m + 1) × G) S) (hf : π f = 0) : k f ∈ pdIdeal B := by
    rw [← eq_zero_iff_mem, h_k_mod, hf, map_zero]
  -- A map out of `E` is the same as a map out of the polynomial ring sending the kernel into `𝔡 B`.
  refine (Equiv.ulift.existsUnique_congr fun g ↦ ?_).2 (existsUnique_lift _ _ k hk)
  -- A map `g : E ⟶ B` sends `z` to `e` exactly when it extends `k`, since a point of `L B` is
  -- determined by its lifts: its map to `B / 𝔡` sends each element to the class of its lift.
  have h_inj : Injective fun a : L.obj B ↦ a.val.2 := by
    rintro ⟨⟨⟨φa⟩, la⟩, ha⟩ ⟨⟨⟨φb⟩, lb⟩, hb⟩ (rfl : la = lb)
    obtain rfl : φa = φb := CommAlgCat.hom_ext (AlgHom.ext fun g ↦ (ha g).symm.trans (hb g))
    rfl
  -- The `b`-lift of the `i`-th point of `g · z` is the image under `g` of the variable `X (i, b)`.
  have h_lift_pointMap (i : Fin (m + 1)) (b : G) :
      (((pointMap z).app B g).val i).val.2 b =
        g.down.hom.hom (algebraMap (MvPolynomial (Fin (m + 1) × G) S)
          (PrincipalCompletion (preEnvelope {f | π f = 0}) p) (X (i, b))) :=
    rfl
  -- Both sides say that for each `i` and `b`, `g` sends `X (i, b)` to the `b`-lift of the
  -- `i`-th point of `e`.
  refine Subtype.ext_iff.trans ?_
  simp [← h_inj.eq_iff, _root_.funext_iff, MvPolynomial.algHom_ext_iff, k, h_lift_pointMap]

/-- Flat base change for the points of V modulo divided powers. Suppose that V satisfies
`New.Variety.IsCharting` (V covers X and is built from charts étale over tori). Then the free
abelian group on D ↦ V(D/𝔡(D)), on p-torsion-free p-complete S-algebras D, has flat base change
(`New.Variety.HasFlatBaseChange`). Here D/𝔡(D) is an R-algebra through r : R → S/𝔡(S). -/
lemma hasFlatBaseChange_freeAb_pdReduction_of_isCharting (hV : IsCharting V) :
    HasFlatBaseChange (freeAb.obj (pdReduction r ⋙ V.toFunctor)) := by
  algebraize [r]
  -- It holds on each chart by `New.Variety.HasFlatBaseChange.pdReduction_reprBy`.
  obtain ⟨-, h_charts⟩ := hV
  exact h_charts _ (HasFlatBaseChange.isClosedClass.comap (restrictAlong _)) fun b _ ↦
    ((HasFlatBaseChange.isClosedClass.comap
      (restrictAlong (@pdReduction p _ S ..))).freeAb_of_bijective
      _ (pointMap_algBaseChange_unit_bijective b.coordRing) (.pdReduction_reprBy _) :)

section

variable {C C' C'' : Type 1} [Category.{0} C] [Category.{0} C'] [Category.{0} C'']
  {A K : Type} [CommRing A] [CommRing K] {L : C' ⥤ C} {U : C ⥤ C'} (adj : L ⊣ U) (φ : C'' ⥤ C)
  (Θ : C ⥤ CommAlg A)

/-- For an adjunction L ⊣ U, a functor φ into the source of U and a functor Θ to A-algebras, the
map of A-modules Θ(L(U(φ c))) → Θ(φ c) induced by the counit, natural in c. -/
private def counitCoeff :
    (φ ⋙ U) ⋙ (L ⋙ Θ) ⋙ asModules (𝟭 (CommAlg A)) ⟶ asModules (φ ⋙ Θ) :=
  φ.whiskerLeft (whiskerRight adj.counit (asModules Θ))

/-- Let L ⊣ U. If restriction along φ, via v : Y'' ⟶ Y ∘ U ∘ φ, is bijective on the cohomology of Y
∘ U with coefficients G ∘ Θ, then the comparison along U ∘ φ given by the counit is bijective on the
cohomology of Y with coefficients G ∘ Θ ∘ L. -/
private lemma coeffCompBijective_counitCoeff (G : ModuleCat A ⥤ ModuleCat K) {Y : C' ⥤ Type 1}
    {Y'' : C'' ⥤ Type 1} (v : Y'' ⟶ (φ ⋙ U) ⋙ Y)
    (hv : (Comparison.restrict φ (moduleCoeff (asModules Θ ⋙ G))).IsBijective
      (freeAbMap (Y := U ⋙ Y) v)) :
    CoeffCompBijective (counitCoeff adj φ Θ) (freeAbMap v) G := by
  refine (isBijective_of_adj (F := moduleCoeff (asModules Θ ⋙ G)) adj).trans hv ?_
  exact freeAb.hom_ext fun _ _ ↦ rfl

end

variable [h : CrysPeriodAlgebra] [Algebra R OC] [Algebra S Amax]
  (i : pdReduction integersToPdQuotient ⋙ restrictAlg R OC ⟶ CrysTest.restrictScalars S ⋙
    pdReduction r)

/-- The comparison (a functor from p-adic tests with a map of coefficient functors) along the
functor sending a p-adic test c to D = completed A_max ⊗ W(c^♭), viewed over S, from coefficients D
to B_max ⊗ D by x ↦ 1 ⊗ x. -/
abbrev crysComparison :
    Comparison (moduleCoeff (asModules (ι fun (A : CommAlg S) ↦ IsCompleteTorsionFree A)))
      (moduleCoeff (asModules (crysThickening ⋙
        ι fun (A : CommAlg Amax) ↦ IsCompleteTorsionFree A) ⋙ tensorWith Bmax Bmax)) :=
  Comparison.of (F := moduleCoeff (asModules (ι _))) (crysThickening ⋙ CrysTest.restrictScalars S :)
    (tensorWith.mk Bmax (1 : Bmax) (asModules (crysThickening ⋙ ι _)))

/-- The natural map V(c) → V(D/𝔡(D)) on p-adic tests c induced by `New.Variety.testToPdReduction`
followed by i, which passes from the R-structure through O_C to the one through r, D the completion
of A_max ⊗ W(c^♭) viewed over S. -/
def toCrysPoints :
    PadicTest.algFunctor ⋙ restrictAlg R OC ⋙ V.toFunctor ⟶
      (crysThickening ⋙ CrysTest.restrictScalars S) ⋙ pdReduction r ⋙ V.toFunctor :=
  -- Apply `V` to `testToPdReduction`, read over `R`, followed by the comparison `i` at the ring
  -- given by `crysThickening`.
  (whiskerRight (whiskerRight testToPdReduction (restrictAlg R OC) ≫ crysThickening.whiskerLeft i)
    V.toFunctor :)

/-- Completed base change along S → A_max: the functor sending a p-torsion-free p-complete
S-algebra D to the p-adic completion of A_max ⊗_S D. As A_max is flat over S, this completion is
again p-torsion-free. -/
private def crysBaseChange [Module.Flat S Amax] : CrysTest S ⥤ CrysTest Amax :=
  lift (fun B ↦ IsCompleteTorsionFree B.1) (ι _ ⋙ algBaseChange Amax ⋙ algCompletion Amax p)
    fun D ↦
      isCompleteTorsionFree_completion fun _ _ h_smul ↦
        D.property.isSMulRegular_natCast.lTensor _ (mod_cast h_smul)

/-- The map from A_max ⊗_S D to its p-adic completion (`crysBaseChange` of D), natural in the
p-torsion-free p-complete S-algebra D. -/
private def toCrysBaseChange [Module.Flat S Amax] :
    ((ι _ ⋙ algBaseChange Amax) ⋙ 𝟭 (CommAlg Amax) : CrysTest S ⥤ CommAlg Amax) ⟶
      crysBaseChange ⋙ ι _ :=
  (ι _ ⋙ algBaseChange _).whiskerLeft (algCompletion.of ..)

/-- Completed base change along S → A_max (`crysBaseChange`) is left adjoint to restriction of
scalars, between p-torsion-free p-complete S-algebras and A_max-algebras. -/
private def crysBaseChangeAdj [Module.Flat S Amax] :
    crysBaseChange (S := S) ⊣ CrysTest.restrictScalars S := by
  -- Maps from the completion of `Amax ⊗ A` to the complete algebra `B` are maps from `Amax ⊗ A`.
  have bij_cpl (A : CrysTest S) (B : CrysTest Amax) :
      Bijective fun g : (crysBaseChange.obj A).obj ⟶ B.obj ↦ toCrysBaseChange.app A ≫ g :=
    (isCompletionBijective_completion (B := (algBaseChange Amax).obj A.obj)).comp_bijective
      (toCrysBaseChange.app A) B.property.complete
  let homEquiv (A : CrysTest S) (B : CrysTest Amax) :
      (crysBaseChange.obj A ⟶ B) ≃ (A ⟶ (CrysTest.restrictScalars S).obj B) :=
    -- Forget the subcategory, restrict along the map to the completion (`B` is complete), and use
    -- the adjunction of base change.
    .trans (.mk _ .mk) <| .trans (.ofBijective _ (bij_cpl A B)) <|
      (algBaseChangeAdj.homEquiv ..).trans (.mk (fun f ↦ ⟨f⟩) fun f ↦ f.hom)
  refine .mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun f ↦ (homEquiv ..).surjective.forall.2 fun g ↦ ?_
      homEquiv_naturality_right := fun _ _ ↦ rfl }
  -- Naturality in `A`: both sides restrict `g` along `f` and the map to the completion.
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
  ext
  exact congrArg _ (toCrysBaseChange.naturality_apply f (1 ⊗ₜ _))

attribute [-instance] addCommGroupH in
/-- Completing the coefficients is bijective on cohomology, under a finiteness condition. Let S be a
p-torsion-free p-complete discrete valuation ring with uniformiser p, over which A_max is a flat
algebra. Let N be a functor to abelian groups on p-torsion-free p-complete S-algebras D that has
flat base change (`New.Variety.HasFlatBaseChange`). Let L D be the p-adic completion of A_max ⊗_S D
(`crysBaseChange`). Suppose that B_max ⊗ H^m(N, L D) is a finite B_max-module in every degree m.
Then the map H^n(N, A_max ⊗_S D) → H^n(N, L D) induced by the completion is bijective. -/
private lemma bijective_pullₗ_toCrysBaseChange [IsDomain S] [IsDiscreteValuationRing S]
    [Module.Flat S Amax] (hS : IsCompleteTorsionFree S) (hp : Irreducible (p : S))
    {N : CrysTest S ⥤ Ab} (hN : HasFlatBaseChange N)
    (h_fin : ∀ m : ℕ, Module.Finite Bmax
      (Bmax ⊗[Amax] H N (moduleCoeff ((crysBaseChange ⋙ ι _) ⋙ asModules (𝟭 (CommAlg Amax)))) m))
    (n : ℕ) :
    Bijective (pullₗ (φ := 𝟭 (CrysTest S)) (Φ := asModules (ι _) ⋙ tensorWith Amax Amax)
      (Φ' := asModules (crysBaseChange ⋙ ι _)) (N := N)
      (whiskerRight toCrysBaseChange (asModules (𝟭 (CommAlg Amax)))) (𝟙 N) n) := by
  -- By flat base change and reduction mod `p`, it suffices that `H^m(N, D)` have finite rank
  -- over `S` whenever the kernel of the map is `p`-divisible. We show that independent families
  -- stay independent in `Bmax ⊗ H^m(N, L D)`, which is finite.
  -- A topological basis of `Amax` over `S`, given by its coordinate functionals. `h_max` and
  -- `h_complete` are the instances that `Amax.nonempty_adicBasis` needs.
  have h_max : (Ideal.span {(p : S)}).IsMaximal := hp.prime.isMaximal_span_singleton
  have h_complete : IsAdicComplete (Ideal.span {(p : S)}) S := hS.complete
  obtain ⟨coord⟩ := Amax.nonempty_adicBasis S (rfl : Ideal.span {(p : S)} = _)
  -- `flatEquiv m` is flat base change, and `complMap m` passes from the coefficients `Amax ⊗ D` to
  -- their completion.
  let flatEquiv (m : ℕ) : Amax ⊗[S] H N (moduleCoeff (asModules (ι _))) m ≃ₗ[Amax]
      H N (moduleCoeff (asModules (ι _) ⋙ tensorWith Amax Amax)) m :=
    ofBijective _ (hN S Amax Amax (asModules (ι _)) m)
  -- `toCompl` is the map of coefficients to the completion, typed as
  -- `isBijective_of_isReductionMod` states it.
  let toCompl : 𝟭 (CrysTest S) ⋙ asModules (ι _) ⋙ tensorWith Amax Amax ⟶
      asModules (crysBaseChange ⋙ ι _) :=
    whiskerRight toCrysBaseChange (asModules (𝟭 (CommAlg Amax)))
  let complMap (m : ℕ) : H N (moduleCoeff (asModules (ι _) ⋙ tensorWith Amax Amax)) m →ₗ[Amax]
      H N (moduleCoeff (asModules (crysBaseChange ⋙ ι _))) m :=
    pullₗ toCompl (𝟙 N) m
  -- If the kernel of `complMap m` is `p`-divisible, `z ↦ complMap m (flatEquiv m (1 ⊗ z))` keeps
  -- independence.
  have h_indep (m : ℕ)
      (h_div : ∀ x : (complMap m).ker, ∃ y : (complMap m).ker, (p : Amax) • y = x)
      (s : Set (H N (moduleCoeff (asModules (ι _))) m)) (hs : LinearIndepOn S id s) :
      LinearIndependent Amax fun z : s ↦ complMap m (flatEquiv m (1 ⊗ₜ z.val)) := by
    -- A coefficient `a d` vanishes if all its coordinates `coord.coord i (a d)` do, and these are
    -- the coefficients of a relation over `S`.
    rw [linearIndependent_iff']
    intro w a h_sum d hd
    refine coord.eq_zero_of_coord fun i ↦ linearIndependent_iff'.1 hs w (coord.coord i ∘ a) ?_ d hd
    -- The coordinate `ω = coord.coord i ⊗ 1` maps the kernel to a `p`-divisible subset of a
    -- derived `p`-complete module, and such a subset is zero.
    let ω (x : (complMap m).ker) : H N (moduleCoeff (asModules (ι _))) m :=
      lift (.lsmul S _ ∘ₗ coord.coord i) ((flatEquiv m).symm x)
    have h_approx (x : (complMap m).ker) : ∃ (c : S) (y : (complMap m).ker),
        ω x = (0 : S →ₗ[S] H N (moduleCoeff (asModules (ι _))) m) c + (p : S) • ω y := by
      obtain ⟨y, hy⟩ := h_div x
      exact ⟨0, y, by simp [ω, ← hy, Nat.cast_smul_eq_nsmul]⟩
    have hω (x : (complMap m).ker) : ω x = 0 := by
      obtain ⟨c, hc⟩ :=
        (IsDerivedComplete.cohomology (fun D ↦ D.property.isDerivedComplete)
          ..).exists_apply_eq_of_approx
          hS.isDerivedComplete 0 ω h_approx x
      rw [← hc, LinearMap.zero_apply]
    have h_sum_ker : ∑ d ∈ w, a d • flatEquiv m (1 ⊗ₜ d.val) ∈ (complMap m).ker := by
      simpa using h_sum
    -- Applying `ω` to the relation gives the relation between the coordinates.
    simpa [ω, smul_tmul'] using hω ⟨_, h_sum_ker⟩
  refine hN.isBijective_of_isReductionMod hS h.isCompleteTorsionFree (fun D ↦ D.property) hp toCompl
    (fun m h_div ↦ ?_) (fun D ↦ (crysBaseChange.obj D).property)
    (fun _ _ _ _ ↦ .comp_algebraMap) n
  -- An independent family of `H^m(N, D)` of the size of its rank stays independent in the finite
  -- module `Bmax ⊗ H^m(N, L D)`, so the rank is finite.
  obtain ⟨s, hs_rank, hs⟩ := exists_set_linearIndependent S (H N (moduleCoeff (asModules (ι _))) m)
  -- The instance that `lt_aleph0_of_finite` needs.
  have h_fin_m : Module.Finite Bmax
      (Bmax ⊗[Amax] H N (moduleCoeff (asModules (crysBaseChange ⋙ ι _))) m) := h_fin m
  exact hs_rank.ge.trans_lt
    (linearIndependent_one_tmul (S := Bmax) (h_indep m h_div s hs)).lt_aleph0_of_finite

attribute [-instance] addCommGroupH in
/-- Let S be a p-torsion-free p-complete discrete valuation ring with uniformiser p, and 𝔡(D) the
ideal of x with n! ∣ xⁿ for all n. On p-torsion-free p-complete A_max-algebras D, let `i` be an
isomorphism of R-algebras from D/𝔡(D), reduced along O_C → A_max/𝔡(A_max), to D viewed over S and
reduced along `r`. Let `V` be a subfunctor of the functor `X` on R-algebras with `IsCharting V`.
Suppose that for every degree, the cohomology of V on p-adic tests c (products of cells with a map
from O_C) is a finite B_max-module, with coefficients B_max ⊗ D, where D is the completed
A_max ⊗ W(c^♭). Then in each degree n it is spanned over B_max by the classes pulled back along
`New.Variety.crysComparison` from H^n of D ↦ V(D/𝔡(D)). -/
lemma span_range_crysComparison_pull_eq_top (hi_iso : IsIso i) [IsDomain S]
    [IsDiscreteValuationRing S] (hS : IsCompleteTorsionFree S) (hV : IsCharting V)
    (hp : Irreducible (p : S))
    (h_fin : ∀ n : ℕ,
      Module.Finite Bmax
        (H (freeAb.obj (PadicTest.algFunctor ⋙ restrictAlg R OC ⋙ V.toFunctor))
          (moduleCoeff (asModules (crysThickening ⋙ ι _) ⋙ tensorWith Bmax Bmax)) n))
    (n : ℕ) :
    Submodule.span Bmax
      (Set.range (crysComparison.pull (freeAbMap (toCrysPoints V i)) n)) = ⊤ := by
  -- Work on `p`-torsion-free complete `S`-algebras `D`, with `N` the free abelian group on the
  -- points of `V` in `D / 𝔡`. We identify the period cohomology with `Bmax ⊗ Amax ⊗ H^n(N, D)`, so
  -- that the elements `1 ⊗ 1 ⊗ z` go to crystalline classes. Flat base change applies because
  -- `Amax` is torsion-free over the discrete valuation ring `S`.
  have h_torsionFree : IsTorsionFree S Amax := by
    -- `p` is regular on `Amax`, and every nonzero element of `S` divides a power of `p`.
    refine isTorsionFree_of_dvd_pow h.isSMulRegular_natCast fun ht ↦ ?_
    obtain ⟨k, hk⟩ := associated_pow_irreducible ht hp
    exact ⟨k, hk.dvd⟩
  algebraize [r, (algebraMap Amax Bmax).comp (algebraMap S Amax)]
  let N : CrysTest S ⥤ Ab := freeAb.obj (pdReduction r ⋙ V.toFunctor)
  -- Completed base change `L` along `S → Amax` is left adjoint to restriction of scalars.
  let L : CrysTest S ⥤ CrysTest Amax := crysBaseChange
  let adj : L ⊣ CrysTest.restrictScalars S := crysBaseChangeAdj
  -- Flat base change and the crystalline comparison hold on charts, hence on `V`.
  have hN : HasFlatBaseChange N := hasFlatBaseChange_freeAb_pdReduction_of_isCharting V hV
  obtain ⟨-, h_charts⟩ := hV
  -- The comparison: `H^n(N, Bmax ⊗ L D)` is the period cohomology of `V` on `p`-adic tests.
  -- By `adj` one may pass from `S`-algebras to `Amax`-algebras, where it holds on charts.
  have h_cmp :
      CoeffCompBijective (counitCoeff adj crysThickening (ι _)) (freeAbMap (toCrysPoints V i))
        (tensorWith Bmax Bmax) := by
    have h_toCrysPoints : 𝟙 _ ≫ toCrysPoints V i =
        whiskerRight testToPdReduction _ ≫ crysThickening.whiskerLeft (whiskerRight i _) := by
      rw [Category.id_comp, toCrysPoints, whiskerRight_comp]
      rfl
    refine coeffCompBijective_counitCoeff adj crysThickening (ι _) (tensorWith Bmax Bmax) _
      (((Comparison.restrict ..).isBijective_congr h_toCrysPoints (.of_isIso _) (.of_isIso _)).2 ?_)
    exact h_charts _ ((isClosedClass (.restrict ..) testToPdReduction).comap (restrictAlong _))
      fun b ↦ hasCrysComparison_chart _ b.etale
  -- `θ n` goes from `Bmax ⊗ H'`, where `H'` has the completed coefficients `L D`, to the period
  -- cohomology: flat base change, then the comparison.
  let θ (n : ℕ) :
      Bmax ⊗[Amax] H N (moduleCoeff ((L ⋙ ι _) ⋙ asModules (𝟭 (CommAlg Amax)))) n ≃ₗ[Bmax]
        H (freeAb.obj (PadicTest.algFunctor ⋙ restrictAlg R OC ⋙ V.toFunctor))
          (moduleCoeff (asModules (crysThickening ⋙ ι _) ⋙ tensorWith Bmax Bmax)) n :=
    ofBijective _ (hN Amax Bmax Bmax _ n) ≪≫ₗ ofBijective (pullₗ ..) (h_cmp n)
  -- `flatEquiv` is flat base change, and `complMap` passes from the coefficients `Amax ⊗ D` to
  -- their completion `L D`.
  let flatEquiv : Amax ⊗[S] H N (moduleCoeff (asModules (ι _))) n ≃ₗ[Amax]
      H N (moduleCoeff (asModules (ι _) ⋙ tensorWith Amax Amax)) n :=
    ofBijective _ (hN S Amax Amax (asModules (ι _)) n)
  let complMap : H N (moduleCoeff (asModules (ι _) ⋙ tensorWith Amax Amax)) n →ₗ[Amax]
      H N (moduleCoeff (asModules (L ⋙ ι _))) n :=
    pullₗ (φ := 𝟭 _) (whiskerRight toCrysBaseChange (asModules (𝟭 _))) (𝟙 N) n
  -- Completion of the coefficients is bijective on cohomology, as `Bmax ⊗ H^m(N, L D)` is finite.
  have hu : Bijective complMap :=
    bijective_pullₗ_toCrysBaseChange hS hp hN (fun m ↦ (h_fin m).equiv (θ m).symm) n
  let e :
      Bmax ⊗[Amax] (Amax ⊗[S] H N (moduleCoeff (asModules (ι _))) n) ≃ₗ[Bmax]
        H (freeAb.obj (PadicTest.algFunctor ⋙ restrictAlg R OC ⋙ V.toFunctor))
          (moduleCoeff (asModules (crysThickening ⋙ ι _) ⋙ tensorWith Bmax Bmax)) n :=
    (flatEquiv ≪≫ₗ ofBijective complMap hu).baseChange Amax Bmax _ _ ≪≫ₗ θ n
  -- For `z` in `H^n(N, D)`, `e (1 ⊗ 1 ⊗ z)` is the crystalline class of `z`: both are images of `z`
  -- under maps of coefficients, which agree by the triangle identity of `adj`.
  have h_pull_push (z : H N (moduleCoeff (asModules (ι _))) n) :
      (ofModuleHom (crysThickening ⋙ CrysTest.restrictScalars S)
          (whiskerRight (counitCoeff adj crysThickening (ι _))
            (tensorWith Bmax Bmax))).pull (freeAbMap (toCrysPoints V i)) n
        (push N (tensorWith.mk Amax 1 (asModules (ι _)) ≫
            coeffMap (whiskerRight toCrysBaseChange (asModules (𝟭 (CommAlg Amax)))) ≫
              tensorWith.mk Bmax 1 ((L ⋙ ι _) ⋙ asModules (𝟭 (CommAlg Amax)))) n z) =
        crysComparison.pull (freeAbMap (toCrysPoints V i)) n z := by
    refine (crysComparison.pull_push _ _ _ ?_ ..).trans (Ext.comp_mk₀_id _)
    ext c x
    exact congr(⟨_ ⊗ₜ $(adj.right_triangle_components (crysThickening.obj c)) _⟩)
  -- The elements `1 ⊗ 1 ⊗ z` span the source of `e`, so it is enough that `e` send each of them
  -- to a crystalline class.
  -- That is, the quotient by the span, precomposed with `e`, is zero on all `1 ⊗ 1 ⊗ z`.
  refine (orderIsoMapComap e).symm.injective ((ker_mkQ _).symm.trans (ker_eq_top.2 ?_))
  ext z
  refine (Quotient.mk_eq_zero _).2 (subset_span ⟨z, .symm ?_⟩)
  -- Unfolding `e` on `1 ⊗ 1 ⊗ z` gives the left side of `h_pull_push z`.
  simpa [e, complMap, flatEquiv, θ, ← push_comp, pullₗ, pull_id_eq_push] using h_pull_push z

end CrystallineClasses

end New.Variety

end

end GrhPort0

-- Lib.PadicComparison.HodgeTate.PeriodMap
section GrhPort1

/-!
# The period map for ℓ-adic cohomology on p-adic tests, and Hodge–Tate weights

This file compares the geometric cohomology `New.Variety.ellAdicCohom R Ω n` of an `R`-scheme `Y`
(`Ω` an `R`-algebra on which a group `Γ` acts by ring maps fixing the image of `R`), written
`V^n(Y)`, with the cohomology of the points of `Y` in `p`-adic tests. A vector has weight `h`
(`New.HasHodgeTateWeight`) if Galois acts on it by the `(-h)`-th power of the cyclotomic character.

## Main definitions and results

* `New.Variety.toTwistAlg`: the identity of a `p`-adic test as an `R`-algebra map to its Galois
  twist.
* `New.Variety.exists_period_map`: the period map is natural, Galois equivariant, and bijective for
  proper charted `Y`. It is the pull-back along the comparison of
  `New.Variety.exists_primitive_period_comparison`.
* `New.Variety.exists_hasHodgeTateWeight`: the value of the Hodge–Tate map on a Hodge class comes
  from a vector of weight `h`, naturally in maps to `Y`.

Notions from other files:
* `New.Variety.PadicTest`: A p-adic test c: a non-empty family of cells, whose product is the ring
  `c.ProdRing`, with a ring map from O_C, the integers of ℂ_p, to that product.
* `New.Variety.PadicTest.twist`: For g in G_p, the endofunctor of p-adic tests that keeps the ring
  and precomposes its structure map O_C → c.ProdRing with the action of g.

## Relation to the literature

Known result: The primitive comparison theorem and the period isomorphism. Here coefficients are
constant, schemes are proper and charted (`New.Variety.IsCharted`), cohomology is taken on test
rings, and the maximal ideal is put into the coefficients. The result is deduced from the duality
comparison on products of projective lines, without almost finiteness. Source: P. Scholze, p-adic
Hodge theory for rigid-analytic varieties, Forum Math. Pi 1 (2013), Thm 1.3 and 5.1; for the method,
B. Zavyalov, Poincaré duality in abstract 6-functor formalisms, arXiv 2301.03821, Thm 3.3.3 and
Appl. 1.3.4; Li–Reinecke–Zavyalov, arXiv 2410.08200, §6.4.

Known result: The Hodge–Tate map from Hodge cohomology to p-adic étale cohomology. The target here
is cohomology on test rings, which is not identified with étale cohomology. Only the natural
multiplicative map into the part of weight h is built, from the torsor of lifts modulo the square of
the kernel of Fontaine's map, and bijectivity is not proved. Source: Scholze, p-adic Hodge theory
for rigid-analytic varieties, Forum Math. Pi 1 (2013), Cor. 1.8; the construction follows Bhatt, The
Hodge–Tate decomposition via perfectoid spaces, Arizona Winter School 2017, §3.4.
-/

/-!
## The period map on p-adic tests

The period map compares the geometric `p`-adic cohomology `New.Variety.ellAdicCohom R Ω n` of an
`R`-scheme `Y`, extended to a period ring `K`, with the cohomology of the points of `Y` in `p`-adic
tests (`New.Variety.PadicTest`, `New.Variety.testPoints`) with coefficients `Ψ`. Here `θ` identifies
`Ψ c` with `K ⊗_S (S ⊗_{A_inf} W(c^♭))^`, the hat denoting `p`-adic completion, for an
`A_inf`-algebra `S`.
-/

namespace New.Variety

open CategoryTheory TensorProduct Function AlgebraicGeometry Functor AlgebraTensorModule Period
  Comparison PadicTest ModuleCat.Algebra Module

variable {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R OC] [Algebra R Ω]
  {e : Ω →+* PadicAlgCl p} (he : ∀ r : R, e (algebraMap R Ω r) = (algebraMap R OC r : ℂ_[p]))
  {S : Type} [CommRing S] [Algebra Ainf S]
  (K : Type) [CommRing K] [Algebra S K] [Algebra ℚ_[p] K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] ℚ_[p] K] {Ψ : PadicTest ⥤ ModuleCat K}
  (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) (n : ℕ)
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  {j : Γ → Gp p} (hj : ∀ (g : Γ) (x : Ω), j g (e x) = e (g • x))

/-- The identity of a test is a map of `R`-algebras to its twist by `j g`. Here
`algFunctor ⋙ restrictAlg R OC` sends a test `c` to the ring `c.ProdRing`, made an `R`-algebra
through `R → O_C`. -/
noncomputable def toTwistAlg (g : Γ) :
    algFunctor ⋙ restrictAlg R OC ⟶ PadicTest.twist (j g) ⋙ algFunctor ⋙ restrictAlg R OC where
  -- `g` fixes the image of `R` in `Ω`, so `j g` fixes its image in `OC`.
  app c := CommAlg.homOfRingHom (RingHom.id ((algFunctor ⋙ restrictAlg R OC).obj c)) fun z ↦
    congrArg c.structureMap (Subtype.ext (by simp [← he, hj]))

/-- A point of `Y` in a test is a point of `Y` in the twist of the test by `j g`. -/
noncomputable def toTwistPoints (g : Γ) (Y : Over (Spec R)) :
    testPoints.obj Y ⟶ PadicTest.twist (j g) ⋙ testPoints.obj Y :=
  whiskerRight (toTwistAlg he hj g) (algPointsOf R R Y)

/-- `ℚ_p` is a localization of `ℤ_p`, so the two scalar actions on `K ⊗ M` agree. -/
instance (M : ModuleCat ℚ_[p]) : CompatibleSMul ℤ_[p] ℚ_[p] K M :=
  IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors _) ..

section

variable {K n}

/-- The element `θ (a ⊗ 1 ⊗ w)` of `Ψ c`, for `a` in `K` and a Witt vector `w` over the tilt of
the test `c`. -/
noncomputable abbrev periodTmul (c : PadicTest) (a : K) (w : WittVector p c.TiltRing) : Ψ.obj c :=
  θ.hom.app c (a ⊗ₜ AdicCompletion.of _ _ (1 ⊗ₜ w))

/-- The map of coefficients `β`, from the twist of `Ψ` by `g` to `Ψ`, acts as `σ` on the elements
`θ (a ⊗ 1 ⊗ w)`, where `w` is a Witt vector whose coordinates are fixed by Frobenius.
`moduleCoeff Ψ` is `Ψ` with values lifted by `ULift`, and `⟨_⟩` wraps an element of `Ψ c`. -/
def ActsAsOnFrobeniusFixed (g : Gp p) (β : PadicTest.twist g ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ)
    (σ : K → K) : Prop :=
  ∀ (c : PadicTest) (a : K) (w : WittVector p c.TiltRing), (∀ i : ℕ, w.coeff i ^ p = w.coeff i) →
    β.app c ⟨periodTmul θ ((PadicTest.twist g).obj c) a w⟩ = ⟨periodTmul θ c (σ a) w⟩

/-- A `p`-adic period map: `K`-linear maps `J Y` from `K ⊗ V^n(Y)` to `H^n` of the points of `Y`
in tests, with coefficients `Ψ`, that are natural, Galois equivariant and bijective on proper
charted `Y`. Here `V^n(Y)` is the geometric `p`-adic cohomology `ellAdicCohom R Ω n` of `Y`. -/
structure IsPadicPeriodMap
    (J : ∀ Y : Over (Spec R), K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →ₗ[K]
      H (freeAb.obj (testPoints.obj Y)) (moduleCoeff Ψ) n) : Prop where
  /-- `J` commutes with the pull-back along `f : W ⟶ Y`. -/
  natural (W Y : Over (Spec R)) (f : W ⟶ Y) (x : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩) :
    J W ((((ellAdicCohom R Ω n).map f.op).hom.restrictScalars ℤ_[p]).baseChange K x) =
      H.map (moduleCoeff Ψ) (freeAb.map (testPoints.map f)) n (J Y x)
  /-- `J` carries `σ ⊗ g` to the pull-back along `β` and the twist by `j g`, if `β` acts as `σ`. -/
  equivariant (Y : Over (Spec R)) (g : Γ) (σ : K →ₗ[ℤ_[p]] K)
    (β : PadicTest.twist (j g) ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ)
    (hβ : ActsAsOnFrobeniusFixed θ (j g) β σ) (x : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩) :
    J Y (TensorProduct.map σ
        ((ellAdicCohom.galoisAction R Ω Γ Y n g).restrictScalars ℤ_[p]) x) =
      (Comparison.of (PadicTest.twist (j g)) β).pull (freeAbMap (toTwistPoints he hj g Y)) n
        (J Y x)
  /-- `J Y` is bijective if `Y` is proper and charted over `Ω`. -/
  bijective (Y : Over (Spec R)) [IsCharted Y Ω] [IsProper Y.hom] : Bijective (J Y)

end

omit [Algebra ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] in
/-- Let `γ` send `a ⊗ x` to `θ (a ⊗ 1 ⊗ w)`, where `w` is the Witt vector over the tilt obtained
from `x`, and let `β` act as `σ` on the elements `θ (a ⊗ 1 ⊗ w)` with `w` fixed by Frobenius
(`ActsAsOnFrobeniusFixed`). Then the comparison `x ↦ γ (σ a ⊗ x)` is the comparison
`x ↦ γ (a ⊗ x)` followed by `β`, since Witt vectors of locally constant `𝔽_p`-valued functions are
fixed by Frobenius. -/
private lemma coeffHom_eq_coeffHom_trans_of_actsAsOnFrobeniusFixed
    (γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ)
    (hγ : ∀ (c : PadicTest) (a : K) (x : (wittLocConst p).obj (genericTest.obj c)),
      γ.app c (a ⊗ₜ x) =
        θ.hom.app c (a ⊗ₜ wittToPeriodAlg S (tilt.obj c)
          (WittVector.map (locConstToTilt.app c).hom.toRingHom x)))
    {g : Gp p} {σ : K →ₗ[ℤ_[p]] K} {β : PadicTest.twist g ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ}
    (hβ : ActsAsOnFrobeniusFixed θ g β σ) (a : K) :
    -- `cmp b` is the comparison `x ↦ γ (b ⊗ x)`
    let cmp (b : K) : Comparison ellAdicCoeff (moduleCoeff Ψ) :=
      ⟨genericTest, whiskerLeft genericTest (tensorWith.mk K b _) ≫ coeffMap γ⟩
    (cmp (σ a)).coeffHom = ((cmp a).trans (Comparison.of (PadicTest.twist g) β)).coeffHom := by
  intro cmp
  ext c ⟨w⟩
  let w' : WittVector p c.TiltRing := WittVector.map (locConstToTilt.app c).hom.toRingHom w
  have h_frob (i : ℕ) : w'.coeff i ^ p = w'.coeff i :=
    (map_pow ..).symm.trans (congrArg _ (LocallyConstant.ext fun _ ↦ ZMod.pow_card _))
  have h_acts : β.app c ⟨periodTmul θ ((PadicTest.twist g).obj c) a w'⟩ =
      ⟨periodTmul θ c (σ a) w'⟩ := hβ c a w' h_frob
  -- both sides are `θ (σ a ⊗ 1 ⊗ w')`: the left one by `hγ`, the right one by `hγ` and `hβ`
  have h_lhs : (cmp (σ a)).coeffHom.app c ⟨w⟩ = ⟨periodTmul θ c (σ a) w'⟩ :=
    congrArg ULift.up (hγ c (σ a) w)
  have h_rhs : ((cmp a).trans (Comparison.of (PadicTest.twist g) β)).coeffHom.app c ⟨w⟩ =
      β.app c ⟨periodTmul θ ((PadicTest.twist g).obj c) a w'⟩ :=
    congrArg (β.app c) (congrArg ULift.up (hγ (PadicTest.twist g c) a w))
  exact h_lhs.trans (h_rhs.trans h_acts).symm

/-- Let `(S, K)` be a period ring pair (`New.Variety.IsPeriodRingPair`: `S` is a `p`-torsion-free,
`p`-adically complete `A_inf`-algebra in which `p` divides `ξ`, and `τ` is a unit in `K`), with `K`
flat over `S`. Let `Ψ` be a functor from `p`-adic tests `B` to `K`-modules, identified by `θ` with
`K ⊗_S (p-adic completion of S ⊗_{A_inf} W(B^♭))`. Let `e : Ω →+* ℚ̄_p` agree with `R → O_C` on `R`,
and let `j : Γ → G_p` satisfy `j g (e x) = e (g • x)`. Then there are `K`-linear maps `J Y` from
`K ⊗ V^n(Y)` to `H^n` of `ℤ[Y(B)]` (the `R`-points of `Y` in tests), with coefficients `Ψ`, that
form a `p`-adic period map (`IsPadicPeriodMap`): natural in `Y`, Galois equivariant, and bijective
for proper charted `Y`. -/
lemma exists_period_map [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] Ainf S] [IsScalarTower ℤ_[p] S K]
    [Flat S K] (hS : IsPeriodRingPair p S K) :
    ∃ J : ∀ Y : Over (Spec R), K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →ₗ[K]
      H (freeAb.obj (testPoints.obj Y)) (moduleCoeff Ψ) n, IsPadicPeriodMap he θ hj J := by
  -- `J` is the composite of `K ⊗ V^n(Y) = K ⊗ H^n(Y_Ω, ℤ_p)`, the map `baseChangeMap` that moves
  -- `K` into the coefficients, and the pull-back along the primitive comparison `γ`.
  let E (Y : Over (Spec R)) :=
    equivOfCompatibleSMul ℚ_[p] ℤ_[p] K K (ellAdicCohom R Ω n ⟨Y⟩) ≪≫ₗ cancelBaseChange ..
  -- `γ : K ⊗ W(LC(Spec c[1/p], 𝔽_p)) → Ψ c` sends `a ⊗ w` to `θ (a ⊗ 1 ⊗ w)` (`hγ`); it is
  -- bijective on cohomology as soon as `primitiveMap` is modulo `p`, given flat base change
  -- and finiteness (`hγ_bij`).
  obtain ⟨γ, hγ, hγ_bij⟩ := exists_primitive_period_comparison K θ hS
  have := Flat.trans ℤ_[p] ℚ_[p] K
  algebraize [(algebraMap _ ℂ_[p]).comp e]
  let α (Y : Over (Spec R)) :
      freeAb (testPoints Y) ⟶ genericTest ⋙ freeAb (testIncl ⋙ geomPoints R Ω Y) :=
    freeAbMap (toGenericPoints Ω he Y ≫ whiskerLeft _ (whiskerLeft _ (algToBaseChange Ω Y)))
  let J (Y : Over (Spec R)) : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →ₗ[K]
      H (freeAb.obj (testPoints.obj Y)) (moduleCoeff Ψ) n :=
    pullₗ γ (α Y) n ∘ₗ
      baseChangeMap K K (freeAb.obj (testIncl ⋙ (geomPoints R Ω).obj Y))
        (asModules (wittLocConst p)) n ∘ₗ (E Y).toLinearMap
  -- On `a ⊗ x` the map `J` is the pull-back of `x` along the comparison `w ↦ γ (a ⊗ w)`.
  let cmp (a : K) : Comparison ellAdicCoeff (moduleCoeff Ψ) :=
    ⟨genericTest, whiskerLeft _ (tensorWith.mk K a _) ≫ coeffMap γ⟩
  have J_tmul (Y : Over (Spec R)) (a : K)
      (x : H (freeAb (testIncl ⋙ geomPoints R Ω Y)) ellAdicCoeff n) :
      J Y ((E Y).symm (a ⊗ₜ x)) = (cmp a).pull (α Y) n x := by
    -- `baseChangeMap` sends `a ⊗ x` to the push-forward of `x` along `w ↦ a ⊗ w`; pulling back
    -- along `γ` after that push-forward is pulling back along the composite `cmp a`.
    simp only [J, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact (pull_push ⟨_, _⟩ (h := rfl) ..).trans (Abelian.Ext.comp_mk₀_id _)
  refine ⟨J, fun W Y f x ↦ ?_, fun Y g σ β hβ x ↦ ?_, fun Y _ _ ↦ ?_⟩
  · -- Naturality in `Y`, checked on pure tensors.
    obtain ⟨x, rfl⟩ := (E Y).symm.surjective x
    induction x with
    | add x y hx hy => simp [hx, hy]
    | tmul a x =>
      rw [J_tmul]
      refine (J_tmul W a (x.map _ _ n)).trans (map_pull_eq_pull_map ?_ n x).symm
      exact freeAb.hom_ext fun _ _ ↦ rfl
  · -- Equivariance, checked on pure tensors.
    obtain ⟨x, rfl⟩ := (E Y).symm.surjective x
    induction x with
    | add x y hx hy => simp [hx, hy]
    | tmul a x =>
      -- The comparisons agree by `hβ`: Witt vectors of locally constant `𝔽_p`-valued functions
      -- are fixed by Frobenius.
      have h_coeff : (cmp (σ a)).coeffHom =
          ((cmp a).trans (Comparison.of (PadicTest.twist (j g)) β)).coeffHom :=
        coeffHom_eq_coeffHom_trans_of_actsAsOnFrobeniusFixed K θ γ hγ hβ a
      refine (J_tmul Y (σ a) (x.map _ _ n)).trans ?_
      rw [J_tmul, pull_trans, ← map_pull_eq_pull_map (Category.id_comp _), H.map_id]
      -- Two steps: the two pull-backs are along the same map of points, as `e` is equivariant;
      -- and along the same comparison, by `h_coeff`.
      refine (congrArg (fun f ↦ (cmp (σ a)).pull f n x)
        (?h_maps : _ = freeAbMap (toTwistPoints he hj g Y) ≫
          (Comparison.of (PadicTest.twist (j g)) β).functor.whiskerLeft (α Y))).trans ?h_cmp
      case h_cmp =>
        exact congrArg (fun φ ↦ Comparison.pull ⟨_, φ⟩ _ n x) h_coeff
      case h_maps =>
        refine freeAb.hom_ext fun c y ↦
          congrArg FreeAbelianGroup.of (baseChangeOf.ext ?_ fun z ↦ ?_)
        · exact congrArg ULift.up (Spec.map_comp_assoc (𝟙 _) ..)
        · -- `genericStructureMap_twist` matches the structure map of the twisted test only up to
          -- instances
          erw [eq_comm, genericStructureMap_twist, smul_coe_Cp, hj]
          rfl
  · -- For `Y` proper and charted each of the three factors is bijective: `E Y` as a linear
    -- equivalence, `baseChangeMap` by flat base change, the pull-back by
    -- `finite_and_primitive_comparison`. The acyclicity hypothesis of the latter is almost descent,
    -- which applies since `p ∣ ξ` in `S`.
    obtain ⟨h_geo, -, h_prim⟩ :=
      finite_and_primitive_comparison Ω (isAcyclicOnPerfect_almostCoeff hS.pFlat_smul_eq_zero) Y
    have h_pts : HasFlatBaseChange (freeAb (testPoints Y)) :=
      (isAffinelyCovered_algPointsOf (ι := algFunctor) (fun c ↦ c.isTest.isComparableRing)
        Y).hasFlatBaseChange
    exact (hγ_bij h_geo h_pts finite_padic_cohomology (h_prim he) n).comp
      ((h_geo ..).comp (E Y).bijective)

end New.Variety

/-! ## Hodge–Tate weights of values of the Hodge–Tate map -/

section HodgeTateVectors

open CategoryTheory AlgebraicGeometry New Period IsScalarTower Variety PadicTest freeAb H
  PairRestrictBijective ModuleCat.Algebra
open scoped TensorProduct

/-- Let `Y`, `W` be proper over `R`, with `Y` smooth of relative dimension `d` and charted over `Ω`.
Let `E` be a field between `R` and `Ω` that is mapped to `k ⊆ ℚ̄_p`, and `A` a subring of `Ω`
containing the image of `R`. Let `e : Ω → ℚ̄_p` be a `p`-adic place embedding for `A` over `E`
(`New.GaloisRep.PadicPlaceEmbedding`) agreeing with `E → k → ℚ̄_p` on `E`, and `ε` a section of
`k → ℚ̄_p`. Take any `h` and a Hodge class `x` of degree `q` of `Y` over `E` (in Ext^q from
`(S, M) ↦ ℤ[Y(S ⊕ M)]` to `(S, M) ↦ ⋀_S M`). Then there are a vector `v` of `ℂ_p ⊗ V^(q+h)(Y)` and
an `ε`-semilinear map `Θ` from `ℂ_p ⊗ V^(q+h)(W)` to cohomology on pairs with coefficients `S[1/p]`
(`PairH`) such that: (a) `v` has Hodge–Tate weight `h` for the decomposition group of `A` in
`Gal(Ω/E)`; (b) `hodgeTateMap h (u^* x) = Θ (u^* v)` for all `u : W ⟶ Y`, where `hodgeTateMap h`
pulls back along `B_{S,M} → T ⊕ M` and applies the `h`-th power of the contraction class. -/
lemma New.Variety.exists_hasHodgeTateWeight {p h : ℕ} {R : CommRingCat} {E k : Type} [Field k]
    [Field E] [EmbeddedInQpBar p k] [Algebra R Ω] [Algebra R E] [Algebra E k] [Algebra E Ω]
    [IsScalarTower R E Ω] {Y : Over (Spec R)} [IsCharted Y Ω] [IsProper Y.hom] {A : ClosurePlace}
    [I : GaloisRep.PadicPlaceEmbedding E A p] (hR : ∀ r : R, algebraMap R Ω r ∈ A)
    (he_compat : ∀ x : E, algebraMap k (PadicAlgCl p) (algebraMap E k x) = I.e (algebraMap E Ω x))
    (d : ℕ) [SmoothOfRelativeDimension d Y.hom] (ε : PadicAlgCl p →+* k)
    (hε_section : ∀ z : PadicAlgCl p, algebraMap k (PadicAlgCl p) (ε z) = z)
    {W : Over (Spec R)} [IsProper W.hom] {q : ℕ}
    (x : HodgeH (freeAb.obj ((algPoints E R).obj Y)) q) :
    ∃ v : ℂ_[p] ⊗[ℤ_[p]] (ellAdicCohom R Ω (q + h)).obj ⟨Y⟩,
      ∃ Θ : ℂ_[p] ⊗[ℤ_[p]] (ellAdicCohom R Ω (q + h)).obj ⟨W⟩ →ₛₗ[ε]
        PairH (restrictAlg E k ⋙ freeAb.obj (algPointsOf E R W)),
      -- (a) `v` has Hodge–Tate weight `h` under the decomposition group of `A`
      HasHodgeTateWeight (ellAdicCohom.galoisAction R Ω (decompGroup Gal(Ω/E) A) Y (q + h)) h v ∧
      -- (b) `Θ` sends the pull-back of `v` along any `u` to `hodgeTateMap h` of the pull-back of
      -- `x`
      ∀ u : W ⟶ Y, hodgeTateMap h (x.map (freeAb.map ((algPoints E R).map u))).baseChange =
        Θ ((((ellAdicCohom R Ω (q + h)).map u.op).hom.restrictScalars ℤ_[p]).baseChange ℂ_[p]
          v) := by
  -- `hodgeTateMap h x` comes from a class `ξ` on `p`-adic tests. The period map `J` and the passage
  -- `B` to integral points have the same target, and `J Y` is bijective; `v` is defined by
  -- `J Y v = B Y ξ`.
  obtain ⟨e, ⟨rfl, hj⟩, _⟩ := I
  -- `θ` identifies the period algebra of a test `c` with `c[1/p]`, through Fontaine's map.
  obtain ⟨θ, hθ⟩ := exists_periodAlg_iso_genericAlg
  -- As `R` maps into the place `A`, the embedding `e` carries it into `OC`.
  algebraize [theta.comp (algebraMap ℤ_[p] _), (algebraMap E k).comp (algebraMap R E),
    (.codRestrict (.comp (algebraMap ..) (e.comp _)) _ (by simpa) : R →+* OC)]
  have : IsScalarTower ℤ_[p] OC ℂ_[p] :=
    of_algebraMap_eq fun z ↦ ((OC.toPadicIntAlgHom _).commutes z).symm
  -- `J Z'` maps `ℂ_p ⊗ V^(q+h)(Z')` to `H^(q+h)` of the points of `Z'` in tests `c`, with
  -- coefficients `c[1/p]`; it is natural in `Z'`, Galois equivariant, and bijective for `Z'`
  -- proper and charted.
  obtain ⟨J, J_nat, J_twist, J_bij⟩ :=
    exists_period_map (R := R) (fun _ ↦ rfl) _ θ (q + h) hj isPeriodRingPair_OC
  have h_compat (r : R) : algebraMap k ℂ_[p] (algebraMap R k r) = algebraMap R OC r := by
    have h_e : algebraMap k (PadicAlgCl p) (algebraMap E k (algebraMap R E r)) =
        e (algebraMap R Ω r) := by
      rw [he_compat, ← algebraMap_apply R E Ω r]
      -- `I.e` is `e`: the instance `I` was taken apart above
      rfl
    exact congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) h_e
  -- By the valuative criterion, points over `c[1/p]` of a proper scheme extend uniquely to `c`.
  let B {n : ℕ} (Z' : Over (Spec R)) [IsProper Z'.hom] :
      H (genericOver ⋙ restrictAlg E k ⋙ freeAb (algPointsOf E R Z')) genericCoeff n ≃ₗ[k] _ :=
    .ofBijective (mapₗ ..)
      (IsCohomEquiv.of_bijective (p := toGenericPoints k h_compat Z')
        (fun c ↦ c.bijective_generic_points) n)
  -- `J` is `ℂ_[p]`-linear, hence semilinear along the section `ε` of `k → PadicAlgCl p`.
  have J_semi (Z' : Over (Spec R)) (z : PadicAlgCl p)
      (y : ℂ_[p] ⊗[ℤ_[p]] (ellAdicCohom R Ω (q + h)).obj ⟨Z'⟩) : J Z' (z • y) = ε z • J Z' y := by
    -- `ε z` acts on the target through its image in `ℂ_[p]`, which is the image of `z`
    have h_scalar : algebraMap k ℂ_[p] (ε z) = algebraMap (PadicAlgCl p) ℂ_[p] z :=
      congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (hε_section z)
    change J Z' (z • y) = algebraMap k ℂ_[p] (ε z) • J Z' y
    rw [h_scalar, ← (J Z').map_smul, _root_.algebraMap_smul]
  -- `Y` is smooth, so covered by étale charts.
  have h_den : PairRestrictBijective (restrictAlg E k ⋙ freeAb (algPointsOf E R Y)) :=
    (hasAtlas_algPointsOf d).isChartCovered.pairRestrictBijective
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H (genericOver ⋙ restrictAlg E k ⋙ freeAb (algPointsOf E R Y))
      genericCoeff (q + h), hodgeTateMap h x.baseChange = restrictToPairs (n := q + h) ξ :=
    h_den.exists_hodgeTateMap_eq h _
  obtain ⟨v, hv⟩ := (J_bij Y).surjective (B Y ξ)
  -- `Θ` is `J W` followed by the inverse of `B W` and by `restrictToPairs`.
  refine ⟨v, restrictToPairs ∘ₛₗ (B W).symm.comp ⟨_, J_semi W⟩, fun g ↦ (J_bij Y).injective ?_,
    fun u ↦ ?_⟩
  · -- `J` turns the action of `g` into the pull-back along the twist of tests by `toGp g`. That
    -- pull-back commutes with `B` and multiplies `ξ` by the `h`-th power of the cyclotomic
    -- character of `(toGp g)⁻¹` (`hodgeTateMap_galois_twist`, `restrictToPairs` being injective).
    have h_fix (z : E) : toGp g (algebraMap k _ (algebraMap E k z)) =
        algebraMap k _ (algebraMap E k z) := by simp [he_compat, hj]
    calc
      _ = (Comparison.of _ (twistGenericCoeff (toGp g))).pull
          (freeAbMap (toTwistPoints (fun _ ↦ rfl) hj g Y)) (q + h) (J Y v) := by
        refine J_twist Y g _ (twistGenericCoeff _) (fun c a w _ ↦ ?_) v
        unfold periodTmul
        -- `hθ` and `genericStructureMap_twist` match the twisted test only up to instances
        erw [hθ, hθ, genericStructureMap_twist]
        rfl
      _ = B Y (ε (algebraMap _ _ (cyclotomicGp (toGp g)⁻¹).val) ^ h • ξ) := by
        -- `g` multiplies `ξ` by this scalar
        have h_weight := h_den.injective_restrictToPairs
          (hodgeTateMap_galois_twist h_fix hξ (hε_section _))
        rw [hv]
        refine (Comparison.map_pull_eq_pull_map (hom_ext fun c _ ↦ ?_) ..).symm.trans
          (congrArg (B Y) h_weight)
        -- The twist of points is compatible with passing to `c[1/p]`: functoriality of `Spec`.
        refine congrArg FreeAbelianGroup.of (congrArg ULift.up (Over.OverMorphism.ext ?_))
        exact
          (Spec.map_comp_assoc (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) (𝟙 _)
            _).symm.trans
          (Spec.map_comp_assoc (𝟙 _) (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) _)
      _ = J Y ((cyclotomicGp (toGp g) ^ (-h : ℤ)).val • v) := by
        simp [algebra_compatible_smul (PadicAlgCl p), J_semi, hv]
  · -- Naturality of `hodgeTateMap`, `restrictToPairs`, `J` and `B` in `u`.
    simp [hodgeTateMap_map, hξ, J_nat, hv, ← restrictToPairs_map]
    -- It remains that `B` commutes with the pull-back along `u`: `B` is `mapₗ` along the maps
    -- `toGenericPoints`, which are natural in the scheme.
    rw [(B W).symm_apply_eq.mpr]
    refine (map_comp _ (freeAb.map (toGenericPoints k h_compat Y)) ξ).symm.trans
      (.trans ?_ (map_comp (freeAb.map (toGenericPoints k h_compat W)) _ ξ))
    -- the two composite maps of points agree
    exact congrArg (H.map genericCoeff · (q + h) ξ) hom_ext

end HodgeTateVectors

end GrhPort1

-- Lib.PadicComparison.CrystallineFrobenius
section GrhPort2

/-!
# Crystallinity of p-adic cohomology of charted proper schemes and Frobenius congruences

The `p`-adic cohomology `New.Variety.ellAdicCohom` of a proper scheme `Y` is crystalline when `Y` is
charted (`New.Variety.IsCharted`) over a noetherian ring `R` that maps into the valuation ring of a
`p`-adic place of `Ω`, and over `Ω`. A congruence relation Σ n_i [Frob^{a_i} u_i(x)] = 0 between
maps of proper schemes (`New.Variety.CongruenceRelation`) gives the same relation between the
operators on `New.Period.Bmax ⊗ Vⁿ(Y)`.

## Overview of this theory

Let `R` be a commutative ring and `Ω` a fixed algebraic closure of `ℚ` that is an `R`-algebra. Call
a scheme charted over a ring if it is built from charts étale over tori (`New.Variety.IsCharted`).
Let `Vⁿ(Y)` be `New.Variety.ellAdicCohom` for `ℓ = p`, that is, `ℚ_p ⊗ Hⁿ(Y_Ω, ℤ_p)`. A place above
`p` is given by a valuation ring `A` of `Ω` containing the image of `R`.

* `New.Variety.finite_and_primitive_comparison`: let `Y` be proper over `R` and charted over an
  algebraically closed field `Ω` mapping to `ℂ_p`. Let `M` be a module over the tilt `O♭` of
  `O_{ℂ_p}`, with `B ↦ B ⊗ M` acyclic along tilting at perfect `O♭`-algebras. Then the cohomology of
  `Y_Ω` commutes with flat extension of coefficients, and each `Hⁿ(Y_Ω, 𝔽_p)` is finite. If also `R`
  maps compatibly to `O_{ℂ_p}`, the cohomology of `Y_Ω` with coefficients (locally constant `O♭`)
  `⊗ M` maps bijectively to that of `S ↦ Y(S)`. Here `S` runs over the `p`-adic test rings
  (`New.Variety.PadicTest`), with coefficients `S♭ ⊗ M`.
* `New.Variety.exists_period_map`: let `R` map to `O_{ℂ_p}` compatibly with an embedding `Ω → ℚ̄_p`.
  Let `S` be a `p`-torsion-free, `p`-adically complete `A_inf`-algebra and `K` a flat `S`-algebra
  over `ℚ_p`, as in `IsPeriodRingPair`. There are `K`-linear maps from `K ⊗ Vⁿ(Y)` to `Hⁿ` of
  `T ↦ Y(T)` on test rings `T`, with coefficients built from `K` and `W(T♭)`. These maps are natural
  and Galois-compatible. They are bijective when `Y` is proper and charted over `Ω`.
* `New.Variety.ellAdicCohom.isCrystalline_and_linearFrob_rel`: let `R` be noetherian, `K` a field,
  and `Y` proper and charted over `R` and over `Ω`. Then the decomposition group of `A` over `K`
  acts crystallinely on `Vⁿ(Y)`. Let `W` be proper and charted over `Ω`, with maps `uᵢ : W ⟶ Y`.
  Suppose that `∑ mᵢ [Frob^{aᵢ}(uᵢ x)] = 0` at the field-valued points `x` of the special fibre of
  `W`. Suppose also that each `γᵢ` in the decomposition group acts on the residue field as
  `x ↦ x ^ (1/p^aᵢ)`. Then `∑ mᵢ uᵢ^* ∘ linearFrob(γᵢ, aᵢ) = 0` on `Bmax ⊗ Vⁿ(Y)`.
* `New.Variety.exists_hasHodgeTateWeight`: let `Y` be proper, smooth of relative dimension `d` and
  charted over `Ω`. Let `E` be a field between `R` and `Ω`, and let `E → k → ℚ̄_p` be compatible,
  with a section `ε` of `k → ℚ̄_p`. Fix `h`, a proper `W`, and a class `x` in degree-`q` Hodge
  cohomology of `Y` over `E`. Then there are `v` in `ℂ_p ⊗ V^(q+h)(Y)` and an `ε`-semilinear map `Θ`
  with two properties. First, `v` has Hodge–Tate weight `h` for the decomposition group over `E`.
  Second, `hodgeTateMap h (u^* x) = Θ(u^* v)` for every `u : W ⟶ Y`.

These replace the primitive, crystalline and Hodge–Tate comparison theorems (Faltings, Scholze,
Bhatt–Morrow–Scholze) as used in `Lib.Shimura.Eigenspace`. There is no integral form, no Hodge–Tate
decomposition, and no identification with étale or crystalline cohomology.

`Descent` defines the test rings and proves acyclicity for almost coefficients. `Duality` on powers
of `ℙ¹`, with `Lib.Cohomology.SmoothBaseChange`, extends the comparison from a point to `Y`.
`Primitive` deduces the first result and lifts it to periods by `Completion`; the map is in
`HodgeTate.PeriodMap`. `Crystalline` uses `ToricTower` (roots of one unit at a time) for the
crystalline statement, and `CrystallineFrobenius` treats Frobenius. `HodgeTate` builds the
Hodge–Tate map.

## Main definitions and results

* `New.Variety.exists_cancels_frobPow_locally`: if p divides a power of z and a fixed power of z
  divides the image of 𝔴, then near each maximal ideal of a test the relation holds modulo z.

Notions from other files:
* `New.Variety.Cancels`: the integers m_i add up to zero on every fibre of a family v_i, that is, Σ
  m_i [v_i] = 0 in the free abelian group on the v_i.
* `New.Variety.CongruenceRelation`: Σ m_i [F_i u_i(x)] = 0 (`New.Variety.Cancels`) for every point x
  of W in a field of characteristic p that kills 𝔴, where F_i is the a_i-th iterate of Frobenius.
* `New.Period.Bmax`: The period ring B = B^+[1/μ] (Colmez's B_max, not Fontaine's B_cris), over
  which crystalline representations are defined.
* `New.Period.linearFrob`: β_{s,m}: a chosen B-linear endomorphism of B⊗T agreeing with φ^m
  j(s) ⊗ ρ(s) on D_pcris(T), if one exists (arbitrary otherwise).

## Relation to the literature

Known result: Congruence relation for the crystalline Frobenius. In the literature, characteristic
polynomials are compared through cycle classes. Here a relation among Frobenius twists of maps,
given on points of the special fibre, is carried directly to a relation among operators on
crystalline invariants. Source: Scholl, Motives for modular forms, 1990, Invent. Math. 100, §4.2.3,
through Katz–Messing, Some consequences of the Riemann hypothesis for varieties over finite fields,
1974, Invent. Math. 23, Thm 2(2); for the ramified base, Berthelot–Ogus, F-isocrystals and de Rham
cohomology I, 1983, Invent. Math. 72.
-/

/-!
## A Frobenius relation on p-adic tests modulo an element of O_C

A congruence relation Σ n_i [Frob^{a_i} u_i(x)] = 0 between maps u_i : W → Y of proper R-schemes,
known at points x in fields that kill an ideal 𝔴 (`New.Variety.CongruenceRelation`), is carried over
to points with values in p-adic tests (`New.Variety.PadicTest`), modulo an element z of O_C.
-/

section DenseRelation

open CategoryTheory AlgebraicGeometry Ideal CommRingCat Finset Quotient Spec ULift Fact Pi

/-- Let `φ` map `T` to a valuation ring, and let `x` be neither zero nor a unit. If the product of
`n` ideals `𝔮 l` lies in `α` and `x ^ (n + 1)` divides `φ α`, then `x` divides `φ (𝔮 l)` for
some `l`. -/
lemma New.Variety.exists_factor_forall_dvd {T V J : Type*} [CommRing T] [CommRing V] [IsDomain V]
    [ValuationRing V] [Fintype J] (φ : T →+* V) {α : Ideal T} {𝔮 : J → Ideal T}
    (h𝔮 : ∏ l : J, 𝔮 l ≤ α) {x : V} (hx_ne : x ≠ 0) (hx_nonunit : ¬IsUnit x)
    (hα : ∀ r ∈ α, x ^ (Fintype.card J + 1) ∣ φ r) :
    ∃ l : J, ∀ r ∈ 𝔮 l, x ∣ φ r := by
  -- Otherwise pick `r l ∈ 𝔮 l` with `φ (r l)` not divisible by `x`, hence dividing `x`. Then
  -- `x ^ (card J + 1)` divides `φ (∏ l, r l)`, which divides `x ^ card J`.
  by_contra! h_none : ∀ l : J, ∃ r ∈ 𝔮 l, ¬x ∣ φ r
  choose r hr_mem hr_ndvd using h_none
  have h_prod_dvd : φ (∏ l, r l) ∣ x ^ Fintype.card J := by
    rw [map_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact prod_dvd_prod_of_dvd _ _ fun l _ ↦
      (ValuationRing.dvd_total ..).resolve_left (hr_ndvd l)
  have pow_succ_dvd : x ^ (Fintype.card J + 1) ∣ x ^ Fintype.card J :=
    (hα _ (h𝔮 (prod_mem_prod fun l _ ↦ hr_mem l))).trans h_prod_dvd
  exact Nat.not_succ_le_self _ ((pow_dvd_pow_iff hx_ne hx_nonunit).mp pow_succ_dvd)

/-- In a noetherian ring `T`, every ideal `α` contains a product of finitely many primes, each
containing `α`. -/
lemma New.Variety.exists_primes_over_prod_le {T : Type} [CommRing T] [IsNoetherianRing T]
    (α : Ideal T) :
    ∃ (J : Type) (_ : Fintype J) (𝔮 : J → Ideal T),
      (∀ l : J, (𝔮 l).IsPrime) ∧ (∀ l : J, α ≤ 𝔮 l) ∧ ∏ l : J, 𝔮 l ≤ α := by
  classical
  -- Pull back primes of `T ⧸ α` whose product is zero.
  obtain ⟨Z, hZ⟩ : ∃ Z : Multiset (PrimeSpectrum (T ⧸ α)), (Multiset.map PrimeSpectrum.asIdeal
    Z).prod ≤ ⊥ := PrimeSpectrum.exists_primeSpectrum_prod_le (T ⧸ α) ⊥
  refine ⟨Z, inferInstance, fun l ↦ l.fst.asIdeal.comap (Ideal.Quotient.mk α),
    fun l ↦ inferInstance, fun l ↦ mk_ker.ge.trans (ker_le_comap _), ?_⟩
  rw [← Z.map_univ, ← prod_eq_multiset_prod] at hZ
  refine le_trans (le_comap_of_map_le ?_) ((comap_mono hZ).trans mk_ker.le)
  exact (map_prod (mapHom _) ..).trans_le (prod_le_prod fun _ _ ↦ map_comap_le)

/-- Let `Y` be proper over `Spec R`, and let `u i : W ⟶ Y` be maps over `Spec R` with integers `n i`
and exponents `a i`. Assume `CongruenceRelation n 𝔴 p a u`: at every field-valued point of `W` of
characteristic `p` killing `𝔴`, the points `u i` twisted by `Frob^(a i)` satisfy `∑ n i • [·] = 0`.
Then the same holds over `T ⧸ 𝔭`: for any point `t : Spec T ⟶ W.left` and prime `𝔭` of `T` that
contains the image of `𝔴` under `R → T` and has `p = 0` in `T ⧸ 𝔭`, the morphisms
`Spec (T ⧸ 𝔭) ⟶ Y.left` given by `u i ∘ t`, precomposed with the quotient `T → T ⧸ 𝔭` followed by
`frobPow` with exponent `a i` (the map `x ↦ x ^ p ^ a i`), satisfy `Cancels n`, that is,
`∑ n i • [·] = 0` in the free abelian group on such morphisms. -/
lemma New.Variety.cancels_quotient_of_congruenceRelation {p : ℕ} [ThePrime p] {R : CommRingCat.{0}}
    {W Y : Over (Spec R)} {I : Type*} [Fintype I] {n : I → ℤ} {a : I → ℕ} {u : I → (W ⟶ Y)}
    [IsProper Y.hom] {𝔴 : Ideal R} (h_cong : CongruenceRelation n 𝔴 p a u) {T : CommRingCat.{0}}
    (t : Spec T ⟶ W.left) (𝔭 : Ideal T) [𝔭.IsPrime] (h𝔴 : 𝔴.map (Spec.preimage (t ≫ W.hom)).hom ≤ 𝔭)
    (hp : (p : T ⧸ 𝔭) = 0) :
    Cancels n fun i : I ↦
      Spec.map (ofHom ((frobPow hp (a i)).comp (Ideal.Quotient.mk 𝔭))) ≫ t ≫ (u i).left := by
  -- The relation holds in the fraction field `K` of `T ⧸ 𝔭`.
  let K : Type := 𝔭.ResidueField
  have h_charP : CharP K p :=
    (CharP.charP_iff_prime_eq_zero out).mpr (natCast_eq_zero_of_algebra hp _)
  -- The point of `W` in `K` kills the image of `𝔴`, so the relation holds there.
  have h_kills (r : R) (hr : r ∈ 𝔴) :
      (Spec.preimage ((Spec.map (ofHom (algebraMap T K)) ≫ t) ≫ W.hom)).hom r = 0 := by
    simpa [K] using le_comap_of_map_le h𝔴 hr
  have h_cancels_residue : Cancels n fun i : I ↦ Spec.map (ofHom (iterateFrobenius K p (a i))) ≫
      (Spec.map (ofHom (algebraMap T K)) ≫ t) ≫ (u i).left := h_cong K _ h_kills
  -- Points of the separated `Y` in `T ⧸ 𝔭` that agree in `K` are equal.
  have h_residue_injective : ∀ a : T ⧸ 𝔭, algebraMap (T ⧸ 𝔭) 𝔭.ResidueField a = 0 → a = 0 :=
    (injective_iff_map_eq_zero _).mp 𝔭.injective_algebraMap_quotient_residueField
  refine h_cancels_residue.mono fun i i' heq ↦ up_injective ?_
  refine (isProperOver_pointsToBase Y.hom).ext_of_jointly_injective
    ![ofHom (algebraMap (T ⧸ 𝔭) K)] (fun c hc ↦ h_residue_injective c (hc 0)) fun _ ↦ ?_
  apply up_inj.mpr
  -- Frobenius commutes with the map to `K`, on both sides of `heq`.
  have frob_comm (l : I) :
      Spec.map (ofHom (algebraMap (T ⧸ 𝔭) K)) ≫
          Spec.map (ofHom ((frobPow hp (a l)).comp (Ideal.Quotient.mk 𝔭))) =
        Spec.map (ofHom (iterateFrobenius K p (a l))) ≫ Spec.map (ofHom (algebraMap T K)) := by
    rw [← map_comp, ← map_comp]
    congr 1 with _
    simp [K, iterateFrobenius_def]
  -- `-ofHom_comp` keeps the two `Spec.map` factors apart, so that `frob_comm` applies.
  simpa [reassoc_of% frob_comm, -ofHom_comp] using heq

/-- Let `Y` be proper and let the relation `CongruenceRelation` hold. Let `t : Spec T ⟶ W` be a
point and `𝔮` a prime of `T` that contains `p` and the image of `𝔴`. Let a point `x` of `W` in `S`
factor as `Spec β ≫ t`, and let `ρ : S → D`, with `p = 0` in `D`, kill `β 𝔮`. Then the relation
holds (`New.Variety.Cancels`) at the points `Frob^{a_i} ∘ ρ` of `u_i(x)`. -/
lemma New.Variety.cancels_frobPow_comp_of_spec_map_comp_eq {p : ℕ} [ThePrime p]
    {R : CommRingCat.{0}} {W Y : Over (Spec R)} {I : Type*} [Fintype I] {n : I → ℤ} {a : I → ℕ}
    {u : I → (W ⟶ Y)} [IsProper Y.hom] {𝔴 : Ideal R} (h_cong : CongruenceRelation n 𝔴 p a u)
    {T S : CommRingCat.{0}} (t : Spec T ⟶ W.left) (𝔮 : Ideal T) [𝔮.IsPrime]
    (h𝔴 : 𝔴.map (Spec.preimage (t ≫ W.hom)).hom ≤ 𝔮) (hp𝔮 : (p : T ⧸ 𝔮) = 0) (β : T ⟶ S)
    {x : Spec S ⟶ W.left} (hβ : Spec.map β ≫ t = x) {D : Type} [CommRing D] (hpD : (p : D) = 0)
    (ρ : S →+* D) (h_ρβ_eq_zero : ∀ r ∈ 𝔮, ρ.comp β.hom r = 0) :
    Cancels n fun i : I ↦ Spec.map (ofHom ((frobPow hpD (a i)).comp ρ)) ≫ x ≫ (u i).left := by
  -- Both sides below are `Spec` of `r ↦ ρ (β r) ^ (p ^ a i)`, followed by `t ≫ (u i).left`.
  have h_point (i : I) :
      Spec.map (ofHom ((frobPow hpD (a i)).comp ρ)) ≫ x ≫ (u i).left =
        Spec.map (ofHom (Ideal.Quotient.lift 𝔮 (ρ.comp β.hom) h_ρβ_eq_zero)) ≫
          Spec.map (ofHom ((frobPow hp𝔮 (a i)).comp (Ideal.Quotient.mk 𝔮))) ≫ t ≫ (u i).left := by
    have h_ring_eq : β ≫ ofHom ((frobPow hpD (a i)).comp ρ) =
        ofHom ((frobPow hp𝔮 (a i)).comp (Ideal.Quotient.mk 𝔮)) ≫
          ofHom (Ideal.Quotient.lift 𝔮 (ρ.comp β.hom) h_ρβ_eq_zero) := by
      ext r
      -- Both ring maps send `r` to `ρ (β r) ^ p ^ a i`.
      aesop
    rw [← hβ]
    simp only [Category.assoc, ← Spec.map_comp_assoc, h_ring_eq]
  simp_rw [h_point]
  exact (cancels_quotient_of_congruenceRelation h_cong t 𝔮 h𝔴 hp𝔮).mono fun _ _ ↦
    (Spec.map (ofHom (Ideal.Quotient.lift 𝔮 (ρ.comp β.hom) h_ρβ_eq_zero)) ≫= ·)

/-- Let R be a noetherian ring with a map to O_C, W and Y proper over R, `u i : W ⟶ Y` maps with
integer weights `n i`, and p ∈ 𝔴. Suppose `∑ n i [u i(x) ∘ F^{a i}] = 0` as a formal sum of points
whenever x is a point of W over a field of characteristic p that kills 𝔴, with F the p-th power map
(`New.Variety.CongruenceRelation`). Then there is an M for which the following holds, for every z in
O_C such that (a) p divides a power of z and (b) z^{M+1} divides the image of every element of 𝔴.
For every point x of W in a p-adic test (a product of cells `c.Cell i`, which are valuation rings in
which p ≠ 0, with a map from O_C = `OC`, the valuation ring of ℂ_p) and every maximal ideal m of its
ring, there is b ∉ m with the following property. For every ring D in which p = 0 and every ring map
ρ to D that inverts b and kills the image of z, `∑ n i [u i ∘ x ∘ Spec(F^{a i} ∘ ρ)] = 0`
(`New.Variety.Cancels`). -/
lemma New.Variety.exists_cancels_frobPow_locally {p : ℕ} [ThePrime p] {R : Type} [CommRing R]
    [Algebra R OC] {W Y : Over (Spec ⟨R⟩)} {I : Type*} [Fintype I] (n : I → ℤ) (a : I → ℕ)
    (u : I → (W ⟶ Y)) [IsNoetherianRing R] [IsProper Y.hom] [IsProper W.hom] (𝔴 : Ideal R)
    (hp : ↑p ∈ 𝔴) (h_cong : CongruenceRelation n 𝔴 p a u) :
    ∃ M : ℕ, ∀ (z : OC) (j : ℕ), (p : OC) ∣ z ^ j →
      (∀ r ∈ 𝔴, z ^ (M + 1) ∣ algebraMap R OC r) →
      ∀ (c : PadicTest) (x : (testPoints.obj W).obj c)
        (m : Ideal ((PadicTest.algFunctor ⋙ restrictAlg (of R) OC).obj c)), IsMaximal m → ∃ b ∉ m,
        ∀ (D : Type) [CommRing D] (hpD : (p : D) = 0)
          (ρ : (PadicTest.algFunctor ⋙ restrictAlg (of R) OC).obj c →+* D),
          IsUnit (ρ b) → ρ (c.structureMap z) = 0 →
        Cancels n fun i : I ↦
          Spec.map (ofHom ((frobPow hpD (a i)).comp ρ)) ≫ x.down.left ≫ (u i).left := by
  classical
  -- All points of `W` in tests lift to one `t : Spec T ⟶ W` with `T` noetherian. The ideal
  -- `α = 𝔴 T` contains a product of primes `𝔮 l ⊇ α`. A point `β` of `T` in a test sends, on each
  -- factor, some `𝔮 l` into `(z)`; partition the factors by this `l`: where `z` dies, `β` factors
  -- through `T ⧸ 𝔮 l`.
  obtain ⟨T, t, h_finiteType, lift_pt⟩ := exists_locallyOfFiniteType_forall_factors W.hom
  have h_noetherian : IsNoetherianRing T :=
    isLocallyNoetherian_Spec.mp (LocallyOfFiniteType.isLocallyNoetherian (t ≫ W.hom))
  let α : Ideal T := 𝔴.map (preimage (t ≫ W.hom)).hom
  obtain ⟨J, h_fintype, 𝔮, h_prime, le_𝔮, prod_le⟩ := exists_primes_over_prod_le α
  refine ⟨Fintype.card J, fun z j hj hz c x m _ ↦ ?_⟩
  obtain ⟨β, hβ⟩ : ∃ β, map β ≫ t = x.down.left := lift_pt _ c.isTest.isComparableRing _
  -- `β` is a map of `R`-algebras, as `x` is a point over `R`: both ring maps from `R` below give
  -- the structure map of the test to `Spec R`.
  have h_over : (Spec.map β ≫ t) ≫ W.hom =
      (Opposite.unop ((specAlg (of R) (of R)).obj
        ((PadicTest.algFunctor ⋙ restrictAlg (of R) OC).obj c))).hom := (hβ =≫ W.hom).trans x.down.w
  have h_spec_preimage : Spec.map (preimage (t ≫ W.hom) ≫ β) = (Spec.map β ≫ t) ≫ W.hom := by simp
  have β_comm (r : R) : β ((preimage (t ≫ W.hom)).hom r) = c.structureMap (algebraMap R _ r) :=
    ConcreteCategory.congr_hom (map_injective (h_spec_preimage.trans h_over)) r
  have exists_prime (i : c.Index) : ∃ l, ∀ r ∈ 𝔮 l, c.structureMap z i ∣ β r i := by
    let σ : OC →+* c.Cell i := (evalRingHom _ i).comp c.structureMap
    let φ : T →+* c.Cell i := (evalRingHom _ i).comp β.hom
    refine exists_factor_forall_dvd φ prod_le (fun hz0 ↦ ?_) (fun hz1 ↦ ?_) fun r hr ↦ ?_
    · -- A power of `z` divides `p ≠ 0`.
      simpa [σ, hz0, IsCell.p_ne_zero] using map_dvd σ (hz _ hp)
    · -- The non-unit `p` divides a power of `z`.
      have h_p_dvd : (p : c.Cell i) ∣ σ z ^ j := by simpa using map_dvd σ hj
      exact mt (isUnit_of_dvd_unit h_p_dvd) out (hz1.pow j)
    · -- It suffices to treat the generators of `α`, which come from `𝔴`.
      have α_le : α ≤ comap φ (span {σ z ^ (Fintype.card J + 1)}) := by
        refine map_le_of_le_comap fun r hr ↦ mem_span_singleton.mpr ?_
        rw [← map_pow]
        exact (map_dvd σ (hz r hr)).trans (congrFun (β_comm r) i).symm.dvd
      exact mem_span_singleton.mp (α_le hr)
  choose τ hτ using exists_prime
  -- The idempotents `ε l` of the factors with `τ i = l` add up to `1`, so one is outside `m`.
  let ε (l : J) : c.ProdRing := fun i ↦ if τ i = l then 1 else 0
  have sum_ε : ∑ l, ε l = 1 := funext fun i ↦ by simp [ε]
  obtain ⟨l, hl⟩ : ∃ l, ε l ∉ m := by
    by_contra! h_all_mem
    have h_sum_mem : ∑ l, ε l ∈ m := sum_mem fun l _ ↦ h_all_mem l
    rw [sum_ε] at h_sum_mem
    exact m.one_notMem h_sum_mem
  refine ⟨ε l, hl, fun D _ hpD ρ hunit hρ ↦ ?_⟩
  have hp𝔮 : (p : T ⧸ 𝔮 l) = 0 := by simpa using eq_zero_iff_mem.mpr (le_𝔮 l (mem_map_of_mem _ hp))
  -- `z` divides `ε l` times the image of `𝔮 l`; as `ρ (ε l)` is a unit and `ρ` kills `z`, it
  -- kills that image.
  have h_ρβ_eq_zero (r : T) (hr : r ∈ 𝔮 l) : ρ.comp β.hom r = 0 := by
    let b : c.ProdRing := β r
    have dvd_ε_mul : c.structureMap z ∣ ε l * b := by
      refine pi_dvd_iff.mpr fun i ↦ ?_
      rw [Pi.mul_apply]
      by_cases hi : τ i = l
      · simpa [ε, hi, b] using hτ i r (by rwa [hi])
      · simp [ε, hi]
    have dvd_ρ : ρ (c.structureMap z) ∣ ρ b :=
      hunit.dvd_mul_left.mp ((map_dvd ρ dvd_ε_mul).trans (map_mul ..).dvd)
    rwa [hρ, zero_dvd_iff] at dvd_ρ
  -- Pull the relation over `T ⧸ 𝔮 l` back along `T ⧸ 𝔮 l → D`.
  exact cancels_frobPow_comp_of_spec_map_comp_eq h_cong t (𝔮 l) (le_𝔮 l) hp𝔮 β hβ hpD ρ h_ρβ_eq_zero

end DenseRelation

/-!
## Crystallinity and the Frobenius congruence relation

The period map of `New.Variety.exists_period_map` identifies `Bmax ⊗ Vⁿ(Y)` with cohomology on
`p`-adic tests. The classes that come from points over the period ring modulo its ideal
`New.Variety.pdIdeal` span it (`New.Variety.span_range_crysComparison_pull_eq_top`). On such classes
an operator is determined by how it moves those points. The trivial relation `[y] - [y] = 0` gives
Galois invariance.
-/

namespace New.Variety

open CategoryTheory AlgebraicGeometry TensorProduct Ideal WittVector Period Fact CharP Comparison
  Algebra.TensorProduct ConcreteCategory PadicTest ModuleCat.Algebra MulSemiringAction Function
  ULift Set

/-- Let `σ` on `S` and a natural family `s` of ring maps both lie over `τ : A →+* A`. Then `σ ⊗ s`
is a natural family of ring maps between the base changes to `S`. -/
lemma exists_tensor_twist {C : Type*} {A S : Type} [Category C] [CommRing A] [CommRing S]
    [Algebra A S] {ψ : C ⥤ C} {Θ : C ⥤ CommAlg A} {τ : A →+* A} (σ : S →+* S)
    (hσ : ∀ a : A, σ (algebraMap A S a) = algebraMap A S (τ a))
    (s : ψ ⋙ Θ ⋙ forget₂ (CommAlg A) CommRingCat ⟶ Θ ⋙ forget₂ (CommAlg A) CommRingCat)
    (hs : ∀ (c : C) (a : A),
      s.app c (algebraMap A (Θ.obj (ψ.obj c)) a) = algebraMap A (Θ.obj c) (τ a)) :
    ∃ t :
          ψ ⋙ (Θ ⋙ algBaseChange S) ⋙ forget₂ (CommAlg S) CommRingCat ⟶
            (Θ ⋙ algBaseChange S) ⋙ forget₂ (CommAlg S) CommRingCat,
      ∀ (c : C) (a : S) (x : Θ.obj (ψ.obj c)),
      t.app c (a ⊗ₜ x) = σ a ⊗ₜ show Θ.obj c from s.app c x := by
  let t (c : C) : S ⊗[A] Θ.obj (ψ.obj c) →+* S ⊗[A] Θ.obj c :=
    mapRingHom (T := Θ.obj (ψ.obj c)) (T' := Θ.obj c) τ σ (s.app c).hom
      (RingHom.ext hσ) (RingHom.ext (hs c))
  have ht (c : C) (a : S) (x : Θ.obj (ψ.obj c)) :
      t c (a ⊗ₜ x) = σ a ⊗ₜ show Θ.obj c from s.app c x := mapRingHom_tmul ..
  refine ⟨⟨fun c ↦ CommRingCat.ofHom (t c), fun c d f ↦
    CommRingCat.hom_ext (tmul_ext fun a x ↦ ?_)⟩, ht⟩
  -- Naturality is checked on pure tensors, where it is the naturality of `s`; the base change of a
  -- map acts on `a ⊗ x` by `a ⊗ f x`.
  change t d (a ⊗ₜ[A] (Θ.map (ψ.map f)).hom x) = lTensor S (Θ.map f).hom (t c (a ⊗ₜ[A] x))
  rw [ht, ht]
  exact congrArg (σ a ⊗ₜ[A] ·) (s.naturality_apply f x)

/-- A domain in which `z ^ q = z` for every `z`, for some `q > 1`, is finite: every element is a
root of the nonzero polynomial `X ^ q - X`. -/
lemma finite_of_forall_pow_eq {k : Type*} [CommRing k] [IsDomain k] {q : ℕ} (hq : 1 < q)
    (h_pow_eq : ∀ z : k, z ^ q = z) :
    Finite k := by
  -- Otherwise the monic polynomial `X ^ q - X` would be zero.
  refine .of_not_infinite fun _ ↦ ?_
  have h_ne : (.X ^ q - .X : Polynomial k) ≠ 0 :=
    (Polynomial.monic_X_pow_sub (by simpa using hq)).ne_zero
  exact h_ne (Polynomial.funext fun z ↦ by simp [h_pow_eq z])

/-- Suppose the structure map `hP.algebraMap : Ainf → Amax` commutes with the action of
`(a, σ) ∈ FrobGal`. Then there is a natural transformation `τ` from the σ-twisted period sheaf to
the untwisted one. These are the functors from p-adic tests to commutative rings sending a test `c`
to the p-adic completion of `Amax ⊗ W(c^♭)`, with the tilt taken of `PadicTest.twist σ c` for the
twisted sheaf. `τ` sends the class of `b ⊗ w` to `((a, σ) • b) ⊗ W(Frob^a)(w)`, and modulo the
divided-power ideal (`pdQuotientMap`) it sends `testToPdReduction y` to
`(testToPdReduction y) ^ p ^ a` for every `y` in the ring `c.ProdRing` of the test. -/
lemma exists_period_twist {p : ℕ} [ThePrime p] [hP : CrysPeriodAlgebra] (a : ℕ) (σ : Gp p)
    (h_smul : ∀ z : Ainf,
      ((.ofAdd a, σ) : FrobGal) • hP.algebraMap z = hP.algebraMap (((.ofAdd a, σ) : FrobGal) • z)) :
    ∃ τ :
          PadicTest.twist σ ⋙ (tilt ⋙ periodAlg Amax) ⋙ forget₂ (CommAlg Amax) CommRingCat ⟶
            (tilt ⋙ periodAlg Amax) ⋙ forget₂ (CommAlg Amax) CommRingCat,
      (∀ {c : PadicTest} {b b' : Amax} {w w' : WittVector p c.TiltRing},
        toRingHom FrobGal Amax (.ofAdd a, σ) b = b' →
        WittVector.map (iterateFrobenius c.TiltRing p a) w = w' →
        τ.app c (AdicCompletion.of _ _ (b ⊗ₜ w)) = .of _ _ (b' ⊗ₜ w')) ∧
      ∀ (c : PadicTest) (y : c.ProdRing),
        pdQuotientMap (τ.app c).hom (testToPdReduction.app ((PadicTest.twist σ).obj c) y) =
          testToPdReduction.app c y ^ p ^ a := by
  -- The action `t` on `Amax ⊗ W(c♭)` passes to the completion.
  let F : Amax →+* Amax := toRingHom FrobGal Amax (.ofAdd a, σ)
  obtain ⟨t, ht⟩ := exists_tensor_twist (ψ := PadicTest.twist σ) (Θ := tilt ⋙ wittFunctor) F h_smul
    ⟨fun c ↦ CommRingCat.ofHom (WittVector.map (iterateFrobenius c.TiltRing p a)),
      fun _ _ _ ↦ ext_apply fun _ ↦ ext fun _ ↦ (map_pow ..).symm⟩
    fun _ _ ↦ ext fun _ ↦ (congrArg (fun x ↦ x ^ p ^ a) (tiltMap_comp ..)).trans (map_pow ..).symm
  let τ :
      PadicTest.twist σ ⋙ (tilt ⋙ periodAlg Amax) ⋙ forget₂ .. ⟶
        (tilt ⋙ periodAlg Amax) ⋙ forget₂ .. :=
    (Functor.whiskerRight t
      (.mk _ (CommAlgCat.ofHom ·.hom.toIntAlgHom) ⋙ algCompletion ℤ p ⋙ forget₂ _ CommRingCat) :)
  have hτ {c b b' w w'} (hb : F b = b')
      (hw : WittVector.map (iterateFrobenius c.TiltRing p a) w = w') :
      τ.app c (.of _ _ (b ⊗ₜ w)) = .of _ _ (b' ⊗ₜ w') :=
    (adicMap_algebraMap ..).trans (congrArg _ ((ht ..).trans (congrArg₂ _ hb hw)))
  refine ⟨τ, hτ, fun c y ↦ ?_⟩
  -- Untilts exhaust the test, and `τ` raises a Teichmüller element to the power `p ^ a`.
  obtain ⟨b, rfl⟩ := untilt_surjective_of_isAbsIntegrallyClosed (p := p) y
  rw [← fontaineTheta_teichmuller]
  refine (congrArg (pdQuotientMap (τ.app c).hom) (testToPdReduction_theta ..)).trans ?_
  refine (congrArg _ (hτ (map_one _) (map_teichmuller ..))).trans ?_
  refine (testToPdReduction_theta c
    (teichmuller p (iterateFrobenius c.TiltRing p a b))).symm.trans ?_
  rw [fontaineTheta_teichmuller, fontaineTheta_teichmuller, iterateFrobenius_def, map_pow]
  exact map_pow (testToPdReduction.app c).hom _ _

/-- Let `R` be noetherian with a ring map `σ` to `O_C`, and let the image of the ideal `𝔭` of `R`
lie in the maximal ideal. For every `M` there are `x` in `O_C` and `N` such that `p` divides
`x ^ N` and `x ^ (M + 1)` divides the image of every element of `𝔭`. -/
private lemma exists_dvd_pow_and_pow_dvd {p : ℕ} [ThePrime p] {R : Type} [CommRing R]
    [IsNoetherianRing R] (σ : R →+* OC) (𝔭 : Ideal R)
    (h𝔭 : 𝔭 ≤ (IsLocalRing.maximalIdeal OC).comap σ) (M : ℕ) :
    ∃ (x : OC) (N : ℕ), (p : OC) ∣ x ^ N ∧ ∀ r ∈ 𝔭, x ^ (M + 1) ∣ σ r := by
  -- `O_C` is a Bézout ring in which every element has an `(M + 1)`-th root: take `x ^ (M + 1)`
  -- generating the image of `𝔭`. It is not a unit, so `p` divides a power of `x`.
  obtain ⟨y, hy⟩ := IsBezout.isPrincipal_of_FG _ (𝔭.fg_of_isNoetherianRing.map σ)
  obtain ⟨x, rfl⟩ := IsAbsIntegrallyClosed.exists_pow_eq (M + 1) y
  have hx_nonunit : ¬IsUnit x := fun hx ↦
    map_le_of_le_comap h𝔭 (hy.ge (subset_span rfl)) (hx.pow _)
  obtain ⟨N, hN⟩ := OC.exists_dvd_pow hx_nonunit (NeZero.ne (p : OC))
  exact ⟨x, N, hN, fun r hr ↦ mem_span_singleton.mp (hy.le (mem_map_of_mem σ hr))⟩

/-- Let `e` embed `Ω` in `ℚ̄_p` and carry `R` into the integers (`hR`), compatibly with the actions
of `Γ` through `toGp` (`hj`), and let `𝔭` be the ideal of the elements of `R` whose image has norm
`< 1` (`h𝔭`). If `s` fixes `R` and `(toGp s, f)` is a Weil pair, then `z ^ p ^ f = z` on `R ⧸ 𝔭`. -/
private lemma pow_pow_eq_of_isWeilPair {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R Ω]
    {e : Ω →+* PadicAlgCl p} (hR : ∀ r : R, algebraMap R Ω r ∈ (intQpBar p).comap e)
    {Γ : Type} [Group Γ] [OverGp Γ p] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (hj : ∀ (g : Γ) (x : Ω), toGp g (e x) = e (g • x)) {𝔭 : Ideal R}
    (h𝔭 : ∀ r : R, r ∈ 𝔭 ↔ ‖e (algebraMap R Ω r)‖ < 1) {s : Γ} {f : ℕ}
    (hs : IsWeilPair (toGp s) f) (z : R ⧸ 𝔭) :
    z ^ p ^ f = z := by
  -- `s` fixes `r`, and `s⁻¹`, a Frobenius for `p ^ f`, moves `r` to `r ^ p ^ f` modulo `𝔭`.
  obtain ⟨r⟩ := z
  refine Ideal.Quotient.eq.mpr ?_
  simpa [← map_inv, h𝔭, hj, norm_sub_rev] using
    hs.2 _ ((New.intQpBar p).valuation_le_one ⟨_, hR r⟩)

/-- Let `k` be a perfect domain of characteristic `p` and `πk : R →+* k`. The ring map
`R → W(k) ⧸ pdIdeal W(k)` that sends `z` to the class of the Teichmüller lift of `πk z`. -/
private noncomputable def teichReduction {p : ℕ} [ThePrime p] {R k : Type} [CommRing R]
    [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p] (πk : R →+* k) :
    R →+* WittVector p k ⧸ pdIdeal (WittVector p k) :=
  (constantCoeff.liftOfRightInverse (teichmuller p) .refl
    ⟨pdQuotientMk _, by simp [IsCompleteTorsionFree.p_mem_pdIdeal,
      isReductionMod_constantCoeff_and_isCompleteTorsionFree k]⟩).comp πk

/-- The coefficients `Bmax ⊗ A` of the period maps on `p`-adic tests, where `A` is the completion of
`Amax ⊗ W(c♭)` at the test `c`. -/
private noncomputable abbrev periodCoeff {p : ℕ} [ThePrime p] [CrysPeriodAlgebra] :
    AbFunctor PadicTest := moduleCoeff (asModules (tilt ⋙ periodAlg Amax) ⋙ tensorWith Bmax Bmax)

/-- Degree-`n` cohomology of the points of `V` in `B ⧸ pdIdeal B`, where `B` runs over the
`p`-torsion-free, `p`-adically complete `W(k)`-algebras and `R` acts through `teichReduction πk`,
with coefficients `B`. The periods `C z` of `map_J_tensorAction_eq_pull` and
`sum_linearFrob_apply_eq_zero` are indexed by its elements `z`. -/
private noncomputable abbrev crysClasses (p : ℕ) [ThePrime p] {R : CommRingCat} {k : Type}
    [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p] (πk : R →+* k) {Y : Over (Spec R)}
    (V : Subfunctor (algPointsOf R R Y)) (n : ℕ) : Type 2 :=
  H (freeAb.obj (pdReduction (teichReduction (p := p) πk) ⋙ V.toFunctor))
    (moduleCoeff (asModules (ObjectProperty.ι fun A : CommAlg (WittVector p k) ↦
      IsCompleteTorsionFree A))) n

/-- Let `z ^ p ^ a = z` on `k`, and let `W(k) → A_max` agree with `integersToPdQuotient` on the
Teichmüller lifts of the image of `R` (`hr`). Then `x ↦ x ^ p ^ a` on `B ⧸ pdIdeal B`, for the
crystalline tests `B`, is a map of `R`-algebras from the structure through `integersToPdQuotient` to
the structure through `teichReduction πk`. -/
private noncomputable def frobPowHom {p : ℕ} [ThePrime p] [CrysPeriodAlgebra] {R : CommRingCat}
    [Algebra R OC] {k : Type} [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p]
    [Algebra (WittVector p k) Amax] (πk : R →+* k)
    (hr : ∀ z : R, pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
      integersToPdQuotient (algebraMap R OC z))
    (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) :
    pdReduction integersToPdQuotient ⋙ restrictAlg R OC ⟶
      CrysTest.restrictScalars (WittVector p k) ⋙ pdReduction (teichReduction (p := p) πk) where
  app B := CommAlg.homOfRingHom (frobPow B.p_eq_zero_mod_pdIdeal a) fun z ↦ by
    -- `z ^ p ^ a` and `z` have the same image in `k`.
    have hz : pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
        integersToPdQuotient (algebraMap R OC z) ^ p ^ a := by
      rw [← map_pow, ← map_pow, ← hr, map_pow πk, ha (πk z)]
    exact ((congrArg (pdQuotientMap _) hz).trans (map_pow ..)).symm
  naturality _ _ _ := by
    ext
    exact (map_pow ..).symm

/-- For `a = 0` the map `frobPowHom` is `x ↦ x ^ p ^ 0 = x`, so it is bijective at every test. -/
private lemma bijective_frobPowHom_zero_app {p : ℕ} [ThePrime p] [CrysPeriodAlgebra]
    {R : CommRingCat} [Algebra R OC] {k : Type} [CommRing k] [IsDomain k] [CharP k p]
    [PerfectRing k p] [Algebra (WittVector p k) Amax] (πk : R →+* k)
    (hr : ∀ z : R, pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
      integersToPdQuotient (algebraMap R OC z))
    (B : CrysTest Amax) :
    Bijective ((frobPowHom πk hr 0 pow_one).app B) := by
  have h_id : ⇑((frobPowHom πk hr 0 pow_one).app B) = id := funext pow_one
  rw [h_id]
  exact bijective_id

/-- Let `algebraMap : W(k) → A_max` be the unique lift of `ℓ : k → A_max ⧸ pdIdeal A_max` (`h_lift`,
`h_lift_unique`), where `ℓ` comes from `integersToPdQuotient` on `R` (`hℓ`). If `z ^ p ^ a = z` on
`k`, then the pair `(a, toGp s)` fixes the image of `W(k)` in `A_max`. -/
private lemma toRingHom_algebraMap_witt_eq {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R Ω]
    [Algebra R OC] {e : Ω →+* PadicAlgCl p}
    (he_algebraMap : ∀ r : R, (e (algebraMap R Ω r) : ℂ_[p]) = algebraMap R OC r)
    {Γ : Type} [Group Γ] [OverGp Γ p] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (he_smul : ∀ (g : Γ) (x : Ω), toGp g (e x) = e (g • x)) [CrysPeriodAlgebra]
    (h_smul : ∀ (μ : FrobGal) (b : Ainf), μ • algebraMap Ainf Amax b = algebraMap Ainf Amax (μ • b))
    {k : Type} [CommRing k] (πk : R →+* k) (hπk : Surjective πk) (ℓ : k →+* Amax ⧸ pdIdeal Amax)
    (hℓ : ∀ z : R, ℓ (πk z) = integersToPdQuotient (algebraMap R OC z))
    [Algebra (WittVector p k) Amax]
    (h_lift : ∀ w : WittVector p k,
      pdQuotientMk Amax (algebraMap (WittVector p k) Amax w) = ℓ (w.coeff 0))
    (h_lift_unique : ∀ g' : WittVector p k →+* Amax,
      (∀ w : WittVector p k, pdQuotientMk Amax (g' w) = ℓ (w.coeff 0)) →
        g' = algebraMap (WittVector p k) Amax)
    (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) (s : Γ) (w : WittVector p k) :
    toRingHom FrobGal Amax ((.ofAdd a, toGp s) : FrobGal) (algebraMap (WittVector p k) Amax w) =
      algebraMap (WittVector p k) Amax w := by
  let μ : FrobGal := (.ofAdd a, toGp s)
  let F : Amax →+* Amax := toRingHom FrobGal Amax μ
  -- By `ha`, the map `F ∘ algebraMap` lifts the same map `ℓ` as `algebraMap`.
  refine RingHom.congr_fun (h_lift_unique (F.comp (algebraMap (WittVector p k) Amax)) fun w ↦ ?_) w
  obtain ⟨y, hy⟩ := hπk (w.coeff 0)
  obtain ⟨b : OFlat, hb⟩ := untilt_surjective_of_isAbsIntegrallyClosed (p := p) (algebraMap R OC y)
  have h_inv : μ.2 • algebraMap R OC y = algebraMap R OC y :=
    Subtype.ext (by simp [μ, ← he_algebraMap, he_smul])
  calc
    _ = pdQuotientMap F (integersToPdQuotient (algebraMap R OC y)) :=
      congrArg (pdQuotientMap F) ((h_lift w).trans (by rw [← hℓ, hy]))
    _ = integersToPdQuotient (μ • b).untilt := by
      rw [← hb, integersToPdQuotient_untilt, integersToPdQuotient_untilt, ← smul_teichmuller,
        ← h_smul]
      rfl
    _ = integersToPdQuotient ((μ.2 • b.untilt) ^ p ^ a) := congrArg _ (untilt_frobGal_smul μ b)
    _ = ℓ (w.coeff 0) := by rw [hb, h_inv, ← map_pow (algebraMap R OC), ← hℓ, map_pow, ha, hy]

/-- The main step of `ellAdicCohom.isCrystalline_and_linearFrob_rel`, for a period map `J` and a
subfunctor `V` of the points of `Y`. Let `C z` restrict on `V` to the pull-back of the crystalline
class `z` along the reduction of points (`hC`), and let every pair `(a, toGp s)` with
`z ^ p ^ a = z` on `k` fix `W(k)` in `A_max`. If `z ^ p ^ a = z` on `k`, then `(a, toGp s)` acting
on `Bmax`, with `s` acting on the cohomology, sends `C z` to a period that restricts to the
pull-back of `z` along the reduction of points followed by `Frob ^ a`. -/
private lemma map_J_tensorAction_eq_pull {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R Ω]
    [Algebra R OC] {e : Ω →+* PadicAlgCl p}
    (he_algebraMap : ∀ r : R, (e (algebraMap R Ω r) : ℂ_[p]) = algebraMap R OC r)
    {Γ : Type} [Group Γ] [OverGp Γ p] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (he_smul : ∀ (g : Γ) (x : Ω), toGp g (e x) = e (g • x)) [CrysPeriodAlgebra]
    (h_smul : ∀ (μ : FrobGal) (b : Ainf), μ • algebraMap Ainf Amax b = algebraMap Ainf Amax (μ • b))
    {k : Type} [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p] (πk : R →+* k)
    [Algebra (WittVector p k) Amax]
    (h_witt_fixed : ∀ a : ℕ, (∀ z : k, z ^ p ^ a = z) → ∀ (s : Γ) (w : WittVector p k),
      toRingHom FrobGal Amax ((.ofAdd a, toGp s) : FrobGal) (algebraMap (WittVector p k) Amax w) =
        algebraMap (WittVector p k) Amax w)
    (h_teichmuller : ∀ z : R,
      pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
        integersToPdQuotient (algebraMap R OC z))
    {Y : Over (Spec R)} (V : Subfunctor (algPointsOf R R Y)) (n : ℕ)
    {J : ∀ Y : Over (Spec R), Bmax ⊗[ℤ_[p]] (ellAdicCohom (ℓ := p) R Ω n).obj ⟨Y⟩ →ₗ[Bmax]
      H (freeAb.obj (testPoints.obj Y)) (periodCoeff (p := p)) n}
    (hJ : IsPadicPeriodMap he_algebraMap (Iso.refl _) he_smul J)
    (C : crysClasses p πk V n → Bmax ⊗[ℤ_[p]] (ellAdicCohom (ℓ := p) R Ω n).obj ⟨Y⟩)
    (hC : ∀ z : crysClasses p πk V n, H.map (periodCoeff (p := p))
        (freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι) n (J Y (C z)) =
      crysComparison.pull (freeAbMap (toCrysPoints V (frobPowHom πk h_teichmuller 0 pow_one))) n z)
    (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) (s : Γ) (z : crysClasses p πk V n) :
    H.map (periodCoeff (p := p)) (freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι) n
        (J Y (tensorAction Bmax ((.ofAdd a, toGp s) : FrobGal)
          (ellAdicCohom.galoisAction R Ω Γ Y n s) (C z))) =
      crysComparison.pull (freeAbMap (toCrysPoints V (frobPowHom πk h_teichmuller a ha))) n z := by
  let Ψ : AbFunctor PadicTest := periodCoeff (p := p)
  let μ : FrobGal := (.ofAdd a, toGp s)
  let F : Amax →+* Amax := toRingHom FrobGal Amax μ
  -- `μ` acts on the period sheaves: by `τ` over `Amax` and by `β` over `Bmax`.
  obtain ⟨τ, hτ, h_eta⟩ := exists_period_twist a (toGp s) (h_smul μ)
  obtain ⟨β, hβ⟩ := exists_tensor_twist (τ := F) (toRingHom FrobGal Bmax μ) (by simp [F]) τ
    fun _ _ ↦ hτ rfl (map_one _)
  let cmp : Comparison Ψ Ψ := ⟨PadicTest.twist (toGp s),
    (Functor.whiskerRight β (liftCoeff (forget₂ _ RingCat ⋙ forget₂ ..)) :)⟩
  -- `F` fixes the image of `W(k)` (`h_witt_fixed`), so `τ` is a map `κ` of algebras over `W(k)`.
  let κ : PadicTest.twist (toGp s) ⋙ crysComparison.functor ⟶ crysComparison.functor :=
    { app c := ⟨ofHom ⟨(τ.app c).hom, fun _ ↦ hτ (h_witt_fixed a ha s _) (map_one _)⟩⟩
      naturality _ _ _ := by
        ext
        apply τ.naturality_apply }
  -- `incl` includes the points of `V`, `δ` twists them by `s`, and `red a ha` reduces them and
  -- composes with `Frob ^ a`.
  let incl := freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι
  let δ := Functor.whiskerRight (toTwistAlg he_algebraMap he_smul s) (freeAb V.toFunctor)
  let red (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) :=
    freeAbMap (toCrysPoints V (frobPowHom πk h_teichmuller a ha))
  let Zcr := freeAb (pdReduction (teichReduction (p := p) πk) ⋙ V.toFunctor)
  let α : _ ⟶ (crysComparison.trans cmp).functor ⋙ Zcr :=
    δ ≫ (PadicTest.twist (toGp s)).whiskerLeft (red 0 pow_one)
  -- Moving the reduced points by `κ` is composing them with `Frob ^ a`.
  have h_points : α ≫ Functor.whiskerRight κ Zcr = red a ha := by
    ext c : 2
    let ZV := freeAb V.toFunctor
    refine ((ZV.map_comp ..).trans ((ZV.map_comp ..) =≫ _)).symm.trans
      (congrArg _ (ext_apply fun y ↦ ?_))
    -- `x ^ p ^ 0 = x`, then `h_eta`
    exact (congrArg (pdQuotientMap (τ.app c).hom) (pow_one _)).trans (h_eta c y)
  -- Twisting the coefficients by `β` is moving the period ring by `κ`: both give `1 ⊗ τ x`.
  have h_coeff : (crysComparison.trans cmp).coeffHom =
      Functor.whiskerRight κ _ ≫ crysComparison.coeffHom := by
    ext
    -- `hβ` at `1 ⊗ x`, with `μ 1 = 1`.
    exact congrArg ULift.up ((hβ ..).trans (congrArg (· ⊗ₜ _) (toRingHom FrobGal Bmax μ).map_one))
  have h_pull : (crysComparison.trans cmp).pull α n = crysComparison.pull (red a ha) n :=
    (congrArg (pull ⟨_, ·⟩ _ n) h_coeff).trans
      ((pull_whiskerRight κ crysComparison.coeffHom _).trans
        (congrArg (crysComparison.pull · n) h_points))
  -- `J` turns the action of `μ` and `s` into the comparison `cmp`, because `β` acts by `μ` on
  -- `Bmax` and fixes the Witt vectors with coefficients in the prime field.
  have h_twist : J Y (tensorAction Bmax μ (ellAdicCohom.galoisAction R Ω Γ Y n s) (C z)) =
      cmp.pull (freeAbMap (toTwistPoints he_algebraMap he_smul s Y)) n (J Y (C z)) :=
    hJ.equivariant Y s _ cmp.coeffHom (fun c b w hw ↦
      -- The coordinates of `w` are fixed by Frobenius, so `Frob ^ a` fixes `w`.
      have h_frob_w : WittVector.map (iterateFrobenius c.TiltRing p a) w = w :=
        ext fun i ↦ (congrFun (pow_iterate ..) _).symm.trans (iterate_fixed (hw i) _)
      congrArg ULift.up ((hβ ..).trans (congrArg _ (hτ (map_one _) h_frob_w)))) _
  -- Twisting points by `s` commutes with the inclusion of the points of `V`.
  have h_square : incl ≫ freeAbMap (toTwistPoints he_algebraMap he_smul s Y) =
      δ ≫ cmp.functor.whiskerLeft incl :=
    freeAb.hom_ext fun _ _ ↦ rfl
  refine .trans ?_ ((pull_trans z).trans (DFunLike.congr_fun h_pull z))
  calc
    _ = cmp.pull δ n (H.map Ψ incl n (J Y (C z))) :=
      (congrArg (H.map Ψ incl n) h_twist).trans (map_pull_eq_pull_map h_square n _)
    _ = cmp.pull δ n (crysComparison.pull (red 0 pow_one) n z) := congrArg _ (hC z)

/-- The congruence relation of `ellAdicCohom.isCrystalline_and_linearFrob_rel` on one period `C z`.
Let `periodCoeff` have Zariski descent (`h_zar`), let `V` be cohomologically dense (`hV_dense`), and
let the periods be fixed by `Γ` (`h_fixed`) and moved by the Weil pairs as in `h_action`. If the
relation of the points `Frob ^ a i (u i x)` holds near every closed point of a test once `p` and
`x₀` vanish (`h_rel_loc`), and `integersToPdQuotient` kills `x₀`, then
`∑ m i • (u i)^* ∘ linearFrob (γ i) (a i)` kills `C z`. -/
private lemma sum_linearFrob_apply_eq_zero {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R Ω]
    [Algebra R OC] {e : Ω →+* PadicAlgCl p}
    (he_algebraMap : ∀ r : R, (e (algebraMap R Ω r) : ℂ_[p]) = algebraMap R OC r)
    {Γ : Type} [Group Γ] [OverGp Γ p] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (he_smul : ∀ (g : Γ) (x : Ω), toGp g (e x) = e (g • x)) [CrysPeriodAlgebra]
    {k : Type} [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p] (πk : R →+* k)
    [Algebra (WittVector p k) Amax]
    (h_teichmuller : ∀ z : R,
      pdQuotientMk Amax (algebraMap (WittVector p k) Amax (teichmuller p (πk z))) =
        integersToPdQuotient (algebraMap R OC z))
    {W Y : Over (Spec R)} [IsProper W.hom] [IsCharted W Ω] (V : Subfunctor (algPointsOf R R Y))
    (n : ℕ) {J : ∀ Y : Over (Spec R), Bmax ⊗[ℤ_[p]] (ellAdicCohom (ℓ := p) R Ω n).obj ⟨Y⟩ →ₗ[Bmax]
      H (freeAb.obj (testPoints.obj Y)) (periodCoeff (p := p)) n}
    (hJ : IsPadicPeriodMap he_algebraMap (Iso.refl _) he_smul J)
    (h_zar : HasZariskiDescent PadicTest.ringFunctor (periodCoeff (p := p)))
    (hV_dense : IsCohomDense (periodCoeff (p := p)) (V.whisker (algFunctor ⋙ restrictAlg R OC)))
    (C : crysClasses p πk V n → Bmax ⊗[ℤ_[p]] (ellAdicCohom (ℓ := p) R Ω n).obj ⟨Y⟩)
    (h_crys : IsCrystalline (ellAdicCohom.galoisAction R Ω Γ Y n))
    (h_fixed : ∀ {𝓕 : Filter Γ} (z : crysClasses p πk V n),
      C z ∈ fixedPeriods (ellAdicCohom.galoisAction R Ω Γ Y n) Bmax 𝓕)
    (h_action : ∀ (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) (s : Γ) (z : crysClasses p πk V n),
      H.map (periodCoeff (p := p)) (freeAb.map (V.whisker (algFunctor ⋙ restrictAlg R OC)).ι) n
          (J Y (tensorAction Bmax ((.ofAdd a, toGp s) : FrobGal)
            (ellAdicCohom.galoisAction R Ω Γ Y n s) (C z))) =
        crysComparison.pull (freeAbMap (toCrysPoints V (frobPowHom πk h_teichmuller a ha))) n z)
    (h_pow : ∀ {s : Γ} {f : ℕ}, IsWeilPair (toGp s) f → ∀ z : k, z ^ p ^ f = z)
    {ι : Type} [Fintype ι] (u : ι → (W ⟶ Y)) (a : ι → ℕ) (γ : ι → Γ) (m : ι → ℤ)
    (hW : ∀ i : ι, IsWeilPair (toGp (γ i)) (a i)) (x₀ : OC) (hx_zero : integersToPdQuotient x₀ = 0)
    (h_rel_loc : ∀ (c : PadicTest) (x : (testPoints.obj W).obj c)
      (𝔪 : Ideal ((algFunctor ⋙ restrictAlg R OC).obj c)), 𝔪.IsMaximal →
      ∃ b ∉ 𝔪, ∀ (D : Type) [CommRing D] (hpD : (p : D) = 0)
        (ρ : (algFunctor ⋙ restrictAlg R OC).obj c →+* D),
        IsUnit (ρ b) → ρ (c.structureMap x₀) = 0 →
          Cancels m fun i : ι ↦ Spec.map (CommRingCat.ofHom ((frobPow hpD (a i)).comp ρ)) ≫
            x.down.left ≫ (u i).left)
    (z : crysClasses p πk V n) :
    (∑ i : ι,
      m i • (((ellAdicCohom R Ω n).map (u i).op).hom.restrictScalars ℤ_[p]).baseChange Bmax ∘ₗ
        linearFrob (ellAdicCohom.galoisAction R Ω Γ Y n) (γ i) (a i)) (C z) = 0 := by
  let Ψ : AbFunctor PadicTest := periodCoeff (p := p)
  let V' := V.whisker (algFunctor ⋙ restrictAlg R OC)
  -- It suffices to work on the dense set `T` of points of `W` that every `u i` sends into `V`.
  let T := ⨅ i, V'.preimage (testPoints.map (u i))
  have hT : IsCohomDense Ψ T := InfClosed.iInf_mem (s := {A | IsCohomDense Ψ A})
    (fun _ hU _ ↦ hU.inf) (IsCohomDense.of_top_le le_rfl) fun _ ↦ hV_dense.preimage _
  refine (hJ.bijective W).injective ((hT.isCohomEquiv n).1 ?_)
  -- `linearFrob` acts on the fixed period `C z` as the Weil pair, giving the class `y i`, and `J`
  -- commutes with pull-backs.
  let y (i : ι) : H (freeAb.obj (testPoints.obj Y)) Ψ n :=
    J Y (tensorAction Bmax ((.ofAdd (a i), toGp (γ i)) : FrobGal)
      (ellAdicCohom.galoisAction R Ω Γ Y n (γ i)) (C z))
  simp [linearFrob_apply h_crys.isPotentiallyCrystalline (hW _), h_fixed, hJ.natural, Ψ, H.map_map]
  show ∑ i, m i • H.map Ψ (freeAb.map T.ι ≫ freeAb.map (testPoints.map (u i))) n (y i) = 0
  -- `δ i` takes a point `w` of `T` to `u i w`; `red i` takes it on to the point over the period
  -- ring modulo divided powers, composed with `Frob ^ a i`.
  let δ (i : ι) : T.toFunctor ⟶ V'.toFunctor := T.homOfLe (iInf_le _ i) ≫ Subfunctor.fromPreimage ..
  let red (i : ι) := toCrysPoints V (frobPowHom πk h_teichmuller (a i) (h_pow (hW i)))
  let v (i : ι) := δ i ≫ red i
  -- On `T` the `i`-th term is the pull-back of the crystalline class `z` along `v i`.
  have h_term (i : ι) : H.map Ψ (freeAb.map T.ι ≫ freeAb.map (testPoints.map (u i))) n (y i) =
      crysComparison.pull (freeAbMap (v i)) n z :=
    calc
      _ = H.map Ψ (freeAb.map (δ i)) n (H.map Ψ (freeAb.map V'.ι) n (y i)) :=
        (congrArg (H.map Ψ · n (y i)) freeAb.hom_ext).trans (H.map_comp ..)
      _ = H.map Ψ (freeAb.map (δ i)) n (crysComparison.pull (freeAbMap (red i)) n z) :=
        congrArg _ (h_action _ (h_pow (hW i)) _ z)
      _ = _ := H.map_map (δ i) (red i) _
  -- So it remains to see that the locus where `∑ m i [v i w] = 0` is locally everything in `T`.
  suffices h_loc : IsZariskiLocallyTop PadicTest.ringFunctor (relationLocus m v) from
    (Finset.sum_congr rfl fun i _ ↦ congrArg (m i • ·) (h_term i)).trans
      (H.sum_map_eq_zero_of_relationLocus m v (h_zar h_loc).isCohomEquiv _)
  intro c w 𝔪 h𝔪
  obtain ⟨b, hb, h_rel⟩ := h_rel_loc c (T.ι.app c w) 𝔪 h𝔪
  refine ⟨b, hb, fun B f hf ↦ ?_⟩
  -- Apply `h_rel` in the period ring of `B` modulo divided powers, where `p` and `x₀` vanish.
  let π := (testToPdReduction.app B).hom.comp f
  have h_cancel : Cancels m fun i ↦ Spec.map (CommRingCat.ofHom
      ((frobPow (crysThickening.obj B).p_eq_zero_mod_pdIdeal (a i)).comp π.toRingHom)) ≫
        (T.ι.app c w).down.left ≫ (u i).left :=
    h_rel _ _ π.toRingHom (hf.map (testToPdReduction.app B).hom)
      ((π.commutes x₀).trans ((congrArg (pdQuotientMap _) hx_zero).trans (map_zero _)))
  refine ((congrArg _ (funext fun i ↦ ?_)).mpr h_cancel).mono fun _ _ he ↦
    Subtype.ext (down_injective (Over.OverMorphism.ext he))
  -- The point `v i` of the image of `w` in `B` is `Frob ^ a i (u i w)`, read through `π`.
  exact (_ ≫= Category.assoc ..).trans (Spec.map_comp_assoc ..).symm

/-- Let `R` be a noetherian ring and `K` a field. Let `Ω` be an algebraic closure of `ℚ` that is an
algebra over `R` and over `K`, compatibly with a map `R → K`. Let `A` be the valuation ring of a
`p`-adic place of `Ω` over `K` (`GaloisRep.PadicPlaceEmbedding`), with `R` mapping into `A`. Let
`Y`, `W` be proper over `R`, charted over `Ω`, and `Y` also charted over `R`. Suppose
`∑ m i [Frob ^ a i (u i x)] = 0` at the field-valued points `x` of `W` that kill the prime of `R` of
elements whose valuation in `A` is `< 1`. Let each `γ i` lie in the decomposition group of `A` in
the Galois group of `Ω` over `K` (`decompGroup`). Suppose its image in `G_p` forms an `IsWeilPair`
with `a i`. (a) The representation of this decomposition group on `Vⁿ(Y)` is crystalline. (b)
`∑ m i • (u i)^* ∘ β i = 0` on `Bmax ⊗ Vⁿ(Y)`, where `β i` is `linearFrob` of this representation
at `γ i` and `a i`. -/
lemma ellAdicCohom.isCrystalline_and_linearFrob_rel {p : ℕ} [ThePrime p] {R : CommRingCat}
    (K : Type) [Field K] [Algebra R Ω] [Algebra K Ω] [Algebra R K] [IsScalarTower R K Ω]
    {A : ClosurePlace} [I : GaloisRep.PadicPlaceEmbedding K A p]
    (hR : ∀ r : R, algebraMap R Ω r ∈ A) {W Y : Over (Spec R)} [IsNoetherianRing R]
    [hY_charted : IsCharted Y R] [IsCharted Y Ω] [IsProper Y.hom] (n : ℕ) [IsProper W.hom]
    [IsCharted W Ω] {ι : Type} [Fintype.{0} ι] (u : ι → (W ⟶ Y)) (a : ι → ℕ)
    (γ : ι → decompGroup Gal(Ω/K) A) (m : ι → ℤ)
    (h_cong : CongruenceRelation m {r : R | A.valuation (algebraMap R Ω r) < 1} p a u)
    (hW : ∀ i : ι, IsWeilPair (I.toGp (γ i)) (a i)) :
    let ρ : Representation ℚ_[p] (decompGroup Gal(Ω/K) A) ((ellAdicCohom R Ω n).obj (.op Y)) :=
      galoisAction R Ω (decompGroup Gal(Ω/K) A) Y n
    -- (a) the cohomology is crystalline
    IsCrystalline ρ ∧
    -- (b) the congruence relation holds for the operators `linearFrob` of the Weil pairs
    ∑ i : ι,
      m i • (((ellAdicCohom R Ω n).map (u i).op).hom.restrictScalars ℤ_[p]).baseChange Bmax ∘ₗ
        linearFrob ρ (γ i) (a i) = 0 := by
  -- The crystalline classes `z` on `Y` give periods `C z` that span. A Weil pair `(toGp s, a)` acts
  -- on `C z` as the pull-back along `Frob ^ a` on points (`h_action`). The case `a = 0` shows that
  -- they are fixed; the relation between the points `Frob ^ a i (u i x)` gives the congruence
  -- relation.
  intro ρ
  -- `φ` is a Frobenius element of the decomposition group; the place `A` is the one induced by `e`.
  obtain ⟨kc, -, -, -, _, ⟨φ, rfl⟩, hφ⟩ := Lift.exists_kummerChart (decompGroup Gal(Ω/K) A)
  -- `I` gives the map `toGp`, the embedding `e`, the equation `(intQpBar p).comap e = A` (which
  -- replaces `A`), the equivariance `hj` of `e`, and `h_completion` (`toGp` is an open embedding).
  obtain @⟨I, e, ⟨rfl, hj⟩, h_completion⟩ := I
  -- The embedding `e` maps `R` into the integers of `ℂ_[p]`; `k` is the residue ring of `R` at the
  -- prime `𝔭` under the maximal ideal.
  let σ : R →+* valRingCp p :=
    ((algebraMap ..).comp (e.comp (algebraMap R Ω))).codRestrict (valRingCp p) (by simpa)
  have hσ (r : R) : (e (algebraMap R Ω r) : ℂ_[p]) = σ r := rfl
  let h_algebra : Algebra R OC := σ.toAlgebra
  let 𝔭 : Ideal R := (IsLocalRing.maximalIdeal _).comap σ
  let k : Type := R ⧸ 𝔭
  have h𝔭 (r : R) : r ∈ 𝔭 ↔ ‖e (algebraMap R Ω r)‖ < 1 := by
    simp [𝔭, valRingCp.dvd_iff_norm_le, isUnit_iff_dvd_one, ← hσ]
  have hp : (p : R) ∈ 𝔭 := by simp [𝔭, out]
  -- The decomposition group fixes `R`, so a Weil pair `(toGp s, f)` forces `z ^ p ^ f = z` on `k`.
  have h_pow {s} {f : ℕ} : IsWeilPair (I.toGp s) f → ∀ z : k, z ^ p ^ f = z :=
    pow_pow_eq_of_isWeilPair hR hj h𝔭
  -- The inverse of `φ` gives a Weil pair with `0 < f`, so the domain `k` is finite: a finite
  -- field of characteristic `p`.
  have hφ' : IsWeilPair (I.toGp φ⁻¹) kc.f := by simpa
  have h_finite : Finite k := finite_of_forall_pow_eq (by simp [one_lt_pow₀, out]) (h_pow hφ')
  let h_field : Field k := (Finite.isField_of_domain k).toField
  have h_charP : CharP k p :=
    (CharP.charP_iff_prime_eq_zero out).mpr (Quotient.eq_zero_iff_mem.mpr hp)
  -- `V` is locally everything in `Y` and is built from pieces étale over tori.
  obtain ⟨V, hV⟩ := hY_charted.exists_isCharting
  -- Choose `x` with `x ^ (M + 1)` dividing the image of `𝔭` and `N` with `p ∣ x ^ N`. By `hM`
  -- the given relation then holds modulo `(p, x)` near every closed point of a test.
  obtain ⟨M, hM⟩ := exists_cancels_frobPow_locally m a u 𝔭 hp
    (by simpa [← h𝔭, comap_apply_lt_one_iff] using h_cong)
  obtain ⟨x, N, hN, hx_dvd⟩ := exists_dvd_pow_and_pow_dvd σ 𝔭 le_rfl M
  -- An `Ainf`-algebra structure on `Amax` for which `integersToPdQuotient` kills `x`, hence `σ 𝔭`.
  -- So `integersToPdQuotient` induces a map `k → Amax ⧸ pdIdeal Amax`, with exactly one lift
  -- `g : W(k) → Amax`.
  obtain ⟨hP, _, h_smul, hx_zero⟩ := exists_crysPeriodAlgebra hN
  have h_ker (r : R) (hr : r ∈ 𝔭) : integersToPdQuotient.comp σ r = 0 := by
    simpa [hx_zero] using map_dvd integersToPdQuotient (hx_dvd r hr)
  let ℓ : k →+* Amax ⧸ pdIdeal Amax := Ideal.Quotient.lift 𝔭 (integersToPdQuotient.comp σ) h_ker
  obtain ⟨g, hg, hg_unique⟩ := hP.existsUnique_witt_lift (cast_eq_zero k p) ℓ
  algebraize [g]
  -- `g` agrees with `integersToPdQuotient` on the Teichmüller lifts of the image of `R`.
  have hr (z : R) : pdQuotientMk Amax (g (teichmuller p (⟦z⟧ : k))) = integersToPdQuotient (σ z) :=
    hg _
  -- The period maps `J` to the cohomology on `p`-adic tests with coefficients `Ψ`: natural in the
  -- scheme, compatible with twists, and bijective on proper charted schemes.
  let Ψ : AbFunctor PadicTest := periodCoeff (p := p)
  choose J hJ using fun n : ℕ ↦ exists_period_map hσ Bmax (.refl _) n hj hP.toIsPeriodRingPair
  -- `Ψ` has Zariski descent, so `V` is dense and `J` followed by restriction to `V` is bijective.
  have h_zar : HasZariskiDescent _ Ψ := (hasPartitions_periodAlg (S := Amax) Bmax
    (.refl _)).hasZariskiDescent (𝟙 _) (by simp) (·.isTest.isComparableRing)
  let V' := V.whisker (algFunctor ⋙ restrictAlg R OC)
  have hV_dense : IsCohomDense Ψ V' := h_zar (hV.1.whisker _)
  let periodEquiv (n : ℕ) :
      Bmax ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ ≃ₗ[Bmax] H (freeAb.obj V'.toFunctor) Ψ n :=
    .ofBijective (H.mapₗ .. ∘ₗ J n Y) ((hV_dense.isCohomEquiv n).comp ((hJ n).bijective Y))
  -- `pullFrob a ha z` is the pull-back of a crystalline class `z` along the reduction of points
  -- followed by `Frob ^ a` (`frobPowHom`); `C z` is the period with
  -- `periodEquiv n (C z) = pullFrob 0 _ z`.
  let pullFrob (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) :=
    crysComparison.pull (freeAbMap (toCrysPoints V (frobPowHom (algebraMap R k) hr a ha))) n
  choose C hC using fun z ↦ (periodEquiv n).surjective (pullFrob 0 pow_one z)
  -- The main step (`map_J_tensorAction_eq_pull`): `(a, toGp s)` together with `ρ s` sends `C z`
  -- to the preimage of `pullFrob a ha z`.
  have h_action (a : ℕ) (ha : ∀ z : k, z ^ p ^ a = z) s z :
      periodEquiv n (tensorAction Bmax ((.ofAdd a, toGp s) : FrobGal) (ρ s) (C z)) =
        pullFrob a ha z :=
    map_J_tensorAction_eq_pull hσ hj h_smul (algebraMap R k)
      (toRingHom_algebraMap_witt_eq hσ hj h_smul (algebraMap R k) Ideal.Quotient.mk_surjective ℓ
        (fun _ ↦ rfl) hg hg_unique) hr V n (hJ n) C hC a ha s z
  -- The classes `pullFrob 0 _ z` span, since `frobPowHom _ _ 0 _` is an isomorphism; so the
  -- periods `C z` span.
  have h_span : Submodule.span Bmax (.range C) = ⊤ := by
    have h_range : Submodule.span Bmax (.range (pullFrob 0 pow_one)) = ⊤ :=
      span_range_crysComparison_pull_eq_top V _
        (isoOfAppBijective _ (bijective_frobPowHom_zero_app (algebraMap R k) hr)).isIso_hom
        (isCompleteTorsionFree_wittVector k k) hV (irreducible p)
        (fun n ↦ .equiv (equivOfCompatibleSMul _ ℚ_[p] .. ≪≫ₗ periodEquiv n)) n
    -- `using!`: the groups of `pullFrob 0 _` and of `periodEquiv n` agree only after unfolding.
    simpa [← Submodule.map_eq_top_iff (e := periodEquiv n), Submodule.map_span, ← range_comp', hC]
      using! h_range
  -- The case `a = 0` of `h_action` says that every `s` fixes `C z`.
  have h_fixed {𝓕 : Filter _} z : C z ∈ fixedPeriods ρ Bmax 𝓕 :=
    .of_forall fun s ↦ (periodEquiv n).injective ((h_action 0 pow_one s z).trans (hC z).symm)
  have h_crys : IsCrystalline ρ :=
    eq_top_mono (Submodule.span_mono (range_subset_iff.mpr h_fixed)) h_span
  -- The relation on each period `C z` (`sum_linearFrob_apply_eq_zero`).
  exact ⟨h_crys, LinearMap.ext_on_range h_span fun z ↦
    sum_linearFrob_apply_eq_zero hσ hj (algebraMap R k) hr V n (hJ n) h_zar hV_dense C h_crys
      h_fixed h_action h_pow u a γ m hW x hx_zero (hM x N hN hx_dvd) z⟩

end New.Variety

end GrhPort2

-- Lib.Shimura.CongruenceRelation.EichlerShimura
section GrhPort3

/-!
# The congruence relation and the trivial action of inertia on ℓ-adic cohomology

The Eichler–Shimura argument: a relation between Frobenius twists of points in characteristic p
gives a relation between pull-backs and Galois action on ℓ-adic cohomology.

* `New.Variety.ellAdicCohom.ellAdicPull_frobEnd`: the absolute Frobenius acts trivially on
  cohomology.
* `New.Variety.ellAdicCohom.congruence_relation`: the congruence relation
  `New.Variety.CongruenceRelation` on points gives ∑ mᵢ uᵢ^* g^(−eᵢ) = 0 on Vⁿ(Y), for a Frobenius
  element g.
* `New.Variety.ellAdicCohom.galoisAction_eq_one_of_inertia`: inertia acts trivially (the case q = 1
  of the relation).

The idea: extend classes from Ω to the valuation ring A, then restrict to the special fibre.
`New.Variety.ellAdicCohom` is X ↦ Vⁿ(X) = ℚ_ℓ ⊗ Hⁿ(X_Ω, ℤ_ℓ), with the action
`New.Variety.ellAdicCohom.galoisAction` of Γ; `New.Variety.ellAdicPull` is the pull-back along a map
of free abelian functors (`freeAb` sends a functor to its pointwise free abelian group);
`New.Variety.IsCharted` is the hypothesis on Y that stands in for smoothness: it gives smooth base
change, so that pull-back from A to Ω is bijective on the cohomology of Y.

Notions from other files:
* `New.IsFrob`: σ stabilises the valuation subring A and σx ≡ x^q modulo the maximal ideal for all x
  in A; for q = 1 this is membership in the inertia group.
* `New.Variety.mapOnTests`: For a map u: X → Y of set-valued functors on rings, its restriction to a
  map of functors on test rings.
* `New.Variety.ellAdicCoeff`: The coefficient `ℤ_ℓ`: a test ring `A` goes to the Witt vectors of the
  ring of locally constant functions `Spec A → 𝔽_ℓ`.

## Relation to the literature

Known result: Smooth proper reduction gives unramified ℓ-adic cohomology, and Frobenius relations
pass to it. Here the base is the valuation ring of a place. Source: Stacks project, Tags 0GKD (SGA4
XVI 2.2) and 03SN (SGA5 XV); Deligne, Formes modulaires et représentations ℓ-adiques, Sém. Bourbaki
355 (1969).
-/

namespace New.Variety.ellAdicCohom

open CategoryTheory AlgebraicGeometry CommRingCat ellAdicPull Comparison

variable {ℓ : ℕ} [ThePrime ℓ]
  {R : CommRingCat} [Algebra R Ω]
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  {A : ClosurePlace} (hR : ∀ r : R, algebraMap R Ω r ∈ A) (hℓ : IsUnit (ℓ : A))
  {W Y : Over (Spec R)} [IsCharted Y R] [IsProper Y.hom]
  {n p f : ℕ} [Fact p.Prime] (hp : A.valuation p < 1)
  {U : PointFunctor} (hU_char : ∀ B : CommRingCat, U B → (p : B) = 0) (j : ℕ)

/-- For a functor U on rings with points only in rings where p = 0, the endomorphism sending x
in U(B) to its image under b ↦ b^(p^j). -/
def frobEnd : U ⟶ U where
  app B := ↾fun x ↦ U.map (ofHom (frobPow (hU_char B x) j)) x
  naturality := by
    intros
    ext
    dsimp
    simp_rw [← U.map_comp_apply]
    congr 3
    aesop

/-- The value of `New.Variety.ellAdicCohom.frobEnd` at a point x ∈ U(B): the image of x under the
ring map b ↦ b^(p^j) of B. -/
lemma frobEnd_app (hU_char : ∀ B : CommRingCat, U B → (p : B) = 0) (j : ℕ) (B : CommRingCat)
    (x : U B) :
    (frobEnd hU_char j).app B x = U.map (ofHom (frobPow (hU_char B x) j)) x :=
  rfl

/-- The absolute Frobenius acts trivially on ℓ-adic cohomology. Let p = 0 in every ring B in which
U has a point (`hU_char`). Then the endomorphism `New.Variety.ellAdicCohom.frobEnd` of U, which
moves a point x ∈ U(B) along the ring map b ↦ b^(p^j) of B, pulls back to the identity of
ℚ_ℓ ⊗ Hⁿ(U, ℤ_ℓ). -/
lemma ellAdicPull_frobEnd (hU_char : ∀ B : CommRingCat, U B → (p : B) = 0) (j : ℕ) :
    ellAdicPull n (freeAb.map (mapOnTests (frobEnd hU_char j))) = 1 := by
  ext x
  refine congrArg (1 ⊗ₜ ·) ?_
  -- Frobenius as an endomorphism `η` of the functor `(A, x) ↦ A` on the category of points of `U`
  let η : elementsProj (testIncl ⋙ U) ⟶ elementsProj (testIncl ⋙ U) :=
    { app A := ⟨ofHom (frobPow (hU_char _ A.val) j)⟩
      naturality _ _ _ := by
        ext
        exact (map_pow ..).symm }
  -- it acts trivially on the coefficients, since it fixes every prime ideal
  have h_coef : Functor.whiskerRight η (ellAdicCoeff (ℓ := ℓ)) ≫ 𝟙 _ = 𝟙 _ := by
    ext A ⟨⟨y⟩⟩
    -- the coefficients at `A` are functions on `Spec A`, moved along `comap` of `η`
    congrm ⟨WittVector.mk ℓ (fun i ↦ ⟨_ ∘ ?_, _⟩)⟩
    show PrimeSpectrum.comap (Hom.hom (testIncl.map (η.app A))) = fun q ↦ q
    ext q
    simp [η, q.isPrime.pow_mem_iff_mem, NeZero.pos]
  -- pulling back to the category of points along the tautological point is injective
  refine (hasUniversalPoints_elements.isBijective n).injective ?_
  -- `frobEnd` moves the tautological point as `η` does
  have h_square : 𝟙 (freeAb.obj (onePointFunctor (testIncl ⋙ U).Elements)) ≫
      freeAbMap tautologicalSection ≫ Functor.whiskerRight η (freeAb.obj (testIncl ⋙ U)) =
        freeAbMap tautologicalSection ≫ (restrict (elementsProj (testIncl ⋙ U))
          ellAdicCoeff).functor.whiskerLeft (freeAb.map (mapOnTests (frobEnd hU_char j))) :=
    rfl
  calc
    _ = (Comparison.restrict (elementsProj _) ellAdicCoeff).pull
      (freeAbMap tautologicalSection ≫ Functor.whiskerRight η _) n x :=
      (map_pull_eq_pull_map h_square n x).symm.trans (H.map_id _)
    -- `η` can be moved from the point to the coefficients, where it is trivial
    _ = pull ⟨_, Functor.whiskerRight η ellAdicCoeff ≫ 𝟙 _⟩ (freeAbMap tautologicalSection) n x :=
      (DFunLike.congr_fun (pull_whiskerRight η ..) x).symm
    _ = _ := congrArg (fun c ↦ pull ⟨_, c⟩ (freeAbMap tautologicalSection) n x) h_coef

include hR hℓ hp

/-- The Eichler–Shimura relation. Let A ⊂ Ω (an algebraic closure of ℚ) be a valuation ring
containing the image of R (`hR`), with p in its maximal ideal (`hp`) and ℓ a unit (`hℓ`); let Γ act
on Ω by R-algebra automorphisms, and let g ∈ Γ be a Frobenius for p^f at A, i.e. g stabilises A and
acts as x ↦ x^(p^f) modulo its maximal ideal. Let W, Y be proper over R with Y charted over R
(`New.Variety.IsCharted`); if uᵢ : W → Y satisfy ∑ mᵢ [Frob_(p^(f eᵢ)) uᵢ(w)] = 0 (in the sense of
`Cancels`; Frob_q composes a k-point with Spec of the map x ↦ x^q of k) at the field points w of W
of characteristic p killing the preimage in R of A's maximal ideal
(`New.Variety.CongruenceRelation`), then ∑ mᵢ uᵢ^*(g^(−eᵢ) x) = 0 for every x in Vⁿ(Y) = ℚ_ℓ ⊗ Hⁿ(Y
×_R Ω, ℤ_ℓ), with Γ acting through Ω. -/
lemma congruence_relation [IsProper W.hom] {g : Γ} (hg : IsFrob A (p ^ f) g) {I : Type} [Fintype I]
    (u : I → (W ⟶ Y)) (e : I → ℕ) (m : I → ℤ)
    (h_cong : CongruenceRelation m (algebraMap R Ω ⁻¹' A.nonunits) p (fun i : I ↦ e i * f) u)
    (x : (ellAdicCohom R Ω n).obj (Opposite.op Y)) :
    ∑ i : I,
      m i • (ellAdicCohom R Ω n).map (u i).op (galoisAction R Ω Γ Y n (g⁻¹ ^ e i) x) = 0 := by
  -- Lift `x` to a class `y` over the valuation ring `A`, restrict to the special fibre `U₀`, where
  -- `g⁻¹ ^ e i` is undone by Frobenius, and use the relation at geometric points of `U₀`.
  algebraize [RingHom.codRestrict _ A hR]
  -- smooth base change: pull-back from `A` to `Ω` is bijective on the cohomology of `Y`
  obtain ⟨y, rfl⟩ := (isTestCohomEquiv_baseChangeTransition hp hℓ
    Y).bijective_ellAdicPull.surjective x
  -- `σ i` is `g⁻¹ ^ e i` on `A`, and `μ i` sends `(x, ω)` to `(u i x, ω ∘ σ i)`
  let σ (i : I) : A →+* A := (MulSemiringAction.toRingHom ..).restrict A A fun a ↦
    (mem_decompGroup_iff.mp (pow_mem (inv_mem hg.left) (e i)) a).mpr
  -- `σ i` fixes the image of `R`
  have h_σ_alg (i : I) : ofHom (algebraMap R A) ≫ ofHom (σ i) = ofHom (algebraMap R A) :=
    CommRingCat.hom_ext <| RingHom.ext fun r ↦ Subtype.ext <| smul_algebraMap _ r
  let μ (i : I) : geomPoints R A W ⟶ geomPoints R A Y :=
    (geomPoints R A).map (u i) ≫ baseChangeTransition _ (ofHom (σ i)) (h_σ_alg i)
  -- it suffices that the sum vanishes over `A`, before passing to `Ω`
  suffices h_sum : ∑ i, m i • ellAdicPull n (freeAb.map (mapOnTests (μ i))) y = 0 by
    let toA :
        testIncl ⋙ baseChangeOf (pointsToBase W.hom) (ofHom (algebraMap R A) ≫ ofHom A.subtype) ⟶
          testIncl ⋙ geomPoints R A W :=
      mapOnTests (Y := geomPoints R A W) (baseChangeTransition _ (ofHom A.subtype) rfl)
    -- each term is the pull-back along `toA` of the matching term over `A`; `erw`, since the
    -- terms match these lemmas only up to unfolding definitions
    conv_lhs =>
      enter [2, i]
      erw [comp, ← freeAb.map_comp, comp, ← freeAb.map_comp, freeAb.map_comp toA (mapOnTests (μ i)),
        ← comp, ← map_zsmul]
    erw [← map_sum, h_sum, map_zero]
    rfl
  -- the special fibre: the points that kill the maximal ideal of `A`; they have characteristic `p`
  let s₀ : geomPoints R A W ⟶ reprBy (of A) :=
    fibreProd.snd (pointsToBase W.hom) (reprMap (ofHom (algebraMap R A)))
  let U₀ : Subfunctor (geomPoints R A W) := zeroPoints s₀ {a : A | A.valuation a < 1}
  have h_char (B : CommRingCat) (x : U₀.toFunctor.obj B) : (p : B) = 0 := by
    simpa using x.property p hp
  -- restriction to `U₀` is injective by proper base change
  have h_res : IsCohomEquiv (locConstCoeff ⟨ZMod ℓ⟩) (freeAb.map (mapOnTests U₀.ι)) := by
    have h_max : (IsLocalRing.maximalIdeal A : Set A) = {a : A | A.valuation a < 1} :=
      Set.ext A.valuation_lt_one_iff
    unfold U₀
    rw [← h_max]
    exact ((isProperOver_pointsToBase _).baseChange _).proper_base_change hℓ
  refine h_res.bijective_ellAdicPull.injective ?_
  -- `F i` is `μ i` after the Frobenius of exponent `p ^ (e i * f)` on `U₀`, which acts trivially
  let F (i : I) : U₀.toFunctor ⟶ geomPoints R A Y := frobEnd h_char (e i * f) ≫ U₀.ι ≫ μ i
  trans ellAdicPull n (∑ i, m i • freeAb.map (mapOnTests (F i))) y
  · simp [F, ← comp, ellAdicPull_frobEnd]
  · -- the sum vanishes on the locus where the points `F i x` cancel; it is enough that this locus
    -- is dense
    suffices h_dense : IsCohomDense (locConstCoeff ⟨ZMod ℓ⟩)
      (relationLocus m fun i ↦ mapOnTests (F i)) by
      refine h_dense.isCohomEquiv.bijective_ellAdicPull.injective ((comp ..).trans ?_)
      simp [relationLocus_sum_eq_zero]
    -- by properness it is enough to treat points `x` at which the `F i` coincide whenever they do
    -- at some geometric point `z` (`h_coinc`)
    refine ((isProperOver_pointsToBase _).baseChange _).isCohomDense_of_coincidences F
      fun {k} hk_field hk_closed z B x h_coinc ↦ ?_
    -- at `z = (w, ω)`, with `w` the `W`-component `z.val.val.fst`:
    -- `ω a = ω (σ i a) ^ p ^ (e i * f)`, as `g` is a Frobenius
    let ω : of A ⟶ of k := baseRingMap s₀ z.val
    have h_frob (i : I) (a : A) : ω a = ω (σ i a) ^ p ^ (e i * f) := by
      have h_val : A.valuation ((a : Ω) - (σ i a : Ω) ^ (p ^ f) ^ e i) < 1 := by
        simpa [σ] using (hg.pow (e i)).right (σ i a) (by simp)
      have h_zero : ω (a - σ i a ^ (p ^ f) ^ e i) = 0 := z.property _ <| by
        show A.valuation ((a : Ω) - ((σ i a ^ (p ^ f) ^ e i : A) : Ω)) < 1
        simpa using h_val
      simpa [sub_eq_zero, ← pow_mul'] using h_zero
    -- so `F i z = (Frob (u i w), ω)`, and these points cancel by the congruence relation
    have hk_char : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (h_char _ z)
    have h_cancel : Cancels m fun i ↦
        Spec.map (ofHom (iterateFrobenius k p (e i * f))) ≫ z.val.val.fst.down ≫ (u i).left :=
      h_cong k _ fun r hr ↦
        (congrArg (fun t ↦ t.down.hom r) z.val.property).trans (z.property _ hr)
    refine h_cancel.mono fun i i' hij ↦
      h_coinc i i' (baseChangeOf.ext (congrArg ULift.up hij) fun a ↦ ?_)
    -- the ring map of `F i z` is `ω ∘ σ i` followed by the Frobenius of exponent `p ^ (e i * f)`
    show ω (σ i a) ^ p ^ (e i * f) = ω (σ i' a) ^ p ^ (e i' * f)
    rw [← h_frob i, ← h_frob i']

/-- Inertia acts trivially. Let Ω be an algebraic closure of ℚ and an R-algebra, A ⊂ Ω a valuation
ring that contains the image of R (`hR`), with a prime p in its maximal ideal (`hp`) and ℓ a unit
(`hℓ`). For Y proper over R and as in `New.Variety.IsCharted`, the inertia group of A acts
trivially on Vⁿ(Y). -/
lemma galoisAction_eq_one_of_inertia {g : Γ} (hg : g ∈ inertiaGroup Γ A) :
    galoisAction R Ω Γ Y n g = 1 := by
  ext x
  -- apply `congruence_relation` to `g⁻¹`, a Frobenius for `p ^ 0`: the relation on points reads
  -- `-[y] + [y] = 0`
  have h_cong : CongruenceRelation ![-1, 1] (algebraMap R Ω ⁻¹' A.nonunits) p
      (fun i : Fin 2 ↦ i * 0) ![𝟙 Y, 𝟙 Y] := by simp [CongruenceRelation, Cancels]
  simpa [neg_add_eq_iff_eq_add] using
    congruence_relation hR hℓ hp (f := 0) (inv_mem hg) ![𝟙 Y, 𝟙 Y] Fin.val ![-1, 1] h_cong x

end New.Variety.ellAdicCohom

end GrhPort3

-- Lib.General.Combinatorics
section GrhPort4

/-!
# The q-binomial theorem, fibre sums, and Schur polynomials in the coefficients

The q-binomial theorem is proved as a sum over the subspaces of a vector space over a field with `q`
elements. There is a lemma on grouping a finite sum by the fibres of a map. Schur polynomials are
defined without division, as integer polynomials in the coefficients of a monic polynomial; `s_l(r)`
denotes the Schur polynomial with exponent tuple `l`, evaluated at a tuple of roots `r`. Three
algebraic facts serve to extract values of Schur polynomials from vanishing linear forms.

## Main definitions and results

* `New.q_binomial_submodule`: the sum of `New.heckePolyCoeff X U` over the subspaces `U` of `W` is
  `New.SiegelWeil.qPochhammer q (dim W) X`.
* `New.Variety.genericSchur`, `New.Variety.rootCoeffEval`: the Schur polynomial in the coefficients,
  and evaluation at the coefficients of the monic polynomial with a given multiset of roots.
* `New.Variety.rootCoeffEval_genericSchur_mul_det`: the value times the Vandermonde determinant is
  `det (r i ^ l j)`.
* `New.Variety.sum_lagrange_smul_rootCoeffEval`: for distinct elements r₁, …, r_a of a field,
  summing s_l(r₁, …, X rᵢ, …) against the Lagrange factors ∏_{k ≠ i} (X rᵢ − r_k)/(rᵢ − r_k)
  gives s_l(r)·∑ⱼ X^(l j).
* `New.Variety.map_prod_rootCoeffEval_eq_zero`: a linear form that kills the families
  j ↦ ∏_{i, σ} ∏_{t ∈ x(j, σ)} (1 − c(i, σ)(α) t) for all α, with the c(i, σ) algebraically
  independent, kills the products over σ of polynomials of bounded degree in the coefficients of
  ∏_{t ∈ x(j, σ)} (X − t).

## Relation to the literature

Known results: the q-binomial theorem, counted over the subspaces of a finite vector space, and the
bialternant formula for Schur polynomials.
-/

/-! ## The q-binomial theorem over the subspaces of a finite vector space -/

section QBinomial

open Finset Module Submodule

-- Finite types of vectors and of subspaces are summed over through `Fintype.ofFinite`.
attribute [local instance low] Fintype.ofFinite

/-- The product of `1 - q ^ l * X` over `0 ≤ l < m`. For `q` the norm of a split place, it is the
Hecke polynomial of the trivial representation in rank `m`. -/
@[simp]
noncomputable abbrev New.SiegelWeil.qPochhammer (q m : ℕ) (X : ℂ) : ℂ :=
  ∏ l ∈ range m, (1 - (q : ℂ) ^ l * X)

/-- The number `(-X) ^ d * q ^ (d choose 2)` attached to a subspace `U` of `k^n` of dimension `d`,
where `q` is the number of elements of `k`. -/
noncomputable abbrev New.heckePolyCoeff {n k : Type*} [Field k] (X : ℂ) (U : Submodule k (n → k)) :
    ℂ :=
  (-X) ^ finrank k U * (Nat.card k : ℂ) ^ (finrank k U).choose 2

/-- If `W` covers `H` in the lattice of subspaces, then a subspace `U ≤ W` is spanned by `U ⊓ H` and
any vector of `U` outside `H`. -/
lemma New.inf_sup_span_singleton_of_covBy {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {H W U : Submodule k V} (hHW : H ⋖ W) (hU : U ≤ W) {v : V} (hv : v ∈ U) (hvH : v ∉ H) :
    U ⊓ H ⊔ k ∙ v = U := by
  have span_le : k ∙ v ≤ U := by simpa
  have lt_sup : H < H ⊔ k ∙ v := left_lt_sup.2 (by simpa)
  have sup_eq : H ⊔ k ∙ v = W :=
    (hHW.eq_or_eq lt_sup.le (sup_le hHW.le (span_le.trans hU))).resolve_left lt_sup.ne'
  rw [inf_sup_assoc_of_le _ span_le, sup_eq, inf_of_le_left hU]

/-- If `W` covers `H` in the lattice of subspaces, then `U ⊓ H` has codimension one in every
subspace `U ≤ W` that is not contained in `H`. -/
lemma New.finrank_eq_finrank_inf_add_one_of_covBy {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {H W U : Submodule k V} (hHW : H ⋖ W) (hU : U ≤ W)
    (hUH : ¬U ≤ H) : finrank k U = finrank k ↥(U ⊓ H) + 1 := by
  obtain ⟨v, hv, hvH⟩ : ∃ v ∈ U, v ∉ H := Set.not_subset.1 hUH
  rw [← finrank_sup_span_singleton (show v ∉ U ⊓ H by simp [hvH]),
    inf_sup_span_singleton_of_covBy hHW hU hv hvH]

open scoped Classical in
/-- If `W` covers `H` and `v` is a vector of `W` outside `H`, then `U ↦ U ⊓ H` is a bijection from
the subspaces `U ≤ W` containing `v` onto the subspaces of `H`; stated for sums of a function. -/
lemma New.sum_inf_eq_sum_of_covBy {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Fintype (Submodule k V)] {H W : Submodule k V} (hHW : H ⋖ W) {v : V} (hvW : v ∈ W)
    (hvH : v ∉ H) (f : Submodule k V → ℂ) :
    ∑ U : Submodule k V with v ∈ U ∧ U ≤ W, f (U ⊓ H) = ∑ U : Submodule k V with U ≤ H, f U := by
  refine sum_nbij' (fun U ↦ U ⊓ H) (fun U ↦ U ⊔ k ∙ v) ?_ ?_ ?_ ?_ fun U _ ↦ rfl
  · simp
  · simp +contextual [hvW, hHW.le.trans', mem_sup_right]
  · simp +contextual [inf_sup_span_singleton_of_covBy hHW, hvH]
  · simp +contextual [sup_inf_assoc_of_le, (disjoint_span_singleton_of_notMem hvH).symm.eq_bot]

open scoped Classical in
/-- The q-binomial theorem for subspaces: for a subspace `W` of `k^n`, with `n` finite and `k` a
field with `q` elements, and for `X : ℂ`, the sum of `(-X) ^ dim U * q ^ (dim U choose 2)`
(`heckePolyCoeff X U`) over the subspaces `U ≤ W` is `∏ l < dim W, (1 - q ^ l * X)`
(`SiegelWeil.qPochhammer q (dim W) X`).

A variant of the finite q-binomial theorem as in Macdonald, with a sum over subspaces in place of
Gaussian binomial coefficients. -/
lemma New.q_binomial_submodule (n k : Type*) [Finite n] [Field k] [Finite k]
    (W : Submodule k (n → k)) (X : ℂ) :
    ∑ U : Submodule k (n → k) with U ≤ W, heckePolyCoeff X U =
      SiegelWeil.qPochhammer (Nat.card k) (finrank k W) X := by
  -- Induction along a chain of hyperplanes H ⋖ W. A subspace U ≤ W not contained in H is
  -- (U ⊓ H) ⊔ k v for every v in U outside H; count such pairs (U, v) in two ways.
  let q : ℂ := Nat.card k
  have q_ne : q - 1 ≠ 0 := by simp [q, sub_eq_zero, Fintype.one_lt_card.ne']
  let : LocallyFiniteOrder (Submodule k (n → k)) := Fintype.toLocallyFiniteOrder
  induction le_iff_reflTransGen_covBy.1 (OrderBot.bot_le W) with
  | refl => simp [filter_eq', heckePolyCoeff]
  | @tail H W _ hHW ih =>
    -- The vectors of U outside H number q ^ (d + 1) - q ^ d, where d is the rank of U ⊓ H.
    let outsideH (U : Submodule k (n → k)) : Finset (n → k) := Set.toFinset (U \ ↑(U ⊓ H))
    have card_eq (U : Submodule k (n → k)) :
        (#(U : Set (n → k)).toFinset : ℂ) = q ^ finrank k U := by
      simp [q, card_eq_pow_finrank (K := k) (V := U)]
    have card_outsideH {U : Submodule k (n → k)} (hU : U ≤ W) (hUH : ¬U ≤ H) :
        (#(outsideH U) : ℂ) = q ^ finrank k ↥(U ⊓ H) * (q - 1) := by
      simp only [outsideH]
      rw [Set.toFinset_sdiff, cast_card_sdiff (Set.toFinset_mono (SetLike.coe_mono inf_le_left)),
        card_eq, card_eq, finrank_eq_finrank_inf_add_one_of_covBy hHW hU hUH]
      ring
    -- The coefficient of U is -X q ^ d times that of U ⊓ H; spread it evenly over these vectors.
    let weight : ℂ := -X / (q - 1)
    let notInH : Finset (Submodule k (n → k)) := univ.filter (· ≤ W) \ univ.filter (· ≤ H)
    have coeff_eq_sum (U : Submodule k (n → k)) (hU : U ∈ notInH) :
        heckePolyCoeff X U = ∑ v ∈ outsideH U, weight * heckePolyCoeff X (U ⊓ H) := by
      have ⟨hUW, hUH⟩ : U ≤ W ∧ ¬U ≤ H := by simpa [notInH] using hU
      rw [sum_const, nsmul_eq_mul, card_outsideH hUW hUH, heckePolyCoeff, heckePolyCoeff,
        finrank_eq_finrank_inf_add_one_of_covBy hHW hUW hUH, Nat.choose_succ_succ',
        Nat.choose_one_right]
      simp only [weight, q] at q_ne ⊢
      field
    -- For fixed v, the map U ↦ U ⊓ H is a bijection from the U ≤ W containing v onto the U ≤ H.
    have sum_fibre (v : n → k) (hv : v ∈ outsideH W) :
        ∑ U with v ∈ U ∧ U ≤ W, weight * heckePolyCoeff X (U ⊓ H) =
          weight * ∑ U with U ≤ H, heckePolyCoeff X U := by
      obtain ⟨hvW, hvH⟩ : v ∈ W ∧ v ∉ H := by simp_all [outsideH]
      rw [← mul_sum, sum_inf_eq_sum_of_covBy hHW hvW hvH]
    have mem_pairs_iff (U : Submodule k (n → k)) (v : n → k) : U ∈ notInH ∧ v ∈ outsideH U ↔
        U ∈ univ.filter (fun U ↦ v ∈ U ∧ U ≤ W) ∧ v ∈ outsideH W := by
      grind [IsConcreteLE.le_iff, Submodule.mem_inf, SetLike.mem_coe]
    calc ∑ U with U ≤ W, heckePolyCoeff X U
      _ = ∑ v ∈ outsideH W, ∑ U with v ∈ U ∧ U ≤ W, weight * heckePolyCoeff X (U ⊓ H) +
          ∑ U with U ≤ H, heckePolyCoeff X U := by
        rw [← sum_comm' mem_pairs_iff, ← sum_congr rfl coeff_eq_sum,
          sum_sdiff (monotone_filter_right univ fun U _ hU ↦ hU.trans hHW.le)]
      _ = (1 - q ^ finrank k H * X) * ∑ U with U ≤ H, heckePolyCoeff X U := by
        rw [sum_congr rfl sum_fibre, sum_const, nsmul_eq_mul, card_outsideH le_rfl hHW.lt.not_ge,
          inf_of_le_right hHW.le]
        simp only [weight]
        field
      _ = SiegelWeil.qPochhammer (Nat.card k) (finrank k W) X := by
        rw [finrank_eq_finrank_inf_add_one_of_covBy hHW le_rfl hHW.lt.not_ge,
          inf_of_le_right hHW.le, ih, mul_comm, SiegelWeil.qPochhammer, SiegelWeil.qPochhammer,
          prod_range_succ]

end QBinomial

/-! ## Sums over an image grouped by fibres -/

/-- Let `S` be a finite set and `ψ` a map. If for `t ∈ S` the value `F (ψ t)` divided by the size of
the fibre of `ψ` in `S` through `t` is `G t / D`, and `G` has sum zero over `S`, then `F` has sum
zero over `ψ '' S`. -/
lemma New.Variety.finsum_image_eq_zero_of_fibers {T C : Type*} {S : Set T} (hS : S.Finite)
    (ψ : T → C) {G : T → ℂ} {F : C → ℂ} {D : ℂ} (h_sum : ∑ᶠ t ∈ S, G t = 0)
    (h_ratio : ∀ t ∈ S, F (ψ t) / Nat.card {s ∈ S | ψ s = ψ t} = G t / D) :
    ∑ᶠ c ∈ ψ '' S, F c = 0 := by
  classical
  -- Group the sum `∑ G t / D` over `S` by the fibres of `ψ`: the fibre over `c` contributes `F c`.
  lift S to Finset T using hS
  rw_mod_cast [finsum_mem_finset_eq_sum] at h_sum ⊢
  have fibre (t : T) (ht : t ∈ S) : F (ψ t) = ∑ s ∈ S with ψ s = ψ t, G s / D := by
    -- By `h_ratio` the summand is constant on the fibre.
    have const : ∀ s ∈ {s ∈ S | ψ s = ψ t}, G s / D = F (ψ t) / {s ∈ S | ψ s = ψ t}.card := by
      simp +contextual [← h_ratio, ← Set.ncard_ofPred, ← Finset.coe_filter]
    rw [Finset.sum_eq_card_nsmul const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨t, by simp [ht]⟩))]
  rw [S.sum_image' (fun s ↦ G s / D) fibre, ← S.sum_div, h_sum, zero_div]

/-!
## Schur polynomials in the coefficients of a monic polynomial

A Schur polynomial in `a` variables is symmetric, so it is an integer polynomial in the coefficients
of `∏ (X - r i)`. Here it is defined in that form, without division, for any tuple of exponents
`l : Fin a → ℕ` (classically `l j` is a part of a partition plus `j`).
-/

section SchurPolynomial

open Matrix Polynomial Finset Fin Lagrange

namespace New.Variety

variable {a : ℕ} (l : Fin a → ℕ) {R S : Type} [CommRing R] [CommRing S]
  (r : Fin a → R) (s : Multiset R)

/-- For exponents `l : Fin a → ℕ`, the determinant of the matrix of coefficients of the remainders
of the `X ^ l j` modulo `freeMonic ℤ a`, the generic monic polynomial of degree `a`. It is an
integer polynomial in the `a` generic coefficients. -/
noncomputable def genericSchur : MvPolynomial (Fin a) ℤ :=
  (of fun k j : Fin a ↦ (X ^ l j %ₘ freeMonic ℤ a).coeff k.val).det

/-- Evaluation of an integer polynomial in `a` variables at the coefficients of degree less than `a`
of `∏ (X - t)`, with `t` running over the multiset `s`. Applied to `genericSchur l`, with `s` of
size `a`, it gives the value of the Schur polynomial at the roots. -/
noncomputable def rootCoeffEval : MvPolynomial (Fin a) ℤ →ₐ[ℤ] R :=
  MvPolynomial.aeval (R := ℤ) fun i : Fin a ↦ (s.map fun t : R ↦ X - C t).prod.coeff i

/-- `rootCoeffEval s`, evaluation at the coefficients of `∏ t ∈ s, (X - t)`, commutes with a ring
homomorphism `f`, applied to the roots. -/
lemma rootCoeffEval_map (f : R →+* S) (q : MvPolynomial (Fin a) ℤ) :
    rootCoeffEval (a := a) (s.map f) q = f (rootCoeffEval s q) := by
  rw [rootCoeffEval, rootCoeffEval, MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom,
    RingHom.ext_int (f.comp (algebraMap ℤ R)) (algebraMap ℤ S)]
  simp [← coeff_map, Polynomial.map_multiset_prod]

/-- The bialternant formula over a domain `R`: the Schur polynomial `genericSchur l`, evaluated at
the coefficients of `∏ (X - r i)`, times the Vandermonde determinant of `r` is the generalised
Vandermonde determinant `det (r i ^ l j)`. -/
lemma rootCoeffEval_genericSchur_mul_det [IsDomain R] :
    rootCoeffEval (univ.val.map r) (genericSchur l) * (vandermonde r).det =
      (of fun i j : Fin a ↦ r i ^ l j).det := by
  -- `φ` specialises the generic monic polynomial `freeMonic ℤ a` to `∏ (X - r k)`, which
  -- vanishes at `r i`; so the remainder of `X ^ l j` takes the value `r i ^ l j` there.
  let p : MonicDegreeEq R a := .mk (nodal univ r) nodal_monic (by simp)
  let φ : MvPolynomial (Fin a) ℤ →ₐ[ℤ] R := (MvPolynomial.mapEquivMonic ℤ R a).symm p
  have hφ : (freeMonic ℤ a).map φ = nodal univ r :=
    congrArg Subtype.val ((MvPolynomial.mapEquivMonic ℤ R a).apply_symm_apply p)
  have hφ_eq : rootCoeffEval (univ.val.map r) = φ := MvPolynomial.algHom_ext fun k ↦ by
    simp [rootCoeffEval, φ, p, MvPolynomial.mapEquivMonic, nodal, ← Fin.prod_ofFn,
      Function.comp_def]
  have h_rem (i j : Fin a) : (X ^ l j %ₘ freeMonic ℤ a).eval₂ φ (r i) = r i ^ l j := by
    rw [eval₂_modByMonic_eq_self_of_root (by simp [eval₂_eq_eval_map, hφ, eval_nodal_at_node]),
      eval₂_X_pow]
  -- Expanding this value in powers of `r i`: the Vandermonde matrix times the matrix of
  -- coefficients of the remainders has entries `r i ^ l j`.
  have h_mul : vandermonde r *
      φ.mapMatrix (of fun k j : Fin a ↦ (X ^ l j %ₘ freeMonic ℤ a).coeff k.val) =
        of fun i j : Fin a ↦ r i ^ l j := by
    ext i j
    rw [of_apply, ← h_rem i j]
    conv_rhs => rw [← sum_modByMonic_coeff (monic_freeMonic ℤ a) (degree_freeMonic ℤ a).le]
    simp [Matrix.mul_apply, vandermonde, mul_comm, eval₂_finsetSum]
  rw [hφ_eq, genericSchur, mul_comm, AlgHom.map_det, ← det_mul, h_mul]

end New.Variety

end SchurPolynomial

/-! ## Extracting Schur polynomials from vanishing linear forms -/

section SchurExtraction

open NumberField Matrix Submodule Polynomial Finset Lagrange Multiset Set SetLike Fintype

namespace New.Variety

variable {a : ℕ} {ι S K R : Type _} [Fintype S] [Field K] [CommRing R] [Algebra K R]

/-- Lagrange interpolation of `X ^ j`, for `j < a`, at distinct nodes `r₁, …, r_a`, evaluated at a
polynomial `t`. -/
lemma sum_aeval_lagrange_basis_mul_C_pow (r : Fin a ↪ K) (t : K[X]) (j : Fin a) :
    ∑ k : Fin a, aeval t (Lagrange.basis Finset.univ r k) * C (r k) ^ j.val = t ^ j.val := by
  have h_pow : (X : K[X]) ^ j.val = ∑ k, Lagrange.basis univ r k * C (r k) ^ j.val := by
    simpa [mul_comm] using eq_interpolate (f := X ^ j.val) (s := univ) r.injective.injOn (by simp)
  simpa using congrArg (aeval t) h_pow.symm

/-- For distinct `r₁, …, r_a` in a field `K` and exponents `l : Fin a → ℕ`, the identity `∑ᵢ
∏_{k ≠ i} (X rᵢ - r_k) / (rᵢ - r_k) · s_l(r₁, …, X rᵢ, …, r_a) = s_l(r) · ∑ⱼ X ^ l j` holds in
`K[X]`. Here `s_l(r)` is `genericSchur l` evaluated by `rootCoeffEval` at the coefficients of
`∏ (T - r_k)`. This is the determinant of the coefficients of the remainders of the `X ^ l j` modulo
that product, so the exponents `l j` play the role of the alternant exponents `λ_j + a - j` of a
Schur polynomial, not of a partition `λ`. -/
lemma sum_lagrange_smul_rootCoeffEval (l : Fin a → ℕ) (r : Fin a ↪ K) :
    ∑ i : Fin a, aeval (X * C (r i)) (Lagrange.basis Finset.univ r i) •
        rootCoeffEval (univ.val.map fun k : Fin a ↦ (if k = i then X else 1) * C (r k))
          (genericSchur l) =
      C (rootCoeffEval (univ.val.map r) (genericSchur l)) * ∑ j : Fin a, X ^ l j := by
  -- Multiply by the Vandermonde determinant of `r` and use the bialternant formula.
  refine mul_right_cancel₀ (b := (vandermonde (C ∘ r)).det)
    (det_vandermonde_ne_zero_iff.2 (C_injective.comp r.injective)) ?_
  -- The image of the bialternant formula under `C`.
  have h_schur : C (rootCoeffEval (univ.val.map r) (genericSchur l)) * (vandermonde (C ∘ r)).det =
      (of fun k j : Fin a ↦ C (r k) ^ l j).det := by
    simpa [← rootCoeffEval_map, Function.comp_def] using
      rootCoeffEval_genericSchur_mul_det l (C ∘ r)
  -- By Lagrange interpolation, the row of `X * r i` is the combination of the rows of the `r k`
  -- with coefficients `basis k (X * r i)`; only `k = i` counts in the determinant.
  have replace_row (i : Fin a) :
      aeval (X * C (r i)) (Lagrange.basis univ r i) • (vandermonde (C ∘ r)).det =
        (vandermonde fun k ↦ (if k = i then X else 1) * C (r k)).det := by
    rw [← det_updateRow_sum _ i fun k ↦ aeval (X * C (r i)) (Lagrange.basis univ r k)]
    congr 1
    ext k j : 1
    by_cases hk : k = i <;> simp [hk, sum_aeval_lagrange_basis_mul_C_pow, Finset.sum_apply]
  -- So each term on the left becomes a generalised Vandermonde determinant with one row changed.
  have h_left (i : Fin a) : aeval (X * C (r i)) (Lagrange.basis univ r i) •
      rootCoeffEval (univ.val.map fun k : Fin a ↦ (if k = i then X else 1) * C (r k))
        (genericSchur l) * (vandermonde (C ∘ r)).det =
      (of fun k j : Fin a ↦ ((if k = i then X else 1) * C (r k)) ^ l j).det := by
    rw [smul_mul_assoc, ← mul_smul_comm, replace_row, rootCoeffEval_genericSchur_mul_det]
  rw [sum_mul, mul_right_comm, h_schur, Finset.sum_congr rfl fun i _ ↦ h_left i]
  -- It remains to show that the sum of these determinants is `det (r k ^ l j) * ∑ j, X ^ l j`.
  -- Expand the determinants: the term of a permutation `σ` gains the factor `X ^ l j`, `j` the
  -- column used in row `i`, and each `j` occurs once as `i` varies.
  have h_term (σ : Equiv.Perm (Fin a)) (i : Fin a) :
      ∏ j, ((if σ j = i then X else 1) * C (r (σ j))) ^ l j =
        X ^ l (σ.symm i) * ∏ j, C (r (σ j)) ^ l j := by
    simp_rw [mul_pow, prod_mul_distrib]
    simp [← Equiv.eq_symm_apply]
  simp_rw [det_apply', of_apply, h_term]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp [← Finset.sum_mul, σ.symm.sum_comp fun j ↦ X ^ l j, mul_assoc, mul_comm]

open MvPolynomial RingOfIntegers Finsupp

/-- For a number field `E` and a type `ι`, the doubled coordinate functions `α ↦ σ (2 * α i)` on
`(𝓞 E)^ι`, indexed by the pairs `(i, σ)` of an index `i: ι` and an embedding `σ` of `E` in `ℂ`, are
algebraically independent over `ℂ`. -/
lemma algebraicIndependent_embedding_two_mul {E : Type*} [Field E] [NumberField E] :
    AlgebraicIndependent ℂ fun (p : ι × (E →+* ℂ)) (α : ι → 𝓞 E) ↦ p.2 (2 * α p.1 : 𝓞 E) := by
  -- Write `αᵢ` in an integral basis of `𝓞 E`. A relation `P` becomes a polynomial in the
  -- coordinates that vanishes at all natural numbers, hence is zero; the change of variables is
  -- invertible over `ℂ` because the embedded integral basis `b` is a basis of `(E →+* ℂ) → ℂ`.
  refine algebraicIndependent_iff.2 fun P hP ↦ ?_
  let I : Type _ := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  let b : Module.Basis I ℂ ((E →+* ℂ) → ℂ) := canonicalEmbedding.latticeBasis E
  -- `coord (i, σ)` is `σ (2 αᵢ)` as a linear form in the coordinates of `αᵢ`.
  let coord : ι × (E →+* ℂ) → MvPolynomial (ι × I) ℂ :=
    fun (i, σ) ↦ 2 • ∑ k : I, .X (i, k) * .C (b k σ)
  have h_nat (z : ι × I → ℕ) : MvPolynomial.aeval (fun p ↦ (z p : ℂ)) (P.bind₁ coord) = 0 := by
    let α (i : ι) : 𝓞 E := ∑ k : I, (z (i, k) : 𝓞 E) * basis E k
    have hPα : MvPolynomial.aeval (fun p : ι × (E →+* ℂ) ↦ p.2 (2 * α p.1 : 𝓞 E)) P = 0 := by
      simpa [comp_aeval_apply] using congrArg (Pi.evalAlgHom ℂ _ α) hP
    have hb (k : I) (σ : E →+* ℂ) : b k σ = σ (basis E k) := by simp [b, I]
    simpa [aeval_bind₁, α, hb, coord, two_mul] using hPα
  have h_zero : P.bind₁ coord = 0 := by
    refine funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → ℂ))
      (fun _ ↦ infinite_range_of_injective Nat.cast_injective) fun x hx ↦ ?_
    choose z hz using fun p : ι × I ↦ hx p (Set.mem_univ p)
    simpa [← _root_.funext hz, ← aeval_eq_eval] using h_nat z
  -- To evaluate `P` at `v`, take as coordinates those of `v (i, ·) / 2` in the basis `b`.
  refine MvPolynomial.funext fun v ↦ ?_
  let y (p : ι × I) : ℂ := b.repr (fun σ ↦ v (p.1, σ) / 2) p.2
  have h_coord (p : ι × (E →+* ℂ)) : MvPolynomial.aeval y (coord p) = v p := by
    have h_repr : ∑ k : I, y (p.1, k) * b k p.2 = v p / 2 := by
      simpa [y] using congrFun (b.sum_repr fun σ ↦ v (p.1, σ) / 2) p.2
    simp [coord, two_mul, h_repr]
  simpa [aeval_bind₁, h_coord] using congrArg (MvPolynomial.aeval y) h_zero

/-- Let the functions `c (i, σ) : A → K` be algebraically independent over `K`, let each polynomial
`q σ` have total degree at most `card ι`, and let each multiset `x j σ` have `a` elements. If a
linear form `L` kills the family `j ↦ ∏_{i, σ} ∏_{t ∈ x j σ} (1 - c (i, σ) α * t)` for every `α`,
then it kills `j ↦ ∏_σ rootCoeffEval (x j σ) (q σ)`, where `rootCoeffEval (x j σ)` evaluates at the
coefficients of `∏_{t ∈ x j σ} (X - t)`. -/
lemma map_prod_rootCoeffEval_eq_zero [Fintype ι] {A : Type*} {q : S → MvPolynomial (Fin a) ℤ}
    (h_deg : ∀ σ : S, (q σ).totalDegree ≤ Fintype.card ι) {c : ι × S → A → K}
    (hc : AlgebraicIndependent K c) {J : Type*} {x : J → S → Multiset R}
    (hx : ∀ (j : J) (σ : S), (x j σ).card = a) (L : (J → R) →ₗ[K] K)
    (hL : ∀ α : A, L (fun j : J ↦
      ∏ i : ι, ∏ σ : S, ((x j σ).map fun t : R ↦ 1 - algebraMap K R (c (i, σ) α) * t).prod) = 0) :
    L (fun j : J ↦ ∏ σ : S, rootCoeffEval (x j σ) (q σ)) = 0 := by
  classical
  -- Let `e σ k` be the signed elementary symmetric functions of `x · σ`, and `M σ` their span.
  -- Comparing coefficients shows that `L` kills `∏ σ, M σ ^ card ι`, and
  -- `rootCoeffEval (x · σ) (q σ)` lies in `M σ ^ card ι`.
  let e (σ : S) (k : Fin a.succ) (j : J) : R := (-1) ^ k.1 * (x j σ).esymm k
  let M (σ : S) : Submodule K (J → R) := span K (.range (e σ))
  -- Vieta's formula at `X = 1` for the multiset `b • x j σ`.
  have vieta (j : J) (σ : S) (b : K) :
      ((x j σ).map fun t ↦ 1 - b • t).prod = ∑ k : Fin a.succ, b ^ k.1 • e σ k j := by
    simpa [e, eval_multiset_prod, sum_range, eval_finsetSum, hx, ← pow_smul_esymm] using
      congrArg (Polynomial.eval 1) ((x j σ).map fun t ↦ b • t).prod_X_sub_X_eq_sum_esymm
  -- Expand the product in `hL`.
  have expand (α : A) :
      L (∑ y : ι × S → Fin a.succ, (∏ p, c p α ^ (y p).1) • ∏ p, e p.2 (y p)) = 0 := by
    rw [← hL α]
    refine congrArg L (_root_.funext fun j ↦ ?_)
    simp_rw [← Algebra.smul_def, vieta, ← prod_prod_type']
    simp [prod_univ_sum, prod_smul]
  -- This is a linear relation between monomials in the `c (i, σ)`, which are linearly
  -- independent; so each coefficient `L (∏ p, e p.2 (y p))` is zero.
  have coeff_zero (y : ι × S → Fin a.succ) : L (∏ p, e p.2 (y p)) = 0 := by
    let expo (y : ι × S → Fin a.succ) : ι × S →₀ ℕ := equivFunOnFinite.symm (Fin.val ∘ y)
    have indep : LinearIndependent K fun y : ι × S → Fin a.succ ↦
        MvPolynomial.aeval c (monomial (expo y) (1 : K)) :=
      ((basisMonomials (ι × S) K).linearIndependent.map_injOn (MvPolynomial.aeval c).toLinearMap
        hc.injOn).comp expo (equivFunOnFinite.symm.injective.comp Fin.val_injective.comp_left)
    refine Fintype.linearIndependent_iff.1 indep (fun y ↦ L (∏ p, e p.2 (y p))) ?_ y
    ext α
    simpa [expo, MvPolynomial.aeval_monomial, mul_comm] using expand α
  -- The products `∏ p, e p.2 (y p)` span `∏ σ, M σ ^ card ι`.
  have le_ker : ∏ σ : S, ∏ _ : ι, M σ ≤ L.ker := by
    rw [← prod_prod_type_right' fun (_ : ι) (σ : S) ↦ M σ]
    simpa [M, prod_span, span_le, ← image_fintype_prod_pi, ← range_piMap,
      range_subset_iff] using coeff_zero
  -- A monomial of `q σ` is evaluated to a product of at most `card ι` coefficients of
  -- `∏ (X - t)`, which are the `e σ k`; pad with `e σ 0 = 1`.
  have eval_mem (σ : S) : (fun j ↦ rootCoeffEval (x j σ) (q σ)) ∈ ∏ _ : ι, M σ := by
    have one_le_M : 1 ≤ M σ :=
      one_le.2 (subset_span ⟨0, _root_.funext fun j ↦ by simp [e, Multiset.esymm]⟩)
    have eval_eq : (fun j ↦ rootCoeffEval (x j σ) (q σ)) =
        ∑ d ∈ (q σ).support, (q σ).coeff d • ∏ k : Fin a, e σ k.castSucc.rev ^ d k := by
      ext j
      simp [rootCoeffEval, aeval_eq_eval₂Hom, eval₂_eq', prod_X_sub_C_coeff, hx, e]
    rw [eval_eq, Finset.prod_const, Finset.card_univ]
    refine sum_mem fun d hd ↦ zsmul_mem ?_ _
    have monomial_mem : ∏ k : Fin a, e σ k.castSucc.rev ^ d k ∈ M σ ^ ∑ k, d k := by
      simpa using prod_pow_mem_graded (fun m : ℕ ↦ M σ ^ m) 1 (fun k : Fin a ↦ e σ k.castSucc.rev) d
        (by simp [M, mem_span_of_mem])
    exact pow_le_pow_right' one_le_M
      (by simpa [sum_fintype] using (le_totalDegree hd).trans (h_deg σ)) monomial_mem
  simpa [prod_fn] using le_ker
    (Finset.prod_hom_rel (r := fun f N ↦ f ∈ N) ⟨1, by simp⟩ fun σ _ _ ↦ mul_mem_mul (eval_mem σ))

end New.Variety

end SchurExtraction

end GrhPort4

-- Lib.Shimura.Transfer.Lefschetz
section GrhPort5

/-!
# h-null Hecke elements and the Lefschetz formula as a sum over marked pairs

Translates the geometric vanishing of local terms on a tower of Kuga–Sato varieties into a vanishing
of a sum over marked pairs, which involves only the Hecke function.

* `New.Variety.IsNullHecke`: h-nullity of a Hecke element, a condition on regular elements.
* `New.Variety.OccursInWeight`: a system of eigenvalues θ occurs in weight h.
* `New.Variety.Model.isNullHecke_of_isNullFamily`: h-null on deep levels of the tower implies
  h-null.

Idea: coincidences of two maps to the base are grouped by their marked pair; each fibre has (number
of lattice solutions) · (order of the deck group) points, and the number of solutions cancels the
denominator of the local term.

Notions from other files:
* `New.Variety.GUPlus`: the monoid of similitudes `g` whose inverse has integral entries, that is,
  which enlarge the standard lattice.
* `New.Variety.heckeAlgebra`: the Hecke algebra, the subalgebra of elements ∑ a_g [g] of k[G]
  supported on `GUPlus E n` whose function ∑ a_g 1_{g·levelGU n 𝔑} is left `levelGU n 𝔑`-invariant.
* `New.Variety.levelGU`: the principal level K(𝔑), the similitudes in `GL_n(Ô E)` that are congruent
  to `1` modulo `𝔑`.
* `New.Variety.Model`: the tower of Kuga–Sato varieties over `R`, given by a list of properties.
* `New.Variety.IsNeat`: the level 𝔑 is neat: 𝔑 ≠ 0 and, whenever `x` is a signed frame with `ℓ` for
  some form (`New.Variety.IsSignedFrame`), every y in GL_n(E) with x⁻¹yx in `levelGU n 𝔑` that fixes
  ℓ under `New.Variety.ratConj` equals 1.

## Relation to the literature

Known; see `Lib.Shimura.Transfer.WeightOccurs` for sources.
-/

namespace New.Variety

open NumberField Matrix CategoryTheory Polynomial LinearMap Finset Nat ModuliPoint QuotientAddGroup

variable {E : Type} [Field E] [CMBase E] {d₀ : ℕ}
  {n : Type} [Fintype n] [DecidableEq n] [HasQuadSubfield d₀ E]
  {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E} (X : Model n d₀ 𝔑 ν R)

/-- `b` is `h`-null; the condition is void if `b` is not regular. For every `α : Fin ν → 𝓞 E`:
finitely many classes of marked triples (flag `True` of `New.Variety.countTerm`) have a non-zero
term with weight 1 (this part does not depend on `α`), and the sum over the classes of the value of
`b` times the coefficient of `X ^ h` in the local term `New.Variety.localTerm` at `2 α` is 0. Only
even multipliers `2 α` are used: for them the determinant of `1 - 2 α y` on the lattice is odd,
hence non-zero. -/
def IsNullHecke (ν h : ℕ) (b : heckeAlgebra n ℂ 𝔑) : Prop :=
  IsRegularHecke b →
  ∀ α : Fin ν → 𝓞 E,
    (countTerm True b 1).support.Finite ∧
    ∑ᶠ x, countTerm True b (fun P μ ↦ (localTerm (2 * α) P μ).coeff h) x = 0

/-- θ occurs in weight h: for every linear combination p of words in the operators `tauHecke` with
p(θ) = 1, some b·p with b in the Hecke algebra is not `h`-null in the sense of
`New.Variety.IsNullHecke`. -/
def OccursInWeight (a ν : ℕ) (θ : SafePlace 𝔑 → ℕ → ℂ) (h : ℕ) : Prop :=
  ∀ (s : Finset (List (SafePlace 𝔑 × ℕ))) (c : List (SafePlace 𝔑 × ℕ) → ℂ),
    ∑ L ∈ s, c L * (L.map ↿θ).prod = 1 →
    ¬∀ b : heckeAlgebra (Fin a) ℂ 𝔑, IsNullHecke ν h (b * ∑ L ∈ s, c L • (L.map tauHecke).prod)

private lemma realVecAction_eq_toLin' (B : Matrix n n E) :
    realVecAction B = Matrix.toLin' (B.map cmEmbedding) :=
  rfl

/-- Let the rational matrix `z` be integral in the frame `x`, and let `β` be an integer of `E`. Then
`B = 1 - 2 β z` maps the lattice `frameLattice x` into itself, `det B ≠ 0`, and the index of the
lattice in its preimage under `B` is the product of the `σ (det B)` over the complex embeddings
`σ`. -/
lemma relIndex_comap_one_sub_two_smul {x : GL n (𝔸f E)} {z B : Matrix n n E}
    (hz : ∀ i k : n, (x⁻¹.val * z.map (algebraMap E (𝔸f E)) * x.val :) i k ∈ Ô E) (β : 𝓞 E)
    (hB : B = 1 - ((2 * β : 𝓞 E) : E) • z) :
    frameLattice x ≤ (frameLattice x).comap (realVecAction B).toAddMonoidHom ∧
    B.det ≠ 0 ∧
    (frameLattice x).relIndex ((frameLattice x).comap (realVecAction B).toAddMonoidHom) =
      ∏ σ : E →+* ℂ, σ B.det := by
  -- On the lattice `Λ`, `B` acts as `1 - 2 A` with `A` integral, so its real determinant is an odd
  -- integer; its complex determinant is `∏ v, Φ v (det B)`, and the index is the norm of that.
  let Λ : Submodule ℤ (RealVectors E n) := classLattice x ⊥ (.refl ℝ (RealVectors E n))
  let c : Module.Basis (Fin (Module.finrank ℤ ↥Λ)) ℤ ↥Λ := Module.finBasis ℤ Λ
  let F : (n → InfinitePlace E → ℂ) →ₗ[ℂ] n → InfinitePlace E → ℂ :=
    (realVecAction B).restrictScalars ℂ
  -- `β z` is integral in the frame `x`, so it acts on the lattice by a `ℤ`-linear map `A`.
  have hβz (i k : n) :
      (x⁻¹.val * ((β : E) • z).map (algebraMap E (𝔸f E)) * x.val :) i k ∈ Ô E := by
    -- `-algebraMap_smul` keeps `β` a scalar of `E`, where `map_smul'` pulls it out of the map.
    simpa [-algebraMap_smul, map_smul'] using mul_mem (coe_mem_Ô β) (hz i k)
  let A : Λ →ₗ[ℤ] Λ :=
    ((realVecAction ((β : E) • z)).restrictScalars ℤ).restrict fun _ ↦
      realVecAction_mem_frameLattice hβz
  let G : Λ →ₗ[ℤ] Λ := 1 + -2 • A
  have hFG (y : Λ) : F y.val = G y := by
    simp +zetaDelta [hB, mul_smul, map_ofNat, Matrix.map_sub, map_smul', sub_mulVec, smul_mulVec]
    -- What is left is `y - 2 • (β z y) = y + -(2 * (β z y))`.
    rw [sub_eq_add_neg, two_smul, two_mul]
  have h_maps (y : RealVectors E n) (hy : y ∈ Λ) : F y ∈ Λ := by
    simpa only [hFG ⟨y, hy⟩] using (G ⟨y, hy⟩).prop
  -- The real determinant of `F` is the integer `det (1 - 2 A)`, which is odd.
  have h_real : (F.restrictScalars ℝ).det = (G.toMatrix c c).det := by
    simp [det_apply', hFG, ← det_toMatrix (c.ofZLatticeBasis ℝ), toMatrix_apply]
  have h_ne : (F.restrictScalars ℝ).det ≠ 0 := by
    rw [h_real, Int.cast_ne_zero, map_add, toMatrix_one, map_smul, det_one_add_smul]
    omega
  -- The complex determinant is the product of the `Φ v (det B)` over the infinite places.
  have h_det : F.det = ∏ v : InfinitePlace E, Φ v B.det := by
    rw [det_restrictScalars, realVecAction_eq_toLin', det_toLin', ← RingHom.mapMatrix_apply,
      ← cmEmbedding.map_det]
    -- The norm on `InfinitePlace E → ℂ` is the determinant of multiplication in each coordinate.
    change LinearMap.det (LinearMap.pi fun v ↦ mul ℂ ℂ (Φ v B.det) ∘ₗ LinearMap.proj v) = _
    rw [det_pi]
    simp
  refine ⟨h_maps, fun h0 ↦ h_ne ?_, ?_⟩
  · simp [det_restrictScalars, h_det, h0]
  · -- The index is `det F * conj (det F)`; the embeddings pair off as `Φ v` and its conjugate.
    refine (relIndex_comap_eq_det_mul_conj_det h_maps (equivOfDetNeZero _ h_ne).injective).trans ?_
    simp [h_det, prod_embeddings_eq_prod_pairs, prod_mul_distrib]

/-- The class under `GL n E` of the marked triple `(x · levelGU n 𝔑, t)`: the coset of `x` and the
pair `t`. -/
noncomputable abbrev tripleClass (𝔑 : 𝓞 E) (x : GL n (𝔸f E)) (t : GL n E × n) :
    MulAction.orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n) :=
  ⟦((x : GL n (𝔸f E) ⧸ levelGU n 𝔑), t)⟧

/-- Let the reflections of `p` and `p'` be those of the marked elements `t` and `t'`. The triples of
`(p.frame, t)` and `(p'.frame, t')` have the same class if and only if some `w` conjugates `t'` to
`t` and is an isomorphism from `p'` to `p`, once the vectors of `p` are replaced by the `w P'_j`. -/
lemma triple_class_eq_iff {p p' : ModuliPoint E n ν} {t t' : GL n E × n}
    (ht : p.reflection = eigenReflection True t.fst t.snd)
    (ht' : p'.reflection = eigenReflection True t'.fst t'.snd) :
    tripleClass 𝔑 p.frame t = tripleClass 𝔑 p'.frame t' ↔
      ∃ w : GL n E,
        (w * t'.fst * w⁻¹, t'.snd) = t ∧
        p'.IsLevelIso (levelGU n 𝔑) w {p with markedPoint j := realVecAction w (p'.markedPoint
          j)} := by
  refine Quotient.eq.trans (exists_congr fun w ↦ Prod.ext_iff.trans ?_)
  change (⟦toFinGL w * p'.frame⟧ : _ ⧸ levelGU _ 𝔑) = ⟦p.frame⟧ ∧ (w * t'.fst * w⁻¹, t'.snd) = t ↔ _
  refine and_comm.trans (and_congr_right fun e ↦ (eq_comm.trans QuotientGroup.eq).trans ?_)
  -- The condition on the reflections follows from `e`; the one on the vectors is trivial.
  simp [ht', ht, ← e, mul_assoc, isLevelIso_iff, ratConj_eigenReflection]

/-- At a neat level, let the vectors of `p` run through representatives `u` of the groups `L j`
modulo the lattice of `p.frame`, and let `δ` run through the deck group. The points so obtained on
level `i` are distinct. -/
lemma Model.point_comp_deck_injective [Nonempty n] (h_neat : IsNeat n 𝔑)
    (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) (p : ModuliPoint E n ν)
    (L : Fin ν → AddSubgroup (RealVectors E n)) :
    Function.Injective fun u : (∀ j : Fin ν, L j ⧸ (frameLattice p.frame).addSubgroupOf (L j)) ×
      X.deckGroup i ↦
      X.point i {p with markedPoint j := (u.fst j).out} ≫ (X.deck i u.snd).asHom := by
  rintro ⟨u, δ⟩ ⟨v, ε⟩ e
  -- Both points have the same image in the base, so they are isomorphic by some `w`, and `w = 1`
  -- by neatness.
  have h_base : X.point i {p with markedPoint j := (u j).out} ≫ X.leg i ⟦1⟧ =
      X.point i {p with markedPoint j := (v j).out} ≫ X.leg i ⟦1⟧ := by
    simpa only [Category.assoc, (X.covering i).comp_eq] using congrArg (· ≫ X.leg i ⟦1⟧) e
  obtain ⟨w, hw⟩ := (X.point_eq_iff i _ _).mp h_base
  obtain rfl : w = 1 := h_neat.eq_one_of_mem_levelGU p.isSignedFrame hw.mem_level hw.reflection_eq
  obtain rfl : u = v := by
    funext j
    have h_diff : ((u j).out - (v j).out).val ∈ frameLattice p.frame := by
      simpa using hw.sub_mem_lattice j
    exact Quotient.out_equiv_out.mp (Quotient.exact (eq_iff_sub_mem.mpr h_diff))
  -- The deck group acts freely.
  let y : specOver R ℂ ⟶ X.cover i := X.point i {p with markedPoint j := (u j).out}
  have h_deck : y ≫ X.leg i ⟦1⟧ = (y ≫ (X.deck i ε).asHom) ≫ X.leg i ⟦1⟧ := by
    rw [Category.assoc, (X.covering i).comp_eq]
  -- `δ` and `ε` move `y` to the same point over the base, so they agree.
  exact Prod.ext rfl (((X.covering i).torsor ℂ _ _ (congrArg (·.left) h_deck)).unique
    (congrArg (·.left) e) rfl)

/-- The group of vectors `P` with `(1 - 2 β z) P` in the lattice `frameLattice x`: the solutions of
`P ≡ 2 β z P` modulo the lattice of `x`. -/
private noncomputable def solutionLattice (x : GL n (𝔸f E)) (z : GL n E) (β : 𝓞 E) :
    AddSubgroup (RealVectors E n) :=
  (frameLattice x).comap
    (realVecAction (1 - ((2 * β : 𝓞 E) : E) • (z : Matrix n n E))).toAddMonoidHom

/-- The solutions of `P ≡ 2 β z P` modulo the lattice of `x`. -/
private abbrev SolutionQuotient (x : GL n (𝔸f E)) (z : GL n E) (β : 𝓞 E) : Type :=
  solutionLattice x z β ⧸ (frameLattice x).addSubgroupOf (solutionLattice x z β)

/-- If the Hecke function of `b` is non-zero at `invAutInFrame z x` and `β` is an integer of `E`,
then the lattice of `x` lies in `solutionLattice x z β`, `det (1 - 2 β z) ≠ 0`, and the number of
solutions modulo the lattice is the product of the `σ (det (1 - 2 β z))` over the complex
embeddings `σ`. -/
private lemma frameLattice_le_solutionLattice_and_card {b : heckeAlgebra n ℂ 𝔑} {x : GL n (𝔸f E)}
    {z : GL n E} (hz : heckeCosetFn b (invAutInFrame z x) ≠ 0) (β : 𝓞 E) :
    frameLattice x ≤ solutionLattice x z β ∧
    (1 - ((2 * β : 𝓞 E) : E) • (z : Matrix n n E)).det ≠ 0 ∧
    Nat.card (SolutionQuotient x z β) =
      ∏ σ : E →+* ℂ, σ (1 - ((2 * β : 𝓞 E) : E) • (z : Matrix n n E)).det := by
  -- `invAutInFrame z x = x⁻¹ z⁻¹ x` lies in `GUPlus E n`, so its inverse `x⁻¹ z x` is integral.
  have h_int (k l : n) :
      (x⁻¹.val * (z : Matrix n n E).map (algebraMap E (𝔸f E)) * x.val :) k l ∈ Ô E := by
    simpa [mul_assoc] using (heckeAlgebra.mem_GUPlus_of_ne_zero hz).2 k l
  exact relIndex_comap_one_sub_two_smul h_int β rfl

/-- The pair `t = (z, μ)` is fixed at the point `p` for the Hecke element `b` and the multipliers
`2 α`: the Hecke function of `b` is non-zero at `invAutInFrame z p.frame`, the reflection of `p` is
the reflection of `z` marked by `μ`, and every vector `p.markedPoint j` lies in
`solutionLattice p.frame z (α j)`. -/
private structure IsFixedPair (b : heckeAlgebra n ℂ 𝔑) (α : Fin ν → 𝓞 E) (p : ModuliPoint E n ν)
    (t : GL n E × n) : Prop where
  /-- The Hecke function of `b` is non-zero at `invAutInFrame t.fst p.frame`. -/
  heckeCosetFn_ne_zero : heckeCosetFn b (invAutInFrame t.fst p.frame) ≠ 0
  /-- The reflection of `p` is the reflection of `t.fst` marked by `t.snd`. -/
  reflection_eq : p.reflection = markedReflection t.fst t.snd
  /-- Every vector of `p` is a solution of `P ≡ 2 α_j t.fst P` modulo the lattice. -/
  mem_solutionLattice (j : Fin ν) : p.markedPoint j ∈ solutionLattice p.frame t.fst (α j)

/-- An isomorphism `z` from `p` to `p'` carries a fixed pair `t` of `p` to the fixed pair
`(z t.fst z⁻¹, t.snd)` of `p'`. -/
private lemma IsFixedPair.conj {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p p' : ModuliPoint E n ν} {z : GL n E} {t : GL n E × n}
    (hz : p.IsLevelIso (levelGU n 𝔑) z p') (ht : IsFixedPair b α p t) :
    IsFixedPair b α p' (z * t.fst * z⁻¹, t.snd) := by
  have h_ne : heckeCosetFn b (invAutInFrame (z * t.fst * z⁻¹) p'.frame) ≠ 0 := by
    rw [← heckeAlgebra.heckeCosetFn_conj hz.mem_level]
    simpa [mul_assoc] using ht.heckeCosetFn_ne_zero
  have h_refl : p'.reflection = markedReflection (z * t.fst * z⁻¹) t.snd := by
    simp [← hz.reflection_eq, ht.reflection_eq, ratConj_eigenReflection]
  refine ⟨h_ne, h_refl, fun j ↦ ?_⟩
  -- `z` maps solutions for `p` to solutions for `p'`, and `z P_j ≡ P'_j` modulo the lattice.
  -- The level group lies in `congruenceGL`, whose elements have integral matrices.
  obtain ⟨-, h_intGL, -⟩ := hz.mem_level
  have h_image : realVecAction z (p.markedPoint j) ∈ solutionLattice p'.frame (z * t.fst * z⁻¹)
    (α j) := by
    simpa [solutionLattice, mul_sub, sub_mul, mul_assoc, Matrix.map_sub, map_smul'] using
      realVecAction_mem_frameLattice h_intGL.isIntMatrix (ht.mem_solutionLattice j)
  have h_le : frameLattice p'.frame ≤ solutionLattice p'.frame (z * t.fst * z⁻¹) (α j) :=
    (frameLattice_le_solutionLattice_and_card h_ne (α j)).left
  simpa using sub_mem h_image (h_le (hz.sub_mem_lattice j))

/-- At a neat level and for a regular `b`, let `invAutInFrame z p.frame` (that is,
`p.frame⁻¹ z⁻¹ p.frame`) lie in the coset `γ`, at which the Hecke function of `b` is non-zero, and
let `z` fix the reflection of `p` and make the vectors of `p` solutions. Then exactly one pair `t`
is fixed at `p` with `invAutInFrame t.fst p.frame` in `γ`: `t.fst` is `z` by neatness, and the mark
`t.snd` is unique by regularity. -/
private lemma existsUnique_isFixedPair (h_neat : IsNeat n 𝔑) {b : heckeAlgebra n ℂ 𝔑}
    (h_reg : IsRegularHecke b) (α : Fin ν → 𝓞 E) {p : ModuliPoint E n ν}
    {γ : GL n (𝔸f E) ⧸ levelGU n 𝔑} (hγ : heckeCosetFn b γ ≠ 0) {z : GL n E}
    (hzγ : (invAutInFrame z p.frame : GL n (𝔸f E) ⧸ levelGU n 𝔑) = γ)
    (hzℓ : ratConj z p.reflection = p.reflection)
    (hzP : ∀ j : Fin ν, p.markedPoint j ∈ solutionLattice p.frame z (α j)) :
    ∃! t : GL n E × n,
      IsFixedPair b α p t ∧ (invAutInFrame t.fst p.frame : GL n (𝔸f E) ⧸ levelGU n 𝔑) = γ := by
  have h_ne : heckeCosetFn b (invAutInFrame z p.frame) ≠ 0 := by rwa [hzγ]
  -- By regularity, the reflection of `p` is the reflection of `z` marked by exactly one `μ`.
  obtain ⟨μ, hμ⟩ : ∃ μ : n, ∀ j : n, p.reflection = markedReflection z j ↔ μ = j := by
    obtain ⟨μ, -, hμ⟩ := (isReflection_markedReflection_and_exists_eq_iff (h_reg h_ne)).right _
      p.isReflection hzℓ
    exact ⟨μ, hμ⟩
  refine ⟨(z, μ), ⟨⟨h_ne, (hμ μ).mpr rfl, hzP⟩, hzγ⟩, ?_⟩
  rintro ⟨z', μ'⟩ ⟨ht, htγ⟩
  -- `z * z'⁻¹` fixes the frame modulo the level and the reflection, so it is `1` by neatness.
  have h_mem_level : p.frame⁻¹ * toFinGL (z * z'⁻¹) * p.frame ∈ levelGU n 𝔑 := by
    simpa [← htγ, QuotientGroup.eq, mul_assoc] using hzγ
  have h_fix : ratConj (z * z'⁻¹) p.reflection = p.reflection := by
    simpa [ht.reflection_eq, ratConj_eigenReflection, mul_assoc] using hzℓ
  obtain rfl : z = z' :=
    mul_inv_eq_one.mp (h_neat.eq_one_of_mem_levelGU p.isSignedFrame h_mem_level h_fix)
  exact Prod.ext rfl ((hμ μ').mp ht.reflection_eq).symm

/-- At a fixed pair `t` of `p`, the value at `1` of the local term at `2 α` is the number of
solutions modulo the lattice: the Lagrange factor of `localTerm` is `1` at `1`, and the other
factors multiply to `∏ j, ∏ σ, σ (det (1 - 2 α_j t.fst))`. -/
private lemma eval_one_localTerm {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    (localTerm (2 * α) (t.fst : Matrix n n E).charpoly t.snd).eval 1 =
      Nat.card (∀ j : Fin ν, SolutionQuotient p.frame t.fst (α j)) := by
  simp [frameLattice_le_solutionLattice_and_card ht.heckeCosetFn_ne_zero, lieRoots, apply_ite,
    RingHom.map_det, localTerm,
    (numberedRoots _ _).injective, eval_prod, eval_multiset_prod, Nat.card_pi, Matrix.map_sub,
    map_smul', det_one_sub_smul_eq_prod_roots, charpoly_map]

/-- For `γ` with representative in `GUPlus E n`, the point `p · (γ, 2 α)` is isomorphic to `p` by
`z` exactly when `invAutInFrame z p.frame` lies in the coset `γ`, `z` fixes the reflection of `p`,
and the vectors of `p` are solutions of `P ≡ 2 α_j z P` modulo the lattice. -/
private lemma isLevelIso_act_iff {γ : GL n (𝔸f E) ⧸ levelGU n 𝔑} (hγ : γ.out ∈ GUPlus E n)
    (α : Fin ν → 𝓞 E) {p : ModuliPoint E n ν} (z : GL n E) :
    (act p ⟨γ.out, hγ⟩ (2 * α)).IsLevelIso (levelGU n 𝔑) z p ↔
      (invAutInFrame z p.frame : GL n (𝔸f E) ⧸ levelGU n 𝔑) = γ ∧
      ratConj z p.reflection = p.reflection ∧
      ∀ j : Fin ν, p.markedPoint j ∈ solutionLattice p.frame z (α j) := by
  simp [solutionLattice, act, sub_mem_comm_iff,
    Quotient.mk_eq_iff_out.trans QuotientGroup.leftRel_apply, isLevelIso_iff, mul_assoc,
    Matrix.map_sub, map_smul', sub_mulVec, smul_mulVec]

/-- At a fixed pair `t` of `p`, the local term at `2 α` does not vanish at `1`. -/
private lemma eval_one_localTerm_ne_zero {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    (localTerm (2 * α) (t.fst : Matrix n n E).charpoly t.snd).eval 1 ≠ 0 := by
  have h_det (j : Fin ν) : (1 - ((2 * α j : 𝓞 E) : E) • (t.fst : Matrix n n E)).det ≠ 0 :=
    (frameLattice_le_solutionLattice_and_card ht.heckeCosetFn_ne_zero (α j)).right.left
  simpa [eval_one_localTerm ht, frameLattice_le_solutionLattice_and_card ht.heckeCosetFn_ne_zero,
    Nat.card_pi, prod_ne_zero_iff] using h_det

/-- At a fixed pair `t` of `p`, the frame of `p` is signed for the reflection of `t.fst` marked by
`t.snd`. -/
private lemma IsFixedPair.isSignedFrame {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    IsSignedFrame p.frame (markedReflection t.fst t.snd) := by
  simpa only [← ht.reflection_eq] using p.isSignedFrame

open scoped Classical in
/-- A class `c` of marked triples whose term for `b` is non-zero is the class of a fixed pair: the
pair of `c` at the point with the frame of `c`, the reflection of the pair, and the vectors `0`. -/
private lemma exists_isFixedPair_of_countTerm_ne_zero {b : heckeAlgebra n ℂ 𝔑}
    (h_reg : IsRegularHecke b) (α : Fin ν → 𝓞 E) {ω : E[X] → n → ℂ}
    {c : MulAction.orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n)}
    (hc : countTerm True b ω c ≠ 0) :
    ∃ p : ModuliPoint E n ν, IsFixedPair b α p c.out.snd ∧
      tripleClass 𝔑 p.frame c.out.snd = c := by
  obtain ⟨h_sig, h_term⟩ := ite_ne_right_iff.mp hc
  have h_ne := left_ne_zero_of_mul h_term
  let p : ModuliPoint E n ν := ⟨_, _, 0, h_sig,
    (isReflection_markedReflection_and_exists_eq_iff (h_reg h_ne)).left _⟩
  refine ⟨p, ⟨h_ne, rfl, fun j ↦ zero_mem _⟩, ?_⟩
  -- `simp` unfolds `p` and the coset of `c.out.fst.out`; what is left is `⟦c.out⟧ = c`.
  simp [p, tripleClass]
  exact c.out_eq

/-- Moving a point of level `i` by a deck transformation does not change its image under
`X.leg i ⟦1⟧`. -/
private lemma Model.comp_leg_eq_of_comp_deck_eq {i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)}
    {p : ModuliPoint E n ν} {y : specOver R ℂ ⟶ X.cover i} {δ : X.deckGroup i}
    (e : X.point i p ≫ (X.deck i δ).asHom = y) :
    X.point i p ≫ X.leg i ⟦1⟧ = y ≫ X.leg i ⟦1⟧ := by
  rw [← e, Category.assoc, (X.covering i).comp_eq]

/-- Let `t` be a fixed pair of `p` and `t'` one of `p'`, with the same class of triples. Then the
point of `p'` on level `i` is the point of `p` with its vectors replaced by solutions `u`, moved
by a deck transformation `δ`. -/
private lemma Model.point_mem_range_of_class_eq (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
    {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E} {p p' : ModuliPoint E n ν} {t t' : GL n E × n}
    (ht : IsFixedPair b α p t) (ht' : IsFixedPair b α p' t')
    (h_cl : tripleClass 𝔑 p'.frame t' = tripleClass 𝔑 p.frame t) :
    X.point i p' ∈ Set.range fun u : (∀ j : Fin ν, SolutionQuotient p.frame t.fst (α j)) ×
      X.deckGroup i ↦
      X.point i {p with markedPoint j := (u.fst j).out} ≫ (X.deck i u.snd).asHom := by
  -- `w` moves the vectors of `p'` to solutions, and `X.deckGroup i` is transitive on the fibres.
  obtain ⟨w, e, hw⟩ := (triple_class_eq_iff ht.reflection_eq ht'.reflection_eq).mp h_cl.symm
  have h_sol (j : Fin ν) : realVecAction w (p'.markedPoint j) ∈ solutionLattice p.frame t.fst
    (α j) := by
    rw [← e]
    exact (ht'.conj hw).mem_solutionLattice j
  let u (j : Fin ν) : SolutionQuotient p.frame t.fst (α j) := ⟦⟨_, h_sol j⟩⟧
  have h_rel : p'.IsLevelIso (levelGU n 𝔑) w {p with markedPoint j := (u j).out} :=
    ⟨hw.mem_level, hw.reflection_eq, fun j ↦ (eq_iff_sub_mem.mp (u j).out_eq.symm :)⟩
  have h_base : X.point i {p with markedPoint j := (u j).out} ≫ X.leg i ⟦1⟧ = X.point i p' ≫ X.leg i
    ⟦1⟧ :=
    ((X.point_eq_iff i _ _).mpr ⟨w, h_rel⟩).symm
  obtain ⟨δ, hδ, -⟩ := (X.covering i).torsor ℂ _ _ (congrArg (·.left) h_base)
  exact ⟨(u, δ), Over.OverMorphism.ext hδ⟩

/-- Let `t` be a fixed pair of `p`. If the point of `p'` on level `i` is the point of `p` with its
vectors replaced by solutions, moved by a deck transformation, then some fixed pair `t'` of `p'`
has the class of triples of `t`. -/
private lemma Model.exists_isFixedPair_of_point_eq
    (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
    {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E} {p p' : ModuliPoint E n ν} {t : GL n E × n}
    (ht : IsFixedPair b α p t) (u : (∀ j : Fin ν, SolutionQuotient p.frame t.fst (α j)) ×
      X.deckGroup i)
    (hu : X.point i {p with markedPoint j := (u.fst j).out} ≫ (X.deck i u.snd).asHom = X.point i
      p') :
    ∃ t' : GL n E × n, IsFixedPair b α p' t' ∧ tripleClass 𝔑 p'.frame t' = tripleClass 𝔑 p.frame
      t := by
  -- An isomorphism `w` from the moved point to `p'` carries `t` to a fixed pair of `p'`.
  obtain ⟨w, hw⟩ := (X.point_eq_iff i _ _).mp (X.comp_leg_eq_of_comp_deck_eq hu)
  have h_fixed_u : IsFixedPair b α {p with markedPoint j := (u.fst j).out} t :=
    ⟨ht.heckeCosetFn_ne_zero, ht.reflection_eq, fun j ↦ (u.fst j).out.prop⟩
  exact ⟨_, h_fixed_u.conj hw, (triple_class_eq_iff (h_fixed_u.conj hw).reflection_eq
    ht.reflection_eq).mpr ⟨w, rfl, hw.mem_level, hw.reflection_eq, by simp⟩⟩

/-- At a neat level, two fixed pairs of the same point with the same class of triples are equal:
the isomorphism between them given by the class is `1`. -/
private lemma eq_of_isFixedPair_of_class_eq (h_neat : IsNeat n 𝔑) {b : heckeAlgebra n ℂ 𝔑}
    {α : Fin ν → 𝓞 E} {p : ModuliPoint E n ν} {t t' : GL n E × n} (ht : IsFixedPair b α p t)
    (ht' : IsFixedPair b α p t') (h_cl : tripleClass 𝔑 p.frame t = tripleClass 𝔑 p.frame t') :
    t' = t := by
  obtain ⟨w, e, hw⟩ := (triple_class_eq_iff ht.reflection_eq ht'.reflection_eq).mp h_cl
  obtain rfl : w = 1 := h_neat.eq_one_of_mem_levelGU p.isSignedFrame hw.mem_level hw.reflection_eq
  simpa using e

/-- At a fixed pair `t` of `p`, `t.fst` fixes the reflection of `p`. -/
private lemma IsFixedPair.ratConj_reflection_eq {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    ratConj t.fst p.reflection = p.reflection := by
  simp [ht.reflection_eq, ratConj_eigenReflection]

/-- Let `t` be a fixed pair of `p` with `invAutInFrame t.fst p.frame` in the coset `γ`, whose
representative `γ.out` lies in `GUPlus E n` and in `X.legIndices i`. Then at the point of `p` on
level `i`, the local term at `2 α` is a tangent polynomial at `y = X.point i p` for `X.leg i ⟦1⟧`
and `X.leg i γ.out ≫ X.mulMap (2 α)` (`X.tangent`). -/
private lemma Model.isTangentPoly_localTerm (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n))
    {b : heckeAlgebra n ℂ 𝔑} (h_reg : IsRegularHecke b) (α : Fin ν → 𝓞 E)
    {γ : GL n (𝔸f E) ⧸ levelGU n 𝔑} (hγ : γ.out ∈ GUPlus E n) (hγ_level : γ.out ∈ X.legIndices i)
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t)
    (ht_coset : (invAutInFrame t.fst p.frame : GL n (𝔸f E) ⧸ levelGU n 𝔑) = γ)
    {y : specOver R ℂ ⟶ X.cover i} (hy : X.point i p = y) :
    IsTangentPoly X.dimension ((algPoints ℂ (CommRingCat.of R)).map (X.leg i ⟦1⟧))
      ((algPoints ℂ (CommRingCat.of R)).map (X.leg i γ.out ≫ X.mulMap (2 * α)))
      ⟨y⟩ (localTerm (2 * α) (t.fst : Matrix n n E).charpoly t.snd) := by
  subst hy
  have h_iso : (act p ⟨γ.out, hγ⟩ (2 * α)).IsLevelIso (levelGU n 𝔑) t.fst p :=
    (isLevelIso_act_iff hγ α t.fst).mpr
      ⟨ht_coset, ht.ratConj_reflection_eq, ht.mem_solutionLattice⟩
  exact X.tangent i ⟨γ.out, hγ⟩ (2 * α) p t.fst t.snd hγ_level (h_reg ht.heckeCosetFn_ne_zero)
    ht.reflection_eq h_iso

/-- The fibres of the classes of coincidences. Let `q` lift the points of level `i`, `S` be a set
of pairs `⟨c, y⟩` (coset, point) as in `mem_S_iff`, and `r s` the fixed pair of `s` (`hr`,
`r_unique`). For a fixed pair `t` of `p`, the pairs in `S` with the class of `t` correspond, by
their points, to the points of `p` with solutions as vectors, moved by a deck transformation. -/
private lemma Model.bijOn_points_setOf_class_eq (h_neat : IsNeat n 𝔑)
    (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n)) {b : heckeAlgebra n ℂ 𝔑} {α : Fin ν → 𝓞 E}
    {q : (specOver R ℂ ⟶ X.cover i) → ModuliPoint E n ν}
    (hq : ∀ y : specOver R ℂ ⟶ X.cover i, X.point i (q y) = y)
    {S : Set ((_ : (heckeCosetFn b).support) × PointsIn (X.cover i) (CommAlgCat.of ℂ ℂ))}
    (mem_S_iff : ∀ (c : (heckeCosetFn b).support) (y : specOver R ℂ ⟶ X.cover i),
      ⟨c, ⟨y⟩⟩ ∈ S ↔ ∃ z : GL n E,
        invAutInFrame z (q y).frame = (c : GL n (𝔸f E) ⧸ levelGU n 𝔑) ∧
        ratConj z (q y).reflection = (q y).reflection ∧
        ∀ j : Fin ν, (q y).markedPoint j ∈ solutionLattice (q y).frame z (α j))
    {r : ((_ : (heckeCosetFn b).support) × PointsIn (X.cover i) (CommAlgCat.of ℂ ℂ)) → GL n E × n}
    (hr : ∀ s ∈ S, IsFixedPair b α (q s.snd.down) (r s) ∧
      invAutInFrame (r s).fst (q s.snd.down).frame = (s.fst : GL n (𝔸f E) ⧸ levelGU n 𝔑))
    (r_unique : ∀ s ∈ S, ∀ t : GL n E × n, IsFixedPair b α (q s.snd.down) t ∧
      invAutInFrame t.fst (q s.snd.down).frame = (s.fst : GL n (𝔸f E) ⧸ levelGU n 𝔑) → t = r s)
    {p : ModuliPoint E n ν} {t : GL n E × n} (ht : IsFixedPair b α p t) :
    {s ∈ S | tripleClass 𝔑 (q s.snd.down).frame (r s) = tripleClass 𝔑 p.frame t}.BijOn
      (fun s ↦ s.snd.down)
      (Set.range fun u : (∀ j : Fin ν, SolutionQuotient p.frame t.fst (α j)) × X.deckGroup i ↦
        X.point i {p with markedPoint j := (u.fst j).out} ≫ (X.deck i u.snd).asHom) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Into the range (`Model.point_mem_range_of_class_eq`).
    rintro s ⟨hs, h_cl⟩
    have h_mem := X.point_mem_range_of_class_eq i ht (hr s hs).left h_cl
    rwa [hq s.snd.down] at h_mem
  · -- Injective: by neatness the point determines the pair, and the pair determines the coset.
    rintro ⟨c, ⟨y⟩⟩ ⟨hs, h_cl⟩ ⟨c', ⟨y'⟩⟩ ⟨hs', h_cl'⟩ h_points
    obtain rfl : y = y' := h_points
    have h_pair : r ⟨c, ⟨y⟩⟩ = r ⟨c', ⟨y⟩⟩ :=
      eq_of_isFixedPair_of_class_eq h_neat (hr _ hs').left (hr _ hs).left (h_cl'.trans h_cl.symm)
    have h_coset := (hr _ hs).right
    rw [h_pair] at h_coset
    rw [show c = c' from Subtype.ext (h_coset.symm.trans (hr _ hs').right)]
  · -- Onto: an isomorphism `w` with `q y` carries `t` to a pair for `q y`, which gives the coset.
    rintro y ⟨u, hu⟩
    obtain ⟨t', h_fixed, h_cl'⟩ := X.exists_isFixedPair_of_point_eq i ht u (hu.trans (hq y).symm)
    let c : (heckeCosetFn b).support :=
      ⟨_, Finsupp.mem_support_iff.mpr h_fixed.heckeCosetFn_ne_zero⟩
    have h_mem : ⟨c, ⟨y⟩⟩ ∈ S :=
      (mem_S_iff c y).mpr ⟨_, rfl, h_fixed.ratConj_reflection_eq, h_fixed.mem_solutionLattice⟩
    refine ⟨⟨c, ⟨y⟩⟩, ⟨h_mem, ?_⟩, rfl⟩
    rwa [← r_unique _ h_mem _ ⟨h_fixed, rfl⟩]

/-- The Lefschetz formula as a sum over marked pairs. Let `𝔑` be neat. If on all large levels `i`
and for all `α` the combination of the maps `X.leg i q ≫ X.mulMap α`, `q` a coset with coefficient
the value of `b` at `q`, is `h`-null in the geometric sense (`New.Variety.IsNullFamily`, dimension
`X.dimension`), then `b` is `h`-null in the sense of `New.Variety.IsNullHecke`. -/
lemma Model.isNullHecke_of_isNullFamily [Nonempty n] (h_neat : IsNeat n 𝔑)
    {b : heckeAlgebra n ℂ 𝔑} {h : ℕ}
    (h_deep : ∀ᶠ i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E n) in Filter.atTop,
      ∀ α : Fin ν → 𝓞 E,
        IsNullFamily (fun q : GL n (𝔸f E) ⧸ levelGU n 𝔑 ↦ X.leg i ⟦q.out⟧ ≫ X.mulMap α)
          (heckeCosetFn b) X.dimension h) :
    IsNullHecke ν h b := by
  classical
  -- Idea: on a deep level `i`, send each coincidence of `X.leg i ⟦1⟧` and
  -- `X.leg i ⟦c.out⟧ ≫ X.mulMap (2 * α)` to a class of triples (frame, `z`, mark). The fibre over a
  -- class has (number of solutions) · `|X.deckGroup i|` elements, and the number of solutions is
  -- the denominator of the local term in `IsNullFamily`. So the sum over coincidences is, up to the
  -- factor `|X.deckGroup i|`, the sum in `IsNullHecke`.
  intro h_reg α
  have h_out_mem (c : (heckeCosetFn b).support) :
      (c : GL n (𝔸f E) ⧸ levelGU n 𝔑).out ∈ GUPlus E n :=
    heckeAlgebra.mem_GUPlus_of_ne_zero (f := b) (by aesop)
  -- Choose a deep level `i` whose set `X.legIndices i` contains the representatives `c.out`.
  obtain ⟨i, h_null, h_translate⟩ :=
    (h_deep.and (Filter.eventually_all.mpr fun c ↦ X.eventually_translate ∅ (h_out_mem c))).exists
  have h_level (c : (heckeCosetFn b).support) := (h_translate c).left
  -- `q` lifts the complex points of level `i`.
  choose q hq using X.point_surjective i
  -- `S` is the set of coincidences `⟨c, y⟩`: `c` in the support of `b`, `y` a point of level `i`.
  specialize h_null (2 * α) (X.leg i ⟦1⟧)
  extract_lets S at h_null
  -- Coincidences in terms of the uniformisation (`isLevelIso_act_iff`).
  have mem_S_iff (c : (heckeCosetFn b).support) (y : specOver R ℂ ⟶ X.cover i) :
      ⟨c, ⟨y⟩⟩ ∈ S ↔ ∃ z : GL n E, invAutInFrame z (q y).frame = (c : GL n (𝔸f E) ⧸ levelGU n 𝔑) ∧
        ratConj z (q y).reflection = (q y).reflection ∧
        ∀ j : Fin ν, (q y).markedPoint j ∈ solutionLattice (q y).frame z (α j) := by
    refine eq_comm.trans ?_
    -- `using!`: `point_leg` writes the coset as `↑g`, the sum as `⟦g⟧`; they agree by unfolding.
    simpa only [hq, h_level, ← point_leg] using!
      (X.point_eq_iff i _ (q y)).trans (exists_congr (isLevelIso_act_iff (h_out_mem c) α))
  -- A coincidence has exactly one fixed pair `(z, μ)` (`existsUnique_isFixedPair`).
  have exists_pair s (hs : s ∈ S) :
      ∃! t : GL n E × n, IsFixedPair b α (q s.snd.down) t ∧
        invAutInFrame t.fst (q s.snd.down).frame = (s.fst : GL n (𝔸f E) ⧸ levelGU n 𝔑) := by
    obtain ⟨z, hzγ, hzℓ, hzP⟩ := (mem_S_iff s.fst s.snd.down).mp hs
    exact existsUnique_isFixedPair h_neat h_reg α (Finsupp.mem_support_iff.mp s.fst.prop) hzγ hzℓ
      hzP
  choose! r hr r_unique using exists_pair
  -- So every coincidence is simple, with tangent polynomial `localTerm`
  -- (`Model.isTangentPoly_localTerm`), and `h_null` applies.
  obtain ⟨S_finite, sum_zero⟩ :=
    h_null (fun s ↦ localTerm (2 * α) ((r s).fst : Matrix n n E).charpoly (r s).snd) fun s hs ↦
      ⟨X.isTangentPoly_localTerm i h_reg α (h_out_mem s.fst) (h_level s.fst) (hr s hs).left
        (hr s hs).right (hq _), eval_one_localTerm_ne_zero (hr s hs).left⟩
  -- A class with non-zero term comes from a coincidence: take the vectors `P = 0`.
  have support_subset (ω : E[X] → n → ℂ)
      (c : MulAction.orbitRel.Quotient (GL n E) (MarkedTriple (levelGU n 𝔑) n))
      (hc : countTerm True b ω c ≠ 0) :
      c ∈ (fun s ↦ tripleClass 𝔑 (q s.snd.down).frame (r s)) '' S := by
    obtain ⟨p, h_fixed, h_cl_p⟩ := exists_isFixedPair_of_countTerm_ne_zero h_reg α hc
    obtain ⟨s, ⟨hs, h_cl⟩, -⟩ :=
      (X.bijOn_points_setOf_class_eq h_neat i hq mem_S_iff hr r_unique h_fixed).surjOn ⟨(0, 1), rfl⟩
    exact ⟨s, hs, h_cl.trans h_cl_p⟩
  refine ⟨(S_finite.image _).subset (support_subset _), ?_⟩
  -- Sum over the fibres (`finsum_image_eq_zero_of_fibers`): the term of a class divided by the
  -- size of its fibre is the local term of the coincidence divided by `|X.deckGroup i|`.
  have h_sum :
      ∑ᶠ c ∈ (fun s ↦ tripleClass 𝔑 (q s.snd.down).frame (r s)) '' S,
        countTerm True b (fun P μ ↦ (localTerm (2 * α) P μ).coeff h) c = 0 := by
    refine finsum_image_eq_zero_of_fibers S_finite _ sum_zero (D := Nat.card (X.deckGroup i)) fun s
      hs ↦ ?_
    obtain ⟨h_fixed, hγ⟩ := hr s hs
    have h_card :
        Nat.card {s' ∈ S | tripleClass 𝔑 (q s'.snd.down).frame (r s') =
            tripleClass 𝔑 (q s.snd.down).frame (r s)} =
          Nat.card (∀ j : Fin ν, SolutionQuotient (q s.snd.down).frame (r s).fst (α j)) *
            Nat.card (X.deckGroup i) := by
      rw [card_congr (X.bijOn_points_setOf_class_eq h_neat i hq mem_S_iff hr r_unique
        h_fixed).equiv,
        card_range_of_injective (X.point_comp_deck_injective h_neat i _
          fun j ↦ solutionLattice (q s.snd.down).frame (r s).fst (α j)),
        card_prod]
    rw [h_card, countTerm_mk, ite_eq_left h_fixed.isSignedFrame, hγ, cast_mul,
      ← eval_one_localTerm h_fixed, div_div]
  rwa [finsum_mem_def, Set.indicator_eq_self.mpr (support_subset _)] at h_sum

end New.Variety

end GrhPort5

-- Lib.Shimura.Eigenspace
section GrhPort6

/-!
# Eigenquotients for Hecke eigensystems and the Galois representations they cut out

Let `ρ i` be finitely many finite-dimensional `ℚ_ℓ`-representations of `Γ`, with operators `T i s`
and scalars `θ s` in `ℚ̄_ℓ`. The eigenquotient is the largest quotient of `ℚ̄_ℓ ⊗ ⨁ V i` on which
each `T i s` acts by `θ s`. It is given in a basis by `r : Γ → GL_N(ℚ̄_ℓ)` and maps `F i`. If the
`ρ i` are crystalline, then it is crystalline, and a relation between `T` and Frobenius gives a
polynomial that kills Frobenius on it. Suppose moreover that the `T i s` commute with each other and
with `Γ`, and that `γ : ℚ̄_ℓ → ℂ_ℓ` agrees with `a ∈ Gal(ℚ̄_ℓ/ℚ_ℓ)`. If `u` is not a Hodge–Tate jump
of `r` at `γ`, then some polynomial in `T` that is `1` at the conjugate eigenvalues `a ∘ θ` kills
the vectors of weight `u`. These results are applied to the `ℓ`-adic cohomology of a
`New.Variety.Model` to obtain a Galois representation from a system `θ` of Hecke eigenvalues.

## Overview of this theory

Let `E` be a CM field strictly containing `K₀ = ℚ(√-d)`, with `d ≡ 3` mod 4. Let `v₀` be the base
infinite place of a CM type `Φ` of `E`, and let `𝔑` be a nonzero neat level in `𝓞_E`. A finite place
`w` of `E` over a place `u` of `K₀` is *safe* if `u` is split and prime to `d`, and `𝔑` is prime to
`w` and `ū`. The unitary similitude group, of rank `n ≥ 1`, has signature `(1, n - 1)` at `v₀` and
is definite at the other infinite places.

* `New.Variety.exists_model`: an integral model `Z` of Kuga–Sato type for this group, with level
  covers and the congruence relation at safe places. It lives over a localisation `R ⊆ E` of `𝓞_E`
  whose maximal ideals lie over primes good for the PEL data. The inputs are PEL data
  (`New.Variety.exists_pel`) and a family of abelian schemes over such `R`
  (`New.Variety.ThetaNull.nonempty_universalFamily`), for which no universal property is proved. If
  `E` contains a primitive root of unity of order `7! = 5040`, the PEL data exist for a suitable CM
  type and for every nonzero `𝔑` divisible by an integer `N ≠ 0`, which can be taken prime to any
  given finite set of places.
* `New.Variety.exists_isCoefficientSystem`: let `n` be odd, `κ` a weight, and `Φ` a CM type in which
  `Φ v₀` differs on `K₀` from every other `Φ v`. Take a Hecke eigenform of neat level on the
  definite side, with coefficients in an extension of the weight `κ` to `GL_n(E)` that the theorem
  supplies. At one split place it is of cuspidal type. At another split place it is spherical, and
  there the level is pro-`p` Iwahori, `p` being the residue characteristic of that place. Then its
  Hecke eigenvalues `θ` at safe places occur, in the sense of `New.Variety.OccursInWeight`, in
  weight `z + μ` for each jump `z` of `κ` at `Φ v₀`. The jumps are integers given by `New.jumps`.
  Here `μ ∈ ℕ` does not depend on the form or the level.
* `New.Variety.Model.exists_galois_rep`: let `ℓ` be a prime, `ιℓ : ℂ ≃ ℚ̄_ℓ`, and `θ` a system of
  Hecke eigenvalues at safe places. Let `R` be a localisation of `𝓞_E` at elements prime to the safe
  places. Take a model `Z` over `R` and weights `h ≥ 0` in which `θ` occurs. Then there is a
  continuous `ρ : Gal(Ē/E) → GL_m(ℚ̄_ℓ)` of undetermined dimension `m`; the proof cuts it out of the
  cohomology of `Z`. At safe places `ρ` is unramified or crystalline, and the Hecke polynomial of
  `ιℓ ∘ θ` kills geometric Frobenius. If the place over `ℓ` induced by `ιℓ` and the given embedding
  of `E` into `ℂ` is safe, the jumps (Hodge–Tate weights) of `ρ` at that embedding include the given
  weights. Other embeddings and multiplicities are not controlled.

This theory proves the cases that are used of PEL integral models (Kottwitz) and of the geometric
step in the Galois representations of cuspidal forms on `GL_n` (Shin). A direct comparison of two
finite counts replaces the description of automorphic forms on unitary groups via `GL_n` (Labesse).
No moduli functor is represented, nothing is transferred to `GL_n`, and no dimension is computed
here.

1. `ComplexTheta`, `AbelianScheme`, `ThetaGroup`, `Uniformisation`: theta functions and the complex
   uniformisation.
2. `GoodReduction`, `ThetaNormality`, `ArcExtension`: good reduction along a valuation ring of `ℂ`.
3. `ThetaModuli`, `Deformation`: the closure of the theta-null points of the PEL abelian varieties
   carries a family of abelian schemes and is smooth.
4. `HeckeTower` (the list of properties of a model), `CongruenceRelation`, `IntegralModel`: level
   covers, the congruence relation and the model.
5. `TraceFormula`, `Transfer`: the comparison with the definite unitary group. Last, `Eigenspace`:
   the Galois representation.

## Main definitions and results

* `New.Variety.IsEigenQuotient`, `New.Variety.exists_isEigenQuotient`: the definition; existence and
  continuity.
* `New.Variety.IsEigenQuotient.isCrystalline`: `r` is crystalline if the `ρ i` are.
* `New.Variety.IsEigenQuotient.isKilledBy`: a relation between `T` and Frobenius gives a polynomial
  that kills Frobenius on `r`.
* `New.Variety.IsEigenQuotient.exists_sum_baseChange_eq_zero_of_jump_eq_zero`: let the `ρ i` be
  crystalline and the `T i s` commute with each other and with `Γ`. If `u` is not a Hodge–Tate jump
  of `r` at an embedding `γ` given by `a ∈ Gal(ℚ̄_ℓ/ℚ_ℓ)`, some polynomial in `T` that is `1` at
  `a ∘ θ` kills the vectors of weight `u`.

Notions from other files:
* `New.Period.IsCrystalline`: T is crystalline: the elements of B⊗T fixed by all of Γ span B⊗T over
  B.
* `New.HasHodgeTateWeight`: The element y of C_p⊗T (over Z_p) has Hodge–Tate weight u:
  (j(g)⊗ρ(g))y = χ(j(g))^(−u)·y for all g in Γ, with χ the cyclotomic character.
* `New.Period.jump`: The multiplicity of the Hodge–Tate jump u at γ: the dimension over Q̄_p (zero
  if infinite) of the space `New.Period.hodgeTateMaps` of forms of weight u: γ-semilinear f :
  T → C_p with f(gx) = χ(g)^(−u)·g f(x) for g near 1.
* `New.Period.IsKilledBy`: The polynomial P over R kills (s, m): T is potentially crystalline and
  P(β_{s,m}) = 0 on B⊗T, the coefficients acting through T.
* `New.Period.linearFrob`: β_{s,m}: a chosen B-linear endomorphism of B⊗T agreeing with φ^m
  j(s) ⊗ ρ(s) on D_pcris(T), if one exists (arbitrary otherwise).

## Relation to the literature

Known result: Galois representation cut out of cohomology by a Hecke eigensystem, and the
Eichler-Shimura relation. Here the representation is a quotient of total cohomology rather than an
isotypic part. No dimension or semisimplicity is stated, only good reduction, annihilation by the
Hecke polynomial and the occurrence of given Hodge-Tate weights. Source: Deligne, Formes modulaires
et représentations l-adiques, Sém. Bourbaki 355 (1969), Thm 4.9; Harris and Taylor, The geometry and
cohomology of some simple Shimura varieties (2001), ch. VII; Wedhorn, Congruence relations on some
Shimura varieties, J. reine angew. Math. 524 (2000).
-/

/-!
## The largest quotient on which Hecke operators act by an eigensystem

In `New.Variety.IsEigenQuotient.isCrystalline`, `New.Variety.IsEigenQuotient.isKilledBy` and
`New.Variety.IsEigenQuotient.exists_sum_baseChange_eq_zero_of_jump_eq_zero`, the instance
`[OverGp Γ ℓ]` gives a map `toGp : Γ → Gal(ℚ̄_ℓ/ℚ_ℓ)` with open image. B denotes the period ring
`New.Period.Bmax`. In the notions glossed in the head, `T` is the module (`V i` or `ℚ̄_ℓ ^ N`), `j`
is `toGp`, and `(s, m)` is `(g, f)`.
-/

section EigenQuotient

namespace New.Variety

open Polynomial TensorProduct Period Submodule Module LinearMap IsScalarTower nonZeroDivisors
  ModuleCat.Algebra DFinsupp

variable {ℓ : ℕ} {Γ ι : Type*}
  {σ : Sort _} [ThePrime ℓ] [Group Γ] {V : ι → ModuleCat ℚ_[ℓ]}
  (ρ : ∀ i : ι, Representation ℚ_[ℓ] Γ (V i)) (T : ∀ i : ι, σ → End ℚ_[ℓ] (V i))
  (θ : σ → PadicAlgCl ℓ) {N : ℕ} (r : Γ →* GL (Fin N) (PadicAlgCl ℓ))
  (F : ∀ i : ι, V i →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ)

/-- `r` is the largest quotient on which `T` acts by `θ`: the `ℚ_ℓ`-linear maps
`F i : V i → ℚ̄_ℓ ^ N` intertwine `ρ i` with `matrixRep r` (the matrices `r g` acting on
`ℚ̄_ℓ ^ N`), have values that span, turn `T i s` into the scalar `θ s`, and are universal among the
families of maps to `ℚ̄_ℓ`-vector spaces that do so. -/
structure IsEigenQuotient : Prop where
  /-- The `F i` are equivariant. -/
  map_equivariant : ∀ (i : ι) (g : Γ) (x : V i), matrixRep r g (F i x) = F i (ρ i g x)
  /-- The values of the `F i` span `ℚ̄_ℓ ^ N`. -/
  span_range_eq_top : span (PadicAlgCl ℓ) (Set.range fun x : Σ i : ι, V i ↦ F x.1 x.2) = ⊤
  /-- `F i` turns `T i s` into the scalar `θ s`. -/
  map_T_eq_smul : ∀ (i : ι) (s : σ) (x : V i), F i (T i s x) = θ s • F i x
  /-- Every family `f` of maps to a `ℚ̄_ℓ`-vector space that turns each `T i s` into `θ s` factors
  through `F`. -/
  exists_factor : ∀ (M : Type) [AddCommGroup M] [Module (PadicAlgCl ℓ) M] [Module ℚ_[ℓ] M]
      [IsScalarTower ℚ_[ℓ] (PadicAlgCl ℓ) M] (f : ∀ i : ι, V i →ₗ[ℚ_[ℓ]] M),
    (∀ (i : ι) (s : σ) (x : V i), f i (T i s x) = θ s • f i x) →
    ∃ φ : (Fin N → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] M, ∀ (i : ι) (x : V i), φ (F i x) = f i x

variable {ρ T}

/-- If the operators `T i s` commute with `Γ`, the largest quotient on which they act by `θ`
exists, and it is continuous if the `ρ i` are. Continuity of `ρ i` is assumed in the form in
which it is used: `g ↦ f (ρ i g x)` is continuous for every `x` and every `ℚ_ℓ`-linear
`f : V i → ℚ̄_ℓ ^ N`, so no topology on `V i` is needed. -/
lemma exists_isEigenQuotient [Fintype ι] [∀ i, Module.Finite ℚ_[ℓ] (V i)]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (h_comm : ∀ (i : ι) (s : σ) (g : Γ), Commute (T i s) (ρ i g))
    (hρ_cont : ∀ (i : ι) (x : V i) {N : ℕ} (f : V i →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ),
      Continuous fun g : Γ ↦ f (ρ i g x)) :
    ∃ (N : ℕ) (r : Γ →* GL (Fin N) (PadicAlgCl ℓ))
        (F : (i : ι) → V i →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ),
      IsEigenQuotient (N := N) ρ T θ r F ∧ Continuous r := by
  classical
  -- Take the quotient of `ℚ̄_ℓ ⊗ ⨁ V i` by the span `S` of the `G i (T i s x) - θ s • G i x`, in a
  -- basis. The universal property gives the action of `Γ`, because `Γ` commutes with `T`.
  let G (i : ι) : V i →ₗ[ℚ_[ℓ]] PadicAlgCl ℓ ⊗[ℚ_[ℓ]] Π₀ i, V i :=
    mk ℚ_[ℓ] (PadicAlgCl ℓ) (Π₀ i, V i) 1 ∘ₗ lsingle (M := fun j : ι ↦ V j) i
  let S : Submodule (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[ℚ_[ℓ]] Π₀ i, V i) :=
    span (PadicAlgCl ℓ) {G i (T i s x) - θ s • G i x | (i) (s) (x)}
  let e := (finBasis (PadicAlgCl ℓ) ((PadicAlgCl ℓ ⊗[ℚ_[ℓ]] Π₀ i, V i) ⧸ S)).equivFun
  let F (i : ι) : V i →ₗ[ℚ_[ℓ]] Fin _ → PadicAlgCl ℓ :=
    (e.toLinearMap ∘ₗ S.mkQ).restrictScalars ℚ_[ℓ] ∘ₗ G i
  -- All of `IsEigenQuotient` except equivariance, phrased with the trivial representations.
  obtain ⟨-, h_span, h_eig, h_univ⟩ : IsEigenQuotient (Γ := Γ) 1 T θ 1 F := by
    refine ⟨by simp, ?_, ?_, fun M instAddCommGroup instModule instModuleQ instTower f hf ↦ ?_⟩
    · -- The quotient map by the span of the values kills every `F i x`, so it is zero.
      rw [← ker_mkQ (span ..), ker_eq_top, ← cancel_right e.surjective]
      ext i x
      exact (Submodule.Quotient.mk_eq_zero _).2 (subset_span ⟨⟨i, x⟩, rfl⟩)
    · -- `F i` turns `T i s` into `θ s`, since each `G i (T i s x) - θ s • G i x` lies in `S`.
      have h_mem_S (i : ι) (s : σ) (x : V i) : G i (T i s x) - θ s • G i x ∈ S :=
        subset_span ⟨i, s, x, rfl⟩
      simp [F, ← map_smul, ← Quotient.mk_smul, Submodule.Quotient.eq, h_mem_S]
    · -- The map induced by `f` on `ℚ̄_ℓ ⊗ ⨁ V i` kills `S`.
      have h_S_le : S ≤ ker ((lsum ℕ f).liftBaseChange (PadicAlgCl ℓ)) := by
        refine span_le.2 ?_
        rintro _ ⟨i, s, x, rfl⟩
        simp [G, hf]
      exact ⟨S.liftQ ((lsum ℕ f).liftBaseChange _) h_S_le ∘ₗ e.symm, by simp [F, G]⟩
  clear_value F
  -- `R g` is the map that the universal property attaches to the family `F i ∘ ρ i g`.
  have h_eig_comp (g : Γ) (i : ι) (s : σ) (x : V i) :
      F i (ρ i g (T i s x)) = θ s • F i (ρ i g x) := by
    rw [← h_eig, ← End.mul_apply (T i s), (h_comm i s g).eq, End.mul_apply]
  have h_act (g : Γ) : ∃ R : End (PadicAlgCl ℓ) (Fin _ → PadicAlgCl ℓ),
      ∀ (i : ι) (x : V i), R (F i x) = F i (ρ i g x) :=
    h_univ _ (fun i ↦ F i ∘ₗ ρ i g) (h_eig_comp g)
  choose R hR using h_act
  -- `R` is multiplicative: both sides agree on the values `F i x`, which span.
  have h_R_one : R 1 = 1 := ext_on_range h_span (by simp [hR])
  have h_R_mul (g g' : Γ) : R (g * g') = R g * R g' := ext_on_range h_span (by simp [hR])
  let R' : Γ →* End (PadicAlgCl ℓ) (Fin _ → PadicAlgCl ℓ) := ⟨⟨R, h_R_one⟩, h_R_mul⟩
  refine ⟨finrank (PadicAlgCl ℓ) (_ ⧸ S), (toMatrixAlgEquiv'.toMonoidHom.comp R').toHomUnits, F,
    ⟨by simp [R', hR, toMatrixAlgEquiv'], h_span, h_eig, h_univ⟩, ?_⟩
  -- The vectors `y` with `g ↦ R g y` continuous form a subspace containing all `F i x`.
  have h_gen (x : Σ i : ι, V i) : Continuous fun g : Γ ↦ R g (F x.1 x.2) :=
    (hρ_cont x.1 x.2 (F x.1)).congr fun g ↦ (hR g x.1 x.2).symm
  have h_cont (y : Fin _ → PadicAlgCl ℓ) : Continuous fun g : Γ ↦ R g y := by
    have h_top : ⊤ ≤ (continuousSubmodule ..).comap (pi R) :=
      h_span.ge.trans (span_le.2 (Set.range_subset_iff.2 h_gen))
    exact h_top (mem_top (x := y))
  exact .of_coeHom_comp (.matrix_transpose (continuous_pi fun l ↦ h_cont _))

variable {θ r F} (h : IsEigenQuotient ρ T θ r F) {s : Finset ℕ} {m : ℕ → ℤ} {d : ℕ → ℕ}
  (t : ℕ → σ) [OverGp Γ ℓ] (hρ : ∀ i : ι, IsCrystalline (ρ i))

include h hρ

/-- Let `r` with the maps `F i` be the largest quotient on which `T` acts by `θ` (hypothesis `h`).
If every `ρ i` is crystalline (hypothesis `hρ`), then so is the representation `g ↦ r g` on
`ℚ̄_ℓ ^ N`. -/
lemma IsEigenQuotient.isCrystalline : IsCrystalline (matrixRep r) := by
  -- It is enough that each `1 ⊗ y` lies in the span of the fixed periods. These `y` are closed
  -- under addition, and the vectors `c • F i x` generate additively.
  obtain ⟨h_equiv, h_span, -⟩ := h
  refine isAdmissible_of_one_tmul_mem_span fun y ↦
    closure_induction (hx := eq_top_iff'.1 h_span y) (by simp)
      (by simp +contextual [tmul_add, add_mem]) ?_
  rintro c _ ⟨⟨i, x⟩, rfl⟩
  -- `c • F i` is an equivariant map from the crystalline representation `ρ i`.
  exact (hρ i).periodTensorMap_mem_span_fixedPeriods (ρ' := matrixRep r) (f := c • F i)
    (by simp [← h_equiv]) (1 ⊗ₜ x)

/-- Let `r` with the maps `F i` be the largest quotient on which `T` acts by `θ` (hypothesis `h`),
and let the `ρ i` be crystalline (hypothesis `hρ`). Let `toGp` (from the instance `[OverGp Γ ℓ]`)
have open image. Let `toGp g` act on the residue field as `x ↦ x ^ (1 / ℓ ^ f)`. If
`∑ k ∈ s, m k • T (t k) ∘ β(g ^ d k)` vanishes on each `B ⊗ V i`, with `β` the linearised Frobenius
`linearFrob`, then the polynomial `∑ k ∈ s, m k θ (t k) X ^ d k` kills `β(g)` for `r`. -/
lemma IsEigenQuotient.isKilledBy {f : ℕ} {g : Γ} (hg : IsWeilPair (toGp g) f)
    (h_rel : ∀ (i : ι) (y : Bmax ⊗[ℤ_[ℓ]] V i),
      ∑ k ∈ s,
        m k •
          baseChange Bmax ((T i (t k)).restrictScalars ℤ_[ℓ])
            (linearFrob (ρ i) (g ^ d k) (d k * f) y) = 0) :
    IsKilledBy (matrixRep r) g f (∑ k ∈ s, C (m k * θ (t k)) * X ^ d k) := by
  -- Vectors `c • F i x` generate additively, so test the operator on `φ.baseChange _ (a ⊗ₜ x)`
  -- with `φ = c • F i`; there it equals the image under `φ` of the relation `h_rel`.
  have h_pcr : IsPotentiallyCrystalline (matrixRep r) :=
    (h.isCrystalline hρ).isPotentiallyCrystalline
  obtain ⟨h_equiv, h_span, h_eig, -⟩ := h
  refine ⟨h_pcr, AlgebraTensorModule.ext fun a y ↦ ?_⟩
  have hy : y ∈ span (PadicAlgCl ℓ) (Set.range fun x : Σ i : ι, V i ↦ F x.1 x.2) :=
    h_span.ge mem_top
  refine closure_induction (hx := hy) (by simp)
    (by simp +contextual only [tmul_add, map_add, implies_true]) ?_
  rintro c _ ⟨⟨i, x⟩, rfl⟩
  let φ : V i →ₗ[ℤ_[ℓ]] Fin N → PadicAlgCl ℓ := (c • F i).restrictScalars ℤ_[ℓ]
  have h_tmul : a ⊗ₜ[ℤ_[ℓ]] (c • F i x) =
      φ.baseChange Bmax (a ⊗ₜ x) :=
    (φ.baseChange_tmul a x).symm
  -- `linearFrob` is natural for the equivariant map `φ`, and multiplicative in `(g, f)`.
  have h_frob (n : ℕ) (z : Bmax ⊗[ℤ_[ℓ]] V i) :
      (linearFrob (matrixRep r) g f ^ n) (φ.baseChange _ z) =
        φ.baseChange _ (linearFrob (ρ i) (g ^ n) (n * f) z) := by
    rw [← linearFrob_pow h_pcr hg,
      baseChange_linearFrob (hρ i).isPotentiallyCrystalline (hg.pow n) h_pcr φ
        (by simp [φ, ← h_equiv])]
  -- `φ` turns `T i (t k)` into the scalar `θ (t k)`.
  have h_coef (k : ℕ) (z : Bmax ⊗[ℤ_[ℓ]] V i) :
      coeffEnd (PadicAlgCl ℓ) _ (m k * θ (t k)) (φ.baseChange Bmax z) =
        φ.baseChange _ (m k • baseChange _ ((T i (t k)).restrictScalars ℤ_[ℓ]) z) := by
    refine z.inductionOn ?_ (by simp +contextual only [map_add, smul_add, implies_true])
    simp [h_eig, φ, smul_comm c, smul_smul]
  -- The operator at `φ (a ⊗ₜ x)` is the image under `φ` of the relation `h_rel` at `a ⊗ₜ x`.
  simp only [h_tmul, LinearMap.zero_apply]
  rw [← map_zero (φ.baseChange Bmax), ← h_rel i (a ⊗ₜ x)]
  simp only [eval₂_finsetSum, C_mul_X_pow_eq_monomial, eval₂_monomial, LinearMap.sum_apply,
    End.mul_apply, h_frob, h_coef, map_sum]

/-- Let `r` with the maps `F i` be the largest quotient on which `T` acts by `θ` (`h`), the `ρ i`
crystalline (`hρ`), `toGp` (from `[OverGp Γ ℓ]`) of open image, and the `T i s` commuting with each
other and with `Γ`. Let `γ : ℚ̄_ℓ → ℂ_ℓ` agree with `a ∈ Gal(ℚ̄_ℓ/ℚ_ℓ)`. If `u` is not a Hodge–Tate
jump of `r` at `γ`, some combination `c` of words in `σ` has (a) `c(a ∘ θ) = 1` and
(b) `c(T)` killing the vectors of Hodge–Tate weight `u` in each `ℂ_ℓ ⊗ V i`. -/
lemma IsEigenQuotient.exists_sum_baseChange_eq_zero_of_jump_eq_zero [Fintype ι]
    [∀ i, Module.Finite ℚ_[ℓ] (V i)] {γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]} {u : ℤ}
    {a : Gp ℓ} (ha : ∀ x : PadicAlgCl ℓ, γ x = a x)
    (hTρ : ∀ (i : ι) (s : σ) (g : Γ), Commute (T i s) (ρ i g))
    (hTT : ∀ (i : ι) (s t : σ), Commute (T i s) (T i t)) (h_jump : jump (matrixRep r) γ u = 0) :
    ∃ c : List σ →₀ PadicAlgCl ℓ,
      -- (a) the combination `c` of words takes the value `1` at `a ∘ θ`
      (c.sum fun (L : List σ) (z : PadicAlgCl ℓ) ↦ z * (L.map (a ∘ θ)).prod) = 1 ∧
      -- (b) at `T i` it kills the vectors of weight `u`
      ∀ (i : ι) (y : ℂ_[ℓ] ⊗[ℤ_[ℓ]] V i),
        HasHodgeTateWeight (ρ i) u y →
        (c.sum fun (L : List σ) (z : PadicAlgCl ℓ) ↦
            z • ((L.map (T i)).prod.restrictScalars ℤ_[ℓ]).baseChange ℂ_[ℓ]) y = 0 := by
  classical
  -- Words in `T` act by composition on the finite-dimensional space of families of forms of weight
  -- `u`. There is no joint eigenvector for `a ∘ θ`, so `exists_words_comb_eq_zero` gives `c`
  -- killing this space. Then pair `c(T) y` with a basis of forms, each of some weight.
  obtain ⟨h_equiv, h_span, -, h_univ⟩ := h
  let Φ (v : ℤ) (L : List σ) :
      End (PadicAlgCl ℓ) (∀ i, hodgeTateMaps (ρ i) (toAlgHom ..) v) :=
    piMap fun i ↦ hodgeTateMaps.pull (L.map (T i)).prod
      (Filter.Eventually.of_forall fun g x ↦ by
        have h : Commute (L.map (T i)).prod ((ρ i) g) :=
          Commute.list_prod_left _ _ fun y hy ↦ by
            obtain ⟨s, -, rfl⟩ := List.mem_map.mp hy
            exact hTρ i s g
        simpa only [mul_apply_eq_comp] using LinearMap.congr_fun h.eq x)
  have h_alg : Algebra.IsAlgebraic ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.isAlgebraic ℚ_[ℓ] ℤ_[ℓ]⁰
  have h_no_eigen (f : ∀ i : ι, hodgeTateMaps (ρ i) (toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ]) u)
      (hf : ∀ s : σ, Φ u [s] f = (a ∘ θ) s • f) : f = 0 := by
    -- By the universal property of the quotient, `f` factors through a `γ`-semilinear form `φ`,
    -- which has weight `u` for `r` and so vanishes.
    obtain ⟨φ, hφ⟩ : ∃ φ : (Fin N → PadicAlgCl ℓ) →ₛₗ[(γ : PadicAlgCl ℓ →+* ℂ_[ℓ])] ℂ_[ℓ],
        ∀ (i : ι) (x : V i), φ (F i x) = (f i).val x := by
      -- let `ℚ̄_ℓ` act on `ℂ_ℓ` through `γ`, so that a `γ`-semilinear form is linear
      let := γ.toModule
      have h_eig (i : ι) (s : σ) (x : V i) : (f i).val (T i s x) = γ (θ s) * (f i).val x := by
        have h_f_apply : ((Φ u [s] f) i).val x = (((a ∘ θ) s • f) i).val x := by rw [hf s]
        simpa [Φ, hodgeTateMaps.pull, ha, Algebra.smul_def] using! h_f_apply
      -- the instances are passed by hand, since `ℂ_ℓ` carries another action of `ℚ̄_ℓ`
      obtain ⟨φ, hφ⟩ := @h_univ ℂ_[ℓ] _ _ _ (.of_algHom (γ.extendScalarsOfIsLocalization _ _⁰))
        (fun i ↦ ⟨(f i).val.toAddHom, by simp [Algebra.smul_def]⟩) h_eig
      exact ⟨⟨φ.1, φ.2⟩, hφ⟩
    have h_mem : φ ∈ hodgeTateMaps (matrixRep r) γ u :=
      mem_hodgeTateMaps_of_span h_span fun ⟨i, x⟩ ↦ by simpa [↓h_equiv, ← hφ] using! (f i).prop x
    ext
    simp [← hφ, jump_eq_zero_iff.1 h_jump φ h_mem]
  have h_comm (s t : σ) : Commute (Φ u [s]) (Φ u [t]) := by
    -- Both sides apply the same form to `x` moved by `T j s` and `T j t`, which commute.
    ext i f j x
    exact congrArg _ (LinearMap.congr_fun (hTT j s t).eq.symm x)
  obtain ⟨c, h_one, h_kill⟩ := exists_words_comb_eq_zero (Φ u) (by aesop) h_comm h_no_eigen
  refine ⟨c, h_one, fun i y hy ↦ ?_⟩
  -- A basis `b` of the forms on `V i`, with `b l` of weight `w l` (`hb`).
  obtain ⟨-, w, -, -, b, hb, -⟩ :=
    (hρ i).isPotentiallyCrystalline.exists_isHodgeTateFrame (finBasis ..) (toAlgHom ..)
  -- `Λ` is the pairing of `e ⊗ₜ x` with a form `z`, with value `e * z x`.
  let Λ : ℂ_[ℓ] ⊗[ℤ_[ℓ]] V i →ₗ[ℂ_[ℓ]]
      (V i →ₛₗ[(toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ] : ℚ_[ℓ] →+* ℂ_[ℓ])] ℂ_[ℓ]) →ₗ[ℂ_[ℓ]] ℂ_[ℓ] :=
    liftBaseChange ℂ_[ℓ]
      (.restrictScalars ℤ_[ℓ] (S := ℚ_[ℓ]) ⟨(b.constr ℕ b).flip.toAddHom, by simp⟩)
  set cT := c.sum fun (L : List σ) (z : PadicAlgCl ℓ) ↦
    z • ((L.map (T i)).prod.restrictScalars ℤ_[ℓ]).baseChange ℂ_[ℓ]
  have h_basis (l : Fin (finrank ℚ_[ℓ] (V i))) : Λ (cT y) (b l) = 0 := by
    -- Move `c(T)` to the form: `z = b l ∘ c(T)` has the weight `w l` of `b l`.
    let z : hodgeTateMaps (ρ i) (toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ]) (w l) :=
      c.sum (fun L e ↦ e • Φ (w l) L) (Pi.single i ⟨b l, hb l⟩) i
    have h_adj : Λ.flip (b l) ∘ₗ cT = Λ.flip z :=
      AlgebraTensorModule.ext (by simp [Λ, z, cT, Φ, hodgeTateMaps.pull, Finsupp.sum])
    rw [← flip_apply, ← comp_apply, h_adj]
    obtain rfl | hw := eq_or_ne (w l) u
    · -- For `w l = u`, the combination `c(Φ u)` is zero, so `z = 0`.
      have h_z : z = 0 := by simp only [z, h_kill, LinearMap.zero_apply, Pi.zero_apply]
      simp [h_z]
    -- For `w l ≠ u` the pairing of `y` with `z` transforms by two different powers of the
    -- cyclotomic character, so it vanishes by Tate's theorem.
    obtain ⟨_, e, x, rfl⟩ := y.exists_sum_tmul_eq
    refine tate_eq_zero_of_cyclotomicGp_twist (neg_injective.ne hw) (nhds_one_le_map_nearOne Γ
      ((Filter.eventually_all.mpr fun k ↦ z.prop (x k)).mono fun g hg ↦ ?_))
    -- Pair both sides of the weight condition `hy g` with `z`.
    have h_pair : Λ (tensorAction ℂ_[ℓ] (toGp g) (ρ i g) (∑ k, e k ⊗ₜ[ℤ_[ℓ]] x k)) z =
        Λ ((cyclotomicGp (toGp g) ^ (-u)).val • ∑ k, e k ⊗ₜ[ℤ_[ℓ]] x k) z :=
      congrArg (fun y' ↦ Λ y' z) (hy g)
    simpa [Λ, hg, Finset.smul_sum, tensorAction] using h_pair
  -- Every linear form on `ℂ_ℓ ⊗ V i` is the pairing with some form.
  refine (forall_dual_apply_eq_zero_iff ℂ_[ℓ] _).1 fun φ ↦ ?_
  -- The form on `V i` that `φ` restricts to, as a `ℚ_ℓ`-semilinear map.
  let ψ : V i →ₛₗ[(toAlgHom ℤ_[ℓ] ℚ_[ℓ] ℂ_[ℓ] : ℚ_[ℓ] →+* ℂ_[ℓ])] ℂ_[ℓ] :=
    ⟨(((liftBaseChangeEquiv _).symm φ).extendScalarsOfIsLocalization ℤ_[ℓ]⁰ ℚ_[ℓ]).toAddHom,
      by simp [Algebra.smul_def]⟩
  have hφ : φ = Λ.flip ψ := by
    ext
    simp [Λ, ψ]
  rw [hφ, flip_apply, b.ext (f₁ := Λ (cT y)) (f₂ := 0) h_basis, LinearMap.zero_apply]

end New.Variety

end EigenQuotient

/-!
## The Galois representation attached to a Hecke eigensystem of a model

The result `New.Variety.Model.exists_galois_rep` builds a Galois representation from a system `θ` of
Hecke eigenvalues. In the proof, this representation is the largest quotient
(`New.Variety.IsEigenQuotient`) of the `ℓ`-adic cohomology of the base of a `New.Variety.Model` on
which the Hecke operators act by `θ`. The Hecke polynomial comes from the congruence relation of the
model. The jumps come from the Lefschetz formula and the Hodge–Tate map.
-/

section GaloisRep

open Matrix Polynomial New GaloisRep Period Variety Finset Module IsLocalization Submodule
  ellAdicCohom LinearMap Flat Filter IsEigenQuotient ModuleCat.Algebra Int

open scoped NumberField

/-- If `R` is the localization of `𝓞 E` at a set `M` of denominators prime to `w`, then `R` is
integral at every place `A` of `Ω` above `w`. -/
lemma New.Variety.algebraMap_mem_of_isLocalization {E : Type} [Field E] [NumberField E]
    [Algebra E Ω] {R : Subalgebra (𝓞 E) E} {M : Submonoid (𝓞 E)} [IsLocalization M R]
    {w : FinPlace E} (hM : M ≤ w.asIdeal.primeCompl) {A : ClosurePlace} (hA : IsPlaceOver A w)
    (x : R) :
    algebraMap (CommRingCat.of R) Ω x ∈ A := by
  -- `x * m = c` with `c` in `𝓞 E` and a denominator `m ∈ M`, which is a unit at `A`
  obtain ⟨⟨c, m⟩, hx : x * algebraMap (𝓞 E) R m = algebraMap (𝓞 E) R c⟩ := surj M x
  have hm_unit : 1 ≤ A.valuation (algebraMap R Ω (algebraMap (𝓞 E) R m)) :=
    not_lt.mp fun hm_lt ↦ hM m.prop ((hA m).mp hm_lt)
  have h_le : A.valuation (algebraMap R Ω (x * algebraMap (𝓞 E) R m)) ≤ 1 := by
    rw [A.valuation_le_one_iff, hx]
    exact Cohomology.algebraMap_ringOfIntegers_mem A c
  refine A.mem_of_valuation_le_one _ (le_of_mul_le_of_one_le_left ?_ hm_unit)
  rwa [← map_mul, ← map_mul]

/-- Let `X` be a Kuga–Sato tower over `R` with base `Z`, at a neat level (`hN`), with `R` mapping
into `A` (`hR`). Let `T n` act on `V^n(Z)`, `n ≤ 2 * X.dimension`. Assume (`hT_word`) that for each
word `L` and each `b` spanned by `GUPlus`, at all large levels the coset sum of leg pull-backs over
`b * τ_L` equals the coset sum over `b` of pull-backs composed with `T_L`. Let `ε` identify `ℂ` with
the algebraic closure of `ℚ_[ℓ]` compatibly with `A`. If the combination of words `c(T)` kills all
vectors of Hodge–Tate weight `h` (`hc_kill`), then for every `b` in the Hecke algebra the product
`b * c(τ)` is `h`-null (`New.Variety.IsNullHecke`: its Lefschetz sums in weight `h` vanish). Here
`c(τ) = ∑ L, ε⁻¹ (c L) • τ_L` is the same combination of the Hecke elements. -/
lemma New.Variety.Model.isNullHecke_mul_of_kills_weight {E : Type} [Field E] [CMBase E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ : ℕ} [NeZero a] (hN : IsNeat (Fin a) 𝔑) [ThePrime ℓ]
    [Algebra E Ω] {A : ClosurePlace} [place : PadicPlaceEmbedding E A ℓ]
    (hR : ∀ x : CommRingCat.of R, algebraMap (CommRingCat.of R) Ω x ∈ A) (ε : ℂ ≃+* PadicAlgCl ℓ)
    (hε : ∀ y : E, ε (algebraMap E ℂ y) = place.e (algebraMap E Ω y))
    (T : ∀ n : Set.Iic (X.dimension + X.dimension),
      SafePlace 𝔑 × ℕ → End ℚ_[ℓ] ((ellAdicCohom (.of R) Ω n).obj (.op X.base)))
    (hT_word : ∀ (n : Set.Iic (X.dimension + X.dimension)) (L : List (SafePlace 𝔑 × ℕ)),
      ∀ b ∈ spanOn ℂ (GUPlus E (Fin a)),
        ∀ᶠ i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a)) in atTop,
        ∀ {N : Type 2} [AddCommGroup N] [Module ℂ N]
          (Ψ : ((ellAdicCohom (.of R) Ω n).obj (.op X.base) →ₗ[ℚ_[ℓ]]
            (ellAdicCohom (.of R) Ω n).obj (.op (X.cover i))) →+ N),
          cosetSum (fun q ↦ Ψ (X.legPullback (ellAdicCohom (.of R) Ω n) i q))
              (b * (L.map tauHecke).prod.val) =
            cosetSum (fun q ↦
              Ψ (X.legPullback (ellAdicCohom (.of R) Ω n) i q ∘ₗ (L.map (T n)).prod)) b)
    {h : ℕ} {c : List (SafePlace 𝔑 × ℕ) →₀ PadicAlgCl ℓ}
    (hc_kill : ∀ (n : Set.Iic (X.dimension + X.dimension))
      (y : TensorProduct ℤ_[ℓ] ℂ_[ℓ] ((ellAdicCohom (.of R) Ω n).obj (.op X.base))),
      HasHodgeTateWeight (galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n) h y →
        (c.sum fun (L : List (SafePlace 𝔑 × ℕ)) (z : PadicAlgCl ℓ) ↦
          z • ((L.map (T n)).prod.restrictScalars ℤ_[ℓ]).baseChange ℂ_[ℓ]) y = 0)
    (b : heckeAlgebra (Fin a) ℂ 𝔑) :
    IsNullHecke ν h (b * ∑ L ∈ c.support, ε.symm (c L) • (L.map tauHecke).prod) := by
  have Z_smooth := X.smooth
  have Z_proper := X.proper
  have W_projective := X.projective
  have W_reduced := X.isReduced
  have W_smooth i := (X.covering i).smoothOfRelativeDimension_baseChange X.dimension
  have Z_charted : IsCharted X.base Ω := ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  -- `ε` as the embedding of `ℂ` into the algebraic closure of `ℚ_[ℓ]`, for instance search
  let emb : EmbeddedInQpBar ℓ ℂ := { ε.toRingHom.toAlgebra with }
  -- By the Lefschetz formula it suffices to kill `∑_g (b c(τ))_g λ_h (u_g^* m_α^* x)` for
  -- Hodge classes `x`, where `m_α = X.mulMap α`, on levels `i` so deep that the words in `c` act
  -- through `T` (`hi`).
  have h_deep := c.support.eventually_all.mpr fun L _ ↦
    eventually_all.mpr fun n ↦ hT_word n L b.val b.prop.left
  refine X.isNullHecke_of_isNullFamily hN (h_deep.mono fun i hi α ↦
    woods_hole (hasAtlas_algPointsOf _) (hasAtlas_algPointsOf _) (X.projective i) fun hh q hq x ↦
      ?_)
  -- Hodge–Tate: `λ_h (u^* m_α^* x) = Θ (u^* v)` with `v` of weight `h`
  obtain ⟨v, Θ, hv_weight, hΘ⟩ := exists_hasHodgeTateWeight hR hε X.dimension ε.symm ε.right_inv
    (W := X.cover i) (x.map (freeAb.map ((algPoints E (CommRingCat.of R)).map (X.mulMap α))))
  let n : Set.Iic (X.dimension + X.dimension) := ⟨q + h, add_le_add hq hh⟩
  have h_word (L : List (SafePlace 𝔑 × ℕ)) (hL : L ∈ c.support) :=
    hi L hL n (.mk' (fun u ↦ Θ ((u.restrictScalars ℤ_[ℓ]).baseChange ℂ_[ℓ] v)) (by simp))
  -- the sum is `∑_L c_L ∑_g (b L(τ))_g Θ (u_g^* v) = ∑_g b_g Θ (u_g^* c(T) v) = 0`
  refine .trans ?_
    ((sum_congr rfl fun L hL ↦ congrArg (ε.symm (c L) • ·) (h_word L hL)).trans ?_)
  · simp [n, legPullback, ← hΘ, HodgeH.map_comp, cosetFn, cosetSum]
  · simpa [legPullback, Finsupp.linearCombination, Finsupp.sum, c.support.sum_comm,
      smul_comm (ε.symm _), cosetSum, baseChange_comp, smul_sum] using
      congr(cosetSum (fun g ↦ Θ (baseChange _ _ $(hc_kill n v hv_weight))) b.val)

open scoped Classical in
/-- Let `T` be Hecke operators on the cohomology groups `V^n(Z)` of the model `X` that
act through the legs of the levels `l w` (`hT`) and commute with the Galois action (`hT_gal`). Let
`A` be a place of `Ω` at which `R` is integral (`hR`) and the cohomology is crystalline
(`h_crys`), and let `(r, F)` be the largest quotient on which `T` acts by `ιℓ ∘ θ`, as a
representation of the decomposition group of `A` (`New.Variety.IsEigenQuotient`). If every member
of `J` is a weight `h ≥ 0` in which `θ` occurs, then every member of `J` is a Hodge–Tate jump of
`r` at `A` for the embedding `algebraMap E ℂ`. -/
lemma New.Variety.Model.jumpsRelAt_of_isEigenQuotient {E : Type} [Field E] [CMBase E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ : ℕ} [NeZero a] (hN : IsNeat (Fin a) 𝔑) [ThePrime ℓ]
    [Algebra E Ω] [PadicIso ℓ] (θ : SafePlace 𝔑 → ℕ → ℂ) (J : Multiset ℤ)
    (hJ_nonneg : ∀ u ∈ J, 0 ≤ u)
    (hJ_occurs : ∀ h : ℕ, (h : ℤ) ∈ J → OccursInWeight a ν θ h) {A : ClosurePlace}
    (hR : ∀ x : CommRingCat.of R, algebraMap (CommRingCat.of R) Ω x ∈ A)
    {l : SafePlace 𝔑 → Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a))}
    {T : ∀ n : Set.Iic (X.dimension + X.dimension),
      SafePlace 𝔑 × ℕ → End ℚ_[ℓ] ((ellAdicCohom (.of R) Ω n).obj (.op X.base))}
    (hT : ∀ n : Set.Iic (X.dimension + X.dimension),
      X.IsHeckeAction (ellAdicCohom (.of R) Ω n) l (T n))
    (hT_gal : ∀ (n : Set.Iic (X.dimension + X.dimension)) (s : SafePlace 𝔑 × ℕ) (g : Gal(Ω/E)),
      Commute (T n s) (galoisAction (.of R) Ω Gal(Ω/E) X.base n g))
    {N : ℕ} {r : Gal(Ω/E) →* GL (Fin N) (PadicAlgCl ℓ)}
    {F : ∀ n : Set.Iic (X.dimension + X.dimension),
      (ellAdicCohom (.of R) Ω n).obj (.op X.base) →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ}
    (h_cut : Variety.IsEigenQuotient
      (fun n : Set.Iic (X.dimension + X.dimension) ↦
        galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n) T
      (ιℓ ∘ ↿θ) (r.comp (decompGroup Gal(Ω/E) A).subtype) F)
    (h_crys : ∀ [PadicPlaceEmbedding E A ℓ] (n : ℕ),
      IsCrystalline (galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n)) :
    JumpsRelAt r A OccursIn (fun τ : E →+* ℂ ↦ if algebraMap E ℂ = τ then J else 0) := by
  have Z_smooth := X.smooth
  have Z_proper := X.proper
  have Z_charted : IsCharted X.base Ω := ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  intro place γ s hs u hu h_jump
  -- Jumps. If `h` were no jump, some polynomial `c` with `c(θ) = 1` would have `c(T)` killing all
  -- vectors of weight `h`; then every `b * c(τ)` is `h`-null, against `OccursInWeight`.
  obtain ⟨h_emb, hu_mem⟩ : algebraMap E ℂ =
      RingHom.comp ιℓ.symm (RingHom.comp ((s⁻¹ : Gp ℓ) : PadicAlgCl ℓ →+* PadicAlgCl ℓ)
        (place.e.comp (algebraMap E Ω))) ∧ u ∈ J := by
    simpa [apply_ite] using hu
  lift u to ℕ using hJ_nonneg u hu_mem with h
  let ε : ℂ ≃+* PadicAlgCl ℓ := ιℓ.trans s.toRingEquiv
  have hε (y : E) : ε (algebraMap E ℂ y) = place.e (algebraMap E Ω y) := by simp [h_emb, ε]
  obtain ⟨c, hc_one, hc_kill⟩ : ∃ c : List (SafePlace 𝔑 × ℕ) →₀ PadicAlgCl ℓ,
      (c.sum fun L z ↦ z * (L.map (s ∘ ιℓ ∘ ↿θ)).prod) = 1 ∧
      ∀ (n : Set.Iic (X.dimension + X.dimension))
        (y : TensorProduct ℤ_[ℓ] ℂ_[ℓ] ((ellAdicCohom (.of R) Ω n).obj (.op X.base))),
        HasHodgeTateWeight (galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n) h y →
          (c.sum fun L z ↦ z • ((L.map (T n)).prod.restrictScalars ℤ_[ℓ]).baseChange ℂ_[ℓ]) y =
            0 :=
    exists_sum_baseChange_eq_zero_of_jump_eq_zero h_cut (h_crys ·) hs (fun n s g ↦ hT_gal n s g)
      (fun n ↦ (hT n).commute) h_jump
  have hc_one' : ∑ L ∈ c.support, ε.symm (c L) * (L.map ↿θ).prod = 1 := by
    apply ε.injective
    simpa [ε, map_list_prod, Finsupp.sum] using hc_one
  exact hJ_occurs h hu_mem c.support (ε.symm ∘ c) hc_one' fun b ↦
    X.isNullHecke_mul_of_kills_weight hN hR ε hε T
      (fun n L _ hb ↦ (hT n).eventually_cosetSum_mul_prod ℂ L hb) hc_kill b

/-- Eichler–Shimura away from `ℓ`. Let the Hecke operators `T` on the cohomology groups `V^n(Z)` of
the model `X` act through the legs of the levels `l w` (`hT_pull`), whose pull-backs along the leg
`X.leg i ⟦1⟧` are injective (`h_inj`), and let `(r, F)` be the largest quotient on which `T` acts by
`ιℓ ∘ θ`. Let `A` lie above the safe place `w`, with `R` integral at `A` and `ℓ` a unit at `A`. Then
the Hecke polynomial of `θ` at `w` kills `r s` for every geometric Frobenius `s` at `A`. -/
lemma New.Variety.Model.aeval_heckePoly_eq_zero_of_isEigenQuotient {E : Type} [Field E] [CMBase E]
    {a d₀ : ℕ} [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ : ℕ} [NeZero a] [ThePrime ℓ] [Algebra E Ω]
    (M : Submonoid (𝓞 E)) [IsLocalization M R] [PadicIso ℓ] (θ : SafePlace 𝔑 → ℕ → ℂ)
    {w : SafePlace 𝔑} {A : ClosurePlace} (hA : IsPlaceOver A w.val.val)
    (hR : ∀ x : CommRingCat.of R, algebraMap (CommRingCat.of R) Ω x ∈ A)
    {l : SafePlace 𝔑 → Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a))}
    (hl : ∀ (w : SafePlace 𝔑) (U : Submodule (ResField w.val.val) (Fin a → ResField w.val.val)),
      invHeckeIsogeny w.val U ∈ X.legIndices (l w))
    (h_inj : ∀ (n : ℕ) (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a))),
      Function.Injective ((ellAdicCohom (.of R) Ω n).map (X.leg i ⟦1⟧).op))
    {T : ∀ n : Set.Iic (X.dimension + X.dimension),
      SafePlace 𝔑 × ℕ → End ℚ_[ℓ] ((ellAdicCohom (.of R) Ω n).obj (.op X.base))}
    (hT_pull : ∀ (n : Set.Iic (X.dimension + X.dimension)) (w : SafePlace 𝔑) (j : ℕ)
      (x : (ellAdicCohom (.of R) Ω n).obj (.op X.base)),
      ((ellAdicCohom (.of R) Ω n).map (X.leg (l w) ⟦1⟧).op).hom (T n (w, j) x) =
        ∑ c ∈ Finset.univ.filter
            fun c : Submodule (ResField w.val.val) (Fin a → ResField w.val.val) ↦
              finrank (ResField w.val.val) c = j,
          ((ellAdicCohom (.of R) Ω n).map
            (X.leg (l w) ⟦invHeckeIsogeny w.val c⟧).op).hom x)
    {N : ℕ} {r : Gal(Ω/E) →* GL (Fin N) (PadicAlgCl ℓ)}
    {F : ∀ n : Set.Iic (X.dimension + X.dimension),
      (ellAdicCohom (.of R) Ω n).obj (.op X.base) →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ}
    (h_eig : Variety.IsEigenQuotient
      (fun n : Set.Iic (X.dimension + X.dimension) ↦ galoisAction (.of R) Ω Gal(Ω/E) X.base n) T
        (ιℓ ∘ ↿θ) r F)
    {s : Gal(Ω/E)} (hs : IsFrob A w.val.val.q s⁻¹) (hℓ : A.valuation ℓ = 1) :
    Polynomial.aeval (r s : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ))
      (heckePoly w.val.val.q a fun j : ℕ ↦ ιℓ (θ w j)) = 0 := by
  have Z_smooth := X.smooth
  have Z_proper := X.proper
  have W_projective := X.projective
  have W_reduced := X.isReduced
  have W_smooth i := (X.covering i).smoothOfRelativeDimension_baseChange X.dimension
  have R_noetherian : IsNoetherianRing R := isNoetherianRing M R inferInstance
  have Z_charted_int : IsCharted X.base R := ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  have Z_charted : IsCharted X.base Ω := ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  have W_charted i : IsCharted (X.cover i) Ω :=
    ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  obtain ⟨hF_gal, hF_span, hF_hecke, -⟩ := h_eig
  -- the residue characteristic `t` with `N w = t ^ f`, and the congruence relation above `A`
  obtain ⟨t, f, -, ht_mem, ht_prime, hq⟩ := w.val.val.asIdeal.exists_prime_and_absNorm_eq_pow
  have t_prime : Fact t.Prime := ⟨ht_prime⟩
  have ht_val : A.valuation t < 1 := hA.valuation_natCast_lt_one_iff.mpr ht_mem
  have h_cong := X.congruence _ w.prop _ (algebraMap R Ω ⁻¹' A.nonunits) (fun c ↦ (hA c).mpr) (hl w)
  rw [heckePoly]
  norm_cast at h_cong ⊢
  -- on `F n x` the polynomial is `F n` of a combination of `T` and Frobenius, which vanishes after
  -- pull-back to the level `l w` by `congruence_relation`
  refine toLinAlgEquiv'.injective (ext_on_range hF_span fun ⟨n, x⟩ ↦ ?_)
  simp [↓C_mul', -cast_mul]
  -- `matrixRep r` and the eigenvalues, in the form that `hF_gal` and `hF_hecke` use
  have h_rep (g : Gal(Ω/E)) :
      toLinAlgEquiv' (r g : Matrix (Fin N) (Fin N) (PadicAlgCl ℓ)) = matrixRep r g := rfl
  have h_eigenvalue (j : ℕ) : ιℓ (θ w j) = (ιℓ ∘ ↿θ) (w, j) := rfl
  conv_lhs =>
    enter [2, j]
    rw [mul_smul, cast_smul_eq_zsmul, h_rep, ← map_pow (matrixRep r), hF_gal, h_eigenvalue,
      ← hF_hecke _ (w, j), ← map_zsmul]
  rw [← map_sum, congrArg (F n) (h_inj n (l w) ?_), map_zero]
  have hs_t : IsFrob A (t ^ f) s⁻¹ := by
    rw [← hq]
    exact hs
  simpa [hT_pull, sum_filter, sum_comm, (finrank_le _).trans_eq, smul_sum] using
    congruence_relation hR (by simpa [ValuationSubring.valuation_eq_one_iff]) ht_val hs_t _
      _ _ (h_cong hq) x

/-- Eichler–Shimura at `ℓ`. Let `T` act on `V^n(Z) = H^n(X.base)` as follows: over `Bmax`, `T(w, j)`
followed by pull-back along `X.leg (l w) ⟦1⟧` equals the sum of pull-backs along the legs at
`invHeckeIsogeny w c`, over subspaces `c` of dimension `j` (`hT_pull_cris`). Pull-backs along
`X.leg i ⟦1⟧` are injective (`h_inj`). Let `(r, F)` be the largest quotient on which `T` acts by
`ιℓ ∘ θ` for the decomposition group of `A` over the safe place `w`, with `R` integral at `A` and
crystalline cohomology. Then for `s` a geometric Frobenius at `A` and `(s, k)` a Weil pair, the
Hecke polynomial of `ιℓ ∘ θ` at `w` kills `decompRep r A` at `(s, k)`. -/
lemma New.Variety.Model.isKilledBy_heckePoly_of_isEigenQuotient {E : Type} [Field E] [CMBase E]
    {a d₀ : ℕ} [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ : ℕ} [NeZero a] [ThePrime ℓ] [Algebra E Ω]
    (M : Submonoid (𝓞 E)) [IsLocalization M R] [PadicIso ℓ] (θ : SafePlace 𝔑 → ℕ → ℂ)
    {w : SafePlace 𝔑} {A : ClosurePlace} (hA : IsPlaceOver A w.val.val)
    (hR : ∀ x : CommRingCat.of R, algebraMap (CommRingCat.of R) Ω x ∈ A)
    {l : SafePlace 𝔑 → Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a))}
    (hl : ∀ (w : SafePlace 𝔑) (U : Submodule (ResField w.val.val) (Fin a → ResField w.val.val)),
      invHeckeIsogeny w.val U ∈ X.legIndices (l w))
    (h_inj : ∀ (n : ℕ) (i : Finset (nonZeroDivisors (𝓞 E) × GUPlus E (Fin a))),
      Function.Injective ((ellAdicCohom (.of R) Ω n).map (X.leg i ⟦1⟧).op))
    {T : ∀ n : Set.Iic (X.dimension + X.dimension),
      SafePlace 𝔑 × ℕ → End ℚ_[ℓ] ((ellAdicCohom (.of R) Ω n).obj (.op X.base))}
    (hT_pull_cris : ∀ (n : Set.Iic (X.dimension + X.dimension)) (w : SafePlace 𝔑) (j : ℕ)
      (x : TensorProduct ℤ_[ℓ] Bmax ((ellAdicCohom (.of R) Ω n).obj (.op X.base))),
      (((ellAdicCohom (.of R) Ω n).map (X.leg (l w) ⟦1⟧).op).hom.restrictScalars ℤ_[ℓ]).baseChange
          Bmax (((T n (w, j)).restrictScalars ℤ_[ℓ]).baseChange Bmax x) =
        ∑ c ∈ Finset.univ.filter
            fun c : Submodule (ResField w.val.val) (Fin a → ResField w.val.val) ↦
              finrank (ResField w.val.val) c = j,
          (((ellAdicCohom (.of R) Ω n).map
            (X.leg (l w) ⟦invHeckeIsogeny w.val c⟧).op).hom.restrictScalars
              ℤ_[ℓ]).baseChange Bmax x)
    {N : ℕ} {r : Gal(Ω/E) →* GL (Fin N) (PadicAlgCl ℓ)}
    {F : ∀ n : Set.Iic (X.dimension + X.dimension),
      (ellAdicCohom (.of R) Ω n).obj (.op X.base) →ₗ[ℚ_[ℓ]] Fin N → PadicAlgCl ℓ}
    (h_cut : Variety.IsEigenQuotient
      (fun n : Set.Iic (X.dimension + X.dimension) ↦
        galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n) T
      (ιℓ ∘ ↿θ) (r.comp (decompGroup Gal(Ω/E) A).subtype) F)
    (h_crys : ∀ [PadicPlaceEmbedding E A ℓ] (n : ℕ),
      IsCrystalline (galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n))
    {s : Gal(Ω/E)} (hs : IsFrob A w.val.val.q s⁻¹) [place : PadicPlaceEmbedding E A ℓ]
    {hs' : s ∈ decompGroup Gal(Ω/E) A} {k : ℕ} (h_weil : IsWeilPair (place.toGp ⟨s, hs'⟩) k) :
    IsKilledBy (decompRep r A) ⟨s, hs'⟩ k (heckePoly w.val.val.q a fun j : ℕ ↦ ιℓ (θ w j)) := by
  have Z_smooth := X.smooth
  have Z_proper := X.proper
  have W_projective := X.projective
  have W_reduced := X.isReduced
  have W_smooth i := (X.covering i).smoothOfRelativeDimension_baseChange X.dimension
  have R_noetherian : IsNoetherianRing R := isNoetherianRing M R inferInstance
  have Z_charted_int : IsCharted X.base R := ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  have Z_charted : IsCharted X.base Ω := ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  have W_charted i : IsCharted (X.cover i) Ω :=
    ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  -- the residue characteristic `t` with `N w = t ^ f`, and the congruence relation above `A`
  obtain ⟨t, f, -, ht_mem, ht_prime, hq⟩ := w.val.val.asIdeal.exists_prime_and_absNorm_eq_pow
  have t_prime : Fact t.Prime := ⟨ht_prime⟩
  have ht_val : A.valuation t < 1 := hA.valuation_natCast_lt_one_iff.mpr ht_mem
  have h_cong := X.congruence _ w.prop _ (algebraMap R Ω ⁻¹' A.nonunits) (fun c ↦ (hA c).mpr) (hl w)
  rw [heckePoly]
  norm_cast at h_cong ⊢
  -- the same as away from `ℓ`, with the crystalline Frobenius
  have hk : w.val.val.q = ℓ ^ k := by
    refine h_weil.eq_pow_of_isFrob ?_
    rw [← map_inv]
    exact place.isFrob_iff.mpr hs
  refine h_cut.isKilledBy (w, ·) (h_crys ·) h_weil fun n y ↦ ?_
  have h_rel :=
    (isCrystalline_and_linearFrob_rel E hR n _ _ _ _ (h_cong hk) fun _ ↦ h_weil.pow _).2
  apply lTensor_preserves_injective_linearMap
    (((ellAdicCohom (.of R) Ω n).map (X.leg (l w) ⟦1⟧).op).hom.restrictScalars ℤ_[ℓ])
    (h_inj n (l w))
  simpa [← baseChange_eq_lTensor, hT_pull_cris, sum_filter, sum_comm, (finrank_le _).trans_eq,
    ↓LinearMap.sum_apply, smul_sum] using! LinearMap.congr_fun h_rel y

open scoped Classical in
/-- The Galois representation cut out of the cohomology of the model `X` by the system `θ` of Hecke
eigenvalues. Let `R` be the localization of `𝓞 E` at `M`, prime to every safe place, and `J` a set
of weights `h ≥ 0` in which `θ` occurs (`New.Variety.OccursInWeight`: no combination `c` of Hecke
words with `c(θ) = 1` makes every `b * c(τ)` `h`-null). Some continuous `ℓ`-adic representation `ρ`
then satisfies `IsSphericalAbove` at each safe place `w`: `ρ` is unramified or crystalline above
`w`, has each `h ∈ J` as a jump at `algebraMap E ℂ`, and the Hecke polynomial of `θ` at `w` kills
geometric Frobenius. -/
lemma New.Variety.Model.exists_galois_rep {E : Type} [Field E] [CMBase E] {a d₀ : ℕ}
    [HasQuadSubfield d₀ E] {𝔑 : 𝓞 E} {ν : ℕ} {R : Subalgebra (𝓞 E) E}
    (X : Model (Fin a) d₀ 𝔑 ν R) {ℓ : ℕ} [NeZero a] (hN : IsNeat (Fin a) 𝔑) [ThePrime ℓ]
    [Algebra E Ω] (M : Submonoid (𝓞 E))
    (hM : ∀ w : FinPlace E, IsSafe 𝔑 w → M ≤ w.asIdeal.primeCompl) [IsLocalization M R]
    [PadicIso ℓ] (θ : SafePlace 𝔑 → ℕ → ℂ) (J : Multiset ℤ) (hJ_nonneg : ∀ u ∈ J, 0 ≤ u)
    (hJ_occurs : ∀ h : ℕ, (h : ℤ) ∈ J → OccursInWeight a ν θ h) :
    ∃ ρ : PadicRep Gal(Ω/E) ℓ,
      Continuous ρ.rep ∧
      ∀ w : SafePlace 𝔑,
        IsSphericalAbove ρ.rep OccursIn
          (fun τ : E →+* ℂ ↦ if algebraMap E ℂ = τ then J else 0) w.val.val
          (heckePoly w.val.val.q a fun j : ℕ ↦ ιℓ (θ w j)) := by
  -- Let `T` be the Hecke operators on the cohomology `V^n(Z)`, `n ≤ 2 * X.dimension`, and `r` the
  -- largest quotient of their sum on which `T` acts by `ιℓ ∘ θ`. Each local clause except the
  -- jumps, which come from `OccursInWeight`, is known for `V^n(Z)` and passes to this quotient.
  have Z_smooth := X.smooth
  have Z_proper := X.proper
  have W_projective := X.projective
  have W_reduced := X.isReduced
  have W_smooth i := (X.covering i).smoothOfRelativeDimension_baseChange X.dimension
  have R_noetherian : IsNoetherianRing R := isNoetherianRing M R inferInstance
  have Z_charted_int : IsCharted X.base R := ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  have Z_charted : IsCharted X.base Ω := ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  have W_charted i : IsCharted (X.cover i) Ω :=
    ⟨(hasAtlas_algPointsOf X.dimension).exists_isCharting⟩
  -- pull-back along the leg `u₁ = X.leg i ⟦1⟧` is injective with image containing the invariants
  choose h_inj h_descent using fun n i ↦ transfer (X.covering i) ℓ n
  -- a level `l w` that carries all the Hecke legs `u_U` at `w`, for subspaces `U` over the residue
  -- field; there `u₁^* T (w, j) = ∑ u_U^*` over the `U` of dimension `j` (`hT_pull`)
  have h_level (w : SafePlace 𝔑) : ∃ i, ∀ U, invHeckeIsogeny w.val U ∈ X.legIndices i :=
    (eventually_all.mpr fun U ↦ (X.eventually_translate ∅ (invHeckeIsogeny_mem_GUPlus w.val U)).mono
      fun _ hi ↦ hi.left).exists
  choose l hl using h_level
  choose T hT using fun n : Set.Iic (X.dimension + X.dimension) ↦
    exists_isHeckeAction (h_inj n) (h_descent n) hl
  have hT_pull (n : Set.Iic (X.dimension + X.dimension)) := (hT n).legPullback_comp
  -- the same after extending scalars to `Bmax`; both identities are then put in pointwise form
  have hT_pull_cris n w j :=
    congr((baseChangeHom ℤ_[ℓ] Bmax .. ∘ₗ restrictScalarsₗ ..) $(hT_pull n w j))
  simp [LinearMap.ext_iff, -Subtype.forall, legPullback, heckeSum, baseChange_comp, cosetSum,
    cosetFn] at hT_pull_cris hT_pull
  -- `T` commutes with the Galois action: check after the injective pull-back to the level `l w`
  have hT_gal (n : Set.Iic (X.dimension + X.dimension)) (s : SafePlace 𝔑 × ℕ) (g : Gal(Ω/E)) :
      Commute (T n s) (galoisAction (.of R) Ω Gal(Ω/E) X.base n g) :=
    ext fun x ↦ h_inj n (l s.1) (by simp [hT_pull, map_galoisAction])
  -- the largest quotient `(r, F)` on which `T` acts by `ιℓ ∘ θ`
  obtain ⟨N, r, F, h_eig, hr⟩ :=
    exists_isEigenQuotient (ιℓ ∘ ↿θ) hT_gal (continuous_galoisAction · E)
  -- the local clause at each safe place `w`: unramified or crystalline, the jumps, and
  -- Eichler–Shimura away from `ℓ` and at `ℓ`
  refine ⟨⟨r⟩, hr, fun w A hA ↦ ?_⟩
  have hR (x : CommRingCat.of R) : algebraMap (CommRingCat.of R) Ω x ∈ A :=
    algebraMap_mem_of_isLocalization (hM _ w.prop) hA x
  -- `isCrystalline_and_linearFrob_rel` for the empty relation: the cohomology is crystalline
  have h_crys [PadicPlaceEmbedding E A ℓ] (n : ℕ) :
      IsCrystalline (galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n) :=
    (isCrystalline_and_linearFrob_rel E hR n (X.mulMap ∘ ![]) 0 1 0
      (by simp [CongruenceRelation, Cancels]) nofun).1
  -- the quotient is also one for the decomposition group of `A`
  have h_cut : Variety.IsEigenQuotient
      (fun n : Set.Iic (X.dimension + X.dimension) ↦
        galoisAction (.of R) Ω (decompGroup Gal(Ω/E) A) X.base n) T
      (ιℓ ∘ ↿θ) (r.comp (decompGroup Gal(Ω/E) A).subtype) F :=
    { h_eig with map_equivariant := fun n g x ↦ h_eig.map_equivariant n g x }
  -- the residue characteristic `t` of `w`, which is not a unit at `A`
  obtain ⟨t, -, -, ht_mem, ht_prime, -⟩ := w.val.val.asIdeal.exists_prime_and_absNorm_eq_pow
  have t_prime : Fact t.Prime := ⟨ht_prime⟩
  have ht_val : A.valuation t < 1 := hA.valuation_natCast_lt_one_iff.mpr ht_mem
  refine ⟨⟨fun hℓ s hs ↦ ?_, isCrystalline h_cut (h_crys ·)⟩,
    X.jumpsRelAt_of_isEigenQuotient hN θ J hJ_nonneg hJ_occurs hR hT hT_gal h_cut h_crys,
    fun s hs ↦ ⟨X.aeval_heckePoly_eq_zero_of_isEigenQuotient M θ hA hR hl h_inj hT_pull h_eig hs,
      X.isKilledBy_heckePoly_of_isEigenQuotient M θ hA hR hl h_inj hT_pull_cris h_cut h_crys hs⟩⟩
  · -- unramified: inertia acts trivially on the `V^n`, whose images span
    refine Units.ext (toLin'.injective (ext_on_range h_eig.span_range_eq_top fun x ↦
      (h_eig.map_equivariant x.fst s x.snd).trans ?_))
    rw [galoisAction_eq_one_of_inertia hR (by simpa
      [ValuationSubring.valuation_eq_one_iff]) ht_val hs]
    simp

end GaloisRep

end GrhPort6

-- Lib.ClassField.Grunwald
section GrhPort7

/-!
# Grunwald's theorem in prime degree and CM steps with prescribed local behaviour

The file studies continuous characters `χ : Γ → ℚ/ℤ` of absolute Galois groups `Γ = Gal(Ω/E)` (`Ω`
the algebraic closure; `New.EmbeddedNumberField E`: a number field with an embedding into `Ω`) of CM
fields `E` that are killed by a prime `p`, and the cyclic extensions of degree `p` they cut out.
Grunwald's theorem in prime degree produces such characters with prescribed local behaviour. If `E`
is stably unramified (here: `New.HasPrimitiveRoot5040 E`, a primitive 5040th root of unity lies in
`E`) and the symmetrised character is nonzero and kills inertia above `p`, the field cut out by the
symmetrised character is a step of degree `p` over `E`. Weil data lift to stably unramified CM
extensions `L` whose CM type restricts to that of `E` and whose relative different is prime to the
places fixed by conjugation. Together these results give a step of prime degree with Weil data and a
prescribed completion at a split place.

## Main definitions and results

* `New.grunwald`: a character of the finite ideles of a totally complex field, killed by `p`, agrees
  with a Galois character killed by `p` at finitely many given places, and on the units at every
  place whose norm is not prime.
* `New.QZChar.symmetrise`, `New.QZChar.abelianLift_symmetrise`: for a CM field, the character
  `g ↦ χ g + χ (gᶜ)`; on the Artin symbol of an idele `a` it is `χ a + χ (star a)`.
* `New.QZChar.stepField`: the fixed field of the kernel of `New.QZChar.symmetrise χ`. Instances show
  that it is CM, that a CM type of `E` extends to it (`New.CMTypeOver`) and that it inherits
  `New.HasPrimitiveRoot5040`.
* `New.isStep_stepField`: it is a step of degree `p` over `E` if `New.HasPrimitiveRoot5040 E` holds,
  `χ` is killed by a prime `p`, and `New.QZChar.symmetrise χ` is not zero and kills inertia above
  `p`.
* `New.nonempty_weilData_of_not_dvd_differentIdeal`: if `L` also satisfies
  `New.HasPrimitiveRoot5040`, then `L` has Weil data; in the construction `j` stays, `υ` is composed
  with the norm, and a new idele absorbs the relative different, which is assumed prime to the
  places fixed by conjugation.
* `New.GaloisRep.exists_isStepOfLocalChar`, `New.GaloisRep.exists_step_of_local_char`: given a split
  place `w` below `A` and a nontrivial tame character `χ` of `E_wˣ` killed by a prime `p`, a step
  `E' / E` of degree `p`, again with Weil data, cut out by the symmetrisation of a Galois character
  `ν` that is trivial at `w` and has symmetrisation `χ` there; the only place of `E'` above `w` is
  split and lies under `A`.

Notions from other files:
* `New.locIdele`: The homomorphism sending x ∈ K_v^× to the finite idele with component x at v and 1
  elsewhere; `New.ideleAt v` takes the component at v.
* `New.CMTypeOver`: a CM type of L that restricts to the given CM type of E; the embedding chosen at
  a place extends the one chosen at the place below.
* `New.WeilData`: Weil data on a stably unramified E. They consist of ȷ in E with ȷ = −ȷ̄, Im τȷ > 0
  for every τ in the CM type and (1 − ȷ⁻¹)/2 integral; a finite idele α for which the completed
  integers Ô are self-dual under (z, u) ↦ ψ_f(ȷαᾱzu); and a splitting character υ equal to −1 at
  uniformisers of the places w with w = w̄.

## Relation to the literature

Known result: Grunwald–Wang theorem in prime exponent. It is proved over a totally complex field,
and the character also agrees with the given one on units at all primes of degree above one. It
yields a CM extension of prime degree with prescribed tame completion at a split place. Source:
Artin–Tate, Class Field Theory (1968), ch. X; S. Wang, Grunwald–Wang theorem, an effective version,
arXiv 1401.0389 (2014).

See also `Lib.Weil.MixedModel.ZeroTerm`.
-/

namespace New

/-!
## Grunwald's theorem in prime degree and the symmetrised character

`New.QZChar Γ` is the group of continuous characters `Γ → ℚ/ℤ`, `New.QZChar.abelianLift χ` the
induced map on `Γ^ab` (written multiplicatively), `New.artinMap` the global Artin map on finite
ideles.
-/

section Grunwald

open NumberField QuotientGroup Subgroup QZChar Valued QZ Algebra Nat SUnit MonoidHom Fact

variable {E : Type} [Field E] [NumberField E] [Algebra E Ω]

/-- Let `p` be prime, `x ∈ Eˣ` not the `p`-th power of an element of `Eˣ`, and `r ∈ Ω` a `p`-th root
of `x`. Then some element of the absolute Galois group of `E` that fixes the `p`-th roots of unity
(it lies in the kernel of the cyclotomic character `New.cyclotomicCharMod Ω p`) moves `r`. -/
private lemma exists_mem_ker_cyclotomicCharMod_smul_ne_of_forall_pow_ne {p : ℕ} [Fact p.Prime]
    {x : Eˣ} (hx : ∀ z : Eˣ, z ^ p ≠ x) {r : Ω} (hr : r ^ p = algebraMap E Ω x) :
    ∃ g : Gal(Ω/E), g ∈ (cyclotomicCharMod Ω p).ker ∧ g • r ≠ r := by
  -- Otherwise `r` lies in the field `E(μ_p)` fixed by the kernel, whose degree over `E` is prime
  -- to `p`; the norm of `r` then shows that `x` is a `p`-th power in `E`.
  by_contra! h_fix
  have hp : p.Prime := Fact.out
  let H : Subgroup Gal(Ω/E) := (cyclotomicCharMod Ω p).ker
  have h_coprime : (Module.finrank E (fixedFieldOf H)).Coprime p := by
    have h_dvd : Module.finrank E (fixedFieldOf H) ∣ p - 1 :=
      calc Module.finrank E (fixedFieldOf H)
        _ = Nat.card (cyclotomicCharMod Ω p).range := by rw [finrank_fixedFieldOf, index_ker]
        _ ∣ Nat.card (ZMod p)ˣ := card_subgroup_dvd_card _
        _ = p - 1 := by rw [card_units, Nat.card_zmod]
    exact .of_dvd_left h_dvd (by simp [hp.one_le])
  let root : fixedFieldOf H := ⟨r, fun g ↦ h_fix g g.prop⟩
  have h_root : root ^ p = algebraMap E (fixedFieldOf H) x := Subtype.ext hr
  have h_norm : norm E root ^ p = (x : E) ^ Module.finrank E (fixedFieldOf H) := by
    rw [← map_pow, h_root, Algebra.norm_algebraMap]
  obtain ⟨z, hz : z ^ p = (x : E)⟩ :=
    (pow_mem_range_pow_of_coprime h_coprime (x : E)).mp ⟨norm E root, h_norm⟩
  exact hx (x.ofPow z hp.ne_zero hz) (Units.ext hz)

/-- Let `E` be totally complex and `ψ` a character of the finite ideles with values in `ℚ/ℤ`
(written multiplicatively), with open kernel and killed by `p`. Let `T` be a set of finite places
such that the principal ideles and the ideles that are units outside `T` (`New.idelesUnitOff T`)
generate all finite ideles, and let `U` be an open subgroup of the finite ideles that contains the
`p`-th powers of the ideles that are units outside `T`. If `ψ` is trivial on the principal ideles
in `U`, then some continuous character `χ` of the absolute Galois group, killed by `p`, has
`χ ∘ Art = ψ` on `U`. -/
private lemma exists_nsmul_eq_zero_abelianLift_artinMap_eq_of_apply_principalIdele_eq_one
    [IsTotallyComplex E] {p : ℕ} (ψ : (𝔸f E)ˣ →* Multiplicative QZ) (hψ_open : ψ.ker.IsOpen)
    (hψ_pow : ∀ a : (𝔸f E)ˣ, ψ a ^ p = 1) {T : Set (FinPlace E)}
    (h_sup : principalIdele.range ⊔ idelesUnitOff T = ⊤) {U : Subgroup (𝔸f E)ˣ}
    (hU_open : U.IsOpen) (h_pow_mem : ∀ b ∈ idelesUnitOff T, b ^ p ∈ U)
    (h_principal : ∀ x : Eˣ, principalIdele x ∈ U → ψ (principalIdele x) = 1) :
    ∃ χ : ↥(QZChar Gal(Ω/E)),
      p • χ = 0 ∧ ∀ a ∈ U, abelianLift χ (artinMap Gal(Ω/E) a) = ψ a := by
  -- As `ℚ/ℤ` is divisible, `ψ` on `U` extends to a character `θ` of the finite ideles that kills
  -- the principal ideles; by the existence theorem `θ` comes from a Galois character.
  have h_kill (a : U) (ha : U.subtype a ∈ principalIdele.range) : ψ.domRestrict U a = 1 := by
    obtain ⟨x, hx : principalIdele x = a⟩ := ha
    show ψ a = 1
    simpa [hx] using h_principal x (by simp [hx])
  obtain ⟨θ, hθ_rat : principalIdele.range ≤ θ.ker, hθ : ∀ a : U, θ a = ψ a⟩ :=
    -- the instance `DivisibleBy QZ ℤ` is not found for `Additive (Multiplicative QZ)`: pass it
    exists_monoidHom_extend (C := Multiplicative QZ) (d := instDivisibleByQZInt) U.subtype
      (ψ.domRestrict U) principalIdele.range h_kill
  -- `θ` is continuous: its kernel contains the open subgroup `ker ψ ⊓ U`.
  have h_le_ker : ψ.ker ⊓ U ≤ θ.ker := fun a ⟨ha_ker, ha_U⟩ ↦ (hθ ⟨a, ha_U⟩).trans ha_ker
  have hθ_cont : Continuous θ :=
    .of_isOpen_ker _ ((ψ.ker ⊓ U).isOpen_mono h_le_ker (hψ_open.inter hU_open))
  obtain ⟨μ, hμ_cont : Continuous μ,
    hμ : ∀ (a : (𝔸f E)ˣ) (g : Gal(Ω/E)), artinMap Gal(Ω/E) a = g → μ g = θ a⟩ :=
    exists_comp_artinMap Gal(Ω/E) θ hθ_cont fun x ↦ hθ_rat ⟨x, rfl⟩
  -- `θ ^ p` kills the principal ideles and the ideles that are units outside `T` (their `p`-th
  -- powers lie in `U`), and these two subgroups generate all finite ideles.
  have hθ_pow (a : (𝔸f E)ˣ) : θ a ^ p = 1 := by
    have h_rat : principalIdele.range ≤ (θ ^ p).ker := fun b hb ↦ by
      simp [mem_ker.mp (hθ_rat hb)]
    have h_units : idelesUnitOff T ≤ (θ ^ p).ker := fun b hb ↦ by
      have hθ_b : θ (b ^ p) = ψ (b ^ p) := hθ ⟨b ^ p, h_pow_mem b hb⟩
      simpa [hψ_pow] using hθ_b
    simpa using sup_le h_rat h_units (h_sup.ge (mem_top a))
  refine ⟨⟨μ, hμ_cont, μ.map_mul⟩, ?_, fun a ha ↦ ?_⟩
  · -- at `g`, `p • χ` takes the value `θ a ^ p = 1`, for an idele `a` whose Artin symbol is `g`
    refine Subtype.ext (funext fun g ↦ ?_)
    obtain ⟨a, ha⟩ := artinMap_surjective _ (g : TopologicalAbelianization Gal(Ω/E))
    change μ g ^ p = 1
    rw [hμ a g ha, hθ_pow]
  · obtain ⟨g, hg⟩ := mk_surjective (artinMap Gal(Ω/E) a)
    calc _ = μ g := (congrArg _ hg.symm).trans (abelianLift_mk _ g)
      _ = θ a := hμ a g hg.symm
      _ = ψ a := hθ ⟨a, ha⟩

omit [Algebra E Ω] in
/-- The idele `New.locIdele u x`, with single component `x` at `u`, is a unit outside `T` if `u ∈ T`
or if `x` is a local unit (`v x = 1`). -/
private lemma locIdele_mem_idelesUnitOff_of_mem_or_v_eq_one {T : Set (FinPlace E)} {u : FinPlace E}
    {x : (LocField u)ˣ} (hu : u ∈ T ∨ v x.val = 1) : locIdele u x ∈ idelesUnitOff T := by
  rcases hu with hu_T | hx_unit
  · refine mem_idelesUnitOff.mpr fun w hw ↦ ?_
    rw [locIdele_apply_of_ne (ne_of_mem_of_not_mem hu_T hw).symm x, map_one]
  · exact locIdele_mem_idelesUnitOff hx_unit

/-- Grunwald's theorem in prime exponent. Let `E` be totally complex, `p` prime, `S` a finite set of
finite places, and `ψ` a character of the finite ideles with values in `ℚ/ℤ` (written
multiplicatively), with open kernel and killed by `p`; it need not be trivial on `Eˣ`. Then some
continuous character `χ` of the absolute Galois group, killed by `p`, has `χ ∘ Art = ψ` on the
ideles `New.locIdele u x` with single component `x` at `u`. This holds for all `x` if `u ∈ S`, and
for local units `x` (`v x = 1`) if the norm `u.q` of `u` (the size of its residue field) is not
prime. -/
lemma grunwald [IsTotallyComplex E] {p : ℕ} {S : Set (FinPlace E)} (hp : p.Prime)
    (hS : Set.Finite S) (ψ : (𝔸f E)ˣ →* Multiplicative QZ) (hψ_open : ψ.ker.IsOpen)
    (hψ_pow : ∀ a : (𝔸f E)ˣ, ψ a ^ p = 1) :
    ∃ χ : ↥(QZChar Gal(Ω/E)),
      -- (a) the Galois character `χ` is killed by `p`
      p • χ = 0 ∧
      -- (b) `χ` agrees with `ψ` at places of `S` and on units at places of non-prime norm
      ∀ (u : FinPlace E) (x : (LocField u)ˣ),
        u ∈ S ∨ ¬u.q.Prime ∧ v x.val = 1 →
        abelianLift χ (artinMap Gal(Ω/E) (locIdele u x)) = ψ (locIdele u x) := by
  -- Enlarge `S` to `T` such that the principal ideles and the units outside `T` generate. For each
  -- class `q` of `T`-units modulo `p`-th powers that `ψ` does not kill, Chebotarev gives a place
  -- `w q` where `q` is not a local `p`-th power. Then `ψ` kills the principal ideles in the open
  -- group `U` of ideles that are units outside `T` and `p`-th powers at every `w q`, and
  -- `exists_nsmul_eq_zero_abelianLift_artinMap_eq_of_apply_principalIdele_eq_one` applies to `U`.
  have h_fact : Fact p.Prime := ⟨hp⟩
  obtain ⟨T, hT_fin, hST, h_sup : principalIdele.range ⊔ idelesUnitOff T = ⊤⟩ :=
    exists_superset_sup_idelesUnitOff_eq_top hS
  -- the `T`-units are finitely generated, so there are finitely many classes `q`
  obtain ⟨h_fg : Module.Finite ℤ (Additive (T.unit E)), -⟩ := dirichlet_unit_theorem hT_fin
  let N : Subgroup (T.unit E) := (powMonoidHom p).range
  obtain ⟨h_index_ne : N.index ≠ 0, -⟩ :=
    index_range_pow_eq (Y := T.unit E) (n := p) (mod_cast cokerKerIndex_eq_pow_finrank)
  have h_N_fin : N.FiniteIndex := N.finiteIndex_iff.mpr h_index_ne
  let H : Subgroup Gal(Ω/E) := (cyclotomicCharMod Ω p).ker
  -- `r a`: a chosen `p`-th root of `a` in `Ω`
  choose r hr using Variety.IsAbsIntegrallyClosed.exists_pow_eq (A := Ω) p
  -- An `x` not killed by `ψ` is no `p`-th power in `E`, so some element of `H` moves its root.
  have h_moves (x : Eˣ) (hx : ψ (principalIdele x) ≠ 1) :
      ((H : Set Gal(Ω/E)) \ {g | g • r (algebraMap E Ω x) = r (algebraMap E Ω x)}).Nonempty := by
    have h_not_pow : ∀ z : Eˣ, z ^ p ≠ x := fun z hz ↦
      hx (by rw [← hz, map_pow, map_pow, hψ_pow])
    exact exists_mem_ker_cyclotomicCharMod_smul_ne_of_forall_pow_ne h_not_pow (hr _)
  -- `Q`: the classes of `T`-units modulo `p`-th powers whose chosen representative `ψ` does not
  -- kill; `ρ q`: the chosen root of that representative; `W q`: the elements of `H` that move it
  let Q : Type := {q : T.unit E ⧸ N // ψ (principalIdele q.out) ≠ 1}
  let ρ (q : Q) : Ω := r (algebraMap E Ω (q.val.out : Eˣ))
  let W (q : Q) : Set Gal(Ω/E) := (H : Set Gal(Ω/E)) \ {g | g • ρ q = ρ q}
  -- Chebotarev: for each `q` a place `w q ∉ T` of prime norm, a place `A q` of `Ω` over it, and a
  -- Frobenius `σ q` at `A q` that lies in `W q`.
  have h_cheb (q : Q) : ∃ w ∉ T, w.q.Prime ∧ ∃ A : ClosurePlace, IsPlaceOver A w ∧
      ∃ σ ∈ W q, IsFrob A w.q σ ∧ ∀ τ : Gal(Ω/E), IsFrob A w.q τ → τ ∈ W q := by
    -- `W q` is open: `H` is open and the set of elements that fix `ρ q` is closed
    have h_H_open : IsOpen (H : Set Gal(Ω/E)) := Fact.out
    exact chebotarev (h_H_open.sdiff (isClosed_setOf_smul (ρ q) fun y ↦ y = ρ q))
      (h_moves _ q.prop) hT_fin
  choose w hwT hw_prime A hA σ hσ h_frob using h_cheb
  -- `R q`: the ideles that are `p`-th powers at `w q`; `U`: the ideles in every `R q` that are
  -- units outside `T`
  let R (q : Q) : Subgroup (𝔸f E)ˣ := (powMonoidHom p).range.comap (ideleAt (w q))
  let U : Subgroup (𝔸f E)ˣ := idelesUnitOff T ⊓ iInf R
  have h_principal (x : Eˣ) (hx : principalIdele x ∈ U) : ψ (principalIdele x) = 1 := by
    by_contra h_ne
    -- The representative of the class of `x` is `x * y ^ p`; it is a `p`-th power at its own place
    -- `w q`, so the decomposition group in `H` fixes its root, against the choice of `σ q`.
    obtain ⟨hx_units, hx_R : principalIdele x ∈ iInf R⟩ := hx
    let xT : T.unit E := ⟨x, principalIdele_mem_idelesUnitOff.mp hx_units⟩
    obtain ⟨⟨_, y, rfl⟩, h_out : (xT : T.unit E ⧸ N).out = xT * y ^ p⟩ := mk_out_eq_mul N xT
    have hq_ne : ψ (principalIdele ((xT : T.unit E ⧸ N).out : Eˣ)) ≠ 1 := by
      simpa [h_out, hψ_pow] using h_ne
    let q : Q := ⟨xT, hq_ne⟩
    have h_loc_pow : principalIdele q.val.out ∈ R q := by
      rw [show (q.val.out : Eˣ) = x * y ^ p from congrArg Subtype.val h_out, map_mul]
      exact mul_mem (mem_iInf.mp hx_R q) (by simp [R])
    obtain ⟨hσ_H : σ q ∈ H, hσ_moves : σ q • ρ q ≠ ρ q⟩ := hσ q
    obtain ⟨⟨hσ_decomp : σ q ∈ decompGroup Gal(Ω/E) (A q), -⟩, -⟩ := h_frob q
    exact hσ_moves
      ((hA q).smul_root_eq_of_local_pow h_loc_pow (hr _) (σ q) hσ_decomp (mem_ker.mp hσ_H))
  have hR_open (q : Q) : (R q).IsOpen :=
    (isOpen_of_forall_pow_mem hp.ne_zero fun y ↦ mem_range.mpr ⟨y, rfl⟩).preimage_of_continuous
  have hU_open : U.IsOpen := by
    simpa [U, Subgroup.IsOpen] using
      (isOpen_idelesUnitOff T).inter (isOpen_iInter_of_finite hR_open)
  have h_pow_mem (b : (𝔸f E)ˣ) (hb : b ∈ idelesUnitOff T) : b ^ p ∈ U := by
    simp [U, R, pow_mem hb]
  obtain ⟨χ, hχ_pow, hχ_eq : ∀ a ∈ U, abelianLift χ (artinMap Gal(Ω/E) a) = ψ a⟩ :=
    exists_nsmul_eq_zero_abelianLift_artinMap_eq_of_apply_principalIdele_eq_one ψ hψ_open hψ_pow
      h_sup hU_open h_pow_mem h_principal
  refine ⟨χ, hχ_pow, fun u x hu ↦ hχ_eq (locIdele u x) ?_⟩
  -- `locIdele u x ∈ U`: it is a unit outside `T`, and `u` is none of the `w q`, which lie outside
  -- `T` and have prime norm.
  have h_ne (q : Q) : w q ≠ u := by
    rintro rfl
    rcases hu with hu_S | ⟨hu_not_prime, -⟩
    · exact hwT q (hST hu_S)
    · exact hu_not_prime (hw_prime q)
  refine ⟨locIdele_mem_idelesUnitOff_of_mem_or_v_eq_one (hu.imp (fun hu_S ↦ hST hu_S) And.right),
    mem_iInf.mpr fun q ↦ ?_⟩
  show ideleAt (w q) (locIdele u x) ∈ (powMonoidHom p).range
  rw [ideleAt_locIdele_of_ne (h_ne q) x]
  exact one_mem _

variable [IsCMField E] (χ : QZChar Gal(Ω/E))

/-- For a character `χ` of the absolute Galois group of a CM field, the character
`g ↦ χ g + χ (gᶜ)`, where `gᶜ` is the conjugate of `g` by complex conjugation (`New.conjGal`). -/
noncomputable abbrev QZChar.symmetrise : ↥(QZChar Gal(Ω/E)) :=
  χ + comap ⟨conjGal, continuous_conjGal⟩ χ

/-- For a `ℚ/ℤ`-valued character `χ` of `Gal(Ω/E)`, the character `exp (2πi χ ∘ Art)` of the
finite ideles of `E`. -/
noncomputable abbrev QZChar.ideleChar : (𝔸f E)ˣ →* ℂˣ :=
  expUnit.comp ((abelianLift χ).comp (artinMap Gal(Ω/E)))

/-- The value of `New.QZChar.symmetrise χ` at `g` is `χ g + χ (gᶜ)`. -/
private lemma QZChar.symmetrise_val_apply (g : Gal(Ω/E)) :
    (symmetrise χ).val g = χ.val g + χ.val (conjGal g) := rfl

/-- On the Artin symbol of an idele `a`, the symmetrised character `New.QZChar.symmetrise χ` takes
the value of `χ` at `a` times the value of `χ` at the conjugate idele `star a`. -/
lemma QZChar.abelianLift_symmetrise (a : (𝔸f E)ˣ) :
    abelianLift (symmetrise χ) (artinMap Gal(Ω/E) a) =
      abelianLift χ (artinMap Gal(Ω/E) a) * abelianLift χ (artinMap Gal(Ω/E) (star a)) := by
  obtain ⟨g, hg⟩ := mk_surjective (artinMap Gal(Ω/E) a)
  -- the Artin symbol of `star a` is the class of `conjGal g`
  rw [← hg, artinMap_star g hg.symm]
  simp [symmetrise_val_apply, ofAdd_add]

end Grunwald

/-!
## The CM field cut out by the symmetrised character, and when it is a step

`New.HasPrimitiveRoot5040 E`: `E` contains a primitive root of unity of order `5040`.
`New.IsStep E' μ`: among other things `[E' : E]` is prime and `μ (z z̄) = 1` exactly when `z` is a
norm from `E'` times an element of `Eˣ`.
-/

section StepField

open NumberField Ideal Algebra ComplexEmbedding Cohomology Subgroup QZChar QZ FractionalIdeal
  RingOfIntegers

variable {E : Type} [Field E] [EmbeddedNumberField E]

section

variable [IsCMField E] (χ : QZChar Gal(Ω/E))

/-- The extension of the CM field `E` inside `Ω` cut out by the character `g ↦ χ g + χ (gᶜ)`, that
is, the fixed field of its kernel. -/
noncomputable abbrev QZChar.stepField : IntermediateField E Ω := fixedFieldOf (ker (symmetrise χ))

/-- The field `New.QZChar.stepField χ` is a CM field: the complex conjugation `cmConj` of `Ω` maps
it to itself and restricts on it to complex conjugation under every embedding into `ℂ`. -/
instance : IsCMField (stepField χ) := by
  refine isCMField_of_forall_exists_conj E fun y ↦ ⟨⟨cmConj y, fun g ↦ ?_⟩, fun φ ↦ ?_⟩
  · -- `cmConj y` is fixed by `g`, since `y` is fixed by `conjGal g`, which is again in the kernel
    have h_conj : conjGal g.val ∈ ker (symmetrise χ) := by
      have hg_ker : χ.val g.val + χ.val (conjGal g.val) = 0 := g.prop
      show χ.val (conjGal g.val) + χ.val (conjGal (conjGal g.val)) = 0
      rwa [conjGal_conjGal, add_comm]
    have h_fix : conjGal g.val • (y : Ω) = y := y.prop ⟨conjGal g.val, h_conj⟩
    -- `conjGal g` acts as `cmConj ∘ g ∘ cmConj`
    have h_conjGal_smul : conjGal g.val • (y : Ω) = cmConj (g.val • cmConj (y : Ω)) := rfl
    show g.val • cmConj (y : Ω) = cmConj (y : Ω)
    rw [← cmConj_cmConj (g.val • cmConj (y : Ω)), ← h_conjGal_smul, h_fix]
  · -- Extend `φ` to `J` on `Ω`. Then `J ∘ cmConj` and the conjugate of `J` agree on `E`, so they
    -- differ by some `g`. As `conjGal g * g = 1`, this `g` lies in the kernel and fixes `y`.
    rw [← lift_comp_algebraMap Ω φ]
    let J : Ω →+* ℂ := lift Ω φ
    have h_agree : (J.comp cmConj).comp (algebraMap E Ω) = (star J).comp (algebraMap E Ω) := by
      ext e
      simpa using map_star_complex (J.comp _) _
    obtain ⟨g, hg⟩ : ∃ g : Gal(Ω/E), ∀ x : Ω, J.comp cmConj (g • x) = star J x :=
      exists_apply_smul_eq_of_comp_algebraMap_eq _ (J.comp cmConj) (star J) h_agree
    -- by `hg` at `cmConj (g • x)` and at `x`, `J` agrees at `(conjGal g * g) • x` and at `x`
    have h_inv : conjGal g * g = 1 := by
      ext x
      have hg_x := hg x
      have hg_conj := hg (cmConj (g • x))
      simp_all [← J.injective.eq_iff, conjGal]
    have hg_ker : g ∈ ker (symmetrise χ) := map_mul_eq_one (toHom χ) (mul_eq_one_symm h_inv)
    have h_fix : g • (y : Ω) = y := y.prop ⟨g, hg_ker⟩
    have h_conj_emb : J.comp cmConj (g • (y : Ω)) = star J (y : Ω) := hg y
    rwa [h_fix] at h_conj_emb

end

open scoped Classical in
open InfinitePlace in
/-- A CM type of `E` extends to `New.QZChar.stepField χ`: at each infinite place take the embedding
whose restriction to `E` is the embedding chosen at the place below. -/
noncomputable instance [CMType E] (χ : QZChar Gal(Ω/E)) : CMTypeOver E (stepField χ) where
  -- Of the two embeddings at `u`, take the one that restricts to the chosen embedding below.
  Φ u :=
    let e : stepField χ →+* ℂ := u.embedding
    if e.comp (algebraMap E (stepField χ)) = Φ (u.comap (algebraMap E (stepField χ))) then
      e
    else
      star e
  mk_Φ := by aesop
  eq_chosen_iff := by grind [embedding_mk_eq, Φ_mk_eq_or_star_eq, comap_mk, conjugate_comp,
    star_star]

variable [IsCMField E] (χ : QZChar Gal(Ω/E))

/-- `New.QZChar.stepField χ` contains the image of a primitive `5040`-th root of unity of `E`. -/
instance [h : HasPrimitiveRoot5040 E] : HasPrimitiveRoot5040 (stepField χ) where
  exists_primitive_root := by
    obtain ⟨ζ, hζ : IsPrimitiveRoot ζ 5040⟩ := h.exists_primitive_root
    exact ⟨algebraMap E (stepField χ) ζ, hζ.map_of_injective (algebraMap E (stepField χ)).injective⟩

/-- If `New.QZChar.symmetrise χ` kills the inertia groups at the places `A : ClosurePlace` of `Ω`
(valuation subrings) over (`IsPlaceOver`) the prime of `E` below `u`, then `u` does not divide the
different of `New.QZChar.stepField χ` over `E`. -/
lemma QZChar.not_dvd_differentIdeal_stepField {u : FinPlace (stepField χ)}
    (h_inertia : ∀ {A : ClosurePlace},
      IsPlaceOver A (u.below E) → inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ)) :
    ¬u.asIdeal ∣ differentIdeal (𝓞 E) (𝓞 (stepField χ)) := by
  -- Take a place of `Ω` over `u`. Its inertia group lies in the kernel of `symmetrise χ`, which
  -- cuts out `stepField χ`, so the ramification index of `u` is one.
  have h_below : IsPlaceOver (placeOver u) (u.below E) := u.isPlaceOver_placeOver.isPlaceOver_below
  obtain ⟨-, h_unram_of_le, -⟩ :=
    h_below.ramification_in_tower (ker (symmetrise χ)) u.isPlaceOver_placeOver
  have h_one : u.asIdeal.ramificationIdx (𝓞 E) = 1 := h_unram_of_le (h_inertia h_below)
  exact not_dvd_differentIdeal_iff.mpr (ramificationIdx_eq_one_iff.mp h_one)

/-- Suppose that `New.QZChar.stepField χ` has degree `p` over `E` and that `New.QZChar.symmetrise χ`
kills the inertia groups at the places above `p`. Then the trace from the integers of
`New.QZChar.stepField χ` to the integers of `E` is onto. -/
private lemma range_intTrace_stepField_eq_top {p : ℕ} (h_rank : Module.finrank E (stepField χ) = p)
    (h_unram : ∀ {A : ClosurePlace} {u : FinPlace E}, IsPlaceOver A u → ↑p ∈ u.asIdeal →
      inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ)) :
    (intTrace (𝓞 E) (𝓞 (stepField χ))).range = ⊤ := by
  -- Otherwise all traces lie in a prime `u` of `E`. It contains `tr 1 = p`, so a prime `P` above
  -- `u` is unramified; yet `P` divides the different.
  by_contra h_ne
  obtain ⟨u, hu : LinearMap.range (intTrace (𝓞 E) (𝓞 (stepField χ))) ≤ u.asIdeal⟩ :=
    (IsDedekindDomain.HeightOneSpectrum.ideal_ne_top_iff_exists (not_isField E) _).mp h_ne
  -- `tr 1 = [stepField χ : E] = p`
  have h_trace_one : intTrace (𝓞 E) (𝓞 (stepField χ)) 1 = (p : 𝓞 E) :=
    ext (by simp [algebraMap_intTrace (L := stepField χ), trace_apply, map_one, h_rank])
  have hp_mem : (p : 𝓞 E) ∈ u.asIdeal := hu ⟨1, h_trace_one⟩
  obtain ⟨P, rfl⟩ := FinPlace.comap_surjective (algebraMap E (stepField χ)) u
  refine not_dvd_differentIdeal_stepField χ (fun h_place ↦ h_unram h_place hp_mem)
    (dvd_iff_le.mpr ?_)
  -- `P` contains the different if the traces of `P⁻¹` are integers
  rw [differentialIdeal_le_iff (K := E) (L := stepField χ) P.ne_bot]
  rintro _ ⟨x, hx, rfl⟩
  -- `tr x` is integral: as `u / u = 1`, it suffices that `tr x * u ⊆ u`
  let u : FractionalIdeal (nonZeroDivisors (𝓞 E)) E := (P.below E).asIdeal
  have hu_ne : u ≠ 0 := coeIdeal_ne_zero.mpr (P.below E).ne_bot
  suffices h_div : trace E (stepField χ) x ∈ u / u by
    rw [div_self hu_ne] at h_div
    exact coe_one.le h_div
  -- for `a ∈ u ⊆ P`, `x * a` is an integer `z`, and `tr z = tr x * a` lies in `u`
  refine (mem_div_iff_of_ne_zero hu_ne).mpr ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨z, -, hz : algebraMap (𝓞 (stepField χ)) (stepField χ) z =
      x * algebraMap (𝓞 (stepField χ)) (stepField χ) (algebraMap (𝓞 E) (𝓞 (stepField χ)) a)⟩ :=
    (mem_inv_iff (coeIdeal_ne_zero.mpr P.ne_bot)).mp hx _ ⟨_, ha, rfl⟩
  refine ⟨_, hu ⟨z, rfl⟩, ?_⟩
  -- `z = x * a`, so `tr z = tr x * a`
  show algebraMap (𝓞 E) E (intTrace (𝓞 E) (𝓞 (stepField χ)) z) =
    trace E (stepField χ) x * algebraMap (𝓞 E) E a
  rw [algebraMap_intTrace (L := stepField χ), hz]
  simp [algebraMap_eq_smul_one]

/-- Let `E` be a CM field containing a primitive 5040th root of unity (`New.HasPrimitiveRoot5040`),
and let `p` be prime. Write `New.QZChar.symmetrise χ` for the character `g ↦ χ g + χ gᶜ`, where `gᶜ`
is the conjugate of `g` by complex conjugation. Suppose that (a) `p • χ = 0`, (b)
`New.QZChar.symmetrise χ` is not zero, and (c) it kills the inertia groups at the places above `p`.
Then the field `New.QZChar.stepField χ`, the fixed field of the kernel of `symmetrise χ`, has degree
`p` over `E`. It is a step (`New.IsStep`: a CM field Galois of prime degree over `E`, with an
integer of trace `1`) for the Hecke character `New.QZChar.ideleChar χ = exp (2πi χ ∘ Art)`. This
character has open kernel, is trivial on `Eˣ`, and is `1` at `z z̄` exactly when `z` is a principal
idele times a norm from the field. -/
lemma isStep_stepField [HasPrimitiveRoot5040 E] {p : ℕ} (hp : Nat.Prime p) (hχ : p • χ = 0)
    (hχ_sym_ne : symmetrise χ ≠ 0)
    (h_unram : ∀ {A : ClosurePlace} {u : FinPlace E}, IsPlaceOver A u → ↑p ∈ u.asIdeal →
      inertiaGroup Gal(Ω/E) A ≤ ker (symmetrise χ)) :
    IsStep (stepField χ) (ideleChar χ) ∧ Module.finrank E (stepField χ) = p := by
  have h_fact : Fact p.Prime := ⟨hp⟩
  -- The degree is the order of the image of `symmetrise χ`, a nontrivial group inside the
  -- `p`-torsion of `ℚ/ℤ`, which is the image of `ZMod p`.
  have h_rank : Module.finrank E (stepField χ) = p := by
    have hχ_apply (g : Gal(Ω/E)) : p • χ.val g = 0 := by
      simpa using congrFun (congrArg Subtype.val hχ) g
    have h_range : (toHom (symmetrise χ)).range ≤ (ofZMod p).toMultiplicative.range := by
      rintro _ ⟨g, rfl⟩
      exact exists_ofZMod (a := χ.val g + χ.val (conjGal g)) (by simp [hχ_apply])
    have h_dvd : (toHom (symmetrise χ)).ker.index ∣ p :=
      calc (toHom (symmetrise χ)).ker.index
        _ = Nat.card (toHom (symmetrise χ)).range := index_ker _
        _ ∣ Nat.card (ofZMod p).toMultiplicative.range := card_dvd_of_le h_range
        _ ∣ Nat.card (Multiplicative (ZMod p)) := card_range_dvd _
        _ = p := Nat.card_zmod p
    have h_ne_one : (toHom (symmetrise χ)).ker.index ≠ 1 := by
      -- otherwise the kernel is everything, and `symmetrise χ` vanishes
      intro h_one
      refine hχ_sym_ne (Subtype.ext (funext fun g ↦ ?_))
      have hg_ker : g ∈ (toHom (symmetrise χ)).ker := (index_eq_one.mp h_one).ge (mem_top g)
      exact ofAdd_eq_one.mp (MonoidHom.mem_ker.mp hg_ker)
    rw [finrank_fixedFieldOf, (hp.dvd_iff_eq h_ne_one).mp h_dvd]
  -- The trace on integers is onto, since the places above `p` are unramified.
  have h_trace : (intTrace (𝓞 E) (𝓞 (stepField χ))).range = ⊤ :=
    range_intTrace_stepField_eq_top χ h_rank h_unram
  subst h_rank
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · -- the kernel of `ideleChar χ` contains that of `χ ∘ Art`, which is open
    exact isOpen_mono (expUnit.ker.ker_le_comap _)
      (continuous_iff_forall_isOpen_ker_comp.mp continuous_artinMap χ)
  · -- the Artin map kills principal ideles, total positivity being void in the CM field `E`
    simp [artinMap_principalIdele_eq_one_of_isTotallyPositive,
      isTotallyPositive_of_isTotallyComplex]
  · -- `ideleChar χ (z * star z)` is `expUnit` of `symmetrise χ` at the Artin symbol of `z`; this
    -- is `1` exactly on the norm group of `stepField χ` (`abelianLift_artinMap_eq_one_iff`)
    intro z
    have h_sym : ideleChar χ (z * star z) =
        expUnit (abelianLift (symmetrise χ) (artinMap Gal(Ω/E) z)) := by
      simp [← abelianLift_symmetrise]
    rw [h_sym, expUnit_eq_one_iff, abelianLift_artinMap_eq_one_iff (symmetrise χ)]
    simp [isTotallyPositive_of_isTotallyComplex]
  · -- an integer `c` with `intTrace c = 1`
    obtain ⟨c, hc⟩ := (eq_top_iff_one _).mp h_trace
    exact ⟨c, by simp [← algebraMap_intTrace (A := 𝓞 E), hc]⟩

end StepField

end New

/-!
## Lifting Weil data to CM extensions unramified at non-split places

Weil data (`New.WeilData E`) on a CM field `E` consist of an element `j = -j̄` with positive
imaginary part under the CM type `Φ` and with `(1 - j⁻¹) / 2` integral, a finite idele `α` such that
`j α ᾱ` generates the inverse different, and a splitting character `υ` (`New.SplittingChar`) that is
`-1` at the uniformisers of the places fixed by conjugation.
-/

section WeilDataExtension

open NumberField WithZero Valued Ideal IsDedekindDomain HeightOneSpectrum FiniteMultiplicity Finset
  New WeilData RingHom

/-- Let the CM type of `L` restrict to that of `E` (`New.CMTypeOver E L`). Then the embedding `Φ u`
of `L` into `ℂ` that the CM type chooses at the infinite place `u` extends the embedding chosen at
the place of `E` below `u`. -/
lemma New.Φ_algebraMap_eq_Φ_comap {E L : Type} [Field E] [CMType E] [Field L] [Algebra E L]
    [h : CMTypeOver E L] (u : InfinitePlace L) (r : E) :
    Φ u (algebraMap E L r) = Φ (u.comap (algebraMap E L)) r := by
  have h_comp : (Φ u).comp (algebraMap E L) = Φ (u.comap (algebraMap E L)) := by
    simpa only [mk_Φ] using (h.eq_chosen_iff (Φ u)).mp (by rw [mk_Φ])
  exact RingHom.congr_fun h_comp r

/-- Let the CM type of `L` restrict to that of `E` (`New.CMTypeOver E L`), and let `w` be an
infinite place of `E`. The embeddings `Φ u` chosen at the places `u` of `L` above `w` are exactly
the embeddings of `L` that extend `Φ w`; so for `x` in `L` the product of the `Φ u x` is `Φ w` of
the norm of `x` from `L` to `E`. -/
lemma New.prod_Φ_eq_Φ_norm {E L : Type} [Field E] [CMType E] [Field L] [Algebra E L]
    [h : CMTypeOver E L] (w : InfinitePlace E) (x : L) :
    ∏ u : InfinitePlace L with u.comap (algebraMap E L) = w, Φ u x = Φ w (Algebra.norm E x) := by
  algebraize [Φ w]
  -- with `ℂ` an `E`-algebra through `Φ w`, the norm is the product over the `E`-embeddings
  have h_norm : Φ w (Algebra.norm E x) = ∏ σ : L →ₐ[E] ℂ, σ x :=
    Algebra.norm_eq_prod_embeddings E ℂ x
  rw [h_norm]
  have h_chosen (σ : L →ₐ[E] ℂ) : Φ (InfinitePlace.mk σ) = (σ : L →+* ℂ) := by
    rw [eq_comm, h.eq_chosen_iff]
    simp [algebraMap_toAlgebra]
  -- the bijection sends `u` to `Φ u` as an `E`-embedding, and an `E`-embedding `σ` to its place
  refine prod_bij' (fun u hu ↦ ⟨Φ u, fun r ↦ ?_⟩) (fun σ _ ↦ .mk σ) ?_ ?_ ?_
    (fun σ _ ↦ AlgHom.toRingHom_injective (h_chosen σ)) ?_
  · simp_all [algebraMap_toAlgebra, Φ_algebraMap_eq_Φ_comap] -- `Φ u` extends `Φ w`
  · simp
  · simp_all [algebraMap_toAlgebra] -- the place of an `E`-embedding lies above `w`
  · simp
  · simp

/-- Let the CM type of `L` restrict to that of `E` (`New.CMTypeOver E L`), and let `E` carry a
splitting character `υ` (`New.SplittingChar`: a unitary Hecke character with `υ x̄ = (υ x)⁻¹` that
is `∏ x_τ / |x_τ|` on ideles whose finite part is a unit of `Ô`). Then `L` has a splitting
character: `υ` composed with the norm of ideles from `L` to `E`, which at an infinite place `w` of
`E` is the product of the components at the places of `L` above `w`. -/
lemma New.nonempty_splittingChar_of_cmTypeOver {E L : Type} [Field E] [CMType E] [Field L]
    [Algebra E L] [CMTypeOver E L] [SplittingChar E] :
    Nonempty (SplittingChar L) := by
  -- the norm of adeles: at an infinite place, the product over the places above it
  let Nm : 𝔸 L →* 𝔸 E :=
    .prodMap (.pi fun w ↦ ∏ u with u.comap (algebraMap E L) = w, Pi.evalMonoidHom _ u)
      (adeleNorm E L)
  have hNm : Continuous Nm := by
    -- the finite part is the adele norm; the infinite part is a product of coordinate maps
    simp only [Nm, MonoidHom.coe_prodMap, continuous_prodMap_iff, continuous_adeleNorm, and_true,
      MonoidHom.pi, MonoidHom.finsetProd_apply, Pi.evalMonoidHom_apply, MonoidHom.coe_mk,
      OneHom.coe_mk]
    fun_prop
  refine ⟨{ υ := ⟨υ.val.comp ⟨Units.map Nm, hNm.units_map _⟩, fun y ⟨x, hx⟩ ↦ ?_⟩
            υ_unit := fun y hy ↦ ?_
            υ_star := fun y ↦ ?_ }⟩
  · -- trivial on `Lˣ`, as the norm of a principal idele is principal
    refine υ.prop _ ⟨Algebra.norm E x, .symm ?_⟩
    ext w <;> simp [Nm, ← hx, prod_Φ_eq_Φ_norm]
  · -- the value on ideles whose finite part is a unit of `Ô L`
    have h_unit_Nm :
        (Units.map Nm y).map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) ∈ (Ô E).units := by
      simp_all [Nm, adeleNorm_mem_Ô, Submonoid.mem_units_iff]
    change (υ.val (Units.map Nm y) : ℂ) = _
    rw [υ_unit (Units.map Nm y) h_unit_Nm]
    -- the infinite places of `L`, grouped by the place of `E` below them
    simp [Nm, prod_fiberwise]
  · -- the norm commutes with conjugation
    have h_star : Units.map Nm (star y) = star (Units.map Nm y) := by
      ext <;> simp [Nm, adeleNorm_star]
    exact (congrArg υ.val h_star).trans (υ_star _)

/-- The different of a CM field `L` is invariant under complex conjugation: a finite place `u`
and its conjugate `star u` have the same multiplicity in it. -/
lemma New.multiplicity_star_differentIdeal {L : Type} [Field L] [CMType L] (u : FinPlace L) :
    multiplicity (star u).asIdeal (differentIdeal ℤ (𝓞 L)) =
      multiplicity u.asIdeal (differentIdeal ℤ (𝓞 L)) := by
  -- Take an idele `g` with the order of the different at every place; `g y` is integral exactly
  -- when the different times `y` is, that is (`forall_ψf_mul_eq_one_iff`), when `ψf` is trivial on
  -- `Ô L * y`. As `ψf` is invariant under conjugation, `g * star g⁻¹` is integral, which bounds
  -- the multiplicity at `star u` by the one at `u`; the other bound is this one at `star u`.
  obtain ⟨g, hg_val, hg_dual⟩ : ∃ g : (𝔸f L)ˣ,
      (∀ u' : FinPlace L,
        v (g.val u') = exp (-(multiplicity u'.asIdeal (differentIdeal ℤ (𝓞 L)) : ℤ))) ∧
      ∀ y : 𝔸f L, (∀ c ∈ differentIdeal ℤ (𝓞 L), c • y ∈ Ô L) ↔ g.val * y ∈ Ô L := by
    obtain ⟨-, -, -, g, -, hg_val, hg_dual⟩ :=
      exists_reduction_and_idele_generator (E := L) (differentIdeal_ne_bot (A := ℤ))
    exact ⟨g, hg_val, hg_dual⟩
  have hg_star : g.val * star g⁻¹.val ∈ Ô L := by
    -- `ψf (a * g⁻¹) = 1` for integral `a`, as `g * g⁻¹ = 1` is integral
    have h_inv_dual : ∀ a ∈ Ô L, ψf L (a * g⁻¹.val) = 1 :=
      forall_ψf_mul_eq_one_iff.mpr ((hg_dual g⁻¹.val).mpr (by simp))
    refine (hg_dual _).mp (forall_ψf_mul_eq_one_iff.mp fun a ha ↦ ?_)
    -- conjugation: `ψf (a * star g⁻¹) = ψf (g⁻¹ * star a)`, and `star a` is integral
    rw [← ψf_star, star_mul', star_star]
    exact h_inv_dual (star a) (star_mem_Ô ha)
  have h_star_le (u' : FinPlace L) : multiplicity (star u').asIdeal (differentIdeal ℤ (𝓞 L)) ≤
      multiplicity u'.asIdeal (differentIdeal ℤ (𝓞 L)) := by
    simpa [hg_val, ← evalAt_apply _ g⁻¹.val, ← log_le_log] using mem_Ô.mp hg_star u'
  exact (h_star_le u).antisymm (by simpa only [star_star] using h_star_le (star u))

/-- Let `u` be a finite place of `L` that does not divide the relative different of `L / E`. Then
the multiplicity of `u` in the different of `L` is the ramification index of `u` over the place
`w` of `E` below it times the multiplicity of `w` in the different of `E`. -/
lemma New.multiplicity_differentIdeal_eq_ramificationIdx'_mul_of_not_dvd {E L : Type} [Field E]
    [NumberField E] [Field L] [NumberField L] [Algebra E L] (u : FinPlace L)
    (h_not_dvd : ¬u.asIdeal ∣ differentIdeal (𝓞 E) (𝓞 L)) :
    multiplicity u.asIdeal (differentIdeal ℤ (𝓞 L)) =
      (u.below E).asIdeal.ramificationIdx' u.asIdeal *
        multiplicity (u.below E).asIdeal (differentIdeal ℤ (𝓞 E)) := by
  -- the different of `L` is that of `E`, pushed to `L`, times the relative one, which is prime
  -- to `u`; the first factor has multiplicity `e * ord_w` at `u`
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 E) (𝓞 L),
    emultiplicity_mul u.prime, emultiplicity_eq_zero.mpr h_not_dvd]
  simp [emultiplicity_eq_multiplicity, ne_bot,
    emultiplicity_map_eq_ramificationIdx'_mul _ (u.below E).irreducible u.irreducible, prime,
    differentIdeal_ne_bot, of_prime_left]

/-- Let `E` carry Weil data and let the finite place `w` be fixed by complex conjugation. Then the
log of the valuation of `j` at `w` is the multiplicity of `w` in the different of `E` minus twice
the log of the valuation of `α` at `w` (this is the condition `self_dual` at `w`, where `α` and
`star α` have the same order). -/
lemma New.WeilData.log_valuation_j_of_star_eq {E : Type} [Field E] [CMType E] [WeilData E]
    (w : FinPlace E) (hw_fix : star w = w) :
    (w.valuation E j).log =
      multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) - 2 * (v (α.val w)).log := by
  have hα : v (α.val (star w)) = v (α.val w) := by rw [hw_fix]
  have h_ne : v ((algebraMap E (𝔸f E) j * α.val * star α.val : 𝔸f E) w) ≠ 0 := by
    rw [self_dual w]
    exact exp_ne_zero
  have h_log : (v ((algebraMap E (𝔸f E) j * α.val * star α.val : 𝔸f E) w)).log =
      (exp (multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) : ℤ)).log := by rw [self_dual w]
  -- `log` turns the self-duality at `w` into a sum of orders; `star α` has the order of `α` at `w`
  have h_sum : (w.valuation E j).log + (v (α.val w)).log + (v (α.val w)).log =
      multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) := by
    -- no factor vanishes, by `h_ne`
    have hα_ne : v (α.val w) ≠ 0 := by simp_all
    simpa [j_ne_zero, log_mul, hα, hα_ne] using h_log
  linarith

/-- Let `L / E` be an extension of CM fields with compatible CM types, where `E` carries Weil data
and `L` contains a primitive 5040th root of unity. Weil data consist of such a root of unity, an
element `ȷ = −ȷ̄` with `Im τȷ > 0` and `(1 − ȷ⁻¹)/2` integral, a finite idele making the integers
self-dual for the standard additive character, and a splitting character equal to `−1` at
uniformisers of places fixed by conjugation. If no finite prime of `L` fixed by complex conjugation
divides the relative different ideal of `𝓞 L` over `𝓞 E`, then `L` also carries Weil data. -/
lemma New.nonempty_weilData_of_not_dvd_differentIdeal {E L : Type} [Field E] [CMType E] [Field L]
    [Algebra E L] [h : CMTypeOver E L] [WeilData E] [HasPrimitiveRoot5040 L]
    (h_unram : ∀ u : FinPlace L, star u = u → ¬u.asIdeal ∣ differentIdeal (𝓞 E) (𝓞 L)) :
    Nonempty (WeilData L) := by
  -- Keep `j`, compose the splitting character with the norm, and choose a new idele `β`. With `g` a
  -- generator of the different, `s = j * g` has the same order at `u` and at `star u`, and an even
  -- order if `u = star u`; `β` cancels half of it at each of the two places, so `s * β * star β`
  -- has order `0` everywhere, which is the condition `self_dual`. The condition `υ_inert` holds
  -- for every splitting character, by class field theory for `L / L⁺`.
  -- `g`: an idele generating the different of `L` (`hg_val`: its order at each place)
  obtain ⟨-, -, -, g, -, hg_val, -⟩ :=
    exists_reduction_and_idele_generator (E := L) (differentIdeal_ne_bot (A := ℤ))
  obtain ⟨s, hs⟩ : IsUnit (algebraMap L (𝔸f L) (algebraMap E L j) * g.val) := by simp [j_ne_zero]
  have hs_ord (u : FinPlace L) : (v (s.val u)).log =
      (u.valuation L (algebraMap E L j)).log -
        multiplicity u.asIdeal (differentIdeal ℤ (𝓞 L)) := by
    simp [hs, hg_val, j_ne_zero, sub_eq_add_neg]
  have hs_star (u : FinPlace L) : (v (s.val (star u))).log = (v (s.val u)).log := by
    have hj : (star u).valuation L (algebraMap E L j) = u.valuation L (algebraMap E L j) := by
      simpa [← map_star_CM] using valuation_star u (algebraMap E L j)
    rw [hs_ord, hs_ord, hj, multiplicity_star_differentIdeal u]
  have hs_even (u : FinPlace L) (hu_fix : star u = u) : 2 ∣ (v (s.val u)).log := by
    let w : FinPlace E := u.below E
    have hw_fix : star w = w := by rw [← below_star, hu_fix]
    have hj : (w.valuation E j).log =
        multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) - 2 * (v (α.val w)).log :=
      WeilData.log_valuation_j_of_star_eq w hw_fix
    have h_tower : multiplicity u.asIdeal (differentIdeal ℤ (𝓞 L)) =
        w.asIdeal.ramificationIdx' u.asIdeal * multiplicity w.asIdeal (differentIdeal ℤ (𝓞 E)) :=
      multiplicity_differentIdeal_eq_ramificationIdx'_mul_of_not_dvd u (h_unram u hu_fix)
    refine ⟨-(w.asIdeal.ramificationIdx' u.asIdeal * (v (α.val w)).log), ?_⟩
    rw [hs_ord, h_tower, ← w.valuation_liesOver L, log_pow, hj,
      ← w.1.ramificationIdx'_eq_ramificationIdx u.1 w.ne_bot]
    push_cast
    ring
  -- an auxiliary order decides which of `u`, `star u` gets the larger half
  obtain ⟨h_linearOrder, -⟩ : ∃ _ : LinearOrder (FinPlace L), WellFoundedLT (FinPlace L) :=
    exists_wellFoundedLT (FinPlace L)
  -- `log v` of `β` at `u`: `(1 - log v (s u)) / 2` if `u < star u` in the auxiliary order, else
  -- `(-log v (s u)) / 2` (integer division)
  let halfOrder (u : FinPlace L) : ℤ := ((if u < star u then 1 else 0) - (v (s.val u)).log) / 2
  have h_half_eq_zero (u : FinPlace L) (h_one : v (s.val u) = 1) : halfOrder u = 0 := by
    grind [log_one]
  obtain ⟨β, hβ⟩ : ∃ β : (𝔸f L)ˣ, ∀ u : FinPlace L,
      β.val u = ↑((uniformizer u)⁻¹ ^ halfOrder u) :=
    exists_idele_eq_uniformizer_zpow halfOrder
      ((finite_setOf_valued_val_ne_one s).subset fun u h_ne_zero h_one ↦
        h_ne_zero (h_half_eq_zero u h_one))
  obtain ⟨h_splittingChar⟩ : Nonempty (SplittingChar L) :=
    nonempty_splittingChar_of_cmTypeOver (E := E)
  have h_star_j : star (algebraMap E L j) = -algebraMap E L j := by simp [← map_star_CM]
  have h_im_pos (u : InfinitePlace L) : 0 < (Φ u (algebraMap E L j)).im := by
    simp [Φ_algebraMap_eq_Φ_comap, im_pos]
  have h_integral : IsIntegral ℤ ((1 - (algebraMap E L j)⁻¹) / 2) := by
    simpa [map_ofNat] using map_isIntegral_int (algebraMap E L) isIntegral_traceOne
  refine ⟨{ j := algebraMap E L j, α := β, self_dual u := ?_
            star_j := h_star_j
            im_pos := h_im_pos
            isIntegral_traceOne := h_integral
            υ_inert := Cohomology.upsilon_atUniformizer_eq_neg_one }⟩
  rw [← exp_log (x := v ((algebraMap L (𝔸f L) (algebraMap E L j) * β.val * star β.val) u))
    (by simp [j_ne_zero, hβ]), exp_inj]
  -- `log v` of `j β β̄` at `u` is that of `j` plus the two halves at `u` and `star u`
  have h_log_eq : (v ((algebraMap L (𝔸f L) (algebraMap E L j) * β.val * star β.val : 𝔸f L) u)).log =
      (u.valuation L (algebraMap E L j)).log + halfOrder u + halfOrder (star u) := by
    simp [hβ, j_ne_zero]
  -- the two halves add up to `-(v (s u)).log`: exactly one gets the `1` if `u ≠ star u`, and the
  -- order is even if `u = star u`
  have h_halves : halfOrder u + halfOrder (star u) = -(v (s.val u)).log := by
    grind [star_star]
  rw [h_log_eq]
  linarith [h_halves, hs_ord u]

end WeilDataExtension

/-! ## A CM step of prime degree with prescribed completion at a split place -/

section GrunwaldStep

open New NumberField Valued QZChar

/-- Let `A` be a place of the algebraic closure `Ω` (a valuation subring), `w` a finite place of
`E`, `χ` a character of `E_wˣ` (`LocField w`) with values in `ℚ/ℤ`, `ν` a Galois character of `E`
with `E' = stepField ν` the fixed field of the kernel of `symmetrise ν`, and `u` a finite place of
`E'`. The predicate says that `E' / E` is a step (`New.IsStep`: CM, Galois of prime degree, an
integer of trace `1`, for `ideleChar ν = exp (2πi ν ∘ Art)`) of degree `p` and `E'` has Weil data,
that `u` is split, lies below `A` and is the only place of `E'` above `w`, and that under the local
Artin map at `w` the character `ν` is trivial and `symmetrise ν` is `χ`. -/
structure New.GaloisRep.IsStepOfLocalChar {E : Type} [Field E] [EmbeddedNumberField E] [CMType E]
    {w : FinPlace E} (A : ClosurePlace) (χ : (LocField w)ˣ →* Multiplicative QZ) (p : ℕ)
    (ν : QZChar Gal(Ω/E)) (u : FinPlace (stepField ν)) : Prop where
  /-- The field `E'` has Weil data. -/
  nonempty_weilData : Nonempty (WeilData (stepField ν))
  /-- The extension `E' / E`, with the idele character of `ν`, is a step. -/
  isStep : IsStep (stepField ν) (ideleChar ν)
  /-- The extension `E' / E` has degree `p`. -/
  finrank_eq : Module.finrank E (stepField ν) = p
  /-- The place `u` is split. -/
  isSplit : u.IsSplit
  /-- The place `u` is the only place of `E'` above `w`. -/
  below_eq_iff (u' : FinPlace (stepField ν)) : u'.below E = w ↔ u' = u
  /-- The place `u` lies below `A`. -/
  isPlaceOver : IsPlaceOver A u
  /-- Under the local Artin map at `w`, the character `ν` is trivial. -/
  abelianLift_artinAt (x : (LocField w)ˣ) : abelianLift ν (artinAt Gal(Ω/E) w x) = 1
  /-- Under the local Artin map at `w`, the character `symmetrise ν` is `χ`. -/
  abelianLift_symmetrise_artinAt (x : (LocField w)ˣ) :
    abelianLift (symmetrise ν) (artinAt Gal(Ω/E) w x) = χ x

/-- Let `χ` be a character of `E_wˣ` (`LocField w`) with values in `ℚ/ℤ` that is killed by `p` and
kills the `(q - 1)`-th powers of units, `q = w.q` being the norm of `w`. If `w` lies above `p`,
then `χ` kills the units of `E_w`, since `p` divides `q` and so is prime to `q - 1`. -/
lemma New.GaloisRep.apply_eq_one_of_natCast_mem_asIdeal {E : Type} [Field E] [NumberField E]
    {w : FinPlace E} {p : ℕ} (hp : p.Prime) (χ : (LocField w)ˣ →* Multiplicative QZ)
    (hχ_pow : ∀ x : (LocField w)ˣ, χ x ^ p = 1)
    (h_tame : ∀ x : (LocField w)ˣ, v x.val = 1 → χ (x ^ (w.q - 1)) = 1)
    (hpw : (p : 𝓞 E) ∈ w.asIdeal) (x : (LocField w)ˣ) (hx : v x.val = 1) : χ x = 1 := by
  have h_fact : Fact p.Prime := ⟨hp⟩
  have h_dvd : p ∣ w.q := (w.natCast_mem_iff_dvd hpw).mp w.asIdeal.absNorm_mem
  have h_cop : p.Coprime (w.q - 1) := .of_dvd_left h_dvd (by simp)
  exact (pow_eq_one_iff_of_coprime h_cop).mp ⟨hχ_pow x, by rw [← map_pow, h_tame x hx]⟩

/-- The local behaviour of the Galois character `ν` of `E` that Grunwald's theorem gives in the
proof of `New.GaloisRep.exists_isStepOfLocalChar`, for a character `χ` of `E_wˣ` (`LocField w`)
and a number `p`: `ν` is killed by `p`; under the local Artin map at `w` it is trivial and
`symmetrise ν` is `χ`; and it kills the local units at every finite place that is fixed by
complex conjugation or lies above `p`. -/
private structure New.GaloisRep.IsGrunwaldChar {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] (w : FinPlace E) (χ : (LocField w)ˣ →* Multiplicative QZ) (p : ℕ)
    (ν : QZChar Gal(Ω/E)) : Prop where
  /-- The character `ν` is killed by `p`. -/
  nsmul_eq_zero : p • ν = 0
  /-- Under the local Artin map at `w`, the character `ν` is trivial. -/
  abelianLift_artinAt (x : (LocField w)ˣ) : abelianLift ν (artinAt Gal(Ω/E) w x) = 1
  /-- Under the local Artin map at `w`, the character `symmetrise ν` is `χ`. -/
  abelianLift_symmetrise_artinAt (x : (LocField w)ˣ) :
    abelianLift (symmetrise ν) (artinAt Gal(Ω/E) w x) = χ x
  /-- At a place `u` fixed by conjugation or above `p`, the character `ν` kills the local units. -/
  abelianLift_artinMap_locIdele (u : FinPlace E) (x : (LocField u)ˣ)
    (hu : star u = u ∨ (p : 𝓞 E) ∈ u.asIdeal) (hx : v x.val = 1) :
    abelianLift ν (artinMap Gal(Ω/E) (locIdele u x)) = 1

/-- Let `w` be a split finite place of the CM field `E`, `p` a prime, and `χ` a character of `E_wˣ`
killed by `p` that kills the `(w.q - 1)`-th powers of units (`E` also satisfies
`New.HasPrimitiveRoot5040`). Then some Galois character of `E` has the local behaviour of
`New.GaloisRep.IsGrunwaldChar`. -/
private lemma New.GaloisRep.exists_isGrunwaldChar {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] [HasPrimitiveRoot5040 E] {w : FinPlace E} {p : ℕ} (hw : w.IsSplit) (hp : p.Prime)
    (χ : (LocField w)ˣ →* Multiplicative QZ) (hχ_pow : ∀ x : (LocField w)ˣ, χ x ^ p = 1)
    (h_tame : ∀ x : (LocField w)ˣ, v x.val = 1 → χ (x ^ (w.q - 1)) = 1) :
    ∃ ν : QZChar Gal(Ω/E), IsGrunwaldChar w χ p ν := by
  -- Grunwald's theorem for the character `ψ : b ↦ χ ((star b) w)` and the places `w`, `star w` and
  -- those above `p` gives `ν`. As `ψ` only sees the place `star w`, `ν` is trivial at `w`, and at
  -- the places `u = star u` (whose norm is not prime) and above `p` it kills the local units.
  have h_fact : Fact p.Prime := ⟨hp⟩
  have h_neZero : NeZero p := ⟨hp.ne_zero⟩
  let ψ : (𝔸f E)ˣ →* Multiplicative QZ := .mk' (fun b ↦ χ (ideleAt w (star b))) (by simp)
  have hχ_open : χ.ker.IsOpen :=
    isOpen_of_forall_pow_mem hp.ne_zero fun x ↦ by simpa using hχ_pow x
  let S : Set (FinPlace E) := insert (star w) (insert w {u | (p : 𝓞 E) ∈ u.asIdeal})
  have hS : S.Finite := ((finite_natCast_mem p).insert w).insert (star w)
  obtain ⟨ν, hν, h_grun⟩ : ∃ ν : QZChar Gal(Ω/E), p • ν = 0 ∧
      ∀ (u : FinPlace E) (x : (LocField u)ˣ), u ∈ S ∨ ¬u.q.Prime ∧ v x.val = 1 →
        abelianLift ν (artinMap Gal(Ω/E) (locIdele u x)) = ψ (locIdele u x) :=
    grunwald hp hS ψ hχ_open.preimage_of_continuous fun b ↦ hχ_pow (ideleAt w (star b))
  -- on ideles at `w` the character `ψ` is trivial, and `ψ ∘ star` is `χ` there
  have hν_w (x : (LocField w)ˣ) : abelianLift ν (artinAt Gal(Ω/E) w x) = 1 := by
    simpa [ψ, star_locIdele, hw.symm] using h_grun w x (.inl (by simp [S]))
  have h_sym_w (x : (LocField w)ˣ) :
      abelianLift (symmetrise ν) (artinAt Gal(Ω/E) w x) = χ x := by
    have h_conj :
        abelianLift ν (artinMap Gal(Ω/E) (star (locIdele w x))) = ψ (star (locIdele w x)) := by
      rw [star_locIdele, h_grun _ _ (.inl (by simp [S]))]
    simpa [ψ, hν_w, h_conj] using abelianLift_symmetrise ν (locIdele w x)
  have hν_unit (u : FinPlace E) (x : (LocField u)ˣ) (hu : star u = u ∨ (p : 𝓞 E) ∈ u.asIdeal)
      (hx : v x.val = 1) : abelianLift ν (artinMap Gal(Ω/E) (locIdele u x)) = 1 := by
    have h_place : u ∈ S ∨ ¬u.q.Prime ∧ v x.val = 1 := by
      rcases hu with h_fixed | h_above
      · exact .inr ⟨fun hq ↦ isSplit_of_q_prime hq h_fixed, hx⟩
      · exact .inl (by simp [S, h_above])
    rw [h_grun u x h_place]
    change χ (ideleAt w (star (locIdele u x))) = 1
    rw [star_locIdele]
    by_cases hwu : w = star u
    · subst hwu
      have hpu : (p : 𝓞 E) ∈ u.asIdeal :=
        hu.resolve_left fun h_fixed ↦ hw (by rw [h_fixed, h_fixed])
      rw [ideleAt_locIdele]
      exact apply_eq_one_of_natCast_mem_asIdeal hp χ hχ_pow h_tame (by simpa using hpu) _
        ((v_conjLoc rfl x.val).trans hx)
    · rw [ideleAt_locIdele_of_ne hwu, map_one]
  exact ⟨ν, hν, hν_w, h_sym_w, hν_unit⟩

/-- Grunwald's theorem for CM extensions of prime degree. Let `E` be a CM field with Weil data. Let
`w` be a split finite place of `E` (one that differs from its conjugate) lying below the place `A`
of `Ω`. Let `χ ≠ 1` be a character of `E_wˣ` that is killed by the prime `p` and kills the
`(q - 1)`-th powers of units, `q = w.q` being the norm of `w`. Then there are a Galois character `ν`
of `E` and a place `u` of `stepField ν` (the fixed field of the kernel of `g ↦ ν g + ν gᶜ`) forming
a step of degree `p` with local character `χ` at `w` (`New.GaloisRep.IsStepOfLocalChar`). This says
that `stepField ν / E` is a step of degree `p`, `stepField ν` has Weil data, and `u` is split. -/
lemma New.GaloisRep.exists_isStepOfLocalChar {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] [WeilData E] {w : FinPlace E} {A : ClosurePlace} {p : ℕ} (hw : w.IsSplit)
    (hA : IsPlaceOver A w) (hp : p.Prime) (χ : (LocField w)ˣ →* Multiplicative QZ) (hχ_ne : χ ≠ 1)
    (hχ_pow : ∀ x : (LocField w)ˣ, χ x ^ p = 1)
    (h_tame : ∀ x : (LocField w)ˣ, v x.val = 1 → χ (x ^ (w.q - 1)) = 1) :
    ∃ (ν : QZChar Gal(Ω/E)) (u : FinPlace (stepField ν)), IsStepOfLocalChar A χ p ν u := by
  -- Grunwald's theorem gives `ν` (`exists_isGrunwaldChar`). Then `symmetrise ν` is `χ` at `w` and
  -- unramified at the places `u = star u` and above `p`, which gives the step and the Weil data;
  -- only one place lies above `w`, since `symmetrise ν` is non-trivial there and the degree is
  -- prime.
  obtain ⟨ν, hν⟩ : ∃ ν : QZChar Gal(Ω/E), IsGrunwaldChar w χ p ν :=
    exists_isGrunwaldChar hw hp χ hχ_pow h_tame
  -- hence `symmetrise ν` is unramified at these places, a set that is stable under `star`
  have h_unram {B : ClosurePlace} {u : FinPlace E} (hB : IsPlaceOver B u)
      (hu : star u = u ∨ (p : 𝓞 E) ∈ u.asIdeal) :
      inertiaGroup Gal(Ω/E) B ≤ ker (symmetrise ν) := by
    have hu_star : star (star u) = star u ∨ (p : 𝓞 E) ∈ (star u).asIdeal :=
      hu.imp (fun h_fixed ↦ by rw [h_fixed, h_fixed]) fun h_above ↦ by simpa using h_above
    refine (hB.artinAt_units_trivial_iff_inertiaGroup_le (symmetrise ν)).mp fun x hx ↦ ?_
    have hx_star : v (x.map (conjLoc (rfl : star u = star u)).toMonoidHom).val = 1 := by
      simpa using hx
    rw [← artinMap_locIdele, abelianLift_symmetrise, star_locIdele,
      hν.abelianLift_artinMap_locIdele u x hu hx,
      hν.abelianLift_artinMap_locIdele (star u) _ hu_star hx_star, one_mul]
  -- some `g₀` in the decomposition group of `A` has `symmetrise ν g₀ = χ x₀ ≠ 1`
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : (LocField w)ˣ, χ x₀ ≠ 1 := DFunLike.ne_iff.mp hχ_ne
  obtain ⟨g₀, hg₀, hg₀_eq⟩ : ∃ g₀ ∈ decompGroup Gal(Ω/E) A, toHom (symmetrise ν) g₀ = χ x₀ :=
    (hA.range_abelianLift_comp_artinAt (symmetrise ν)).le ⟨x₀, hν.abelianLift_symmetrise_artinAt x₀⟩
  have h_sym_g₀_ne : toHom (symmetrise ν) g₀ ≠ 1 := hg₀_eq.trans_ne hx₀
  have h_sym_ne : symmetrise ν ≠ 0 := fun h_zero ↦
    h_sym_g₀_ne (congrArg (fun s : QZChar Gal(Ω/E) ↦ toHom s g₀) h_zero)
  obtain ⟨u, hAu, hu_below⟩ : ∃ u : FinPlace (stepField ν), IsPlaceOver A u ∧ u.below E = w :=
    hA.exists_above
  obtain ⟨h_step, h_deg⟩ :
      IsStep (stepField ν) (ideleChar ν) ∧ Module.finrank E (stepField ν) = p :=
    isStep_stepField ν hp hν.nsmul_eq_zero h_sym_ne fun hB hu ↦ h_unram hB (.inr hu)
  -- (number of places above `w`) * (index of the kernel in the decomposition group) = `p`, and
  -- `g₀` shows that the index is not `1`: so `u` is the only place above `w`
  have h_index : (ker (symmetrise ν)).relIndex (decompGroup Gal(Ω/E) A) ≠ 1 := fun h_one ↦
    hx₀ (hg₀_eq.symm.trans (Subgroup.relIndex_eq_one.mp h_one hg₀))
  have h_count : {u' : FinPlace (stepField ν) | u'.below E = w}.ncard = 1 := by
    have h_prime_mul : ({u' : FinPlace (stepField ν) | u'.below E = w}.ncard *
        (ker (symmetrise ν)).relIndex (decompGroup Gal(Ω/E) A)).Prime := by
      rwa [hA.ncard_above_mul_relIndex_eq_finrank (ker (symmetrise ν)), h_deg]
    rcases Nat.prime_mul_iff.mp h_prime_mul with ⟨-, h_index_eq_one⟩ | ⟨-, h_ncard_eq_one⟩
    · exact absurd h_index_eq_one h_index
    · exact h_ncard_eq_one
  obtain ⟨u₁, h_set_eq⟩ : ∃ u₁ : FinPlace (stepField ν),
      {u' : FinPlace (stepField ν) | u'.below E = w} = {u₁} :=
    Set.ncard_eq_one.mp h_count
  have h_unique (u' : FinPlace (stepField ν)) : u'.below E = w ↔ u' = u₁ := by
    simpa using Set.ext_iff.mp h_set_eq u'
  obtain rfl : u = u₁ := (h_unique u).mp hu_below
  have hu_split : u.IsSplit := fun hu_fix ↦ hw (by rw [← hu_below, ← below_star, hu_fix])
  -- the relative different is prime to the places fixed by conjugation, where `symmetrise ν` is
  -- unramified
  have h_relDiff (u' : FinPlace (stepField ν)) (hu'_fix : star u' = u') :
      ¬u'.asIdeal ∣ differentIdeal (𝓞 E) (𝓞 (stepField ν)) :=
    not_dvd_differentIdeal_stepField ν fun hB ↦
      h_unram hB (.inl (by rw [← below_star, hu'_fix]))
  have h_data : Nonempty (WeilData (stepField ν)) :=
    nonempty_weilData_of_not_dvd_differentIdeal h_relDiff
  exact ⟨ν, u,
    { nonempty_weilData := h_data, isStep := h_step, finrank_eq := h_deg, isSplit := hu_split,
      below_eq_iff := h_unique, isPlaceOver := hAu,
      abelianLift_artinAt := hν.abelianLift_artinAt,
      abelianLift_symmetrise_artinAt := hν.abelianLift_symmetrise_artinAt }⟩

/-- `New.GaloisRep.exists_isStepOfLocalChar` with `χ ≠ 1` given by a point `x₀` where `χ x₀ ≠ 1`. -/
lemma New.GaloisRep.exists_step_of_local_char {E : Type} [Field E] [EmbeddedNumberField E]
    [CMType E] {w : FinPlace E} {A : ClosurePlace} [WeilData E] {p : ℕ} (hw : w.IsSplit)
    (hA : IsPlaceOver A w) (hp : p.Prime) (χ : (LocField w)ˣ →* Multiplicative QZ)
    {x₀ : (LocField w)ˣ} (hx₀ : χ x₀ ≠ 1) (hχ_pow : ∀ x : (LocField w)ˣ, χ x ^ p = 1)
    (h_tame : ∀ x : (LocField w)ˣ, v x.val = 1 → χ (x ^ (w.q - 1)) = 1) :
    ∃ (ν : QZChar Gal(Ω/E)) (u : FinPlace (stepField ν)), IsStepOfLocalChar A χ p ν u := by
  exact exists_isStepOfLocalChar hw hA hp χ (DFunLike.ne_iff.mpr ⟨x₀, hx₀⟩) hχ_pow h_tame

end GrunwaldStep

end GrhPort7
