module

public import GrhPort.G744_12
public import GrhPort.G404_7
public import Lib.GLn.SchurModule.Basic
public import Lib.General.Groups.BesselGroups
public import Lib.General.LinearAlgebra.HermiteForm
public import Lib.LocalGL.Green.HallAlgebra

@[expose] public section

-- 取自 GRH 可读版，已移植至 Lean 4.36 的模块系统。来源与改动见 NOTICE。
set_option synthInstance.maxHeartbeats 160000
-- New.UpperBound.Divisibility.ColengthAtLevel
section GrhPort0

/-!
# The colength of source forms at p = N

This file compares three modules of source forms, `𝒜_ι`, `𝒜^L` and `𝒜^∨`, with values integral
for the standard lattice, for `L_0` and for `L_0^∨` at `Σ_N`. These are
`integralFormsAt D.SourceForm d` for `d = 1`, `diagPointN 0` and `dualPointN 0`. The comparison
shows that `𝒜' ∩ 𝒜_ι` has colength at most `m f b D_X` in `𝒜_ι`, where `D_X` is the dimension of
the space of source forms. It bounds a colength by a mean degree. The case of monomials, which is
not used later, comes first as a model.

## Main definitions and results

* `New.Data.exists_colengthDvd_upIntegralForms_pow`: `𝒜'` has colength at most `m f b D_X`.

Notions from other files:
* `New.Data.nonInducedPlaces`: the set `Σ_N` of the conjugates of the places above `N` that `ιₚ`
  induces.
* `New.Data.diagPointN`: the point `δ_j`, which takes the standard lattice at `Σ_N` to `L_j`.
* `New.Data.upIntegralForms`: the module `𝒜'`, the preimage of `𝒜^L` under `Up ^ (m / 2)`.
-/

noncomputable section

namespace New

open Finset

/-- The model case of the bound on colengths. In the free module on the monomials `z ^ α` of degree
`a` in `k` variables, the span of the vectors `N ^ α_i • z ^ α` has index dividing
`N ^ ∑_α α_i`, in the sense of `New.ColengthDvd`. -/
lemma colengthDvd_span_pow_monomials {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] (N : O)
    {k a : ℕ} (i : Fin k) :
    ColengthDvd ⊤
      (Submodule.span O (Set.range fun α : Monomials (Fin k) a ↦ Pi.single α (N ^ α.val i)))
      (N ^ ∑ α : Monomials (Fin k) a, α.val i) := by
  -- The diagonal matrix of the factors `N ^ α_i` carries `z ^ α` to `N ^ α_i • z ^ α`.
  let A : Matrix (Monomials (Fin k) a) (Monomials (Fin k) a) O := .diagonal fun α ↦ N ^ α.1 i
  refine ColengthDvd.of_det_dvd (A := A) (by simp [A, prod_pow_eq_pow_sum]) ?_
  rintro _ ⟨v, rfl⟩
  have h_sum : A.mulVecLin v = ∑ α, v α • Pi.single α (N ^ α.1 i) := funext fun β ↦ by
    simp [A, Matrix.mulVec_diagonal, Finset.sum_apply, Pi.single_apply, mul_comm]
  rw [h_sum]
  exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

/-- The mean degree in one of `k` variables of the monomials of degree `a` is `a / k`, by symmetry
in the variables. -/
lemma mul_sum_monomials_apply {k a : ℕ} (i : Fin k) :
    k * ∑ α : Monomials (Fin k) a, α.val i = a * Fintype.card (Monomials (Fin k) a) := by
  -- Swapping `z_i` and `z_j` permutes the monomials and exchanges their exponents.
  have h_swap (j : Fin k) :
      ∑ α : Monomials (Fin k) a, α.1 j = ∑ α : Monomials (Fin k) a, α.1 i :=
    have h_sum (α : Fin k →₀ ℕ) : ∑ x, Finsupp.equivMapDomain (Equiv.swap i j) α x = ∑ x, α x :=
      Fintype.sum_equiv (Equiv.swap i j) _ _ fun x ↦ by simp
    Fintype.sum_equiv ((Finsupp.equivCongrLeft (Equiv.swap i j)).subtypeEquiv fun α ↦ by
      simp [h_sum]) _ _ fun α ↦ by simp
  calc k * ∑ α : Monomials (Fin k) a, α.1 i
      = ∑ j : Fin k, ∑ α : Monomials (Fin k) a, α.1 j := by
        simp only [h_swap, sum_const, card_fin, smul_eq_mul]
    _ = ∑ α : Monomials (Fin k) a, ∑ j, α.1 j := sum_comm
    _ = a * Fintype.card (Monomials (Fin k) a) := by
      simp [fun α : Monomials (Fin k) a ↦ (mem_finsuppAntidiag.1 α.2).1, mul_comm]

end New

namespace New.Data

open Matrix Finset Equiv IsSplitLevel

variable {P : Parameters} (D : Data P)

/-- The degree in the variable `a`, summed over all pairs of a class and a basis vector of the
values of source forms. A basis vector is a family of tableaux (`WeylIndex`), one for each infinite
place `τ : D.Φ` of `E`; its degree in `a` is the number of entries equal to `a` (`tableauWeight`),
summed over `τ`. -/
noncomputable def sumDegreeOf (a : D.X 0) : ℕ :=
  ∑ i : StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount, ∑ τ : D.Φ,
    tableauWeight i.2 τ a

/-- The summed degree `D.sumDegreeOf a`, the degree in the variable `a` summed over all pairs of a
class and a basis vector of the values of source forms, is the same for all variables `a` of
`X_0`. -/
lemma sumDegreeOf_eq (a b : D.X 0) : D.sumDegreeOf a = D.sumDegreeOf b := by
  -- Up to the class number this is the exponent of `2` in the determinant of the action of
  -- `diag (1, …, 2, …, 1)`, and a transposition moves the entry `2` from `a` to `b`.
  let A : Matrix (D.X 0) (D.X 0) ℤ :=
    (diagonal fun c : D.X 0 ↦ if c = a then 2 else 1).submatrix id (swap a b)
  let B : Matrix (D.X 0) (D.X 0) ℤ := submatrix 1 (swap a b) id
  have hAB : A * B = diagonal fun c : D.X 0 ↦ if c = a then 2 else 1 := by simp [A, B]
  have hBA : B * A = diagonal fun c : D.X 0 ↦ if c = b then 2 else 1 := by
    simp [A, B, ← submatrix_mul, swap_apply_eq_iff]
  simpa [sumDegreeOf, hAB, hBA, schur_diagonal, prod_pow_eq_pow_sum, Fintype.sum_prod_type]
    using det_mul_comm (schur D.columnCount fun _ : D.Φ ↦ A) (schur D.columnCount fun _ : D.Φ ↦ B)

/-- The number `D.sumDegreeOf u` counts the entries equal to `u` in a family of tableaux, a basis
vector of the Weyl module in which source forms take values, summed over all pairs of a double coset
for the level `D.levelX 0` and such a basis vector. There are `D_X = finrank ℂ D.SourceForm` pairs,
and the mean is at most `D.f * D.a / D.k`. -/
lemma mul_sumDegreeOf_le (u : D.X 0) :
    D.k * D.sumDegreeOf u ≤ Module.finrank ℂ D.SourceForm * (D.f * D.a) := by
  let J : Type := StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount
  have h_rank : Module.finrank ℂ D.SourceForm = Fintype.card J := by
    simp [J, finrank_levelSpace_smoothFormRep, classAut_levelX_zero_eq_bot, -Fintype.card_pi,
      -MonoidHom.coe_range]
  calc D.k * D.sumDegreeOf u
      = ∑ c : D.X 0, D.sumDegreeOf c := by simp [D.sumDegreeOf_eq _ u, D.card_X, n]
    _ = ∑ i : J, ∑ τ : D.Φ, ∑ c : D.X 0, tableauWeight i.2 τ c := sum_comm_cycle.symm
    -- At each place a basis vector has total degree at most `D.a` in all variables together.
    _ ≤ ∑ _i : J, ∑ _τ : D.Φ, D.a := sum_le_sum fun i _ ↦ sum_le_sum fun τ _ ↦
        (sum_tableauWeight i.2 τ).trans_le (D.sum_height_mul_columnCount_le τ)
    _ = Module.finrank ℂ D.SourceForm * (D.f * D.a) := by simp [h_rank]

variable [PadicPlace D.N]

/-- `𝒜_ι ⊆ 𝒜^∨`, with `𝒜_ι` and `𝒜^∨` the source forms integral at `1` and at `D.dualPointN 0`. A
source form `φ` is integral at `d` if the coordinates of `(g * d)⁻¹ φ g` are `N`-integral for all
`g`. -/
lemma integralFormsAt_one_le :
    integralFormsAt D.SourceForm 1 ≤ integralFormsAt D.SourceForm (D.dualPointN 0) := by
  classical
  -- The inverse of `δ_0^∨` acts at each `τ` by an integral matrix, and the weight is polynomial.
  refine fun φ ⟨h_source, (h_integral : GaugeLe 1 1 φ)⟩ ↦ ⟨h_source, fun g ↦ ?_⟩
  let d : Gf D.E (D.X 0) := D.diagPoint 0 (D.nonInducedPlaces \ D.piNPlaces)
  have h_dual : D.dualPointN 0 = d⁻¹ := by
    simp [d, dualPointN, diagPoint, diagN_eq_sdiff_mul D.piNPlaces]
  let A (τ : D.Φ) : Matrix (D.X 0) (D.X 0) ℂ_[D.N] :=
    (GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) d.val).val
  have hA (τ : D.Φ) (i j : D.X 0) : ‖A τ i j‖ ≤ 1 := by
    simp only [A, d, map_adeleExtension_diagPoint, coe_diagGL, diagonal_apply]
    split_ifs <;> simp [norm_p_lt_one.le]
  let ξ : WeylIndex (D.X 0) D.columnCount → ℂ_[D.N] :=
    weylRep D.columnCount (D.lastEntry 0) (fun τ : D.Φ ↦
    GeneralLinearGroup.map (adeleExtension (weightEmbedding ιₚ τ)) (g * 1)⁻¹.val) *ᵥ ιₚ ∘ φ.val g
  calc weylGauge D.columnCount (D.lastEntry 0) (g * D.dualPointN 0) (φ.val g)
      = ‖schur D.columnCount A *ᵥ ξ‖ := by
        simp [h_dual, weylGauge, weylRep, lastEntry, A, ξ, -coe_units_inv]
    _ ≤ ‖ξ‖ := Rows.norm_schur_mulVec_le .refl hA ξ
    _ ≤ 1 := h_integral g

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- For every finite adelic point `c` there is a rational point `γ` such that `γ c δ_0^∨` is
integral above `N` and `γ c δ_0` is `diag (1, …, 1, N)` at `Σ_N` times an element integral above
`N`. Here `δ_0 = D.diagPointN 0` and `δ_0^∨ = D.dualPointN 0`. -/
lemma exists_mul_dualPointN_mem_integralAbove (c : Gf D.E (D.X 0)) :
    ∃ γ : U (stdSpace D.E (D.X 0)).J,
      stdEmbFin γ * c * D.dualPointN 0 ∈ integralAbove (D.X 0) D.N ∧
      (D.diagPoint 0 D.nonInducedPlaces)⁻¹ * (stdEmbFin γ * c * D.diagPointN 0) ∈
        integralAbove (D.X 0) D.N := by
  simpa [mul_assoc] using exists_mul_mem_integralAbove D.N (c * D.dualPointN 0)
    (D.diagPoint 0 D.nonInducedPlaces)⁻¹

/-- Let `𝒜^L` and `𝒜^∨` be the modules of source forms `φ` integral at `δ_0 = D.diagPointN 0` and at
`δ_0^∨ = D.dualPointN 0`. The colength (`ColengthDvd`) of `𝒜^L` in `𝒜^∨` divides `N ^ l`, with
`l = D.sumDegreeOf (.inr ())` the sum of the degrees in the last variable. -/
lemma colengthDvd_integralFormsAt_diagPointN :
    ColengthDvd (integralFormsAt D.SourceForm (D.dualPointN 0))
      (integralFormsAt D.SourceForm (D.diagPointN 0)) (D.N ^ D.sumDegreeOf (.inr ())) := by
  classical
  -- Evaluate at class representatives `r c` adapted to both points. A form lies in `𝒜^L` if each
  -- coordinate is divisible by `N` to its degree in the last variable.
  let J : Type := StdClasses (D.levelX 0) × WeylIndex (D.X 0) D.columnCount
  let d : Gf D.E (D.X 0) := (D.diagPoint 0 D.nonInducedPlaces)⁻¹
  choose γ h_dual h_diagPoint using D.exists_mul_dualPointN_mem_integralAbove
  let r (c : StdClasses (D.levelX 0)) : Gf D.E (D.X 0) := stdEmbFin (γ c.out) * c.out
  let ev : D.FormX 0 →ₗ[embValRing] J → ℂ :=
    { toFun φ i := φ.val (r i.1) i.2, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let incl : (J → embValRing) →ₗ[embValRing] J → ℂ := (Algebra.linearMap embValRing ℂ).compLeft J
  let A : Matrix J J embValRing := diagonal fun i ↦ D.N ^ ∑ τ, tableauWeight i.2 τ (.inr ())
  have h_diag : ColengthDvd (.map incl ⊤) (.map incl A.mulVecLin.range)
      (D.N ^ D.sumDegreeOf (.inr ())) :=
    (ColengthDvd.of_det_dvd (by rw [det_diagonal, prod_pow_eq_pow_sum, sumDegreeOf]) le_rfl).map
      incl le_sup_left le_rfl
  refine h_diag.comap ev ?_ ?_
  · -- The values at the `r c` of a form in `𝒜^∨` have integral coordinates.
    rintro φ ⟨-, hφ : GaugeLe (D.dualPointN 0) 1 φ⟩
    exact ⟨fun i ↦ ⟨ev φ i, (weylGauge_le_one_iff _ (h_dual i.1.out)).1 (hφ (r i.1)) i.2⟩,
      trivial, rfl⟩
  rintro φ ⟨hφ : φ ∈ D.SourceForm, -⟩ ⟨_, ⟨y, rfl⟩, hy : incl (A *ᵥ y) = ev φ⟩
  refine ⟨hφ, fun g ↦ ?_⟩
  obtain ⟨c, δ, k, rfl⟩ : ∃ (c : StdClasses (D.levelX 0)) (δ : U (stdSpace D.E (D.X 0)).J)
      (k : D.levelX 0), g = stdEmbFin δ * c.out * k :=
    exists_eq_map_mul_rep_mul stdEmbFin (D.levelX 0) Quotient.out_eq g
  -- The point `r c * k * δ_0` is `d⁻¹` times an integral factor.
  have h_point : d * (r c * (k * D.diagPointN 0)) ∈ integralAbove (D.X 0) D.N := by
    have hk : (D.diagPointN 0)⁻¹ * k.val * D.diagPointN 0 ∈ integralAbove (D.X 0) D.N := by
      obtain ⟨a, -, ha⟩ := D.atPlaces_conj_mem_mirabolic k
      exact mem_integralAbove_of_inclGL_eq ha
    simpa [r, mul_assoc] using mul_mem (h_diagPoint c.out) hk
  have h_value : ιₚ ∘ φ.val (r c) =
      schur D.columnCount (fun _ ↦ diagonal (1 ⊕ᵥ D.N)) *ᵥ fun w ↦ ιₚ (y (c, w)) := by
    ext w
    simp [show φ.val (r c) w = (A *ᵥ y) (c, w) from (congrFun hy (c, w)).symm, A, schur_diagonal,
      prod_pow_eq_pow_sum, mulVec_diagonal]
  have h_class : φ.val (stdEmbFin δ * c.out * k) =
      (stdSpace D.E (D.X 0)).weightRep D.columnCount (D.lastEntry 0) δ (φ.val c.out) := by
    simpa using levelSpace_smoothFormRep_apply hφ δ c.out k
  have h_rep : φ.val (r c) =
      (stdSpace D.E (D.X 0)).weightRep D.columnCount (D.lastEntry 0) (γ c.out) (φ.val c.out) := by
    simpa [r] using levelSpace_smoothFormRep_apply hφ (γ c.out) c.out 1
  calc
    _ = weylGauge D.columnCount (D.lastEntry 0) (r c * (k.val * D.diagPointN 0)) (φ.val (r c)) := by
      rw [h_class, h_rep, mul_assoc, mul_assoc, mul_assoc, weylGauge_embFin, weylGauge_embFin]
    _ = weylGauge D.columnCount (D.lastEntry 0) d⁻¹ (φ.val (r c)) := by
      rw [← weylGauge_mul_of_mem_integralAbove d⁻¹ h_point, inv_mul_cancel_left d]
    _ = ‖fun w ↦ ιₚ (y (c, w))‖ := by
      -- `d` acts at each `τ` by the inverse of `diag (1, …, 1, N)`.
      simp [weylGauge, h_value, weylRep, lastEntry, d, map_adeleExtension_diagPoint,
        star_inducedPlace_mem_nonInducedPlaces, -coe_units_inv]
    _ ≤ 1 := (pi_norm_le_iff_of_nonempty _).2 fun w ↦ (y (c, w)).prop

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- The operator `Up = upOperator (D.formRepAtN 0)`, a sum of right translates with roots of unity
as coefficients (see `upOperator_mem_sourceForm`), maps `𝒜^L`, the source forms integral at
`D.diagPointN 0`, to `𝒜^∨`, those integral at `D.dualPointN 0`. -/
lemma upOperator_mem_integralFormsAt {φ : D.FormX 0}
    (hφ : φ ∈ integralFormsAt D.SourceForm (D.diagPointN 0)) :
    upOperator (D.formRepAtN 0) φ ∈ integralFormsAt D.SourceForm (D.dualPointN 0) := by
  classical
  obtain ⟨h_source, h_integral⟩ := hφ
  refine ⟨D.upOperator_mem_sourceForm h_source, fun g ↦ ?_⟩
  -- The value at `g` is a sum of roots of unity times values `φ (g g')`, where `g' δ_0` and `δ_0^∨`
  -- differ on the right by an element `k` that is integral above `N`.
  let k (y : D.X 0 → D.nonInducedPlaces → ZMod D.N) : Gf D.E (D.X 0) :=
    embedGL (inclGL (lastRowColGL y))
  let g' (y : D.X 0 → D.nonInducedPlaces → ZMod D.N) : Gf D.E (D.X 0) :=
    D.dualPointN 0 * k y * (D.diagPointN 0)⁻¹
  have h_value : (upOperator (D.formRepAtN 0) φ).val g =
      ∑ y with IsUnit (y (.inr ())), psiN (y (.inr ())) • φ.val (g * g' y) := by
    simp [upOperator, conjEmbedGL, g', k, mul_assoc]
  rw [h_value]
  refine weylGauge_sum_le _ zero_le_one fun y _ ↦ ?_
  rw [weylGauge_smul, psiN, P.norm_map_selfDualAddChar, one_mul,
    ← weylGauge_mul_of_mem_integralAbove (k := k y) _
    (mem_integralAbove_of_inclGL_eq (atPlaces_embedGL _).symm),
    show g * D.dualPointN 0 * k y = g * g' y * D.diagPointN 0 by simp [g', mul_assoc]]
  exact h_integral (g * g' y)

/-- Let `𝒜_ι` and `𝒜^L` be the modules of source forms (`D.SourceForm`) that are integral at the
points `1` and `δ_0 = D.diagPointN 0`. Let `Up = upOperator (D.formRepAtN 0)` be the sum of right
translates described at `upOperator_mem_sourceForm`. Let `l = D.sumDegreeOf (.inr ())` be the summed
degree in the last variable of `X_0`. Then the index (`ColengthDvd`) in `𝒜_ι` of the preimage of
`𝒜^L` under `Up ^ i` divides `N ^ (l (i + 1))`. -/
lemma colengthDvd_comap_upOperator_pow (i : ℕ) :
    ColengthDvd (integralFormsAt D.SourceForm 1)
      ((integralFormsAt D.SourceForm (D.diagPointN 0)).comap
        ((upOperator (D.formRepAtN 0) ^ i).restrictScalars embValRing))
      (D.N ^ (D.sumDegreeOf (.inr ()) * (i + 1))) := by
  -- The colength `l` is paid once from `𝒜_ι ⊆ 𝒜^∨` to `𝒜^L`, and once for each factor `Up`: the
  -- preimage of `𝒜^L` under `Up ^ i` lies in that of `𝒜^∨` under `Up ^ (i + 1)`.
  induction i with
  | zero =>
    rw [zero_add, mul_one]
    exact D.colengthDvd_integralFormsAt_diagPointN.comap .id D.integralFormsAt_one_le
      fun φ _ hφ ↦ by simpa using hφ
  | succ i ih =>
    rw [mul_add_one, pow_add (D.N : embValRing)]
    refine ih.trans (D.colengthDvd_integralFormsAt_diagPointN.comap _ (fun φ hφ ↦ ?_) fun _ _ h ↦ h)
    simpa [pow_succ'] using D.upOperator_mem_integralFormsAt hφ

/-- **The prime `N`, colength.** Let `𝒜_ι` be the module of source forms with `N`-integral values
for the standard lattice, and `𝒜' = D.upIntegralForms` the module of forms `φ` on `X_0` such that
`Up ^ (m / 2) φ` is a source form integral at `D.diagPointN 0`, with
`Up = upOperator (D.formRepAtN 0)`. There is `e ≤ m f b D_X` such that every finite family in `𝒜_ι`
is carried into `𝒜'` by a square matrix whose determinant divides `N ^ e`. Here `m = D.m` is the
number of theta lifts from `X_0` to `X_m`, `f = D.f` the number of infinite places of `E`, `b = D.b`
the value of `D.weight` on the set `D.bPlaces` of infinite places, and `D_X` the dimension of the
space of source forms. -/
lemma exists_colengthDvd_upIntegralForms_pow :
    ∃ e : ℕ,
      e ≤ D.m * D.f * D.b * Module.finrank ℂ D.SourceForm ∧
      ColengthDvd (integralFormsAt D.SourceForm 1) D.upIntegralForms (D.N ^ e) := by
  let l : ℕ := D.sumDegreeOf (.inr ())
  refine ⟨l * (D.ϱ + 1 + 1), ?_, D.colengthDvd_comap_upOperator_pow (D.ϱ + 1)⟩
  have hl : (D.k * l : ℝ) ≤ Module.finrank ℂ D.SourceForm * (D.f * D.a) :=
    mod_cast D.mul_sumDegreeOf_le (.inr ())
  have h_size : (D.ϱ + 1 + 1 : ℝ) * D.a ≤ D.m * D.b * D.k := D.le_of_hasLogBound
  refine le_of_mul_le_mul_left (a := (D.k : ℝ)) ?_ (by simp)
  push_cast
  calc
    _ ≤ Module.finrank ℂ D.SourceForm * (D.f * D.a) * (D.ϱ + 1 + 1 : ℝ) := by grw [← mul_assoc, hl]
    _ = Module.finrank ℂ D.SourceForm * D.f * ((D.ϱ + 1 + 1 : ℝ) * D.a) := by ring
    _ ≤ Module.finrank ℂ D.SourceForm * D.f * (D.m * D.b * D.k) := by gcongr
    _ = D.k * (D.m * D.f * D.b * Module.finrank ℂ D.SourceForm) := by ring

end New.Data

end

end GrhPort0

-- New.UpperBound.ElementaryDivisors.InvariantAverage
section GrhPort1

/-!
# An average on polynomials in the entries of a matrix

Let `L` be a Levi subgroup of `GL_k`, `W` a local ring with large finite residue field, and
`ι : W → O` a ring map to a valuation domain of characteristic `0` in which the prime `p` is not a
unit. Let `ρ ∈ ℤ ^ k` weigh the indices, and call a monomial in the matrix entries *bad* if its row
weight exceeds a threshold. The file constructs an `O`-linear form `I` on polynomials in the matrix
entries (`New.Average.exists_isAverage`) that is invariant under conjugation by `L(W)`, vanishes
on bad monomials, and agrees modulo an ideal `J` with a power of `p` times evaluation at the matrix
`1` on every polynomial of small degree whose conjugates have no bad monomial modulo `J`
(`New.Average.IsAverage`, `New.Average.evalAtOne`).

* `New.Average.exists_isAdjointWeight`: the multinomial coefficients of the monomials of
  degree `< p ^ f` in `m` variables divide `p ^ (m f)` in `O`, and the quotients make the
  substitutions by a matrix and by its transpose adjoint.
* `New.Average.eq_top_of_schurMap_eq_leviMonomialValues`: the points of `L(W)` span the Schur
  algebra of `L` of degree `d`, which acts on `U = (O ^ k)^{⊗ d}`.
* `New.Average.dualOperator`: with the quotients above, a polynomial `ψ` gives an element `ψ♯`
  of the Schur algebra. For `d < p ^ f` its trace on `U` is the scaled value at `1` of the part of
  degree `d` of `ψ`, and conjugation of `ψ` becomes conjugation of `ψ♯`.
* `New.Average.averagePart`: in degree `d ≤ D` the form `I` is the trace of `ψ♯` on `U` minus its
  trace on the submodule `U₊` (`New.Average.largeWeightSubmodule`) generated by the basis tensors of
  large weight.

All `k ^ 2` entries are variables; a monomial with an entry outside the blocks has `ψ♯ = 0`.
The row weight of a monomial `α` is `∑ α (i, j) • ρ i`; the column weight has `ρ j` in place of
`ρ i`. The Schur algebra is built on the transpose of the matrix of variables, so the row indices
of a monomial are the column indices of `ψ♯`, and no transpose appears in the rule for conjugation.
Transposing the variables gives the same statements with column weights, since `L(W)` is closed
under transposition.

Notions from other files:
* `New.linSubst z`: for an `m × σ` matrix `z` over `R`, the `R`-algebra map from polynomials in
  variables indexed by `σ` to those indexed by `m` that sends `X b` to `∑ t, z t b • X t`.
* `New.levi W τ`: the Levi subgroup of a labelling `τ` of the indices, made of the matrices in
  `GL_k(W)` whose entry `(i, j)` vanishes whenever `τ i ≠ τ j`.
* `New.kroneckerPi A`: the Kronecker product of a family of matrices `A s`; its entry at `(β, α)`
  is `∏ s, A s (β s) (α s)`.
* `New.fockPairing`: the bilinear form on polynomials for which monomials are orthogonal and
  `⟨x ^ α, x ^ α⟩ = α!`.

The average serves the map `Av` of `New.UpperBound.ElementaryDivisors.AveragingMap`.

## Relation to the literature

Known result: the Schur algebra, and that group elements span it in degrees below the size of the
field. Here this is proved for Levi subgroups over local rings, in degrees `d` with `d + k` at most
the size of the residue field. Source: Green, Polynomial representations of GL_n, 1980; Benson–Doty,
Schur–Weyl duality over finite fields, 2009.
-/

namespace New.Average

open MvPolynomial Matrix IsLocalRing Finsupp Module LinearMap Submodule Finset Nat Fintype

/-! ### Multinomial coefficients and adjoint substitutions -/

/-- Let the prime `p` be a non-unit of the valuation domain `O`. A binomial coefficient with upper
index `< p ^ f` divides `p ^ f` in `O`. -/
lemma cast_choose_dvd_pow {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] {p : ℕ}
    (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) {f n m : ℕ} (h_lt : n + m < p ^ f) :
    ((n + m).choose n : O) ∣ p ^ f := by
  -- The coefficient `c` is a unit times `p ^ v`, where `v ≤ f` is its `p`-adic valuation.
  set c : ℕ := (n + m).choose n
  have h_coprime : p.Coprime (ordCompl[p] c) :=
    coprime_ordCompl hp_prime (choose_ne_zero le_self_add)
  have h_unit : IsUnit ((ordCompl[p] c : ℕ) : O) :=
    notMem_maximalIdeal.1 (Ideal.IsPrime.notMem_of_isCoprime_of_mem h_coprime.cast hp)
  have h_le : c.factorization p ≤ f :=
    calc c.factorization p ≤ log p (n + m) := factorization_choose_le_log
      _ ≤ log p (p ^ f) := log_mono_right h_lt.le
      _ = f := log_pow hp_prime.one_lt f
  rw [← ordProj_mul_ordCompl_eq_self c p, cast_mul, cast_pow, h_unit.mul_right_dvd]
  exact pow_dvd_pow (p : O) h_le

/-- Let the prime `p` be a non-unit of the valuation domain `O`. A multinomial coefficient over `s`
of total degree `< p ^ f` divides `p ^ (#s * f)` in `O`. -/
lemma cast_multinomial_dvd_pow {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] {p : ℕ}
    (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) {κ : Type*} {f : ℕ} (s : Finset κ) (α : κ → ℕ)
    (h_lt : ∑ i ∈ s, α i < p ^ f) : (multinomial s α : O) ∣ p ^ (#s * f) := by
  -- The coefficient is a product of `#s` binomial coefficients.
  induction s using cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [multinomial_cons, cast_mul, card_cons, Nat.add_one_mul, pow_add, mul_comm]
    exact mul_dvd_mul (ih (by grind)) (cast_choose_dvd_pow hp_prime hp (by simpa using h_lt))

/-- Give the polynomials in the variables `σ` the bilinear form for which monomials are orthogonal
and `⟨x ^ α, x ^ α⟩ = η α`. The weights `η` are adjoint weights if, for every matrix `A`, the linear
substitutions of the variables (`linSubst`) by `A` and by `Aᵀ` are adjoint for this form. -/
def IsAdjointWeight {O σ : Type} [CommRing O] [Fintype σ] (η : (σ →₀ ℕ) → O) : Prop :=
  ∀ (A : Matrix σ σ O) (α β : σ →₀ ℕ),
    (linSubst A (monomial β 1)).coeff α * η α = η β * (linSubst Aᵀ (monomial α 1)).coeff β

/-- The linear substitutions (`linSubst`) of the variables `σ` by a matrix `A` and by `Aᵀ` have
matrices in the monomial basis that are transposes of each other up to the factors
`α! = ∏ i, (α i)!`. This is their adjointness for `fockPairing`, the bilinear form with
`⟨x ^ α, x ^ α⟩ = α!`, written out for two monomials. -/
lemma prod_factorial_mul_coeff_linSubst {O σ : Type} [CommRing O] [Fintype σ] (A : Matrix σ σ O)
    (α β : σ →₀ ℕ) :
    (∏ i : σ, (α i)! : ℕ) * (linSubst A (monomial β 1)).coeff α =
      (∏ i : σ, (β i)! : ℕ) * (linSubst Aᵀ (monomial α 1)).coeff β := by
  classical
  have h_pairing (γ : σ →₀ ℕ) (g : MvPolynomial σ O) :
      fockPairing O (monomial γ 1) g = (∏ i : σ, (γ i)! : ℕ) * g.coeff γ := by
    simp [fockPairing_monomial, prod_fintype]
  rw [← h_pairing, ← h_pairing, fockPairing_linSubst, fockPairing_comm]

/-- A linear substitution of the variables preserves the degree: the image of the monomial `δ` has
no monomial `γ` of another degree. -/
lemma coeff_linSubst_monomial_eq_zero {O σ : Type} [CommRing O] [Fintype σ] (B : Matrix σ σ O)
    {γ δ : σ →₀ ℕ} (h_ne : ∑ i : σ, γ i ≠ ∑ i : σ, δ i) :
    (linSubst B (monomial δ 1)).coeff γ = 0 := by
  classical exact (Monomials.isHomogeneous_linSubst B
    (⟨δ, by simp⟩ : Monomials σ (∑ i : σ, δ i))).coeff_eq_zero (by rwa [degree_eq_sum])

/-- Let `O` be a valuation domain of characteristic `0` in which the prime `p` is not a unit. There
are weights `η γ ∈ O` of the monomials in the variables `σ`, with
`p ^ (#σ * f) = multinomial γ * η γ` in degree `< p ^ f`, such that the symmetric bilinear form with
the diagonal values `η γ` is invariant in the sense that linear substitutions by a matrix and by its
transpose are adjoint for it (`IsAdjointWeight`). -/
lemma exists_isAdjointWeight {O : Type} (σ : Type) [CommRing O] [Fintype σ] [IsDomain O]
    [CharZero O] [ValuationRing O] {p : ℕ} (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) (f : ℕ) :
    ∃ η : (σ →₀ ℕ) → O,
      (∀ γ : σ →₀ ℕ, γ.degree < p ^ f → (p : O) ^ (Fintype.card σ * f) = γ.multinomial * η γ) ∧
      IsAdjointWeight η := by
  classical
  -- `η γ` is `p ^ (card σ * f)` over the multinomial coefficient in degree `< p ^ f`, else `0`.
  have h_quot (γ : σ → ℕ) : ∃ c : O,
      (if ∑ i, γ i < p ^ f then (p : O) ^ (card σ * f) else 0) = multinomial univ γ * c := by
    split_ifs with h_lt
    exacts [cast_multinomial_dvd_pow hp_prime hp univ γ h_lt, dvd_zero _]
  choose (η : (σ → ℕ) → O) hη using h_quot
  refine ⟨fun γ ↦ η γ, fun γ hγ ↦ ?_, fun A α β ↦ ?_⟩
  · rw [multinomial_eq_of_support_subset (subset_univ _), ← hη γ, ← degree_eq_sum, ite_eq_left hγ]
  by_cases h_deg : ∑ i, α i = ∑ i, β i
  · -- Multiply by the factorial of the common degree and use adjointness for the weights `α!`.
    refine mul_left_cancel₀ (cast_ne_zero.2 (∑ i, α i).factorial_ne_zero) ?_
    calc ((∑ i, α i)! : O) * ((linSubst A (monomial β 1)).coeff α * η α)
        = (∏ i, (α i)! : ℕ) * (linSubst A (monomial β 1)).coeff α * (multinomial univ α * η α) := by
          rw [← multinomial_spec univ α, cast_mul]; ring
      _ = (∏ i, (β i)! : ℕ) * (linSubst Aᵀ (monomial α 1)).coeff β *
            (multinomial univ β * η β) := by
          rw [prod_factorial_mul_coeff_linSubst, ← hη α, ← hη β, h_deg]
      _ = (∑ i, α i)! * (η β * (linSubst Aᵀ (monomial α 1)).coeff β) := by
          rw [h_deg, ← multinomial_spec univ β, cast_mul]; ring
  · -- In different degrees both coefficients vanish.
    simp [coeff_linSubst_monomial_eq_zero, h_deg, Ne.symm h_deg]

/-! ### Conjugation and averages -/

/-- Conjugation of the generic matrix: the `O`-algebra map that substitutes `ι(a⁻¹) * X * ι(a)` for
`X`, so `X (i, j) ↦ ∑ s t, ι (a⁻¹ i s) * ι (a t j) • X (s, t)`. It is written as the linear
substitution `New.linSubst` by the Kronecker product of `ι(a⁻¹)ᵀ` and `ι(a)`, whose entry at
`((s, t), (i, j))` is that coefficient. -/
noncomputable def conjSubst {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O)
    (a : GL (Fin k) W) :
    MvPolynomial (Fin k × Fin k) O →ₐ[O] MvPolynomial (Fin k × Fin k) O :=
  linSubst (a⁻¹.valᵀ.kroneckerMap (fun s t : W ↦ ι s * ι t) a.val)

/-- Conjugation (`conjSubst`) by the diagonal matrix `diagGL u` with unit entries `u i` scales the
variable `X (i, j)` by `ι ((u i)⁻¹ * u j)`. -/
lemma conjSubst_diagGL_X {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O)
    (u : Fin k → Wˣ) (v : Fin k × Fin k) :
    conjSubst ι (diagGL u) (X v) =
      ι ((u v.1)⁻¹ * u v.2 : Wˣ) • (X v : MvPolynomial (Fin k × Fin k) O) := by
  rw [conjSubst, ← map_inv diagGL, coe_diagGL, coe_diagGL]
  simp [linSubst, sum_prod_type, diagonal_apply, apply_ite ι]

/-- The form `ψ ↦ c * ψ(1)`: evaluation at the identity matrix, times `c`. -/
noncomputable def evalAtOne {k : ℕ} {O : Type} [CommRing O] (c : O) :
    Dual O (MvPolynomial (Fin k × Fin k) O) :=
  c • (aeval (vec (1 : Matrix (Fin k) (Fin k) O))).toLinearMap

/-- The form `evalAtOne c` sends `ψ` to `c` times the value of `ψ` at the identity matrix. -/
lemma evalAtOne_apply {k : ℕ} {O : Type} [CommRing O] (c : O) (ψ : MvPolynomial (Fin k × Fin k) O) :
    evalAtOne c ψ = c * eval (vec (1 : Matrix (Fin k) (Fin k) O)) ψ := by
  simp [evalAtOne]

/-- Let `ι : W → O` be a map of commutative rings and `a ∈ GL_k(W)`. The substitution
`conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)` of the matrix of variables does not change
`evalAtOne c ψ = c * ψ(1)`, because conjugation fixes the identity matrix. -/
lemma evalAtOne_conjSubst {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O) (c : O)
    (a : GL (Fin k) W) (ψ : MvPolynomial (Fin k × Fin k) O) :
    evalAtOne c (conjSubst ι a ψ) = evalAtOne c ψ := by
  have hev : (aeval (vec 1)).comp (conjSubst ι a) = aeval (vec (1 : Matrix (Fin k) (Fin k) O)) := by
    ext ⟨i, j⟩
    calc _ = ∑ s : Fin k, ι (a⁻¹.val i s) * ι (a.val s j) := by
          simp [conjSubst, linSubst, sum_prod_type, Matrix.one_apply]
      _ = ι ((a⁻¹ * a).val i j) := by simp only [Units.val_mul, Matrix.mul_apply, map_sum, map_mul]
      _ = _ := by simp [Matrix.one_apply, apply_ite ι, eq_comm]
  simpa [evalAtOne] using congrArg (c * ·) (AlgHom.congr_fun hev ψ)

/-- A product of integer powers of one element of a commutative group adds the exponents. -/
lemma prod_zpow_eq_zpow_sum {G κ : Type*} [CommGroup G] (x : G) (s : Finset κ) (e : κ → ℤ) :
    ∏ i ∈ s, x ^ e i = x ^ ∑ i ∈ s, e i := by
  induction s using Finset.cons_induction <;> simp [_root_.zpow_add, *]

/-- Let `ι : W → O` be a map of commutative rings, `u` a unit of `W`, and `a` the diagonal matrix
with entries `u ^ ρ i`. The substitution `conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)` of the matrix of
variables multiplies the monomial `α` by `ι u ^ e`, where `e` is the column weight
`∑ α (i, j) • ρ j` less the row weight `∑ α (i, j) • ρ i`. -/
lemma conjSubst_diagGL_zpow_monomial {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (ι : W →+* O)
    (u : Wˣ) (ρ : Fin k → ℤ) (α : Fin k × Fin k →₀ ℕ) :
    conjSubst ι (diagGL fun i : Fin k ↦ u ^ ρ i) (monomial α 1) =
      (Units.map (ι : W →* O) u ^ (weight (fun v : Fin k × Fin k ↦ ρ v.2) α -
        weight (fun v : Fin k × Fin k ↦ ρ v.1) α) : Oˣ).val •
          (monomial α 1 : MvPolynomial (Fin k × Fin k) O) := by
  set u' : Oˣ := Units.map (ι : W →* O) u
  set e : ℤ := weight (fun v : Fin k × Fin k ↦ ρ v.2) α - weight (fun v : Fin k × Fin k ↦ ρ v.1) α
  have h_factor (i j : Fin k) : ι ((u ^ ρ i)⁻¹ * u ^ ρ j : Wˣ) = (u' ^ (ρ j - ρ i) : Oˣ) := by
    simp [u', _root_.zpow_sub, mul_comm, ← map_zpow]
  have h_prod : ∏ v : Fin k × Fin k, (u' ^ (ρ v.2 - ρ v.1)) ^ α v = u' ^ e := by
    simp [e, ← zpow_natCast, ← _root_.zpow_mul, prod_zpow_eq_zpow_sum, weight_eq_sum, sub_mul,
      mul_comm (α _ : ℤ)]
  simp only [monomial_eq, C_1, one_mul, prod_fintype _ _ fun _ ↦ pow_zero _, map_prod, map_pow,
    conjSubst_diagGL_X, h_factor, smul_pow, prod_smul, ← h_prod, Units.coe_prod,
    Units.val_pow_eq_pow_val]

/-- Let `ι : W → O` be a ring map from a local ring to a domain of characteristic `0` in which
`p > 0` is not a unit. Let `levi W τ` be the group of the `a ∈ GL_k(W)` with `a i j = 0` whenever
the labels `τ i` and `τ j` differ, and let the linear form `I` on polynomials in the entries of a
matrix `X` be invariant under the substitutions `conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)` for `a` in
this group. Then `I` vanishes on the monomials `α` whose row weight `∑ α (i, j) • ρ i` and column
weight `∑ α (i, j) • ρ j` differ. -/
lemma apply_monomial_eq_zero_of_weight_ne {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) [IsDomain O] [CharZero O] {p : ℕ} (hp_pos : 0 < p)
    (hp : ¬IsUnit (p : O)) (ρ : Fin k → ℤ) {I : Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hI : ∀ a ∈ levi W τ, ∀ ψ : MvPolynomial (Fin k × Fin k) O, I (conjSubst ι a ψ) = I ψ)
    {α : Fin k × Fin k →₀ ℕ}
    (hα : weight (fun v : Fin k × Fin k ↦ ρ v.1) α ≠ weight (fun v : Fin k × Fin k ↦ ρ v.2) α) :
    I (monomial α 1) = 0 := by
  -- Conjugation by `diag ((1 + p) ^ ρ i)` multiplies the monomial by `(1 + p) ^ e`, where `e` is
  -- the column weight less the row weight, and `1 + p` is not a root of unity.
  have h_unit : IsUnit (1 + p : W) := by
    simpa using (isUnit_or_isUnit_one_sub_self (-p : W)).resolve_left
      fun h ↦ hp (by simpa using h.map ι)
  let u : Oˣ := Units.map ι h_unit.unit
  have h_levi : diagGL (fun i : Fin k ↦ h_unit.unit ^ ρ i) ∈ levi W τ := fun i j hij ↦ by
    simp [ne_of_apply_ne τ hij]
  have h_order : ¬IsOfFinOrder u := fun h ↦ by
    obtain ⟨m, hm_pos, hm⟩ := h.exists_pow_eq_one
    have h_cast : (((1 + p) ^ m : ℕ) : O) = (1 : ℕ) := by simpa [u] using congrArg Units.val hm
    exact (Nat.one_lt_pow hm_pos.ne' (by lia)).ne' (Nat.cast_injective h_cast)
  let e : ℤ := weight (fun v : Fin k × Fin k ↦ ρ v.2) α - weight (fun v : Fin k × Fin k ↦ ρ v.1) α
  have h_ne : (u ^ e : Oˣ).val ≠ 1 := fun h ↦
    h_order (isOfFinOrder_iff_zpow_eq_one.2 ⟨e, sub_ne_zero.2 hα.symm, Units.ext h⟩)
  have h_inv : (u ^ e : Oˣ).val * I (monomial α 1) = I (monomial α 1) := by
    rw [← smul_eq_mul, ← map_smul, ← conjSubst_diagGL_zpow_monomial, hI _ h_levi]
  exact (mul_left_eq_self₀.1 h_inv).resolve_left h_ne

/-- The linear form `I` on polynomials over `O` in the entries of a `k × k` matrix `X` is an average
for the Levi subgroup `L(W) = levi W τ` of the `a ∈ GL_k(W)` with `a i j = 0` whenever `τ i ≠ τ j`,
which acts by the substitutions `conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)`. A monomial `α` is bad if
its row weight `∑ α (i, j) • ρ i` exceeds `t`; `c` scales the evaluation at the matrix `1`, and `D`
bounds the degree. If `W` is local and `O` is a domain of characteristic `0` in which some `p > 0`
is not a unit, then by invariance `I` also vanishes on the monomials whose row weight and column
weight differ (`apply_monomial_eq_zero_of_weight_ne`). -/
structure IsAverage {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O)
    (ρ : Fin k → ℤ) (t : ℤ) (c : O) (D : ℕ)
    (I : Dual O (MvPolynomial (Fin k × Fin k) O)) : Prop where
  /-- `I` is invariant under conjugation by `L(W)`. -/
  map_conjSubst : ∀ a ∈ levi W τ, ∀ ψ : MvPolynomial (Fin k × Fin k) O, I (conjSubst ι a ψ) = I ψ
  /-- `I` vanishes on bad monomials. -/
  map_monomial_eq_zero : ∀ α : Fin k × Fin k →₀ ℕ,
    t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → I (monomial α 1) = 0
  /-- If `ψ` has degree at most `D` and the bad monomials of all its conjugates have coefficients
  in the ideal `J`, then `I ψ ≡ c * ψ(1)` modulo `J`. -/
  sub_evalAtOne_mem : ∀ (J : Ideal O) (ψ : MvPolynomial (Fin k × Fin k) O), ψ.totalDegree ≤ D →
    (∀ a ∈ levi W τ, ∀ α : Fin k × Fin k →₀ ℕ,
      t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → (conjSubst ι a ψ).coeff α ∈ J) →
    I ψ - evalAtOne c ψ ∈ J

/-- An `O`-linear form `l` on polynomials, applied entry by entry to a matrix `X`, commutes with
multiplication by constant matrices `A` and `B`. -/
lemma map_C_mul_mul_C {O σ : Type} [CommRing O] [Fintype σ] {ν : Type*} (A B : Matrix σ σ O)
    (X : Matrix σ σ (MvPolynomial ν O)) (l : Dual O (MvPolynomial ν O)) :
    (A.map C * X * B.map C).map l = A * X.map l * B := by
  ext i j
  simp [mul_comm (∑ _, _), C_mul', Matrix.mul_apply]

/-- A form of Nakayama's lemma: a submodule `V` of a finite module `M` over a local ring `W` is
everything if every linear map from `M ⧸ V` to the residue field is zero. -/
lemma eq_top_of_forall_linearMap_residueField_eq_zero {W : Type} [CommRing W] [IsLocalRing W]
    {M : Type*} [AddCommGroup M] [Module W M] [Module.Finite W M] {V : Submodule W M}
    (h_zero : ∀ l : (M ⧸ V) →ₗ[W] ResidueField W, l = 0) :
    V = ⊤ := by
  rw [← Submodule.Quotient.subsingleton_iff, ← subsingleton_tensorProduct (R := W),
    ← subsingleton_dual_iff (ResidueField W),
    ← (liftBaseChangeEquiv (ResidueField W)).subsingleton_congr]
  exact subsingleton_of_forall_eq 0 h_zero

/-- Zariski density over local rings. Let the polynomial `g` over the local ring `W` be homogeneous
of degree `e` and take a unit value at some point `b₀`, and let `n + e ≤ Nat.card` of the residue
field of `W`. Let `γ` run over `Monomials σ n`, the exponent vectors of degree `n`, and let
`ι : W → O` be a ring map. Then the vectors `γ ↦ ι (b ^ γ)`, at the points `b` where `g (b)` is a
unit, span `Monomials σ n → O`: a submodule `V` that contains them is everything. -/
lemma eq_top_of_eval_monomial {W O σ : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (ι : W →+* O) [Fintype σ] [DecidableEq σ] (n : ℕ) {e : ℕ} {g : MvPolynomial σ W}
    (hg : g.IsHomogeneous e) (hW : n + e ≤ Nat.card (ResidueField W)) {b₀ : σ → W}
    (hb₀ : IsUnit (eval b₀ g)) {V : Submodule O (Monomials σ n → O)}
    (hV : ∀ b : σ → W, IsUnit (eval b g) →
      (fun γ : Monomials σ n ↦ ι (eval b (monomial γ.val 1))) ∈ V) : V = ⊤ := by
  -- Pull `V` back to a submodule `V'` over `W`; if `V'` is everything, then `V` contains a basis.
  let ιPi : (Monomials σ n → W) →ₛₗ[ι] Monomials σ n → O :=
    { toFun v := ι ∘ v, map_add' := by simp, map_smul' := by simp [_root_.funext_iff] }
  let V' : Submodule W (Monomials σ n → W) := V.comap ιPi
  suffices hV' : V' = ⊤ by
    refine (eq_top_iff_forall_basis_mem (Pi.basisFun O (Monomials σ n))).2 fun γ ↦ ?_
    simpa [Pi.single, Function.comp_update, ιPi, V'] using hV'.ge (mem_top (x := Pi.single γ 1))
  -- By Nakayama's lemma it suffices that every linear map `l` from the quotient to the residue
  -- field is zero. Its values are the coefficients of a form `F` of degree `n`.
  refine eq_top_of_forall_linearMap_residueField_eq_zero fun l ↦ ?_
  let F : MvPolynomial σ (ResidueField W) :=
    ∑ γ : Monomials σ n, monomial γ.val (l (V'.mkQ (Pi.single γ 1)))
  suffices hF_zero : F = 0 by
    ext γ
    simpa [F, coeff_sum] using congrArg (·.coeff γ.val) hF_zero
  have hF_hom : F.IsHomogeneous n := .sum _ _ _ fun γ _ ↦ isHomogeneous_monomial _ γ.degree_eq
  have hg_ne : g.map (residue W) ≠ 0 := fun h ↦ by simpa [h, map_eval] using hb₀.map (residue W)
  -- Where `g` is a unit the vector of values of the monomials lies in `V'`, so `F` vanishes there.
  have h_eval (z : σ → ResidueField W) : eval z (F * g.map (residue W)) = 0 := by
    obtain ⟨b, rfl⟩ : ∃ b : σ → W, residue W ∘ b = z := residue_surjective.comp_left z
    let v : Monomials σ n → W := fun γ ↦ eval b (monomial γ.val 1)
    have h_value : eval (residue W ∘ b) F = l (V'.mkQ v) := calc
      eval (residue W ∘ b) F = ∑ γ : Monomials σ n, v γ • l (V'.mkQ (Pi.single γ 1)) := by
        simp [F, v, mul_comm, Algebra.smul_def, eval_monomial]
      _ = l (V'.mkQ v) := by simp_rw [← map_smul, ← map_sum, ← pi_eq_sum_univ' v]
    rw [map_mul, h_value, ← map_eval]
    by_cases hb : IsUnit (eval b g)
    · simp [(Quotient.mk_eq_zero V').2 (show v ∈ V' from hV b hb)]
    · simp [(residue_eq_zero_iff _).2 hb]
  -- A form of degree `n + e` that vanishes on a field with at least `n + e` elements is zero.
  refine (mul_eq_zero_iff_right hg_ne).1 ?_
  exact (hF_hom.mul (hg.map _)).eq_zero_of_forall_eval_eq_zero_of_le_card h_eval
    ((Nat.cast_le.2 hW).trans (Cardinal.natCast_toNat_le _))

section SchurAlgebra

/-- The generic block matrix of the labelling `τ` of the indices, transposed: the entry at `(i, j)`
is the variable `X (j, i)` if `τ i = τ j` and `0` otherwise. This is the index order of
`Matrix.vec`. -/
noncomputable def leviGeneric {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × Fin k) O) :=
  of fun i j : Fin k ↦ C (if τ i = τ j then 1 else 0) * X (j, i)

/-- The `d`-th tensor power of the generic block matrix `leviGeneric O τ`. -/
noncomputable def leviTensor {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) (d : ℕ) :
    Matrix (Fin d → Fin k) (Fin d → Fin k) (MvPolynomial (Fin k × Fin k) O) :=
  kroneckerPi fun _ : Fin d ↦ leviGeneric O τ

/-- The map onto the Schur algebra of degree `d`: a linear form, given by its values on the
monomials of degree `d`, is applied to the entries of `leviTensor O τ d`. -/
noncomputable def schurMap {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) (d : ℕ) :
    (Monomials (Fin k × Fin k) d → O) →ₗ[O] Matrix (Fin d → Fin k) (Fin d → Fin k) O :=
  (Pi.basisFun O (Monomials (Fin k × Fin k) d)).constr O fun γ : Monomials (Fin k × Fin k) d ↦
    (leviTensor O τ d).map (·.coeff γ.val)

/-- The values of the monomials of degree `d` at the point `a` of the Levi subgroup, mapped to `O`
by `ι`. The variable `X (j, i)` takes the value `a i j`, as in `Matrix.vec`. -/
noncomputable def leviMonomialValues {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) (d : ℕ) (a : levi W τ) : Monomials (Fin k × Fin k) d → O :=
  fun γ ↦ aeval (ι ∘ vec (a.val : Matrix (Fin k) (Fin k) W)) (monomial γ.val (1 : O))

/-- The coefficients of degree `d` of a polynomial, scaled by `η`: `ψ ↦ (γ ↦ coeff γ ψ * η γ)`. -/
noncomputable def scaledCoeff {k : ℕ} {O : Type} [CommRing O] (η : (Fin k × Fin k →₀ ℕ) → O)
    (d : ℕ) :
    MvPolynomial (Fin k × Fin k) O →ₗ[O] Monomials (Fin k × Fin k) d → O :=
  pi fun γ : Monomials (Fin k × Fin k) d ↦ (lcoeff O γ.val).smulRight (η γ.val)

/-- Polynomials as operators: the element `ψ♯` of the Schur algebra of degree `d` dual to the
polynomial `ψ`, a matrix that acts on `(O ^ k)^{⊗ d}`. For multi-indices `i, j : Fin d → Fin k` its
entry at `(i, j)` is `η α` times the coefficient in `ψ` of the monomial `α = ∏ l, X (j l, i l)` if
`τ (i l) = τ (j l)` for all `l`, and `0` otherwise. Only the part of degree `d` of `ψ` matters. -/
noncomputable def dualOperator {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    (η : (Fin k × Fin k →₀ ℕ) → O) (d : ℕ) :
    MvPolynomial (Fin k × Fin k) O →ₗ[O] Matrix (Fin d → Fin k) (Fin d → Fin k) O :=
  schurMap O τ d ∘ₗ scaledCoeff η d

/-- The map that sends `c` to the image of the basis tensor with indices `j` under the element
`schurMap O τ d c` of the Schur algebra. -/
noncomputable def tensorOrbit {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (j : Fin d → Fin k) : (Monomials (Fin k × Fin k) d → O) →ₗ[O] (Fin d → Fin k) → O :=
  toLin'.toLinearMap.flip (Pi.single j 1) ∘ₗ schurMap O τ d

/-- The submodule `U₊` of the `d`-th tensor power of `O ^ k` that is generated under the Schur
algebra by the basis tensors `j` whose weight `∑ l, ρ (j l)` exceeds `t`. -/
noncomputable def largeWeightSubmodule {k : ℕ} (O : Type) [CommRing O] (τ : Fin k → ℕ)
    (ρ : Fin k → ℤ) (t : ℤ) (d : ℕ) : Submodule O ((Fin d → Fin k) → O) :=
  ⨆ j : {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)}, range (tensorOrbit O τ j.val)

/-- `largeWeightSubmodule` is a finite sum of images of finite modules. -/
instance finite_largeWeightSubmodule {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (ρ : Fin k → ℤ) (t : ℤ) :
    Module.Finite O (largeWeightSubmodule O τ ρ t d) :=
  inferInstanceAs (Module.Finite O (⨆ j : {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)},
    range (tensorOrbit O τ j.val) : Submodule O ((Fin d → Fin k) → O)))

lemma tensorOrbit_apply {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (j : Fin d → Fin k) (c : Monomials (Fin k × Fin k) d → O) :
    tensorOrbit O τ j c = schurMap O τ d c *ᵥ Pi.single j 1 := rfl

/-- An element `schurMap O τ d c` of the Schur algebra maps a basis tensor `j` of weight
`∑ l, ρ (j l) > t` into `largeWeightSubmodule O τ ρ t d`, which such images generate. -/
lemma schurMap_mulVec_single_mem_largeWeightSubmodule {k : ℕ} {O : Type} [CommRing O]
    (τ : Fin k → ℕ) {d : ℕ} {ρ : Fin k → ℤ} {t : ℤ} {j : Fin d → Fin k}
    (hj : t < ∑ l : Fin d, ρ (j l)) (c : Monomials (Fin k × Fin k) d → O) :
    schurMap O τ d c *ᵥ Pi.single j 1 ∈ largeWeightSubmodule O τ ρ t d :=
  mem_iSup_of_mem ⟨j, hj⟩ ⟨c, rfl⟩

/-- The entry `(i, j)` of `leviTensor O τ d`, the `d`-th tensor power of the generic block matrix,
is the monomial `∏ l, X (j l, i l)` if `τ (i l) = τ (j l)` for all `l`, and zero otherwise. -/
lemma leviTensor_apply {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (i j : Fin d → Fin k) :
    leviTensor O τ d i j = monomial (∑ l : Fin d, single (j l, i l) 1)
      (∏ l : Fin d, if τ (i l) = τ (j l) then 1 else 0) := by
  simp only [leviTensor, leviGeneric, kroneckerPi, of_apply, C_mul_X_eq_monomial, monomial_sum_prod]

lemma scaledCoeff_apply {k : ℕ} {O : Type} [CommRing O] {d : ℕ} (η : (Fin k × Fin k →₀ ℕ) → O)
    (ψ : MvPolynomial (Fin k × Fin k) O) (γ : Monomials (Fin k × Fin k) d) :
    scaledCoeff η d ψ γ = ψ.coeff γ.val * η γ.val := rfl

lemma dualOperator_apply {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (η : (Fin k × Fin k →₀ ℕ) → O) (ψ : MvPolynomial (Fin k × Fin k) O) :
    dualOperator τ η d ψ = schurMap O τ d (scaledCoeff η d ψ) := rfl

/-- If `α` has a nonzero coefficient in the entry `(i, j)` of the tensor power `leviTensor O τ d` of
the generic block matrix, then the weight of `α` under `w` is `∑ l, w (j l, i l)`. -/
lemma weight_eq_of_coeff_leviTensor_ne_zero {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    {d : ℕ} (i j : Fin d → Fin k) (α : Fin k × Fin k →₀ ℕ) (w : Fin k × Fin k → ℤ)
    (h_coeff : (leviTensor O τ d i j).coeff α ≠ 0) :
    weight w α = ∑ l : Fin d, w (j l, i l) := by
  obtain rfl : ∑ l : Fin d, single (j l, i l) 1 = α := by simp_all [leviTensor_apply]
  simp [weight]

lemma isHomogeneous_leviTensor {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (i j : Fin d → Fin k) : (leviTensor O τ d i j).IsHomogeneous d := by
  simpa [leviTensor_apply] using isHomogeneous_monomial _ (by simp)

/-- Let `T = leviTensor O τ d` be the `d`-th tensor power of the generic block matrix of `τ`, a
matrix of polynomials. The linear map `schurMap O τ d` sends the basis vector at a monomial `γ` of
degree `d` to the matrix of the coefficients of `γ` in the entries of `T`. It sends the vector of
values of a linear form `l` on these monomials to `T` with `l` applied to each entry. -/
lemma schurMap_apply_monomial {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (l : Dual O (MvPolynomial (Fin k × Fin k) O)) :
    schurMap O τ d (fun γ : Monomials (Fin k × Fin k) d ↦ l (monomial γ.val 1)) =
      (leviTensor O τ d).map l := by
  ext i j
  have h_sum : ∑ γ : Monomials (Fin k × Fin k) d,
      (leviTensor O τ d i j).coeff γ.val • monomial γ.val 1 = leviTensor O τ d i j :=
    sum_monomials_eq_of_isHomogeneous (isHomogeneous_leviTensor τ i j)
  rw [Matrix.map_apply, ← h_sum]
  simp [Matrix.sum_apply, schurMap, mul_comm]

/-- Evaluation at `ι ∘ b` goes, in the Schur algebra, to the `d`-th tensor power of the generic
block matrix `leviGeneric W τ` evaluated at `b` and mapped to `O` by `ι`. -/
lemma schurMap_aeval {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O)
    {d : ℕ} (b : Fin k × Fin k → W) :
    schurMap O τ d (fun γ : Monomials (Fin k × Fin k) d ↦ aeval (ι ∘ b) (monomial γ.val (1 : O))) =
      kroneckerPi fun _ : Fin d ↦ ((leviGeneric W τ).map (eval b)).map ι := by
  refine (schurMap_apply_monomial τ (aeval (ι ∘ b)).toLinearMap).trans ?_
  ext i j
  simp [leviTensor, leviGeneric, kroneckerPi, apply_ite ι, apply_ite (eval _)]

/-- The generic block matrix evaluated at a point `a` of the Levi subgroup is `a`. -/
lemma leviGeneric_map_eval {k : ℕ} {W : Type} [CommRing W] (τ : Fin k → ℕ) (a : levi W τ) :
    (leviGeneric W τ).map (eval (vec (a.val : Matrix (Fin k) (Fin k) W))) = a.val := by
  ext i j
  by_cases hij : τ i = τ j
  · simp [leviGeneric, hij]
  · simp [leviGeneric, hij, a.prop i j hij]

/-- The image in the Schur algebra of a point `a` of the Levi subgroup (`leviMonomialValues` lists
the values of the monomials at `a`) is the `d`-th tensor power of `ι(a)`. -/
lemma schurMap_leviMonomialValues {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ)
    (ι : W →+* O) {d : ℕ} (a : levi W τ) :
    schurMap O τ d (leviMonomialValues τ ι d a) =
      kroneckerPi fun _ : Fin d ↦ (a.val : Matrix (Fin k) (Fin k) W).map ι := by
  rw [← leviGeneric_map_eval τ a]
  exact schurMap_aeval τ ι _

/-- The element `dualOperator τ η d (monomial α 1)` of the Schur algebra dual to the monomial `α`
has as entries the coefficients of `α` in the entries of the tensor power `leviTensor O τ d` of the
generic block matrix, times `η α`. -/
lemma dualOperator_monomial {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (η : (Fin k × Fin k →₀ ℕ) → O) (α : Fin k × Fin k →₀ ℕ) :
    dualOperator τ η d (monomial α 1) = (leviTensor O τ d).map (η α • lcoeff O α) := by
  rw [← schurMap_apply_monomial, dualOperator_apply]
  exact congrArg _ (funext fun γ ↦ by simp +contextual [scaledCoeff_apply, eq_comm])

/-- The operator `dualOperator τ η d (monomial α 1)` dual to the monomial `α` kills the basis tensor
`Pi.single j 1` unless the weight `∑ l, ρ (j l)` of `j` equals the weight of `α`. Here the weight of
`α` is `weight (fun v ↦ ρ v.1) α`. -/
lemma dualOperator_monomial_mulVec_single_eq_zero {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    {d : ℕ} (η : (Fin k × Fin k →₀ ℕ) → O) (ρ : Fin k → ℤ) {α : Fin k × Fin k →₀ ℕ}
    {j : Fin d → Fin k} (h_ne : weight (fun v : Fin k × Fin k ↦ ρ v.1) α ≠ ∑ l : Fin d, ρ (j l)) :
    dualOperator τ η d (monomial α 1) *ᵥ Pi.single j 1 = 0 := by
  have h_zero (i : Fin d → Fin k) : (leviTensor O τ d i j).coeff α = 0 :=
    by_contra fun h ↦ h_ne (weight_eq_of_coeff_leviTensor_ne_zero τ i j α _ h)
  ext i
  simp [dualOperator_monomial, mulVec_single, h_zero]

/-- The trace of the `d`-th tensor power of the generic block matrix is the `d`-th power of the sum
of the diagonal variables, written here as the linear form with coefficients the matrix `1`. -/
lemma trace_leviTensor {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ} :
    (leviTensor O τ d).trace =
      (∑ v : Fin k × Fin k, vec (1 : Matrix (Fin k) (Fin k) O) v • X v) ^ d := by
  simp [leviTensor, leviGeneric, kroneckerPi, sum_pow', Matrix.trace, Matrix.one_apply,
    sum_prod_type]

/-- The matrix `dualOperator τ η d (monomial α 1)`, indexed by multi-indices `i, j : Fin d → Fin k`,
has the entry `η α` where `α` is the monomial `∏ l, X (j l, i l)` and `τ (i l) = τ (j l)` for all
`l`, and `0` elsewhere. If `α` has degree `d`, its trace is the multinomial coefficient of `α` times
`η α` times the value of the monomial at the matrix `1`. Otherwise it is zero. -/
lemma trace_dualOperator_monomial {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (η : (Fin k × Fin k →₀ ℕ) → O) (α : Fin k × Fin k →₀ ℕ) :
    (dualOperator τ η d (monomial α 1)).trace =
      if degree α = d then evalAtOne (α.multinomial * η α) (monomial α 1) else 0 := by
  have h_trace : (dualOperator τ η d (monomial α 1)).trace =
      η α * (leviTensor O τ d).trace.coeff α := by
    simp [dualOperator_monomial, Matrix.trace, Finset.mul_sum]
  have h_coeff : (leviTensor O τ d).trace.coeff α = if degree α = d then
      α.multinomial * eval (vec (1 : Matrix (Fin k) (Fin k) O)) (monomial α 1) else 0 := by
    -- This is the multinomial theorem.
    rw [trace_leviTensor, coeff_linearCombination_X_pow_of_fintype]
    simp [eval_monomial, degree_apply, Finsupp.sum]
  rw [h_trace, h_coeff, mul_ite, mul_zero, evalAtOne_apply, mul_left_comm, mul_assoc]

/-- For `a` in the Levi subgroup, the entries `a⁻¹ s j` and `a i t` vanish off the blocks, so on
their product the conditions `τ i = τ j` and `τ t = τ s` agree. -/
lemma ite_inv_mul_eq_of_mem_levi {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ)
    (ι : W →+* O) {a : GL (Fin k) W} (ha : a ∈ levi W τ) (i j s t : Fin k) :
    (if τ i = τ j then ι (a⁻¹.val s j) * ι (a.val i t) else 0) =
      if τ t = τ s then ι (a⁻¹.val s j) * ι (a.val i t) else 0 := by
  have h_inv : τ s ≠ τ j → a⁻¹.val s j = 0 := inv_mem ha s j
  have h_val : τ i ≠ τ t → a.val i t = 0 := ha i t
  grind

/-- Let `a ∈ GL_k(W)` lie in the Levi subgroup `levi W τ`. Let `G = leviGeneric O τ` be the matrix
with the variable `X (j, i)` at `(i, j)` if `τ i = τ j` and `0` otherwise. The linear substitution
of the variables (`linSubst`) by the transpose of the Kronecker product of `ι(a⁻¹)ᵀ` and `ι(a)`
takes `G` to `ι(a) * G * ι(a⁻¹)`. -/
lemma leviGeneric_map_linSubst_transpose {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {a : GL (Fin k) W} (ha : a ∈ levi W τ) :
    (leviGeneric O τ).map (linSubst (a⁻¹.valᵀ.kroneckerMap (fun s t : W ↦ ι s * ι t) a.val)ᵀ) =
      (a.val.map ι).map C * leviGeneric O τ * (a⁻¹.val.map ι).map C := by
  ext1 i j
  calc _ = ∑ s, ∑ t, (if τ i = τ j then ι (a⁻¹.val s j) * ι (a.val i t) else 0) • X (s, t) := by
        by_cases hij : τ i = τ j <;> simp [leviGeneric, linSubst, sum_prod_type, hij]
    _ = ∑ s, ∑ t, (if τ t = τ s then ι (a⁻¹.val s j) * ι (a.val i t) else 0) • X (s, t) := by
        simp only [ite_inv_mul_eq_of_mem_levi τ ι ha i j]
    _ = _ := by
        simp [leviGeneric, Matrix.mul_apply, Finset.mul_sum, apply_ite, ← C_mul', mul_comm,
          mul_left_comm]

/-- Let `ψ♯ = dualOperator τ η d ψ` be the matrix on `(O ^ k)^{⊗ d}` whose entry at the
multi-indices `(i, j)` is `η α` times the coefficient in `ψ` of `α = ∏ l, X (j l, i l)` if
`τ (i l) = τ (j l)` for all `l`, and `0` otherwise. Assume `IsAdjointWeight η`: the linear
substitutions by a matrix and by its transpose are adjoint for the diagonal form with
`⟨x ^ α, x ^ α⟩ = η α`. Let `a ∈ GL_k(W)` have `a i j = 0` whenever `τ i ≠ τ j`. Then the
substitution `conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)` in `ψ` conjugates `ψ♯` by
`schurMap O τ d (leviMonomialValues τ ι d a)`, which is the tensor power `ι(a)^{⊗ d}`. -/
lemma dualOperator_conjSubst {k : ℕ} {W O : Type} [CommRing W] [CommRing O] (τ : Fin k → ℕ)
    (ι : W →+* O) {d : ℕ} {η : (Fin k × Fin k →₀ ℕ) → O} (h_adj : IsAdjointWeight η)
    (a : levi W τ) (ψ : MvPolynomial (Fin k × Fin k) O) :
    dualOperator τ η d (conjSubst ι a.val ψ) =
      schurMap O τ d (leviMonomialValues τ ι d a) * dualOperator τ η d ψ *
        schurMap O τ d (leviMonomialValues τ ι d a⁻¹) := by
  let P : Matrix (Fin d → Fin k) (Fin d → Fin k) O := schurMap O τ d (leviMonomialValues τ ι d a)
  let P' : Matrix (Fin d → Fin k) (Fin d → Fin k) O := schurMap O τ d (leviMonomialValues τ ι d a⁻¹)
  -- Both sides are linear in `ψ`, so it is enough to treat a monomial.
  suffices h_lin : dualOperator τ η d ∘ₗ conjSubst ι a.val =
      mulLeftRight O (P, P') ∘ₗ dualOperator τ η d from LinearMap.congr_fun h_lin ψ
  refine linearMap_ext fun α ↦ ext_ring ?_
  let A : Matrix (Fin k × Fin k) (Fin k × Fin k) O :=
    a.val⁻¹.valᵀ.kroneckerMap (fun s t : W ↦ ι s * ι t) a.val.val
  have h_factor : (leviGeneric O τ).map (linSubst Aᵀ) =
      (a.val.val.map ι).map C * leviGeneric O τ * (a.val⁻¹.val.map ι).map C :=
    leviGeneric_map_linSubst_transpose τ ι a.prop
  have h_tensor : (leviTensor O τ d).map (linSubst Aᵀ) = P.map C * leviTensor O τ d * P'.map C :=
    calc _ = kroneckerPi fun _ : Fin d ↦ (leviGeneric O τ).map (linSubst Aᵀ) :=
          (kroneckerPi_map (fun _ : Fin d ↦ leviGeneric O τ) (linSubst Aᵀ).toRingHom).symm
      _ = _ := by
          simp only [h_factor, P, P', schurMap_leviMonomialValues, leviTensor, ← kroneckerPi_map,
            ← kroneckerPi_mul, InvMemClass.coe_inv]
  -- Adjointness moves the substitution, transposed, onto the entries of `leviTensor`.
  calc dualOperator τ η d (conjSubst ι a.val (monomial α 1))
      = (leviTensor O τ d).map ((η α • lcoeff O α) ∘ₗ (linSubst Aᵀ).toLinearMap) := by
        rw [← schurMap_apply_monomial, dualOperator_apply]
        congr 1
        ext γ
        rw [scaledCoeff_apply, conjSubst]
        exact h_adj A γ α
    _ = P * dualOperator τ η d (monomial α 1) * P' := by
        rw [dualOperator_monomial, ← map_C_mul_mul_C, ← h_tensor, Matrix.map_map,
          LinearMap.coe_comp, AlgHom.coe_toLinearMap]

/-- The product of two points of the Levi subgroup goes to the product of their images in the
Schur algebra of degree `d`, which are the tensor powers of their images under `ι`. -/
lemma schurMap_leviMonomialValues_mul {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (a a' : levi W τ) :
    schurMap O τ d (leviMonomialValues τ ι d (a * a')) =
      schurMap O τ d (leviMonomialValues τ ι d a) *
        schurMap O τ d (leviMonomialValues τ ι d a') := by
  simp [schurMap_leviMonomialValues, ← kroneckerPi_mul]

/-- The images of `a⁻¹` and `a` in the Schur algebra of degree `d` are inverse matrices. -/
lemma schurMap_leviMonomialValues_inv_mul {k : ℕ} {W O : Type} [CommRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (a : levi W τ) :
    schurMap O τ d (leviMonomialValues τ ι d a⁻¹) * schurMap O τ d (leviMonomialValues τ ι d a) =
      1 := by
  simp [← schurMap_leviMonomialValues_mul, schurMap_leviMonomialValues τ ι 1]

/-- The determinant of the generic block matrix is homogeneous of degree `k`. -/
lemma isHomogeneous_det_leviGeneric {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) :
    (leviGeneric O τ).det.IsHomogeneous k := by
  rw [det_apply']
  refine .sum _ _ _ fun π _ ↦ .C_mul ?_ _
  simpa using IsHomogeneous.prod univ (fun i : Fin k ↦ leviGeneric O τ (π i) i) 1
    fun i _ ↦ isHomogeneous_C_mul_X _ (i, π i)

/-- The points of the Levi subgroup `levi W τ` span the Schur algebra of degree `d`, if the residue
field of `W` is finite with at least `d + k` elements. A submodule `V` is `⊤` as soon as it contains
every `c` with the same `schurMap O τ d` image as some `leviMonomialValues τ ι d a`. -/
lemma eq_top_of_schurMap_eq_leviMonomialValues {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W))
    (V : Submodule O (Monomials (Fin k × Fin k) d → O))
    (hV : ∀ {c : Monomials (Fin k × Fin k) d → O} (a : levi W τ),
      schurMap O τ d c = schurMap O τ d (leviMonomialValues τ ι d a) → c ∈ V) :
    V = ⊤ := by
  -- The block part of a matrix lies in the Levi subgroup if its determinant is a unit.
  have h_unit_one :
      IsUnit (eval (vec (1 : Matrix (Fin k) (Fin k) W)) (leviGeneric W τ).det) := by
    simp [RingHom.map_det, show (leviGeneric W τ).map (eval (vec 1)) = 1 from
      leviGeneric_map_eval τ 1]
  refine eq_top_of_eval_monomial ι d (isHomogeneous_det_leviGeneric τ) hW h_unit_one
    fun b hb ↦ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hb
  let g : GL (Fin k) W := GeneralLinearGroup.mk'' ((leviGeneric W τ).map (eval b)) hb
  have hg_levi : g ∈ levi W τ := by
    intro i j hij
    simp [g, leviGeneric, hij]
  have h_point : schurMap O τ d (fun γ ↦ aeval (ι ∘ b) (monomial γ.val (1 : O))) =
      schurMap O τ d (leviMonomialValues τ ι d ⟨g, hg_levi⟩) :=
    (schurMap_aeval τ ι b).trans (schurMap_leviMonomialValues τ ι ⟨g, hg_levi⟩).symm
  simpa [eval_monomial, aeval_monomial] using hV ⟨g, hg_levi⟩ h_point

/-- Let `levi W τ` be the group of the `a ∈ GL_k(W)` with `a i j = 0` whenever `τ i ≠ τ j`; the
matrix `schurMap O τ d (leviMonomialValues τ ι d a)` is the tensor power `ι(a)^{⊗ d}`. Let
`U₊ = largeWeightSubmodule O τ ρ t d ⊆ (O ^ k)^{⊗ d}` be generated, under the Schur algebra of this
group, by the basis tensors `j` with `∑ l, ρ (j l) > t`. If the residue field of `W` is finite with
at least `d + k` elements, the images of these tensors under the `ι(a)^{⊗ d}` already span `U₊`: it
lies in every submodule `N` that contains them. -/
lemma largeWeightSubmodule_le_of_forall_leviMonomialValues {k : ℕ} {W O : Type} [CommRing W]
    [IsLocalRing W] [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ}
    (hW : d + k ≤ Nat.card (ResidueField W)) {ρ : Fin k → ℤ} {t : ℤ}
    {N : Submodule O ((Fin d → Fin k) → O)}
    (hN : ∀ (a : levi W τ) (j : Fin d → Fin k), t < ∑ l : Fin d, ρ (j l) →
      schurMap O τ d (leviMonomialValues τ ι d a) *ᵥ Pi.single j 1 ∈ N) :
    largeWeightSubmodule O τ ρ t d ≤ N := by
  refine iSup_le fun ⟨j, hj⟩ ↦ range_le_iff_comap.2 ?_
  refine eq_top_of_schurMap_eq_leviMonomialValues τ ι hW (N.comap (tensorOrbit O τ j))
    fun {c} a hc ↦ ?_
  simpa only [mem_comap, tensorOrbit_apply, hc] using hN a j hj

/-- The matrices `schurMap O τ d c`, for vectors `c` indexed by the monomials of degree `d` in the
entries of a `k × k` matrix, form the Schur algebra of the Levi subgroup whose blocks are the fibres
of `τ`. The submodule `largeWeightSubmodule O τ ρ t d` of `(O ^ k)^{⊗ d}` is spanned by the images
under these matrices of the basis tensors `j` with `∑ l, ρ (j l) > t`. If the residue field of `W`
is finite with at least `d + k` elements, each of these matrices keeps the submodule. -/
lemma schurMap_mem_largeWeightSubmodule {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W))
    (ρ : Fin k → ℤ) (t : ℤ) (c : Monomials (Fin k × Fin k) d → O) :
    ∀ v ∈ largeWeightSubmodule O τ ρ t d,
      (schurMap O τ d c).toLin' v ∈ largeWeightSubmodule O τ ρ t d := by
  let U : Submodule O ((Fin d → Fin k) → O) := largeWeightSubmodule O τ ρ t d
  -- The vectors `c` whose image in the Schur algebra preserves `U` form a submodule.
  let S : Submodule O (Monomials (Fin k × Fin k) d → O) :=
    (U.compatibleMaps U).comap (toLin'.toLinearMap ∘ₗ schurMap O τ d)
  -- By density twice, it is enough to multiply two points of the Levi subgroup.
  have h_top : S = ⊤ := by
    refine eq_top_of_schurMap_eq_leviMonomialValues τ ι hW S fun {c'} a hc' ↦ ?_
    change U ≤ U.comap (schurMap O τ d c').toLin'
    rw [hc']
    refine largeWeightSubmodule_le_of_forall_leviMonomialValues τ ι hW fun a' j hj ↦ ?_
    rw [mem_comap, toLin'_apply, mulVec_mulVec, ← schurMap_leviMonomialValues_mul]
    exact schurMap_mulVec_single_mem_largeWeightSubmodule τ hj (leviMonomialValues τ ι d (a * a'))
  exact h_top.ge (mem_top (x := c))

/-- The action of the Schur algebra on `U₊ = largeWeightSubmodule O τ ρ t d`, the submodule of the
`d`-th tensor power of `O ^ k` that it generates from the basis tensors `j` of weight
`∑ l, ρ (j l) > t`. The vector `c` acts by the restriction of the matrix `schurMap O τ d c`; the
ring map `ι` and the bound `hW` serve only to show that this matrix keeps `U₊`. -/
noncomputable def largeWeightRep {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) :
    (Monomials (Fin k × Fin k) d → O) →ₗ[O] End O (largeWeightSubmodule O τ ρ t d) where
  toFun c := (schurMap O τ d c).toLin'.restrict (schurMap_mem_largeWeightSubmodule τ ι hW ρ t c)
  map_add' := by simp [LinearMap.ext_iff, restrict_apply]
  map_smul' := by simp [LinearMap.ext_iff, restrict_apply]

lemma coe_largeWeightRep_apply {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (c : Monomials (Fin k × Fin k) d → O) (v : largeWeightSubmodule O τ ρ t d) :
    (largeWeightRep τ ι hW ρ t c v : (Fin d → Fin k) → O) = schurMap O τ d c *ᵥ v.val :=
  rfl

end SchurAlgebra

section Trace

/-- An endomorphism of a finite free module with values in `J` times the module has its trace in
the ideal `J`. -/
lemma trace_mem_of_forall_mem_smul_top {O : Type} [CommRing O] {M : Type*} [AddCommGroup M]
    [Module O M] [Free O M] [Module.Finite O M] {J : Ideal O} {f : End O M}
    (hf : ∀ v : M, f v ∈ J • (⊤ : Submodule O M)) : trace O M f ∈ J := by
  have h_dual (l : Dual O M) : J • (⊤ : Submodule O M) ≤ Submodule.comap l J :=
    smul_le.2 fun c hc v _ ↦ by simpa using J.mul_mem_right (l v) hc
  let b := Free.chooseBasis O M
  rw [trace_eq_matrix_trace O b]
  exact J.sum_mem fun i _ ↦ by simpa [toMatrix_apply] using h_dual (b.coord i) (hf (b i))

/-- The trace on `U₊ = largeWeightSubmodule O τ ρ t d` of the operator `ψ♯ = dualOperator τ η d ψ`,
which keeps `U₊` because it lies in the Schur algebra (`schurMap_mem_largeWeightSubmodule`). -/
noncomputable def largeWeightTrace {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) : Dual O (MvPolynomial (Fin k × Fin k) O) :=
  trace O (largeWeightSubmodule O τ ρ t d) ∘ₗ largeWeightRep τ ι hW ρ t ∘ₗ scaledCoeff η d

/-- `largeWeightTrace` at `ψ` is the trace on `U₊ = largeWeightSubmodule O τ ρ t d` of the action
(`largeWeightRep`) of the vector `scaledCoeff η d ψ`, whose entries are the coefficients of degree
`d` of `ψ` times the weights `η`. -/
lemma largeWeightTrace_apply {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (ψ : MvPolynomial (Fin k × Fin k) O) :
    largeWeightTrace τ ι hW ρ t η ψ =
      trace O (largeWeightSubmodule O τ ρ t d) (largeWeightRep τ ι hW ρ t (scaledCoeff η d ψ)) :=
  rfl

/-- The part of degree `d` of the average: the trace of `ψ♯ = dualOperator τ η d ψ` on the whole
tensor power `(O ^ k)^{⊗ d}` minus its trace on `U₊ = largeWeightSubmodule O τ ρ t d`. -/
noncomputable def averagePart {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) : Dual O (MvPolynomial (Fin k × Fin k) O) :=
  traceLinearMap (Fin d → Fin k) O O ∘ₗ dualOperator τ η d - largeWeightTrace τ ι hW ρ t η

lemma averagePart_apply {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (ψ : MvPolynomial (Fin k × Fin k) O) :
    averagePart τ ι hW ρ t η ψ = (dualOperator τ η d ψ).trace - largeWeightTrace τ ι hW ρ t η ψ :=
  rfl

/-- Let the residue field of `W` be finite with at least `d + k` elements, and let the substitutions
by a matrix and by its transpose be adjoint for the diagonal form `⟨x ^ α, x ^ α⟩ = η α`
(`IsAdjointWeight`). Then `averagePart` does not change under the substitution
`conjSubst ι a : X ↦ ι(a⁻¹) * X * ι(a)`, for `a ∈ GL_k(W)` with `a i j = 0` whenever `τ i ≠ τ j`. -/
lemma averagePart_conjSubst {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (h_adj : IsAdjointWeight η) (a : levi W τ)
    (ψ : MvPolynomial (Fin k × Fin k) O) :
    averagePart τ ι hW ρ t η (conjSubst ι a.val ψ) = averagePart τ ι hW ρ t η ψ := by
  -- The point `a` acts by an automorphism on the tensor power and on `U₊`, and both traces are
  -- invariant under conjugation by it.
  let u : End O (largeWeightSubmodule O τ ρ t d) :=
    largeWeightRep τ ι hW ρ t (leviMonomialValues τ ι d a)
  let u' : End O (largeWeightSubmodule O τ ρ t d) :=
    largeWeightRep τ ι hW ρ t (leviMonomialValues τ ι d a⁻¹)
  have h_conj : largeWeightRep τ ι hW ρ t (scaledCoeff η d (conjSubst ι a.val ψ)) =
      u * largeWeightRep τ ι hW ρ t (scaledCoeff η d ψ) * u' := by
    ext1 v
    simp [Subtype.ext_iff, u, u', coe_largeWeightRep_apply, ← dualOperator_apply,
      dualOperator_conjSubst τ ι h_adj, mul_assoc]
  have h_inv : u' * u = 1 := by
    ext1 v
    simp [Subtype.ext_iff, u, u', coe_largeWeightRep_apply, schurMap_leviMonomialValues_inv_mul]
  have h_whole : (dualOperator τ η d (conjSubst ι a.val ψ)).trace =
      (dualOperator τ η d ψ).trace := by
    rw [dualOperator_conjSubst τ ι h_adj, Matrix.trace_mul_cycle,
      schurMap_leviMonomialValues_inv_mul, one_mul]
  rw [averagePart_apply, averagePart_apply, h_whole, largeWeightTrace_apply, largeWeightTrace_apply,
    h_conj, LinearMap.trace_mul_cycle, h_inv, one_mul]

/-- If the row weight `∑ α (r, s) • ρ r` of the monomial `α` exceeds `t`, then the operator
`dualOperator τ η d (monomial α 1)` dual to `α` maps the whole `d`-th tensor power of `O ^ k` into
`largeWeightSubmodule O τ ρ t d`. -/
lemma range_dualOperator_monomial_le {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (ρ : Fin k → ℤ) (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) {α : Fin k × Fin k →₀ ℕ}
    (hα : t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α) :
    (dualOperator τ η d (monomial α 1)).toLin'.range ≤ largeWeightSubmodule O τ ρ t d := by
  rw [range_toLin', span_le]
  rintro _ ⟨j, rfl⟩
  rw [← mulVec_single_one]
  by_cases hj : t < ∑ l : Fin d, ρ (j l)
  · exact schurMap_mulVec_single_mem_largeWeightSubmodule τ hj _
  · rw [dualOperator_monomial_mulVec_single_eq_zero τ η ρ ((not_lt.1 hj).trans_lt hα).ne']
    exact zero_mem _

/-- Let `ψ♯ = dualOperator τ η d ψ` be the matrix on `U = (O ^ k)^{⊗ d}` whose entry at `(i, j)` is
`η α` times the coefficient in `ψ` of `α = ∏ l, X (j l, i l)` if `τ (i l) = τ (j l)` for all `l`,
and `0` otherwise. Let `U₊ = largeWeightSubmodule O τ ρ t d ⊆ U` be generated under the Schur
algebra by the basis tensors `j` of weight `∑ l, ρ (j l) > t`. If the coefficients in `ψ` of the
monomials `α` of row weight `∑ α (r, s) • ρ r > t` lie in the ideal `J`, then `ψ♯` maps every basis
tensor of weight `> t` into `J U₊`. -/
lemma dualOperator_mulVec_single_mem_smul {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    (ρ : Fin k → ℤ) (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) {J : Ideal O}
    {ψ : MvPolynomial (Fin k × Fin k) O}
    (hψ : ∀ α : Fin k × Fin k →₀ ℕ, t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → ψ.coeff α ∈ J)
    {j : Fin d → Fin k} (hj : t < ∑ l : Fin d, ρ (j l)) :
    dualOperator τ η d ψ *ᵥ Pi.single j 1 ∈ J • largeWeightSubmodule O τ ρ t d := by
  have h_expand : dualOperator τ η d ψ *ᵥ Pi.single j 1 =
      ∑ α ∈ ψ.support, ψ.coeff α • dualOperator τ η d (monomial α 1) *ᵥ Pi.single j 1 := by
    conv_lhs => rw [ψ.as_sum, map_sum, sum_mulVec]
    simp only [← smul_mulVec, ← map_smul, smul_eq_mul, mul_one]
  rw [h_expand]
  refine sum_mem fun α _ ↦ ?_
  by_cases hα : t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α
  · exact smul_mem_smul (hψ α hα) (schurMap_mulVec_single_mem_largeWeightSubmodule τ hj _)
  · rw [dualOperator_monomial_mulVec_single_eq_zero τ η ρ ((not_lt.1 hα).trans_lt hj).ne, smul_zero]
    exact zero_mem _

/-- Let `ψ♯ = dualOperator τ η d ψ` be the matrix on `U = (O ^ k)^{⊗ d}` whose entry at `(i, j)` is
`η α` times the coefficient in `ψ` of `α = ∏ l, X (j l, i l)` if `τ (i l) = τ (j l)` for all `l`,
and `0` otherwise. Let `U₊ = largeWeightSubmodule O τ ρ t d ⊆ U` be generated under the Schur
algebra by the basis tensors `j` with `∑ l, ρ (j l) > t`. Let the residue field of `W` be finite
with at least `d + k` elements, and let the substitutions by a matrix and by its transpose be
adjoint for the diagonal form `⟨x ^ α, x ^ α⟩ = η α` (`IsAdjointWeight`). Suppose that in all
conjugates `conjSubst ι a ψ = ψ(ι(a⁻¹) * X * ι(a))`, for `a ∈ GL_k(W)` with `a i j = 0` whenever
`τ i ≠ τ j`, the monomials `α` of row weight `∑ α (r, s) • ρ r > t` have their coefficients in the
ideal `J`. Then `ψ♯` maps `U₊` into `J U₊`. -/
lemma dualOperator_mulVec_mem_smul {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) (h_adj : IsAdjointWeight η) {J : Ideal O}
    {ψ : MvPolynomial (Fin k × Fin k) O}
    (hψ : ∀ a ∈ levi W τ, ∀ α : Fin k × Fin k →₀ ℕ,
      t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → (conjSubst ι a ψ).coeff α ∈ J) :
    ∀ v ∈ largeWeightSubmodule O τ ρ t d,
      dualOperator τ η d ψ *ᵥ v ∈ J • largeWeightSubmodule O τ ρ t d := by
  let U : Submodule O ((Fin d → Fin k) → O) := largeWeightSubmodule O τ ρ t d
  -- By density it is enough to treat the image of a basis tensor `j` of large weight under a point
  -- `a` of the Levi subgroup.
  suffices h_le : U ≤ (J • U).comap (dualOperator τ η d ψ).toLin' from fun v hv ↦ h_le hv
  refine largeWeightSubmodule_le_of_forall_leviMonomialValues τ ι hW fun a j hj ↦ ?_
  let P : Matrix (Fin d → Fin k) (Fin d → Fin k) O := schurMap O τ d (leviMonomialValues τ ι d a)
  -- `dualOperator τ η d ψ * P = P * dualOperator τ η d φ` for the conjugate `φ` of `ψ` by `a⁻¹`,
  -- and `a` keeps `J U₊`.
  have h_move : dualOperator τ η d ψ * P = P * dualOperator τ η d (conjSubst ι (a⁻¹).val ψ) := by
    have h_cancel : P * schurMap O τ d (leviMonomialValues τ ι d a⁻¹) = 1 := by
      simpa only [inv_inv, P] using
        (schurMap_leviMonomialValues_inv_mul (d := d) τ ι a⁻¹)
    rw [dualOperator_conjSubst (d := d) τ ι h_adj a⁻¹ ψ, inv_inv, ← mul_assoc,
      ← mul_assoc, h_cancel, one_mul]
  have h_stable : (J • U).map P.toLin' ≤ J • U := by
    rw [map_smul'']
    exact smul_mono_right J (map_le_iff_le_comap.2 (schurMap_mem_largeWeightSubmodule τ ι hW ρ t _))
  rw [mem_comap, toLin'_apply, mulVec_mulVec, h_move, ← mulVec_mulVec]
  exact h_stable (mem_map_of_mem
    (dualOperator_mulVec_single_mem_smul τ ρ t η (hψ (a⁻¹).val (a⁻¹).prop) hj))

/-- Let `O` be a valuation domain. The submodule `largeWeightSubmodule O τ ρ t d` of the `d`-th
tensor power of `O ^ k`, generated under the Schur algebra by the basis tensors `j` of weight
`∑ l, ρ (j l) > t`, is finitely generated and torsion-free, hence free. -/
lemma free_largeWeightSubmodule {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ) {d : ℕ}
    [IsDomain O] [ValuationRing O] (ρ : Fin k → ℤ) (t : ℤ) :
    Free O (largeWeightSubmodule O τ ρ t d) :=
  have : Flat O (largeWeightSubmodule O τ ρ t d) :=
    Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  free_of_flat_of_isLocalRing

/-- Let `ψ♯ = dualOperator τ η d ψ` be the matrix on `U = (O ^ k)^{⊗ d}` whose entry at `(i, j)` is
`η α` times the coefficient in `ψ` of `α = ∏ l, X (j l, i l)` if `τ (i l) = τ (j l)` for all `l`,
and `0` otherwise. Let `U₊ ⊆ U` be generated under the Schur algebra by the basis tensors `j` with
`∑ l, ρ (j l) > t`; `averagePart` sends `ψ` to the trace of `ψ♯` on `U` minus its trace on `U₊`.
Let `O` be a valuation domain and let the residue field of `W` be finite with at least `d + k`
elements. Then `averagePart` vanishes on a monomial `α` of row weight `∑ α (r, s) • ρ r > t`,
because `α♯` has its image in `U₊`. -/
lemma averagePart_monomial_eq_zero_of_lt {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W]
    [CommRing O] (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W))
    (ρ : Fin k → ℤ) (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) [IsDomain O] [ValuationRing O]
    {α : Fin k × Fin k →₀ ℕ} (hα : t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α) :
    averagePart τ ι hW ρ t η (monomial α 1) = 0 := by
  let U : Submodule O ((Fin d → Fin k) → O) := largeWeightSubmodule O τ ρ t d
  have : Free O U := free_largeWeightSubmodule τ ρ t
  have h_mem (v : (Fin d → Fin k) → O) : (dualOperator τ η d (monomial α 1)).toLin' v ∈ U :=
    range_dualOperator_monomial_le τ ρ t η hα (LinearMap.mem_range_self _ v)
  let f : ((Fin d → Fin k) → O) →ₗ[O] U :=
    (dualOperator τ η d (monomial α 1)).toLin'.codRestrict U h_mem
  have h_restrict : largeWeightRep τ ι hW ρ t (scaledCoeff η d (monomial α 1)) = f ∘ₗ U.subtype :=
    LinearMap.ext fun v ↦ Subtype.ext (coe_largeWeightRep_apply τ ι hW ρ t _ v)
  rw [averagePart_apply, sub_eq_zero, eq_comm]
  calc largeWeightTrace τ ι hW ρ t η (monomial α 1) = trace O U (f ∘ₗ U.subtype) := by
        rw [largeWeightTrace_apply, h_restrict]
    _ = trace O ((Fin d → Fin k) → O) (U.subtype ∘ₗ f) := trace_comp_comm' U.subtype f
    _ = (dualOperator τ η d (monomial α 1)).trace := by
        rw [subtype_comp_codRestrict, trace_toLin'_eq]

/-- Let `ψ♯` be the matrix on `U = (O ^ k)^{⊗ d}` whose entry at `(i, j)` is `η α` times the
coefficient in `ψ` of `α = ∏ l, X (j l, i l)` if `τ (i l) = τ (j l)` for all `l`, and `0` otherwise.
Let `U₊ ⊆ U` be generated under the Schur algebra by the basis tensors `j` with `∑ l, ρ (j l) > t`.
Let the residue field of `W` be finite with at least `d + k` elements; then `ψ♯` keeps `U₊`, and
`largeWeightTrace` sends `ψ` to its trace there. Let `O` be a valuation domain, and let the
substitutions by a matrix and by its transpose be adjoint for the diagonal form
`⟨x ^ α, x ^ α⟩ = η α` (`IsAdjointWeight`). Suppose that in all conjugates
`conjSubst ι a ψ = ψ(ι(a⁻¹) * X * ι(a))`, for `a ∈ GL_k(W)` with `a i j = 0` whenever `τ i ≠ τ j`,
the monomials `α` of row weight `∑ α (r, s) • ρ r > t` have their coefficients in the ideal `J`.
Then this trace lies in `J`. -/
lemma largeWeightTrace_mem {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) {d : ℕ} (hW : d + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ)
    (t : ℤ) (η : (Fin k × Fin k →₀ ℕ) → O) [IsDomain O] [ValuationRing O]
    (h_adj : IsAdjointWeight η) {J : Ideal O} {ψ : MvPolynomial (Fin k × Fin k) O}
    (hψ : ∀ a ∈ levi W τ, ∀ α : Fin k × Fin k →₀ ℕ,
      t < weight (fun v : Fin k × Fin k ↦ ρ v.1) α → (conjSubst ι a ψ).coeff α ∈ J) :
    largeWeightTrace τ ι hW ρ t η ψ ∈ J := by
  have : Free O (largeWeightSubmodule O τ ρ t d) := free_largeWeightSubmodule τ ρ t
  refine trace_mem_of_forall_mem_smul_top fun v ↦ (mem_smul_top_iff ..).2 ?_
  exact dualOperator_mulVec_mem_smul τ ι hW ρ t η h_adj hψ v.val v.prop

end Trace

/-- The matrix `dualOperator τ η d ψ` on `(O ^ k)^{⊗ d}` has at `(i, j)` the entry `η α` times the
coefficient in `ψ` of `α = ∏ l, X (j l, i l)` if `τ (i l) = τ (j l)` for all `l`, and `0` otherwise.
If `c = multinomial α * η α` for all monomials `α` of degree at most `D` and `ψ` has degree at most
`D`, then the traces of these matrices for `d ≤ D` add up to `evalAtOne c ψ`, which is `c` times the
value of `ψ` at the matrix `1`. -/
lemma sum_trace_dualOperator {k : ℕ} {O : Type} [CommRing O] (τ : Fin k → ℕ)
    {η : (Fin k × Fin k →₀ ℕ) → O} {c : O} {D : ℕ}
    (hc : ∀ α : Fin k × Fin k →₀ ℕ, degree α ≤ D → c = α.multinomial * η α)
    {ψ : MvPolynomial (Fin k × Fin k) O} (h_deg : ψ.totalDegree ≤ D) :
    ∑ d : Fin (D + 1), (dualOperator τ η d ψ).trace = evalAtOne c ψ := by
  have h_monomial (α : Fin k × Fin k →₀ ℕ) (hα : degree α ≤ D) : ∑ d : Fin (D + 1),
      (dualOperator τ η d (monomial α 1)).trace = evalAtOne c (monomial α 1) := by
    rw [Fin.sum_univ_eq_sum_range fun d ↦ (dualOperator τ η d (monomial α 1)).trace]
    simp [trace_dualOperator_monomial, hc α hα, hα]
  have h_expand : ψ = ∑ α ∈ ψ.support, ψ.coeff α • monomial α 1 := by simp [smul_monomial]
  rw [h_expand]
  simp only [map_sum, map_smul, trace_sum, trace_smul, sum_comm (s := univ), ← Finset.smul_sum]
  exact sum_congr rfl fun α hα ↦ by rw [h_monomial α ((le_totalDegree hα).trans h_deg)]

/-- Let `O` be a valuation domain of characteristic `0` in which the prime `p` is not a unit, let
`ι : W → O` be a ring map from a local ring whose residue field is finite with at least `D + k`
elements, and let `D < p ^ f`. The matrices `a ∈ GL_k(W)` with `a i j = 0` whenever `τ i ≠ τ j` act
on polynomials in the entries of a `k × k` matrix `X` by the conjugation `X ↦ ι(a⁻¹) * X * ι(a)`.
For all weights `ρ` of the indices and every threshold `t` there is a linear form `I` on these
polynomials that is invariant under conjugation, vanishes on the monomials `α` of row weight
`∑ α (i, j) • ρ i > t`, and agrees modulo an ideal `J` with `p ^ (k² f) ψ(1)` on every `ψ` of degree
at most `D` whose conjugates have the coefficients of such monomials in `J` (`IsAverage`). -/
theorem exists_isAverage {k : ℕ} {W O : Type} [CommRing W] [IsLocalRing W] [CommRing O]
    (τ : Fin k → ℕ) (ι : W →+* O) [IsDomain O] [CharZero O] [ValuationRing O] {p : ℕ}
    (hp_prime : p.Prime) (hp : ¬IsUnit (p : O)) (f : ℕ) {D : ℕ} (hD : D < p ^ f)
    (hW : D + k ≤ Nat.card (ResidueField W)) (ρ : Fin k → ℤ) (t : ℤ) :
    ∃ I : Dual O (MvPolynomial (Fin k × Fin k) O),
      IsAverage τ ι ρ t ((p : O) ^ (k ^ 2 * f)) D I := by
  -- `I` is the sum of the parts of degree `d ≤ D`, for the weights
  -- `η γ = p ^ (k² f) / multinomial γ`.
  obtain ⟨η, hη_mul, hη_adj : IsAdjointWeight η⟩ :=
    exists_isAdjointWeight (Fin k × Fin k) hp_prime hp f
  have h_const (α : Fin k × Fin k →₀ ℕ) (hα : degree α ≤ D) :
      (p : O) ^ (k ^ 2 * f) = α.multinomial * η α := by
    simpa [sq] using hη_mul α (hα.trans_lt hD)
  have h_card (d : Fin (D + 1)) : d + k ≤ Nat.card (ResidueField W) := by lia
  refine ⟨∑ d : Fin (D + 1), averagePart τ ι (h_card d) ρ t η, fun a ha ψ ↦ ?_, fun α hα ↦ ?_,
    fun J ψ h_deg hψ ↦ ?_⟩
  · simp [averagePart_conjSubst τ ι _ ρ t η hη_adj ⟨a, ha⟩]
  · simp [averagePart_monomial_eq_zero_of_lt τ ι _ ρ t η hα]
  · have h_diff : (∑ d : Fin (D + 1), averagePart τ ι (h_card d) ρ t η) ψ -
        evalAtOne ((p : O) ^ (k ^ 2 * f)) ψ =
          -∑ d : Fin (D + 1), largeWeightTrace τ ι (h_card d) ρ t η ψ := by
      simp [averagePart_apply, sum_trace_dualOperator τ h_const h_deg]
    rw [h_diff]
    exact neg_mem (sum_mem fun d _ ↦ largeWeightTrace_mem τ ι (h_card d) ρ t η hη_adj hψ)

end New.Average

end GrhPort1

-- New.UpperBound.ElementaryDivisors.TwistingData
section GrhPort2

/-!
# Frobenius cycles, the twisted action of GL_k(W), depth and defect

This file contains the definitions for the theorem on elementary divisors
(`New.FrobeniusCycle.elementary_divisors`). Let `W` be a local ring with finite residue field.
Variables are pairs `(b, s)` of an index `b : Fin k` and a letter `s : ZMod N`.

## Main definitions and results

* `New.FrobeniusCycle`: a prime number `p` with a square root `sqrtPrime` in `R`, a power `P` of
  `p`, and ring maps `embedding s : W → R`, each marked even or odd, and each the `P`-th power of
  the one before modulo `p`.
* `New.FrobeniusCycle.letterMatrix`, `New.FrobeniusCycle.polyAction`,
  `New.FrobeniusCycle.letterRep`: `g` acts on the letter `s` through the image under `embedding s`
  of `g` (even) or of its inverse transpose (odd), both on polynomials and on coefficient vectors of
  forms of degree `n` in each letter. `New.FrobeniusCycle.polyAction_polyOfCoeffs` says that the two
  actions agree.
* `New.FrobeniusCycle.depth`, `New.FrobeniusCycle.defectWeight`: the depth of a monomial, and the
  weight of a variable in the defect of a monomial at a letter.
* `New.FrobeniusCycle.translatesIn`, `New.FrobeniusCycle.defectConditions`: vectors whose
  translates have given coefficients in an ideal.
* `New.FrobeniusCycle.deepForms`: vectors all of whose translates have only monomials of large
  depth.

Notions from other files:
* `New.linSubst z`: for a matrix `z` over `R`, the `R`-algebra map of polynomial rings that sends
  `X b` to `∑ t, z t b • X t`.
* `New.Monomials σ n`: the exponent vectors of degree `n` on the variables `σ`.
* `New.exponentOf β`, `New.polyOfCoeffs F`: the exponent vector on the variables `(b, s)` that is
  `β s` in the letter `s`, and the polynomial `∑ β, F β • x ^ β`.
* `New.symPowMatrix n`, `New.kroneckerPi`: the `n`-th symmetric power of a matrix, and the Kronecker
  product of a family of matrices.
* `New.levi W τ`, `New.parahoric W τ`: for a labelling `τ : Fin k → ℕ` of the indices, the matrices
  in `GL_k(W)` whose entry `(i, j)` is zero whenever `τ i ≠ τ j`, and those whose entry `(i, j)`
  lies in the maximal ideal of `W` whenever `τ i < τ j`.

## Notation

Matrices act on vectors of coefficients, so they are the transposes of the matrices substituted in
the variables: for both parities, the translate of a polynomial `h` in the letter `s` by `g` is
`h ∘ g_sᵀ`, where `g_s = T.letterMatrix s g`.

## Relation to the literature

See `New.UpperBound.ElementaryDivisors.DefectCount` for related work.
-/

noncomputable section

namespace New

open Fintype Finset MvPolynomial Matrix IsLocalRing Ideal

/-- The exponents of the monomials that are homogeneous of degree `n` in each of the `N` letters,
with `k` variables in each letter. -/
abbrev Exponents (N k n : ℕ) : Type := ZMod N → Monomials (Fin k) n

/-- For natural `r`, the labelling of the indices `b : Fin k` that is `0` if `b < r` and `1`
otherwise. -/
def twoBlock (k r : ℕ) (b : Fin k) : ℕ := if (b : ℕ) < r then 0 else 1

/-- The number `c* = 3 k c`, for the rank `k` and a precision `c` of congruences modulo powers of
the square root of `p`. It is the unit in which later files state their thresholds for defects. -/
def defectThreshold (k c : ℕ) : ℕ := 3 * k * c

lemma three_mul_le_defectThreshold {k : ℕ} (hk : 0 < k) (c : ℕ) : 3 * c ≤ defectThreshold k c :=
  Nat.mul_le_mul_right c (Nat.le_mul_of_pos_right 3 hk)

/-- A Frobenius cycle: a prime `p` with `P = p ^ frobExp ≥ 5`, where the residue field of `W` has
`P ^ N` elements. It also gives ring maps `embedding s : W → R` for `s` in `ℤ/N`, alternately even
and odd, with `embedding (s + 1) ≡ embedding s ^ P` modulo `p`, and an element `sqrtPrime` of `R`
with `sqrtPrime ^ 2 = p`. -/
structure FrobeniusCycle (N : ℕ) (W R : Type) [CommRing W] [IsLocalRing W] [CommRing R] where
  /-- The prime `p`. -/
  p : ℕ
  /-- The exponent `frobExp`, with `P = p ^ frobExp`. -/
  frobExp : ℕ
  /-- The ring maps `ι_s : W → R`, one for each letter `s ∈ ℤ/N`. -/
  embedding : ZMod N → W →+* R
  /-- Whether the letter `s` is even (`true`) or odd (`false`). -/
  isEven : ZMod N → Bool
  /-- A square root of `p` in `R`. -/
  sqrtPrime : R
  /-- `p` is prime. -/
  prime : p.Prime
  /-- `P = p ^ frobExp` is at least `5`. -/
  five_le_P : 5 ≤ p ^ frobExp
  /-- `sqrtPrime ^ 2 = p` in `R`. -/
  sqrtPrime_sq : sqrtPrime ^ 2 = p
  /-- `embedding (s + 1) ≡ embedding s ^ P` modulo `p`. -/
  frobenius_congr (s : ZMod N) (x : W) : (p : R) ∣ embedding (s + 1) x - embedding s x ^ p ^ frobExp
  /-- Even and odd letters alternate. -/
  isEven_succ (s : ZMod N) : isEven (s + 1) = !isEven s
  /-- The residue field of `W` has `(p ^ frobExp) ^ N` elements. -/
  card_residueField : Nat.card (IsLocalRing.ResidueField W) = (p ^ frobExp) ^ N

namespace FrobeniusCycle

variable {k N : ℕ} {W R R' : Type} [CommRing W] [IsLocalRing W] [CommRing R] [CommRing R']
  (φ : R →+* R') [NeZero N] (T : FrobeniusCycle N W R) (n r : ℕ) (i : ZMod N) (a a' : Fin k)
  (g : GL (Fin k) W) (s : ZMod N) (x : Fin k × ZMod N)

/-! ### The twisted action -/

/-- The prime power `P = p ^ frobExp` of the Frobenius cycle. -/
abbrev P : ℕ := T.p ^ T.frobExp

/-- The number `q = P ^ N` of elements of the residue field of `W`. -/
abbrev q : ℕ := T.P ^ N

/-- For a Frobenius cycle over `R` and a ring map `φ : R →+* R'`, the Frobenius cycle over `R'`
obtained by composing each ring map `embedding s` with `φ` and applying `φ` to `sqrtPrime`. -/
def map : FrobeniusCycle N W R' :=
  { T with
    embedding := φ.comp ∘ T.embedding
    sqrtPrime := φ T.sqrtPrime
    sqrtPrime_sq := by simp [← map_pow, sqrtPrime_sq]
    frobenius_congr s x := by simpa using map_dvd φ (T.frobenius_congr s x) }

/-- The homomorphism sending g in GL_k(W) to the matrix g_s over R: ι_s(g) if the letter s is
even, ι_s of the inverse transpose if s is odd. -/
@[simps -isSimp]
def letterMatrix : GL (Fin k) W →* Matrix (Fin k) (Fin k) R where
  toFun g := (if T.isEven s then ↑g else g⁻¹.1ᵀ).map (T.embedding s)
  map_one' := by simp
  map_mul' g h := by cases T.isEven s <;> simp [Matrix.map_mul]

/-- The action of GL_k(W) on polynomials in the variables x_{bs}: g sends x_{bs} to ∑_c
(g_s)_{cb} x_{cs}, with g_s = `New.FrobeniusCycle.letterMatrix` s g. -/
def polyAction :
    GL (Fin k) W →* MvPolynomial (Fin k × ZMod N) R →ₐ[R] MvPolynomial (Fin k × ZMod N) R where
  toFun g := linSubst (blockDiagonal fun s : ZMod N ↦ T.letterMatrix s g)
  map_one' := by simp [← Pi.one_def, AlgHom.ext_iff]
  map_mul' := by simp [AlgHom.ext_iff, linSubst_mul]

/-- The matrix ρ(g) of g in GL_k(W) on forms of degree n in each letter: the Kronecker product
over s of the n-th symmetric powers of `New.FrobeniusCycle.letterMatrix` s g. -/
@[simps -isSimp]
def letterRep : GL (Fin k) W →* Matrix (Exponents N k n) (Exponents N k n) R :=
  ({ toFun g := kroneckerPi fun s : ZMod N ↦ symPowMatrix n (T.letterMatrix s g)
     map_one' := by simp
     map_mul' := by simp [kroneckerPi_mul] } : GL (Fin k) W →* _)

/-! ### Depth, defect and the coefficient condition -/

/-- The indicator of the deep variables `x = (b, s)`, with `b` counted from `0`: it is `1` if `s`
is even and `r ≤ b`, or `s` is odd and `b < r`, and `0` otherwise. -/
def deepIndicator : ℕ := if T.isEven x.2 ↔ r ≤ (x.1 : ℕ) then 1 else 0

/-- The depth of a family β of exponent vectors of degree n, one for each letter: the total degree
of the monomial x^β in the variables that are deep for r (`New.FrobeniusCycle.deepIndicator`). -/
def depth (k n r : ℕ) (β : Exponents N k n) : ℕ := (exponentOf β).weight (T.deepIndicator r)

/-- For indices a,a' and letter s, the variable index (a',s) if s is even and (a,s) if s is odd. -/
@[simps]
def rootVar : Fin k × ZMod N := (if T.isEven s then a' else a, s)

/-- The weight of the variable `x = (b, s)` in the defect of a monomial at the letter `i` along the
root `(a, a')`; the defect is the sum of these weights over the monomial. Write
`u_s = T.rootVar a a' s` and `ū_s = T.rootVar a' a s`. The weight is `P ^ ((s - i) mod N) / (q - 1)`
times `[x = u_s] - [x = ū_s]`, plus `1` if `x = u_i`. For the recursive description of the defect
see `New.FrobeniusCycle.defectWeight_dotProduct_permStep`. -/
def defectWeight : ℝ :=
  ((if x = T.rootVar a a' x.2 then (T.P : ℝ) ^ (1 + (x.2 - 1 - i).val) else 0) -
    if x = T.rootVar a' a x.2 then (T.P : ℝ) ^ (x.2 - i).val else 0) / (T.q - 1)

/-- The submodule of the coefficient vectors `F : Exponents N k n → R` with `(ρ(g) F) β ∈ I` for
all `g` in the Levi subgroup `levi W τ` and all `β` in the set `B` of exponents, where
`ρ = T.letterRep n`. Here `τ` labels the indices `Fin k` by natural numbers, and `levi W τ`
consists of the matrices in `GL_k(W)` whose entry `(i, j)` is zero whenever `τ i ≠ τ j`. -/
def translatesIn (τ : Fin k → ℕ) (I : Ideal R) (B : Set (Exponents N k n)) :
    Submodule R (Exponents N k n → R) :=
  { carrier := {F : Exponents N k n → R | ∀ g ∈ levi W τ, ∀ β ∈ B, (T.letterRep n g *ᵥ F) β ∈ I}
    add_mem' hF hG g hg β hβ := by simpa [mulVec_add] using add_mem (hF g hg β hβ) (hG g hg β hβ)
    zero_mem' := by simp
    smul_mem' c F hF g hg β hβ := by
      simpa [mulVec_smul] using I.mul_mem_left c (hF g hg β hβ) }

/-- The coefficient vectors F such that (ρ(g)F)_β lies in I, with ρ = `New.FrobeniusCycle.letterRep`
n. This must hold whenever g is block diagonal with blocks of sizes a' and k − a' and β has defect
along the root (a, a') (`New.FrobeniusCycle.defectWeight`) above h at some letter. -/
abbrev defectConditions (I : Ideal R) (h : ℝ) : Submodule R (Exponents N k n → R) :=
  T.translatesIn n (twoBlock k a') I
    {β : Exponents N k n | ∃ i : ZMod N, h < (exponentOf β).weight (T.defectWeight i a a')}

/-- The coefficient vectors F of forms of degree n in each letter such that, for every g in GL_k(W),
all monomials of ρ(g)F have depth (`New.FrobeniusCycle.depth`, for r) at least d. -/
abbrev deepForms (k n r d : ℕ) : Submodule R (Exponents N k n → R) :=
  T.translatesIn n 0 ⊥ {β : Exponents N k n | T.depth k n r β < d}

/-! ### First properties -/

omit [NeZero N] in
lemma one_lt_P : (1 : ℝ) < T.P := mod_cast Nat.one_lt_ofNat.trans_le T.five_le_P

lemma one_lt_q : (1 : ℝ) < T.q := by simpa using one_lt_pow₀ T.one_lt_P (NeZero.ne N)

omit [NeZero N] in
/-- For a Frobenius cycle `T` and natural `n`, the ring map of the letter `s + n` is the `P ^ n`-th
power of that of the letter `s` modulo `p`. -/
lemma frobenius_pow_congr (x : W) : (T.p : R) ∣ T.embedding (s + n) x - T.embedding s x ^ T.P ^
  n := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- Raise the induction hypothesis to the power `P`, then take one step by `T.frobenius_congr`.
    have h_pow : (T.p : R) ∣ T.embedding (s + n) x ^ T.P - (T.embedding s x ^ T.P ^ n) ^ T.P :=
      ih.trans (sub_dvd_pow_sub_pow ..)
    simpa [← add_assoc, pow_succ, pow_mul] using (T.frobenius_congr (s + n) x).add h_pow

variable {n r i a a' g x}

omit [NeZero N] in
lemma sqrtPrime_ne_zero [CharZero R] : T.sqrtPrime ≠ 0 := by
  intro hw
  have hp : (T.p : R) = 0 := by simp [← T.sqrtPrime_sq, hw]
  exact T.prime.ne_zero (Nat.cast_eq_zero.1 hp)

omit [NeZero N] in
lemma finite_residueField (T : FrobeniusCycle N W R) : Finite (IsLocalRing.ResidueField W) :=
  Nat.finite_of_card_ne_zero (by simp [T.card_residueField, T.prime.ne_zero])

/-- The ring map `T.embedding s : W → R` of the letter `s` sends the maximal ideal of `W` into
`(p)`. -/
lemma p_dvd_embedding_of_mem_maximalIdeal {y : W} (hy_mem : y ∈ maximalIdeal W) :
    (T.p : R) ∣ T.embedding s y := by
  -- As `ι s y ≡ (ι s y) ^ q` modulo `p`, the prime `p` divides `ι s y * ι s (1 - y ^ (q - 1))`,
  -- whose last factor is a unit.
  have hq : 1 < T.q := mod_cast T.one_lt_q
  have h_unit : IsUnit (1 - y ^ (T.q - 1)) :=
    isUnit_one_sub_self_of_mem_nonunits _ (pow_mem_of_mem _ hy_mem _ (Nat.sub_pos_of_lt hq))
  have h_factor : T.embedding s y * T.embedding s (1 - y ^ (T.q - 1)) = T.embedding s y -
    T.embedding s y ^ T.q := by
    simp [mul_sub, mul_pow_sub_one, T.prime.ne_zero]
  rw [← (h_unit.map (T.embedding s)).dvd_mul_right, h_factor]
  simpa [ZMod.natCast_self] using T.frobenius_pow_congr N s y

/-- Let `g` lie in the parahoric subgroup of `τ`. Each letter `s` in `ℤ/N` is marked even or odd by
`T.isEven s`, neighbouring letters differently, and on an even letter the matrix
`T.letterMatrix s g` is the entrywise image of `g` under the ring map `T.embedding s : W → R`. If
`s` is even and `τ i < τ j`, then `p` divides the entry `(i, j)` of this matrix. -/
lemma p_dvd_letterMatrix_of_mem_parahoric_of_isEven {τ : Fin k → ℕ} {g : GL (Fin k) W}
    (hg : g ∈ parahoric W τ) (hs : T.isEven s = true) {i j : Fin k} (hij : τ i < τ j) :
    (T.p : R) ∣ T.letterMatrix s g i j := by
  have h_entry : T.letterMatrix s g i j = T.embedding s (g i j) := by simp [letterMatrix_apply, hs]
  rw [h_entry]
  exact T.p_dvd_embedding_of_mem_maximalIdeal s ((residue_eq_zero_iff _).1 (hg hij))

/-- Let `g` lie in the parahoric subgroup of `τ`. Each letter `s` in `ℤ/N` is marked even or odd by
`T.isEven s`, neighbouring letters differently, and on an odd letter the matrix `T.letterMatrix s g`
is the entrywise image of the transpose of `g⁻¹` under the ring map `T.embedding s : W → R`. If `s`
is odd and `τ j < τ i`, then `p` divides the entry `(i, j)` of this matrix. -/
lemma p_dvd_letterMatrix_of_mem_parahoric_of_not_isEven {τ : Fin k → ℕ} {g : GL (Fin k) W}
    (hg : g ∈ parahoric W τ) (hs : T.isEven s = false) {i j : Fin k} (hji : τ j < τ i) :
    (T.p : R) ∣ T.letterMatrix s g i j := by
  -- The entry comes from the entry `(j, i)` of `g⁻¹`, which is parahoric too.
  have h_entry : T.letterMatrix s g i j = T.embedding s (g⁻¹ j i) := by
    simp [letterMatrix_apply, hs]
  rw [h_entry]
  exact T.p_dvd_embedding_of_mem_maximalIdeal s ((residue_eq_zero_iff _).1 (inv_mem hg hji))

/-- Let `g` lie in the parahoric subgroup of `τ`. Suppose that `τ i < τ j` if `s` is even, and
`τ j < τ i` if it is odd. Then `p` divides the entry `(i, j)` of `T.letterMatrix s g`. -/
lemma p_dvd_letterMatrix_of_mem_parahoric {τ : Fin k → ℕ} {g : GL (Fin k) W}
    (hg : g ∈ parahoric W τ) (i j : Fin k) (h_even : T.isEven s = true → τ i < τ j)
    (h_odd : T.isEven s = false → τ j < τ i) : (T.p : R) ∣ T.letterMatrix s g i j := by
  cases hs : T.isEven s with
  | true => exact T.p_dvd_letterMatrix_of_mem_parahoric_of_isEven s hg hs (h_even hs)
  | false => exact T.p_dvd_letterMatrix_of_mem_parahoric_of_not_isEven s hg hs (h_odd hs)

/-- Under `T.polyAction`, an element `g` of GL_k(W) sends the variable `X x`, where `x = (c, s)`, to
`∑ b, (g_s) b c • X (b, s)`, where `g_s = T.letterMatrix s g`. -/
lemma polyAction_X (T : FrobeniusCycle N W R) {g : GL (Fin k) W} {x : Fin k × ZMod N} :
    T.polyAction g (X x) = ∑ b : Fin k, C (T.letterMatrix x.2 g b x.1) * X (b, x.2) := by
  simp [polyAction, linSubst, blockDiagonal, smul_eq_C_mul, sum_prod_type_right]

/-- Fix a threshold `r`. The variable `(b, s)` is deep if `s` is even and `r ≤ b`, or `s` is odd and
`b < r`; the number `T.deepIndicator r (b, s)` is `1` on deep variables and `0` on the others.
An element `β` of `Exponents N k n` is a monomial of degree `n` in each letter, and
`T.depth k n r β` is its degree in the deep variables. The diagonal matrix with entries
`t ^ T.depth k n r β` is the Kronecker product over the letters `s` of the `n`-th symmetric powers
of the diagonal matrices that scale the deep variables of `s` by `t` and fix the others. -/
lemma diagonal_pow_depth (T : FrobeniusCycle N W R) {n r : ℕ} (t : R) :
    diagonal (fun β : Exponents N k n ↦ t ^ T.depth k n r β) =
      kroneckerPi fun s : ZMod N ↦
        symPowMatrix n (diagonal fun b : Fin k ↦ t ^ T.deepIndicator r (b, s)) := by
  -- In each letter a diagonal substitution scales a monomial by the product of the factors of its
  -- variables, and the exponents of `t` add up to the depth.
  set δ : Fin k × ZMod N → ℕ := T.deepIndicator r with hδ
  have h_scale (s : ZMod N) (α : Fin k →₀ ℕ) :
      linSubst (diagonal fun b : Fin k ↦ t ^ δ (b, s)) (monomial α 1) =
        monomial α (t ^ ∑ b : Fin k, α b * δ (b, s)) := by
    simp [monomial_eq, linSubst, diagonal_apply, smul_eq_C_mul, Finsupp.prod_fintype, mul_pow,
      prod_mul_distrib, ← prod_pow_eq_pow_sum, pow_mul']
  have h_letter (s : ZMod N) : symPowMatrix n (diagonal fun b : Fin k ↦ t ^ δ (b, s)) =
      diagonal fun α : Monomials (Fin k) n ↦ t ^ ∑ b : Fin k, α.val b * δ (b, s) := by
    ext α β
    by_cases h_eq : α = β
    · simp [symPowMatrix, h_scale, h_eq]
    · simp [symPowMatrix, h_scale, coeff_monomial, h_eq, Ne.symm h_eq]
  have h_depth (β : Exponents N k n) :
      T.depth k n r β = ∑ s : ZMod N, ∑ b : Fin k, (β s).val b * δ (b, s) := by
    simp [depth, exponentOf, Finsupp.weight_eq_sum, sum_prod_type_right, hδ]
  ext α β
  simp [h_letter, h_depth, kroneckerPi, diagonal_apply, Fintype.prod_ite_zero, funext_iff,
    prod_pow_eq_pow_sum]

/-- For a Frobenius cycle `T`, an element `g` of `GL_k(W)` acts on polynomials in the variables
`x_{(b, s)}` by `T.polyAction g`: in each letter `s` it substitutes linearly by the matrix
`T.letterMatrix s g`, which is the image in `R` of `g` (even `s`) or of its inverse transpose
(odd `s`). A coefficient vector `F` stands for the form `∑ β, F β • x ^ β` of degree `n` in each
letter. The matrix `T.letterRep n g`, the Kronecker product over the letters of the `n`-th symmetric
powers of these matrices, represents the action on such forms. -/
lemma polyAction_polyOfCoeffs (T : FrobeniusCycle N W R) {n : ℕ} {g : GL (Fin k) W}
    (F : Exponents N k n → R) :
    T.polyAction g (polyOfCoeffs F) = polyOfCoeffs (T.letterRep n g *ᵥ F) := by
  -- `mono s` renames to the variables of the letter `s`. The image of the monomial `α s` is a form
  -- of degree `n`, which we expand in monomials; then we multiply over the letters.
  let mono (s : ZMod N) (f : MvPolynomial (Fin k) R) : MvPolynomial (Fin k × ZMod N) R :=
    rename (fun b : Fin k ↦ (b, s)) f
  have expand (α : Exponents N k n) (s : ZMod N) :
      linSubst (T.letterMatrix s g) (monomial (α s) 1) =
        ∑ β : Monomials (Fin k) n, symPowMatrix n (T.letterMatrix s g) β (α s) • monomial β 1 :=
    (sum_monomials_eq_of_isHomogeneous ((α s).isHomogeneous_linSubst (T.letterMatrix s g))).symm
  calc T.polyAction g (polyOfCoeffs F)
      = ∑ α, F α • ∏ s, mono s (linSubst (T.letterMatrix s g) (monomial (α s) 1)) := by
        simp [mono, monomial_eq, polyAction, linSubst, blockDiagonal, smul_eq_C_mul,
          sum_prod_type_right, polyOfCoeffs, exponentOf, prod_prod_type_right]
    _ = ∑ α, F α • ∑ β, T.letterRep n g β α • ∏ s, mono s (monomial (β s) 1) := by
        simp [expand, mono, prod_univ_sum, prod_smul, letterRep, kroneckerPi, -univ_eq_attach]
    _ = polyOfCoeffs (T.letterRep n g *ᵥ F) := by
        simp [mono, monomial_eq, polyOfCoeffs, exponentOf, prod_prod_type_right, mulVec_eq_sum,
          smul_eq_C_mul, Finset.mul_sum]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- The matrix of `g` on forms for the Frobenius cycle `T.map φ`, obtained from `T` along the ring
map `φ : R →+* R'`, is the entrywise image under `φ` of the matrix of `g` for `T`. -/
lemma letterRep_map : (T.map φ).letterRep n g = (T.letterRep n g).map φ := by
  have h_letterMatrix_map (s : ZMod N) :
      (T.map φ).letterMatrix s g = (T.letterMatrix s g).map φ := rfl
  ext β α
  simp [h_letterMatrix_map, letterRep, kroneckerPi, symPowMatrix, linSubst, smul_eq_C_mul,
    map_bind₁, ← coeff_map]

@[simp]
lemma one_add_val_sub_one_sub : 1 + (s - 1 - i).val = if s = i then N else (s - i).val := by
  zify
  simp [sub_right_comm, ZMod.cast_sub_one, sub_eq_zero]

/-! ### Bounds on the defect weights -/

/-- For a Frobenius cycle `T`, let `P = T.P` be its prime power, which is at least `5`, and let
`q = T.q = P ^ N`. For every letter `s` one has `5 P ^ s ≤ q`, where `s` is read in
`{0, …, N - 1}`. -/
lemma five_mul_P_pow_le_q : 5 * T.P ^ s.val ≤ T.q :=
  calc 5 * T.P ^ s.val ≤ T.P ^ (s.val + 1) := by grw [pow_succ', T.five_le_P]
    _ ≤ T.P ^ N := Nat.pow_le_pow_right (pow_pos T.prime.pos T.frobExp) s.val_lt

lemma five_le_q : (5 : ℝ) ≤ T.q := mod_cast T.five_le_P.trans (Nat.le_self_pow (NeZero.ne N) T.P)

/-- Let `a ≠ a'`. In the letter `s` let `u = T.rootVar a a' s` be the variable `(a', s)` if `s` is
even and `(a, s)` if `s` is odd, and let `ū = T.rootVar a' a s` be the other of these two variables.
The defect of a monomial at the letter `i` along the root `(a, a')` is its weighted degree for the
real weights `T.defectWeight i a a'`. These are `P ^ (1 + (s - 1 - i).val) / (q - 1)` at `u`,
`-P ^ (s - i).val / (q - 1)` at `ū` and `0` at the other variables. The weight of `u` minus the
weight of `ū` lies in `[0, 3 / 2]`. -/
lemma defectWeight_sub_mem_Icc (T : FrobeniusCycle N W R) {i : ZMod N} {a a' : Fin k} (s : ZMod N)
    (ha : a ≠ a') :
    T.defectWeight i a a' (T.rootVar a a' s) - T.defectWeight i a a' (T.rootVar a' a s) ∈
      Set.Icc 0 (3 / 2) := by
  have q_sub_one_pos : (0 : ℝ) < T.q - 1 := sub_pos.2 T.one_lt_q
  have h_ne : T.rootVar a a' s ≠ T.rootVar a' a s := by grind [rootVar]
  have h_diff :
      T.defectWeight i a a' (T.rootVar a a' s) - T.defectWeight i a a' (T.rootVar a' a s) =
        (T.P ^ (1 + (s - 1 - i).val) + T.P ^ (s - i).val) / (T.q - 1) := by
    simp only [defectWeight, rootVar_snd, ite_true, ite_eq_right h_ne, ite_eq_right h_ne.symm]
    ring
  have h_first : (T.P : ℝ) ^ (1 + (s - 1 - i).val) ≤ T.q :=
    mod_cast Nat.pow_le_pow_right (pow_pos T.prime.pos _) (by linarith [(s - 1 - i).val_lt])
  have h_second : (5 * T.P ^ (s - i).val : ℝ) ≤ T.q := mod_cast T.five_mul_P_pow_le_q (s - i)
  rw [h_diff]
  exact ⟨by positivity, (div_le_iff₀ q_sub_one_pos).2 (by linarith [T.five_le_q])⟩

/-- Let `P = T.P` be the prime power of the Frobenius cycle, which is at least `5`, and let
`q = T.q = P ^ N`. As `s` runs over the letters, the exponent `1 + (s - 1 - i).val` runs over
`1, …, N`, and the sum `P + P ^ 2 + ⋯ + P ^ N` is at most `2 (q - 1)`. -/
lemma sum_P_pow_le (T : FrobeniusCycle N W R) (i : ZMod N) :
    ∑ s : ZMod N, (T.P : ℝ) ^ (1 + (s - 1 - i).val) ≤ 2 * (T.q - 1) := by
  -- With `S = 1 + P + ⋯ + P ^ (N - 1)` the sum is both `P S` and `S + (q - 1)`.
  set S : ℝ := ∑ s : ZMod N, (T.P : ℝ) ^ (s - i).val with hS
  have h_mul : ∑ s : ZMod N, (T.P : ℝ) ^ (1 + (s - 1 - i).val) = T.P * S := by
    simp only [pow_add, pow_one, ← mul_sum]
    exact congrArg _ ((Equiv.subRight 1).sum_comp fun s : ZMod N ↦ (T.P : ℝ) ^ (s - i).val)
  have h_term (s : ZMod N) : (T.P : ℝ) ^ (1 + (s - 1 - i).val) =
      T.P ^ (s - i).val + if s = i then (T.q - 1 : ℝ) else 0 := by
    rw [one_add_val_sub_one_sub]
    split_ifs with hs <;> simp [hs]
  have h_add : ∑ s : ZMod N, (T.P : ℝ) ^ (1 + (s - 1 - i).val) = S + (T.q - 1) := by
    simp only [h_term, sum_add_distrib, Fintype.sum_ite_eq', hS]
  have hP : 5 * S ≤ T.P * S := mul_le_mul_of_nonneg_right (mod_cast T.five_le_P) (by positivity)
  linarith [T.one_lt_q]

/-- The defect of an exponent vector `α` at the letter `i` along the root `(a, a')` is the sum of
`α x * T.defectWeight i a a' x` over the variables `x = (b, s)`. If `α` has degree at most `d` in
each letter, then its defect has absolute value at most `2 d`. -/
lemma abs_weight_defectWeight_le (T : FrobeniusCycle N W R) {i : ZMod N} {a a' : Fin k}
    {α : Fin k × ZMod N →₀ ℕ} {d : ℝ} (hα : ∀ s : ZMod N, ∑ b : Fin k, (α (b, s) : ℝ) ≤ d) :
    |α.weight (T.defectWeight i a a')| ≤ 2 * d := by
  have q_sub_one_pos : (0 : ℝ) < T.q - 1 := sub_pos.2 T.one_lt_q
  have hd : 0 ≤ d := le_trans (by positivity) (hα i)
  let bound (s : ZMod N) : ℝ := T.P ^ (1 + (s - 1 - i).val) / (T.q - 1)
  have h_var (x : Fin k × ZMod N) : |T.defectWeight i a a' x| ≤ bound x.2 := by
    have h_exp : (x.2 - i).val ≤ 1 + (x.2 - 1 - i).val := by
      rw [one_add_val_sub_one_sub]
      split_ifs
      exacts [(ZMod.val_lt (x.2 - i)).le, le_rfl]
    have h_pow_nonneg : 0 ≤ (T.P : ℝ) ^ (x.2 - i).val := by positivity
    have h_pow_le : (T.P : ℝ) ^ (x.2 - i).val ≤ (T.P : ℝ) ^ (1 + (x.2 - 1 - i).val) :=
      pow_le_pow_right₀ T.one_lt_P.le h_exp
    -- The numerator is a difference of two numbers in `[0, P ^ (1 + (s - 1 - i))]`.
    rw [defectWeight, abs_div, abs_of_pos q_sub_one_pos]
    refine div_le_div_of_nonneg_right (abs_sub_le_iff.2 ⟨?_, ?_⟩) q_sub_one_pos.le
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  calc |α.weight (T.defectWeight i a a')|
      ≤ ∑ x : Fin k × ZMod N, α x * |T.defectWeight i a a' x| := by
        simpa [Finsupp.weight_eq_sum, abs_mul] using
          abs_sum_le_sum_abs (fun x ↦ α x * T.defectWeight i a a' x) univ
    _ ≤ ∑ x : Fin k × ZMod N, α x * bound x.2 := by grw [h_var]
    _ = ∑ s : ZMod N, (∑ b : Fin k, (α (b, s) : ℝ)) * bound s := by
        simp only [sum_prod_type_right, sum_mul]
    _ ≤ ∑ s : ZMod N, d * bound s := by grw [hα]
    _ = (∑ s : ZMod N, (T.P : ℝ) ^ (1 + (s - 1 - i).val)) / (T.q - 1) * d := by
        rw [← mul_sum, Finset.sum_div, mul_comm]
    _ ≤ 2 * d := mul_le_mul_of_nonneg_right ((div_le_iff₀ q_sub_one_pos).2 (T.sum_P_pow_le i)) hd

end FrobeniusCycle

end New

end

end GrhPort2

-- New.UpperBound.ElementaryDivisors.RootLemma
section GrhPort3

/-!
# Gauss filtrations, Stepanov's count and the root lemma

The group GL_k(W) acts on polynomials over R in variables x_{b,s} (b < k, s ∈ ℤ/N) through a
`New.FrobeniusCycle`: a power P of a prime p, ring maps ι_s : W → R with ι_{s+1} ≡ ι_s^P mod p,
and w in R with w² = p. The indices s ∈ ℤ/N are called letters and are alternately even and odd.
This file shows which monomials can carry the least w-adic order plus weight among all translates
of a polynomial.

* `New.stepanov_count`: Stepanov's count of zeros at the residue classes of a local ring.
* `New.IsRealFiltration`, `New.adicFiltration`, `New.gaussFiltration`: multiplicative filtrations
  indexed by ℝ, the w-adic one, and the Gauss filtration on polynomials with weighted variables.
* `New.FrobeniusCycle.RootAt`: a root and a letter, with the variables X_s, Y_s, the substitution
  that defines the auxiliary polynomial, and its expansions at the rational points.
* `New.FrobeniusCycle.defect_nonpos_of_extreme_term`: for weights that rise by an amount in [1/2, 1]
  from X_s to Y_s, a term of least order plus weight among all translates by SL₂(W) has defect at
  most 0 (see `New.FrobeniusCycle.defectWeight`).

The proof compares the degree of an auxiliary binary form with its zeros at the q + 1 rational
points of the projective line, in the affine coordinate t. For an extreme term it writes the defect
in the two variables X_s, Y_s of each letter, substitutes polynomials in t for them, and expands one
coefficient at infinity (which gives its degree) and at the q finite points.

Notions from other files:
* `New.FrobeniusCycle.polyAction`: the action of GL_k(W) on polynomials in the variables x_{b,s}; g
  sends x_{b,s} to ∑_c (g_s)_{cb} x_{c,s}, where g_s is ι_s(g) for even letters s and ι_s of the
  inverse transpose of g for odd s.
* `New.levi`: the Levi subgroup of a labelling τ of the indices, the matrices in GL_k(W) whose (i,j)
  entry vanishes whenever τ(i) ≠ τ(j).
* `New.FrobeniusCycle.rootVar`: for indices a, a' and a letter s, the variable (a',s) if s is even
  and (a,s) if s is odd.
* `New.FrobeniusCycle.defectWeight`: at a letter i along a root (a, a'), the weight of x_{b,s} is a
  signed multiple of P^((s - i) mod N) / (q - 1) at the variables X_s, Y_s and 0 elsewhere, plus 1
  at Y_i; the sum of these weights over a monomial is its defect.

## Notation

After the substitution the variable Y_s, s ≠ i, is kept by `mainSubst` as the variable
`X (D.varY s)` of the letter s. The functions `RootAt.sign` and `RootAt.moveSign` carry the signs.

## Relation to the literature

The group SL₂(W), placed in two rows and columns of GL_k(W), acts on polynomials in a circle of
variable sets, alternately by Frobenius twists and by inverse transposes, and a term that is least
for valuation plus a suitable weight among all translates has exponents obeying linear inequalities.
Other files use them to bound the elementary divisors of the Hecke operator. Twisted Dickson forms
on Frobenius twists of symmetric powers, weight inequalities via the Lang map, and the count of
zeros against degree are known in the literature. Related work: Ghate–Jana, Modular representations
of GL2(F_q) using calculus, 2025; Imai–Koskivirta, Automorphic vector bundles on the stack of
G-zips, 2021; Bombieri, Counting points on curves over finite fields, Sém. Bourbaki 430, 1973.
-/

namespace New

open Polynomial IsLocalRing Function in
/-- Stepanov's count. Let `W` be a local ring with `q` residue classes and `ι : W → R` a ring map.
If a non-zero polynomial `Φ` over `R` is divisible by `(X - ι x) ^ E` for every `x` in `W` (that
is, `X ^ E` divides `Φ(X + ι x)`), then `E * q ≤ deg Φ`. -/
lemma stepanov_count {R W : Type} [CommRing R] [CommRing W] [IsLocalRing W] (ι : W →+* R)
    {Φ : R[X]} (E : ℕ) (hΦ : Φ ≠ 0) (h_zero : ∀ x : W, X ^ E ∣ taylor (ι x) Φ) :
    E * Nat.card (ResidueField W) ≤ Φ.natDegree := by
  -- Lift the residue classes to points `a x` of `R` with unit differences. The coprime polynomials
  -- `(X - a x) ^ E` all divide `Φ`, hence so does their product, monic of degree `E q`.
  cases fintypeOrInfinite (ResidueField W) with
  | inr _ => simp [Nat.card_eq_zero_of_infinite (α := ResidueField W)]
  | inl _ =>
  have : Nontrivial R := Nontrivial.of_polynomial_ne hΦ
  let a (x : ResidueField W) : R := ι (surjInv residue_surjective x)
  have h_unit (x y : ResidueField W) (hxy : x ≠ y) : IsUnit (a x - a y) := by
    rw [← map_sub]
    exact .map ι (by simpa [sub_eq_zero, ← residue_ne_zero_iff_isUnit, surjInv_eq] using hxy)
  have h_dvd : ∏ x : ResidueField W, (X - C (a x)) ^ E ∣ Φ := Fintype.prod_dvd_of_coprime
    (fun x y hxy ↦ (isCoprime_X_sub_C_of_isUnit_sub (h_unit x y hxy)).pow)
    fun x ↦ X_sub_C_pow_dvd_iff.2 (h_zero _)
  have h_monic : (∏ x : ResidueField W, (X - C (a x))).Monic := monic_prod_X_sub_C a _
  by_contra! h_lt
  exact (h_monic.pow E).not_dvd_of_natDegree_lt hΦ (by simpa [h_monic.natDegree_pow] using h_lt)
    (by rwa [← Finset.prod_pow])

/-! ### Filtrations and Gauss weights -/

/-- A decreasing multiplicative filtration of a commutative ring by additive subgroups F_t, t
real: 1 ∈ F_0, F_s·F_t ⊆ F_{s+t}, and F_t ⊆ F_s for s ≤ t. -/
class IsRealFiltration {R : Type} [CommRing R] (F : ℝ → AddSubgroup R) extends
    SetLike.GradedMonoid F where
  /-- The filtration is decreasing: `F t ≤ F s` for `s ≤ t`. -/
  antitone : Antitone F

open MvPolynomial Matrix Finsupp SetLike Nat Ideal.Quotient IsRealFiltration AddSubgroup

section Filtration

variable {σ : Type*} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

/-- For a ring element `w` and real `t`, the additive subgroup of elements divisible by `w` to the
power `max(⌈t⌉, 0)`. -/
@[simp] def adicFiltration (w : R) (t : ℝ) : AddSubgroup R where
  carrier := {x : R | w ^ ⌈t⌉₊ ∣ x}
  add_mem' := Dvd.dvd.add
  zero_mem' := by simp
  neg_mem' := by simp

lemma mem_adicFiltration_iff {w : R} {t : ℝ} {x : R} : x ∈ adicFiltration w t ↔ w ^ ⌈t⌉₊ ∣ x :=
  Iff.rfl

instance (w : R) : IsRealFiltration (adicFiltration w) where
  one_mem := by simp
  mul_mem s t x y hx hy :=
    calc w ^ ⌈s + t⌉₊ ∣ w ^ (⌈s⌉₊ + ⌈t⌉₊) := pow_dvd_pow w (ceil_add_le s t)
      _ ∣ x • y := by simpa [pow_add] using mul_dvd_mul hx hy
  antitone s t hst x hx := (pow_dvd_pow w (ceil_mono hst)).trans hx

/-- The Gauss filtration: for subgroups `F t` of `R` and weights `c` of the variables, the additive
group of polynomials whose coefficient at each `x ^ α` lies in `F (t - c · α)`. -/
def gaussFiltration (F : ℝ → AddSubgroup R) (c : σ → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ R) where
  carrier := {f : MvPolynomial σ R | ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α)}
  add_mem' hf hg α := by simpa using add_mem (hf α) (hg α)
  zero_mem' := by simp
  neg_mem' := by simp

variable {F : ℝ → AddSubgroup R} {c : σ → ℝ} {w : R} {t : ℝ}

lemma mem_gaussFiltration_iff {f : MvPolynomial σ R} :
    f ∈ gaussFiltration F c t ↔ ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α) := Iff.rfl

lemma mem_adicFiltration_of_nonpos {x : R} (h_nonpos : x ≠ 0 → t ≤ 0) :
    x ∈ adicFiltration w t := by
  by_cases hx : x = 0 <;> simp_all [ceil_eq_zero.2]

/-- The term `x * X ^ α` lies in the level `t` of the Gauss filtration if `x` lies in
`F (t - c · α)`. -/
lemma monomial_mem_gaussFiltration {α : σ →₀ ℕ} {x : R} (hx : x ∈ F (t - weight c α)) :
    monomial α x ∈ gaussFiltration F c t := by
  classical grind [mem_gaussFiltration_iff, coeff_monomial, zero_mem]

lemma C_mem_gaussFiltration {x : R} (hx : x ∈ F t) :
    (C x : MvPolynomial σ R) ∈ gaussFiltration F c t := monomial_mem_gaussFiltration (by simpa)

open scoped Classical in
instance {σ R : Type} [CommRing R] {F : ℝ → AddSubgroup R} {c : σ → ℝ} [IsRealFiltration F] :
    IsRealFiltration (gaussFiltration F c) where
  one_mem := monomial_mem_gaussFiltration (by simp [one_mem_graded])
  mul_mem s t f g hf hg α := by
    -- The coefficient at `α` is a sum of products of coefficients at `β`, `γ` with `β + γ = α`.
    rw [coeff_mul]
    refine sum_mem fun (β, γ) hβγ ↦ ?_
    obtain rfl : β + γ = α := by simpa using hβγ
    simpa [add_sub_add_comm] using mul_mem_graded (hf β) (hg γ)
  antitone s t hst f hf α := antitone (sub_le_sub_right hst _) (hf α)

/-- Substitution respects weights. Let `G` be a filtration of the `R`-algebra `A` such that the
algebra map sends `F t` into `G t`, and let `f` lie in the level `t` of the Gauss filtration for
`F` and the weights `c` of the variables. Let `χ`, `ψ` be substitutions with `χ X_i` in `G (c i)`
and `ψ X_i - χ X_i` in `G (c i + 1 / 20)`. Then `ψ f` lies in `G t` and `ψ f - χ f` in
`G (t + 1 / 20)`. -/
lemma algHom_sub_mem_of_mem_gaussFiltration (χ : MvPolynomial σ R →ₐ[R] A) (G : ℝ → AddSubgroup A)
    [IsRealFiltration G] {f : MvPolynomial σ R} (hf : f ∈ gaussFiltration F c t)
    (hχ : ∀ i : σ, χ (X i) ∈ G (c i)) (ψ : MvPolynomial σ R →ₐ[R] A)
    (hψ : ∀ i : σ, ψ (X i) - χ (X i) ∈ G (c i + 20⁻¹))
    (hF : ∀ {s : ℝ} {x : R}, x ∈ F s → algebraMap R A x ∈ G s) :
    ψ f ∈ G t ∧ ψ f - χ f ∈ G (t + 20⁻¹) := by
  classical
  -- Induction on `f`: degrees in the filtration add in products, so a gain of `20⁻¹` on one
  -- factor is a gain of `20⁻¹` on the product.
  induction f using induction_on'' generalizing t with
  | C x => simpa using hF (hf 0)
  | monomial_add α x f hα _ ih_f ih_monomial =>
    -- both summands lie in `gaussFiltration F c t`, since `α` is not in the support of `f`
    have h_monomial : monomial α x ∈ gaussFiltration F c t :=
      monomial_mem_gaussFiltration (by simpa [f.notMem_support_iff.1 hα] using hf α)
    have h_rest : f ∈ gaussFiltration F c t := (add_mem_cancel_left h_monomial).1 hf
    simpa [add_sub_add_comm, add_mem (ih_monomial h_monomial).1 (ih_f h_rest).1] using
      add_mem (ih_monomial h_monomial).2 (ih_f h_rest).2
  | mul_X p i ih =>
    have hp : p ∈ gaussFiltration F c (t - c i) := fun α ↦ by
      have h_level : t - c i - weight c α = t - weight c (α + .single i 1) := by
        simp [weight_single, sub_add_eq_sub_sub_swap]
      rw [h_level, ← coeff_mul_X α i p]
      exact hf _
    obtain ⟨hψp, h_diff⟩ : ψ p ∈ G (t - c i) ∧ ψ p - χ p ∈ G (t - c i + 20⁻¹) := ih hp
    have hψX : ψ (X i) ∈ G (c i) := by simpa using add_mem (hχ i) (antitone (by simp) (hψ i))
    refine ⟨by simpa using mul_mem_graded hψp hψX, ?_⟩
    rw [show ψ (p * X i) - χ (p * X i) =
      (ψ p - χ p) * χ (X i) + ψ p * (ψ (X i) - χ (X i)) by simp [sub_mul, mul_sub]]
    exact add_mem (by simpa [add_right_comm] using mul_mem_graded h_diff (hχ i))
      (by simpa [← add_assoc] using mul_mem_graded hψp (hψ i))

end Filtration

/-! ### One root and one letter -/

section Root

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [CommRing W] [IsLocalRing W]
  (T : FrobeniusCycle N W R) {a a' : Fin k}

/-- The group `SL₂(W)` placed in the rows and columns `a`, `a'` of `GL_k(W)`: the matrices of
determinant `1` that agree with the identity matrix at `(i, j)` unless both `i` and `j` are among
`a`, `a'`. It is trivial for `a = a'`. -/
def rootSL (W : Type) [CommRing W] (a a' : Fin k) : Subgroup (GL (Fin k) W) :=
  agreeWithOneOn (fun i j : Fin k ↦ (i ≠ a ∧ i ≠ a') ∨ (j ≠ a ∧ j ≠ a')) W
    (fun _ _ _ hij ↦ hij.imp .inl .inr) ⊓ GeneralLinearGroup.det.ker

omit [IsLocalRing W] in
lemma rootSL_le_levi {τ : Fin k → ℕ} (hτ : τ a = τ a') : rootSL W a a' ≤ levi W τ :=
  fun _ hg i j hij ↦ (hg.1 i j (by grind)).trans (one_apply_ne (ne_of_apply_ne τ hij))

/-- A root `(a, a')` of `GL_k` and a letter `i`, the data at which a defect is measured. -/
structure FrobeniusCycle.RootAt (T : FrobeniusCycle N W R) (k : ℕ) where
  /-- The letter `i`. -/
  letter : ZMod N
  /-- The index `a`. -/
  fst : Fin k
  /-- The index `a'`. -/
  snd : Fin k
  /-- The two indices differ. -/
  ne : fst ≠ snd

namespace FrobeniusCycle.RootAt

variable {T} (D : T.RootAt k) {s : ZMod N} {z : Fin k × ZMod N}

/-- The variable `X_s`: index `a` at even and `a'` at odd letters `s`. -/
def varX (s : ZMod N) : Fin k × ZMod N := T.rootVar D.snd D.fst s

/-- The variable `Y_s`: index `a'` at even and `a` at odd letters `s`. -/
def varY (s : ZMod N) : Fin k × ZMod N := T.rootVar D.fst D.snd s

/-- The variables whose index is neither `a` nor `a'`. -/
def IsFixed (z : Fin k × ZMod N) : Prop := z.1 ≠ D.fst ∧ z.1 ≠ D.snd

/-- The permutation of the variables that swaps `X_s` and `Y_s` in each letter. -/
def swapVar (z : Fin k × ZMod N) : Fin k × ZMod N := (Equiv.swap D.fst D.snd z.1, z.2)

/-- The map of variables that sends `Y_i` to `X_i` and fixes the others. -/
def merge (z : Fin k × ZMod N) : Fin k × ZMod N :=
  if z = D.varY D.letter then D.varX D.letter else z

/-- The sign at `Y_s`: `-1` if `s` has the parity of `i = D.letter` and `1` otherwise. It is `0` at
the other variables. The parity of a letter is its mark `T.isEven` in the twisting data, which
alternates from `s` to `s + 1`. -/
def sign (z : Fin k × ZMod N) : ℤ :=
  if z = D.varY z.2 then if T.isEven z.2 = T.isEven D.letter then -1 else 1 else 0

/-- The number `q = P ^ N` of residue classes of `W`, as a constant whose casts `simp` keeps. -/
def card (_ : T.RootAt k) : ℕ := T.q

/-- The power `P_s = P ^ (s - i)`, with `s - i` read in `[0, N)`. -/
def frobPower (s : ZMod N) : ℕ := T.P ^ (s - D.letter).val

/-- The weights `q P_s` at `X_s` and `0` at the other variables, where `q = D.card` and
`P_s = D.frobPower s`. Under the hypotheses of `HasBoundedIncrements.weight_zeroOrder_mul_card_le`,
the weight of the exponent `α` bounds the degree in `t` of the auxiliary polynomial: the coefficient
`D.mergedCoeff α` after the substitution `D.mainSubst - D.crossSubst`, modulo `w ^ (l + 1)`. -/
def poleOrder (z : Fin k × ZMod N) : ℕ := if z = D.varX z.2 then D.card * D.frobPower z.2 else 0

/-- The weights `q = D.card` at `Y_i`, `P_s = D.frobPower s` at `Y_s` for `s ≠ i`, and `0` at the
other variables, where `i = D.letter`. Under the hypotheses of
`HasBoundedIncrements.weight_zeroOrder_mul_card_le`, the weight of the exponent `α` bounds from
below the order of vanishing of the auxiliary polynomial (see `poleOrder`) at the points
`t = ι_i(r)`, `r ∈ W`. -/
def zeroOrder (z : Fin k × ZMod N) : ℕ :=
  if z = D.varY z.2 then if z.2 = D.letter then D.card else D.frobPower z.2 else 0

/-- The sign of `Y_s` at both `X_s` and `Y_s` for `s ≠ i`, and `0` at the other variables. -/
def crossSign (z : Fin k × ZMod N) : R :=
  if z.2 = D.letter then 0 else D.sign z + D.sign (D.swapVar z)

lemma cast_card_pos [NeZero N] : (0 : ℝ) < D.card := by simpa [card] using one_pos.trans T.one_lt_q

@[simp] lemma varX_snd : (D.varX s).2 = s := rfl

@[simp] lemma varY_snd : (D.varY s).2 = s := rfl

@[simp] lemma varX_ne_varY (s t : ZMod N) : D.varX s ≠ D.varY t := by
  grind [varX, varY, rootVar, D.ne]

@[simp] lemma varY_ne_varX (s t : ZMod N) : D.varY s ≠ D.varX t := (D.varX_ne_varY t s).symm

@[simp] lemma varY_inj {t : ZMod N} : D.varY s = D.varY t ↔ s = t :=
  ⟨congrArg Prod.snd, congrArg D.varY⟩

@[simp] lemma swapVar_snd : (D.swapVar z).2 = z.2 := rfl

@[simp] lemma swapVar_varX : D.swapVar (D.varX s) = D.varY s := by
  grind [swapVar, varX, varY, rootVar]

@[simp] lemma swapVar_varY : D.swapVar (D.varY s) = D.varX s := by
  grind [swapVar, varX, varY, rootVar]

/-- Every variable is `Y_i`, `X_i`, some `Y_s` or `X_s` with `s ≠ i`, or lies off the root. -/
lemma var_cases (z : Fin k × ZMod N) : z = D.varY D.letter ∨ z = D.varX D.letter ∨
    (∃ s : ZMod N, s ≠ D.letter ∧ (z = D.varY s ∨ z = D.varX s)) ∨ D.IsFixed z := by
  have h_letter : z = D.varY z.2 ∨ z = D.varX z.2 ∨ D.IsFixed z := by
    grind [varX, varY, rootVar, IsFixed]
  grind

@[simp] lemma sign_varX : D.sign (D.varX s) = 0 := by simp [sign]

@[simp] lemma sign_varY_letter : D.sign (D.varY D.letter) = -1 := by simp [sign]

lemma sign_varY_eq_one_or_neg_one (s : ZMod N) :
    D.sign (D.varY s) = 1 ∨ D.sign (D.varY s) = -1 := by
  grind [sign, varY_snd]

@[simp] lemma frobPower_letter : D.frobPower D.letter = 1 := by simp [frobPower]

@[simp] lemma merge_varX : D.merge (D.varX s) = D.varX s := by simp [merge]

@[simp] lemma merge_varY :
    D.merge (D.varY s) = if s = D.letter then D.varX D.letter else D.varY s := by simp [merge]

@[simp] lemma poleOrder_varX : D.poleOrder (D.varX s) = D.card * D.frobPower s := by
  simp [poleOrder]

@[simp] lemma poleOrder_varY : D.poleOrder (D.varY s) = 0 := by simp [poleOrder]

@[simp] lemma zeroOrder_varX : D.zeroOrder (D.varX s) = 0 := by simp [zeroOrder]

@[simp] lemma zeroOrder_varY :
    D.zeroOrder (D.varY s) = if s = D.letter then D.card else D.frobPower s := ite_eq_left rfl

@[simp] lemma crossSign_varX : D.crossSign (D.varX s) =
    if s = D.letter then 0 else (D.sign (D.varY s) : R) := by simp [crossSign]

@[simp] lemma crossSign_varY : D.crossSign (D.varY s) =
    if s = D.letter then 0 else (D.sign (D.varY s) : R) := by simp [crossSign]

namespace IsFixed

variable {D}

lemma ne_varX (hz : D.IsFixed z) (s : ZMod N) : z ≠ D.varX s := by grind [varX, rootVar, IsFixed]

lemma ne_varY (hz : D.IsFixed z) (s : ZMod N) : z ≠ D.varY s := by grind [varY, rootVar, IsFixed]

lemma swapVar_eq (hz : D.IsFixed z) : D.swapVar z = z := by grind [swapVar, IsFixed]

lemma merge_eq (hz : D.IsFixed z) : D.merge z = z := ite_eq_right (hz.ne_varY D.letter)

lemma sign_eq_zero (hz : D.IsFixed z) : D.sign z = 0 := ite_eq_right (hz.ne_varY z.2)

lemma poleOrder_eq_zero (hz : D.IsFixed z) : D.poleOrder z = 0 := ite_eq_right (hz.ne_varX z.2)

lemma zeroOrder_eq_zero (hz : D.IsFixed z) : D.zeroOrder z = 0 := ite_eq_right (hz.ne_varY z.2)

lemma crossSign_eq_zero (hz : D.IsFixed z) : D.crossSign z = 0 := by
  simp [crossSign, hz.swapVar_eq, hz.sign_eq_zero]

end IsFixed

end FrobeniusCycle.RootAt

end Root

namespace FrobeniusCycle.RootAt

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [CommRing W] [IsLocalRing W]

/-- Let `D` consist of two distinct indices `D.fst`, `D.snd` in `Fin k` and a letter. Let the
variable `z = (b, s)` lie off the root. Then the maps of variables `D.swapVar` and `D.merge` fix
`z`, and the signs `D.sign`, `D.crossSign` and the weights `D.poleOrder`, `D.zeroOrder` vanish at
`z`. -/
lemma IsFixed.swapVar_merge_eq_self_and_weights_eq_zero {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {z : Fin k × ZMod N} (hz : D.IsFixed z) :
    D.swapVar z = z ∧
    D.merge z = z ∧
    D.sign z = 0 ∧
    D.poleOrder z = 0 ∧
    D.zeroOrder z = 0 ∧
    D.crossSign z = 0 :=
  ⟨hz.swapVar_eq, hz.merge_eq, hz.sign_eq_zero, hz.poleOrder_eq_zero, hz.zeroOrder_eq_zero,
    hz.crossSign_eq_zero⟩

/-- The defect weight `T.defectWeight D.letter D.fst D.snd z` of a variable `z` equals
`(D.zeroOrder z - D.poleOrder z / q) / (q - 1)` with `q = D.card`. Summing, the defect of an
exponent is `(ν - ν') / (q - 1)`, where `ν` is its weight for `D.zeroOrder` and `q ν'` its weight
for `D.poleOrder`. -/
lemma defectWeight_eq [NeZero N] {T : FrobeniusCycle N W R} (D : T.RootAt k) (z : Fin k × ZMod N) :
    T.defectWeight D.letter D.fst D.snd z =
      (D.zeroOrder z - D.poleOrder z / D.card) / (D.card - 1) := by
  change ((if z = D.varY z.2 then (T.P : ℝ) ^ (1 + (z.2 - 1 - D.letter).val) else 0) -
    if z = D.varX z.2 then (T.P : ℝ) ^ (z.2 - D.letter).val else 0) / (D.card - 1) = _
  rw [one_add_val_sub_one_sub, zeroOrder, poleOrder]
  congr 1
  split_ifs <;> simp [card, frobPower, T.prime.ne_zero]

/-- The matrix `!![0, 1; -1, x]` in the rows and columns `a`, `a'`, with `x = -r` if `i` is even and
`x = r` otherwise, written as a transposition times a transvection times the diagonal matrix with
`-1` at `a`. It relates the point at infinity of the projective line to the finite point with the
affine coordinate `ι_i(r)`. -/
def swapTransvection {T : FrobeniusCycle N W R} (D : T.RootAt k) (r : W) : GL (Fin k) W :=
  .swap W D.fst D.snd * transvectionGL D.ne (if T.isEven D.letter then -r else r) *
    diagGL (Function.update 1 D.fst (-1))

/-- The sign `-1` at the variables with index `a`, and `1` at the other variables. -/
def moveSign {T : FrobeniusCycle N W R} (D : T.RootAt k) (z : Fin k × ZMod N) : ℤ :=
  if z.1 = D.fst then -1 else 1

/-- Let `T : FrobeniusCycle N W R` give each letter `s ∈ ℤ/N` a parity `T.isEven s`, and let
`D : T.RootAt k` consist of two distinct indices `a = D.fst`, `a' = D.snd` below `k` and a letter
`i = D.letter`. The matrix `D.swapTransvection r`, which is `!![0, 1; -1, x]` in the rows and
columns `a`, `a'` with `x = -r` for even `i` and `x = r` for odd `i`, lies in `SL₂(W)` placed there
(`rootSL`): its three factors, the transposition of `a` and `a'`, the transvection by `x` and the
diagonal matrix with `-1` at `a`, agree with the identity elsewhere and have determinants
`-1`, `1`, `-1`. -/
lemma swapTransvection_mem_rootSL {T : FrobeniusCycle N W R} (D : T.RootAt k) (r : W) :
    D.swapTransvection r ∈ rootSL W D.fst D.snd := by
  refine ⟨mul_mem (mul_mem (fun i j hij ↦ ?_) fun i j hij ↦ ?_) fun i j hij ↦ ?_, Units.ext ?_⟩
  · have h_swap : Equiv.swap D.fst D.snd i = j ↔ i = j := by grind
    simp [swap, Matrix.one_apply, h_swap]
  · have h_off : ¬(D.fst = i ∧ D.snd = j) := by grind
    simp [transvection, Matrix.one_apply, Matrix.single, h_off]
  · obtain rfl | h_ne := eq_or_ne i j
    · simp [show i ≠ D.fst by tauto]
    · simp [h_ne]
  · change (D.swapTransvection r).val.det = 1
    have h_diag : (diagGL (Function.update 1 D.fst (-1)) : GL (Fin k) W).val.det = -1 := by
      simp [← Units.coe_prod, Finset.prod_update_of_mem]
    rw [swapTransvection, Units.val_mul, det_mul, h_diag]
    simp [swap, det_permutation, Equiv.Perm.sign_swap D.ne, transvectionGL,
      det_transvection_of_ne _ _ D.ne]

/-- The action of the matrix `D.swapTransvection r` on the variable `z = (b, s)` with index
`b : Fin k` and letter `s : ZMod N`. Let `a = D.fst` and `a' = D.snd`. The variable
`X_s = D.varX s` is `(a, s)` for even and `(a', s)` for odd `s`, and `Y_s = D.varY s` is the other
of the two; `D.swapVar` swaps them and fixes all other variables. Up to the sign `D.moveSign z`,
which is `-1` if `b = a` and `1` otherwise, the matrix sends `X_s` to `Y_s`, sends `Y_s` to
`X_s + ε_s ι_s(r) Y_s` and fixes the other variables. Here `ι_s = T.embedding s : W → R`, and
`ε_s = D.sign Y_s` is `-1` if `s` has the parity of the letter `D.letter` and `1` otherwise;
`D.sign` is `0` at the variables other than the `Y_s`. -/
lemma polyAction_swapTransvection_X [NeZero N] {T : FrobeniusCycle N W R} (D : T.RootAt k) (r : W)
    (z : Fin k × ZMod N) :
    T.polyAction (D.swapTransvection r) (X z) =
      D.moveSign z • (X (D.swapVar z) + C (D.sign z * T.embedding z.2 r) * X (D.varY z.2)) := by
  set x : W := if T.isEven D.letter then -r else r with hx
  -- The diagonal factor is its own inverse transpose, so it gives the same sign at all letters.
  let d : GL (Fin k) W := diagGL (Function.update 1 D.fst (-1))
  have h_diag : T.polyAction d (X z) = D.moveSign z • X z := by
    rw [polyAction_X, letterMatrix_apply, ← map_inv, ← Function.update_inv, inv_one, inv_neg_one]
    simp [d, moveSign, diagonal_apply, Function.update_apply, apply_ite Units.val,
      apply_ite (T.embedding _), apply_ite C]
  -- Read the column of `z` in the matrix of the letter, for both parities of `z.2` and of
  -- `D.letter`.
  let M : Matrix (Fin k) (Fin k) W :=
    if T.isEven z.2 then transvection D.fst D.snd x else (transvection D.fst D.snd (-x))ᵀ
  have h_column : T.polyAction (.swap W D.fst D.snd * transvectionGL D.ne x) (X z) =
      ∑ b : Fin k, C (T.embedding z.2 (M b z.1)) * X (Equiv.swap D.fst D.snd b, z.2) := by
    simp [M, polyAction_X, letterMatrix_apply, transvectionGL, swap,
      GeneralLinearGroup.swap, Equiv.swap_apply_eq_iff]
  -- Off the diagonal, the column of `z` has only the entry `D.sign z * r`, in the row of `X_s`.
  have h_entry (b : Fin k) : M b z.1 =
      (if b = z.1 then 1 else 0) + if (b, z.2) = D.varX z.2 then D.sign z * r else 0 := by
    cases h_letter : T.isEven D.letter <;> cases h_z : T.isEven z.2 <;>
      simp [M, hx, h_letter, h_z, sign, varX, varY, rootVar, transvection, Matrix.one_apply,
        Matrix.single, Prod.ext_iff, ← ite_and, Function.swap, and_comm, eq_comm]
  rw [swapTransvection, map_mul, AlgHom.mul_apply, h_diag, map_zsmul, h_column, ← swapVar_varX,
    swapVar,
    swapVar]
  simp [h_entry, Prod.ext_iff, add_mul, apply_ite (T.embedding _), apply_ite C,
    Finset.sum_add_distrib]

/-- The weights `c` of the variables rise from `X_s` to `Y_s` by an amount in `[1 / 2, 1]`. -/
def HasBoundedIncrements {T : FrobeniusCycle N W R} (D : T.RootAt k) (c : Fin k × ZMod N → ℝ) :
    Prop :=
  ∀ s : ZMod N, c (D.varY s) - c (D.varX s) ∈ Set.Icc 2⁻¹ 1

/-- The slope `ρ = (c Y_i - c X_i) / q` of weights `c` of the variables, where `i = D.letter` and
`q = D.card`. The variable `t` of the auxiliary polynomial weighs `-ρ` in the expansion at infinity
and `ρ` in the expansion at a finite point, after the shift `t ↦ t + ι_i(r)`. -/
noncomputable def slope {T : FrobeniusCycle N W R} (D : T.RootAt k) (c : Fin k × ZMod N → ℝ) : ℝ :=
  (c (D.varY D.letter) - c (D.varX D.letter)) / D.card

lemma card_mul_slope [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k} {c : Fin k × ZMod N → ℝ} :
    D.card * D.slope c = c (D.varY D.letter) - c (D.varX D.letter) :=
  mul_div_cancel₀ _ D.cast_card_pos.ne'

lemma HasBoundedIncrements.slope_pos [NeZero N] {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) : 0 < D.slope c :=
  div_pos (by linarith [(hc D.letter).1]) D.cast_card_pos

/-- If the steps of `c` lie in `[1 / 2, 1]`, then `P_s` times the slope is at most `1 / 5`, because
`5 P_s ≤ q`. -/
lemma HasBoundedIncrements.frobPower_mul_slope_le [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) (s : ZMod N) :
    D.frobPower s * D.slope c ≤ 1 / 5 := by
  have h_power : (5 * D.frobPower s : ℝ) ≤ D.card := mod_cast T.five_mul_P_pow_le_q (s - D.letter)
  have h_step : D.card * D.slope c ≤ 1 := card_mul_slope.trans_le (hc D.letter).2
  nlinarith [hc.slope_pos]

/-- If the steps of `c` lie in `[1 / 2, 1]` and `s ≠ D.letter`, then `q P_s` times the slope is at
least `2`, because `P_s ≥ 5`. -/
lemma HasBoundedIncrements.two_le_card_mul_frobPower_mul_slope [NeZero N] {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {s : ZMod N} {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c)
    (hs : s ≠ D.letter) :
    2 ≤ D.card * D.frobPower s * D.slope c := by
  have h_power : (5 : ℝ) ≤ D.frobPower s :=
    mod_cast T.five_le_P.trans (le_self_pow (by simpa [sub_eq_zero]) _)
  have h_step : (2⁻¹ : ℝ) ≤ D.card * D.slope c := (hc D.letter).1.trans_eq card_mul_slope.symm
  nlinarith

/-! ### The auxiliary polynomial -/

/-- The main part of the substitution, with a new variable `t = X ()`: `Y_i ↦ X_i`,
`X_s ↦ t ^ (q P_s) X_s`, and the other variables are fixed. -/
noncomputable def mainSubst {T : FrobeniusCycle N W R} (D : T.RootAt k) (z : Fin k × ZMod N) :
    MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R) :=
  C (monomial (single () (D.poleOrder z)) 1) * X (D.merge z)

/-- The cross terms: for `s ≠ i`, `Y_s ↦ ε_s X_s` and `X_s ↦ ε_s t ^ P_s Y_s`, where `ε_s` is the
sign `D.sign` at `Y_s`; the other variables go to `0`. The substitution that defines the auxiliary
polynomial is `D.mainSubst - D.crossSubst`. For `ε_s = -1` it sends `(X_s, Y_s)` to
`Y_s (t ^ P_s, 1) + X_s (t ^ (q P_s), 1)`, and for `ε_s = 1` to the same with `-Y_s` for `Y_s` on
both sides. -/
noncomputable def crossSubst {T : FrobeniusCycle N W R} (D : T.RootAt k) (z : Fin k × ZMod N) :
    MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R) :=
  C (monomial (single () (D.zeroOrder (D.swapVar z))) (D.crossSign z)) * X (D.swapVar z)

/-- The Gauss filtration on polynomials over `R[t]` in which `w` weighs `1`, `t` weighs `ρ` and
each variable `z` weighs `c z - v z * ρ`. -/
noncomputable abbrev _root_.New.FrobeniusCycle.iteratedGaussFiltration (T : FrobeniusCycle N W R)
    (c : Fin k × ZMod N → ℝ) (ρ : ℝ) (v : Fin k × ZMod N → ℕ) :
    ℝ → AddSubgroup (MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :=
  gaussFiltration (gaussFiltration (adicFiltration T.sqrtPrime) fun _ : Unit ↦ ρ)
    fun z : Fin k × ZMod N ↦ c z - v z * ρ

lemma algebraMap_mem_iteratedGaussFiltration {T : FrobeniusCycle N W R} {c : Fin k × ZMod N → ℝ}
    {ρ b : ℝ} {v : Fin k × ZMod N → ℕ} {r : R}
    (hr : r ∈ adicFiltration T.sqrtPrime b) :
    algebraMap R (MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) r ∈
      T.iteratedGaussFiltration c ρ v b :=
  C_mem_gaussFiltration (C_mem_gaussFiltration hr)

/-- The term `C (monomial (single () n) r) * X z`, that is `r t ^ n` times the variable `X z`, lies
in `T.iteratedGaussFiltration c ρ v b` if `r = 0` or `b ≤ c z - v z * ρ + n * ρ`. That bound is the
weight of `t ^ n * X z`. -/
lemma C_monomial_mul_X_mem_iteratedGaussFiltration {T : FrobeniusCycle N W R} {z : Fin k × ZMod N}
    {c : Fin k × ZMod N → ℝ} {ρ b : ℝ} {v : Fin k × ZMod N → ℕ} {n : ℕ} {r : R}
    (hb : r ≠ 0 → b ≤ c z - v z * ρ + n * ρ) :
    C (monomial (single () n) r) * X z ∈ T.iteratedGaussFiltration c ρ v b := by
  rw [C_mul_X_eq_monomial]
  refine monomial_mem_gaussFiltration (monomial_mem_gaussFiltration ?_)
  exact mem_adicFiltration_of_nonpos (by simpa [weight_single, add_comm] using hb)

/-- Expansion at infinity. Let `w = T.sqrtPrime`, a square root of the prime `T.p` in `R`, let
`i = D.letter` and let `q = D.card = P ^ N` with `P = T.P`. In each letter `s`, `X_s = D.varX s` and
`Y_s = D.varY s` are the variables with index `D.fst`, `D.snd` if `s` is even, in reverse order if
it is odd. Let the weights `c` rise from `X_s` to `Y_s` by amounts in `[1 / 2, 1]`, let each term of
`f` have `w`-adic order plus `c`-weight at least `b`, and put
`P_s = D.frobPower s = P ^ (s - i).val` and `ρ = D.slope c = (c Y_i - c X_i) / q`.

In the filtration on polynomials in the variables `z` over `R[t]`, `w` weighs `1`, `t` weighs `-ρ`,
`X_s` weighs `c X_s + q P_s ρ` and any other variable `z` weighs `c z`. The main part `D.mainSubst`
minus the cross terms `D.crossSubst` sends `f` to level `b`, and the cross terms change the image of
`f` only in level `b + 1 / 20`. -/
lemma HasBoundedIncrements.aeval_mem_and_sub_mem_iteratedGaussFiltration [NeZero N]
    {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) {b : ℝ}
    {f : MvPolynomial (Fin k × ZMod N) R}
    (hf : f ∈ gaussFiltration (adicFiltration T.sqrtPrime) c b) :
    aeval (D.mainSubst - D.crossSubst) f ∈ T.iteratedGaussFiltration c (-D.slope c) D.poleOrder b ∧
      aeval (D.mainSubst - D.crossSubst) f - aeval D.mainSubst f ∈
        T.iteratedGaussFiltration c (-D.slope c) D.poleOrder (b + 20⁻¹) := by
  have h_main (z : Fin k × ZMod N) :
      D.mainSubst z ∈ T.iteratedGaussFiltration c (-D.slope c) D.poleOrder (c z) := by
    refine C_monomial_mul_X_mem_iteratedGaussFiltration fun _ ↦ ?_
    by_cases hz : z = D.varY D.letter
    · simp [hz, card_mul_slope]
    · simp [merge, hz]
  have h_cross (z : Fin k × ZMod N) :
      D.crossSubst z ∈ T.iteratedGaussFiltration c (-D.slope c) D.poleOrder (c z + 20⁻¹) := by
    refine C_monomial_mul_X_mem_iteratedGaussFiltration fun h_sign ↦ ?_
    rcases D.var_cases z with rfl | rfl | ⟨s, hs, rfl | rfl⟩ | hz
    · simp at h_sign
    · simp at h_sign
    · -- `X_s` weighs `c X_s + q P_s * D.slope c ≥ c X_s + 2 ≥ c Y_s + 1`
      suffices c (D.varY s) + 20⁻¹ ≤ c (D.varX s) + D.card * D.frobPower s * D.slope c by simpa
      linarith [(hc s).2, hc.two_le_card_mul_frobPower_mul_slope hs]
    · -- `t ^ P_s Y_s` weighs `c Y_s - P_s * D.slope c ≥ c X_s + 1 / 2 - 1 / 5`
      suffices c (D.varX s) + 20⁻¹ ≤ c (D.varY s) + -(D.frobPower s * D.slope c) by simpa [hs]
      linarith [(hc s).1, hc.frobPower_mul_slope_le s]
    · exact absurd hz.crossSign_eq_zero h_sign
  exact algHom_sub_mem_of_mem_gaussFiltration (aeval D.mainSubst) _ hf (by simpa using h_main) _
    (by simpa using h_cross) algebraMap_mem_iteratedGaussFiltration

/-- The error in the rule `(t + ι_i(r)) ^ P ^ n = t ^ P ^ n + ι_{i + n}(r)`. -/
noncomputable def _root_.New.FrobeniusCycle.frobeniusError (T : FrobeniusCycle N W R) (i : ZMod N)
    (r : W) (n : ℕ) : MvPolynomial Unit R :=
  (X () + C (T.embedding i r)) ^ T.P ^ n - X () ^ T.P ^ n - C (T.embedding (i + n) r)

/-- For a letter `i`, `r` in `W` and natural `n`, take the polynomial in `t` `T.frobeniusError i r
n = (t + ι_i(r)) ^ P ^ n - t ^ P ^ n - ι_{i + n}(r)`. In `T.iteratedGaussFiltration c ρ v`, `w`
weighs `1`, `t` weighs `ρ` and a variable `z` weighs `c z - v z * ρ`. So for `ρ ≥ 0` the product of
this polynomial with `z` has level `2` more than the weight of `z`. -/
lemma frobeniusError_mul_X_mem {T : FrobeniusCycle N W R} {c : Fin k × ZMod N → ℝ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (v : Fin k × ZMod N → ℕ) (z : Fin k × ZMod N) (i : ZMod N) (r : W) (n : ℕ) :
    C (T.frobeniusError i r n) * X z ∈ T.iteratedGaussFiltration c ρ v (c z - v z * ρ + 2) := by
  have h_add : (T.p : MvPolynomial Unit R) ∣
      (X () + C (T.embedding i r)) ^ T.P ^ n - X () ^ T.P ^ n - C (T.embedding i r) ^ T.P ^ n := by
    simp [← pow_mul, add_pow_prime_pow_eq' T.prime, add_assoc]
  have h_shift : (T.p : MvPolynomial Unit R) ∣ C (T.embedding (i + n) r) - C (T.embedding i r) ^ T.P
    ^ n := by
    simpa using map_dvd C (T.frobenius_pow_congr n i r)
  have h_dvd : C (T.sqrtPrime ^ 2) ∣ T.frobeniusError i r n := by
    simpa [frobeniusError, sqrtPrime_sq] using dvd_sub h_add h_shift
  rw [C_mul_X_eq_monomial]
  refine monomial_mem_gaussFiltration fun β ↦
    (pow_dvd_pow T.sqrtPrime ?_).trans ((_root_.MvPolynomial.C_dvd_iff_dvd_coeff _ _).1 h_dvd β)
  -- The order asked for is `2` minus the weight `β () * ρ ≥ 0` of the monomial `β` in `t`.
  simpa [weight_single, β.weight_eq_sum _] using mul_nonneg (β ()).cast_nonneg hρ

/-- The substitution `t ↦ t + x` in the coefficients. -/
noncomputable def _root_.New.shiftCoeff (σ : Type*) (x : R) :
    MvPolynomial σ (MvPolynomial Unit R) →ₐ[R] MvPolynomial σ (MvPolynomial Unit R) :=
  mapAlgHom (((uniqueAlgEquiv R Unit).arrowCongr (uniqueAlgEquiv R Unit)).symm
    (Polynomial.taylorAlgHom x))

/-- The shift of `t` undoes the transvection in `D.swapTransvection r` up to Frobenius errors. For
`a = D.fst`, `a' = D.snd` and a letter `s ∈ ℤ/N`, `X_s = D.varX s` is `(a, s)` for even and
`(a', s)` for odd `s`, and `Y_s = D.varY s` is the other of the two. Let `i = D.letter`,
`q = P ^ N`, `P_s = P ^ (s - i).val` with `P = T.P`, and `ι_s = T.embedding s : W → R`.

Act on the variable `z` by `D.swapTransvection r` through `T.polyAction`, the action of `GL_k(W)` on
polynomials in the variables `(b, s)`. Then substitute `D.mainSubst - D.crossSubst`, with values in
the polynomials over `R[t]`, and replace `t` by `t + ι_i(r)` (`shiftCoeff`). Here `ε_s = D.sign Y_s`
is `-1` if `s` has the parity of `i` and `1` otherwise.

Up to the sign `D.moveSign z`, which is `-1` if `z` has index `a` and `1` otherwise, the result is
the polynomial substituted for `D.swapVar z` plus errors `T.frobeniusError i r n = (t + ι_i(r)) ^ P
^ n - t ^ P ^ n - ι_{i + n}(r)`. They occur only for `z = Y_s`: with `d = (s - i).val`, the error
for `n = N + d` multiplies `X_s`, and `-ε_s` times the error for `n = d` multiplies `Y_s`. -/
lemma shiftCoeff_aeval_swapTransvection_X [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k} (r : W) (z : Fin k × ZMod N) :
    shiftCoeff (Fin k × ZMod N) (T.embedding D.letter r)
        (aeval (D.mainSubst - D.crossSubst) (T.polyAction (D.swapTransvection r) (X z))) -
      D.moveSign z • (D.mainSubst - D.crossSubst) (D.swapVar z) =
    D.moveSign z •
      (C (T.frobeniusError D.letter (|D.sign z| * r) (N + (z.2 - D.letter).val)) *
          X (D.swapVar z) -
        D.sign z • (C (T.frobeniusError D.letter r (z.2 - D.letter).val) * X z)) := by
  rw [polyAction_swapTransvection_X, map_zsmul, map_zsmul, ← smul_sub]
  unfold shiftCoeff mainSubst crossSubst frobeniusError
  congr 1
  rcases D.var_cases z with rfl | rfl | ⟨s, hs, rfl | rfl⟩ | hz
  · -- `z = Y_i`
    simp [monomial_eq, card, ZMod.natCast_self]
    ring
  · -- `z = X_i`
    simp [monomial_eq]
  · -- `z = Y_s` with `s ≠ i`, the same computation for both signs
    rcases D.sign_varY_eq_one_or_neg_one s with h_sign | h_sign
    all_goals
      simp [monomial_eq, card, frobPower, pow_add, ZMod.natCast_self, hs, h_sign]
      ring
  · -- `z = X_s` with `s ≠ i`
    simp [monomial_eq, hs]
  · -- `z` lies off the root
    simp [monomial_eq, hz.swapVar_eq, hz.sign_eq_zero, hz.poleOrder_eq_zero, hz.crossSign_eq_zero]

/-- In each letter `s`, `X_s = D.varX s` and `Y_s = D.varY s` are the variables with the two indices
of the root, and `D.swapVar` swaps them and fixes the others. Let the weights `c` rise from `X_s` to
`Y_s` by amounts in `[1 / 2, 1]`, and put `i = D.letter`, `q = D.card = P ^ N`,
`P_s = P ^ (s - i).val` with `P = T.P` and `ρ = D.slope c = (c Y_i - c X_i) / q`. Filter polynomials
over `R[t]` so that `w = T.sqrtPrime` weighs `1`, `t` weighs `ρ` and a variable `y` weighs
`c y - D.zeroOrder y * ρ`.

Then the substitution `D.mainSubst - D.crossSubst` (`Y_i ↦ X_i`,
`X_s ↦ t ^ (q P_s) X_s - ε_s t ^ P_s Y_s`, `Y_s ↦ Y_s - ε_s X_s` for `s ≠ i`, where
`ε_s = D.sign Y_s` is `± 1`) sends `D.swapVar z` to level `c z`. -/
lemma HasBoundedIncrements.subst_swapVar_mem_iteratedGaussFiltration [NeZero N]
    {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) (z : Fin k × ZMod N) :
    (D.mainSubst - D.crossSubst) (D.swapVar z) ∈
      T.iteratedGaussFiltration c (D.slope c) D.zeroOrder (c z) := by
  refine sub_mem (C_monomial_mul_X_mem_iteratedGaussFiltration fun _ ↦ ?_)
    (C_monomial_mul_X_mem_iteratedGaussFiltration (by simp [swapVar]))
  rcases D.var_cases z with rfl | rfl | ⟨s, hs, rfl | rfl⟩ | hz
  · simp [card_mul_slope]
  · simp
  · suffices c (D.varY s) ≤ c (D.varX s) + D.card * D.frobPower s * D.slope c by simpa
    linarith [(hc s).2, hc.two_le_card_mul_frobPower_mul_slope hs]
  · suffices c (D.varX s) + D.frobPower s * D.slope c ≤ c (D.varY s) by
      simpa [hs, le_sub_iff_add_le]
    linarith [(hc s).1, hc.frobPower_mul_slope_le s]
  · simp [hz.swapVar_merge_eq_self_and_weights_eq_zero]

/-- Let `i = D.letter`, and let `X_s = D.varX s`, `Y_s = D.varY s` be the two variables of the root
in the letter `s`. At a finite point a variable `y` weighs `c y - D.zeroOrder y * D.slope c`. If `c`
rises from `X_s` to `Y_s` by amounts in `[1 / 2, 1]`, then `c z + 1 / 20` is at most `2` plus the
weight of `y`, both for `y = z` and for `y = D.swapVar z`, the image of `z` when `X_s` and `Y_s` are
exchanged. -/
lemma HasBoundedIncrements.add_le_sub_zeroOrder_mul_slope_add_two [NeZero N]
    {T : FrobeniusCycle N W R}
    {D : T.RootAt k} {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) (z : Fin k × ZMod N) :
    c z + 20⁻¹ ≤ c (D.swapVar z) - D.zeroOrder (D.swapVar z) * D.slope c + 2 ∧
      c z + 20⁻¹ ≤ c z - D.zeroOrder z * D.slope c + 2 := by
  rcases D.var_cases z with rfl | rfl | ⟨s, hs, rfl | rfl⟩ | hz
  · suffices c (D.varY D.letter) + 20⁻¹ ≤ c (D.varX D.letter) + 2 by simpa [card_mul_slope]
    linarith [(hc D.letter).2]
  · norm_num [card_mul_slope]
  · suffices c (D.varY s) + 20⁻¹ ≤ c (D.varX s) + 2 ∧
        c (D.varY s) + 20⁻¹ ≤ c (D.varY s) - D.frobPower s * D.slope c + 2 by simpa [hs]
    constructor <;> linarith [(hc s).2, hc.frobPower_mul_slope_le s]
  · suffices c (D.varX s) + 20⁻¹ ≤ c (D.varY s) - D.frobPower s * D.slope c + 2 ∧
        (20⁻¹ : ℝ) ≤ 2 by simpa [hs]
    constructor <;> linarith [(hc s).1, hc.frobPower_mul_slope_le s]
  · norm_num [hz.swapVar_merge_eq_self_and_weights_eq_zero]

/-- Expansion at the finite point `ι_i(r)`, where `i = D.letter` and `ι_i = T.embedding i : W → R`.
In each letter `s`, `X_s = D.varX s` and `Y_s = D.varY s` are the variables with the indices
`a = D.fst`, `a' = D.snd` if `s` is even and in reverse order if it is odd. The matrix
`D.swapTransvection r` is `!![0, 1; -1, ± r]` in the rows and columns `a`, `a'` and acts on
polynomials by `T.polyAction`. Let the weights `c` rise from `X_s` to `Y_s` by amounts in
`[1 / 2, 1]`, and let each term of the translate of `f` by `(D.swapTransvection r)⁻¹` have order for
`w = T.sqrtPrime` plus `c`-weight at least `b`.

In `f`, substitute `D.mainSubst - D.crossSubst` (`Y_i ↦ X_i`,
`X_s ↦ t ^ (q P_s) X_s - ε_s t ^ P_s Y_s`, `Y_s ↦ Y_s - ε_s X_s` for `s ≠ i`, with `q = D.card`,
`P_s = D.frobPower s = T.P ^ (s - i).val` and `ε_s = D.sign Y_s`, which is `-1` if `s` has the
parity of `i` and `1` otherwise), then replace `t` by `t + ι_i(r)`. The result has level `b` when
`w` weighs `1`, `t` weighs `ρ = D.slope c = (c Y_i - c X_i) / q` and a variable `z` weighs
`c z - D.zeroOrder z * ρ`. -/
lemma HasBoundedIncrements.shiftCoeff_aeval_mem [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c) (r : W) {b : ℝ}
    {f : MvPolynomial (Fin k × ZMod N) R}
    (hf : T.polyAction (D.swapTransvection r)⁻¹ f ∈
      gaussFiltration (adicFiltration T.sqrtPrime) c b) :
    shiftCoeff (Fin k × ZMod N) (T.embedding D.letter r) (aeval (D.mainSubst - D.crossSubst) f) ∈
      T.iteratedGaussFiltration c (D.slope c) D.zeroOrder b := by
  -- `ψ` (act, substitute, shift) is `θ` (signed swap, substitute) up to terms of more weight.
  let E := MvPolynomial (Fin k × ZMod N) R →ₐ[R] MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)
  let ψ : E := (shiftCoeff _ (T.embedding D.letter r)).comp
    (.comp (aeval (D.mainSubst - D.crossSubst)) (T.polyAction (D.swapTransvection r)))
  let θ : E := aeval fun z ↦ D.moveSign z • (D.mainSubst - D.crossSubst) (D.swapVar z)
  have h_main (z : Fin k × ZMod N) :
      θ (X z) ∈ T.iteratedGaussFiltration c (D.slope c) D.zeroOrder (c z) := by
    rw [aeval_X]
    exact zsmul_mem (hc.subst_swapVar_mem_iteratedGaussFiltration z) _
  have h_error (z : Fin k × ZMod N) :
      ψ (X z) - θ (X z) ∈ T.iteratedGaussFiltration c (D.slope c) D.zeroOrder (c z + 20⁻¹) := by
    obtain ⟨h_exchange, h_self⟩ :
        c z + 20⁻¹ ≤ c (D.swapVar z) - D.zeroOrder (D.swapVar z) * D.slope c + 2 ∧
          c z + 20⁻¹ ≤ c z - D.zeroOrder z * D.slope c + 2 :=
      hc.add_le_sub_zeroOrder_mul_slope_add_two z
    rw [aeval_X, AlgHom.comp_apply, AlgHom.comp_apply, shiftCoeff_aeval_swapTransvection_X]
    refine zsmul_mem (sub_mem (antitone h_exchange ?_) (zsmul_mem (antitone h_self ?_) _)) _
    all_goals apply frobeniusError_mul_X_mem hc.slope_pos.le
  have h_level : ψ (T.polyAction (D.swapTransvection r)⁻¹ f) ∈ T.iteratedGaussFiltration c
    (D.slope c) D.zeroOrder b :=
    (algHom_sub_mem_of_mem_gaussFiltration θ _ hf h_main ψ h_error
      algebraMap_mem_iteratedGaussFiltration).left
  have h_cancel : T.polyAction (D.swapTransvection r) (T.polyAction (D.swapTransvection r)⁻¹ f) =
    f := by
    simp [← AlgHom.mul_apply, ← map_mul]
  rwa [AlgHom.comp_apply, AlgHom.comp_apply, h_cancel] at h_level

/-- The coefficient, a polynomial in `t`, of the monomial obtained from `x ^ α` by writing `X_i`
for `Y_i`. -/
noncomputable def mergedCoeff {T : FrobeniusCycle N W R} (D : T.RootAt k)
    (α : Fin k × ZMod N →₀ ℕ) (p : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :
    Polynomial R :=
  uniqueAlgEquiv R Unit (p.coeff (mapDomain D.merge α))

lemma mergedCoeff_add {T : FrobeniusCycle N W R} {D : T.RootAt k} (α : Fin k × ZMod N →₀ ℕ)
    (p p' : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :
    D.mergedCoeff α (p + p') = D.mergedCoeff α p + D.mergedCoeff α p' := by simp [mergedCoeff]

lemma mergedCoeff_sub {T : FrobeniusCycle N W R} {D : T.RootAt k} (α : Fin k × ZMod N →₀ ℕ)
    (p p' : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :
    D.mergedCoeff α (p - p') = D.mergedCoeff α p - D.mergedCoeff α p' := by simp [mergedCoeff]

/-- Shifting `t` by `x` in the coefficients of `p` shifts the polynomial `D.mergedCoeff α p` by
`x`. -/
lemma mergedCoeff_shiftCoeff {T : FrobeniusCycle N W R} {D : T.RootAt k} (α : Fin k × ZMod N →₀ ℕ)
    (x : R) (p : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)) :
    D.mergedCoeff α (shiftCoeff (Fin k × ZMod N) x p) = (D.mergedCoeff α p).taylor x := by
  simpa [mergedCoeff, shiftCoeff, coeff_map] using
    (uniqueAlgEquiv R Unit).apply_symm_apply ((D.mergedCoeff α p).taylor x)

/-- In `T.iteratedGaussFiltration c ρ v`, `w = T.sqrtPrime` weighs `1`, `t` weighs `ρ` and a
variable `z` weighs `c z - v z * ρ`. Let the polynomial `p` over `R[t]` have level `b` there, and
let `X_i = D.varX i` and `Y_i = D.varY i` have the same weight, where `i = D.letter` is the letter
of the root `D`. The univariate polynomial `D.mergedCoeff α p` in `t` is the coefficient in `p` of
the monomial obtained from `x ^ α` by writing `X_i` for `Y_i`. Its coefficient of `t ^ j` is
divisible by `w ^ (l + 1)` once `b` less the weight of `t ^ j x ^ α` exceeds `l`. -/
lemma pow_dvd_coeff_mergedCoeff {T : FrobeniusCycle N W R} {D : T.RootAt k} {c : Fin k × ZMod N → ℝ}
    {ρ b : ℝ} {v : Fin k × ZMod N → ℕ} {α : Fin k × ZMod N →₀ ℕ}
    {p : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R)} {l : ℕ} (j : ℕ)
    (hp : p ∈ T.iteratedGaussFiltration c ρ v b)
    (h_merge_weight : c (D.varX D.letter) - v (D.varX D.letter) * ρ =
      c (D.varY D.letter) - v (D.varY D.letter) * ρ)
    (hj : l < b - (weight c α - weight v α * ρ) - j * ρ) :
    T.sqrtPrime ^ (l + 1) ∣ (D.mergedCoeff α p).coeff j := by
  have h_var (z : Fin k × ZMod N) : c (D.merge z) - v (D.merge z) * ρ = c z - v z * ρ := by
    grind [merge]
  have h_weight : weight (fun z ↦ c z - v z * ρ) (mapDomain D.merge α) =
      weight c α - weight v α * ρ := by
    rw [weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
    simp [h_var, weight_apply, mul_sub, Finsupp.sum_mul, mul_assoc]
  have h_coeff : T.sqrtPrime ^ ⌈b - (weight c α - weight v α * ρ) - j * ρ⌉₊ ∣
    (D.mergedCoeff α p).coeff j := by
    rw [mergedCoeff, coeff_uniqueAlgEquiv]
    simpa [h_weight, weight_single] using hp (mapDomain D.merge α) (single () j)
  exact (pow_dvd_pow T.sqrtPrime (lt_ceil.2 hj)).trans h_coeff

/-- Let `i = D.letter`. The map of variables `D.merge` sends `Y_i = D.varY i` to `X_i = D.varX i`
and fixes the others, and the weights `D.poleOrder` are `D.card * D.frobPower s` at `X_s` and `0`
at the other variables, in particular non-zero at `X_i` and `0` at `Y_i`. An exponent is determined
by its image under `D.merge` and its weight for `D.poleOrder`: the first forgets only how the degree
splits between `X_i` and `Y_i`, and the second recovers it. -/
lemma eq_of_mapDomain_merge_eq {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {α β : Fin k × ZMod N →₀ ℕ} (h_merge : mapDomain D.merge β = mapDomain D.merge α)
    (h_weight : weight D.poleOrder β = weight D.poleOrder α) : β = α := by
  have h_merge_add (γ : Fin k × ZMod N →₀ ℕ) :
      mapDomain D.merge γ + single (D.varY D.letter) (γ (D.varY D.letter)) =
        γ + single (D.varX D.letter) (γ (D.varY D.letter)) := by
    induction γ using induction_linear with
    | zero => simp
    | add γ γ' hγ hγ' => grind [mapDomain_add, Finsupp.add_apply, Finsupp.single_add]
    | single z n => by_cases hz : z = D.varY D.letter <;> simp [merge, hz, Ne.symm, add_comm]
  have h_pole_merge (γ : Fin k × ZMod N →₀ ℕ) : weight D.poleOrder (mapDomain D.merge γ) =
      weight D.poleOrder γ + γ (D.varY D.letter) * D.card := by
    simpa [weight_single] using congrArg (weight D.poleOrder) (h_merge_add γ)
  have h_sum : weight D.poleOrder α + β (D.varY D.letter) * D.card =
      weight D.poleOrder α + α (D.varY D.letter) * D.card := by
    rw [← h_pole_merge, ← h_merge, h_pole_merge, h_weight]
  have h_exponent : β (D.varY D.letter) = α (D.varY D.letter) := by
    simpa [card, T.prime.ne_zero] using h_sum
  refine add_right_cancel (b := single (D.varX D.letter) (α (D.varY D.letter))) ?_
  rw [← h_merge_add α, ← h_merge, ← h_exponent, h_merge_add β]

/-- Put `i = D.letter`. In each letter `s`, `X_s = D.varX s` and `Y_s = D.varY s` are the two
variables of the root. The weights `D.poleOrder` are `q P_s` at `X_s` and `0` at the other
variables, where `q = D.card = P ^ N` and `P_s = D.frobPower s = P ^ (s - i).val` for `P = T.P`. In
`f` substitute `D.mainSubst`, which sends `Y_i` to `X_i` and any other variable `z` to
`t ^ D.poleOrder z * z`. Take the coefficient, a polynomial in `t`, of the monomial obtained from
`x ^ α` by writing `X_i` for `Y_i` (`D.mergedCoeff α`). Its coefficient of `t ^ d`, with `d` the
weight of `α` for `D.poleOrder`, is the coefficient of `x ^ α` in `f`: no other monomial of `f`
contributes to it. -/
lemma coeff_mergedCoeff_aeval_mainSubst {T : FrobeniusCycle N W R} {D : T.RootAt k}
    (α : Fin k × ZMod N →₀ ℕ) (f : MvPolynomial (Fin k × ZMod N) R) :
    (D.mergedCoeff α (aeval D.mainSubst f)).coeff (weight D.poleOrder α) = f.coeff α := by
  induction f using MvPolynomial.induction_on' with
  | monomial β r =>
    have h_image : aeval D.mainSubst (monomial β r) =
        monomial (mapDomain D.merge β) (monomial (single () (weight D.poleOrder β)) r) := by
      simp [mainSubst, aeval_monomial, X, C_mul_monomial, monomial_pow, Finsupp.prod,
        ← monomial_sum_prod, mapDomain, weight_apply, Finsupp.sum, single_finsetSum]
    have h_iff : mapDomain D.merge β = mapDomain D.merge α ∧
        weight D.poleOrder β = weight D.poleOrder α ↔ β = α :=
      ⟨fun h ↦ eq_of_mapDomain_merge_eq h.left h.right, fun h ↦ by simp [h]⟩
    rw [h_image, mergedCoeff, coeff_uniqueAlgEquiv, coeff_monomial, coeff_monomial]
    split_ifs <;> simp_all [coeff_monomial]
  | add p p' hp hp' => simp [mergedCoeff_add, hp, hp']

/-- Zeros against degree. Let `w = T.sqrtPrime`, a square root of the prime `T.p` in `R`, let
`i = D.letter` and let `q = D.card = P ^ N` be the number of residue classes of `W`. In each letter
`s`, `X_s = D.varX s` and `Y_s = D.varY s` are the variables with the indices `a = D.fst`,
`a' = D.snd` if `s` is even and in reverse order if it is odd. Let the weights `c` rise from `X_s`
to `Y_s` by amounts in `[1 / 2, 1]`. Suppose that in all translates of `f` by `SL₂(W)`, placed in
the rows and columns `a`, `a'` (`rootSL`), each term has `w`-adic order plus `c`-weight at least
`l + c · α`, and that `w ^ (l + 1)` does not divide the coefficient of `x ^ α` in `f`.

Let `ν` be the weight of `α` for `D.zeroOrder`, which is `q` at `Y_i` and `P_s = P ^ (s - i).val` at
`Y_s` for `s ≠ i`, and `q ν'` its weight for `D.poleOrder`, which is `q P_s` at `X_s`; both weights
vanish at all other variables. Then `ν q ≤ q ν'`. -/
lemma HasBoundedIncrements.weight_zeroOrder_mul_card_le [NeZero N]
    {T : FrobeniusCycle N W R} {D : T.RootAt k}
    {c : Fin k × ZMod N → ℝ} (hc : D.HasBoundedIncrements c)
    {f : MvPolynomial (Fin k × ZMod N) R} {α : Fin k × ZMod N →₀ ℕ} {l : ℕ}
    (h_least : ∀ g ∈ rootSL W D.fst D.snd,
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) c (l + weight c α))
    (h_not_dvd : ¬T.sqrtPrime ^ (l + 1) ∣ f.coeff α) :
    weight D.zeroOrder α * D.card ≤ weight D.poleOrder α := by
  -- `Φ` is the auxiliary binary form of degree `ν + q ν'` in the affine coordinate `t`, modulo
  -- `w ^ (l + 1)`. It vanishes to order exactly `ν` at infinity, that is, it has the degree
  -- `q ν'`, and to order at least `ν` at the other `q` rational points.
  let p : MvPolynomial (Fin k × ZMod N) (MvPolynomial Unit R) :=
    aeval (D.mainSubst - D.crossSubst) f
  let Φ : Polynomial (R ⧸ Ideal.span {T.sqrtPrime ^ (l + 1)}) :=
    (D.mergedCoeff α p).map (Ideal.Quotient.mk _)
  have h_slope : 0 < D.slope c := hc.slope_pos
  obtain ⟨h_infinity, h_cross⟩ :
      p ∈ T.iteratedGaussFiltration c (-D.slope c) D.poleOrder (l + weight c α) ∧ p - aeval
        D.mainSubst f ∈
        T.iteratedGaussFiltration c (-D.slope c) D.poleOrder (l + weight c α + 20⁻¹) :=
    hc.aeval_mem_and_sub_mem_iteratedGaussFiltration (by simpa using h_least 1 (one_mem _))
  have h_merge_weight : c (D.varX D.letter) - D.poleOrder (D.varX D.letter) * -D.slope c =
      c (D.varY D.letter) - D.poleOrder (D.varY D.letter) * -D.slope c := by simp [card_mul_slope]
  -- Modulo `w ^ (l + 1)` the coefficient of `t ^ (q ν')` is the coefficient of `x ^ α` in `f`.
  have h_top : T.sqrtPrime ^ (l + 1) ∣ (D.mergedCoeff α p).coeff (weight D.poleOrder α) - f.coeff
    α := by
    rw [← coeff_mergedCoeff_aeval_mainSubst (D := D), ← Polynomial.coeff_sub, ← mergedCoeff_sub]
    exact pow_dvd_coeff_mergedCoeff _ h_cross h_merge_weight (by linarith)
  have Φ_ne : Φ ≠ 0 := by
    refine fun hΦ ↦ h_not_dvd ((dvd_sub_right ?_).1 h_top)
    simpa [Φ, eq_zero_iff_dvd] using Polynomial.ext_iff.1 hΦ (weight D.poleOrder α)
  have Φ_deg : Φ.natDegree ≤ weight D.poleOrder α := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj ↦ ?_
    have h_gap : weight D.poleOrder α * D.slope c < j * D.slope c := by gcongr
    rw [Polynomial.coeff_map, eq_zero_iff_dvd]
    exact pow_dvd_coeff_mergedCoeff j h_infinity h_merge_weight (by linarith)
  have Φ_zero (r : W) : Polynomial.X ^ weight D.zeroOrder α ∣
      Φ.taylor (((Ideal.Quotient.mk _).comp (T.embedding D.letter)) r) := by
    refine Polynomial.X_pow_dvd_iff.2 fun j hj ↦ ?_
    have h_gap : j * D.slope c < weight D.zeroOrder α * D.slope c := by gcongr
    have h_shift : shiftCoeff _ (T.embedding D.letter r) p ∈
        T.iteratedGaussFiltration c (D.slope c) D.zeroOrder (l + weight c α) :=
      hc.shiftCoeff_aeval_mem r (h_least _ (inv_mem (D.swapTransvection_mem_rootSL r)))
    rw [RingHom.comp_apply, ← Polynomial.map_taylor, ← mergedCoeff_shiftCoeff, Polynomial.coeff_map,
      eq_zero_iff_dvd]
    exact pow_dvd_coeff_mergedCoeff j h_shift (by simp [card_mul_slope]) (by linarith)
  calc weight D.zeroOrder α * D.card
      = weight D.zeroOrder α * Nat.card (IsLocalRing.ResidueField W) := by
        rw [T.card_residueField, card]
    _ ≤ Φ.natDegree := stepanov_count _ _ Φ_ne Φ_zero
    _ ≤ weight D.poleOrder α := Φ_deg

end FrobeniusCycle.RootAt

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [NeZero N] [CommRing W] [IsLocalRing W]

/-- The root lemma. Let `T` be a Frobenius cycle: ring maps `ι_s : W → R` for the letters `s ∈ ℤ/N`,
alternately even and odd, with `ι_{s+1} ≡ ι_s ^ P` modulo a prime `p`, where `P = T.P` is a power of
`p` and `W` has `q = P ^ N` residue classes, and a square root `w = T.sqrtPrime` of `p` in `R`.

Let `a ≠ a'`. In the letter `s` let `Y_s = T.rootVar a a' s` be the variable `(a', s)` for even and
`(a, s)` for odd `s`, and let `X_s = T.rootVar a' a s` be the other of the two. Let the weights `c`
of the variables rise from `X_s` to `Y_s` by amounts in `[1 / 2, 1]`. Suppose that in all translates
of `f` by `SL₂(W)` in the rows and columns `a`, `a'` each term has `w`-adic order plus weight at
least `l + c · α`, and that `w ^ (l + 1)` does not divide the coefficient of `x ^ α` in `f`. Then
the defect of `α` at the letter `i` is at most `0`.

These bounds along the roots are Pieri's inequalities for the exponent of a term that is least among
all translates. -/
theorem FrobeniusCycle.defect_nonpos_of_extreme_term (T : FrobeniusCycle N W R) {a a' : Fin k}
    (i : ZMod N) (ha : a ≠ a') {c : Fin k × ZMod N → ℝ}
    (hc : ∀ s : ZMod N, c (T.rootVar a a' s) - c (T.rootVar a' a s) ∈ Set.Icc 2⁻¹ 1)
    {f : MvPolynomial (Fin k × ZMod N) R} {α : Fin k × ZMod N →₀ ℕ} {l : ℕ}
    (h_least : ∀ g ∈ rootSL W a a',
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) c (l + weight c α))
    (h_not_dvd : ¬T.sqrtPrime ^ (l + 1) ∣ f.coeff α) : weight (T.defectWeight i a a') α ≤ 0 := by
  let D : T.RootAt k := ⟨i, a, a', ha⟩
  -- Stepanov's count gives `ν q ≤ q ν'`, and the defect is `(ν - ν') / (q - 1)`.
  have h_count : weight D.zeroOrder α * D.card ≤ weight D.poleOrder α :=
    RootAt.HasBoundedIncrements.weight_zeroOrder_mul_card_le (D := D) hc h_least h_not_dvd
  have h_card : (1 : ℝ) < D.card := by simpa [RootAt.card] using T.one_lt_q
  have h_defect : weight (T.defectWeight D.letter D.fst D.snd) α =
      (weight D.zeroOrder α - weight D.poleOrder α / D.card) / (D.card - 1) := by
    simp [weight_eq_sum, D.defectWeight_eq, mul_sub, mul_div, ← Finset.sum_div]
  refine h_defect.trans_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (by linarith))
  exact (le_div_iff₀ D.cast_card_pos).2 (mod_cast h_count)

/-! ### Consequences -/

/-- The translate of a polynomial `f` by `g` in `GL_k(W)` has total degree at most that of `f`. -/
lemma FrobeniusCycle.totalDegree_polyAction_le (T : FrobeniusCycle N W R) (g : GL (Fin k) W)
    (f : MvPolynomial (Fin k × ZMod N) R) : (T.polyAction g f).totalDegree ≤ f.totalDegree := by
  have h_linear (x : Fin k × ZMod N) : (T.polyAction g (X x)).IsHomogeneous 1 := by
    rw [polyAction_X]
    exact .sum _ _ 1 fun b _ ↦ isHomogeneous_C_mul_X _ (b, x.2)
  have h_term (α : Fin k × ZMod N →₀ ℕ) :
      (T.polyAction g (monomial α (f.coeff α))).IsHomogeneous (1 * α.degree) := by
    rw [aeval_unique (T.polyAction g)]
    exact (isHomogeneous_monomial _ rfl).aeval _ h_linear
  conv_lhs => rw [f.as_sum, map_sum]
  exact totalDegree_finsetSum_le fun α hα ↦
    (h_term α).totalDegree_le.trans ((one_mul _).trans_le (le_totalDegree hα))

/-- For the variable weights `fun x ↦ depth x - T.defectWeight i a a' x / 3`, the weight of `α` is
`weight depth α` minus a third of `weight (T.defectWeight i a a') α`. -/
lemma FrobeniusCycle.weight_sub_defectWeight_div_three (T : FrobeniusCycle N W R) {a a' : Fin k}
    (i : ZMod N) (depth : Fin k × ZMod N → ℝ) (α : Fin k × ZMod N →₀ ℕ) :
    weight (fun x : Fin k × ZMod N ↦ depth x - T.defectWeight i a a' x / 3) α =
      weight depth α - weight (T.defectWeight i a a') α / 3 := by
  simp [weight_eq_sum, mul_sub, mul_div, ← Finset.sum_div]

/-- A large defect forces a divisible coefficient. Let `a ≠ a'`, and in each letter `s ∈ ℤ/N` let
`Y_s = T.rootVar a a' s` be the variable `(a', s)` for even and `(a, s)` for odd `s`, and
`X_s = T.rootVar a' a s` the other of the two. Let `depth` be weights of the variables that rise by
`1` from `X_s` to `Y_s` in each letter. If in all translates of `f` by `SL₂(W)` in the rows and
columns `a`, `a'` each term has order for `w = T.sqrtPrime` plus depth at least `v₀`, then each term
of `f` has order plus depth at least `v₀` plus a third of its defect at the letter `i` along the
root `(a, a')`. -/
theorem FrobeniusCycle.mem_gaussFiltration_sub_defect_div_three (T : FrobeniusCycle N W R)
    {a a' : Fin k} (i : ZMod N) (ha : a ≠ a') {depth : Fin k × ZMod N → ℝ}
    (h_step : ∀ s : ZMod N, depth (T.rootVar a a' s) - depth (T.rootVar a' a s) = 1)
    {v₀ : ℝ} {f : MvPolynomial (Fin k × ZMod N) R}
    (hf : ∀ g ∈ rootSL W a a', T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) depth
      v₀) :
    f ∈ gaussFiltration (adicFiltration T.sqrtPrime)
      (fun x : Fin k × ZMod N ↦ depth x - T.defectWeight i a a' x / 3) v₀ := by
  -- Let `ω` be the depth minus a third of the defect weight. Suppose that some translate has a
  -- term whose order plus `ω`-weight is below `v₀`, and take a least such term. By
  -- `defect_nonpos_of_extreme_term` its defect is at most `0`, so its order plus depth is below
  -- `v₀` as well, against the hypothesis.
  set ω : Fin k × ZMod N → ℝ := fun x ↦ depth x - T.defectWeight i a a' x / 3
  have ω_step (s : ZMod N) : ω (T.rootVar a a' s) - ω (T.rootVar a' a s) ∈ Set.Icc 2⁻¹ 1 := by
    have h_rise : T.defectWeight i a a' (T.rootVar a a' s) -
        T.defectWeight i a a' (T.rootVar a' a s) ∈ Set.Icc 0 (3 / 2) :=
      T.defectWeight_sub_mem_Icc s (i := i) ha
    have h_diff : ω (T.rootVar a a' s) - ω (T.rootVar a' a s) =
        1 - (T.defectWeight i a a' (T.rootVar a a' s) -
          T.defectWeight i a a' (T.rootVar a' a s)) / 3 := by
      simp only [ω]
      linarith [h_step s]
    rw [h_diff]
    exact ⟨by linarith [h_rise.2], by linarith [h_rise.1]⟩
  -- `(α, l) ∈ low`: in some translate the term at `α` has order at most `l`, and `l + ω · α < v₀`.
  let low : Set ((Fin k × ZMod N →₀ ℕ) × ℕ) := {x | x.2 + weight ω x.1 < v₀ ∧
    ∃ g ∈ rootSL W a a', ¬T.sqrtPrime ^ (x.2 + 1) ∣ (T.polyAction g f).coeff x.1}
  -- A lower bound `t ≤ v₀` for `l + ω · α` on `low` is a level of all translates.
  have mem_of_forall {t : ℝ} (ht : t ≤ v₀) (h_low : ∀ x ∈ low, t ≤ x.2 + weight ω x.1)
      {g : GL (Fin k) W} (hg : g ∈ rootSL W a a') :
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) ω t := by
    intro α
    by_contra h_not
    obtain ⟨l, hl⟩ : ∃ l : ℕ, ⌈t - weight ω α⌉₊ = l + 1 :=
      exists_eq_succ_of_ne_zero fun h_zero ↦ h_not (by simp [h_zero])
    have h_lt : l < t - weight ω α := lt_ceil.1 (by lia)
    linarith [h_low (α, l) ⟨by linarith, g, hg, by simpa [hl] using h_not⟩]
  suffices h_empty : ¬low.Nonempty by
    simpa using mem_of_forall le_rfl (fun x hx ↦ absurd ⟨x, hx⟩ h_empty) (one_mem _)
  intro h_ne
  -- The degree of `f` bounds `α`, and `v₀` bounds `l`.
  have h_finite : low.Finite := by
    refine ((finite_of_degree_le f.totalDegree).biUnion fun α _ ↦
      (Set.finite_singleton α).prod (Set.finite_Iio ⌈v₀ - weight ω α⌉₊)).subset ?_
    rintro ⟨α, l⟩ ⟨h_lt, g, -, h_not⟩
    have h_degree : α.degree ≤ f.totalDegree :=
      (le_totalDegree (MvPolynomial.mem_support_iff.2 fun h_zero ↦ h_not (by simp [h_zero]))).trans
        (T.totalDegree_polyAction_le g f)
    exact Set.mem_biUnion h_degree ⟨rfl, lt_ceil.2 (by linarith)⟩
  obtain ⟨⟨α, l⟩, ⟨h_lt, g₀, hg₀, h_not⟩, h_min⟩ :
      ∃ x ∈ low, ∀ y ∈ low, x.2 + weight ω x.1 ≤ y.2 + weight ω y.1 :=
    Set.exists_min_image low _ h_finite h_ne
  have h_defect : weight (T.defectWeight i a a') α ≤ 0 :=
    T.defect_nonpos_of_extreme_term i ha ω_step
      (fun g hg ↦ by simpa using mem_of_forall h_lt.le h_min (mul_mem hg hg₀)) h_not
  have h_weight : weight ω α = weight depth α - weight (T.defectWeight i a a') α / 3 :=
    T.weight_sub_defectWeight_div_three i depth α
  have h_depth : l < v₀ - weight depth α := by linarith
  exact h_not ((pow_dvd_pow _ (lt_ceil.2 h_depth)).trans (hf g₀ hg₀ α))

/-- The root lemma for weights that rise by `1`, over a field of characteristic `T.p`. Let `a ≠ a'`,
and let `height` be weights of the variables that rise by `1` from `X_s = T.rootVar a' a s` to
`Y_s = T.rootVar a a' s` in each letter `s ∈ ℤ/N`; these are the variables with index `a`, `a'` for
even `s` and in reverse order for odd `s`. A term of `f` whose height is least among the terms of
all translates of `f` by `SL₂(W)` in the rows and columns `a`, `a'` has defect at most `0`. -/
lemma FrobeniusCycle.weight_defectWeight_nonpos_of_least {a a' : Fin k} {K : Type} [Field K]
    (T : FrobeniusCycle N W K) [CharP K T.p] (i : ZMod N) (ha : a ≠ a')
    {height : Fin k × ZMod N → ℝ}
    (h_step : ∀ s : ZMod N, height (T.rootVar a a' s) - height (T.rootVar a' a s) = 1)
    {f : MvPolynomial (Fin k × ZMod N) K} {α : Fin k × ZMod N →₀ ℕ}
    (h_least : ∀ g ∈ rootSL W a a',
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) height (weight height α))
    (hα : f.coeff α ≠ 0) : weight (T.defectWeight i a a') α ≤ 0 := by
  have w_zero : T.sqrtPrime = 0 := (pow_eq_zero_iff two_ne_zero).1
    (T.sqrtPrime_sq.trans (CharP.cast_eq_zero K _))
  exact T.defect_nonpos_of_extreme_term i ha (c := height) (l := 0) (fun s ↦ by norm_num [h_step])
    (by simpa using h_least) (by simpa [w_zero] using hα)

end New

end GrhPort3

-- New.UpperBound.ElementaryDivisors.Edges
section GrhPort4

/-!
# Edges, halfway lattices and duality

An edge is a pair of lattices `L' ⊆ L` with `p L ⊆ L'` and `L / L'` of dimension `r` over the
residue field; `L'` is its origin. Let `w ^ 2 = p`, and consider forms of degree `n` in each of `N`
letters, with `k` variables in each letter. In a basis of `L'` adapted to the edge, the forms that
are integral for the lattice `L' + w L`, times `w ^ (-n N / 2)`, have as basis the normalized
monomials `w ^ (-depth β) z ^ β`, where the depth is the degree in the deep variables
(`New.FrobeniusCycle.deepIndicator`). This module of forms is the halfway lattice of the edge. The
file works with coefficient vectors in the normalized monomials, so the halfway lattice is the
module of all vectors.

* `New.monomialLattice`, `New.dividedPowerLattice`: the spans `H ⊇ H°` of the monomials `z ^ β` and
  of the `(n! ^ N / β!) z ^ β`; both are stable under `GL_k(W)`.
* `New.FrobeniusCycle.allEdgesForms`: the forms that lie in the halfway lattices of all edges from
  `L'`.
* `New.FrobeniusCycle.IsEdgePairing`: weights of a pairing for which `ρ(g)` and `ρ(gᵀ)` are adjoint;
  it pairs the halfway lattices of an edge and its dual.
* `New.FrobeniusCycle.edgeRestriction`, `New.FrobeniusCycle.originFunctions`: functions on origins
  as functions on edges, and the functions on edges that depend only on the origin.
* `New.FrobeniusCycle.exists_originFunctions_factorization_det_dvd`,
  `New.FrobeniusCycle.mulVec_mulVec_eq_self_of_mem_originFunctions`: if every edge occurs, these
  functions form a direct summand, in which the integral functions on origins have small colength.
* `New.FrobeniusCycle.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms`,
  `New.FrobeniusCycle.IsEdgePairing.pow_dvd_pairing_letterRep`: vectors in `allEdgesForms` have
  coefficients divisible by a power of `w` at monomials of large defect, and pair with these
  monomials to multiples of a power of `w`.

Notions from other files:
* `New.FrobeniusCycle`: a prime `p`, ring maps from `W` to `O` indexed by the letters `s ∈ ℤ/N`,
  which are alternately even and odd, and an element `w` of `O` with `w ^ 2 = p`.
* `New.FrobeniusCycle.letterRep`: the matrix `ρ(g)` of `g ∈ GL_k(W)` on coefficient vectors. It
  substitutes the image of `g` in even letters and of its inverse transpose in odd letters;
  `ρ(g) h` is the translate of `h` by `g`.
* `New.twoBlock`: the blocks of sizes `r` and `k - r`; `New.parahoric`, `New.levi`: the stabilizer
  of the edge and the block diagonal subgroup.
* `New.FrobeniusCycle.translatesIn`: vectors whose translates by a Levi subgroup have coefficients
  in an ideal at a set of monomials. Two cases are `New.FrobeniusCycle.deepForms` (no translate has
  a monomial of depth below a bound) and `New.FrobeniusCycle.defectConditions`.
* `New.FrobeniusCycle.defectWeight`: real weights on the two variables of a root in each letter; the
  defect of a monomial is its weighted degree, and `defectConditions` is the condition on block
  diagonal translates at the monomials of large defect.

## Relation to the literature

See `New.UpperBound.Divisibility.LocalDivisibility` for related work.
-/

noncomputable section

namespace New

open MvPolynomial Matrix IsLocalRing Function Module Finset Fintype Ideal

/-- The left cosets of the parahoric subgroup with blocks of sizes `r` and `k - r`. For `r ≤ k` they
index the edges into the lattice `W ^ k`, that is, the sublattices that contain `𝔪 W ^ k`, for the
maximal ideal `𝔪` of `W`, and have a quotient of dimension `r` over the residue field: the
parahoric subgroup is the stabilizer of one of them. As matrices act transposed, the same cosets
index the edges from a lattice, which is how they are used here. -/
abbrev ParahoricCosets (W : Type) [CommRing W] [IsLocalRing W] (k r : ℕ) : Type :=
  GL (Fin k) W ⧸ parahoric W (twoBlock k r)

/-! ### Linear algebra and divisibility -/

/-- Elementary divisors of a matrix `J` over a valuation domain with at least as many rows as
columns, as witnessed by an embedding `ι` of the column indices in the row indices: there are an
invertible `P` and a matrix `Q` with a left inverse `R` such that column `i` of `J * P⁻¹` is `t i`
times column `i` of `Q`. -/
lemma exists_mul_inv_eq_mul_diagonal {O I I' : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] (ι : I ↪ I') (J : Matrix I' I O) :
    ∃ (Q : Matrix I' I O) (R : Matrix I I' O) (P : GL I O) (t : I → O),
      R * Q = 1 ∧ J * P⁻¹.val = Q * diagonal t := by
  -- A Hermite form reduces `J` to a square matrix `D`, which has a Smith form.
  obtain ⟨U, -, D, -, hJ : J = U.val.submatrix id ι * D, -⟩ := isValuationPair_top.hermite ι J
  obtain ⟨K, -, P, -, t, rfl : D = K.val * diagonal t * P.val⟩ :=
    isValuationPair_top.smith_normal_form D
  have hU : U⁻¹.val.submatrix ι id * U.val.submatrix id ι = 1 := by
    rw [← submatrix_mul U⁻¹.val U.val ι id ι bijective_id, U.inv_mul, submatrix_one_embedding]
  refine ⟨U.val.submatrix id ι * K.val, K⁻¹.val * U⁻¹.val.submatrix ι id, P, t, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ K.val, hU, Matrix.one_mul, K.inv_mul]
  · simp only [hJ, Matrix.mul_assoc, P.mul_inv, Matrix.mul_one]

/-- Vectors with dual rows are independent modulo the maximal ideal. Let the columns `j ∈ s` of `Q`
have dual rows in `R`, that is, column `j` of `R * Q` is the `j`-th unit vector. Suppose that for
each `x ∈ X` the block `i ↦ Q (x, i) j` of such a column reduces into the subspace `S` over the
residue field. Then `s` has at most `|X| dim S` elements. -/
lemma card_le_mul_finrank_of_dual_rows {O X I E : Type*} [CommRing O] [IsLocalRing O] [Fintype X]
    [Fintype I] [DecidableEq E] (Q : Matrix (X × I) E O) (R : Matrix E (X × I) O) {s : Finset E}
    {S : Submodule (ResidueField O) (I → ResidueField O)}
    (h_dual : ∀ j ∈ s, ∀ i : E, (R * Q) i j = if i = j then 1 else 0)
    (h_mem : ∀ j ∈ s, ∀ x : X, (fun i : I ↦ residue O (Q (x, i) j)) ∈ S) :
    #s ≤ Fintype.card X * finrank (ResidueField O) S := by
  let v (j : s) (x : X) : S := ⟨fun i ↦ residue O (Q (x, i) j), h_mem j (coe_mem j) x⟩
  have h_indep : LinearIndependent (ResidueField O) v := by
    refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
    have h_entry (y : X × I) : ∑ j : s, c j * residue O (Q y j) = 0 := by
      simpa [v] using congrArg (fun f : X → S ↦ S.subtype (f y.1) y.2) hc
    -- Pair the relation with row `i` of `R`: only the coefficient `c i` survives.
    calc c i = ∑ j : s, c j * residue O ((R * Q) i j) := by
          simp [h_dual, apply_ite (residue O)]
      _ = ∑ y : X × I, residue O (R i y) * ∑ j : s, c j * residue O (Q y j) := by
          simp only [Matrix.mul_apply, map_sum, map_mul, mul_sum, mul_left_comm]
          exact sum_comm
      _ = 0 := by simp only [h_entry, mul_zero, sum_const_zero]
  simpa [finrank_pi_fintype] using h_indep.fintype_card_le_finrank

/-- If every `t i` divides `w ^ x`, then their product divides `w ^ l`, where `l` counts the pairs
`(i, δ)` with `δ < x` such that `t i` does not divide `w ^ δ`. -/
lemma prod_dvd_pow_sum_card {O I : Type*} [CommRing O] [DecidableRel fun y z : O ↦ y ∣ z]
    [Fintype I] {t : I → O} {w : O} {x : ℕ} (ht : ∀ i : I, t i ∣ w ^ x) :
    ∏ i : I, t i ∣ w ^ ∑ δ ∈ range x, #{i : I | ¬t i ∣ w ^ δ} := by
  -- The least `l` with `t i ∣ w ^ l` is at most the number of `δ < x` with `¬t i ∣ w ^ δ`.
  have h_one (i : I) : t i ∣ w ^ #{δ ∈ range x | ¬t i ∣ w ^ δ} := by
    have h_ex : ∃ l : ℕ, t i ∣ w ^ l := ⟨x, ht i⟩
    have h_range : range (Nat.find h_ex) ⊆ {δ ∈ range x | ¬t i ∣ w ^ δ} := by
      simp only [subset_iff, mem_filter, Finset.mem_range]
      exact fun δ hδ ↦ ⟨hδ.trans_le (Nat.find_min' h_ex (ht i)), Nat.find_min h_ex hδ⟩
    refine (Nat.find_spec h_ex).trans (pow_dvd_pow w ?_)
    simpa only [Finset.card_range] using card_le_card h_range
  have h_count : ∑ i : I, #{δ ∈ range x | ¬t i ∣ w ^ δ} =
      ∑ δ ∈ range x, #{i : I | ¬t i ∣ w ^ δ} := by simp only [card_filter, sum_comm (s := range x)]
  rw [← h_count, ← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun i _ ↦ h_one i

/-- Cancelling a power of `w ≠ 0` in a divisibility: if `w ^ m` divides `w ^ d * x`, then
`w ^ (m - d)` divides `x`, with truncated subtraction. -/
lemma pow_sub_dvd_of_pow_dvd_pow_mul {O : Type} [CommRing O] [IsDomain O] {w x : O} (hw : w ≠ 0)
    {m d : ℕ} (h_dvd : w ^ m ∣ w ^ d * x) : w ^ (m - d) ∣ x := by
  obtain hmd | hdm := le_total m d
  · simp [Nat.sub_eq_zero_of_le hmd]
  · rwa [← Nat.add_sub_cancel' hdm, pow_add, mul_dvd_mul_iff_left (pow_ne_zero d hw)] at h_dvd

/-! ### The two lattices of forms -/

section Lattices

open Nat

variable {N k n : ℕ} [NeZero N] (O K : Type) [CommRing O] [CommRing K] [Algebra O K]

/-- The number `n! ^ N / β!` for an exponent `β` of degree `n` in each of the `N` letters, where
`β!` is the product of the factorials of all entries of `β`. -/
def dividedPowerCoeff (β : Exponents N k n) : ℕ :=
  n ! ^ N / ∏ s : ZMod N, ∏ b : Fin k, ((β s).val b)!

/-- The number `n! ^ N / β!` is the product over the letters `s` of the multinomial coefficients of
the exponent vectors `β s`. -/
lemma dividedPowerCoeff_eq_prod_multinomial (β : Exponents N k n) :
    dividedPowerCoeff β = ∏ s : ZMod N, multinomial univ (β s).val := by
  have h_letter (s : ZMod N) :
      (∏ b : Fin k, ((β s).val b)!) * multinomial univ (β s).val = n ! := by
    rw [multinomial_spec, (mem_finsuppAntidiag.1 (β s).property).left]
  refine Nat.div_eq_of_eq_mul_right (by positivity) ?_
  simp [← prod_mul_distrib, h_letter]

variable (N k n) in
/-- The lattice `H` of forms with coefficients in `O`: the `O`-span, in the polynomials over the
`O`-algebra `K`, of the monomials `z ^ β` of degree `n` in each of the `N` letters, with `k`
variables in each letter. -/
def monomialLattice : Submodule O (MvPolynomial (Fin k × ZMod N) K) :=
  Submodule.span O (Set.range fun β : Exponents N k n ↦ monomial (exponentOf β) (1 : K))

variable (N k n) in
/-- The lattice `H°` of divided powers: the `O`-span, in the polynomials over the `O`-algebra `K`,
of the `(n! ^ N / β!) z ^ β`, for the monomials `z ^ β` of degree `n` in each of the `N` letters,
with `k` variables in each letter. -/
def dividedPowerLattice : Submodule O (MvPolynomial (Fin k × ZMod N) K) :=
  Submodule.span O
    (Set.range fun β : Exponents N k n ↦ monomial (exponentOf β) (dividedPowerCoeff β : K))

/-- The span `H°` of the `(n! ^ N / β!) z ^ β` lies in the span `H` of the monomials `z ^ β`. -/
theorem dividedPowerLattice_le_monomialLattice :
    dividedPowerLattice N k n O K ≤ monomialLattice N k n O K := by
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun β ↦ ?_)
  have h_mem : monomial (exponentOf β) (1 : K) ∈ monomialLattice N k n O K :=
    Submodule.subset_span ⟨β, rfl⟩
  simpa [smul_monomial] using nsmul_mem h_mem (dividedPowerCoeff β)

/-- Over a domain of characteristic `0`, the `n`-th symmetric powers of a matrix `A` and of `Aᵀ` are
transposes of each other up to the multinomial coefficients of the exponents. -/
lemma symPowMatrix_mul_multinomial {σ O : Type} [Fintype σ] [DecidableEq σ] [CommRing O]
    [IsDomain O] [CharZero O] {n : ℕ} (A : Matrix σ σ O) (α β : Monomials σ n) :
    symPowMatrix n A α β * multinomial univ β.val =
      multinomial univ α.val * symPowMatrix n Aᵀ β α := by
  -- Multiply by `α! β!` and use `γ! * multinomial γ = n!` in degree `n`.
  let fact (γ : Monomials σ n) : ℕ := ∏ i : σ, (γ.val i)!
  have h_fact (γ : Monomials σ n) : (fact γ : O) * multinomial univ γ.val = n ! := by
    rw [← cast_mul, multinomial_spec, (mem_finsuppAntidiag.1 γ.property).left]
  have h_ne (γ : Monomials σ n) : (fact γ : O) ≠ 0 := cast_ne_zero.2 (by positivity)
  have h_adjoint : fact α * symPowMatrix n A α β = fact β * symPowMatrix n Aᵀ β α :=
    Average.prod_factorial_mul_coeff_linSubst A α.val β.val
  refine mul_left_cancel₀ (mul_ne_zero (h_ne α) (h_ne β)) ?_
  calc fact α * fact β * (symPowMatrix n A α β * multinomial univ β.val)
      = fact α * symPowMatrix n A α β * (fact β * multinomial univ β.val) := by ring
    _ = fact β * symPowMatrix n Aᵀ β α * (fact α * multinomial univ α.val) := by
        rw [h_adjoint, h_fact, h_fact]
    _ = fact α * fact β * (multinomial univ α.val * symPowMatrix n Aᵀ β α) := by ring

end Lattices

namespace FrobeniusCycle

section Edges
variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  (T : FrobeniusCycle N W O)

/-- A coefficient vector `v` lies in `T.translatesIn n τ I B` if and only if its translates by the
Levi subgroup of the labelling `τ` have their coefficients at the exponents in `B` in `I`. -/
lemma mem_translatesIn_iff {τ : Fin k → ℕ} {I : Ideal O} {B : Set (Exponents N k n)}
    {v : Exponents N k n → O} :
    v ∈ T.translatesIn n τ I B ↔ ∀ g ∈ levi W τ, ∀ β ∈ B, (T.letterRep n g *ᵥ v) β ∈ I :=
  Iff.rfl

/-- Let `v` be a coefficient vector whose translates `T.letterRep n g *ᵥ v`, for `g` in the Levi
subgroup of the labelling `τ`, have their coefficients at the exponents in `B` in the maximal ideal
of `O`. Then the translates of the reduction of `v`, for the Frobenius cycle pushed to the residue
field, have their coefficients at `B` in the zero ideal. -/
lemma residue_mem_translatesIn [IsLocalRing O] {τ : Fin k → ℕ} {B : Set (Exponents N k n)}
    {v : Exponents N k n → O} (hv : v ∈ T.translatesIn n τ (maximalIdeal O) B) :
    (fun β : Exponents N k n ↦ residue O (v β)) ∈
      (T.map (residue O)).translatesIn n τ (⊥ : Ideal (ResidueField O)) B := by
  rw [mem_translatesIn_iff] at hv ⊢
  intro g hg β hβ
  have h_residue : ((T.map (residue O)).letterRep n g *ᵥ fun α ↦ residue O (v α)) β =
      residue O ((T.letterRep n g *ᵥ v) β) := by simp [letterRep_map, mulVec, dotProduct]
  simpa only [h_residue, Submodule.mem_bot, residue_eq_zero_iff] using hv g hg β hβ

/-! ### Stability of the two lattices of forms -/

/-- Over an `O`-algebra `K`, the translate by `g ∈ GL_k(W)` of `c z ^ β`, with `c ∈ O`, has the
coefficient `ρ(g)_{αβ} c` at `z ^ α`, where `ρ = T.letterRep n`. -/
lemma polyAction_map_monomial {K : Type} [CommRing K] [Algebra O K] (g : GL (Fin k) W)
    (β : Exponents N k n) (c : O) :
    (T.map (algebraMap O K)).polyAction g (monomial (exponentOf β) (algebraMap O K c)) =
      ∑ α : Exponents N k n,
        monomial (exponentOf α) (algebraMap O K (T.letterRep n g α β * c)) := by
  have h_single : monomial (exponentOf β) (algebraMap O K c) =
      polyOfCoeffs (Pi.single β (algebraMap O K c)) := by
    simp [polyOfCoeffs, Pi.single_apply, apply_ite]
  rw [h_single, polyAction_polyOfCoeffs, letterRep_map]
  simp [polyOfCoeffs, Algebra.smul_def, mul_comm]

/-- The lattice `H`, the `O`-span of the monomials of degree `n` in each letter in the polynomials
over the `O`-algebra `K`, is stable under `GL_k(W)`. An element `g` acts by linear substitution,
through the image of `g` in even letters and of its inverse transpose in odd letters. -/
theorem polyAction_mem_monomialLattice {K : Type} [CommRing K] [Algebra O K] (g : GL (Fin k) W)
    {h : MvPolynomial (Fin k × ZMod N) K} (h_mem : h ∈ monomialLattice N k n O K) :
    (T.map (algebraMap O K)).polyAction g h ∈ monomialLattice N k n O K := by
  let act : MvPolynomial (Fin k × ZMod N) K →ₗ[O] MvPolynomial (Fin k × ZMod N) K :=
    ((T.map (algebraMap O K)).polyAction g).toLinearMap.restrictScalars O
  suffices h_le : monomialLattice N k n O K ≤ (monomialLattice N k n O K).comap act from
    h_le h_mem
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun β ↦ ?_)
  have h_act : act (monomial (exponentOf β) 1) =
      ∑ α : Exponents N k n, T.letterRep n g α β • monomial (exponentOf α) (1 : K) := by
    simpa [act, Algebra.smul_def, C_mul_monomial] using T.polyAction_map_monomial (K := K) g β 1
  rw [SetLike.mem_coe, Submodule.mem_comap, h_act]
  exact sum_mem fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

/-- Let `O` be a domain of characteristic `0`. The lattice `H°`, the `O`-span of the
`(n! ^ N / β!) z ^ β` in the polynomials over the `O`-algebra `K`, is stable under `GL_k(W)`. -/
theorem polyAction_mem_dividedPowerLattice [IsDomain O] [CharZero O] {K : Type} [CommRing K]
    [Algebra O K] (g : GL (Fin k) W) {h : MvPolynomial (Fin k × ZMod N) K}
    (h_mem : h ∈ dividedPowerLattice N k n O K) :
    (T.map (algebraMap O K)).polyAction g h ∈ dividedPowerLattice N k n O K := by
  -- In the basis of divided powers `g` acts by the transpose of the matrix `ρ'` built from the
  -- transposes of the matrices of the letters, which has entries in `O`.
  let act : MvPolynomial (Fin k × ZMod N) K →ₗ[O] MvPolynomial (Fin k × ZMod N) K :=
    ((T.map (algebraMap O K)).polyAction g).toLinearMap.restrictScalars O
  let ρ' : Matrix (Exponents N k n) (Exponents N k n) O :=
    kroneckerPi fun s : ZMod N ↦ symPowMatrix n (T.letterMatrix s g)ᵀ
  have h_entry (α β : Exponents N k n) :
      T.letterRep n g α β * dividedPowerCoeff β = dividedPowerCoeff α * ρ' β α := by
    simp only [letterRep_apply, ρ', kroneckerPi, of_apply, dividedPowerCoeff_eq_prod_multinomial,
      Nat.cast_prod, ← prod_mul_distrib, symPowMatrix_mul_multinomial]
  suffices h_le : dividedPowerLattice N k n O K ≤ (dividedPowerLattice N k n O K).comap act from
    h_le h_mem
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun β ↦ ?_)
  have h_act : act (monomial (exponentOf β) (dividedPowerCoeff β)) =
      ∑ α : Exponents N k n, ρ' β α • monomial (exponentOf α) (dividedPowerCoeff α : K) := by
    have h_expand : act (monomial (exponentOf β) (algebraMap O K (dividedPowerCoeff β))) =
        ∑ α : Exponents N k n,
          monomial (exponentOf α) (algebraMap O K (dividedPowerCoeff α * ρ' β α)) := by
      simp only [← h_entry]
      exact T.polyAction_map_monomial g β (dividedPowerCoeff β)
    simpa [Algebra.smul_def, C_mul_monomial, mul_comm] using h_expand
  rw [SetLike.mem_coe, Submodule.mem_comap, h_act]
  exact sum_mem fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

/-! ### One edge -/

/-- The matrix that takes coefficients in the monomials `z ^ β` to coefficients in the normalized
monomials `w ^ (-depth β) z ^ β`, which form a basis of the halfway lattice of the edge. It is
diagonal with entries `w ^ depth β`, where `depth β` is the degree of `z ^ β` in the deep
variables. The variable `b` of the letter `s`, with `b` counted from `0`, is deep if `s` is even
and `r ≤ b`, or `s` is odd and `b < r`. -/
def depthScaling (k n r : ℕ) : Matrix (Exponents N k n) (Exponents N k n) O :=
  diagonal fun β : Exponents N k n ↦ T.sqrtPrime ^ T.depth k n r β

/-- The normalized coefficient at `β`, namely the `β` entry of `T.depthScaling k n r *ᵥ h`, is
`T.sqrtPrime ^ T.depth k n r β` times the coefficient `h β`. -/
lemma depthScaling_mulVec_apply (r : ℕ) (h : Exponents N k n → O) (β : Exponents N k n) :
    (T.depthScaling k n r *ᵥ h) β = T.sqrtPrime ^ T.depth k n r β * h β := mulVec_diagonal _ h β

/-- The matrix `T.depthScaling k n r` scales the deep variables of each letter by `T.sqrtPrime`.
These are the variables where `T.deepIndicator r` is `1`. It is the Kronecker product over the
letters `s` of the `n`-th symmetric powers of the diagonal matrices with entry `T.sqrtPrime` at the
deep variables and `1` at the others. -/
lemma depthScaling_eq_kroneckerPi (r : ℕ) :
    T.depthScaling k n r = kroneckerPi fun s : ZMod N ↦
      symPowMatrix n (diagonal fun b : Fin k ↦ T.sqrtPrime ^ T.deepIndicator r (b, s)) :=
  T.diagonal_pow_depth T.sqrtPrime

/-- The stabilizer of the edge preserves its halfway lattice, spanned by the monomials
`w ^ (-depth β) z ^ β`. The diagonal matrix `Δ = T.depthScaling k n r` has entries `w ^ depth β`. If
`u` lies in the parahoric subgroup for the blocks of sizes `r` and `k - r`, which stabilizes the
edge, then `Δ ρ(u) = A Δ` for a matrix `A` over `O`. -/
lemma exists_depthScaling_mul_letterRep_eq {r : ℕ} {u : GL (Fin k) W}
    (hu : u ∈ parahoric W (twoBlock k r)) :
    ∃ A : Matrix (Exponents N k n) (Exponents N k n) O,
      T.depthScaling k n r * T.letterRep n u = A * T.depthScaling k n r := by
  -- The entries in a shallow row and a deep column are divisible by `p = w ^ 2`.
  have h_dvd (s : ZMod N) (i j : Fin k) : T.sqrtPrime ^ T.deepIndicator r (j, s) ∣
      T.sqrtPrime ^ T.deepIndicator r (i, s) * T.letterMatrix s u i j := by
    obtain hij | hij := le_or_gt (T.deepIndicator r (j, s)) (T.deepIndicator r (i, s))
    · exact (pow_dvd_pow T.sqrtPrime hij).mul_right _
    · -- The deep block is the second one for `s` even and the first one for `s` odd.
      have h_even (hs : T.isEven s = true) : twoBlock k r i < twoBlock k r j := by
        grind [deepIndicator, twoBlock]
      have h_odd (hs : T.isEven s = false) : twoBlock k r j < twoBlock k r i := by
        grind [deepIndicator, twoBlock]
      have hp : T.sqrtPrime ^ 2 ∣ T.letterMatrix s u i j := by
        rw [T.sqrtPrime_sq]
        exact T.p_dvd_letterMatrix_of_mem_parahoric s hu i j h_even h_odd
      exact ((pow_dvd_pow T.sqrtPrime (by grind [deepIndicator])).trans hp).mul_left _
  -- The quotients form the integral matrix `A s` of the letter `s`.
  choose A hA using fun s i j ↦ exists_eq_mul_left_of_dvd (h_dvd s i j)
  have h_letter (s : ZMod N) :
      (diagonal fun b : Fin k ↦ T.sqrtPrime ^ T.deepIndicator r (b, s)) * T.letterMatrix s u =
        of (A s) * diagonal fun b : Fin k ↦ T.sqrtPrime ^ T.deepIndicator r (b, s) :=
    Matrix.ext fun i j ↦ by rw [diagonal_mul, mul_diagonal, hA, of_apply]
  refine ⟨kroneckerPi fun s : ZMod N ↦ symPowMatrix n (of (A s)), ?_⟩
  simp only [depthScaling_eq_kroneckerPi, letterRep_apply, ← kroneckerPi_mul, ← map_mul, h_letter]

omit [NeZero N] in
/-- If `g` lies in the Levi subgroup of the labelling `τ`, then the matrix of `g` on the letter `s`,
the image of `g` or of its inverse transpose, vanishes at `(i, j)` when `τ i ≠ τ j`. -/
lemma letterMatrix_eq_zero_of_mem_levi {τ : Fin k → ℕ} {g : GL (Fin k) W} (hg : g ∈ levi W τ)
    (s : ZMod N) {i j : Fin k} (hij : τ i ≠ τ j) : T.letterMatrix s g i j = 0 := by
  have h_inv : g⁻¹ j i = 0 := inv_mem hg j i hij.symm
  rw [letterMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp only [transpose_apply, hg i j hij, h_inv, map_zero]

/-- The block diagonal subgroup preserves depth. Here `T` is a Frobenius cycle, with letters
`s ∈ ℤ/N`, alternately even and odd, and `w = T.sqrtPrime` a square root of its prime. The matrix
`T.letterRep n g` acts on the coefficient vectors of forms of degree `n` in each letter, in `k`
variables, by the image of `g` in even letters and of its inverse transpose in odd letters. Let
`g ∈ GL_k(W)` be block diagonal with blocks of sizes `r` and `k - r` (`levi W (twoBlock k r)`).
Then this matrix commutes with the diagonal matrix `T.depthScaling k n r`, whose entry at the
exponent `β` is `w ^ depth β`, where `depth β` is the degree in the variables of index `b ≥ r` in
even letters and `b < r` in odd letters. -/
lemma commute_depthScaling_letterRep {r : ℕ} {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r)) :
    Commute (T.depthScaling k n r) (T.letterRep n g) := by
  have h_letter (s : ZMod N) :
      (diagonal fun b : Fin k ↦ T.sqrtPrime ^ T.deepIndicator r (b, s)) * T.letterMatrix s g =
        T.letterMatrix s g * diagonal fun b : Fin k ↦ T.sqrtPrime ^ T.deepIndicator r (b, s) := by
    ext i j
    rw [diagonal_mul, mul_diagonal, mul_comm]
    by_cases hij : twoBlock k r i = twoBlock k r j
    · have h_depth : T.deepIndicator r (i, s) = T.deepIndicator r (j, s) := by
        grind [deepIndicator, twoBlock]
      rw [h_depth]
    · simp [T.letterMatrix_eq_zero_of_mem_levi hg s hij]
  simp only [commute_iff_eq, depthScaling_eq_kroneckerPi, letterRep_apply, ← kroneckerPi_mul,
    ← map_mul, h_letter]

/-- The forms that lie in the halfway lattices of all edges from the origin, in the normalized
coefficients `v` of one edge. The form is `w ^ (-m) h` for an integral form `h`; every edge from
the origin has an adapted basis in which it becomes a translate by some `g ∈ GL_k(W)`, and the
normalized coefficients of all these translates are integral. -/
def allEdgesForms (k n r : ℕ) : Submodule O (Exponents N k n → O) where
  carrier := {v : Exponents N k n → O | ∃ (m : ℕ) (h : Exponents N k n → O),
    T.sqrtPrime ^ m • v = T.depthScaling k n r *ᵥ h ∧
    ∀ (g : GL (Fin k) W) (β : Exponents N k n),
      T.sqrtPrime ^ m ∣ (T.depthScaling k n r *ᵥ T.letterRep n g *ᵥ h) β}
  add_mem' := by
    rintro v v' ⟨m, h, hv, h_dvd⟩ ⟨m', h', hv', h_dvd'⟩
    refine ⟨m + m', T.sqrtPrime ^ m' • h + T.sqrtPrime ^ m • h', ?_, fun g β ↦ ?_⟩
    · simp only [mulVec_add, mulVec_smul, ← hv, ← hv', pow_add]
      module
    · simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_add]
      exact dvd_add (by simpa [mul_comm] using mul_dvd_mul_left (T.sqrtPrime ^ m') (h_dvd g β))
        (mul_dvd_mul_left _ (h_dvd' g β))
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  smul_mem' := by
    rintro c v ⟨m, h, hv, h_dvd⟩
    refine ⟨m, c • h, ?_, fun g β ↦ ?_⟩
    · rw [mulVec_smul, ← hv, smul_comm]
    · simpa only [mulVec_smul, Pi.smul_apply, smul_eq_mul] using (h_dvd g β).mul_left c

/-- Integral forms lie in the halfway lattices of all edges from the origin: the normalized
coefficients of a form with coefficients `h` in `O` belong to `allEdgesForms`. -/
lemma depthScaling_mulVec_mem_allEdgesForms (r : ℕ) (h : Exponents N k n → O) :
    T.depthScaling k n r *ᵥ h ∈ T.allEdgesForms k n r :=
  ⟨0, h, by simp, by simp⟩

/-! ### Duality -/

/-- The number `c₀ = k² log_p q`, where `q = p ^ (T.frobExp * N)` is the size of the residue field
of `W`. Here `T.frobExp` is the exponent of the power `P = p ^ T.frobExp` that links consecutive
letters: the ring map of the letter `s + 1` is the `P`-th power of that of `s` modulo `p`. A
multinomial coefficient of degree less than `q` with at most `k²` parts has `p`-adic valuation at
most `c₀`. -/
def multinomialExponent (k : ℕ) : ℕ := k ^ 2 * (T.frobExp * N)

/-- The weights `b` define a pairing `⟨h, h'⟩ = ∑_β h'_β b_β h_β` on coefficient vectors for which
the matrices `ρ(g) = T.letterRep n g` and `ρ(gᵀ)` are adjoint, and the vector `b'` inverts `b` up to
the factor `p ^ (N c₀)`, where `c₀ = T.multinomialExponent k`. It is used as the pairing, in
normalized coefficients, of the halfway lattices of an edge and of the edge of dual lattices. -/
structure IsEdgePairing (b b' : Exponents N k n → O) : Prop where
  /-- The adjoint of `ρ(g)` is `ρ(gᵀ)`: entry by entry, `diag(b) ρ(gᵀ) = ρ(g)ᵀ diag(b)`. -/
  adjoint : ∀ (g : GL (Fin k) W) (α β : Exponents N k n),
    b β * T.letterRep n (transposeGL g) β α = b α * T.letterRep n g α β
  /-- The pairing is perfect up to `p ^ (N c₀)`. -/
  mul_eq_pow : ∀ β : Exponents N k n, b β * b' β = (T.p : O) ^ (N * T.multinomialExponent k)

/-- Let `⟨h, h'⟩ = ∑_β h'_β b_β h_β`, where the weights `b` satisfy `diag(b) ρ(gᵀ) = ρ(g)ᵀ diag(b)`
for `ρ = T.letterRep n`. Then translation by `g` is adjoint to translation by the transpose of `g`:
`⟨ρ(g) h, h'⟩ = ⟨h, ρ(gᵀ) h'⟩`. -/
lemma IsEdgePairing.dotProduct_letterRep_mulVec {T : FrobeniusCycle N W O}
    {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') (g : GL (Fin k) W)
    (h h' : Exponents N k n → O) :
    h' ⬝ᵥ (b * T.letterRep n g *ᵥ h) = (T.letterRep n (transposeGL g) *ᵥ h') ⬝ᵥ (b * h) := by
  have h_diag (v : Exponents N k n → O) : b * v = diagonal b *ᵥ v :=
    funext fun β ↦ (mulVec_diagonal b v β).symm
  have h_adj : diagonal b * T.letterRep n g = (T.letterRep n (transposeGL g))ᵀ * diagonal b :=
    Matrix.ext fun α β ↦ by rw [diagonal_mul, mul_diagonal, transpose_apply, ← hb.adjoint, mul_comm]
  rw [h_diag, h_diag, mulVec_mulVec, h_adj, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- The pairing `⟨h, h'⟩ = ∑_β h'_β b_β h_β` is perfect up to `p ^ (N c₀)`, where
`c₀ = T.multinomialExponent k` and `b_β b'_β = p ^ (N c₀)` for all `β`: every linear form
`h' ↦ h' ⬝ᵥ η`, times `p ^ (N c₀)`, is the pairing with the vector `h = b' * η`. -/
lemma IsEdgePairing.pairing_mul_eq_pow_mul_dotProduct {T : FrobeniusCycle N W O}
    {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') (η h' : Exponents N k n → O) :
    h' ⬝ᵥ (b * (b' * η)) = (T.p : O) ^ (N * T.multinomialExponent k) * h' ⬝ᵥ η := by
  have h_mul : b * (b' * η) = (T.p : O) ^ (N * T.multinomialExponent k) • η :=
    funext fun β ↦ by simp [← mul_assoc, hb.mul_eq_pow]
  simp [h_mul]

/-- For a Frobenius cycle `T` over a valuation domain `O` of characteristic zero, a pairing of an
edge with the edge of dual lattices exists if `p = T.p` is not a unit in `O` and the degree `n` in
each letter is less than `q = T.q`, the number of elements of the residue field of `W`. -/
lemma exists_isEdgePairing [IsDomain O] [ValuationRing O] [CharZero O] (hp : ¬IsUnit (T.p : O))
    (hn : n < T.q) : ∃ b b' : Exponents N k n → O, T.IsEdgePairing b b' := by
  -- In one letter, `b₀ γ` is `p ^ (k log_p q)` divided by a multinomial coefficient, and with these
  -- weights the substitutions by a matrix and by its transpose are adjoint.
  obtain ⟨b₀, hb₀_mul, hb₀_adj⟩ :=
    Average.exists_isAdjointWeight (Fin k) T.prime hp (T.frobExp * N)
  -- The factor `u` raises the exponent `k log_p q` to `c₀ = k² log_p q`.
  let u : O := (T.p : O) ^ ((k - 1) * k * (T.frobExp * N))
  refine ⟨fun β ↦ ∏ s, u * b₀ (β s).val, fun β ↦ ∏ s, ((β s).val.multinomial : O),
    fun g α β ↦ ?_, fun β ↦ ?_⟩
  · have h_transpose (s : ZMod N) : T.letterMatrix s (transposeGL g) = (T.letterMatrix s g)ᵀ := by
      -- The simp lemma `coe_units_inv` would hide that the inverse is one in `GL`.
      by_cases h_even : T.isEven s <;>
        simp [letterMatrix_apply, h_even, transposeGL, transpose_map, -coe_units_inv]
    simp only [letterRep_apply, kroneckerPi, of_apply, ← prod_mul_distrib, h_transpose]
    refine prod_congr rfl fun s _ ↦ ?_
    have h_adj : b₀ (β s).val * symPowMatrix n (T.letterMatrix s g)ᵀ (β s) (α s) =
        b₀ (α s).val * symPowMatrix n (T.letterMatrix s g) (α s) (β s) := by
      simpa [symPowMatrix, mul_comm] using
        (hb₀_adj (T.letterMatrix s g) (α s).val (β s).val).symm
    rw [mul_assoc, h_adj, mul_assoc]
  · have h_exponent : (k - 1) * k * (T.frobExp * N) + k * (T.frobExp * N) =
        T.multinomialExponent k := by
      rw [multinomialExponent, ← add_mul, Nat.sub_one_mul, Nat.sub_add_cancel k.le_mul_self, sq]
    have h_letter (s : ZMod N) :
        u * b₀ (β s).val * (β s).val.multinomial = (T.p : O) ^ T.multinomialExponent k := by
      rw [mul_assoc, mul_comm (b₀ _), ← hb₀_mul _ (by rwa [Monomials.degree_eq, pow_mul]),
        Fintype.card_fin, ← pow_add, h_exponent]
    simp only [← prod_mul_distrib, h_letter, prod_const, card_univ, ZMod.card, ← pow_mul,
      mul_comm N]

/-! ### Functions on edges -/

section Global

variable {X E : Type*} [Fintype X] [DecidableEq X]

/-- The map from the integral functions on the set `X` of origins to the functions on the set `E`
of edges. The edge `e` has the origin `src e`, and `g e` passes to a basis adapted to `e`. The
value at `e` is the vector of normalized coefficients of the translate by `g e` of the value at
`src e`. -/
def edgeRestriction (n r : ℕ) (src : E → X) (g : E → GL (Fin k) W) :
    Matrix (E × Exponents N k n) (X × Exponents N k n) O :=
  of fun (x : E × Exponents N k n) (y : X × Exponents N k n) ↦
    if src x.1 = y.1 then (T.depthScaling k n r * T.letterRep n (g x.1)) x.2 y.2 else 0

/-- The functions `ψ` on edges, with values in the halfway lattices, that depend only on the origin:
some `sqrtPrime ^ m • ψ` is the image under `edgeRestriction` of an integral function `φ` on
origins. -/
def originFunctions (n r : ℕ) (src : E → X) (g : E → GL (Fin k) W) :
    Submodule O (E × Exponents N k n → O) where
  carrier := {ψ : E × Exponents N k n → O | ∃ (m : ℕ) (φ : X × Exponents N k n → O),
    T.sqrtPrime ^ m • ψ = T.edgeRestriction n r src g *ᵥ φ}
  add_mem' := by
    rintro ψ ψ' ⟨m, φ, hψ⟩ ⟨m', φ', hψ'⟩
    refine ⟨m + m', T.sqrtPrime ^ m' • φ + T.sqrtPrime ^ m • φ', ?_⟩
    rw [mulVec_add, mulVec_smul, mulVec_smul, ← hψ, ← hψ', pow_add]
    module
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c ψ ⟨m, φ, hψ⟩
    exact ⟨m, c • φ, by rw [mulVec_smul, ← hψ, smul_comm]⟩

/-- The value at `(e, β)` of `T.edgeRestriction n r src g *ᵥ φ` is the `β` entry of `Δ ρ(g e)`
applied to `α ↦ φ (src e, α)`, where `Δ = T.depthScaling k n r` and `ρ = T.letterRep n`. So it is
the translate by `g e` of the value of `φ` at the origin `src e` of the edge `e`, with coefficients
rescaled by powers of `T.sqrtPrime`. -/
lemma edgeRestriction_mulVec_apply {r : ℕ} {src : E → X} {g : E → GL (Fin k) W}
    (φ : X × Exponents N k n → O) (e : E) (β : Exponents N k n) :
    (T.edgeRestriction n r src g *ᵥ φ) (e, β) =
      (T.depthScaling k n r *ᵥ T.letterRep n (g e) *ᵥ
        fun α : Exponents N k n ↦ φ (src e, α)) β := by
  rw [mulVec_mulVec]
  simp [edgeRestriction, mulVec, dotProduct, sum_prod_type]

omit [Fintype X] in
/-- The transpose of `edgeRestriction`: its value on `ψ` at the origin `x` is the sum over the edges
`e` from `x` of `(Δ ρ(g e))ᵀ ψ(e)`, where `Δ = T.depthScaling k n r` and `ρ = T.letterRep n`. -/
lemma transpose_edgeRestriction_mulVec [Fintype E] {r : ℕ} {src : E → X} {g : E → GL (Fin k) W}
    (ψ : E × Exponents N k n → O) (x : X) (α : Exponents N k n) :
    ((T.edgeRestriction n r src g)ᵀ *ᵥ ψ) (x, α) = ∑ e : E with src e = x,
      ((T.depthScaling k n r * T.letterRep n (g e))ᵀ *ᵥ
        fun β : Exponents N k n ↦ ψ (e, β)) α := by
  simp [edgeRestriction, mulVec, dotProduct, Fintype.sum_prod_type, sum_filter, -transpose_mul]

/-- From edges to all bases. Let the edge `e : E` have the origin `src e : X` and a change of basis
`g e ∈ GL_k(W)`. With `ρ = T.letterRep n` and the diagonal matrix `Δ = T.depthScaling k n r`, which
multiplies the coefficient at `β` by `T.sqrtPrime ^ depth β`, the restriction
`T.edgeRestriction n r src g` sends `φ` to the function with value `Δ ρ(g e) φ(src e)` at `e`.
Suppose that every edge from every origin occurs: each pair of a point of `X` and a left coset of
the parahoric subgroup for the blocks of sizes `r` and `k - r` (`ParahoricCosets`) is
`(src e, (g e)⁻¹)` for some `e`. If `z` divides every coefficient of the restriction of `φ`, then it
divides those of `Δ ρ(γ) φ(y)` for all `y ∈ X` and `γ ∈ GL_k(W)`. -/
lemma dvd_depthScaling_mulVec_of_dvd_edgeRestriction {r : ℕ} {src : E → X} {g : E → GL (Fin k) W}
    (h_surj : Surjective fun e : E ↦ ((src e, ↑(g e)⁻¹) : X × ParahoricCosets W k r))
    {z : O} {φ : X × Exponents N k n → O}
    (hz : ∀ x : E × Exponents N k n, z ∣ (T.edgeRestriction n r src g *ᵥ φ) x) (y : X)
    (γ : GL (Fin k) W) (β : Exponents N k n) :
    z ∣ (T.depthScaling k n r *ᵥ T.letterRep n γ *ᵥ fun α : Exponents N k n ↦ φ (y, α)) β := by
  -- Write `γ = u * g e` with `u` parahoric and `src e = y`.
  obtain ⟨e, rfl, he⟩ : ∃ e : E, src e = y ∧ g e * γ⁻¹ ∈ parahoric W (twoBlock k r) := by
    simpa [QuotientGroup.eq] using h_surj (y, ↑γ⁻¹)
  have hu : γ * (g e)⁻¹ ∈ parahoric W (twoBlock k r) := by simpa using inv_mem he
  obtain ⟨A, hA : T.depthScaling k n r * T.letterRep n (γ * (g e)⁻¹) = A * T.depthScaling k n r⟩ :=
    T.exists_depthScaling_mul_letterRep_eq hu
  have h_translate : T.depthScaling k n r * T.letterRep n γ =
      A * (T.depthScaling k n r * T.letterRep n (g e)) := by
    rw [← mul_assoc, ← hA, mul_assoc, ← map_mul, inv_mul_cancel_right]
  rw [mulVec_mulVec, h_translate, ← mulVec_mulVec, ← mulVec_mulVec]
  refine dvd_sum fun α _ ↦ Dvd.dvd.mul_left ?_ _
  simpa only [edgeRestriction_mulVec_apply] using hz (e, α)

/-- Let `ψ` be in `T.originFunctions n r src g`: for some `m`, the multiple `w ^ m • ψ` is the
restriction to edges (`edgeRestriction`) of a function `φ` on the origins with values in `O`, where
`w = T.sqrtPrime` and the value of the restriction at the edge `e` is `Δ ρ(g e) φ(src e)`, for
`Δ = T.depthScaling k n r` and `ρ = T.letterRep n`. Suppose that every edge from every origin
occurs: each pair of a point of `X` and a left coset of the parahoric subgroup is
`(src e, (g e)⁻¹)` for some `e`. Then each value `v = ψ(e)` lies in the halfway lattices of all
edges (`allEdgesForms`): for some `m` and some `h` with `w ^ m • v = Δ h`, the power `w ^ m`
divides all coefficients of `Δ ρ(γ) h` for every `γ ∈ GL_k(W)`. -/
lemma apply_mem_allEdgesForms {r : ℕ} {src : E → X} {g : E → GL (Fin k) W}
    (h_surj : Surjective fun e : E ↦ ((src e, ↑(g e)⁻¹) : X × ParahoricCosets W k r))
    {ψ : E × Exponents N k n → O} (hψ : ψ ∈ T.originFunctions n r src g) (e : E) :
    (fun β : Exponents N k n ↦ ψ (e, β)) ∈ T.allEdgesForms k n r := by
  obtain ⟨m, φ, hφ : T.sqrtPrime ^ m • ψ = T.edgeRestriction n r src g *ᵥ φ⟩ := hψ
  refine ⟨m, T.letterRep n (g e) *ᵥ fun α : Exponents N k n ↦ φ (src e, α), ?_, fun γ β ↦ ?_⟩
  · exact funext fun β ↦ by simp [← edgeRestriction_mulVec_apply, ← hφ]
  · rw [mulVec_mulVec _ (T.letterRep n γ), ← map_mul]
    exact T.dvd_depthScaling_mulVec_of_dvd_edgeRestriction h_surj (fun x ↦ by simp [← hφ])
      (src e) (γ * g e) β

/-- If `z` divides `c` times every entry of one column of an invertible matrix, it divides `c`. -/
lemma dvd_of_forall_dvd_mul_inv_apply {I : Type*} [Fintype I] [DecidableEq I] (P : GL I O)
    {z c : O} {i : I} (h_col : ∀ j : I, z ∣ c * P⁻¹.val j i) : z ∣ c := by
  have h_diag : ∑ j : I, P.val i j * (c * P⁻¹.val j i) = c := by
    simp only [mul_left_comm, ← mul_sum, ← Matrix.mul_apply, P.mul_inv, one_apply_eq, mul_one]
  rw [← h_diag]
  exact dvd_sum fun j _ ↦ (h_col j).mul_left _

/-- The integral functions on origins have small colength in the functions on edges that depend only
on the origin. Here `O` is a valuation domain and `T` is a Frobenius cycle from the local ring `W`
to `O`. `w = T.sqrtPrime` squares to the prime `T.p`. The edge `e : E` has the origin `src e : X`
and a change of basis `g e ∈ GL_k(W)`. The matrix `T.edgeRestriction n r src g` sends a function `φ`
on origins to `e ↦ Δ ρ(g e) φ(src e)`. Here `ρ = T.letterRep n`, and `Δ` multiplies the coefficient
at `β` by `w ^ depth β`. `T.originFunctions n r src g` consists of the `ψ` with some `w ^ m • ψ` in
the image of this matrix.

Suppose that every edge from every origin occurs. That is, each pair of a point of `X` and a left
coset in `ParahoricCosets W k r` is `(src e, (g e)⁻¹)` for some `e`. Suppose also that all depths
are at most `x`. Then there are matrices `Q` and `R` with `R * Q = 1`, such that `Q *ᵥ φ` lies in
`originFunctions` for every `φ`. Moreover `Q * d = edgeRestriction` for a `d` whose determinant
divides `w ^ l`. Here `l` is `|X|` times the sum over `1 ≤ δ ≤ x` of the dimensions of the spaces
`deepForms`. These are the forms over the residue field of `O` all of whose translates have only
monomials of depth at least `δ`. -/
lemma exists_originFunctions_factorization_det_dvd [Fintype E] [DecidableEq E] {r : ℕ} {src : E → X}
    {g : E → GL (Fin k) W} [IsDomain O] [ValuationRing O]
    (h_surj : Surjective fun e : E ↦ ((src e, ↑(g e)⁻¹) : X × ParahoricCosets W k r))
    {x : ℕ} (h_depth : ∀ β : Exponents N k n, T.depth k n r β ≤ x) :
    ∃ (Q : Matrix (E × Exponents N k n) (X × Exponents N k n) O)
      (R : Matrix (X × Exponents N k n) (E × Exponents N k n) O)
      (d : Matrix (X × Exponents N k n) (X × Exponents N k n) O),
      (∀ φ : X × Exponents N k n → O, Q *ᵥ φ ∈ T.originFunctions n r src g) ∧
      R * Q = 1 ∧
      Q * d = T.edgeRestriction n r src g ∧
      d.det ∣ T.sqrtPrime ^ (Fintype.card X * ∑ δ ∈ range x,
        finrank (ResidueField O) ((T.map (residue O)).deepForms k n r (δ + 1))) := by
  classical
  -- Elementary divisors: `J * P⁻¹ = Q * diagonal t` for the inclusion `J`.
  set J : Matrix (E × Exponents N k n) (X × Exponents N k n) O := T.edgeRestriction n r src g
  let ι : X × Exponents N k n ↪ E × Exponents N k n :=
    .ofSurjective _ ((Prod.fst_surjective.comp h_surj).prodMap surjective_id)
  obtain ⟨Q, R, P, t, hRQ : R * Q = 1, hJP : J * P⁻¹.val = Q * diagonal t⟩ :=
    exists_mul_inv_eq_mul_diagonal ι J
  -- So `t i` divides the normalized coefficients of all translates of column `i` of `P⁻¹`.
  have ht_dvd (i : X × Exponents N k n) (y : X) (γ : GL (Fin k) W) (β : Exponents N k n) :
      t i ∣ T.sqrtPrime ^ T.depth k n r β * (T.letterRep n γ *ᵥ fun α ↦ P⁻¹.val (y, α) i) β := by
    rw [← depthScaling_mulVec_apply]
    refine T.dvd_depthScaling_mulVec_of_dvd_edgeRestriction (φ := P⁻¹.val.col i) h_surj
      (fun e ↦ ?_) y γ β
    change t i ∣ (J * P⁻¹.val) e i
    simp [hJP, -coe_units_inv]
  -- With `γ = 1`, it divides `w ^ x` times a column of an invertible matrix, hence `w ^ x`.
  have ht_pow (i : X × Exponents N k n) : t i ∣ T.sqrtPrime ^ x := by
    refine dvd_of_forall_dvd_mul_inv_apply P (i := i) fun ⟨y, β⟩ ↦ ?_
    have h_mul : t i ∣ T.sqrtPrime ^ T.depth k n r β * P⁻¹.val (y, β) i := by
      simpa using ht_dvd i y 1 β
    exact h_mul.trans (mul_dvd_mul_right (pow_dvd_pow T.sqrtPrime (h_depth β)) _)
  refine ⟨Q, R, diagonal t * P.val, fun φ ↦ ?_, hRQ, ?_, ?_⟩
  · -- With `w ^ x = t i * t' i`, the vector `w ^ x • Q φ` is a value of `J`.
    choose t' ht' using (ht_pow : ∀ i : X × Exponents N k n, ∃ c : O, T.sqrtPrime ^ x = t i * c)
    have h_scalar : diagonal t *ᵥ diagonal t' *ᵥ φ = T.sqrtPrime ^ x • φ :=
      funext fun i ↦ by simp [mulVec_diagonal, ← mul_assoc, ← ht']
    exact ⟨x, P⁻¹.val *ᵥ diagonal t' *ᵥ φ,
      by rw [mulVec_mulVec, hJP, ← mulVec_mulVec, h_scalar, mulVec_smul]⟩
  · rw [← Matrix.mul_assoc, ← hJP, Matrix.mul_assoc, P.inv_mul, Matrix.mul_one]
  -- If `t j` does not divide `w ^ δ`, column `j` has only depths above `δ` modulo `𝔪_O`.
  have h_deep (δ : ℕ) (j : X × Exponents N k n) (hj : ¬t j ∣ T.sqrtPrime ^ δ) (y : X) :
      (fun α ↦ P⁻¹.val (y, α) j) ∈
        T.translatesIn n 0 (maximalIdeal O) {β | T.depth k n r β < δ + 1} := by
    intro γ _ β hβ
    refine (mem_maximalIdeal _).2 fun h_unit ↦ hj ?_
    exact (h_unit.dvd_mul_right.1 (ht_dvd j y γ β)).trans
      (pow_dvd_pow T.sqrtPrime (Nat.le_of_lt_succ hβ))
  -- The columns of `P⁻¹` are independent modulo `𝔪_O`, which bounds the number of these `j`.
  have h_card (δ : ℕ) : #{i : X × Exponents N k n | ¬t i ∣ T.sqrtPrime ^ δ} ≤ Fintype.card X *
      finrank (ResidueField O) ((T.map (residue O)).deepForms k n r (δ + 1)) :=
    card_le_mul_finrank_of_dual_rows P⁻¹.val P.val (fun j _ i ↦ by rw [P.mul_inv, Matrix.one_apply])
      fun j hj y ↦ T.residue_mem_translatesIn (h_deep δ j (mem_filter.1 hj).2 y)
  rw [det_mul, det_diagonal, (isUnits_det_units P).mul_right_dvd, mul_sum]
  exact (prod_dvd_pow_sum_card ht_pow).trans
    (pow_dvd_pow T.sqrtPrime (sum_le_sum fun δ _ ↦ h_card δ))

/-- Let the edge `e : E` have the origin `src e : X` and a change of basis `g e ∈ GL_k(W)`. Let
`T.edgeRestriction n r src g` be the matrix that sends a function `φ` on origins to
`e ↦ Δ ρ(g e) φ(src e)`, for `ρ = T.letterRep n` and `Δ = T.depthScaling k n r`, and let
`T.originFunctions n r src g` be the module of the `ψ` with `T.sqrtPrime ^ m • ψ` in its image for
some `m`. If `O` is a domain of characteristic zero, `Q` has a left inverse `R` and this matrix
factors as `Q * d`, then `Q R` fixes every such `ψ`. -/
lemma mulVec_mulVec_eq_self_of_mem_originFunctions [Fintype E] {r : ℕ} {src : E → X}
    {g : E → GL (Fin k) W} [IsDomain O] [CharZero O]
    {Q : Matrix (E × Exponents N k n) (X × Exponents N k n) O}
    {R : Matrix (X × Exponents N k n) (E × Exponents N k n) O}
    {d : Matrix (X × Exponents N k n) (X × Exponents N k n) O} (hRQ : R * Q = 1)
    (hQd : Q * d = T.edgeRestriction n r src g) {ψ : E × Exponents N k n → O}
    (hψ : ψ ∈ T.originFunctions n r src g) :
    Q *ᵥ R *ᵥ ψ = ψ := by
  obtain ⟨m, φ, hφ : T.sqrtPrime ^ m • ψ = T.edgeRestriction n r src g *ᵥ φ⟩ := hψ
  refine smul_right_injective _ (pow_ne_zero m T.sqrtPrime_ne_zero)
    (?_ : T.sqrtPrime ^ m • Q *ᵥ R *ᵥ ψ = T.sqrtPrime ^ m • ψ)
  -- Both sides become `Q (d φ)`, as `R Q = 1`.
  rw [← mulVec_smul, ← mulVec_smul, hφ, ← hQd, ← mulVec_mulVec, mulVec_mulVec _ R, hRQ, one_mulVec]

end Global

end Edges

/-! ### Large defect -/

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
variable (T : FrobeniusCycle N W O) [IsDomain O] [CharZero O]
variable {a r : Fin k}

/-- A large defect forces a divisible coefficient. Let `O` be a domain of characteristic zero, `T` a
Frobenius cycle and `w = T.sqrtPrime`, so `w ^ 2 = p`. Let `a < r` be indices of variables, so `a`
is in the first and `r` in the second of the blocks `b < r`, `b ≥ r`. In a letter `s` let
`(u_s, ū_s)` be `(r, a)` if `s` is even and `(a, r)` if it is odd. The defect of `β` at the letter
`i`, which is its weight for `T.defectWeight i a r`, is `β_i(u_i) + ∑_s P ^ ((s - i) mod N)
(β_s(u_s) - β_s(ū_s)) / (q - 1)`, for `P = p ^ T.frobExp` and `q = P ^ N`.

If `w ^ m` divides `w ^ depth β * (ρ(g) F) β` for all `g` and `β`, where `ρ = T.letterRep n`, then
`w ^ (m + j)` divides it at the exponents `β` of defect at least `3 j`. -/
lemma pow_add_dvd_of_le_defect {m j : ℕ} (i : ZMod N) (ha : a < r) {F : Exponents N k n → O}
    (hF : ∀ (g : GL (Fin k) W) (β : Exponents N k n),
      T.sqrtPrime ^ m ∣ T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β)
    {β : Exponents N k n} {g : GL (Fin k) W}
    (hβ : 3 * j ≤ (exponentOf β).weight (T.defectWeight i a r)) :
    T.sqrtPrime ^ (m + j) ∣ T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β := by
  -- The depth rises by `1` along the root `(a, r)` in each letter.
  have h_depth (δ : Exponents N k n) : (exponentOf δ).weight (fun x : Fin k × ZMod N ↦
      (T.deepIndicator r x : ℝ)) = T.depth k n r δ := by simp [depth, Finsupp.weight_eq_sum]
  have h_step (s : ZMod N) :
      (T.deepIndicator r (T.rootVar a r s) : ℝ) - T.deepIndicator r (T.rootVar r a s) = 1 := by
    by_cases h_even : T.isEven s <;> simp [deepIndicator, rootVar, h_even, ha]
  have h_translates (γ : GL (Fin k) W) (_ : γ ∈ rootSL W a r) :
      T.polyAction γ (polyOfCoeffs (T.letterRep n g *ᵥ F)) ∈
        gaussFiltration (adicFiltration T.sqrtPrime)
          (fun x : Fin k × ZMod N ↦ (T.deepIndicator r x : ℝ)) m := by
    rw [polyAction_polyOfCoeffs, mulVec_mulVec, ← map_mul, polyOfCoeffs, LinearMap.sum_apply]
    refine _root_.sum_mem fun δ _ ↦ monomial_mem_gaussFiltration ?_
    change T.sqrtPrime ^ ⌈m - (exponentOf δ).weight fun x ↦ (T.deepIndicator r x : ℝ)⌉₊ ∣ _
    rw [h_depth, Nat.ceil_sub_natCast, Nat.ceil_natCast]
    exact pow_sub_dvd_of_pow_dvd_pow_mul T.sqrtPrime_ne_zero (hF (γ * g) δ)
  -- Hence the depth may be lowered by a third of the defect.
  set defect : ℝ := (exponentOf β).weight (T.defectWeight i a r) with h_defect
  have h_gain : T.sqrtPrime ^ ⌈m - (T.depth k n r β - defect / 3)⌉₊ ∣ (T.letterRep n g *ᵥ F) β := by
    simpa [h_defect, weight_sub_defectWeight_div_three, h_depth, polyOfCoeffs, coeff_sum] using
      T.mem_gaussFiltration_sub_defect_div_three i ha.ne h_step h_translates (exponentOf β)
  have h_exponent : m + j ≤ T.depth k n r β + ⌈m - (T.depth k n r β - defect / 3)⌉₊ := by
    rify
    linarith [Nat.le_ceil (m - (T.depth k n r β - defect / 3))]
  exact (pow_dvd_pow T.sqrtPrime h_exponent).trans
    (by simpa only [pow_add] using mul_dvd_mul_left _ h_gain)

/-- Let `O` be a domain of characteristic zero, `w = T.sqrtPrime` the square root of the prime of
the Frobenius cycle `T`, and `a < r` indices of variables, one in each of the blocks `b < r`,
`b ≥ r`. Let `v` lie in `T.allEdgesForms k n r`: for some `m` and some `h` with `w ^ m • v = Δ h`,
the power `w ^ m` divides all coefficients of `Δ ρ(γ) h` for every `γ ∈ GL_k(W)`. Here
`ρ = T.letterRep n` and `Δ = T.depthScaling k n r` multiplies the coefficient at `β` by
`w ^ depth β`. Let `g` be block diagonal (`levi`). If `β` has defect at least `3 j` at the letter
`i`, that is, `β_i(u_i) + ∑_s P ^ ((s - i) mod N) (β_s(u_s) - β_s(ū_s)) / (q - 1) ≥ 3 j` with
`(u_s, ū_s)` equal to `(r, a)` for even and `(a, r)` for odd `s` (`T.defectWeight i a r`;
`P = p ^ T.frobExp`, `q = P ^ N`), then `w ^ j` divides the coefficient at `β` of `ρ(g) v`. -/
lemma pow_dvd_letterRep_mulVec_of_mem_allEdgesForms (ha : a < r) {v : Exponents N k n → O}
    (hv : v ∈ T.allEdgesForms k n r) {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r)) {j : ℕ}
    {i : ZMod N} {β : Exponents N k n}
    (hβ : 3 * j ≤ (exponentOf β).weight (T.defectWeight i a r)) :
    T.sqrtPrime ^ j ∣ (T.letterRep n g *ᵥ v) β := by
  obtain ⟨m, F, hvF : T.sqrtPrime ^ m • v = T.depthScaling k n r *ᵥ F, h_dvd⟩ := hv
  have h_normalized (γ : GL (Fin k) W) (δ : Exponents N k n) :
      T.sqrtPrime ^ m ∣ T.sqrtPrime ^ T.depth k n r δ * (T.letterRep n γ *ᵥ F) δ := by
    simpa only [depthScaling_mulVec_apply] using h_dvd γ δ
  have h_translate : T.sqrtPrime ^ m * (T.letterRep n g *ᵥ v) β =
      T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β :=
    calc T.sqrtPrime ^ m * (T.letterRep n g *ᵥ v) β
      _ = (T.letterRep n g *ᵥ T.depthScaling k n r *ᵥ F) β := by simp [← hvF, mulVec_smul]
      _ = T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β := by
          rw [mulVec_mulVec, ← (T.commute_depthScaling_letterRep hg).eq, ← mulVec_mulVec,
            depthScaling_mulVec_apply]
  rw [← mul_dvd_mul_iff_left (pow_ne_zero m T.sqrtPrime_ne_zero), ← pow_add, h_translate]
  exact T.pow_add_dvd_of_le_defect i ha h_normalized hβ

/-- Let `O` be a domain of characteristic zero. The forms in the halfway lattices of all edges
(`allEdgesForms`) satisfy the conditions on an edge (`defectConditions`): their block diagonal
translates have, modulo `sqrtPrime ^ c`, no term of defect above `3 c*` along the root `(a, r)`,
where `c* = 3 k c` is `defectThreshold k c` and `a < r` are indices, one in each block. -/
lemma allEdgesForms_le_defectConditions (ha : a < r) (c : ℕ) :
    T.allEdgesForms k n r ≤ T.defectConditions n a r (span {T.sqrtPrime ^ c})
      (3 * defectThreshold k c) := by
  rintro v hv g hg β ⟨i, h_defect :
    (3 * defectThreshold k c : ℝ) < (exponentOf β).weight (T.defectWeight i a r)⟩
  have h_le : (3 * c : ℝ) ≤ defectThreshold k c := mod_cast three_mul_le_defectThreshold a.pos c
  exact mem_span_singleton.2
    (T.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms ha hv hg (j := c) (by linarith))

/-- Let `O` be a domain of characteristic zero, `w = T.sqrtPrime` (so `w ^ 2 = p`) and
`ρ = T.letterRep n`. Let `(b, b')` be an edge pairing: `ρ(g)` and `ρ(gᵀ)` are adjoint for
`∑_β h'_β b_β h_β`, and `b_β b'_β` is a fixed power of `p` (`IsEdgePairing`). Let `v` lie in
`T.allEdgesForms k n r`: for some `m` and some `h` with `w ^ m • v = Δ h`, the power `w ^ m` divides
all coefficients of `Δ ρ(γ) h` for every `γ`, where `Δ = T.depthScaling k n r`. Let `a < r` be
indices of variables, one in each of the blocks `b < r`, `b ≥ r`, let `g` be block diagonal, and let
`β` have defect above `c* = 3 k c` (`defectThreshold k c`) at the letter `i`. This defect, the
weight for `T.defectWeight i a r`, is `β_i(u_i) + ∑_s P ^ ((s - i) mod N) (β_s(u_s) -
β_s(ū_s)) / (q - 1)`, with `(u_s, ū_s) = (r, a)` for even and `(a, r)` for odd `s`,
`P = p ^ T.frobExp`, `q = P ^ N`. Then `w ^ c` divides the pairing, by the weights `b`, of `v` with
the image under `ρ(g)` of the unit vector at `β`. -/
lemma IsEdgePairing.pow_dvd_pairing_letterRep {b b' : Exponents N k n → O}
    (hb : T.IsEdgePairing b b') (ha : a < r) {v : Exponents N k n → O}
    (hv : v ∈ T.allEdgesForms k n r) {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r)) {c : ℕ}
    {i : ZMod N} {β : Exponents N k n}
    (hβ : defectThreshold k c < (exponentOf β).weight (T.defectWeight i a r)) :
    T.sqrtPrime ^ c ∣ v ⬝ᵥ (b * T.letterRep n g *ᵥ Pi.single β 1) := by
  have hg' : transposeGL g ∈ levi W (twoBlock k r) := fun i j hij ↦ hg j i hij.symm
  -- The pairing is `b β` times the coefficient at `β` of the translate of `v` by the transpose.
  have h_pairing : v ⬝ᵥ (b * T.letterRep n g *ᵥ Pi.single β 1) =
      (T.letterRep n (transposeGL g) *ᵥ v) β * b β := by
    rw [hb.dotProduct_letterRep_mulVec]
    simp [dotProduct, Pi.single_apply]
  have h_le : (3 * c : ℝ) ≤ defectThreshold k c := mod_cast three_mul_le_defectThreshold a.pos c
  rw [h_pairing]
  exact (T.pow_dvd_letterRep_mulVec_of_mem_allEdgesForms ha hv hg' (h_le.trans hβ.le)).mul_right _

end FrobeniusCycle

end New

end

end GrhPort4

-- New.UpperBound.ElementaryDivisors.FrobeniusFactors
section GrhPort5

/-!
# The substitution by Frobenius powers of generic matrices; weight and defect

Fix a Frobenius cycle `T` (`New.FrobeniusCycle`; letters `s : ZMod N`, even or odd, `P` a power of
the prime `p`, `q = P ^ N`, `w ^ 2 = p`). The twists `T.embedding s g` are not algebraic in `g`, but
modulo `p` they are entrywise powers of one another. So we take one generic `k × k` matrix for each
letter (a copy) and let the copy `s - d`, `0 ≤ d ≤ ℓ`, act on the letter `s` through its entrywise
power `P ^ d`, or through the cofactor matrix of this power if `s` is odd; the last factor, `d = ℓ`,
acts on the deep variables only. The matrix of this substitution on forms is
`New.FrobeniusCycle.substitutionOperator` at the factors `New.FrobeniusCycle.frobGenericMatrix`.
Matrices act on vectors of coefficients, so they are the transposes of the matrices that are
substituted in the variables: the row index of an entry here is its column index there.

* `New.FrobeniusCycle.substitutionOperator_map_eq_conj`: conjugation of the factors by a block
  diagonal matrix.
* `New.FrobeniusCycle.copyWeight`: the weight of a monomial in the entries of all copies.
* `New.FrobeniusCycle.abs_defect_sub_copyWeight_le`: let `a' = a + 1`, `ℓ ≤ N` and
  `N n k (ℓ + 2) ≤ P ^ ℓ`, and take an entry in row `β` of the operator with `r = a'` at the factors
  `New.FrobeniusCycle.conjFrobGenericMatrix h` (the generic factors after a change of frame by `h`).
  If the coefficient of a monomial in it is not divisible by `w ^ c`, the weight of the monomial at
  the copy `i` is within `c* = 3 k c` of the defect of `β` at the letter `i + ℓ`.

A term of an entry of a product of matrices belongs to a path of indices. The weight of a step is a
difference of two scaled index weights (`New.FrobeniusCycle.scaledIndexWeight`) up to `1 / P ^ ℓ`,
so the weights telescope along a path and leave the scaled index weight of its last index, up to
`(ℓ + 2) / P ^ ℓ`. For an even letter this scaled index weight is `1 - 1 / q` times the defect
weight. For an odd letter the cofactor matrix changes its sign, which again gives this multiple of
the defect weight, and multiplies the loss by at most `k`. What remains, the defect divided by `q`,
has size at most `1`, as `2 n ≤ q`. `New.FrobeniusCycle.substitutionOperator_mem` carries this out
for all terms at once. An element has level `t` in a filtration `G` (`New.IsRealFiltration`) if it
lies in `G t`, and the levels of the entries are bounded from the levels of the factors. The main
filtrations used are `New.gaussFiltration (New.adicFiltration w) ω`: divisibility of coefficients by
powers of `w`, shifted by weights `ω` of the variables. They also absorb the error terms, which are
multiples of `p` (`New.FrobeniusCycle.conjFrobGenericMatrix_mem_gaussFiltration`). With `0` in place
of `w` the level bounds the weights of the monomials that occur.

Notions from other files:
* `New.FrobeniusCycle.deepIndicator`: the indicator of the deep variables `(b, s)`: it is `1` if `s`
  is even and `r ≤ b`, or `s` is odd and `b < r`, and `0` otherwise.
* `New.FrobeniusCycle.defectWeight i a a'`: the weight of `(b, s)` is
  `± P ^ ((s - i) mod N) / (q - 1)` for `b = a, a'` (with the sign `+` at `a'` for even and at `a`
  for odd `s`, and `1` added to the positive weight at `s = i`), and `0` for other `b`. The defect
  of a monomial at the letter `i` is the sum of these weights over its variables.
* `New.exponentOf`: a family `β` of exponent vectors, one for each letter, as one exponent vector on
  the variables `(b, s)`.
* `New.levi W (New.twoBlock k r)`: the block diagonal matrices in `GL_k(W)` with blocks of sizes `r`
  and `k - r`.

## Notation

Here `h` is a matrix in `GL_k(W)`, not a form.
-/

noncomputable section

namespace New.FrobeniusCycle

open MvPolynomial Matrix Finsupp SetLike IsRealFiltration Ideal.Quotient Fintype Function List Nat

variable {N k : ℕ} {W O R : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  [CommRing R] (T : FrobeniusCycle N W O)

/-! ### The substitution and the weights -/

/-- The generic matrix of the copy `s - d`, whose entries are the variables `X (s - d, b, c)`, with
its entries raised to the power `P ^ d`. -/
abbrev frobGenericMatrix (s : ZMod N) (d : ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (ZMod N × Fin k × Fin k) O) :=
  of fun b c : Fin k ↦ X (s - d, b, c) ^ T.P ^ d

/-- The matrix `M` if the letter `s` is even, and the transposed adjugate of `M` if `s` is odd. -/
def parityCofactor (s : ZMod N) (M : Matrix (Fin k) (Fin k) R) : Matrix (Fin k) (Fin k) R :=
  if T.isEven s then M else M.adjugateᵀ

/-- The matrix of the letter `s` in `substitutionOperator`. Its row `b` is row `b` of
`T.parityCofactor s` of the product `ψ s (m - 1) * ⋯ * ψ s 0`, where `m = ℓ + 1` if the variable
`(b, s)` is deep (`T.deepIndicator r (b, s) = 1`) and `m = ℓ` if not. -/
def substitutionLetterMatrix (r ℓ : ℕ) (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) R) (s : ZMod N) :
    Matrix (Fin k) (Fin k) R :=
  of fun b c : Fin k ↦
    T.parityCofactor s ((range (ℓ + T.deepIndicator r (b, s))).map (ψ s)).reverse.prod b c

/-- The Kronecker product over the letters `s` of the `n`-th symmetric powers of the matrices
`T.substitutionLetterMatrix r ℓ ψ s`. In use the factors `ψ s d` are the entrywise powers `P ^ d` of
the copies `s - d` (`frobGenericMatrix`), or these after a change of frame
(`conjFrobGenericMatrix`). -/
def substitutionOperator (r ℓ n : ℕ) (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) R) :
    Matrix (Exponents N k n) (Exponents N k n) R :=
  kroneckerPi fun s : ZMod N ↦ symPowMatrix n (T.substitutionLetterMatrix r ℓ ψ s)

/-- Conjugation `M ↦ ι(h) M ι(h)⁻¹` by the image of `h` under `ι = T.embedding s`. -/
def letterConj (h : GL (Fin k) W) (s : ZMod N) :
    Matrix (Fin k) (Fin k) O →* Matrix (Fin k) (Fin k) O where
  toFun M := h.val.map (T.embedding s) * M * h⁻¹.val.map (T.embedding s)
  map_one' := by simp
  map_mul' := by simp [mul_assoc, ← (h.val⁻¹.map _).mul_assoc]

/-- The integer vector `ρ = e_{a'} - e_a`: its entry at `a'` is `1`, at `a` it is `-1`, and the
other entries are `0` (for `a ≠ a'`). For `a' = a + 1` it is minus the simple root
`e_a - e_{a + 1}` of `GL_k`. -/
def _root_.New.rootVector (a a' b : Fin k) : ℤ :=
  (if b = a' then 1 else 0) - if b = a then 1 else 0

/-- The weight of the index `b`: the entry at `b` of `ρ = New.rootVector a a'`, divided by
`P ^ ℓ`. -/
def indexWeight (ℓ : ℕ) (a a' b : Fin k) : ℝ :=
  rootVector a a' b / (T.P ^ ℓ : ℝ)

/-- The weight at the copy `i` of a monomial `ν` in the entries of all the generic matrices. For a
monomial in one matrix let `row` and `col` be the sums of the entries of
`ρ = New.rootVector a a'` over its row indices and over its column indices. The weight is
`P ^ (-ℓ)` times the sum of `row` at the copy `i` and of `P ^ (-u) (row - col)` at the copies
`i - u`, `0 < u < N`. -/
def copyWeight (ℓ : ℕ) (a a' : Fin k) (i : ZMod N) (ν : ZMod N × Fin k × Fin k →₀ ℕ) : ℝ :=
  ((weight (fun v : Fin k × Fin k ↦ rootVector a a' v.1) (ν.curry i) : ℤ) +
    ∑ j ∈ Finset.univ.erase i, (T.P ^ (j - i).val / T.q : ℝ) *
      ((weight (fun v : Fin k × Fin k ↦ rootVector a a' v.1) (ν.curry j) : ℤ) -
        (weight (fun v : Fin k × Fin k ↦ rootVector a a' v.2) (ν.curry j) : ℤ))) / T.P ^ ℓ

/-- The scaled index weight of the index `b` at the exponent `m`: its weight
`New.FrobeniusCycle.indexWeight` times `P ^ m / q`. -/
def scaledIndexWeight (ℓ : ℕ) (a a' : Fin k) (m : ℕ) (b : Fin k) : ℝ :=
  T.indexWeight ℓ a a' b * (T.P ^ m / T.q)

/-- The weight at the copy `i` of the entry `(b, c)` of the generic matrix of the copy `j`: the
weight of the row `b` if `j = i`, and else the difference of the scaled index weights of `b` and `c`
at the exponent `(j - i) mod N`. -/
def entryWeight (ℓ : ℕ) (a a' : Fin k) (i : ZMod N) (v : ZMod N × Fin k × Fin k) : ℝ :=
  if v.1 = i then T.indexWeight ℓ a a' v.2.1
  else T.scaledIndexWeight ℓ a a' (v.1 - i).val v.2.1 - T.scaledIndexWeight ℓ a a' (v.1 - i).val
    v.2.2

/-- The adjugate commutes with conjugation: if `A B = 1`, then `B adj(A M B) A = adj(M)`. -/
lemma _root_.New.mul_adjugate_conj_mul {A B : Matrix (Fin k) (Fin k) R} (hAB : A * B = 1)
    (M : Matrix (Fin k) (Fin k) R) : B * (A * M * B).adjugate * A = M.adjugate :=
  calc B * (A * M * B).adjugate * A
      = B * B.adjugate * M.adjugate * (A.adjugate * A) := by
        simp only [adjugate_mul_distrib, mul_assoc]
    _ = M.adjugate := by simp [mul_adjugate, adjugate_mul, smul_smul, ← det_mul, hAB]

section

omit [NeZero N]

variable {h : GL (Fin k) W} {s : ZMod N} {r : ℕ}

/-- Let `T` be a Frobenius cycle, with ring maps `ι = T.embedding s : W → O` for the letters
`s : ZMod N`, each even or odd, and let `h` be in `GL_k(W)`. For even `s`, `T.parityCofactor s M`
is `M` and `T.letterMatrix s h` is `ι(h)`; for odd `s` they are the transposed adjugate of `M` and
the inverse transpose of `ι(h)`. Conjugation by `T.letterMatrix s h` undoes the conjugation
`T.letterConj h s M = ι(h) M ι(h)⁻¹` inside `T.parityCofactor s`. -/
lemma letterMatrix_mul_parityCofactor_letterConj_mul (M : Matrix (Fin k) (Fin k) O) :
    T.letterMatrix s h⁻¹ * T.parityCofactor s (T.letterConj h s M) * T.letterMatrix s h =
      T.parityCofactor s M := by
  let A : Matrix (Fin k) (Fin k) O := h.val.map (T.embedding s)
  let B : Matrix (Fin k) (Fin k) O := h⁻¹.val.map (T.embedding s)
  have hAB : A * B = 1 := by simp [A, B, ← Matrix.map_mul]
  rw [show T.letterConj h s M = A * M * B from rfl, parityCofactor, parityCofactor,
    letterMatrix_apply, letterMatrix_apply, inv_inv]
  split_ifs
  · calc B * (A * M * B) * A = B * A * M * (B * A) := by simp only [mul_assoc]
      _ = M := by rw [mul_eq_one_comm.1 hAB, one_mul, mul_one]
  · calc Aᵀ * (A * M * B).adjugateᵀ * Bᵀ = (B * (A * M * B).adjugate * A)ᵀ := by
          simp only [transpose_mul, mul_assoc]
      _ = M.adjugateᵀ := by rw [mul_adjugate_conj_mul hAB]

/-- The map `T.parityCofactor s` commutes with applying a ring map to all entries. -/
lemma parityCofactor_map (χ : R →+* O) (M : Matrix (Fin k) (Fin k) R) :
    (T.parityCofactor s M).map χ = T.parityCofactor s (M.map χ) := by
  unfold parityCofactor
  split_ifs
  exacts [rfl, congrArg Matrix.transpose (χ.map_adjugate M)]

/-- If `h` is block diagonal with blocks cut at `r`, then `T.letterMatrix s h⁻¹` mixes row `b` only
with the rows `x` for which `(x, s)` has the same depth `T.deepIndicator r` as `(b, s)`. -/
lemma letterMatrix_inv_apply_eq_zero (h_levi : h ∈ levi W (twoBlock k r)) {b x : Fin k}
    (h_depth : T.deepIndicator r (b, s) ≠ T.deepIndicator r (x, s)) :
    T.letterMatrix s h⁻¹ b x = 0 := by
  have h_ne : twoBlock k r b ≠ twoBlock k r x := by grind [deepIndicator, twoBlock]
  rw [letterMatrix_apply]
  split_ifs
  · rw [map_apply, show h⁻¹.val b x = 0 from inv_mem h_levi b x h_ne, map_zero]
  · simp [show h.val x b = 0 from h_levi x b h_ne.symm]

end

section

variable {h : GL (Fin k) W} {r ℓ n : ℕ} {ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) R}

omit [NeZero N] in
/-- Let `T` be a Frobenius cycle, with ring maps `ι = T.embedding s : W → O` for the letters `s`,
and let `h` in `GL_k(W)` be block diagonal with blocks of sizes `r` and `k - r`. Row `b` of
`T.substitutionLetterMatrix r ℓ ψ s` is row `b` of `ψ s (m - 1) * ⋯ * ψ s 0` for even `s`, and of
its transposed adjugate for odd `s`, where `m = ℓ + T.deepIndicator r (b, s)` is `ℓ` on one block
and `ℓ + 1` on the other. Apply a ring map `χ` to all entries. If `S` is this matrix and `S'` the
one formed from the factors `ι(h) (ψ s d) ι(h)⁻¹` (`T.letterConj`), then `S = H⁻¹ S' H`, where
`H = T.letterMatrix s h` is `ι(h)` for even `s` and its inverse transpose for odd `s`. -/
lemma substitutionLetterMatrix_map (χ : R →+* O) (h_levi : h ∈ levi W (twoBlock k r)) (s : ZMod N) :
    (T.substitutionLetterMatrix r ℓ ψ s).map χ =
      T.letterMatrix s h⁻¹ *
        T.substitutionLetterMatrix r ℓ
          (fun (t : ZMod N) (d : ℕ) ↦ T.letterConj h t ((ψ t d).map χ)) s *
        T.letterMatrix s h := by
  -- The length of the product in row `b` depends only on `T.deepIndicator r (b, s)`, and
  -- `T.letterMatrix s h⁻¹` mixes only rows with the same value of it.
  have h_prod (m : ℕ) : (T.parityCofactor s ((range m).map (ψ s)).reverse.prod).map χ =
      T.letterMatrix s h⁻¹ *
        T.parityCofactor s
          ((range m).map fun d : ℕ ↦ T.letterConj h s ((ψ s d).map χ)).reverse.prod *
        T.letterMatrix s h := by
    rw [parityCofactor_map, ← RingHom.mapMatrix_apply,
      ← letterMatrix_mul_parityCofactor_letterConj_mul (h := h)]
    simp only [map_list_prod, List.map_reverse, List.map_map, comp_def, RingHom.mapMatrix_apply]
  have h_row (ψ' : ZMod N → ℕ → Matrix (Fin k) (Fin k) O) (b y : Fin k) :
      (T.letterMatrix s h⁻¹ * T.substitutionLetterMatrix r ℓ ψ' s) b y =
        (T.letterMatrix s h⁻¹ * T.parityCofactor s
          ((range (ℓ + T.deepIndicator r (b, s))).map (ψ' s)).reverse.prod) b y := by
    simp only [Matrix.mul_apply, substitutionLetterMatrix, of_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h_depth : T.deepIndicator r (b, s) = T.deepIndicator r (x, s)
    · rw [h_depth]
    · simp [T.letterMatrix_inv_apply_eq_zero h_levi h_depth]
  ext b c
  rw [map_apply, substitutionLetterMatrix, of_apply, ← map_apply (f := χ), h_prod]
  simp only [Matrix.mul_apply (M := _ * _), h_row]

/-- Apply a ring map `χ` to all entries, and let `h` be block diagonal with blocks cut at `r`.
Conjugating each factor `ψ s d` by `h` through `T.embedding s` conjugates `T.substitutionOperator`
by `T.letterRep n h`, the matrix of `h` on forms of degree `n` in each letter. -/
lemma substitutionOperator_map_eq_conj (χ : R →+* O) (h_levi : h ∈ levi W (twoBlock k r)) :
    (T.substitutionOperator r ℓ n ψ).map χ =
      T.letterRep n h⁻¹ *
        T.substitutionOperator r ℓ n (fun (s : ZMod N) (d : ℕ) ↦ T.letterConj h s ((ψ s d).map χ)) *
        T.letterRep n h := by
  simp_rw [letterRep_apply, substitutionOperator, ← kroneckerPi_mul, ← map_mul, ← kroneckerPi_map,
    ← symPowMatrix_map, T.substitutionLetterMatrix_map χ h_levi]

/-- Applying a ring map to the Frobenius cycle does not change the operator, which uses only the
parities of the letters. -/
lemma substitutionOperator_frobeniusCycle_map {O' : Type} [CommRing O'] (χ : O →+* O') :
    (T.map χ).substitutionOperator r ℓ n ψ = T.substitutionOperator r ℓ n ψ :=
  rfl

/-- If all factors `ψ s d` are the identity matrix, then the substitution operator
`T.substitutionOperator r ℓ n ψ` is the identity matrix. -/
lemma substitutionOperator_one :
    T.substitutionOperator r ℓ n (fun (_ : ZMod N) (_ : ℕ) ↦ (1 : Matrix (Fin k) (Fin k) R)) =
      1 := by
  have h_letter (s : ZMod N) :
      T.substitutionLetterMatrix (k := k) (R := R) r ℓ (fun _ _ ↦ 1) s = 1 :=
    Matrix.ext fun b c ↦ by simp [substitutionLetterMatrix, parityCofactor]
  simp [substitutionOperator, h_letter]

end

/-! ### Levels of the entries in a filtration -/

section

variable {h : GL (Fin k) W} {s : ZMod N} {r ℓ n d : ℕ} {a a' : Fin k}
  {ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) R}

/-- Let each entry of row `b` of `M` lie in `G (x b - v)` for the filtration `G`, where `v ≥ 0` and
the `x b` add up to `0`. Then each entry of row `b` of the transposed adjugate `M.adjugateᵀ` (the
cofactor matrix) lies in `G (-x b - k * v)`. -/
lemma _root_.New.adjugate_transpose_mem (G : ℝ → AddSubgroup R) [IsRealFiltration G]
    {M : Matrix (Fin k) (Fin k) R} {x : Fin k → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hx_sum : ∑ b : Fin k, x b = 0) (hM : ∀ b c : Fin k, M b c ∈ G (x b - v)) (b c : Fin k) :
    M.adjugateᵀ b c ∈ G (-x b - k * v) := by
  -- A cofactor in row `b` is a sum of products of entries of the other rows.
  let level : Fin k → ℝ := update (fun i : Fin k ↦ x i - v) b 0
  have h_entry (i j : Fin k) : M.updateRow b (Pi.single c 1) i j ∈ G (level i) := by
    obtain rfl | hi := eq_or_ne i b
    · simp only [updateRow_self, Pi.single_apply, level, Function.update_self]
      split_ifs
      exacts [one_mem_graded G, zero_mem _]
    · simpa [level, hi] using hM i j
  have h_sum : ∑ i : Fin k, level i = -x b - k * v + v := by
    simp [level, Finset.sum_update_of_mem, Finset.sum_sub_distrib, hx_sum, Finset.card_sdiff, Finset.inter_univ, Finset.card_singleton,
      cast_pred b.pos]
    ring
  rw [transpose_apply, adjugate_apply, ← det_transpose, det_apply]
  exact sum_mem fun π _ ↦ zsmul_mem
    (antitone (by linarith) (prod_mem_graded G level _ fun i _ ↦ h_entry i (π i))) _

/-- Let the entries of row `b` of `M` have level `y b` in the filtration `G`. Rows and columns of
the `n`-th symmetric power of `M` are indexed by exponent vectors of degree `n`, and row `β` has
level `∑ b, β b * y b`. -/
lemma _root_.New.symPowMatrix_mem (G : ℝ → AddSubgroup R) [IsRealFiltration G]
    {M : Matrix (Fin k) (Fin k) R} {y : Fin k → ℝ} (hM : ∀ b c : Fin k, M b c ∈ G (y b))
    (β γ : Monomials (Fin k) n) : symPowMatrix n M β γ ∈ G (weight y β.val) := by
  -- Give the variable `b` the weight `-y b`. The image of each variable has Gauss level `0`, hence
  -- so has the image of each monomial.
  have h_var (c : Fin k) : ∑ b : Fin k, M b c • X b ∈ gaussFiltration G (-y) 0 := by
    refine sum_mem fun b _ ↦ ?_
    rw [X, smul_monomial, smul_eq_mul, mul_one]
    exact monomial_mem_gaussFiltration (by simpa [weight_single] using hM b c)
  have h_monomial : linSubst M (monomial γ.val 1) ∈ gaussFiltration G (-y) 0 := by
    simpa [linSubst, bind₁_monomial] using
      prod_pow_mem_graded (gaussFiltration G (-y)) 0 _ γ.val fun c _ ↦ h_var c
  change (linSubst M (monomial γ.val 1)).coeff β.val ∈ G (weight y β.val)
  simpa [weight_eq_sum] using h_monomial β.val

/-- Filtration levels add up along a product. Suppose that for `d < m` each entry `(b, c)` of `A d`
lies in `G (α (d + 1) b - α d c - u)` for the filtration `G`, and that `α 0 b ≤ u` for all `b`. Then
each entry of row `b` of `A (m - 1) * ⋯ * A 0` lies in `G (α m b - (m + 1) * u)`. -/
lemma _root_.New.reverse_prod_map_range_mem (G : ℝ → AddSubgroup R) [IsRealFiltration G]
    {A : ℕ → Matrix (Fin k) (Fin k) R} {α : ℕ → Fin k → ℝ} {u : ℝ} {m : ℕ}
    (hα_zero : ∀ b : Fin k, α 0 b ≤ u)
    (hA : ∀ d < m, ∀ b c : Fin k, A d b c ∈ G (α (d + 1) b - α d c - u)) (b c : Fin k) :
    ((range m).map A).reverse.prod b c ∈ G (α m b - (m + 1) * u) := by
  induction m generalizing b with
  | zero =>
    simp only [range_zero, List.map_nil, List.reverse_nil, List.prod_nil, Matrix.one_apply]
    split_ifs
    exacts [antitone (by simpa using hα_zero b) (one_mem_graded G), zero_mem _]
  | succ m ih =>
    simp only [range_succ, List.map_append, List.reverse_append, List.prod_append,
      List.map_singleton, List.reverse_singleton, List.prod_singleton, Matrix.mul_apply]
    refine sum_mem fun y _ ↦ ?_
    rw [show α (m + 1) b - ((m + 1 : ℕ) + 1) * u =
      α (m + 1) b - α m y - u + (α m y - (m + 1) * u) by grind]
    exact mul_mem_graded (hA m m.lt_succ_self b y) (ih (fun d hd ↦ hA d (lt_succ_of_lt hd)) y)

omit [NeZero N] in
/-- Let the entries of row `b` of the `k × k` matrix `M` have level `x b - v` in the filtration `G`
(that is, lie in `G (x b - v)`), where `v ≥ 0` and the `x b` add up to `0`. The matrix
`T.parityCofactor s M` is `M` for an even letter `s` and the transposed adjugate of `M` for an odd
one. Its row `b` has level `± x b - k v`, with the sign `+` for even and `-` for odd `s`. -/
lemma parityCofactor_mem (G : ℝ → AddSubgroup R) [IsRealFiltration G]
    {M : Matrix (Fin k) (Fin k) R} {x : Fin k → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hx_sum : ∑ b : Fin k, x b = 0) (hM : ∀ b c : Fin k, M b c ∈ G (x b - v)) (b c : Fin k) :
    T.parityCofactor s M b c ∈ G ((if T.isEven s then 1 else -1) * x b - k * v) := by
  unfold parityCofactor
  split_ifs
  · have hk : (1 : ℝ) ≤ k := by exact_mod_cast b.pos
    exact antitone (by nlinarith) (hM b c)
  · simpa only [neg_one_mul] using adjugate_transpose_mem G hv hx_sum hM b c

/-- Let `T` be a Frobenius cycle, whose letters `s : ZMod N` are even or odd (`T.isEven`). The
variable `(b, s)` is deep (`T.deepIndicator r (b, s) = 1`, else `0`) if `r ≤ b` for even and `b < r`
for odd `s`. The matrix `T.substitutionOperator r ℓ n ψ` is the Kronecker product over `s` of the
`n`-th symmetric powers of the matrices whose row `b` is that of `ψ s (m - 1) * ⋯ * ψ s 0` (of its
transposed adjugate for odd `s`), with `m = ℓ + 1` or `ℓ` as `(b, s)` is deep or not. Its rows are
indexed by families `β` of exponent vectors `β s` of degree `n`, and `exponentOf β` sends `(b, s)`
to `β s b`. Let `G` be a filtration of `R` (an element of `G t` has level `t`), `u ≥ 0`, and
`α s d` real vectors of sum zero (potentials) with `|α s 0 b| ≤ u`. Let entry `(b, c)` of `ψ s d`
have level `α s (d + 1) b - α s d c - u` for `d ≤ ℓ`, and let `x (b, s) = ± α s m b`, with `+` for
even `s`. Then row `β` has level `∑ b s, β s b * x (b, s) - N n k (ℓ + 2) u`. -/
lemma substitutionOperator_mem (G : ℝ → AddSubgroup R) [IsRealFiltration G]
    (α : ZMod N → ℕ → Fin k → ℝ) (x : Fin k × ZMod N → ℝ) (u : ℝ) {β γ : Exponents N k n}
    (hα_zero : ∀ (s : ZMod N) (b : Fin k), |α s 0 b| ≤ u)
    (hα_sum : ∀ (s : ZMod N) (d : ℕ), ∑ b : Fin k, α s d b = 0)
    (hx : ∀ (b : Fin k) (s : ZMod N),
      x (b, s) = (if T.isEven s then 1 else -1) * α s (ℓ + T.deepIndicator r (b, s)) b)
    (hψ : ∀ s : ZMod N, ∀ d ≤ ℓ, ∀ b c : Fin k, ψ s d b c ∈ G (α s (d + 1) b - α s d c - u))
    (hu : 0 ≤ u) :
    T.substitutionOperator r ℓ n ψ β γ ∈
      G (weight x (exponentOf β) - N * n * k * (ℓ + 2) * u) := by
  let K : ℝ := k * ((ℓ + 2) * u)
  -- The potentials telescope along the product of `m ≤ ℓ + 1` factors.
  have h_prod (s : ZMod N) (m : ℕ) (hm : m ≤ ℓ + 1) (b c : Fin k) :
      ((range m).map (ψ s)).reverse.prod b c ∈ G (α s m b - (ℓ + 2) * u) := by
    have h_loss : (m + 1) * u ≤ (ℓ + 2) * u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast succ_le_succ hm) hu
    exact antitone (sub_le_sub_left h_loss (α s m b)) (reverse_prod_map_range_mem G
      (fun b ↦ le_of_abs_le (hα_zero s b)) (fun d hd ↦ hψ s d (by lia)) b c)
  have h_row (s : ZMod N) (b c : Fin k) :
    T.substitutionLetterMatrix r ℓ ψ s b c ∈ G (x (b, s) - K) := by
    rw [hx, substitutionLetterMatrix, of_apply]
    exact T.parityCofactor_mem G (by positivity) (hα_sum s _)
      (h_prod s _ (by grind [deepIndicator])) b c
  -- Pass to the symmetric powers, whose rows have degree `n`, and multiply over the letters.
  have h_letter (s : ZMod N) : weight (fun b : Fin k ↦ x (b, s) - K) (β s).val =
      weight (fun b : Fin k ↦ x (b, s)) (β s).val - n * K := by
    simp [weight_eq_sum, mul_sub, ← Finset.sum_mul, ← cast_sum, ← degree_eq_sum,
      Monomials.degree_eq]
  have h_split : weight x (exponentOf β) =
      ∑ s : ZMod N, weight (fun b : Fin k ↦ x (b, s)) (β s).val := by
    simp [exponentOf, weight_eq_sum, sum_prod_type_right]
  have h_level : weight x (exponentOf β) - N * n * k * (ℓ + 2) * u =
      ∑ s : ZMod N, weight (fun b : Fin k ↦ x (b, s) - K) (β s).val := by
    simp [h_letter, h_split, Finset.sum_sub_distrib, K]
    ring
  rw [h_level, substitutionOperator, kroneckerPi, of_apply]
  exact prod_mem_graded G _ _ fun s _ ↦ symPowMatrix_mem G (h_row s) (β s) (γ s)

/-! ### Weights of indices and the Gauss filtration -/

omit [NeZero N] in
lemma abs_indexWeight_le (b : Fin k) : |T.indexWeight ℓ a a' b| ≤ 1 / T.P ^ ℓ := by
  rw [indexWeight, abs_div, abs_pow, abs_cast]
  gcongr
  unfold rootVector
  split_ifs <;> simp

/-- Let `T` be a Frobenius cycle: its letters `s : ZMod N` are alternately even and odd
(`T.isEven`), `P = T.P` is its prime power and `q = T.q = P ^ N`. Let `a' = a + 1`. The defect
weight `T.defectWeight j a a' (b, s)` at a letter `j` is `± P ^ ((s - j) mod N) / (q - 1)` for
`b = a, a'` (positive at `a'` for even and at `a` for odd `s`, with `1` added to the positive weight
if `s = j`) and `0` for other `b`. For `j = i + ℓ`, this weight times `1 - 1 / q` is
`± ρ b / P ^ ℓ * P ^ (d + m) / q`, with `+` for even and `-` for odd `s`. Here `ρ b` is `1` at `a'`,
`-1` at `a` and else `0`, `ρ b / P ^ ℓ` is the index weight of `b`, `m = (s - d - i) mod N`, and
`d = ℓ + 1` or `ℓ` as `(b, s)` is deep for the cut at `a'` or not. -/
lemma mul_defectWeight_eq_indexWeight_mul (ha : (a : ℕ) + 1 = (a' : ℕ)) (i : ZMod N) (b : Fin k) :
    (1 - 1 / T.q) * T.defectWeight (i + ℓ) a a' (b, s) =
      (if T.isEven s then 1 else -1) * T.indexWeight ℓ a a' b *
        (T.P ^ (ℓ + T.deepIndicator a' (b, s) +
          (s - (ℓ + T.deepIndicator a' (b, s) : ℕ) - i).val) / T.q) := by
  have hlt : a < a' := Fin.lt_def.2 (by lia)
  -- The factor `P ^ ℓ` cancels against the denominator of the index weight, and
  -- `1 - 1 / q = (q - 1) / q`, so it is enough to compare the numerators.
  have h_cancel (e : ℕ) :
      T.indexWeight ℓ a a' b * (T.P ^ (ℓ + e + (s - (ℓ + e : ℕ) - i).val) / T.q) =
        rootVector a a' b * T.P ^ (e + (s - e - (i + ℓ)).val) / T.q := by
    have hP : (T.P : ℝ) ≠ 0 := (zero_lt_one.trans T.one_lt_P).ne'
    rw [show s - (ℓ + e : ℕ) - i = s - e - (i + ℓ) by grind, indexWeight, add_assoc, pow_add]
    field_simp
  suffices h_num :
      (if (b, s) = T.rootVar a a' s then (T.P : ℝ) ^ (1 + (s - 1 - (i + ℓ)).val) else 0) -
          (if (b, s) = T.rootVar a' a s then (T.P : ℝ) ^ (s - (i + ℓ)).val else 0) =
        (if T.isEven s then 1 else -1) * (rootVector a a' b * T.P ^ (T.deepIndicator a' (b, s) +
          (s - T.deepIndicator a' (b, s) - (i + ℓ)).val)) by
    have hq : (T.q : ℝ) - 1 ≠ 0 := (sub_pos.2 T.one_lt_q).ne'
    rw [mul_assoc, h_cancel, ← mul_div_assoc, ← h_num, defectWeight]
    have hq_ne : (T.q : ℝ) ≠ 0 := (zero_lt_one.trans T.one_lt_q).ne'
    field_simp
  -- Both sides vanish outside the rows `a`, `a'`. One of the variables `(a, s)`, `(a', s)` is deep
  -- and the other is not, which gives the two exponents in `defectWeight`.
  obtain rfl | hb := eq_or_ne b a
  · by_cases h_even : T.isEven s <;>
      simp [rootVar, rootVector, deepIndicator, h_even, hlt.ne, hlt.not_ge]
  obtain rfl | hb' := eq_or_ne b a' <;> by_cases h_even : T.isEven s <;>
    simp [rootVar, rootVector, deepIndicator, *]

/-- A polynomial has level `t` in the Gauss filtration over the `w`-adic filtration if and only if
its coefficient at each monomial `μ` is divisible by `w ^ ⌈t - weight ω μ⌉₊`. -/
lemma _root_.New.mem_gaussFiltration_adicFiltration_iff {σ : Type*} {w : O} {ω : σ → ℝ} {t : ℝ}
    {f : MvPolynomial σ O} :
    f ∈ gaussFiltration (adicFiltration w) ω t ↔
      ∀ μ : σ →₀ ℕ, w ^ ⌈t - weight ω μ⌉₊ ∣ f.coeff μ :=
  Iff.rfl

/-- If `f` lies at level `t` of the Gauss filtration with variable weights `ω` over
`adicFiltration 0`, then every monomial `μ` with `f.coeff μ ≠ 0` has `t ≤ weight ω μ`. -/
lemma _root_.New.le_weight_of_mem_gaussFiltration_zero {σ : Type*} {ω : σ → ℝ} {t : ℝ}
    {f : MvPolynomial σ O} (hf : f ∈ gaussFiltration (adicFiltration (0 : O)) ω t) {μ : σ →₀ ℕ}
    (hμ : f.coeff μ ≠ 0) : t ≤ weight ω μ := by
  by_contra! h_lt
  exact hμ (by simpa [zero_pow (ceil_pos.2 (sub_pos.2 h_lt)).ne'] using hf μ)

/-- The variable `X v` has level `ω v` in the Gauss filtration with variable weights `ω` over the
`w`-adic filtration. -/
lemma X_mem_gaussFiltration {σ : Type*} {w : O} {ω : σ → ℝ} {v : σ} :
    (X v : MvPolynomial σ O) ∈ gaussFiltration (adicFiltration w) ω (ω v) :=
  monomial_mem_gaussFiltration (by simp [weight_single])

/-! ### Change of frame -/

section

omit [NeZero N]

/-- Conjugate `Y` by `h⁻¹` through `T.embedding (s - d)`, raise the entries to the power `P ^ d`,
and conjugate by `h` through `T.embedding s`. Modulo `p` this is the entrywise `P ^ d`-th power of
`Y`, as `T.embedding (s - d)` to the power `P ^ d` is `T.embedding s` modulo `p`. -/
lemma p_dvd_letterConj_pow_sub {Y : Matrix (Fin k) (Fin k) O} {b c : Fin k} :
    (T.p : O) ∣ T.letterConj h s ((T.letterConj h⁻¹ (s - d) Y).map (· ^ T.P ^ d)) b c -
      Y b c ^ T.P ^ d := by
  -- Modulo `p` the power `P ^ d` is a ring map `f`, and it carries `T.embedding (s - d)` to
  -- `T.embedding s`. So the two conjugations cancel.
  let Q : Type := O ⧸ Ideal.span {(T.p : O)}
  let π : O →+* Q := Ideal.Quotient.mk _
  have hp : π T.p = 0 := (eq_zero_iff_dvd _ _).2 dvd_rfl
  have h_add (x y : O) : π ((x + y) ^ T.P ^ d) = π (x ^ T.P ^ d) + π (y ^ T.P ^ d) := by
    simp only [← pow_mul, add_pow_prime_pow_eq T.prime, map_add, map_mul, hp, zero_mul, add_zero]
  let f : O →+* Q := RingHom.mk' (π.toMonoidHom.comp (powMonoidHom (T.P ^ d))) h_add
  have hf (x : O) : f x = π (x ^ T.P ^ d) := rfl
  have h_frob (x : W) : f (T.embedding (s - d) x) = π (T.embedding s x) := by
    rw [hf, eq_comm, ← sub_eq_zero, ← map_sub, eq_zero_iff_dvd]
    simpa using T.frobenius_pow_congr d (s - d) x
  let A : Matrix (Fin k) (Fin k) Q := h.val.map (π.comp (T.embedding s))
  let B : Matrix (Fin k) (Fin k) Q := h⁻¹.val.map (π.comp (T.embedding s))
  have hAB : A * B = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have h_outer (Z : Matrix (Fin k) (Fin k) O) : (T.letterConj h s Z).map π = A * Z.map π * B := by
    simp [letterConj, A, B, Matrix.map_mul]
  have h_inner : (T.letterConj h⁻¹ (s - d) Y).map f = B * Y.map f * A := by
    simp [letterConj, A, B, Matrix.map_mul, comp_def, h_frob]
  have h_pow (Z : Matrix (Fin k) (Fin k) O) : (Z.map (· ^ T.P ^ d)).map π = Z.map f :=
    Matrix.ext fun i j ↦ (hf (Z i j)).symm
  have h_cancel : (T.letterConj h s ((T.letterConj h⁻¹ (s - d) Y).map (· ^ T.P ^ d))).map π =
      (Y.map (· ^ T.P ^ d)).map π :=
    calc _ = A * (B * Y.map f * A) * B := by rw [h_outer, h_pow, h_inner]
      _ = A * B * Y.map f * (A * B) := by simp only [mul_assoc]
      _ = (Y.map (· ^ T.P ^ d)).map π := by rw [hAB, one_mul, mul_one, h_pow]
  rw [← eq_zero_iff_dvd, map_sub, sub_eq_zero]
  exact congrFun₂ h_cancel b c

/-- The matrix `T.frobGenericMatrix s d` with a change of frame by `h`: the generic matrix of the
copy `s - d` is conjugated by `h⁻¹` through `T.embedding (s - d)`, its entries are raised to the
power `P ^ d`, and the result is conjugated by `h` through `T.embedding s`. -/
def conjFrobGenericMatrix (h : GL (Fin k) W) (s : ZMod N) (d : ℕ) :
    Matrix (Fin k) (Fin k) (MvPolynomial (ZMod N × Fin k × Fin k) O) :=
  (T.map C).letterConj h s
    (((T.map C).letterConj h⁻¹ (s - d) (of fun b c : Fin k ↦ X (s - d, b, c))).map (· ^ T.P ^ d))

lemma conjFrobGenericMatrix_one :
    T.conjFrobGenericMatrix (1 : GL (Fin k) W) = T.frobGenericMatrix := by
  ext s d b c : 4
  simp [conjFrobGenericMatrix, letterConj]

/-- A polynomial over `O` has level `t` (lies in `gaussFiltration (adicFiltration w) ω t`) if its
coefficient at each monomial `μ` is divisible by `w ^ ⌈t - weight ω μ⌉₊`. If all entries of `Y` have
level `t`, so have those of `ι(h) Y ι(h)⁻¹`, where `h` is in `GL_k(W)` and `ι = T.embedding s` maps
`W` to `O`, seen as constant polynomials (`T.map C`). -/
lemma letterConj_mem_gaussFiltration {σ : Type} {w : O} {ω : σ → ℝ} {t : ℝ}
    {Y : Matrix (Fin k) (Fin k) (MvPolynomial σ O)}
    (hY : ∀ b c : Fin k, Y b c ∈ gaussFiltration (adicFiltration w) ω t) (b c : Fin k) :
    (T.map C).letterConj h s Y b c ∈ gaussFiltration (adicFiltration w) ω t := by
  have hC (x : O) : C x ∈ gaussFiltration (adicFiltration w) ω 0 :=
    monomial_mem_gaussFiltration (by simp)
  have h_entry : (T.map C).letterConj h s Y b c =
      ∑ j : Fin k, ∑ i : Fin k,
        C (T.embedding s (h.val b i)) * Y i j * C (T.embedding s (h⁻¹.val j c)) := by
    simp [letterConj, map, Matrix.mul_apply, Finset.sum_mul]
  rw [h_entry]
  exact sum_mem fun j _ ↦ sum_mem fun i _ ↦ by
    simpa using mul_mem_graded (mul_mem_graded (hC _) (hY i j)) (hC _)

/-- Let all variable weights `ω v` have size at most `1 / T.P ^ d`. Then the entry `(b, c)` of
`T.conjFrobGenericMatrix h s d` has the level `t = T.P ^ d • ω (s - d, b, c)` of the same entry
`X (s - d, b, c) ^ T.P ^ d` without the conjugations: its coefficient at a monomial `μ` is divisible
by `T.sqrtPrime ^ ⌈t - weight ω μ⌉₊`. -/
lemma conjFrobGenericMatrix_mem_gaussFiltration {ω : ZMod N × Fin k × Fin k → ℝ}
    (hω : ∀ v : ZMod N × Fin k × Fin k, |ω v| ≤ 1 / T.P ^ d) (b c : Fin k) :
    T.conjFrobGenericMatrix h s d b c ∈
      gaussFiltration (adicFiltration T.sqrtPrime) ω (T.P ^ d • ω (s - d, b, c)) := by
  -- Only monomials of weight at least `-1` occur. At these the wanted power of `T.sqrtPrime`
  -- divides `T.sqrtPrime ^ 2 = p`, and modulo `p` the conjugations cancel.
  let G : ℝ → AddSubgroup (MvPolynomial (ZMod N × Fin k × Fin k) O) :=
    gaussFiltration (adicFiltration 0) ω
  set M : MvPolynomial (ZMod N × Fin k × Fin k) O := T.conjFrobGenericMatrix h s d b c
  set t : ℝ := T.P ^ d • ω (s - d, b, c)
  have hX (v : ZMod N × Fin k × Fin k) : X v ∈ G (-(1 / T.P ^ d)) :=
    antitone (neg_le_of_abs_le (hω v)) X_mem_gaussFiltration
  have h_supp : M ∈ G (T.P ^ d • -(1 / T.P ^ d)) :=
    T.letterConj_mem_gaussFiltration (fun i j ↦ pow_mem_graded _
      (T.letterConj_mem_gaussFiltration (fun x y ↦ hX (s - d, x, y)) i j)) b c
  refine mem_gaussFiltration_adicFiltration_iff.2 fun μ ↦ ?_
  obtain hμ | hμ := eq_or_ne (M.coeff μ) 0
  · simp [hμ]
  have h_weight : -1 ≤ weight ω μ := by
    simpa [T.prime.ne_zero] using le_weight_of_mem_gaussFiltration_zero h_supp hμ
  have h_level : t ≤ 1 := by
    have hp : T.p ≠ 0 := T.prime.ne_zero
    simpa [t, field, mul_comm] using le_of_abs_le (hω (s - d, b, c))
  have h_le : ⌈t - weight ω μ⌉₊ ≤ 2 := ceil_le.2 (by push_cast; linarith)
  have h_mod : C (T.sqrtPrime ^ 2) ∣ M - X (s - d, b, c) ^ T.P ^ d := by
    rw [T.sqrtPrime_sq, map_natCast]
    exact (T.map C).p_dvd_letterConj_pow_sub
  have h_error : T.sqrtPrime ^ 2 ∣ M.coeff μ - (X (s - d, b, c) ^ T.P ^ d).coeff μ := by
    simpa only [coeff_sub] using (_root_.MvPolynomial.C_dvd_iff_dvd_coeff _ _).1 h_mod μ
  have h_main : T.sqrtPrime ^ ⌈t - weight ω μ⌉₊ ∣ (X (s - d, b, c) ^ T.P ^ d).coeff μ :=
    mem_gaussFiltration_adicFiltration_iff.1 (pow_mem_graded _ X_mem_gaussFiltration) μ
  exact (dvd_sub_left h_main).1 ((pow_dvd_pow _ h_le).trans h_error)

end

/-- Let `ν` be a monomial in the variables `(j, b, c)`, the entries of `N` generic `k × k` matrices,
let `P = T.P`, `q = P ^ N` and `ρ = rootVector a a' = e_{a'} - e_a`. The weight
`T.entryWeight ℓ a a' i (j, b, c)` is `ρ b / P ^ ℓ` if `j = i` and else
`P ^ ((j - i) mod N) / q * (ρ b - ρ c) / P ^ ℓ`. Its sum over the variables of `ν` equals
`T.copyWeight ℓ a a' i ν`, which is defined copy by copy from the sums of `ρ` over the row indices
and over the column indices. -/
lemma weight_entryWeight (i : ZMod N) (ν : ZMod N × Fin k × Fin k →₀ ℕ) :
    weight (T.entryWeight ℓ a a' i) ν = T.copyWeight ℓ a a' i ν := by
  let row (j : ZMod N) : ℤ := weight (fun v : Fin k × Fin k ↦ rootVector a a' v.1) (ν.curry j)
  let col (j : ZMod N) : ℤ := weight (fun v : Fin k × Fin k ↦ rootVector a a' v.2) (ν.curry j)
  let copy (j : ZMod N) : ℝ := weight (fun v ↦ T.entryWeight ℓ a a' i (j, v)) (ν.curry j)
  have h_self : copy i = row i / T.P ^ ℓ := by
    simp [copy, row, entryWeight, indexWeight, weight_eq_sum, Finset.sum_div, mul_div_assoc]
  have h_other (j : ZMod N) (hj : j ∈ Finset.univ.erase i) :
      copy j = T.P ^ (j - i).val / T.q * (row j - col j) / T.P ^ ℓ := by
    simp only [copy, row, col, entryWeight, scaledIndexWeight,
      ite_eq_right (Finset.ne_of_mem_erase hj), indexWeight, weight_eq_sum, Int.cast_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div, nsmul_eq_mul, Int.cast_mul,
        Int.cast_natCast]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  calc weight (T.entryWeight ℓ a a' i) ν = ∑ j : ZMod N, copy j := by
        simp only [copy, weight_eq_sum, sum_prod_type (α₁ := ZMod N), Finsupp.curry_apply]
    _ = T.copyWeight ℓ a a' i ν := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h_self, Finset.sum_congr rfl h_other,
          copyWeight, add_div, Finset.sum_div]

/-- The scaled index weight of an index at an exponent `m ≤ N` has size at most `1 / P ^ ℓ`. -/
lemma abs_scaledIndexWeight_le {m : ℕ} (hm : m ≤ N) (b : Fin k) :
    |T.scaledIndexWeight ℓ a a' m b| ≤ 1 / T.P ^ ℓ := by
  rw [scaledIndexWeight, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (T.abs_indexWeight_le b)
  rw [abs_of_nonneg (by positivity), div_le_one (zero_lt_one.trans T.one_lt_q), cast_pow T.P N]
  exact pow_le_pow_right₀ T.one_lt_P.le hm

/-- For every copy `i` and every entry `v` (a copy together with a row and a column index), the
weight `T.entryWeight ℓ a a' i v` has absolute value at most `2 / T.P ^ ℓ`. -/
lemma abs_entryWeight_le (i : ZMod N) (v : ZMod N × Fin k × Fin k) :
    |T.entryWeight ℓ a a' i v| ≤ 2 / T.P ^ ℓ := by
  rw [entryWeight, show (2 / T.P ^ ℓ : ℝ) = 1 / T.P ^ ℓ + 1 / T.P ^ ℓ by ring]
  split_ifs
  · exact (T.abs_indexWeight_le _).trans (le_add_of_nonneg_left (by positivity))
  · have hm : (v.1 - i).val ≤ N := (v.1 - i).val_lt.le
    grw [abs_sub, T.abs_scaledIndexWeight_le hm, T.abs_scaledIndexWeight_le hm]

/-- Let `P = T.P`. The entry `(b, c)` of
`T.frobGenericMatrix s d` is the variable `(s - d, b, c)` to the power `P ^ d`, so its weight at the
copy `i` is `P ^ d` times `T.entryWeight`. For `d ≤ N` this weight differs by at most `1 / P ^ ℓ`
from the scaled index weight of `b` at the exponent `d + 1 + (s - (d + 1) - i) mod N` less that of
`c` at the exponent `d + (s - d - i) mod N`. -/
lemma abs_scaledIndexWeight_sub_scaledIndexWeight_sub_entryWeight_le (hd : d ≤ N) (i : ZMod N)
    (b c : Fin k) :
    |T.scaledIndexWeight ℓ a a' (d + 1 + (s - (d + 1 : ℕ) - i).val) b -
        T.scaledIndexWeight ℓ a a' (d + (s - d - i).val) c -
      T.P ^ d * T.entryWeight ℓ a a' i (s - d, b, c)| ≤ 1 / T.P ^ ℓ := by
  have h_shift (m : ℕ) (b : Fin k) :
      T.scaledIndexWeight ℓ a a' (d + m) b = T.P ^ d * T.scaledIndexWeight ℓ a a' m b := by
    unfold scaledIndexWeight
    ring
  have h_succ : d + 1 + (s - (d + 1 : ℕ) - i).val =
      d + if s - d = i then N else (s - d - i).val := by
    rw [add_assoc, cast_succ, ← sub_sub, one_add_val_sub_one_sub]
  rw [h_succ, entryWeight]
  split_ifs with h_copy
  · -- Only the scaled index weight of `c` is left.
    have h_full : T.scaledIndexWeight ℓ a a' N b = T.indexWeight ℓ a a' b := by
      rw [scaledIndexWeight, ← cast_pow T.P N, div_self (zero_lt_one.trans T.one_lt_q).ne', mul_one]
    simpa [h_copy, h_shift, h_full] using T.abs_scaledIndexWeight_le hd c
  · -- The difference of the scaled index weights is exactly the weight of the entry.
    simp [h_shift, mul_sub]

end

variable {r ℓ n : ℕ} {a a' : Fin k}

/-- Let `T` be a Frobenius cycle, with letters `s : ZMod N`, prime power `P = T.P`, `q = P ^ N` and
`w = T.sqrtPrime`, `w ^ 2 = p`. Let `a' = a + 1`, `ℓ ≤ N`, `|ε| ≤ 1 / 2` and `ρ = e_{a'} - e_a`.
Take a generic matrix `X_j` for each `j : ZMod N`, and give its entry `(b, c)` the weight `ε` times
`T.entryWeight ℓ a a' i (j, b, c)`, which is `ρ b / P ^ ℓ` if `j = i` and else
`P ^ ((j - i) mod N) / q * (ρ b - ρ c) / P ^ ℓ`. The matrix `T.substitutionOperator` is the
Kronecker product over `s` of `n`-th symmetric powers of products (transposed adjugates of products
for odd `s`) of the entrywise powers `P ^ d`, `d ≤ ℓ` in deep rows and `d < ℓ` in the others, of the
`X_{s - d}`, taken between conjugations by `h⁻¹` and `h`; its rows `β` are monomials of degree `n`
in the variables `(b, s)` of each letter `s`. The defect of `β` at `i + ℓ` is the sum over its
variables of `T.defectWeight`, which is `± P ^ ((s - i - ℓ) mod N) / (q - 1)` for `b = a, a'` (`+`
at `a'` for even and at `a` for odd `s`, plus `1` there if `s = i + ℓ`) and else `0`. Then the
entries of row `β` have level `t = ε (1 - 1 / q) defect - N n k (ℓ + 2) / (2 P ^ ℓ)`: the
coefficient of a monomial `ν` is divisible by `w ^ ⌈t - weight of ν⌉₊`. -/
lemma substitutionOperator_conj_mem_gaussFiltration (ha : (a : ℕ) + 1 = (a' : ℕ)) (i : ZMod N)
    (hℓ_le : ℓ ≤ N) (h : GL (Fin k) W) {ε : ℝ} (hε : |ε| ≤ 2⁻¹) (β γ : Exponents N k n) :
    T.substitutionOperator a' ℓ n (T.conjFrobGenericMatrix h) β γ ∈
      gaussFiltration (adicFiltration T.sqrtPrime) (ε • T.entryWeight ℓ a a' i)
        (weight ((ε * (1 - 1 / T.q)) • T.defectWeight (i + ℓ) a a') (exponentOf β) -
          N * n * k * (ℓ + 2) / (2 * T.P ^ ℓ)) := by
  set ω : ZMod N × Fin k × Fin k → ℝ := ε • T.entryWeight ℓ a a' i
  set u : ℝ := 2⁻¹ * (1 / T.P ^ ℓ)
  have h_scale {y z : ℝ} (hy : |y| ≤ z) : |ε * y| ≤ 2⁻¹ * z :=
    (abs_mul ε y).trans_le (mul_le_mul hε hy (abs_nonneg y) (by norm_num))
  have h_small {d : ℕ} (hd : d ≤ ℓ) (v : ZMod N × Fin k × Fin k) : |ω v| ≤ 1 / T.P ^ d :=
    calc |ω v| ≤ 2⁻¹ * (2 / T.P ^ ℓ) := h_scale (T.abs_entryWeight_le i v)
      _ = 1 / T.P ^ ℓ := by ring
      _ ≤ 1 / T.P ^ d := one_div_pow_le_one_div_pow_of_le T.one_lt_P.le hd
  -- The potential of the factor `d` at the letter `s` has the exponent `d + m`, where
  -- `s - d = i + m` and `m < N`.
  let α (s : ZMod N) (d : ℕ) (b : Fin k) : ℝ :=
    ε * T.scaledIndexWeight ℓ a a' (d + (s - d - i).val) b
  have hα_zero (s : ZMod N) (b : Fin k) : |α s 0 b| ≤ u :=
    h_scale (T.abs_scaledIndexWeight_le (by simpa using (ZMod.val_lt _).le) b)
  have hα_sum (s : ZMod N) (d : ℕ) : ∑ b : Fin k, α s d b = 0 := by
    simp [α, scaledIndexWeight, indexWeight, rootVector, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.sum_div]
  have h_last (b : Fin k) (s : ZMod N) :
      ((ε * (1 - 1 / T.q)) • T.defectWeight (i + ℓ) a a') (b, s) =
        (if T.isEven s then 1 else -1) * α s (ℓ + T.deepIndicator a' (b, s)) b := by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, T.mul_defectWeight_eq_indexWeight_mul ha i]
    simp only [α, scaledIndexWeight]
    ring
  have h_step (s : ZMod N) (d : ℕ) (hd : d ≤ ℓ) (b c : Fin k) :
      α s (d + 1) b - α s d c - u ≤ T.P ^ d • ω (s - d, b, c) := by
    have h_close : |α s (d + 1) b - α s d c - T.P ^ d • ω (s - d, b, c)| ≤ u := by
      simpa only [α, ω, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, cast_pow T.P d, mul_sub,
        mul_left_comm ε] using
        h_scale (T.abs_scaledIndexWeight_sub_scaledIndexWeight_sub_entryWeight_le
          (hd.trans hℓ_le) i b c)
    linarith [le_of_abs_le h_close]
  have h_factor (s : ZMod N) (d : ℕ) (hd : d ≤ ℓ) (b c : Fin k) :
      T.conjFrobGenericMatrix h s d b c ∈
        gaussFiltration (adicFiltration T.sqrtPrime) ω (α s (d + 1) b - α s d c - u) :=
    antitone (h_step s d hd b c) (T.conjFrobGenericMatrix_mem_gaussFiltration (h_small hd) b c)
  rw [show (N * n * k * (ℓ + 2) / (2 * T.P ^ ℓ) : ℝ) = N * n * k * (ℓ + 2) * u by ring]
  exact T.substitutionOperator_mem _ α _ u hα_zero hα_sum h_last h_factor (by positivity)

/-- If `2 n ≤ T.q`, the defect `Δ` at the letter `i` along the root `(a, a')` of a monomial `β` of
degree `n` in each letter (the sum of `T.defectWeight i a a'` over `exponentOf β`) satisfies
`|Δ - (1 - 1 / T.q) Δ| ≤ 1`. -/
lemma abs_defect_sub_mul_le_one (i : ZMod N) (β : Exponents N k n) (hn : 2 * n ≤ T.q) :
    |weight (T.defectWeight i a a') (exponentOf β) -
      (1 - 1 / T.q) * weight (T.defectWeight i a a') (exponentOf β)| ≤ 1 := by
  set Δ : ℝ := weight (T.defectWeight i a a') (exponentOf β)
  have hq : (0 : ℝ) < T.q := zero_lt_one.trans T.one_lt_q
  have h_size : |Δ| ≤ 2 * n := T.abs_weight_defectWeight_le fun s ↦ by
    simpa [exponentOf, degree_eq_sum, ← cast_sum] using (β s).degree_eq.le
  rw [show Δ - (1 - 1 / T.q) * Δ = Δ / T.q by ring, abs_div, abs_of_pos hq, div_le_one hq]
  exact h_size.trans (by exact_mod_cast hn)

/-- Weight and defect. Let `T` be a Frobenius cycle, with letters `s : ZMod N` (even or odd), ring
maps `W → O`, prime `p`, the power `P = T.P` of `p`, `q = P ^ N` and `w = T.sqrtPrime` in `O` with
`w ^ 2 = p`. Let `a' = a + 1`, `N n k (ℓ + 2) ≤ P ^ ℓ`, `ℓ ≤ N` and `h` in `GL_k(W)`. Take a generic
matrix `X_j` for each `j : ZMod N` (a copy). The matrix `T.substitutionOperator a' ℓ n` is the
Kronecker product over `s` of `n`-th symmetric powers of products (transposed adjugates of products
for odd `s`) of the entrywise powers `P ^ d` of the `X_{s - d}`, taken between conjugations by `h⁻¹`
and `h` (`T.conjFrobGenericMatrix h`); here `d ≤ ℓ` in the rows `b ≥ a'` for even and `b < a'` for
odd `s`, and `d < ℓ` in the others. Its rows `β` are monomials of degree `n` in the variables
`(b, s)` of each letter `s`.

* The defect of `β` at `i + ℓ` is the sum over its variables of `T.defectWeight`, which is
  `± P ^ ((s - i - ℓ) mod N) / (q - 1)` for `b = a, a'` (`+` at `a'` for even and at `a` for odd
  `s`, plus `1` there if `s = i + ℓ`) and else `0`.
* The weight `T.copyWeight` at the copy `i` of a monomial `ν` in the entries of the `X_j` is the sum
  over its variables `(j, b, c)` of `ρ b / P ^ ℓ` if `j = i` and else of
  `P ^ ((j - i) mod N) / q * (ρ b - ρ c) / P ^ ℓ`, where `ρ = e_{a'} - e_a`.

If the coefficient of `ν` in the entry `(β, γ)` is not divisible by `w ^ c`, then the weight of `ν`
is within `defectThreshold k c = 3 k c` of the defect of `β`. -/
lemma abs_defect_sub_copyWeight_le (ha : (a : ℕ) + 1 = (a' : ℕ)) (i : ZMod N)
    (hn_le : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ) (hℓ_le : ℓ ≤ N) (h : GL (Fin k) W) {c : ℕ}
    {β γ : Exponents N k n} {ν : ZMod N × Fin k × Fin k →₀ ℕ}
    (h_coeff : ¬T.sqrtPrime ^ c ∣
      (T.substitutionOperator a' ℓ n (T.conjFrobGenericMatrix h) β γ).coeff ν) :
    |weight (T.defectWeight (i + ℓ) a a') (exponentOf β) - T.copyWeight ℓ a a' i ν| ≤
      defectThreshold k c := by
  -- Let `D` be the weight of `ν` and `E` be `1 - 1 / q` times the defect `Δ`. For `ε = ± 1 / 2`
  -- the coefficient is divisible by `w ^ ⌈ε (E - D) - L⌉₊`, where `L ≤ 1 / 2`. This
  -- exponent is at most `c`, so `|E - D| ≤ 2 c + 1`. Also `|Δ - E| ≤ 1`, and `2 c + 2 ≤ 3 k c`
  -- because `k ≥ 2` and `c ≥ 1`.
  set Δ : ℝ := weight (T.defectWeight (i + ℓ) a a') (exponentOf β) with hΔ
  let E : ℝ := (1 - 1 / T.q) * Δ
  set D : ℝ := T.copyWeight ℓ a a' i ν with hD
  let L : ℝ := N * n * k * (ℓ + 2) / (2 * T.P ^ ℓ)
  have h_loss : L ≤ 2⁻¹ := by
    have h_cast : (N * n * k * (ℓ + 2) : ℝ) ≤ T.P ^ ℓ := by exact_mod_cast hn_le
    rw [div_le_iff₀ (mul_pos two_pos (pow_pos (zero_lt_one.trans T.one_lt_P) ℓ))]
    linarith
  have hn_le_q : 2 * n ≤ T.q :=
    calc 2 * n = 1 * n * 1 * 2 := by ring
      _ ≤ N * n * k * (ℓ + 2) := by
        gcongr
        exacts [NeZero.pos N, a.pos, Nat.le_add_left 2 ℓ]
      _ ≤ T.q := hn_le.trans (Nat.pow_le_pow_right (pow_pos T.prime.pos T.frobExp) hℓ_le)
  have h_bound {ε : ℝ} (hε : |ε| ≤ 2⁻¹) : ε * (E - D) ≤ c + 2⁻¹ := by
    have h_defect :
        weight ((ε * (1 - 1 / T.q)) • T.defectWeight (i + ℓ) a a') (exponentOf β) = ε * E := by
      simp [E, hΔ, weight_eq_sum, Finset.mul_sum, mul_left_comm, mul_assoc]
    have h_weight : weight (ε • T.entryWeight ℓ a a' i) ν = ε * D := by
      simp [hD, ← T.weight_entryWeight, weight_eq_sum, Finset.mul_sum, mul_left_comm]
    have h_dvd : T.sqrtPrime ^ ⌈ε * E - L - ε * D⌉₊ ∣
        (T.substitutionOperator a' ℓ n (T.conjFrobGenericMatrix h) β γ).coeff ν := by
      rw [← h_defect, ← h_weight]
      exact mem_gaussFiltration_adicFiltration_iff.1
        (T.substitutionOperator_conj_mem_gaussFiltration ha i hℓ_le h hε β γ) ν
    by_contra! h_large
    exact h_coeff ((pow_dvd_pow _ (lt_ceil.2 (by linarith)).le).trans h_dvd)
  have h_pos : 2⁻¹ * (E - D) ≤ c + 2⁻¹ := h_bound (by norm_num)
  have h_neg : -2⁻¹ * (E - D) ≤ c + 2⁻¹ := h_bound (by norm_num)
  obtain ⟨h_rest_lower, h_rest_upper⟩ : -1 ≤ Δ - E ∧ Δ - E ≤ 1 :=
    abs_le.1 (T.abs_defect_sub_mul_le_one (i + ℓ) β hn_le_q)
  have h_threshold : (2 * c + 2 : ℝ) ≤ defectThreshold k c := by
    have hc : 1 ≤ c := Nat.pos_of_ne_zero fun h_zero ↦ h_coeff (by simp [h_zero])
    exact_mod_cast (by nlinarith [show 2 ≤ k by lia] : 2 * c + 2 ≤ 3 * k * c)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Degrees -/

/-- Let `T` be a Frobenius cycle with letters `s : ZMod N` and prime power `P = T.P`. Take a generic
matrix with entries `X (j, b, c)` for each `j : ZMod N` (a copy); `T.frobGenericMatrix s d` is the
entrywise power `P ^ d` of the copy `s - d`. The matrix `T.substitutionOperator r ℓ n` is the
Kronecker product over `s` of `n`-th symmetric powers of products (transposed adjugates of products
for odd `s`) of these for `d < ℓ + 1` or `d < ℓ`, as the side of `r` on which the row lies and the
parity of `s` decide. Its rows and columns `β`, `γ` are families of exponent vectors of degree `n`,
one for each letter. A monomial `ν` that occurs in an entry has degree at most
`N n k (ℓ + 2) P ^ ℓ` in the variables of each copy `j`. -/
lemma degree_le_of_coeff_substitutionOperator {β γ : Exponents N k n}
    {ν : ZMod N × Fin k × Fin k →₀ ℕ}
    (hν : (T.substitutionOperator r ℓ n T.frobGenericMatrix β γ).coeff ν ≠ 0) (j : ZMod N) :
    degree (ν.curry j) ≤ N * n * k * (ℓ + 2) * T.P ^ ℓ := by
  -- Give the variables of the copy `j` weight `-1`. Level `-t` of the Gauss filtration over
  -- `adicFiltration 0` consists of the polynomials of degree at most `t` in the copy `j`.
  let ω (v : ZMod N × Fin k × Fin k) : ℝ := if v.1 = j then -1 else 0
  have h_weight : weight ω ν = -((degree (ν.curry j) : ℕ) : ℝ) := by
    simp [ω, degree_eq_sum, sum_prod_type_right, weight_eq_sum]
  have h_entry (s : ZMod N) (d : ℕ) (hd : d ≤ ℓ) (b c : Fin k) : T.frobGenericMatrix s d b c ∈
      gaussFiltration (adicFiltration (0 : O)) ω (0 - 0 - T.P ^ ℓ) := by
    refine antitone ?_ (pow_mem_graded _ X_mem_gaussFiltration)
    calc (0 - 0 - T.P ^ ℓ : ℝ) ≤ T.P ^ d • (-1 : ℝ) := by
          simpa using pow_le_pow_right₀ T.one_lt_P.le hd
      _ ≤ T.P ^ d • ω (s - d, b, c) := by
          gcongr
          grind
  -- All potentials are `0`, and each factor loses `P ^ ℓ`.
  have h_mem : T.substitutionOperator r ℓ n T.frobGenericMatrix β γ ∈
      gaussFiltration (adicFiltration 0) ω
        (weight 0 (exponentOf β) - N * n * k * (ℓ + 2) * T.P ^ ℓ) :=
    T.substitutionOperator_mem _ (α := 0) (x := 0) (u := T.P ^ ℓ) (hα_zero := by simp)
      (hα_sum := by simp) (hx := by simp) (hψ := h_entry) (hu := by positivity)
  rify
  simpa [h_weight, weight_eq_sum 0] using le_weight_of_mem_gaussFiltration_zero h_mem hν

end New.FrobeniusCycle

end

end GrhPort5

-- New.UpperBound.ElementaryDivisors.AveragingMap
section GrhPort6

/-!
# Averaging: removing the terms of large defect in all Levi translates at once

Fix a Frobenius cycle `T` over `W` and `O` (`New.FrobeniusCycle`; `N = 2 ℓ` letters, `P` a power of
the prime `p`, `w ^ 2 = p`) and an edge, with the Levi subgroup `G` of blocks of sizes `r` and
`k - r`. Forms are written in the normalized monomials of the edge with weights `b_β`, and
`⟨h, h'⟩ = ∑_β h'_β b_β h_β` is the pairing with the forms of the dual edge
(`New.FrobeniusCycle.IsEdgePairing`). Fix `c : ℕ` and put `c* = 3 k c` (`New.defectThreshold`) and
`c₀ = T.multinomialExponent k`. Let `O` be a valuation domain of characteristic `0` in which `p` is
not a unit, and let `P ^ ℓ` be large. The main result
`New.FrobeniusCycle.exists_average_mem_defectConditions_and_dvd_sub` gives a matrix `Av` such that
no `G(W)`-translate of `Av h` has a term of defect above `3 c*` modulo `w ^ c`, while
`⟨Av h, h'⟩ ≡ p ^ (N c₀) ⟨h, h'⟩` modulo `w ^ c` for all `h'` in the halfway lattices of all edges
from the origin of the dual edge (`New.FrobeniusCycle.allEdgesForms`).

Substitute generic matrices, one copy for each letter, in `h`
(`New.FrobeniusCycle.substitutionOperator`). For a set `J` of copies, `Av_J h`
(`New.FrobeniusCycle.partialAverage`) is obtained by applying the average (`New.Average.IsAverage`)
in the copies `j ∈ J` and `p ^ c₀` times the evaluation at `1` in the others. Then
`Av_∅ h = p ^ (N c₀) h`, and `Av` is `Av_J` for the set of all copies. A monomial in one copy is bad
if its row weight for `New.rootVector a r`, `r = a + 1`, is above `2 c* P ^ ℓ`. The substitution in
the frame `g ∈ G(W)` is the one formed from the factors
`New.FrobeniusCycle.conjFrobGenericMatrix g`.

* `New.FrobeniusCycle.contractOtherCopies`, `New.FrobeniusCycle.conjSubst_contractOtherCopies_one`:
  the linear forms are applied in all copies but one, in a frame `g`; the change of frame conjugates
  the remaining copy.
* `New.FrobeniusCycle.abs_weight_div_sub_defect_le`: let the forms be invariant under `G(W)`. If the
  coefficient of `α` in the entry `β` of `contractOtherCopies` is not divisible by `w ^ c`, then the
  row weight of `α` over `P ^ ℓ` is within `c*` of the defect of `β` at the letter `j + ℓ`, for the
  remaining copy `j`.
* `New.FrobeniusCycle.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies`: hence a defect
  of `β` above `3 c*` makes `α` bad, and a bad `α` makes the defect exceed `c*`.
* `New.FrobeniusCycle.pow_dvd_pairing_partialAverage_insert_sub`: one more copy in `J` does not
  change the pairing modulo `w ^ c`. The main result adds these differences along a chain of
  subsets.

Notions from other files:
* `New.FrobeniusCycle.letterRep`: the matrix of `g ∈ GL_k(W)` on the forms, which have degree `n` in
  each letter and are twisted at the letter `s` by `T.embedding s`.
* `New.FrobeniusCycle.substitutionOperator`: the Kronecker product over the letters `s` of the
  matrices on forms of degree `n` that are built from given factors `ψ s d`; with
  `New.FrobeniusCycle.frobGenericMatrix` the factor is the entrywise power `P ^ d` of the copy
  `s - d` of the generic matrix, and odd letters take the cofactor matrix of the product.
* `New.Average.IsAverage`: a linear form that is invariant under conjugation by the Levi subgroup
  and vanishes on bad monomials. If a polynomial of bounded degree has all bad coefficients of its
  Levi conjugates in an ideal, the form agrees on it with a multiple of the evaluation at `1` modulo
  this ideal.
* `New.FrobeniusCycle.defectConditions`: the vectors whose `G(W)`-translates have their coefficients
  of defect above a bound in a given ideal.

## Relation to the literature

Linear forms on polynomials in a generic matrix that are invariant under the Levi subgroup split
evaluation at the identity by weight, up to a power of `p`. This gives a map into the forms without
terms of large defect that keeps the pairing up to `p ^ (N c₀)` modulo `w ^ c`. The Schur algebra as
dual of polynomials in a generic matrix, its spanning by finite points in low degree, and truncation
by weights are known in the literature. Related work: Benson–Doty, Schur–Weyl duality over finite
fields, 2009; Green, Polynomial representations of GL_n, 1980; Donkin, On Schur algebras and related
algebras I, 1986.
-/

noncomputable section

namespace New

open MvPolynomial Matrix IsLocalRing Function Module PiTensorProduct Finset Fintype Ideal Average

/-! ### Tensor products of linear forms on polynomials -/

section TensorDual

variable {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- A linear form on polynomials is determined by its values on the monomials. -/
lemma map_eq_sum_coeff_mul (m : Dual R (MvPolynomial σ R)) (ψ : MvPolynomial σ R) :
    m ψ = ∑ α ∈ ψ.support, ψ.coeff α * m (monomial α 1) := by
  conv_lhs => rw [ψ.as_sum, map_sum]
  exact sum_congr rfl fun α _ ↦ by
    rw [← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

/-- If for each exponent `α` either `z` divides the coefficient of `α` in `ψ` or the linear form `m`
vanishes on the monomial of exponent `α`, then `z` divides `m ψ`. -/
lemma dvd_map_of_forall_monomial {m : Dual R (MvPolynomial σ R)} {ψ : MvPolynomial σ R} {z : R}
    (h_all : ∀ α : σ →₀ ℕ, ¬z ∣ ψ.coeff α → m (monomial α 1) = 0) : z ∣ m ψ := by
  rw [map_eq_sum_coeff_mul]
  exact dvd_sum fun α _ ↦ by
    by_cases h_dvd : z ∣ ψ.coeff α <;> simp [h_all α, h_dvd, dvd_mul_of_dvd_left]

/-- The tensor product of linear forms `l j` on polynomials in disjoint blocks of variables: the
product of the forms on `⨂_ι R[X_σ]`, pulled back along `R[X_{ι × σ}] → ⨂_ι R[X_σ]`. -/
def tensorDual (l : ι → Dual R (MvPolynomial σ R)) : Dual R (MvPolynomial (ι × σ) R) :=
  dualDistrib (tprod R l) ∘ₗ
    (aeval fun v : ι × σ ↦ singleAlgHom v.1 (X v.2) :
      MvPolynomial (ι × σ) R →ₐ[R] PiTensorProduct R fun _ : ι ↦ MvPolynomial σ R).toLinearMap

/-- On a product of polynomials `f j`, one in each block, the tensor product of the forms `l j` is
the product of the values `l j (f j)`. -/
lemma tensorDual_prod_rename (l : ι → Dual R (MvPolynomial σ R)) (f : ι → MvPolynomial σ R) :
    tensorDual l (∏ j : ι, rename (fun v : σ ↦ (j, v)) (f j)) = ∏ j : ι, l j (f j) := by
  let Ψ : MvPolynomial (ι × σ) R →ₐ[R] PiTensorProduct R fun _ : ι ↦ MvPolynomial σ R :=
    aeval fun v : ι × σ ↦ singleAlgHom v.1 (X v.2)
  have h_block (j : ι) : Ψ.comp (rename fun v : σ ↦ (j, v)) =
      singleAlgHom (A := fun _ : ι ↦ MvPolynomial σ R) j := algHom_ext fun v ↦ by simp [Ψ]
  have hΨ : Ψ (∏ j : ι, rename (fun v : σ ↦ (j, v)) (f j)) = tprod R f := by
    simp [← Ψ.comp_apply, h_block, ← tprod_prod, univ_prod_mulSingle]
  rw [tensorDual, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΨ, dualDistrib_apply]

/-- On the monomial of exponent `ν`, the tensor product of the forms `l j` is the product of the
values of `l j` at the monomials of exponent `ν.curry j`, the parts of `ν` in the blocks. -/
lemma tensorDual_monomial [Fintype σ] (l : ι → Dual R (MvPolynomial σ R)) (ν : ι × σ →₀ ℕ) :
    tensorDual l (monomial ν 1) = ∏ j : ι, l j (monomial (ν.curry j) 1) := by
  simp [← tensorDual_prod_rename, monomial_eq, prod_prod_type]

/-- The value of the tensor product of the forms `l j` at `f` is the sum over the monomials of `f`
of the coefficient times the product of the values of the `l j` at the parts of the monomial. -/
lemma tensorDual_eq_sum [Fintype σ] (l : ι → Dual R (MvPolynomial σ R))
    (f : MvPolynomial (ι × σ) R) :
    tensorDual l f = ∑ ν ∈ f.support, f.coeff ν * ∏ j : ι, l j (monomial (ν.curry j) 1) := by
  simp only [map_eq_sum_coeff_mul (tensorDual l) f, tensorDual_monomial]

/-- If the form in each block is `evalAtOne z`, that is `z` times the evaluation at the identity
matrix, then the tensor product of the forms is `z` to the number of blocks times the evaluation at
the identity matrix in every block. -/
lemma tensorDual_evalAtOne {k : ℕ} {A : Type} [CommRing A] (z : A)
    (f : MvPolynomial (ι × Fin k × Fin k) A) :
    tensorDual (fun _ : ι ↦ evalAtOne z) f = z ^ Fintype.card ι *
      eval (fun v : ι × Fin k × Fin k ↦ vec (1 : Matrix (Fin k) (Fin k) A) v.2) f := by
  rw [tensorDual_eq_sum, eval_eq', mul_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  simp [evalAtOne_apply, eval_monomial, prod_prod_type, prod_mul_distrib, mul_left_comm]

/-- Apply the forms `l i` in all blocks `i ≠ j` of variables; a polynomial in the block `j`
remains. A monomial of exponent `ν` gives the product of the values of the `l i` at its parts
`ν.curry i`, times the monomial of exponent `ν.curry j`. -/
def tensorDualExcept (l : ι → Dual R (MvPolynomial σ R)) (j : ι) (f : MvPolynomial (ι × σ) R) :
    MvPolynomial σ R :=
  ∑ ν ∈ f.support,
    (f.coeff ν * ∏ i ∈ univ.erase j, l i (monomial (ν.curry i) 1)) • monomial (ν.curry j) 1

/-- Applying a form `m` to `tensorDualExcept l j f`, the polynomial left in the block `j` after the
forms `l i` are applied in the other blocks, gives `tensorDual (update l j m) f`: the tensor product
of the forms with `l j` replaced by `m`. -/
lemma map_tensorDualExcept [Fintype σ] (l : ι → Dual R (MvPolynomial σ R)) (j : ι)
    (m : Dual R (MvPolynomial σ R)) (f : MvPolynomial (ι × σ) R) :
    m (tensorDualExcept l j f) = tensorDual (update l j m) f := by
  rw [tensorDual_eq_sum, tensorDualExcept, map_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  have h_rest : ∀ i ∈ univ.erase j, update l j m i = l i :=
    fun i hi ↦ update_of_ne (ne_of_mem_erase hi) m l
  simp +contextual [← prod_erase_mul _ _ (mem_univ j), h_rest, mul_assoc]

/-- Let `f` be a polynomial in blocks of variables indexed by `ι`, and let `tensorDualExcept l j f`
be the polynomial in the block `j` obtained by applying the linear forms `l i` in all blocks
`i ≠ j`. If `z` does not divide its coefficient of `α`, then `α` is the part in the block `j` of a
monomial `ν` whose coefficient in `f` is not divisible by `z` and whose other parts are not killed
by the forms `l i`. -/
lemma exists_of_not_dvd_coeff_tensorDualExcept {l : ι → Dual R (MvPolynomial σ R)} {j : ι}
    {f : MvPolynomial (ι × σ) R} {z : R} {α : σ →₀ ℕ}
    (h_coeff : ¬z ∣ (tensorDualExcept l j f).coeff α) :
    ∃ ν : ι × σ →₀ ℕ, ν.curry j = α ∧ ¬z ∣ f.coeff ν ∧
      ∀ i ≠ j, l i (monomial (ν.curry i) 1) ≠ 0 := by
  classical
  contrapose! h_coeff with h_all
  simp only [tensorDualExcept, coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul]
  refine dvd_sum fun ν _ ↦ ?_
  -- Each summand has `z` as a factor of its coefficient, or a factor `0`.
  by_cases h_part : ν.curry j = α
  · by_cases h_dvd : z ∣ f.coeff ν
    · simpa [h_part] using h_dvd.mul_right _
    · obtain ⟨i, hi, h_zero⟩ := h_all ν h_part h_dvd
      rw [prod_eq_zero (mem_erase.2 ⟨hi, mem_univ i⟩) h_zero]
      simp
  · simp [h_part]

/-- The polynomial in the block `j` that remains of `f` after the forms `l i` are applied in the
blocks `i ≠ j` has at most the degree of `f` in the block `j`. -/
lemma tensorDualExcept_mem_restrictTotalDegree (l : ι → Dual R (MvPolynomial σ R)) (j : ι)
    {f : MvPolynomial (ι × σ) R} {D : ℕ}
    (h_degree : ∀ ν : ι × σ →₀ ℕ, f.coeff ν ≠ 0 → (ν.curry j).degree ≤ D) :
    tensorDualExcept l j f ∈ restrictTotalDegree σ R D := by
  exact Submodule.sum_mem _ fun ν hν ↦ Submodule.smul_mem _ _ <| (mem_restrictTotalDegree ..).2 <|
    (totalDegree_monomial_le _ _).trans (h_degree ν (mem_support_iff.1 hν))

end TensorDual

namespace FrobeniusCycle

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  (T : FrobeniusCycle N W O)

/-! ### Linear forms applied to the substitution -/

/-- The entries of `T.substitutionOperator r ℓ n T.frobGenericMatrix` are polynomials in `N` generic
`k × k` matrices, the copies, one for each letter `j ∈ ℤ/N`. This is the matrix over `O` obtained by
applying to each entry the tensor product of linear forms `l j`, one for each copy. Its rows and
columns are indexed by the monomials of degree `n` in each of `N` groups of `k` variables. -/
def frobContraction (n r ℓ : ℕ) (l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)) :
    Matrix (Exponents N k n) (Exponents N k n) O :=
  (T.substitutionOperator r ℓ n T.frobGenericMatrix).map (tensorDual l)

/-- The matrix `T.frobContraction n r ℓ l`, indexed by the monomials of degree `n` in each of `N`
groups of `k` variables (`Exponents N k n`), arises from the substitution of `N` generic `k × k`
matrices by applying a linear form `l j` in the entries of the `j`-th one. If each form is `z` times
the evaluation at the identity matrix (`evalAtOne z`), it is the scalar matrix `z ^ N`. -/
lemma frobContraction_evalAtOne (r ℓ : ℕ) (z : O) :
    T.frobContraction (k := k) n r ℓ (fun _ : ZMod N ↦ evalAtOne z) =
      z ^ N • (1 : Matrix (Exponents N k n) (Exponents N k n) O) := by
  -- At the identity matrices `substitutionOperator` is `1`.
  let ev : MvPolynomial (ZMod N × Fin k × Fin k) O →+* O :=
    eval fun v : ZMod N × Fin k × Fin k ↦ vec (1 : Matrix (Fin k) (Fin k) O) v.2
  have h_factor (s : ZMod N) (d : ℕ) : (T.frobGenericMatrix s d).map ev = 1 :=
    Matrix.ext fun b c ↦ by simp [ev, Matrix.one_apply, T.prime.ne_zero, eq_comm]
  have h_one : (T.substitutionOperator (k := k) r ℓ n T.frobGenericMatrix).map ev = 1 := by
    -- `substitutionOperator_map_eq_conj` at `g = 1` moves `ev` into the factors.
    simp [T.substitutionOperator_map_eq_conj ev (one_mem _), h_factor, substitutionOperator_one]
  ext β β'
  simp [frobContraction, tensorDual_evalAtOne, ← h_one, ev]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `T` be a Frobenius cycle, with ring maps `T.embedding j : W →+* O` for the letters
`j ∈ ℤ/N`, and let `ρ(g) = T.letterRep n g` be the matrix of `g ∈ GL_k(W)` on polynomials of degree
`n` in each of `N` groups of `k` variables. For a family `ψ` of factors,
`S(ψ) = T.substitutionOperator r ℓ n ψ` is a matrix of the same size; here its entries are
polynomials in `N` generic matrices `X_j`. Write `l(S)` for `S.map (tensorDual l)`, the matrix over
`O` obtained by applying the linear form `l j` in the entries of `X_j` for every `j`. Let `g` be
block diagonal with blocks of sizes `r` and `k - r`, and let `m j` be `l j` composed with
`X ↦ g⁻¹ X g` through `T.embedding j` (`conjSubst`). Then `ρ(g) m(S(ψ₁)) = l(S(ψ_g)) ρ(g)`. Here
`ψ₁ = T.frobGenericMatrix` consists of the entrywise powers `P ^ d` of the `X_j`, so that
`m(S(ψ₁)) = T.frobContraction n r ℓ m`, and `ψ_g = T.conjFrobGenericMatrix g` is the same family
with the powers taken in the basis given by `g`. -/
lemma letterRep_mul_frobContraction {r ℓ : ℕ} {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r))
    {l m : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hm : ∀ (j : ZMod N) (ψ : MvPolynomial (Fin k × Fin k) O),
      m j ψ = l j (conjSubst (T.embedding j) g ψ)) :
    T.letterRep n g * T.frobContraction n r ℓ m =
      (T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g)).map (tensorDual l) *
        T.letterRep n g := by
  -- Move the conjugation by `g` from the forms to the generic matrices.
  let conj :
      MvPolynomial (ZMod N × Fin k × Fin k) O →ₐ[O] MvPolynomial (ZMod N × Fin k × Fin k) O :=
    aeval fun v : ZMod N × Fin k × Fin k ↦
      rename (fun u : Fin k × Fin k ↦ (v.1, u)) (conjSubst (T.embedding v.1) g (X v.2))
  have h_monomial (ν : ZMod N × Fin k × Fin k →₀ ℕ) : conj (monomial ν 1) = ∏ j : ZMod N,
      rename (fun u : Fin k × Fin k ↦ (j, u))
        (conjSubst (T.embedding j) g (monomial (ν.curry j) 1)) := by
    simp [conj, monomial_eq, prod_prod_type]
  have h_forms : tensorDual m = tensorDual l ∘ₗ conj.toLinearMap :=
    linearMap_ext fun ν ↦ LinearMap.ext_ring <| by
      simp [tensorDual_monomial, h_monomial, tensorDual_prod_rename, hm]
  let T' : FrobeniusCycle N W (MvPolynomial (ZMod N × Fin k × Fin k) O) := T.map C
  have h_entry (s : ZMod N) (b c : Fin k) :
      conj (X (s, b, c)) = T'.letterConj g⁻¹ s (of fun b' c' : Fin k ↦ X (s, b', c')) b c := by
    simp [T', conj, letterConj, conjSubst, linSubst, ← C_mul', map, Matrix.mul_apply, mul_assoc,
      mul_comm (X _), sum_prod_type, mul_sum]
  have h_frame : (fun (s : ZMod N) (d : ℕ) ↦
      T'.letterConj g s ((T.frobGenericMatrix s d).map conj.toRingHom)) =
        T.conjFrobGenericMatrix g := by
    funext s d
    simp only [conjFrobGenericMatrix]
    congr 1 with b c : 1
    simp [h_entry, T']
  -- After `conj`, the operator is a conjugate of the operator `F` in the frame `g`.
  set F := T.substitutionOperator (k := k) r ℓ n (T.conjFrobGenericMatrix g)
  have h_op : (T.substitutionOperator r ℓ n T.frobGenericMatrix).map conj.toRingHom =
      (T.letterRep n g⁻¹).map C * F * (T.letterRep n g).map C := by
    rw [← substitutionOperator_frobeniusCycle_map T C, substitutionOperator_map_eq_conj _ _ hg,
      h_frame, letterRep_map, letterRep_map, substitutionOperator_frobeniusCycle_map]
  have h_contraction : T.frobContraction n r ℓ m =
      T.letterRep n g⁻¹ * F.map (tensorDual l) * T.letterRep n g := by
    rw [← map_C_mul_mul_C, ← h_op, frobContraction, h_forms, Matrix.map_map, LinearMap.coe_comp,
      AlgHom.coe_toLinearMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [h_contraction, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-! ### One copy at a time -/

/-- The substitution in the frame `g`, that is `T.substitutionOperator` at the factors
`T.conjFrobGenericMatrix g`, is a matrix of polynomials in `N` generic matrices, the copies. It is
applied to the translate `T.letterRep n g *ᵥ h`, and the linear forms `l i` are applied in all
copies `i ≠ j`. The result is a vector, indexed by `β`, of polynomials in the entries of the copy
`j`. -/
def contractOtherCopies (r ℓ : ℕ) (l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O))
    (j : ZMod N) (g : GL (Fin k) W) (h : Exponents N k n → O) (β : Exponents N k n) :
    MvPolynomial (Fin k × Fin k) O :=
  ∑ γ : Exponents N k n, (T.letterRep n g *ᵥ h) γ •
    tensorDualExcept l j (T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g) β γ)

/-- Let `g` be block diagonal with blocks of sizes `r` and `k - r`, and let each `l i` be invariant
under `X ↦ g⁻¹ X g` through `T.embedding i` (`conjSubst`). Then a form `m` applied to the entries of
`T.contractOtherCopies r ℓ l j g h` gives the translate by `g` of `T.frobContraction n r ℓ l' *ᵥ h`,
where `l'` is `l` with `l j` replaced by `m` composed with the conjugation. -/
lemma map_contractOtherCopies {r ℓ : ℕ} {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    {j : ZMod N} {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r))
    (hl : ∀ (i : ZMod N) (ψ : MvPolynomial (Fin k × Fin k) O),
      l i (conjSubst (T.embedding i) g ψ) = l i ψ)
    (m : Dual O (MvPolynomial (Fin k × Fin k) O)) (h : Exponents N k n → O) (β : Exponents N k n) :
    m (T.contractOtherCopies r ℓ l j g h β) =
      (T.letterRep n g *ᵥ T.frobContraction n r ℓ
        (update l j (m ∘ₗ (conjSubst (T.embedding j) g).toLinearMap)) *ᵥ h) β := by
  have h_update (i : ZMod N) (ψ : MvPolynomial (Fin k × Fin k) O) :
      update l j (m ∘ₗ (conjSubst (T.embedding j) g).toLinearMap) i ψ =
        update l j m i (conjSubst (T.embedding i) g ψ) := by
    obtain rfl | hi := eq_or_ne i j <;> simp [*]
  calc m (T.contractOtherCopies r ℓ l j g h β)
      = ∑ γ : Exponents N k n, (T.letterRep n g *ᵥ h) γ * tensorDual (update l j m)
          (T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g) β γ) := by
        simp only [contractOtherCopies, map_sum, map_smul, map_tensorDualExcept, smul_eq_mul]
    _ = ((T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g)).map
          (tensorDual (update l j m)) *ᵥ T.letterRep n g *ᵥ h) β := by
        simp only [mulVec, dotProduct, Matrix.map_apply, mul_comm]
    _ = _ := by rw [mulVec_mulVec, mulVec_mulVec, T.letterRep_mul_frobContraction hg h_update]

/-- The entries of `T.contractOtherCopies r ℓ l j 1 h` are the polynomials in the `j`-th generic
matrix that are left when the forms `l i` are applied in the others. A form `m` applied to them
gives `T.frobContraction`, with `m` at the place `j` and `l i` at the others, applied to `h`. -/
lemma map_contractOtherCopies_one {r ℓ : ℕ} {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    {j : ZMod N} (m : Dual O (MvPolynomial (Fin k × Fin k) O)) (h : Exponents N k n → O)
    (β : Exponents N k n) :
    m (T.contractOtherCopies r ℓ l j 1 h β) = (T.frobContraction n r ℓ (update l j m) *ᵥ h) β := by
  simp [contractOtherCopies, conjFrobGenericMatrix_one, frobContraction, mulVec_apply, dotProduct,
    map_tensorDualExcept, Matrix.one_apply, mul_comm]

/-- Change of basis. Let `F_g = T.contractOtherCopies r ℓ l j g h` be the vector of polynomials in
one generic matrix `X` that arises by substituting `N` generic matrices, in the basis given by `g`,
in the translate of `h` by `g`, and applying the linear forms `l i` in all of them but the `j`-th.
Let `g` be block diagonal with blocks of sizes `r` and `k - r`, and let each `l i` be invariant
under `X ↦ g⁻¹ X g` through `T.embedding i` (`conjSubst`). Then `F_1(g⁻¹ X g)`, with the conjugation
through `T.embedding j`, is the translate of `F_g(X)` by `g⁻¹`. -/
lemma conjSubst_contractOtherCopies_one {r ℓ : ℕ}
    {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)} {j : ZMod N} {g : GL (Fin k) W}
    (hg : g ∈ levi W (twoBlock k r))
    (hl : ∀ (i : ZMod N) (ψ : MvPolynomial (Fin k × Fin k) O),
      l i (conjSubst (T.embedding i) g ψ) = l i ψ)
    (h : Exponents N k n → O) (γ : Exponents N k n) :
    conjSubst (T.embedding j) g (T.contractOtherCopies r ℓ l j 1 h γ) =
      ∑ β : Exponents N k n, T.letterRep n g⁻¹ γ β • T.contractOtherCopies r ℓ l j g h β := by
  ext α
  let v : Exponents N k n → O := T.frobContraction n r ℓ
    (update l j (lcoeff O α ∘ₗ (conjSubst (T.embedding j) g).toLinearMap)) *ᵥ h
  have h_frame (β : Exponents N k n) :
      (T.contractOtherCopies r ℓ l j g h β).coeff α = (T.letterRep n g *ᵥ v) β :=
    T.map_contractOtherCopies hg hl (lcoeff O α) h β
  calc (conjSubst (T.embedding j) g (T.contractOtherCopies r ℓ l j 1 h γ)).coeff α
      = v γ := T.map_contractOtherCopies_one
        (lcoeff O α ∘ₗ (conjSubst (T.embedding j) g).toLinearMap) h γ
    _ = (T.letterRep n g⁻¹ *ᵥ T.letterRep n g *ᵥ v) γ := by simp [mulVec_mulVec, ← map_mul]
    _ = (∑ β : Exponents N k n,
          T.letterRep n g⁻¹ γ β • T.contractOtherCopies r ℓ l j g h β).coeff α := by
      simp [mulVec_apply, dotProduct, h_frame]

/-- Each polynomial `T.contractOtherCopies r ℓ l j 1 h β`, which is left in the `j`-th generic
matrix when the forms `l i` are applied in the others, has total degree at most
`N n k (ℓ + 2) P ^ ℓ`. -/
lemma contractOtherCopies_one_mem_restrictTotalDegree {r ℓ : ℕ}
    {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)} {j : ZMod N} (h : Exponents N k n → O)
    (β : Exponents N k n) :
    T.contractOtherCopies r ℓ l j 1 h β ∈
      restrictTotalDegree (Fin k × Fin k) O (N * n * k * (ℓ + 2) * T.P ^ ℓ) := by
  rw [contractOtherCopies, conjFrobGenericMatrix_one]
  exact Submodule.sum_mem _ fun γ _ ↦ Submodule.smul_mem _ _ <|
    tensorDualExcept_mem_restrictTotalDegree l j fun _ hν ↦
      T.degree_le_of_coeff_substitutionOperator hν j

/-- Weight and defect in one copy. Let `T` be a Frobenius cycle (`P = T.P`, `w = T.sqrtPrime`,
`w ^ 2 = p`) from a local ring `W` to a domain
`O` of characteristic `0` in which `p` is not a unit. Let `r = a + 1`, `N n k (ℓ + 2) ≤ P ^ ℓ` and
`ℓ ≤ N`. Let each linear form `l i` be invariant under conjugation, through `T.embedding i`, by the
Levi subgroup of the blocks of sizes `r` and `k - r`. Let `β` be a monomial of degree `n` in each
letter. The polynomial `T.contractOtherCopies r ℓ l j g h β` in one generic matrix is the entry `β`
of the vector obtained from `T.letterRep n g *ᵥ h` by substituting the `N` generic matrices
conjugated by `g` and applying the `l i` in all of them but the `j`-th. Let its coefficient of `α`
not be divisible by `w ^ c`. Then the row weight of `α` (its degree in the row `r` minus its degree
in the row `a`), divided by `P ^ ℓ`, is within `defectThreshold k c = 3 k c` of the defect of `β` at
the letter `j + ℓ`. The defect is a weighted sum over all letters of the degrees of `β` in the
variables `a` and `r`, with the real weights `T.defectWeight (j + ℓ) a r`; `exponentOf β` is `β` as
one exponent vector. -/
lemma abs_weight_div_sub_defect_le [IsDomain O] [CharZero O] {a r : Fin k} {ℓ c : ℕ}
    (hp : ¬IsUnit (T.p : O)) (ha : a + 1 = r.val) (h_size : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ)
    (hℓ : ℓ ≤ N) {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hl : ∀ i : ZMod N, ∀ u ∈ levi W (twoBlock k r), ∀ ψ : MvPolynomial (Fin k × Fin k) O,
      l i (conjSubst (T.embedding i) u ψ) = l i ψ)
    {j : ZMod N} {g : GL (Fin k) W} {h : Exponents N k n → O} {β : Exponents N k n}
    {α : Fin k × Fin k →₀ ℕ}
    (h_coeff : ¬T.sqrtPrime ^ c ∣ (T.contractOtherCopies r ℓ l j g h β).coeff α) :
    |(α.weight (fun v : Fin k × Fin k ↦ rootVector a r v.1) : ℤ) / (T.P : ℝ) ^ ℓ -
      (exponentOf β).weight (T.defectWeight (j + ℓ) a r)| ≤ defectThreshold k c := by
  -- Some monomial `ν` in all copies, with the part `α` in the copy `j`, has a coefficient that is
  -- not divisible by `w ^ c`, and for `i ≠ j` no `l i` kills its part in the copy `i`.
  obtain ⟨γ, hγ⟩ : ∃ γ : Exponents N k n, ¬T.sqrtPrime ^ c ∣ (tensorDualExcept l j
      (T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g) β γ)).coeff α := by
    contrapose! h_coeff with h_all
    simpa [contractOtherCopies, coeff_sum] using dvd_sum fun γ _ ↦ (h_all γ).mul_left _
  obtain ⟨ν, rfl, hν, h_ne_zero⟩ : ∃ ν : ZMod N × Fin k × Fin k →₀ ℕ, ν.curry j = α ∧
      ¬T.sqrtPrime ^ c ∣ (T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g) β γ).coeff ν ∧
      ∀ i ≠ j, l i (monomial (ν.curry i) 1) ≠ 0 := exists_of_not_dvd_coeff_tensorDualExcept hγ
  -- An invariant form kills the monomials whose row and column weights differ, so the copies
  -- `i ≠ j` contribute nothing to the weight of `ν`.
  have h_balanced (i : ZMod N) (hi : i ∈ univ.erase j) :
      (ν.curry i).weight (fun v : Fin k × Fin k ↦ rootVector a r v.1) =
        (ν.curry i).weight (fun v : Fin k × Fin k ↦ rootVector a r v.2) := by
    by_contra h_ne
    exact h_ne_zero i (ne_of_mem_erase hi) (apply_monomial_eq_zero_of_weight_ne (twoBlock k r)
      (T.embedding i) T.prime.pos hp (rootVector a r) (hl i) h_ne)
  have h_weight : T.copyWeight ℓ a r j ν =
      ((ν.curry j).weight (fun v : Fin k × Fin k ↦ rootVector a r v.1) : ℤ) / T.P ^ ℓ := by
    rw [copyWeight,
      Finset.sum_eq_zero fun i hi ↦ by rw [h_balanced i hi, sub_self, mul_zero], add_zero]
  rw [← h_weight, abs_sub_comm]
  exact T.abs_defect_sub_copyWeight_le ha j h_size hℓ g hν

/-- Let `T` be a Frobenius cycle from a local ring `W` to a domain `O` of characteristic `0` in
which `p` is not a unit. Let `r = a + 1`, `N n k (ℓ + 2) ≤ P ^ ℓ` and `ℓ ≤ N`. Let each linear form
`l i` be invariant under conjugation, through `T.embedding i`, by the Levi subgroup of the blocks of
sizes `r` and `k - r`. Let `β` be a monomial of degree `n` in each letter. The polynomial
`T.contractOtherCopies r ℓ l j g h β` in one generic matrix is the entry `β` of the vector obtained
from `T.letterRep n g *ᵥ h` by substituting the `N` generic matrices conjugated by `g` and applying
the `l i` in all of them but the `j`-th. Let its coefficient of `α` not be divisible by `w ^ c`, and
put `c* = 3 k c`. The row weight of `α` is its degree in the row `r` minus its degree in the row
`a`, and the defect of `β` at the letter `j + ℓ` is its weighted degree for the weights
`T.defectWeight (j + ℓ) a r`. If the defect is above `3 c*`, then the row weight is above
`2 c* P ^ ℓ`; if the row weight is above `2 c* P ^ ℓ`, then the defect is above `c*`. -/
lemma lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies [IsDomain O] [CharZero O]
    {a r : Fin k} {ℓ c : ℕ} (hp : ¬IsUnit (T.p : O))
    (ha : a + 1 = r.val) (h_size : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ) (hℓ : ℓ ≤ N)
    {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hl : ∀ i : ZMod N, ∀ u ∈ levi W (twoBlock k r), ∀ ψ : MvPolynomial (Fin k × Fin k) O,
      l i (conjSubst (T.embedding i) u ψ) = l i ψ)
    {j : ZMod N} {g : GL (Fin k) W} {h : Exponents N k n → O} {β : Exponents N k n}
    {α : Fin k × Fin k →₀ ℕ}
    (h_coeff : ¬T.sqrtPrime ^ c ∣ (T.contractOtherCopies r ℓ l j g h β).coeff α) :
    (3 * defectThreshold k c < (exponentOf β).weight (T.defectWeight (j + ℓ) a r) →
      2 * defectThreshold k c * (T.P : ℤ) ^ ℓ <
        α.weight (fun v : Fin k × Fin k ↦ rootVector a r v.1)) ∧
    (2 * defectThreshold k c * (T.P : ℤ) ^ ℓ <
        α.weight (fun v : Fin k × Fin k ↦ rootVector a r v.1) →
      defectThreshold k c < (exponentOf β).weight (T.defectWeight (j + ℓ) a r)) := by
  set wt : ℤ := α.weight fun v : Fin k × Fin k ↦ rootVector a r v.1
  have h_bad_iff : 2 * defectThreshold k c * (T.P : ℤ) ^ ℓ < wt ↔
      2 * defectThreshold k c < wt / (T.P : ℝ) ^ ℓ := by
    rw [lt_div_iff₀ (pow_pos (zero_lt_one.trans T.one_lt_P) ℓ)]
    norm_cast
  obtain ⟨h_lower, h_upper⟩ :=
    abs_le.1 (T.abs_weight_div_sub_defect_le hp ha h_size hℓ hl h_coeff)
  rw [h_bad_iff]
  constructor <;> intro <;> linarith

/-! ### The averaging map -/

/-- The map `Av_J`: the substitution `T.substitutionOperator` at generic matrices, one for each
letter, is applied, then the forms `I j` (averages, in the applications) in the copies `j ∈ J` and
`p ^ c₀` times the evaluation at the identity matrix in the other copies,
`c₀ = T.multinomialExponent k`. -/
def partialAverage (n r ℓ : ℕ) (I : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O))
    (J : Finset (ZMod N)) : Matrix (Exponents N k n) (Exponents N k n) O :=
  T.frobContraction n r ℓ
    (J.piecewise I fun _ : ZMod N ↦ evalAtOne ((T.p : O) ^ T.multinomialExponent k))

/-- With no average, the map `Av_∅` is `p ^ (N c₀)` times the identity, where
`c₀ = T.multinomialExponent k`. -/
lemma partialAverage_empty {ℓ : ℕ} (r : ℕ) (I : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)) :
    T.partialAverage n r ℓ I ∅ = (T.p : O) ^ (N * T.multinomialExponent k) • 1 := by
  rw [partialAverage, piecewise_empty, frobContraction_evalAtOne, ← pow_mul, mul_comm]

/-- Let `T` be a Frobenius cycle over a domain `O` of characteristic `0` in which `p` is not a unit.
Let `r = a + 1`, `N n k (ℓ + 2) ≤ P ^ ℓ` and `ℓ ≤ N`, and put `c* = 3 k c`. Let the `I j` be
averages; they are linear forms on polynomials in a generic matrix, invariant under the Levi
subgroup of the blocks of sizes `r` and `k - r`, that vanish on the monomials of row weight above
`2 c* P ^ ℓ`. Let `Av = T.partialAverage n r ℓ I univ` be the matrix obtained from the substitution
of `N` generic matrices by applying `I j` in the `j`-th one for every `j`. Then for every
coefficient vector `h`, `w ^ c` divides the coefficient in each Levi translate of `Av h` of each
monomial with defect above `3 c*` at some letter; the defect is the weighted degree for
`T.defectWeight`. -/
lemma partialAverage_univ_mulVec_mem_defectConditions [IsDomain O] [CharZero O] {a r : Fin k}
    {ℓ c : ℕ} (hp : ¬IsUnit (T.p : O)) (ha : a + 1 = r.val)
    (h_size : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ) (hℓ : ℓ ≤ N) {D : ℕ}
    {I : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hI : ∀ j : ZMod N, IsAverage (twoBlock k r) (T.embedding j) (rootVector a r)
      (2 * defectThreshold k c * T.P ^ ℓ) ((T.p : O) ^ T.multinomialExponent k) D (I j))
    (h : Exponents N k n → O) :
    T.partialAverage n r ℓ I univ *ᵥ h ∈
      T.defectConditions n a r (span {T.sqrtPrime ^ c}) (3 * defectThreshold k c) := by
  rintro g hg β ⟨i, h_defect⟩
  obtain ⟨j, rfl⟩ : ∃ j : ZMod N, j + ℓ = i := ⟨i - ℓ, sub_add_cancel i ℓ⟩
  -- The translate by `g` is `I j` applied to the polynomial that remains in the copy `j`.
  have h_invariant : I j ∘ₗ (conjSubst (T.embedding j) g).toLinearMap = I j :=
    LinearMap.ext ((hI j).map_conjSubst g hg)
  have h_value : (T.letterRep n g *ᵥ T.partialAverage n r ℓ I univ *ᵥ h) β =
      I j (T.contractOtherCopies r ℓ I j g h β) := by
    rw [T.map_contractOtherCopies hg fun i ↦ (hI i).map_conjSubst g hg, h_invariant, update_eq_self,
      partialAverage, piecewise_univ]
  rw [mem_span_singleton, h_value]
  -- Modulo `w ^ c` this polynomial has only bad monomials, on which `I j` vanishes.
  refine dvd_map_of_forall_monomial fun α h_coeff ↦ (hI j).map_monomial_eq_zero α ?_
  exact (T.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies hp ha h_size hℓ
    (fun i ↦ (hI i).map_conjSubst) h_coeff).1 h_defect

/-- Let `T` be a Frobenius cycle over a valuation domain `O` of characteristic `0` in which `p` is
not a unit. Let `r = a + 1`, `N n k (ℓ + 2) ≤ P ^ ℓ` and `ℓ ≤ N`, and put `c* = 3 k c` and
`c₀ = T.multinomialExponent k`. Let the `I j` be averages up to the degree `N n k (ℓ + 2) P ^ ℓ`,
whose bad monomials are those of row weight above `2 c* P ^ ℓ`. The matrix
`Av_J = T.partialAverage n r ℓ I J` arises from the substitution of `N` generic matrices by applying
`I i` in the `i`-th one for `i ∈ J`, and `p ^ c₀` times the evaluation at `1` for `i ∉ J`. Let the
weights `b` define a pairing `⟨h, h'⟩ = ∑_β h'_β b_β h_β` that makes the matrices of `g` and `gᵀ`
adjoint, with `b b' = p ^ (N c₀)`. Let `h' ∈ T.allEdgesForms k n r`: it is `w ^ (-m) Δ f` for a
vector `f` over `O` with `w ^ (-m) Δ g f` integral for all `g ∈ GL_k(W)`, where
`Δ = T.depthScaling k n r` is a diagonal matrix of powers of `w`. Then
`⟨Av_{J ∪ {j}} h, h'⟩ ≡ ⟨Av_J h, h'⟩` modulo `w ^ c` for `j ∉ J`. -/
lemma pow_dvd_pairing_partialAverage_insert_sub [IsDomain O] [CharZero O] {a r : Fin k} {ℓ c : ℕ}
    [ValuationRing O] (hp : ¬IsUnit (T.p : O))
    (ha : a + 1 = r.val) (h_size : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ) (hℓ : ℓ ≤ N)
    {I : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hI : ∀ j : ZMod N, IsAverage (twoBlock k r) (T.embedding j) (rootVector a r)
      (2 * defectThreshold k c * T.P ^ ℓ) ((T.p : O) ^ T.multinomialExponent k)
      (N * n * k * (ℓ + 2) * T.P ^ ℓ) (I j))
    {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') {J : Finset (ZMod N)} {j : ZMod N}
    (hj : j ∉ J) (h : Exponents N k n → O) {h' : Exponents N k n → O}
    (hh' : h' ∈ T.allEdgesForms k n r) :
    T.sqrtPrime ^ c ∣ h' ⬝ᵥ (b * T.partialAverage n r ℓ I (insert j J) *ᵥ h) -
      h' ⬝ᵥ (b * T.partialAverage n r ℓ I J *ᵥ h) := by
  -- The difference is `(I j - ev) ψ` for the pairing `ψ` of `h'` with the polynomials that remain
  -- in the copy `j`. It is enough to show that the bad monomials of the conjugates of `ψ` have
  -- coefficients divisible by `w ^ c`.
  let ev : Dual O (MvPolynomial (Fin k × Fin k) O) :=
    evalAtOne ((T.p : O) ^ T.multinomialExponent k)
  let l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O) := J.piecewise I fun _ ↦ ev
  have hl (i : ZMod N) (u : GL (Fin k) W) (hu : u ∈ levi W (twoBlock k r))
      (φ : MvPolynomial (Fin k × Fin k) O) : l i (conjSubst (T.embedding i) u φ) = l i φ := by
    by_cases hi : i ∈ J <;> simp [l, ev, hi, (hI i).map_conjSubst u hu, evalAtOne_conjSubst]
  let ψ : MvPolynomial (Fin k × Fin k) O :=
    ∑ β : Exponents N k n, (h' β * b β) • T.contractOtherCopies r ℓ l j 1 h β
  have hψ (m : Dual O (MvPolynomial (Fin k × Fin k) O)) :
      m ψ = h' ⬝ᵥ (b * T.frobContraction n r ℓ (update l j m) *ᵥ h) := by
    simp [ψ, T.map_contractOtherCopies_one, dotProduct, mul_assoc]
  have h_degree : ψ.totalDegree ≤ N * n * k * (ℓ + 2) * T.P ^ ℓ := (mem_restrictTotalDegree ..).1 <|
    sum_mem fun β _ ↦ Submodule.smul_mem _ _ (T.contractOtherCopies_one_mem_restrictTotalDegree h β)
  have h_update_ev : update l j ev = l :=
    update_eq_self_iff.2 (piecewise_eq_of_notMem J I (fun _ ↦ ev) hj).symm
  suffices h_mem : I j ψ - ev ψ ∈ span {T.sqrtPrime ^ c} by
    rwa [hψ, hψ, h_update_ev, mem_span_singleton, ← piecewise_insert] at h_mem
  refine (hI j).sub_evalAtOne_mem (span {T.sqrtPrime ^ c}) ψ h_degree fun g hg α h_bad ↦ ?_
  -- The coefficient of `α` in the conjugate of `ψ` is a combination of the pairings of `h'` with
  -- the translates by `g⁻¹` of the monomials `β`. The scalars are coefficients of
  -- `contractOtherCopies` in the frame `g`.
  have h_coeff : (conjSubst (T.embedding j) g ψ).coeff α = ∑ β : Exponents N k n,
      (T.contractOtherCopies r ℓ l j g h β).coeff α *
        h' ⬝ᵥ (b * T.letterRep n g⁻¹ *ᵥ Pi.single β 1) := by
    simp only [ψ, map_sum, map_smul, T.conjSubst_contractOtherCopies_one hg fun i ↦ hl i g hg,
      coeff_sum, coeff_smul, smul_eq_mul, mulVec_single_one, dotProduct, Pi.mul_apply, col_apply,
      mul_sum]
    exact sum_comm.trans (sum_congr rfl fun β _ ↦ sum_congr rfl fun γ _ ↦ by ring)
  rw [mem_span_singleton, h_coeff]
  refine dvd_sum fun β _ ↦ ?_
  by_cases h_dvd : T.sqrtPrime ^ c ∣ (T.contractOtherCopies r ℓ l j g h β).coeff α
  · exact h_dvd.mul_right _
  · -- As `α` is bad, the defect of `β` is large, so the pairing is divisible by `w ^ c`.
    have h_defect : defectThreshold k c < (exponentOf β).weight (T.defectWeight (j + ℓ) a r) :=
      (T.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies hp ha h_size hℓ hl
        h_dvd).2 h_bad
    have h_lt : a < r := Fin.lt_def.2 (by lia)
    exact (hb.pow_dvd_pairing_letterRep T h_lt hh' (inv_mem hg) h_defect).mul_left _

/-- The averaging map. Let `T` be a Frobenius cycle (`P = T.P`, `w = T.sqrtPrime`, `w ^ 2 = p`)
over a valuation domain `O` of characteristic
`0` in which `p` is not a unit. Vectors are coefficient vectors of polynomials of degree `n` in each
of `N` groups of `k` variables, on which `GL_k(W)` acts by `T.letterRep n`. Let `r = a + 1`,
`N = 2 ℓ` and `N k (ℓ + 2) n + n + k < P ^ ℓ`. Put `c* = 3 k c` and
`c₀ = T.multinomialExponent k = k² log_p P^N`. Let the weights `b` define a pairing
`⟨h, h'⟩ = ∑_β h'_β b_β h_β` that makes the matrices of `g` and `gᵀ` adjoint, with
`b b' = p ^ (N c₀)`. For every `c` there is a matrix `Av` with two properties.
* For all `h` and all `g` in the Levi subgroup of the blocks of sizes `r` and `k - r`, `w ^ c`
  divides the coefficient in `g Av h` of each monomial with defect above `3 c*` at some letter `i`;
  the defect is the weighted degree for the weights `T.defectWeight i a r`.
* `⟨Av h, h'⟩ ≡ p ^ (N c₀) ⟨h, h'⟩` modulo `w ^ c` for all `h` and all
  `h' ∈ T.allEdgesForms k n r`. -/
theorem exists_average_mem_defectConditions_and_dvd_sub [IsDomain O] [CharZero O] {a r : Fin k}
    [ValuationRing O] (hp : ¬IsUnit (T.p : O)) (ha : a + 1 = r.val) {ℓ : ℕ}
    (hℓ : ℓ + ℓ = N) (h_size : N * k * (ℓ + 2) * n + n + k < T.P ^ ℓ)
    {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') (c : ℕ) :
    ∃ Av : Matrix (Exponents N k n) (Exponents N k n) O,
      (∀ h : Exponents N k n → O,
        Av *ᵥ h ∈ T.defectConditions n a r (span {T.sqrtPrime ^ c}) (3 * defectThreshold k c)) ∧
      ∀ (h : Exponents N k n → O), ∀ h' ∈ T.allEdgesForms k n r,
        T.sqrtPrime ^ c ∣ h' ⬝ᵥ (b * Av *ᵥ h) -
          (T.p : O) ^ (N * T.multinomialExponent k) * h' ⬝ᵥ (b * h) := by
  obtain ⟨h_small, hℓ_le⟩ : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ ∧ ℓ ≤ N := by lia
  -- `D` bounds the degree in one copy; it is small against `P ^ N`, so the averages exist.
  let D : ℕ := N * n * k * (ℓ + 2) * T.P ^ ℓ
  have hD : D + k < T.P ^ N :=
    calc D + k < D + T.P ^ ℓ := by lia
      _ = (N * k * (ℓ + 2) * n + 1) * T.P ^ ℓ := by ring
      _ ≤ T.P ^ ℓ * T.P ^ ℓ := Nat.mul_le_mul_right _ (by lia)
      _ = T.P ^ N := by rw [← pow_add, hℓ]
  have hD_pow : D < T.p ^ (T.frobExp * N) := by
    simpa only [pow_mul] using (Nat.le_add_right D k).trans_lt hD
  have h_exists (j : ZMod N) : ∃ I : Dual O (MvPolynomial (Fin k × Fin k) O),
      IsAverage (twoBlock k r) (T.embedding j) (rootVector a r) (2 * defectThreshold k c * T.P ^ ℓ)
        ((T.p : O) ^ T.multinomialExponent k) D I :=
    exists_isAverage (twoBlock k r) (T.embedding j) T.prime hp (T.frobExp * N) hD_pow
      (hD.le.trans_eq T.card_residueField.symm) _ _
  choose I hI using h_exists
  refine ⟨T.partialAverage n r ℓ I univ,
    T.partialAverage_univ_mulVec_mem_defectConditions hp ha h_small hℓ_le hI, fun h h' hh' ↦ ?_⟩
  -- Add the differences along a chain of subsets that starts at `∅`.
  have h_chain (J : Finset (ZMod N)) :
      T.sqrtPrime ^ c ∣ h' ⬝ᵥ (b * T.partialAverage n r ℓ I J *ᵥ h) -
        (T.p : O) ^ (N * T.multinomialExponent k) * h' ⬝ᵥ (b * h) := by
    induction J using Finset.induction_on with
    | empty => simp [partialAverage_empty, smul_mulVec]
    | insert j J hj ih =>
      simpa only [sub_add_sub_cancel] using dvd_add
        (T.pow_dvd_pairing_partialAverage_insert_sub hp ha h_small hℓ_le hI hb hj h hh') ih
  exact h_chain univ

end FrobeniusCycle

end New

end

end GrhPort6
